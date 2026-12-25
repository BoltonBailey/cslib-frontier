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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Routines
import CslibFrontier.Tactic.Space

/-!
# Native numeric queries on bounded AuxPDA surfaces

The finite surface encoding has one ternary digit per work-tape cell. From the window radius
and the binary input length, the routines compute the surface count and initial surface index.
They also decode binary surface IDs, read the original input at a stored head position, and
decide bounded stay and matched push-pop edges using a fixed machine's transition table.
-/

public section

namespace Turing.AuxPDA

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput
open MultiTapeNTM.ConfigurationGraph (inputMove_budget outputStep_budget symbolCode)

private theorem workTapeRadix_inSpace {α : Type} {enc : α ↪ List Bool} {s budget : α → ℕ}
    (hs : ComputableInSpaceWithOutput s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpaceWithOutput (fun x => 3 ^ (2 * s x + 1)) enc encNat budget :=
  budget_natPow_constBase 3 (by space)
    (BigOLe.trans (.of_le_linear 2 1 fun _ => le_rfl) hRadius)

private theorem boundedWorkTapeWord_inSpace {α : Type} {enc : α ↪ List Bool}
    {s contents budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hc : ComputableInSpaceWithOutput contents enc encNat budget)
    (hs : ComputableInSpaceWithOutput s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpaceWithOutput (fun x => boundedWorkTapeWord k (s x) i.val (contents x))
      enc encNat budget := by
  have hwords := workTapeRadix_inSpace hs hRadius
  simp only [boundedWorkTapeWord, Cslib.Radix.digit_eq_div_pow_mod]
  space

/-- Compute the exact surface count with a budget covering the radius and the binary input
length. The tape count, state count and stack alphabet size are fixed. -/
theorem boundedSurfaceCard_inSpace {α : Type} {enc : α ↪ List Bool}
    {n s budget : α → ℕ} (stackSize stateCount tapes : ℕ)
    (hn : ComputableInSpaceWithOutput n enc encNat budget)
    (hs : ComputableInSpaceWithOutput s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpaceWithOutput (fun x => boundedSurfaceCard stackSize stateCount tapes (n x) (s x))
      enc encNat budget := by
  have hwords := workTapeRadix_inSpace hs hRadius
  space [boundedSurfaceCard]

/-- Compute the initial surface index within the budget of the window radius. -/
theorem boundedSurfaceStartIndex_inSpace {α : Type} {enc : α ↪ List Bool} {s budget : α → ℕ}
    (mStack mState k stateCode : ℕ) (hs : ComputableInSpaceWithOutput s enc encNat budget)
    (hRadius : s ≼ budget) :
    ComputableInSpaceWithOutput (fun x => boundedSurfaceStartIndex mStack mState k (s x) stateCode)
      enc encNat budget := by
  have hwords := workTapeRadix_inSpace hs hRadius
  space [boundedSurfaceStartIndex]

/-- Framed binary encodings of the six surface digits. -/
enc_structure encBoundedSurfaceDigits : BoundedSurfaceDigits where
  inputPos : encNat, state : encNat, workPositions : encNat, workContents : encNat,
  top : encNat, output : encNat

/-- Decode a binary surface ID within a budget covering the ID and the window radius. -/
theorem boundedSurfaceDigits_inSpace {α : Type} {enc : α ↪ List Bool}
    {s index budget : α → ℕ} (stackSize stateCount tapes : ℕ)
    (hi : ComputableInSpaceWithOutput index enc encNat budget)
    (hs : ComputableInSpaceWithOutput s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpaceWithOutput
      (fun x => boundedSurfaceDigits stackSize stateCount tapes (s x) (index x))
      enc encBoundedSurfaceDigits budget := by
  have hwords := workTapeRadix_inSpace hs hRadius
  space [boundedSurfaceDigits]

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
    (hi : ComputableInSpaceWithOutput index (encProd encR encA) encNat budget)
    (hs : ComputableInSpaceWithOutput s (encProd encR encA) encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpaceWithOutput (fun p => boundedSurfaceInputSymbol mStack mState k (s p) (index p)
      (encA p.2)) (encProd encR encA) (encSilentOption encBool) budget := by
  have := boundedSurfaceDigits_inSpace mStack mState k hi hs hRadius
  have := budget_inputBit (budget_natPred (encBoundedSurfaceDigits_inputPos_budget this)) hContext
  space [boundedSurfaceInputSymbol, Turing.inputAt]

/-- Recognize an accepting empty-stack surface from its binary ID within the decoder's budget. -/
theorem boundedSurfaceDigits_acceptsEmpty_inSpace {α : Type} {enc : α ↪ List Bool}
    {s index budget : α → ℕ} (stackSize stateCount tapes : ℕ)
    (hi : ComputableInSpaceWithOutput index enc encNat budget)
    (hs : ComputableInSpaceWithOutput s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpaceWithOutput
      (fun x => (boundedSurfaceDigits stackSize stateCount tapes (s x) (index x)).acceptsEmpty)
      enc encBool budget := by
  have hd := boundedSurfaceDigits_inSpace stackSize stateCount tapes hi hs hRadius
  space [BoundedSurfaceDigits.acceptsEmpty]

/-- Read a selected work-head offset within the supplied workspace budget. -/
theorem BoundedSurfaceDigits.workHead_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hd : ComputableInSpaceWithOutput d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpaceWithOutput s enc encNat budget) :
    ComputableInSpaceWithOutput (fun x => (d x).workHead k (s x) i.val) enc encNat budget := by
  simp only [BoundedSurfaceDigits.workHead, Cslib.Radix.digit_eq_div_pow_mod]
  space

private theorem workCellWeight_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hd : ComputableInSpaceWithOutput d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpaceWithOutput s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpaceWithOutput (fun x => 3 ^ (2 * s x - (d x).workHead k (s x) i.val))
      enc encNat budget :=
  have := BoundedSurfaceDigits.workHead_inSpace i hd hs
  budget_natPow_constBase 3 (by space)
    (BigOLe.trans (.of_le_linear 2 0 fun _ => by simp) hRadius)

/-- Read a selected work symbol within the supplied workspace budget. Only powers whose exponent
is bounded by the window width are used to extract the ternary digit. -/
theorem BoundedSurfaceDigits.workSymbol_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hd : ComputableInSpaceWithOutput d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpaceWithOutput s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpaceWithOutput (fun x => (d x).workSymbol k (s x) i.val) enc encNat budget := by
  have := boundedWorkTapeWord_inSpace i (encBoundedSurfaceDigits_workContents_budget hd) hs hRadius
  have := workCellWeight_inSpace i hd hs hRadius
  simp only [BoundedSurfaceDigits.workSymbol, Cslib.Radix.digit_eq_div_pow_mod]
  space

/-- Compute the selected work tape's ternary word after a write within the supplied budget. -/
theorem BoundedSurfaceDigits.writtenWorkTapeWord_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s value budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hd : ComputableInSpaceWithOutput d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpaceWithOutput s enc encNat budget) (hRadius : s ≼ budget)
    (hv : ComputableInSpaceWithOutput value enc encNat budget) :
    ComputableInSpaceWithOutput (fun x => (d x).writtenWorkTapeWord k (s x) i.val (value x))
      enc encNat budget := by
  have := boundedWorkTapeWord_inSpace i (encBoundedSurfaceDigits_workContents_budget hd) hs hRadius
  have := workCellWeight_inSpace i hd hs hRadius
  simp only [BoundedSurfaceDigits.writtenWorkTapeWord, Cslib.Radix.replaceDigit,
    Cslib.Radix.digit_eq_div_pow_mod]
  space

/-- Test a fixed work-tape action against two decoded surface IDs within the same workspace. -/
theorem BoundedSurfaceDigits.matchesWorkTape_inSpace {α : Type} {enc : α ↪ List Bool}
    {before after : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ}
    (i : Fin k) (write : Option (Option Bool)) (step : SignType)
    (hb : ComputableInSpaceWithOutput before enc encBoundedSurfaceDigits budget)
    (ha : ComputableInSpaceWithOutput after enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpaceWithOutput s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpaceWithOutput
      (fun x => (before x).matchesWorkTape (after x) k (s x) i.val write step)
      enc encBool budget := by
  have := BoundedSurfaceDigits.workHead_inSpace i hb hs
  have : ComputableInSpaceWithOutput
      (fun x => boundedWorkHeadMove (s x) ((before x).workHead k (s x) i.val) step)
      enc (encSilentOption encNat) budget := by
    cases step <;> space [boundedWorkHeadMove]
  have := BoundedSurfaceDigits.workHead_inSpace i ha hs
  have := boundedWorkTapeWord_inSpace i (encBoundedSurfaceDigits_workContents_budget ha) hs hRadius
  cases write with
  | none =>
    have := boundedWorkTapeWord_inSpace i
      (encBoundedSurfaceDigits_workContents_budget hb) hs hRadius
    space [BoundedSurfaceDigits.matchesWorkTape]
  | some value =>
    have := BoundedSurfaceDigits.writtenWorkTapeWord_inSpace i hb hs hRadius
      (budget_const (symbolCode value))
    space [BoundedSurfaceDigits.matchesWorkTape]

/-- Check a fixed transition's required observation within the supplied workspace. -/
theorem BoundedSurfaceDigits.matchesObservation_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k mStack mState : ℕ}
    {StackSym State : Type*} (state : State) (top : Option StackSym)
    (work : Fin k → Option Bool) (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (hd : ComputableInSpaceWithOutput d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpaceWithOutput s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpaceWithOutput
      (fun x => (d x).matchesObservation (s x) state top work eStack eState)
      enc encBool budget := by
  have hwork := budget_listAll (List.ofFn fun i : Fin k => i) fun i =>
    budget_natEq (BoundedSurfaceDigits.workSymbol_inSpace i hd hs hRadius)
      (budget_const (symbolCode (work i)))
  simp only [List.map_ofFn, Function.comp_def] at hwork
  space [BoundedSurfaceDigits.matchesObservation]

/-- Test a fixed tape action and destination stack top within the same workspace budget. -/
theorem BoundedSurfaceDigits.matchesTapeAction_inSpace {α : Type} {enc : α ↪ List Bool}
    {before after : α → BoundedSurfaceDigits} {n s budget : α → ℕ}
    {k mStack mState : ℕ} {StackSym State : Type*}
    (act : Turing.Action k Bool State) (newTop : Option StackSym)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (hb : ComputableInSpaceWithOutput before enc encBoundedSurfaceDigits budget)
    (ha : ComputableInSpaceWithOutput after enc encBoundedSurfaceDigits budget)
    (hn : ComputableInSpaceWithOutput n enc encNat budget)
    (hs : ComputableInSpaceWithOutput s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpaceWithOutput
      (fun x => (before x).matchesTapeAction (after x) (n x) (s x) act newTop eStack eState)
      enc encBool budget := by
  have := inputMove_budget act.inputTape hn (encBoundedSurfaceDigits_inputPos_budget hb)
  have := outputStep_budget act.output (encBoundedSurfaceDigits_output_budget hb)
  have hwt := budget_listAll (List.ofFn fun i : Fin k => i) fun i =>
    BoundedSurfaceDigits.matchesWorkTape_inSpace i (act.workTapes i).1 (act.workTapes i).2
      hb ha hs hRadius
  simp only [List.map_ofFn, Function.comp_def] at hwt
  space [BoundedSurfaceDigits.matchesTapeAction, BoundedSurfaceDigits.matchesWorkTapes]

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
    List (SurfaceInstruction k StackSym State) :=
  letI := Classical.propDecidable
  (Finset.univ.filter fun t => t.action.stackOp = op ∧ t.top = top ∧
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
  exact ⟨fun ⟨t, ⟨hop, htop, htr⟩, ⟨hin, hstate, hbefore, hwork⟩, haction⟩ =>
      ⟨hbefore.trans htop, t.state, t.action, hstate, hin ▸ hwork ▸ htop ▸ htr, hop, haction⟩,
    fun ⟨htop, q, act, hstate, htr, hop, haction⟩ =>
      ⟨⟨q, before.inputSymbol, before.workTapeSymbols, oldTop, act⟩,
        ⟨hop, rfl, htr⟩, ⟨rfl, hstate, htop, rfl⟩, haction⟩⟩

private theorem transitionWithSymbol_inSpace {α : Type} {enc : α ↪ List Bool}
    {before after : α → BoundedSurfaceDigits} {symbol : α → Option Bool} {n s budget : α → ℕ}
    (M : AuxPDA k Bool StackSym State) (op : StackOp StackSym) (oldTop newTop : Option StackSym)
    (hb : ComputableInSpaceWithOutput before enc encBoundedSurfaceDigits budget)
    (ha : ComputableInSpaceWithOutput after enc encBoundedSurfaceDigits budget)
    (hSymbol : ComputableInSpaceWithOutput symbol enc (encSilentOption encBool) budget)
    (hn : ComputableInSpaceWithOutput n enc encNat budget)
    (hs : ComputableInSpaceWithOutput s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpaceWithOutput (fun x =>
      transitionWithSymbol eStack eState M (n x) (s x) (before x) (after x)
        (symbol x) op oldTop newTop) enc encBool budget :=
  budget_listAny (instructions M op oldTop) fun t => by
    have := BoundedSurfaceDigits.matchesObservation_inSpace t.state t.top t.work eStack eState
      hb hs hRadius
    have := BoundedSurfaceDigits.matchesTapeAction_inSpace t.action.tape newTop eStack eState
      hb ha hn hs hRadius
    space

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
    Fin.val_inj, Equiv.apply_eq_iff_eq, List.any_eq_true, Finset.mem_toList, Finset.mem_univ,
    true_and, transitionWithSymbol_eq_true, boundedStayStep_iff]
  exact or_congr_right ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨u.topSym, rfl, h⟩⟩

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
  exact ⟨fun ⟨⟨top, γ⟩, ⟨htop, hpush⟩, hpop⟩ => by
      change u.topSym = top at htop
      subst top
      exact ⟨γ, hpush, hpop⟩,
    fun ⟨γ, hpush, hpop⟩ => ⟨(u.topSym, γ), ⟨rfl, hpush⟩, hpop⟩⟩

/-- The numbered stay-edge query preserves the common budget of the indices and input symbol. -/
theorem boundedStayWithSymbol_inSpace {α : Type} {enc : α ↪ List Bool}
    {n s u v budget : α → ℕ} {symbol : α → Option Bool} (M : AuxPDA k Bool StackSym State)
    (hn : ComputableInSpaceWithOutput n enc encNat budget)
      (hs : ComputableInSpaceWithOutput s enc encNat budget)
    (hRadius : s ≼ budget)
    (hu : ComputableInSpaceWithOutput u enc encNat budget)
      (hv : ComputableInSpaceWithOutput v enc encNat budget)
    (hSymbol : ComputableInSpaceWithOutput symbol enc (encSilentOption encBool) budget) :
    ComputableInSpaceWithOutput (fun x =>
      boundedStayWithSymbol eStack eState M (n x) (s x) (u x) (v x) (symbol x))
      enc encBool budget := by
  have hb := boundedSurfaceDigits_inSpace mStack mState k hu hs hRadius
  have ha := boundedSurfaceDigits_inSpace mStack mState k hv hs hRadius
  have := budget_listAny (Finset.univ.toList : List (Option StackSym)) fun top =>
    transitionWithSymbol_inSpace eStack eState M .stay top top hb ha hSymbol hn hs hRadius
  space [boundedStayWithSymbol]

/-- Both halves of the numbered push-pop query preserve the common workspace budget. -/
theorem boundedPushPopWithSymbols_inSpace {α : Type} {enc : α ↪ List Bool}
    {n s u u' v' v budget : α → ℕ} {pushSymbol popSymbol : α → Option Bool}
    (M : AuxPDA k Bool StackSym State)
    (hn : ComputableInSpaceWithOutput n enc encNat budget)
      (hs : ComputableInSpaceWithOutput s enc encNat budget)
    (hRadius : s ≼ budget)
    (hu : ComputableInSpaceWithOutput u enc encNat budget)
      (hu' : ComputableInSpaceWithOutput u' enc encNat budget)
    (hv' : ComputableInSpaceWithOutput v' enc encNat budget)
      (hv : ComputableInSpaceWithOutput v enc encNat budget)
    (hPush : ComputableInSpaceWithOutput pushSymbol enc (encSilentOption encBool) budget)
    (hPop : ComputableInSpaceWithOutput popSymbol enc (encSilentOption encBool) budget) :
    ComputableInSpaceWithOutput (fun x =>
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
