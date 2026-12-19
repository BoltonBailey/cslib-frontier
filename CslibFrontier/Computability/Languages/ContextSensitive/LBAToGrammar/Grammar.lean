/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextSensitive.Grammar
public import CslibFrontier.Computability.Languages.ContextSensitive.LinearBoundedAutomaton
public import CslibFrontier.Computability.Machines.Turing.MultiTape.OutputSummary
import Mathlib.Basic.Finite.Sum

/-!
# Cell encoding, simulating noncontracting grammar, and cell-array rewriting API

Internal foundation under `Cslib.LBAToGrammar.Internal` defining folded work-tape coordinates,
grammar cell/token/nonterminal types, generic single-head sweep combinators (`HeadStepOutcome`,
`stepHeadOpt`, `depositOpt`, `scanLeftField`), local right/left sweep transition operators, the
noncontracting productions `LbaRule` and finite grammar `lbaGrammar`, `ValidCells`, and the
cell-array token matching and single-step `Produces` wrappers shared by soundness and completeness.

## Main definitions

* `Cslib.LBAToGrammar.Internal.blockSize`, `slotToInt`: folded work-tape block size `K` and
  coordinate map into `ℤ`.
* `Cslib.LBAToGrammar.Internal.CellPos`, `InHeadLoc`, `WorkHeadLoc`, `CellData`, `StepSpec`,
  `Carry`, `Token`, `LbaNT`: cell, step-specification, carry, token, and nonterminal types.
* `Cslib.LBAToGrammar.Internal.moveInHead`, `moveWorkHead`, `scanRightLocal`, `depositCell`,
  `scanLeftLocal`: local right-sweep and left-sweep operators.
* `Cslib.LBAToGrammar.Internal.LbaRule`, `lbaGrammar`: productions and finite noncontracting
  grammar simulating a `Cslib.LinearBoundedAutomaton`.
* `Cslib.LBAToGrammar.Internal.cellsWithToken`, `cellSyms`, `PosValid`, `ValidCells`: sentential
  encoding and boundary/original-word invariants on cell arrays.

## Main results

* `Cslib.LBAToGrammar.Internal.spaceBound_lt_mul_blockSize`: linear space bound lies below
  `blockSize M * n` for nonempty inputs.
* `Cslib.LBAToGrammar.Internal.lbaGrammar_isNoncontracting`: `lbaGrammar M` is noncontracting.
* `Cslib.LBAToGrammar.Internal.produces_cell_same`, `produces_cell_same_self`,
  `produces_cell_right`, `produces_cell_left`: single-step grammar production wrappers.
* `Cslib.LBAToGrammar.Internal.cellsWithToken_match_one`, `cellsWithToken_match_right`,
  `cellsWithToken_match_left`, `lbaRule_token_contradiction`: token-uniqueness inversion lemmas.
-/

public section

namespace Cslib.LBAToGrammar.Internal

open _root_.Turing PostCorrespondence _root_.Cslib.Language
  _root_.Cslib.Language.PhraseStructureGrammar

variable {T : Type}

/-! ### Folded work-tape coordinates and output summaries -/

/-- Block size `K` per grammar cell satisfying `M.spaceCoeff * n + M.spaceConst < K * n`. -/
abbrev blockSize (M : LinearBoundedAutomaton T) : ℕ :=
  M.spaceCoeff + M.spaceConst + 1

theorem blockSize_pos (M : LinearBoundedAutomaton T) : 0 < blockSize M :=
  Nat.succ_pos _

/-- Highest work-tape slot index within a grammar cell. -/
@[expose] def lastSlot (M : LinearBoundedAutomaton T) : Fin (blockSize M) :=
  ⟨blockSize M - 1, Nat.sub_lt (blockSize_pos M) Nat.one_pos⟩

theorem spaceBound_lt_mul_blockSize (M : LinearBoundedAutomaton T) {n : ℕ} (hn : 1 ≤ n) :
    M.spaceCoeff * n + M.spaceConst < blockSize M * n := by
  have h1 : M.spaceConst ≤ M.spaceConst * n := Nat.le_mul_of_pos_right _ hn
  simp only [blockSize, Nat.add_mul, Nat.one_mul]
  omega

/-- Folded work-tape coordinate for cell `j`, track sign `neg`, and slot `r : Fin K`. -/
@[expose] def slotToInt (K : ℕ) (j : ℕ) (neg : Bool) (r : Fin K) : ℤ :=
  if neg then -((j * K + r.val + 1 : ℕ) : ℤ) else ((j * K + r.val : ℕ) : ℤ)

/-- Output-word summary for arbitrary `M.Symbol`, reusing `Turing.OutputSummary`. -/
@[expose] noncomputable def outSummaryOf (M : LinearBoundedAutomaton T) (out : List M.Symbol) :
    OutputSummary :=
  open Classical in
  OutputSummary.ofList (out.map fun s => decide (s = M.acceptSymbol))

/-- Append an optional emitted symbol to an `OutputSummary`. -/
@[expose] noncomputable def outAppend (M : LinearBoundedAutomaton T) (o : OutputSummary)
    (sym : Option M.Symbol) : OutputSummary :=
  open Classical in
  o.append (sym.map fun s => decide (s = M.acceptSymbol))

@[simp]
theorem outSummaryOf_nil (M : LinearBoundedAutomaton T) :
    outSummaryOf M [] = .empty := rfl

theorem outSummaryOf_append (M : LinearBoundedAutomaton T) (out : List M.Symbol)
    (sym : Option M.Symbol) :
    outSummaryOf M (out ++ sym.toList) = outAppend M (outSummaryOf M out) sym := by
  classical
  simp only [outSummaryOf, outAppend, List.map_append, ← OutputSummary.ofList_append]
  cases sym <;> rfl

theorem outSummaryOf_eq_accept_iff (M : LinearBoundedAutomaton T) (out : List M.Symbol) :
    outSummaryOf M out = .accept ↔ out = [M.acceptSymbol] := by
  classical
  rw [outSummaryOf, OutputSummary.ofList_eq_accept_iff]
  rcases out with _ | ⟨a, _ | ⟨b, rs⟩⟩ <;> simp

/-! ### Boundary tags, head locations, and generic head-sweep combinators -/

/-- Boundary classification of a grammar cell inside a word of length `n ≥ 1`. -/
inductive CellPos where
  | left | mid | right | both
deriving DecidableEq

/-- Whether a cell lies at the left boundary of the word. -/
@[expose] def CellPos.isLeft : CellPos → Bool
  | .left | .both => true
  | .mid | .right => false

/-- Whether a cell lies at the right boundary of the word. -/
@[expose] def CellPos.isRight : CellPos → Bool
  | .right | .both => true
  | .left | .mid => false

/-- Input head location stored inside a cell (`leavingLeft` is transient on the left sweep). -/
inductive InHeadLoc where
  | leftBlank | leftEnd | onCell | rightEnd | rightBlank | leavingLeft
deriving DecidableEq

/-- Work head location stored inside a cell (`leavingLeft` is transient on the left sweep). -/
inductive WorkHeadLoc (K : ℕ) where
  | atSlot (neg : Bool) (r : Fin K)
  | leavingLeft (neg : Bool)
deriving DecidableEq

/-- Input-tape coordinate encoded by cell index `j` and local location `InHeadLoc`. -/
@[expose] def inHeadToPos (j : ℕ) : InHeadLoc → ℕ
  | .leftBlank => 0
  | .leftEnd => 1
  | .onCell => j + 2
  | .rightEnd => j + 3
  | .rightBlank => j + 4
  | .leavingLeft => j + 2

/-- Boundary validity predicate for an input-head location inside a cell with tag `pos`. -/
@[expose] def inHeadValidPos (pos : CellPos) : InHeadLoc → Prop
  | .leftBlank | .leftEnd => pos.isLeft = true
  | .onCell => True
  | .rightEnd | .rightBlank => pos.isRight = true
  | .leavingLeft => False

/-- Input symbol read at a local input-head location in a cell carrying terminal `orig`. -/
@[expose] def inHeadSymbol (M : LinearBoundedAutomaton T) (orig : T) :
    InHeadLoc → Option M.Symbol
  | .leftBlank => none
  | .leftEnd => some M.leftEnd
  | .onCell => some (M.embed orig)
  | .rightEnd => some M.rightEnd
  | .rightBlank => none
  | .leavingLeft => none

/-- Outcome of stepping a single head at its owning cell during a right sweep. -/
inductive HeadStepOutcome (H C : Type*) where
  | stay (loc' : H)
  | carryRight (c : C)
deriving DecidableEq

/-- Convert a pure `HeadStepOutcome` into `(newHead, seen, carry)`. -/
@[expose] def HeadStepOutcome.toStep {H C : Type*} :
    HeadStepOutcome H C → Option H × Bool × Option C
  | .stay loc' => (some loc', true, none)
  | .carryRight c => (none, true, some c)

/-- Generic local right-sweep head transition shared by input and work heads. -/
@[expose] def stepHeadOpt {H C : Type*} (seen : Bool) (cur : Option H)
    (step : H → Option (HeadStepOutcome H C)) : Option (Option H × Bool × Option C) :=
  if seen then some (cur, true, none)
  else match cur with
  | none => some (none, false, none)
  | some h => (step h).map HeadStepOutcome.toStep

/-- Deposit an incoming carried head payload into an adjacent cell's head slot. -/
@[expose] def depositOpt {H C : Type*} (deposit : C → H) (carry : Option C) (cur : Option H) :
    Option (Option H) :=
  match carry with
  | none => some cur
  | some c => match cur with
    | none => some (some (deposit c))
    | some _ => none

/-- Extract a transient `leavingLeft` marker during the left sweep. -/
@[expose] def scanLeftField {H C : Type*} (extract : H → Option C) (cur : Option H) :
    Option H × Option C :=
  match cur with
  | some h => match extract h with
    | some c => (none, some c)
    | none => (some h, none)
  | none => (none, none)

/-- Extract a `leavingLeft` carry from an input-head location. -/
@[expose] def inHeadExtract : InHeadLoc → Option Unit
  | .leavingLeft => some ()
  | _ => none

/-- Extract a `leavingLeft` carry from a work-head location. -/
@[expose] def workHeadExtract {K : ℕ} : WorkHeadLoc K → Option Bool
  | .leavingLeft neg => some neg
  | .atSlot _ _ => none

theorem getElem_set_field_eq {α β : Type*} (g : α → β) {xs : List α} {m : ℕ} (hm : m < xs.length)
    {d' : α} (hd : g d' = g xs[m]) {j : ℕ} (hj : j < xs.length) :
    g ((xs.set m d')[j]'(by simpa using hj)) = g xs[j] := by
  grind

/-! ### Grammar cells, tokens, nonterminals, and local transition operators -/

/-- State stored in one grammar cell carrying input terminal `orig` and two folded work tracks. -/
structure CellData (M : LinearBoundedAutomaton T) where
  /-- Original input terminal stored at this cell. -/
  orig : T
  /-- Boundary position tag (`left`, `mid`, `right`, or `both`). -/
  pos : CellPos
  /-- Input-head location if the input head currently resides at this cell. -/
  inHead : Option InHeadLoc
  /-- Folded nonnegative (`false`) and negative (`true`) work-tape tracks (`blockSize M` slots). -/
  workTrack : Bool → Fin (blockSize M) → Option M.Symbol
  /-- Work-head location if the work head currently resides at this cell. -/
  workHead : Option (WorkHeadLoc (blockSize M))

/-- Transition specification carried across a right sweep. -/
structure StepSpec (M : LinearBoundedAutomaton T) where
  /-- Expected input-tape symbol under the input head. -/
  inSym : Option M.Symbol
  /-- Expected work-tape symbol under the work head. -/
  workSym : Option M.Symbol
  /-- Machine transition action applied during the sweep. -/
  act : Action 1 M.Symbol M.State
  /-- Output summary prior to this step. -/
  out : OutputSummary

/-- Pair of optional in-flight head carries transferred between adjacent cells. -/
structure Carry where
  /-- Input-head carry when crossing to an adjacent cell. -/
  inC : Option Unit
  /-- Work-head track-sign carry when crossing to an adjacent cell. -/
  workC : Option Bool
deriving DecidableEq

/-- Empty carry (neither head is crossing a cell boundary). -/
@[expose] def Carry.empty : Carry := ⟨none, none⟩

/-- Extract the input-head carry from an optional move-phase carry (`none` in step phase). -/
@[expose] def Carry.inOf : Option Carry → Option Unit
  | none => none
  | some c => c.inC

/-- Extract the work-head carry from an optional move-phase carry (`none` in step phase). -/
@[expose] def Carry.workOf : Option Carry → Option Bool
  | none => none
  | some c => c.workC

/-- Sweeping control token carried by the unique active cell in a simulation sentential form. -/
inductive Token (M : LinearBoundedAutomaton T) where
  | idle (q : M.State) (out : OutputSummary)
  | scanRight (spec : StepSpec M) (seenIn seenWork : Bool) (move : Option Carry)
  | scanLeft (nextState : Option M.State) (nextOut : OutputSummary) (move : Option Carry)
  | cleanup

/-- Nonterminal alphabet of the simulating noncontracting grammar. -/
inductive LbaNT (T : Type) (M : LinearBoundedAutomaton T) where
  | start
  | gen
  | cell (tok : Option (Token M)) (data : CellData M)

private theorem finite_lbaNT (M : LinearBoundedAutomaton T) : Finite (LbaNT T M) := by
  have : Finite T := M.finiteInput
  have : Finite M.Symbol := M.finiteSymbol
  have : Finite M.State := M.finiteState
  have : Finite SignType := Finite.of_injective
    (fun s : SignType => match s with | .neg => (0 : Fin 3) | .zero => 1 | .pos => 2)
    (fun x y h => by cases x <;> cases y <;> simp_all)
  have : Finite CellPos := Finite.of_injective
    (fun p : CellPos => match p with | .left => (0 : Fin 4) | .mid => 1 | .right => 2 | .both => 3)
    (fun x y h => by cases x <;> cases y <;> simp_all)
  have : Finite InHeadLoc := Finite.of_injective
    (fun l : InHeadLoc => match l with
      | .leftBlank => (0 : Fin 6) | .leftEnd => 1 | .onCell => 2
      | .rightEnd => 3 | .rightBlank => 4 | .leavingLeft => 5)
    (fun x y h => by cases x <;> cases y <;> simp_all)
  have : Finite (WorkHeadLoc (blockSize M)) := Finite.of_injective
    (fun l : WorkHeadLoc (blockSize M) => match l with
      | .atSlot neg r => Sum.inl (neg, r) | .leavingLeft neg => Sum.inr neg)
    (fun x y h => by cases x <;> cases y <;> simp_all)
  have : Finite (Action 1 M.Symbol M.State) := Finite.of_injective
    (fun a => (a.inputTape, a.workTapes, a.output, a.state))
    (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simp_all)
  have : Finite (StepSpec M) := Finite.of_injective
    (fun s => (s.inSym, s.workSym, s.act, s.out)) (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simp_all)
  have : Finite Carry := Finite.of_injective (fun c => (c.inC, c.workC))
    (fun ⟨_, _⟩ ⟨_, _⟩ h => by simp_all)
  have : Finite (CellData M) := Finite.of_injective
    (fun d => (d.orig, d.pos, d.inHead, d.workTrack, d.workHead))
    (fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by simp_all)
  have : Finite (Token M) := Finite.of_injective
    (fun t : Token M => match t with
      | .idle q o => Sum.inl (Sum.inl (q, o))
      | .scanRight sp si sw mv => Sum.inl (Sum.inr (sp, si, sw, mv))
      | .scanLeft q o mv => Sum.inr (Sum.inl (q, o, mv)) | .cleanup => Sum.inr (Sum.inr ()))
    (fun x y h => by cases x <;> cases y <;> simp_all)
  exact Finite.of_injective
    (fun x : LbaNT T M => match x with
      | .start => Sum.inl false | .gen => Sum.inl true | .cell tok d => Sum.inr (tok, d))
    (fun x y h => by cases x <;> cases y <;> simp_all)

/-- Initial leftmost cell carrying both heads at their start positions. -/
@[expose] def initCell (M : LinearBoundedAutomaton T) (a : T) (pos : CellPos) : CellData M :=
  ⟨a, pos, some .leftEnd, fun _ _ => none, some (.atSlot false ⟨0, blockSize_pos M⟩)⟩

/-- Initial non-leftmost cell with blank tracks and no heads. -/
@[expose] def blankCell (M : LinearBoundedAutomaton T) (a : T) (pos : CellPos) : CellData M :=
  ⟨a, pos, none, fun _ _ => none, none⟩

/-- Initial cell array encoding input word `w` with both heads at cell `0`. -/
@[expose] def initCells (M : LinearBoundedAutomaton T) (w : List T) : List (CellData M) :=
  w.zipIdx.map fun ⟨a, i⟩ =>
    let pos : CellPos :=
      if i = 0 then (if w.length = 1 then .both else .left)
      else if i + 1 = w.length then .right else .mid
    if i = 0 then initCell M a pos else blankCell M a pos

/-- Pure local transition of an input head inside a cell with boundary tag `pos`. -/
@[expose] def moveInHead (pos : CellPos) (loc : InHeadLoc) (move : SignType) :
    HeadStepOutcome InHeadLoc Unit :=
  match loc, move with
  | .leftBlank, .neg | .leftBlank, .zero => .stay .leftBlank
  | .leftBlank, .pos => .stay .leftEnd
  | .leftEnd, .neg => .stay .leftBlank
  | .leftEnd, .zero => .stay .leftEnd
  | .leftEnd, .pos => .stay .onCell
  | .onCell, .zero => .stay .onCell
  | .onCell, .neg => .stay (if pos.isLeft then .leftEnd else .leavingLeft)
  | .onCell, .pos => if pos.isRight then .stay .rightEnd else .carryRight ()
  | .rightEnd, .neg => .stay .onCell
  | .rightEnd, .zero => .stay .rightEnd
  | .rightEnd, .pos => .stay .rightBlank
  | .rightBlank, .neg => .stay .rightEnd
  | .rightBlank, .zero | .rightBlank, .pos => .stay .rightBlank
  | .leavingLeft, _ => .stay .leavingLeft

/-- Update a cell's work track at slot `(neg, r)` according to an optional tape write. -/
@[expose] noncomputable def updateTrack {K : ℕ} {α : Type*}
    (track : Bool → Fin K → Option α) (neg : Bool) (r : Fin K) (write : Option (Option α)) :
    Bool → Fin K → Option α :=
  open Classical in
  match write with
  | none => track
  | some v => fun b s => if b = neg ∧ s = r then v else track b s

/-- Pure local transition of a work head at track `neg`, slot `r` in a cell with tag `pos`. -/
@[expose] def moveWorkHead (K : ℕ) (hK : 0 < K) (pos : CellPos) (neg : Bool) (r : Fin K)
    (dir : SignType) : HeadStepOutcome (WorkHeadLoc K) Bool :=
  match dir with
  | .zero => .stay (.atSlot neg r)
  | .pos | .neg =>
    if neg == (dir == .neg) then
      if h : r.val + 1 < K then .stay (.atSlot neg ⟨r.val + 1, h⟩) else .carryRight neg
    else
      if h : 0 < r.val then .stay (.atSlot neg ⟨r.val - 1, by omega⟩)
      else if pos.isLeft then .stay (.atSlot (!neg) ⟨0, hK⟩)
      else .stay (.leavingLeft neg)

/-- Local input-head cell stepper checked against `inHeadValidPos` and `inHeadSymbol`. -/
@[expose] noncomputable def stepInCell (M : LinearBoundedAutomaton T) (orig : T) (pos : CellPos)
    (inSym : Option M.Symbol) (move : SignType) :
    InHeadLoc → Option (HeadStepOutcome InHeadLoc Unit) :=
  open Classical in fun
  | .leavingLeft => none
  | loc =>
    if inHeadValidPos pos loc ∧ inHeadSymbol M orig loc = inSym then
      some (moveInHead pos loc move)
    else none

/-- Local work-head cell stepper checked against the current work-track symbol. -/
@[expose] noncomputable def stepWorkCell (M : LinearBoundedAutomaton T) (pos : CellPos)
    (workSym : Option M.Symbol) (dir : SignType)
    (track : Bool → Fin (blockSize M) → Option M.Symbol) :
    WorkHeadLoc (blockSize M) → Option (HeadStepOutcome (WorkHeadLoc (blockSize M)) Bool) :=
  open Classical in fun
  | .leavingLeft _ => none
  | .atSlot neg r =>
    if track neg r = workSym then
      some (moveWorkHead (blockSize M) (blockSize_pos M) pos neg r dir)
    else none

/-- Local work-track update during the right sweep. -/
@[expose] noncomputable def stepWorkTrack (M : LinearBoundedAutomaton T)
    (write : Option (Option M.Symbol)) (seenWork : Bool)
    (track : Bool → Fin (blockSize M) → Option M.Symbol)
    (cur : Option (WorkHeadLoc (blockSize M))) :
    Bool → Fin (blockSize M) → Option M.Symbol :=
  if seenWork then track
  else match cur with
  | some (.atSlot neg r) => updateTrack track neg r write
  | _ => track

/-- Result of a local right-sweep update at one cell. -/
structure ScanRightRes (M : LinearBoundedAutomaton T) where
  /-- Updated cell state after applying the local right-sweep step. -/
  cell : CellData M
  /-- Whether the input head has now been seen on the right sweep. -/
  seenIn : Bool
  /-- Whether the work head has now been seen on the right sweep. -/
  seenWork : Bool
  /-- Outgoing head carries to deposit into the right neighbor cell. -/
  carry : Carry

/-- Result of a local left-sweep pickup at one cell. -/
structure ScanLeftRes (M : LinearBoundedAutomaton T) where
  /-- Updated cell state with any `leavingLeft` markers cleared. -/
  cell : CellData M
  /-- Outgoing head carries to deposit into the left neighbor cell. -/
  carry : Carry

/-- Combined local right-sweep update on one cell. -/
@[expose] noncomputable def scanRightLocal (M : LinearBoundedAutomaton T) (spec : StepSpec M)
    (seenIn seenWork : Bool) (d : CellData M) : Option (ScanRightRes M) := do
  let (inHead', seenIn', carryIn) ←
    stepHeadOpt seenIn d.inHead (stepInCell M d.orig d.pos spec.inSym spec.act.inputTape)
  let (workHead', seenWork', carryWork) ←
    stepHeadOpt seenWork d.workHead
      (stepWorkCell M d.pos spec.workSym (spec.act.workTapes 0).2 d.workTrack)
  let track' := stepWorkTrack M (spec.act.workTapes 0).1 seenWork d.workTrack d.workHead
  pure ⟨{ d with inHead := inHead', workTrack := track', workHead := workHead' },
    seenIn', seenWork', ⟨carryIn, carryWork⟩⟩

/-- Deposit incoming head carries into a neighbor cell at work slot `slot`. -/
@[expose] def depositCell (M : LinearBoundedAutomaton T) (slot : Fin (blockSize M))
    (carry : Carry) (d : CellData M) : Option (CellData M) := do
  let inHead' ← depositOpt (fun _ => .onCell) carry.inC d.inHead
  let workHead' ← depositOpt (fun neg => .atSlot neg slot) carry.workC d.workHead
  pure { d with inHead := inHead', workHead := workHead' }

/-- Local left-sweep pickup clearing any `leavingLeft` markers from cell `d`. -/
@[expose] def scanLeftLocal (M : LinearBoundedAutomaton T) (d : CellData M) : ScanLeftRes M :=
  let (inHead', carryIn) := scanLeftField inHeadExtract d.inHead
  let (workHead', carryWork) := scanLeftField workHeadExtract d.workHead
  ⟨{ d with inHead := inHead', workHead := workHead' }, ⟨carryIn, carryWork⟩⟩

/-! ### Grammar rules and noncontracting property -/

/-- Productions of the simulating noncontracting grammar for `M`. -/
inductive LbaRule (M : LinearBoundedAutomaton T) :
    Domino (Symbol T (LbaNT T M)) → Prop where
  | eps (h : M.Accepts []) : LbaRule M ⟨[.nonterminal .start], []⟩
  | genSingle (a : T) :
      LbaRule M ⟨[.nonterminal .start],
        [.nonterminal (.cell (some (.idle M.ntm.q₀ .empty)) (initCell M a .both))]⟩
  | genRight (a : T) :
      LbaRule M ⟨[.nonterminal .start],
        [.nonterminal .gen, .nonterminal (.cell none (blankCell M a .right))]⟩
  | genMid (a : T) :
      LbaRule M ⟨[.nonterminal .gen],
        [.nonterminal .gen, .nonterminal (.cell none (blankCell M a .mid))]⟩
  | genLeft (a : T) :
      LbaRule M ⟨[.nonterminal .gen],
        [.nonterminal (.cell (some (.idle M.ntm.q₀ .empty)) (initCell M a .left))]⟩
  | startStep (q : M.State) (spec : StepSpec M) (d : CellData M)
      (htr : M.ntm.Tr q spec.inSym (fun _ => spec.workSym) spec.act)
      (hL : d.pos.isLeft = true) :
      LbaRule M ⟨[.nonterminal (.cell (some (.idle q spec.out)) d)],
        [.nonterminal (.cell (some (.scanRight spec false false none)) d)]⟩
  | rightLocal (spec : StepSpec M) (seenIn seenWork : Bool) (d : CellData M) (res : ScanRightRes M)
      (hupd : scanRightLocal M spec seenIn seenWork d = some res) :
      LbaRule M
        ⟨[.nonterminal (.cell (some (.scanRight spec seenIn seenWork none)) d)],
          [.nonterminal (.cell (some (.scanRight spec res.seenIn res.seenWork (some res.carry)))
            res.cell)]⟩
  | rightMove (spec : StepSpec M) (seenIn seenWork : Bool) (carry : Carry)
      (d₁ d₂ d₂' : CellData M) (hR : d₁.pos.isRight = false)
      (hdep : depositCell M ⟨0, blockSize_pos M⟩ carry d₂ = some d₂') :
      LbaRule M ⟨[.nonterminal (.cell (some (.scanRight spec seenIn seenWork (some carry))) d₁),
          .nonterminal (.cell none d₂)],
        [.nonterminal (.cell none d₁),
         .nonterminal (.cell (some (.scanRight spec seenIn seenWork none)) d₂')]⟩
  | turnLeft (spec : StepSpec M) (d : CellData M) (hR : d.pos.isRight = true) :
      LbaRule M ⟨[.nonterminal (.cell (some (.scanRight spec true true (some Carry.empty))) d)],
        [.nonterminal (.cell (some (.scanLeft spec.act.state
          (outAppend M spec.out spec.act.output) none)) d)]⟩
  | leftLocal (q' : Option M.State) (out' : OutputSummary) (d : CellData M) :
      LbaRule M ⟨[.nonterminal (.cell (some (.scanLeft q' out' none)) d)],
        [.nonterminal (.cell (some (.scanLeft q' out' (some (scanLeftLocal M d).carry)))
          (scanLeftLocal M d).cell)]⟩
  | leftMove (q' : Option M.State) (out' : OutputSummary) (carry : Carry)
      (d₁ d₁' d₂ : CellData M) (hL : d₂.pos.isLeft = false)
      (hdep : depositCell M (lastSlot M) carry d₁ = some d₁') :
      LbaRule M ⟨[.nonterminal (.cell none d₁),
         .nonterminal (.cell (some (.scanLeft q' out' (some carry))) d₂)],
        [.nonterminal (.cell (some (.scanLeft q' out' none)) d₁'),
         .nonterminal (.cell none d₂)]⟩
  | finishContinue (q' : M.State) (out' : OutputSummary) (d : CellData M)
      (hL : d.pos.isLeft = true) :
      LbaRule M ⟨[.nonterminal (.cell (some (.scanLeft (some q') out' (some Carry.empty))) d)],
        [.nonterminal (.cell (some (.idle q' out')) d)]⟩
  | finishAccept (d : CellData M) (hL : d.pos.isLeft = true) :
      LbaRule M ⟨[.nonterminal (.cell (some (.scanLeft none .accept (some Carry.empty))) d)],
        [.nonterminal (.cell (some .cleanup) d)]⟩
  | cleanupStep (d₁ d₂ : CellData M) (hR : d₁.pos.isRight = false) :
      LbaRule M ⟨[.nonterminal (.cell (some .cleanup) d₁), .nonterminal (.cell none d₂)],
        [.terminal d₁.orig, .nonterminal (.cell (some .cleanup) d₂)]⟩
  | cleanupEnd (d : CellData M) (hR : d.pos.isRight = true) :
      LbaRule M ⟨[.nonterminal (.cell (some .cleanup) d)], [.terminal d.orig]⟩

theorem finite_lbaRule (M : LinearBoundedAutomaton T) :
    Set.Finite {d : Domino (Symbol T (LbaNT T M)) | LbaRule M d} := by
  have : Finite T := M.finiteInput
  have : Finite (LbaNT T M) := finite_lbaNT M
  have : Finite (Symbol T (LbaNT T M)) := Finite.of_injective
    (fun s : Symbol T (LbaNT T M) =>
      match s with | .terminal a => Sum.inl a | .nonterminal n => Sum.inr n)
    (fun x y h => by cases x <;> cases y <;> simp_all)
  let encShort : List (Symbol T (LbaNT T M)) →
      Unit ⊕ Symbol T (LbaNT T M) ⊕ (Symbol T (LbaNT T M) × Symbol T (LbaNT T M))
    | [] => .inl () | [x] => .inr (.inl x) | [x, y] => .inr (.inr (x, y)) | _ => .inl ()
  have hlen : ∀ d, LbaRule M d → d.top.length ≤ 2 ∧ d.bottom.length ≤ 2 := fun d hd => by
    cases hd <;> simp
  have hshort : ∀ xs ys, xs.length ≤ 2 → ys.length ≤ 2 → encShort xs = encShort ys → xs = ys := by
    intro xs ys hx hy heq
    rcases xs with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨_, _⟩⟩⟩ <;>
      rcases ys with _ | ⟨y₁, _ | ⟨y₂, _ | ⟨_, _⟩⟩⟩ <;>
      simp_all [encShort]
  refine Set.Finite.of_finite_image
    (f := fun d : Domino (Symbol T (LbaNT T M)) => (encShort d.top, encShort d.bottom))
    (Set.toFinite _) fun ⟨_, _⟩ hd₁ ⟨_, _⟩ hd₂ h => ?_
  simp only [Prod.mk.injEq] at h
  exact congrArg₂ Domino.mk
    (hshort _ _ (hlen _ hd₁).1 (hlen _ hd₂).1 h.1)
    (hshort _ _ (hlen _ hd₁).2 (hlen _ hd₂).2 h.2)

/-- The finite phrase-structure grammar simulating `M`. -/
@[reducible, expose] noncomputable def lbaGrammar (M : LinearBoundedAutomaton T) :
    PhraseStructureGrammar T :=
  open Classical in
  { NT := LbaNT T M
    initial := .start
    rules := (finite_lbaRule M).toFinset
    hasNonterminal := fun d hd => by
      have hr : LbaRule M d := by simpa [Set.Finite.mem_toFinset] using hd
      cases hr <;> exact ⟨_, List.mem_cons_self⟩ }

theorem mem_lbaGrammar_rules {M : LinearBoundedAutomaton T}
    {d : Domino (Symbol T (LbaNT T M))} :
    d ∈ (lbaGrammar M).rules ↔ LbaRule M d := by
  classical
  simp [lbaGrammar, Set.Finite.mem_toFinset]

theorem lbaGrammar_isNoncontracting (M : LinearBoundedAutomaton T) :
    (lbaGrammar M).IsNoncontracting := by
  refine ⟨fun d hd => ?_, fun _ d hd => ?_⟩
  · rw [mem_lbaGrammar_rules] at hd
    cases hd
    · exact Or.inr ⟨rfl, rfl⟩
    all_goals exact Or.inl (by simp)
  · rw [mem_lbaGrammar_rules] at hd
    cases hd <;> simp

/-! ### Cell array representation, `ValidCells`, and token-position API -/

section CellArrays

variable {M : LinearBoundedAutomaton T}

/-- Sentential form encoding cell array `cells` with a single token `tok` at index `idx`. -/
@[expose] def cellsWithToken (cells : List (CellData M)) (idx : ℕ) (tok : Token M) :
    List (Symbol T (LbaNT T M)) :=
  cells.zipIdx.map fun ⟨d, i⟩ =>
    Symbol.nonterminal (.cell (if i = idx then some tok else none) d)

/-- Sentential form fragment of token-free cells. -/
@[expose] def cellSyms (cells : List (CellData M)) : List (Symbol T (LbaNT T M)) :=
  cells.map fun d => .nonterminal (.cell none d)

/-- Boundary tags of `cells` match index `0` (`isLeft`) and `cells.length - 1` (`isRight`). -/
@[expose] def PosValid (cells : List (CellData M)) : Prop :=
  ∀ (i : ℕ) (hi : i < cells.length),
    cells[i].pos.isLeft = decide (i = 0) ∧
    cells[i].pos.isRight = decide (i + 1 = cells.length)

/-- Well-formedness metadata of a nonempty cell array encoding input word `w`. -/
structure ValidCells (M : LinearBoundedAutomaton T) (w : List T)
    (cells : List (CellData M)) : Prop where
  orig : cells.map CellData.orig = w
  nonempty : 1 ≤ cells.length
  posValid : PosValid cells

@[simp] theorem length_cellsWithToken (cells : List (CellData M)) (idx : ℕ) (tok : Token M) :
    (cellsWithToken cells idx tok).length = cells.length := by
  simp [cellsWithToken]

theorem getElem_cellsWithToken (cells : List (CellData M)) (idx : ℕ) (tok : Token M)
    {i : ℕ} (hi : i < cells.length) :
    (cellsWithToken cells idx tok)[i]'(by simpa using hi) =
      Symbol.nonterminal (.cell (if i = idx then some tok else none) cells[i]) := by
  simp [cellsWithToken]

@[simp] theorem length_cellSyms (cells : List (CellData M)) :
    (cellSyms cells).length = cells.length :=
  List.length_map _

variable {w : List T} {cells : List (CellData M)}

theorem ValidCells.length_eq (h : ValidCells M w cells) : cells.length = w.length := by
  simpa using congrArg List.length h.orig

theorem ValidCells.getElem_orig (h : ValidCells M w cells) {i : ℕ} (hi : i < cells.length) :
    cells[i].orig = w[i]'(h.length_eq ▸ hi) := by
  simp [← h.orig]

theorem ValidCells.take_add_one_map_terminal (h : ValidCells M w cells) {m : ℕ}
    (hm : m < cells.length) :
    (w.take (m + 1)).map (Symbol.terminal (N := LbaNT T M)) =
      (w.take m).map Symbol.terminal ++ [.terminal cells[m].orig] := by
  simp only [List.take_add_one, List.getElem?_eq_getElem (h.length_eq ▸ hm), h.getElem_orig hm,
    Option.toList_some, List.map_append, List.map_singleton]

theorem PosValid.isLeft_eq_true_iff (hpv : PosValid cells) {i : ℕ} (hi : i < cells.length) :
    cells[i].pos.isLeft = true ↔ i = 0 := by
  rw [(hpv i hi).1, decide_eq_true_eq]

theorem PosValid.isRight_eq_true_iff (hpv : PosValid cells) {i : ℕ} (hi : i < cells.length) :
    cells[i].pos.isRight = true ↔ i + 1 = cells.length := by
  rw [(hpv i hi).2, decide_eq_true_eq]

theorem PosValid.isLeft_eq_false_iff (hpv : PosValid cells) {i : ℕ} (hi : i < cells.length) :
    cells[i].pos.isLeft = false ↔ 0 < i := by
  rw [(hpv i hi).1, decide_eq_false_iff_not]
  omega

theorem PosValid.isRight_eq_false_iff (hpv : PosValid cells) {i : ℕ} (hi : i < cells.length) :
    cells[i].pos.isRight = false ↔ i + 1 < cells.length := by
  rw [(hpv i hi).2, decide_eq_false_iff_not]
  omega

theorem ValidCells.set (h : ValidCells M w cells) {m : ℕ} (hm : m < cells.length)
    {d' : CellData M} (horig : d'.orig = cells[m].orig) (hpos : d'.pos = cells[m].pos) :
    ValidCells M w (cells.set m d') where
  orig := by
    have hm' : m < (cells.map CellData.orig).length := by simpa using hm
    rw [List.map_set, horig, ← List.getElem_map (f := CellData.orig) (h := hm'),
      List.set_getElem_self hm', h.orig]
  nonempty := by simpa using h.nonempty
  posValid := fun i hi => by
    have hi' : i < cells.length := List.length_set ▸ hi
    rw [List.length_set, getElem_set_field_eq CellData.pos hm hpos hi']
    exact h.posValid i hi'

private theorem cellsWithToken_eq_split (cells : List (CellData M)) {idx : ℕ}
    (hidx : idx < cells.length) (tok : Token M) :
    cellsWithToken cells idx tok =
      cellSyms (cells.take idx) ++ [.nonterminal (.cell (some tok) cells[idx])] ++
        cellSyms (cells.drop (idx + 1)) := by
  refine List.ext_getElem (by
    simp only [length_cellsWithToken, List.length_append, length_cellSyms, List.length_take,
      List.length_singleton, List.length_drop]
    omega) fun i hi _ => ?_
  rw [length_cellsWithToken] at hi
  rw [getElem_cellsWithToken cells idx tok hi]
  simp only [cellSyms, List.getElem_append, List.length_append, List.length_map, List.length_take,
    List.length_singleton, List.getElem_map, List.getElem_take, List.getElem_drop,
    List.getElem_singleton]
  grind

private theorem cellsWithToken_set_same_eq (cells : List (CellData M)) {idx : ℕ}
    (hidx : idx < cells.length) (tok₂ : Token M) (d' : CellData M) :
    cellSyms (cells.take idx) ++ [.nonterminal (.cell (some tok₂) d')] ++
        cellSyms (cells.drop (idx + 1)) =
      cellsWithToken (cells.set idx d') idx tok₂ := by
  rw [cellsWithToken_eq_split (cells.set idx d') (by simpa using hidx) tok₂,
    List.take_set_of_le (le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _),
    List.getElem_set_self]

private theorem cellsWithToken_set_right_eq (cells : List (CellData M)) {idx : ℕ}
    (hidx1 : idx + 1 < cells.length) (tok₂ : Token M) (d₂' : CellData M) :
    cellSyms (cells.take idx) ++ [.nonterminal (.cell none cells[idx]),
        .nonterminal (.cell (some tok₂) d₂')] ++ cellSyms (cells.drop (idx + 2)) =
      cellsWithToken (cells.set (idx + 1) d₂') (idx + 1) tok₂ := by
  rw [cellsWithToken_eq_split (cells.set (idx + 1) d₂') (by simpa using hidx1) tok₂,
    List.take_add_one,
    List.getElem?_eq_getElem (by simpa using (show idx < cells.length by omega)),
    List.take_set_of_le (Nat.le_succ _), List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)),
    List.getElem_set_self, List.drop_set_of_lt (Nat.lt_succ_self _)]
  simp only [cellSyms, Option.toList_some, List.map_append, List.map_singleton,
    List.append_assoc, List.cons_append, List.nil_append]

private theorem cellsWithToken_set_left_eq (cells : List (CellData M)) {m : ℕ}
    (hm1 : m + 1 < cells.length) (tok₂ : Token M) (d₁' : CellData M) :
    cellSyms (cells.take m) ++ [.nonterminal (.cell (some tok₂) d₁'),
        .nonterminal (.cell none cells[m + 1])] ++ cellSyms (cells.drop (m + 2)) =
      cellsWithToken (cells.set m d₁') m tok₂ := by
  rw [cellsWithToken_eq_split (cells.set m d₁') (List.length_set.symm ▸ Nat.lt_of_succ_lt hm1) tok₂,
    List.drop_eq_getElem_cons (l := cells.set m d₁') (by simpa using hm1),
    List.take_set_of_le (le_refl _),
    List.getElem_set_self, List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_succ_self _)),
    List.drop_set_of_lt (by omega)]
  simp only [cellSyms, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]

theorem cellsWithToken_drop_zero (cells : List (CellData M)) {m : ℕ} (hm : m < cells.length)
    (tok : Token M) :
    cellsWithToken (cells.drop m) 0 tok =
      .nonterminal (.cell (some tok) cells[m]) :: cellSyms (cells.drop (m + 1)) := by
  rw [cellsWithToken_eq_split (cells.drop m) (List.length_drop ▸ Nat.sub_pos_of_lt hm) tok]
  simp [cellSyms, List.drop_drop]

theorem cellsWithToken_initCells_cons_append (a : T) (mid : List T) (b : T) :
    cellsWithToken (initCells M (a :: (mid ++ [b]))) 0 (.idle M.ntm.q₀ .empty) =
      .nonterminal (.cell (some (.idle M.ntm.q₀ .empty)) (initCell M a .left)) ::
        (mid.map (fun c => .nonterminal (.cell none (blankCell M c .mid))) ++
          [.nonterminal (.cell none (blankCell M b .right))]) := by
  refine List.ext_getElem (by simp [initCells]) fun i hi _ => ?_
  simp only [initCells, cellsWithToken, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  cases i with
  | zero => simp
  | succ i' =>
    have hi' : i' ≤ mid.length := by
      simp [initCells] at hi
      omega
    simp only [List.getElem_cons_succ, List.getElem_append, List.length_map, List.getElem_map,
      List.getElem_singleton]
    grind

/-! ### Grammar-step production wrappers and token-uniqueness matching -/

theorem produces_cell_same (cells : List (CellData M)) {idx : ℕ} (hidx : idx < cells.length)
    (tok₁ tok₂ : Token M) (d' : CellData M)
    (hr : LbaRule M ⟨[.nonterminal (.cell (some tok₁) cells[idx])],
      [.nonterminal (.cell (some tok₂) d')]⟩) :
    (lbaGrammar M).Produces (cellsWithToken cells idx tok₁)
      (cellsWithToken (cells.set idx d') idx tok₂) :=
  ⟨cellSyms (cells.take idx), _, cellSyms (cells.drop (idx + 1)),
    mem_lbaGrammar_rules.mpr hr, cellsWithToken_eq_split cells hidx tok₁,
    (cellsWithToken_set_same_eq cells hidx tok₂ d').symm⟩

theorem produces_cell_same_self (cells : List (CellData M)) {idx : ℕ} (hidx : idx < cells.length)
    (tok₁ tok₂ : Token M)
    (hr : LbaRule M ⟨[.nonterminal (.cell (some tok₁) cells[idx])],
      [.nonterminal (.cell (some tok₂) cells[idx])]⟩) :
    (lbaGrammar M).Produces (cellsWithToken cells idx tok₁)
      (cellsWithToken cells idx tok₂) := by
  simpa [List.set_getElem_self hidx] using produces_cell_same cells hidx tok₁ tok₂ cells[idx] hr

theorem produces_cell_right (cells : List (CellData M)) {idx : ℕ} (hidx : idx + 1 < cells.length)
    (tok₁ tok₂ : Token M) (d₂' : CellData M)
    (hr : LbaRule M ⟨[.nonterminal (.cell (some tok₁) cells[idx]),
        .nonterminal (.cell none cells[idx + 1])],
      [.nonterminal (.cell none cells[idx]), .nonterminal (.cell (some tok₂) d₂')]⟩) :
    (lbaGrammar M).Produces (cellsWithToken cells idx tok₁)
      (cellsWithToken (cells.set (idx + 1) d₂') (idx + 1) tok₂) := by
  refine ⟨cellSyms (cells.take idx), _, cellSyms (cells.drop (idx + 2)),
    mem_lbaGrammar_rules.mpr hr, ?_, (cellsWithToken_set_right_eq cells hidx tok₂ d₂').symm⟩
  rw [cellsWithToken_eq_split cells (by omega) tok₁, List.drop_eq_getElem_cons hidx]
  simp only [cellSyms, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]

theorem produces_cell_left (cells : List (CellData M)) {idx : ℕ} (hidx0 : 0 < idx)
    (hidx : idx < cells.length) (tok₁ tok₂ : Token M) (d₁' : CellData M)
    (hr : LbaRule M ⟨[.nonterminal (.cell none (cells[idx - 1]'(by omega))),
        .nonterminal (.cell (some tok₁) cells[idx])],
      [.nonterminal (.cell (some tok₂) d₁'), .nonterminal (.cell none cells[idx])]⟩) :
    (lbaGrammar M).Produces (cellsWithToken cells idx tok₁)
      (cellsWithToken (cells.set (idx - 1) d₁') (idx - 1) tok₂) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hidx0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hr ⊢
  refine ⟨cellSyms (cells.take m), _, cellSyms (cells.drop (m + 2)),
    mem_lbaGrammar_rules.mpr hr, ?_, (cellsWithToken_set_left_eq cells hidx tok₂ d₁').symm⟩
  rw [cellsWithToken_eq_split cells hidx tok₁, List.take_add_one,
    List.getElem?_eq_getElem (by omega)]
  simp only [cellSyms, Option.toList_some, List.map_append, List.map_singleton,
    List.append_assoc, List.cons_append, List.nil_append]

private theorem cellsWithToken_split_of_eq {idx : ℕ} (hidx : idx < cells.length)
    {tok tok' : Token M} {d : CellData M} {a b : List (Symbol T (LbaNT T M))}
    (heq : cellsWithToken cells idx tok = a ++ [.nonterminal (.cell (some tok') d)] ++ b) :
    a.length = idx ∧ tok' = tok ∧ d = cells[idx] ∧
      a = cellSyms (cells.take idx) ∧ b = cellSyms (cells.drop (idx + 1)) := by
  have haLt : a.length < cells.length := by
    have := congrArg List.length heq
    simp at this
    omega
  have hget := congrArg (·[a.length]?) heq
  rw [List.getElem?_eq_getElem (by simpa using haLt), getElem_cellsWithToken cells idx tok haLt,
    List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl] at hget
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Symbol.nonterminal.injEq,
    LbaNT.cell.injEq] at hget
  have haIdx : a.length = idx := by
    by_contra hne
    simp [hne] at hget
  subst haIdx
  simp only [↓reduceIte, Option.some.injEq] at hget
  rcases hget with ⟨rfl, rfl⟩
  rw [cellsWithToken_eq_split cells hidx tok, List.append_assoc, List.append_assoc] at heq
  obtain ⟨haEq, htail⟩ := List.append_inj heq
    (by simp [Nat.min_eq_left (Nat.le_of_lt haLt)])
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at htail
  exact ⟨rfl, rfl, rfl, haEq.symm, htail.symm⟩

theorem cellsWithToken_match_one {idx : ℕ} (hidx : idx < cells.length) {tok tok' : Token M}
    {p s : List (Symbol T (LbaNT T M))} {d : CellData M}
    (heq : cellsWithToken cells idx tok = p ++ [.nonterminal (.cell (some tok') d)] ++ s) :
    p.length = idx ∧ tok' = tok ∧ d = cells[idx] ∧
      ∀ (tok₂ : Token M) (d' : CellData M),
        p ++ [.nonterminal (.cell (some tok₂) d')] ++ s =
          cellsWithToken (cells.set idx d') idx tok₂ := by
  obtain ⟨hpIdx, htok, hd, hpEq, hsEq⟩ := cellsWithToken_split_of_eq hidx heq
  exact ⟨hpIdx, htok, hd, fun tok₂ d' =>
    hpEq ▸ hsEq ▸ cellsWithToken_set_same_eq cells hidx tok₂ d'⟩

theorem cellsWithToken_match_right {idx : ℕ} (hidx : idx < cells.length) {tok tok' : Token M}
    {p s : List (Symbol T (LbaNT T M))} {d₁ d₂ : CellData M}
    (heq : cellsWithToken cells idx tok =
      p ++ [.nonterminal (.cell (some tok') d₁), .nonterminal (.cell none d₂)] ++ s) :
    p.length = idx ∧ ∃ hidx1 : idx + 1 < cells.length, tok' = tok ∧ d₁ = cells[idx] ∧
      d₂ = cells[idx + 1]'hidx1 ∧ s = cellSyms (cells.drop (idx + 2)) ∧
      ∀ (tok₂ : Token M) (d₂' : CellData M),
        p ++ [.nonterminal (.cell none d₁), .nonterminal (.cell (some tok₂) d₂')] ++ s =
          cellsWithToken (cells.set (idx + 1) d₂') (idx + 1) tok₂ := by
  obtain ⟨hpIdx, htok, hd1, hpEq, hsEq⟩ := cellsWithToken_split_of_eq hidx
    (b := .nonterminal (.cell none d₂) :: s) (by simpa [List.append_assoc] using heq)
  have hidx1 : idx + 1 < cells.length := by
    have := congrArg List.length hsEq
    simp at this
    omega
  rw [List.drop_eq_getElem_cons hidx1] at hsEq
  simp only [cellSyms, List.map_cons, List.cons.injEq, Symbol.nonterminal.injEq,
    LbaNT.cell.injEq, true_and] at hsEq
  refine ⟨hpIdx, hidx1, htok, hd1, hsEq.1, hsEq.2, fun tok₂ d₂' => ?_⟩
  rw [hpEq, hsEq.2, hd1]
  exact cellsWithToken_set_right_eq cells hidx1 tok₂ d₂'

theorem cellsWithToken_match_left {idx : ℕ} (hidx : idx < cells.length) {tok tok' : Token M}
    {p s : List (Symbol T (LbaNT T M))} {d₁ d₂ : CellData M}
    (heq : cellsWithToken cells idx tok =
      p ++ [.nonterminal (.cell none d₁), .nonterminal (.cell (some tok') d₂)] ++ s) :
    0 < idx ∧ tok' = tok ∧ d₁ = cells[idx - 1]'(by omega) ∧ d₂ = cells[idx] ∧
      ∀ (tok₂ : Token M) (d₁' : CellData M),
        p ++ [.nonterminal (.cell (some tok₂) d₁'), .nonterminal (.cell none d₂)] ++ s =
          cellsWithToken (cells.set (idx - 1) d₁') (idx - 1) tok₂ := by
  obtain ⟨hp1Idx, htok, hd2, hpEq, hsEq⟩ := cellsWithToken_split_of_eq hidx
    (a := p ++ [.nonterminal (.cell none d₁)]) (by simpa [List.append_assoc] using heq)
  simp only [List.length_append, List.length_singleton] at hp1Idx
  subst hp1Idx
  rw [List.take_add_one, List.getElem?_eq_getElem (by omega)] at hpEq
  simp only [cellSyms, Option.toList_some, List.map_append, List.map_singleton] at hpEq
  obtain ⟨hpEq', hd1Eq⟩ := List.append_inj hpEq
    (by simp [Nat.min_eq_left (show p.length ≤ cells.length by omega)])
  simp only [List.cons.injEq, Symbol.nonterminal.injEq, LbaNT.cell.injEq, true_and,
    and_true] at hd1Eq
  refine ⟨Nat.succ_pos _, htok, by simpa using hd1Eq, hd2, fun tok₂ d₁' => ?_⟩
  simp only [Nat.add_sub_cancel]
  conv_lhs => rw [hpEq', hsEq, hd2]
  exact cellsWithToken_set_left_eq cells hidx tok₂ d₁'

theorem lbaRule_token_contradiction {m : ℕ} {tok : Token M}
    {p s : List (Symbol T (LbaNT T M))} {d : Domino (Symbol T (LbaNT T M))}
    (hd : LbaRule M d) (heq : cellsWithToken cells m tok = p ++ d.top ++ s)
    (hno : ∀ d₀, .nonterminal (.cell (some tok) d₀) ∉ d.top) : False := by
  have hmem : ∀ x ∈ d.top, x ∈ cellsWithToken cells m tok := fun x hx =>
    heq ▸ List.mem_append_left _ (List.mem_append_right _ hx)
  have htok : ∀ {t : Token M} {d₀ : CellData M},
      Symbol.nonterminal (LbaNT.cell (some t) d₀) ∈ d.top → False := fun {t d₀} hx => by
    obtain ⟨⟨_, i⟩, -, hi⟩ := List.mem_map.mp (hmem _ hx)
    dsimp only at hi
    split_ifs at hi with hEq
    · cases hi
      exact hno d₀ hx
    · cases hi
  cases hd with
  | eps _ | genSingle _ | genRight _ | genMid _ | genLeft _ =>
    have := hmem _ List.mem_cons_self
    simp [cellsWithToken] at this
  | leftMove _ _ _ _ _ _ _ _ => exact htok (List.mem_cons_of_mem _ List.mem_cons_self)
  | _ => exact htok List.mem_cons_self

end CellArrays

end Cslib.LBAToGrammar.Internal
