/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Algebra.BigOperators.Fin

/-!
# Boundary-Safe Halting Normal Form for Lange–McKenzie–Tapp

Builds the base normal form underlying the space-optimal reversible simulation of
[LangeMcKenzieTapp2000]:

1. `padOneTape` pads any `k`-tape `MultiTapeTM` to `k + 1` work tapes by appending an untouched
   blank tape (`padOneTape_spec`), guaranteeing at least one work tape so index `0` and
   `Fin.last k` exist.
2. `paddedBoundaryTM` wraps a `K`-tape decider with a boundary-aware state space `PaddedBdState`
   that tracks the input-head boundary zone (`bd : Fin 3`), starts from a fresh zero-in-degree
   state `.init`, and absorbs halting into self-looping `.halt ans bd` states with zero head
   movement (`paddedBoundaryTM_sim_M`).
3. The weak boundary invariant `BdWeakQ` is preserved both forward (`bdWeakQ_forward`) and
   backward (`bdWeakQ_backward`) across every locally consistent local transition record
   `LmtStep`, guaranteeing unconditional non-clamping of input-head moves.
4. `inSteps` and `stepIdx` enumerate the incoming `LmtStep`s targeting each `PaddedBdState`.

## Main definitions

* `Cslib.Complexity.LangeMcKenzieTapp.padOneTape`: appends one untouched blank work tape.
* `Cslib.Complexity.LangeMcKenzieTapp.PaddedBdState`, `paddedBoundaryTr`, `paddedBoundaryTM`:
  boundary-aware halting normal form.
* `Cslib.Complexity.LangeMcKenzieTapp.BoundaryZoneMatches`, `PaddedBdInv`, `BdWeakQ`:
  input-head boundary invariants.
* `Cslib.Complexity.LangeMcKenzieTapp.LmtStep`, `BackwardSafe`: locally consistent transition
  records and backward boundary-safety certificates.
* `Cslib.Complexity.LangeMcKenzieTapp.inSteps`, `stepIdx`: canonical enumeration of incoming
  local transitions.

## Main results

* `Cslib.Complexity.LangeMcKenzieTapp.padOneTape_spec`
* `Cslib.Complexity.LangeMcKenzieTapp.paddedBoundaryTM_sim_M`
* `Cslib.Complexity.LangeMcKenzieTapp.bdWeakQ_forward`
* `Cslib.Complexity.LangeMcKenzieTapp.bdWeakQ_backward`

## Implementation notes

* `LmtStep` is a `structure` with named fields (`state`, `input`, `work`, `inpOk`) rather than a
  nested product subtype, and `BackwardSafe` / `BoundaryZoneMatches` are `Prop`-valued structures
  so downstream reversibility and Euler-tour proofs project by semantic field names.
* `paddedBoundaryRunNext` factors out the boundary-zone state transition shared by
  `paddedBoundaryTr`, `bdWeakQ_forward`, and `bdWeakQ_backward`.

## References

* [K.-J. Lange, P. McKenzie, A. Tapp, *Reversible Space Equals Deterministic Space*, JCSS
  60(2):354–367, 2000][LangeMcKenzieTapp2000]
-/

public section

namespace Cslib.Complexity.LangeMcKenzieTapp

open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Padding to `k + 1` work tapes -/

section PadOneTape

variable {k : ℕ} {State : Type*}

/-- Pad a `k`-tape `MultiTapeTM` to `k + 1` work tapes by appending one untouched blank tape. -/
noncomputable def padOneTape (M : MultiTapeTM k Bool State) : MultiTapeTM (k + 1) Bool State :=
  ofTr M.q₀ fun q inp w =>
    let act := M.tr q inp (fun i => w i.castSucc)
    { inputTape := act.inputTape
      workTapes := Fin.lastCases (none, (0 : SignType)) act.workTapes
      output := act.output
      state := act.state }

private theorem padOneTape_runFrom (M : MultiTapeTM k Bool State) (input : List Bool) (n : ℕ) :
    (padOneTape M).runFrom ((padOneTape M).initCfg input) n =
      Cfg.mk (M.runFrom (M.initCfg input) n).state
        (M.runFrom (M.initCfg input) n).inputPos
        (Fin.lastCases (fun _ => none) (M.runFrom (M.initCfg input) n).workTapes)
        (Fin.lastCases 0 (M.runFrom (M.initCfg input) n).workTapePos)
        (M.runFrom (M.initCfg input) n).output := by
  let P := padOneTape M
  induction n with
  | zero =>
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext i z
      induction i using Fin.lastCases <;> simp [runFrom, Cfg.init]
    · funext i
      induction i using Fin.lastCases <;> simp [runFrom, Cfg.init]
  | succ n ih =>
    rw [runFrom_succ, ih, runFrom_succ]
    set cm := M.runFrom (M.initCfg input) n
    cases hst : cm.state with
    | none => rw [step_of_halt rfl, step_of_halt hst, hst]
    | some q =>
      rw [step_of_state (q := q) rfl, step_of_state hst]
      have hin : (Cfg.mk (some q) cm.inputPos (Fin.lastCases (fun _ => none) cm.workTapes)
          (Fin.lastCases 0 cm.workTapePos) cm.output).inputSymbol = cm.inputSymbol := by
        simp only [Cfg.inputSymbol_eq_inputAt]
      have hw : (fun i : Fin k => (Cfg.mk (some q) cm.inputPos
          (Fin.lastCases (fun _ => none) cm.workTapes)
          (Fin.lastCases 0 cm.workTapePos) cm.output).workTapeSymbols i.castSucc) =
          cm.workTapeSymbols :=
        funext fun i => by simp only [Cfg.workTapeSymbols, Fin.lastCases_castSucc]
      simp only [padOneTape, tr_ofTr, hin, hw]
      refine Cfg.ext rfl rfl ?_ ?_ rfl
      · funext i z
        rw [Action.apply_workTapes_eq_ite]
        induction i using Fin.lastCases with
        | last => simp only [Fin.lastCases_last, Option.getD_none, ite_self]
        | cast j => simp only [Fin.lastCases_castSucc, Action.apply_workTapes_eq_ite]
      · funext i
        induction i using Fin.lastCases <;> simp [Action.apply_workTapePos]

/-- `padOneTape M` computes the same output in the same time and at most `s + 1` work cells. -/
theorem padOneTape_spec (M : MultiTapeTM k Bool State) {input out : List Bool} {t s : ℕ}
    (h : M.ComputesInTimeAndSpace input out t s) :
    (padOneTape M).ComputesInTimeAndSpace input out t (s + 1) := by
  let P := padOneTape M
  have hrun := padOneTape_runFrom M input
  rw [computesInTimeAndSpace_iff_exists_runPath]
  obtain ⟨hM_halt, hM_out⟩ := runFrom_output_eq_of_halted M h
  obtain ⟨_, _, hM_sp⟩ := h
  let p := MultiTapeNTM.RunPath.ofDeterministic P (P.initCfg input) t
  refine ⟨p, rfl,
    by simpa only [p, P, MultiTapeNTM.RunPath.last_ofDeterministic, hrun] using hM_halt,
    by simpa only [p, P, MultiTapeNTM.RunPath.last_ofDeterministic, hrun] using hM_out, le_rfl, ?_⟩
  let q := MultiTapeNTM.ComputationPath.ofDeterministic M input t
  let S : Fin (k + 1) → Finset ℤ :=
    Fin.lastCases {0} (fun i => MultiTapeNTM.RunPath.visitedByTapeHead q.toRunPath i)
  have hsp : p.space ≤ ∑ i : Fin (k + 1), (S i).card :=
    MultiTapeNTM.RunPath.space_le_sum_card p fun _ ⟨idx, hidx⟩ i => by
      subst hidx
      change (P.runFrom (P.initCfg input) idx.val).workTapePos i ∈ S i
      rw [hrun]
      induction i using Fin.lastCases with
      | last => simp [S]
      | cast j =>
        simp only [S, Fin.lastCases_castSucc, MultiTapeNTM.RunPath.mem_visitedByTapeHead]
        exact ⟨q.toRunPath idx, ⟨idx, rfl⟩, rfl⟩
  rw [Fin.sum_univ_castSucc] at hsp
  have hq_le : q.space ≤ s := hM_sp q
  simp only [S, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.card_singleton] at hsp
  change p.space ≤ q.space + 1 at hsp
  omega

end PadOneTape

/-! ### Cyclic marker permutations -/

section CycleOptBool

/-- Cyclic permutation of `Option Bool` (`none ↦ some true ↦ some false ↦ none`). -/
@[expose] def cycleOptBool : Option Bool → Option Bool
  | none => some true
  | some true => some false
  | some false => none

/-- Inverse cyclic permutation (`some true ↦ none ↦ some false ↦ some true`). -/
@[expose] def cycleOptBoolInv : Option Bool → Option Bool
  | some true => none
  | none => some false
  | some false => some true

@[simp] theorem cycleOptBool_none : cycleOptBool none = some true := rfl

@[simp] theorem cycleOptBoolInv_none : cycleOptBoolInv none = some false := rfl

@[simp] theorem cycleOptBoolInv_cycleOptBool (x : Option Bool) :
    cycleOptBoolInv (cycleOptBool x) = x := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

@[simp] theorem cycleOptBool_cycleOptBoolInv (x : Option Bool) :
    cycleOptBool (cycleOptBoolInv x) = x := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

end CycleOptBool

/-! ### Boundary-safe halting normal form -/

/-- Control state of the boundary-aware padded normal form `paddedBoundaryTM`: tracks the input
boundary zone `bd : Fin 3`, has a fresh zero-in-degree initial state `.init`, and absorbs halting
into `.halt ans bd` with zero head movement. -/
inductive PaddedBdState (State : Type*) where
  /-- Fresh zero-in-degree initial state before entering `M.q₀`. -/
  | init
  /-- Active simulation of state `q` in input-head boundary zone `bd` with output tag `outTag`. -/
  | run (q : State) (bd : Fin 3) (outTag : Fin 3)
  /-- Boundary-probe state after stepping left (`dir = false`) or right (`dir = true`) from
  zone `1`. -/
  | checkBd (q : State) (dir : Bool) (outTag : Fin 3)
  /-- Absorbing halting state recording the binary decision `ans` and boundary zone `bd`. -/
  | halt (ans : Bool) (bd : Fin 3)
  deriving DecidableEq

noncomputable instance instFintypePaddedBdState {State : Type*} [Fintype State] :
    Fintype (PaddedBdState State) :=
  Fintype.ofEquiv
    (Unit ⊕ ((State × Fin 3 × Fin 3) ⊕ ((State × Bool × Fin 3) ⊕ (Bool × Fin 3))))
    { toFun := fun
        | .inl () => .init
        | .inr (.inl (q, b, o)) => .run q b o
        | .inr (.inr (.inl (q, d, o))) => .checkBd q d o
        | .inr (.inr (.inr (a, b))) => .halt a b
      invFun := fun
        | .init => .inl ()
        | .run q b o => .inr (.inl (q, b, o))
        | .checkBd q d o => .inr (.inr (.inl (q, d, o)))
        | .halt a b => .inr (.inr (.inr (a, b)))
      left_inv := fun x => by rcases x with ⟨⟩ | ⟨q, b, o⟩ | ⟨q, d, o⟩ | ⟨a, b⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Next control state of `paddedBoundaryTr` from `.run _ bd _` after a live step of `M`
producing state `q'`, output tag `out'`, and clamped input move `d`. -/
@[expose] def paddedBoundaryRunNext {State : Type*} (q' : State) (bd out' : Fin 3)
    (d : SignType) : PaddedBdState State :=
  if bd = 0 then
    if d = .pos then .run q' 1 out' else .run q' 0 out'
  else if bd = 2 then
    if d = .neg then .run q' 1 out' else .run q' 2 out'
  else
    match d with
    | .zero => .run q' 1 out'
    | .neg => .checkBd q' false out'
    | .pos => .checkBd q' true out'

section PaddedBoundarySim

variable {K : ℕ} {State : Type*}

/-- Boundary-aware padded transition function simulating `M` on non-empty inputs with zero head
movement on halting and self-looping `.halt ans bd` states. -/
@[expose] noncomputable def paddedBoundaryTr (M : MultiTapeTM K Bool State) :
    PaddedBdState State → Option Bool → (Fin K → Option Bool) →
      Action K Bool (PaddedBdState State)
  | .init, _, _ =>
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := some (.run M.q₀ 1 0) }
  | .run q bd outTag, inp, w =>
    let act := M.tr q inp w
    let out' := stepDecOutTag outTag act.output
    match act.state with
    | none =>
      { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
        state := some (.halt (decide (out' = 1)) bd) }
    | some q' =>
      let d := clampInputMove bd act.inputTape
      { inputTape := d
        workTapes := act.workTapes
        output := none
        state := some (paddedBoundaryRunNext q' bd out' d) }
  | .checkBd q dir outTag, inp, _ =>
    let bd' : Fin 3 :=
      match inp with
      | some _ => 1
      | none => if dir then 2 else 0
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := some (.run q bd' outTag) }
  | .halt ans bd, _, _ =>
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := some (.halt ans bd) }

/-- Next control state selected by `paddedBoundaryTr M`. -/
@[expose] noncomputable def paddedBoundaryNext (M : MultiTapeTM K Bool State)
    (q : PaddedBdState State) (inp : Option Bool) (w : Fin K → Option Bool) :
    PaddedBdState State :=
  (paddedBoundaryTr M q inp w).state.getD .init

theorem paddedBoundaryTr_state_eq_some (M : MultiTapeTM K Bool State) (q : PaddedBdState State)
    (inp : Option Bool) (w : Fin K → Option Bool) :
    (paddedBoundaryTr M q inp w).state = some (paddedBoundaryNext M q inp w) := by
  cases q with
  | init | checkBd _ _ _ | halt _ _ => rfl
  | run q bd outTag =>
    dsimp only [paddedBoundaryTr, paddedBoundaryNext]
    cases (M.tr q inp w).state <;> rfl

theorem paddedBoundaryNext_ne_init (M : MultiTapeTM K Bool State) (q : PaddedBdState State)
    (inp : Option Bool) (w : Fin K → Option Bool) :
    paddedBoundaryNext M q inp w ≠ .init := by
  cases q with
  | init | checkBd _ _ _ | halt _ _ => simp [paddedBoundaryNext, paddedBoundaryTr]
  | run q bd outTag =>
    dsimp only [paddedBoundaryNext, paddedBoundaryTr]
    cases (M.tr q inp w).state with
    | none => simp
    | some q' =>
      dsimp only [Option.getD_some, paddedBoundaryRunNext]
      split_ifs
      · simp
      · simp
      · simp
      · simp
      · cases clampInputMove bd (M.tr q inp w).inputTape <;> simp

/-- Boundary-aware padded Turing machine built from `paddedBoundaryTr M`. -/
@[expose] noncomputable def paddedBoundaryTM (M : MultiTapeTM K Bool State) :
    MultiTapeTM K Bool (PaddedBdState State) :=
  ofTr .init (paddedBoundaryTr M)

@[simp] theorem paddedBoundaryTM_tr (M : MultiTapeTM K Bool State) (q : PaddedBdState State)
    (inp : Option Bool) (w : Fin K → Option Bool) :
    (paddedBoundaryTM M).tr q inp w = paddedBoundaryTr M q inp w :=
  tr_ofTr _ _ _ _ _

/-- Boundary zone `bd : Fin 3` matches the input-head position `pos : Fin (n + 2)`:
`0` at the left sentinel, `2` at the right sentinel, and `1` on the interior `[1, n]`. -/
structure BoundaryZoneMatches {n : ℕ} (bd : Fin 3) (pos : Fin (n + 2)) : Prop where
  /-- Zone `0` holds iff `pos` is at the left sentinel `0`. -/
  zero_iff : bd = 0 ↔ pos.val = 0
  /-- Zone `2` holds iff `pos` is at the right sentinel `n + 1`. -/
  two_iff : bd = 2 ↔ pos.val = n + 1
  /-- Zone `1` holds iff `pos` is strictly inside `[1, n]`. -/
  one_iff : bd = 1 ↔ 1 ≤ pos.val ∧ pos.val ≤ n

/-- Strong boundary invariant maintained along every reachable run of `paddedBoundaryTM` on
non-empty inputs. -/
@[expose] def PaddedBdInv {n : ℕ} (q : PaddedBdState State) (pos : Fin (n + 2)) : Prop :=
  match q with
  | .init => pos.val = 1
  | .run _ bd _ => BoundaryZoneMatches bd pos
  | .checkBd _ _ _ => True
  | .halt _ _ => True

private theorem paddedBdInv_run_posBd {n : ℕ} (hne : 1 ≤ n) (q : State) (pos : Fin (n + 2))
    (outTag : Fin 3) : PaddedBdInv (PaddedBdState.run q (posBd pos) outTag) pos := by
  have hlt := pos.isLt
  simp only [PaddedBdInv, posBd]
  split_ifs with h0 h2
  · exact ⟨by simp [h0], by omega, by omega⟩
  · exact ⟨by omega, by simp [h2], by omega⟩
  · exact ⟨by omega, by omega, by omega⟩

/-- Once `paddedBoundaryTM M` enters `.halt ans bd`, every subsequent step fixes the
configuration. -/
private theorem paddedBoundaryTM_halt_runFrom (M : MultiTapeTM K Bool State) {input : List Bool}
    {c : Cfg K Bool (PaddedBdState State) input} {ans : Bool} {bd : Fin 3}
    (hst : c.state = some (.halt ans bd)) (m : ℕ) :
    (paddedBoundaryTM M).runFrom c m = c := by
  have hstep : (paddedBoundaryTM M).step c = c := by
    rw [step_of_state hst, paddedBoundaryTM_tr, paddedBoundaryTr]
    exact (Action.apply_idle _ c).trans (by
      cases c
      simpa [Cfg.withState] using hst.symm)
  induction m with
  | zero => rfl
  | succ m ih => rw [runFrom_succ, ih, hstep]

/-- Halting states of `paddedBoundaryTM M` persist indefinitely. -/
theorem paddedBoundaryTM_halt_stay (M : MultiTapeTM K Bool State) {input : List Bool}
    {c : Cfg K Bool (PaddedBdState State) input} {ans : Bool} {bd : Fin 3}
    (hst : c.state = some (.halt ans bd)) (m : ℕ) :
    ((paddedBoundaryTM M).runFrom c m).state = c.state :=
  congrArg Cfg.state (paddedBoundaryTM_halt_runFrom M hst m)

private theorem paddedBoundaryTM_step0 (M : MultiTapeTM K Bool State) {input : List Bool}
    (hne : 1 ≤ input.length) :
    (paddedBoundaryTM M).step ((paddedBoundaryTM M).initCfg input) =
      Cfg.mk (some (.run M.q₀ (posBd (⟨1, by omega⟩ : Fin (input.length + 2))) 0))
        ⟨1, by omega⟩ (fun _ _ => none) (fun _ => 0) [] := by
  rw [step_of_state (q := .init) rfl, paddedBoundaryTM_tr, paddedBoundaryTr]
  have hbd1 : posBd (⟨1, by omega⟩ : Fin (input.length + 2)) = 1 := by
    simp only [posBd, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ input.length + 1 by omega,
      ↓reduceIte]
  rw [hbd1]
  exact Action.apply_idle _ _

private theorem paddedBoundaryTM_sim_step (M : MultiTapeTM K Bool State) {input : List Bool}
    (hne : 1 ≤ input.length) {cm : Cfg K Bool State input} {q : State} (hcm_st : cm.state = some q)
    {cb : Cfg K Bool (PaddedBdState State) input}
    (hcb_st : cb.state = some (.run q (posBd cm.inputPos) (decOutTag cm.output)))
    (hin_pos : cb.inputPos = cm.inputPos) (hwt : cb.workTapes = cm.workTapes)
    (hwp : cb.workTapePos = cm.workTapePos) :
    ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ 2 ∧
      (∀ r, 1 ≤ r → r ≤ δ → ∃ q', ((paddedBoundaryTM M).runFrom cb r).state = some q' ∧
        PaddedBdInv q' ((paddedBoundaryTM M).runFrom cb r).inputPos) ∧
      (∀ r, 1 ≤ r → r ≤ δ → ∀ i : Fin K,
        ((paddedBoundaryTM M).runFrom cb r).workTapePos i = cm.workTapePos i ∨
        ((paddedBoundaryTM M).runFrom cb r).workTapePos i = (M.step cm).workTapePos i) ∧
      (match (M.step cm).state with
        | some q' =>
          ((paddedBoundaryTM M).runFrom cb δ).state =
            some (.run q' (posBd (M.step cm).inputPos) (decOutTag (M.step cm).output)) ∧
          ((paddedBoundaryTM M).runFrom cb δ).inputPos = (M.step cm).inputPos ∧
          ((paddedBoundaryTM M).runFrom cb δ).workTapes = (M.step cm).workTapes ∧
          ((paddedBoundaryTM M).runFrom cb δ).workTapePos = (M.step cm).workTapePos
        | none => ∃ bd, ((paddedBoundaryTM M).runFrom cb δ).state =
            some (.halt (decide (decOutTag (M.step cm).output = 1)) bd)) := by
  let P := paddedBoundaryTM M
  set act := M.tr q cm.inputSymbol cm.workTapeSymbols
  have hcm_step : M.step cm = act.apply cm := step_of_state hcm_st
  have hsym_in : cb.inputSymbol = cm.inputSymbol := by
    rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, hin_pos]
  have hsym_wk : cb.workTapeSymbols = cm.workTapeSymbols :=
    funext fun i => by simp only [Cfg.workTapeSymbols, hwt, hwp]
  have hcb1 : P.step cb =
      (paddedBoundaryTr M (.run q (posBd cm.inputPos) (decOutTag cm.output))
        cm.inputSymbol cm.workTapeSymbols).apply cb := by
    rw [step_of_state hcb_st, paddedBoundaryTM_tr, hsym_in, hsym_wk]
  have hrun1 : P.runFrom cb 1 = P.step cb := by rw [runFrom, Function.iterate_one]
  have hrun2 : P.runFrom cb 2 = P.step (P.step cb) := by rw [runFrom_succ, hrun1]
  have hout'_eq :
      stepDecOutTag (decOutTag cm.output) act.output = decOutTag (M.step cm).output := by
    rw [hcm_step, Action.apply_output, decOutTag_append]
  cases hact_st : act.state with
  | none =>
    have hcb1_eq : P.step cb = Cfg.mk (some (.halt (decide (decOutTag (M.step cm).output = 1))
        (posBd cm.inputPos))) cb.inputPos cb.workTapes cb.workTapePos cb.output := by
      rw [hcb1, paddedBoundaryTr]
      dsimp only
      rw [show M.tr q cm.inputSymbol cm.workTapeSymbols = act from rfl, hact_st, hout'_eq]
      exact Action.apply_idle _ _
    refine ⟨1, le_rfl, by omega, fun r h1 h2 => ?_, fun r h1 h2 i => ?_, ?_⟩
    · obtain rfl : r = 1 := by omega
      exact ⟨.halt _ _, by rw [hrun1, hcb1_eq], trivial⟩
    · obtain rfl : r = 1 := by omega
      exact Or.inl (by rw [hrun1, hcb1_eq, hwp])
    · rw [hcm_step, Action.apply_state, hact_st, hrun1, hcb1_eq]
      exact ⟨posBd cm.inputPos, by rw [hcm_step]⟩
  | some q' =>
    set d := clampInputMove (posBd cm.inputPos) act.inputTape
    set out' := stepDecOutTag (decOutTag cm.output) act.output
    have htr_live : paddedBoundaryTr M (.run q (posBd cm.inputPos) (decOutTag cm.output))
        cm.inputSymbol cm.workTapeSymbols =
        { inputTape := d, workTapes := act.workTapes, output := none,
          state := some (paddedBoundaryRunNext q' (posBd cm.inputPos) out' d) } := by
      dsimp only [paddedBoundaryTr]
      change (match act.state with | none => _ | some q' => _) = _
      rw [hact_st]
    have hcb1_ip : (P.step cb).inputPos = (M.step cm).inputPos := by
      rw [hcb1, htr_live, hcm_step]
      simpa only [Action.apply_inputPos, hin_pos] using
        moveInputPos_clampInputMove cm.inputPos act.inputTape
    have hcb1_wt : (P.step cb).workTapes = (M.step cm).workTapes := by
      rw [hcb1, htr_live, hcm_step]
      funext i z
      rw [Action.apply_workTapes_eq_ite, Action.apply_workTapes_eq_ite, hwt, hwp]
    have hcb1_wp : (P.step cb).workTapePos = (M.step cm).workTapePos := by
      rw [hcb1, htr_live, hcm_step]
      funext i
      simp only [Action.apply_workTapePos, hwp]
    have hcm1_st : (M.step cm).state = some q' := by rw [hcm_step, Action.apply_state, hact_st]
    by_cases hneed : posBd cm.inputPos = 1 ∧ (d = .neg ∨ d = .pos)
    · have hbd1 := hneed.1
      have hd_eq : d = act.inputTape := by
        simp only [d, clampInputMove, hbd1, show (1 : Fin 3) ≠ 0 by decide,
          show (1 : Fin 3) ≠ 2 by decide, false_and, ↓reduceIte]
      have hcb1_st : (P.step cb).state = some (.checkBd q' (decide (d = .pos)) out') := by
        rw [hcb1, htr_live, Action.apply_state]
        dsimp only [paddedBoundaryRunNext]
        rcases hneed.2 with hd | hd <;> simp [hbd1, hd]
      have hcb2_eq : P.step (P.step cb) = Cfg.mk
          (some (.run q' (posBd (M.step cm).inputPos) (decOutTag (M.step cm).output)))
          (M.step cm).inputPos (M.step cm).workTapes (M.step cm).workTapePos
          (P.step cb).output := by
        rw [step_of_state hcb1_st, paddedBoundaryTM_tr]
        dsimp only [paddedBoundaryTr]
        refine (Action.apply_idle _ _).trans ?_
        dsimp only [Cfg.withState]
        rw [← hout'_eq, hcb1_ip, hcb1_wt, hcb1_wp, Cfg.inputSymbol_eq_inputAt, hcb1_ip, hcm_step,
          Action.apply_inputPos, hd_eq]
        congr 3
        exact posBd_after_checkBd cm.inputPos act.inputTape hbd1
      refine ⟨2, by omega, le_rfl, fun r h1 h2 => ?_, fun r h1 h2 i => ?_, ?_⟩
      · rcases show r = 1 ∨ r = 2 by omega with rfl | rfl
        · exact ⟨.checkBd _ _ _, hrun1 ▸ hcb1_st, trivial⟩
        · exact ⟨_, by rw [hrun2, hcb2_eq], by
            rw [hrun2, hcb2_eq]
            exact paddedBdInv_run_posBd hne _ _ _⟩
      · rcases show r = 1 ∨ r = 2 by omega with rfl | rfl
        · exact Or.inr (hrun1 ▸ congrFun hcb1_wp i)
        · exact Or.inr (by rw [hrun2, hcb2_eq])
      · rw [hcm1_st, hrun2, hcb2_eq]
        exact ⟨rfl, rfl, rfl, rfl⟩
    · have hcb1_st : (P.step cb).state =
          some (.run q' (posBd (M.step cm).inputPos) (decOutTag (M.step cm).output)) := by
        rw [hcb1, htr_live, ← hout'_eq, Action.apply_state, hcm_step, Action.apply_inputPos]
        exact congrArg some (bdNext_direct hne cm.inputPos act.inputTape
          (fun bd => PaddedBdState.run q' bd out') (fun dir => .checkBd q' dir out') hneed)
      refine ⟨1, le_rfl, by omega, fun r h1 h2 => ?_, fun r h1 h2 i => ?_, ?_⟩
      · obtain rfl : r = 1 := by omega
        exact ⟨_, hrun1 ▸ hcb1_st, by
          rw [hrun1, hcb1_ip]
          exact paddedBdInv_run_posBd hne _ _ _⟩
      · obtain rfl : r = 1 := by omega
        exact Or.inr (hrun1 ▸ congrFun hcb1_wp i)
      · rw [hcm1_st, hrun1]
        exact ⟨hcb1_st, hcb1_ip, hcb1_wt, hcb1_wp⟩

private theorem paddedBoundaryTM_sim_nonempty (M : MultiTapeTM K Bool State) {input : List Bool}
    (hne : 1 ≤ input.length) :
    ∀ u : ℕ, ∃ τ : ℕ, τ ≤ 2 * u ∧
      (∀ r ≤ τ, ∃ q,
        ((paddedBoundaryTM M).runFrom ((paddedBoundaryTM M).step
          ((paddedBoundaryTM M).initCfg input)) r).state = some q ∧
        PaddedBdInv q ((paddedBoundaryTM M).runFrom ((paddedBoundaryTM M).step
          ((paddedBoundaryTM M).initCfg input)) r).inputPos) ∧
      (∀ r ≤ τ, ∀ i : Fin K, ∃ j ≤ u,
        ((paddedBoundaryTM M).runFrom ((paddedBoundaryTM M).step
          ((paddedBoundaryTM M).initCfg input)) r).workTapePos i =
          (M.runFrom (M.initCfg input) j).workTapePos i) ∧
      (match (M.runFrom (M.initCfg input) u).state with
        | some q =>
          ((paddedBoundaryTM M).runFrom ((paddedBoundaryTM M).step
            ((paddedBoundaryTM M).initCfg input)) τ).state =
            some (.run q (posBd (M.runFrom (M.initCfg input) u).inputPos)
              (decOutTag (M.runFrom (M.initCfg input) u).output)) ∧
          ((paddedBoundaryTM M).runFrom ((paddedBoundaryTM M).step
            ((paddedBoundaryTM M).initCfg input)) τ).inputPos =
            (M.runFrom (M.initCfg input) u).inputPos ∧
          ((paddedBoundaryTM M).runFrom ((paddedBoundaryTM M).step
            ((paddedBoundaryTM M).initCfg input)) τ).workTapes =
            (M.runFrom (M.initCfg input) u).workTapes ∧
          ((paddedBoundaryTM M).runFrom ((paddedBoundaryTM M).step
            ((paddedBoundaryTM M).initCfg input)) τ).workTapePos =
            (M.runFrom (M.initCfg input) u).workTapePos
        | none => ∃ bd,
          ((paddedBoundaryTM M).runFrom ((paddedBoundaryTM M).step
            ((paddedBoundaryTM M).initCfg input)) τ).state =
            some (.halt (decide (decOutTag (M.runFrom (M.initCfg input) u).output = 1)) bd)) := by
  let P := paddedBoundaryTM M
  have hstep0 := paddedBoundaryTM_step0 M hne
  intro u
  induction u with
  | zero =>
    refine ⟨0, Nat.zero_le _, fun r hr => ?_, fun r hr i => ?_, ?_⟩
    · obtain rfl := Nat.le_zero.mp hr
      simp only [runFrom, Function.iterate_zero_apply, hstep0]
      exact ⟨_, rfl, paddedBdInv_run_posBd hne M.q₀ ⟨1, by omega⟩ 0⟩
    · obtain rfl := Nat.le_zero.mp hr
      simp only [runFrom, Function.iterate_zero_apply, hstep0]
      exact ⟨0, le_rfl, rfl⟩
    · simp only [runFrom, Function.iterate_zero_apply, hstep0]
      exact ⟨rfl, rfl, rfl, rfl⟩
  | succ u ih =>
    obtain ⟨τ, hτ_le, hlive, hvis, hmatch⟩ := ih
    set cm := M.runFrom (M.initCfg input) u
    set cb := P.runFrom (P.step (P.initCfg input)) τ
    have hcm_succ : M.runFrom (M.initCfg input) (u + 1) = M.step cm := runFrom_succ ..
    cases hcm_st : cm.state with
    | none =>
      rw [hcm_st] at hmatch
      refine ⟨τ, by omega, hlive, fun r hr i => ?_, ?_⟩
      · obtain ⟨j, hj, hp⟩ := hvis r hr i
        exact ⟨j, by omega, hp⟩
      · rw [hcm_succ, step_of_halt hcm_st, hcm_st]
        exact hmatch
    | some q =>
      rw [hcm_st] at hmatch
      obtain ⟨hcb_st, hin_pos, hwt, hwp⟩ := hmatch
      obtain ⟨δ, hδ1, hδ2, hlive_δ, hvis_δ, hmatch_δ⟩ :=
        paddedBoundaryTM_sim_step M hne hcm_st hcb_st hin_pos hwt hwp
      refine ⟨τ + δ, by omega, fun r hr => ?_, fun r hr i => ?_, ?_⟩
      · by_cases hrτ : r ≤ τ
        · exact hlive r hrτ
        · rw [← Nat.add_sub_of_le (by omega : τ ≤ r), runFrom_add]
          exact hlive_δ (r - τ) (by omega) (by omega)
      · by_cases hrτ : r ≤ τ
        · obtain ⟨j, hj, hp⟩ := hvis r hrτ i
          exact ⟨j, by omega, hp⟩
        · rw [← Nat.add_sub_of_le (by omega : τ ≤ r), runFrom_add]
          rcases hvis_δ (r - τ) (by omega) (by omega) i with hp | hp
          · exact ⟨u, by omega, hp⟩
          · exact ⟨u + 1, le_rfl, hcm_succ ▸ hp⟩
      · rw [hcm_succ, runFrom_add]
        exact hmatch_δ

/-- Full simulation of a halting binary decider `M` by `paddedBoundaryTM M` on non-empty input:
every configuration satisfies `PaddedBdInv`, every visited work-tape head position matches some
head position of `M` within `0 .. t`, and by step `2 * t + 2` the machine sits in `.halt b bd`. -/
theorem paddedBoundaryTM_sim_M (M : MultiTapeTM K Bool State) {input : List Bool} {b : Bool}
    {t s : ℕ} (hne : 1 ≤ input.length) (hM : M.ComputesInTimeAndSpace input [b] t s) :
    (∀ T, ∃ q, ((paddedBoundaryTM M).runFrom ((paddedBoundaryTM M).initCfg input) T).state =
        some q ∧
      PaddedBdInv q
        ((paddedBoundaryTM M).runFrom ((paddedBoundaryTM M).initCfg input) T).inputPos) ∧
    (∀ T (i : Fin K), ∃ j ≤ t,
      ((paddedBoundaryTM M).runFrom ((paddedBoundaryTM M).initCfg input) T).workTapePos i =
        (M.runFrom (M.initCfg input) j).workTapePos i) ∧
    (∀ T, 2 * t + 2 ≤ T → ∃ bd,
      ((paddedBoundaryTM M).runFrom ((paddedBoundaryTM M).initCfg input) T).state =
        some (.halt b bd)) := by
  let P := paddedBoundaryTM M
  obtain ⟨τ, hτ_le, hlive, hvis, hmatch⟩ := paddedBoundaryTM_sim_nonempty M hne t
  obtain ⟨hcm_halt, hcm_out⟩ := runFrom_output_eq_of_halted M hM
  have htag : decide (decOutTag (M.runFrom (M.initCfg input) t).output = 1) = b := by
    rw [hcm_out]
    cases b <;> decide
  simp only [Cfg.Halted] at hcm_halt
  rw [hcm_halt, htag] at hmatch
  obtain ⟨bdH, hbdH⟩ := hmatch
  have hrun_shift (r : ℕ) : P.runFrom (P.initCfg input) (r + 1) =
      P.runFrom (P.step (P.initCfg input)) r := by
    rw [runFrom, Function.iterate_succ_apply]
    rfl
  have hhalt_at : (P.runFrom (P.initCfg input) (τ + 1)).state = some (.halt b bdH) := by
    rw [hrun_shift]
    exact hbdH
  have hafter : ∀ T, τ + 1 ≤ T →
      P.runFrom (P.initCfg input) T = P.runFrom (P.initCfg input) (τ + 1) := fun T hT => by
    rw [← Nat.add_sub_of_le hT, runFrom_add]
    exact paddedBoundaryTM_halt_runFrom M hhalt_at (T - (τ + 1))
  refine ⟨fun T => ?_, fun T i => ?_, fun T hT => ⟨bdH, ?_⟩⟩
  · rcases T with _ | r
    · exact ⟨.init, rfl, rfl⟩
    · by_cases hr : r ≤ τ
      · rw [hrun_shift]
        exact hlive r hr
      · rw [hafter (r + 1) (by omega)]
        exact ⟨.halt b bdH, hhalt_at, trivial⟩
  · rcases T with _ | r
    · exact ⟨0, Nat.zero_le t, rfl⟩
    · by_cases hr : r ≤ τ
      · rw [hrun_shift]
        exact hvis r hr i
      · rw [hafter (r + 1) (by omega), hrun_shift]
        exact hvis τ le_rfl i
  · rw [hafter T (by omega)]
    exact hhalt_at

end PaddedBoundarySim

/-! ### Local consistency, weak boundary invariant, and `LmtStep` -/

section BoundarySafety

variable {K : ℕ} {State : Type}

/-- Local input-symbol consistency predicate for transitions of `PaddedBdState` on non-empty inputs
(`1 ≤ input.length`). `.halt` has no outgoing transitions (`false`). -/
@[expose] def lmtInpOk : PaddedBdState State → Option Bool → Bool
  | .init, inp => inp.isSome
  | .run _ bd _, inp => if bd = 1 then inp.isSome else inp.isNone
  | .checkBd _ _ _, _ => true
  | .halt _ _, _ => false

/-- Weak boundary invariant on `inputPos` for `1 ≤ input.length`, preserved both forward and
backward across every locally consistent transition. -/
@[expose] def BdWeakQ {n : ℕ} (q : PaddedBdState State) (pos : Fin (n + 2)) : Prop :=
  match q with
  | .init => 1 ≤ pos.val ∧ pos.val ≤ n
  | .run _ bd _ =>
    if bd = 0 then pos.val = 0
    else if bd = 2 then pos.val = n + 1
    else 1 ≤ pos.val ∧ pos.val ≤ n
  | .checkBd _ dir _ => if dir then 1 ≤ pos.val else pos.val ≤ n
  | .halt _ bd =>
    if bd = 0 then pos.val = 0
    else if bd = 2 then pos.val = n + 1
    else 1 ≤ pos.val ∧ pos.val ≤ n

/-- Valid local transition record `(state, input, work)` of `paddedBoundaryTM` with
`lmtInpOk state input = true`. -/
@[ext]
structure LmtStep (K : ℕ) (State : Type) where
  /-- Control state before the transition. -/
  state : PaddedBdState State
  /-- Input-tape symbol read at the transition. -/
  input : Option Bool
  /-- Work-tape symbols read across all `K` tapes. -/
  work : Fin K → Option Bool
  /-- Local input-symbol consistency witness. -/
  inpOk : lmtInpOk state input = true

noncomputable instance instFintypeLmtStep [Fintype State] : Fintype (LmtStep K State) :=
  Fintype.ofEquiv
    { r : PaddedBdState State × Option Bool × (Fin K → Option Bool) //
      match r with
      | (q, inp, _) => lmtInpOk q inp = true }
    { toFun := fun ⟨(q, inp, w), hok⟩ => ⟨q, inp, w, hok⟩
      invFun := fun r => ⟨(r.state, r.input, r.work), r.inpOk⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- The action of `paddedBoundaryTr M` on a local transition record `r`. -/
@[expose] noncomputable def LmtStep.action (M : MultiTapeTM K Bool State) (r : LmtStep K State) :
    Action K Bool (PaddedBdState State) :=
  paddedBoundaryTr M r.state r.input r.work

/-- Post-write work-tape symbol on tape `i` produced by applying `r` under `M`. -/
@[expose] noncomputable def lmtPostWork (M : MultiTapeTM K Bool State) (r : LmtStep K State)
    (i : Fin K) : Option Bool :=
  ((r.action M).workTapes i).1.getD (r.work i)

/-- Target control state reached by applying `r` under `M`. -/
@[expose] noncomputable def lmtStepNext (M : MultiTapeTM K Bool State) (r : LmtStep K State) :
    PaddedBdState State :=
  paddedBoundaryNext M r.state r.input r.work

/-- Backward boundary-safety certificate for a move direction `d` from `pos`: probing by `-d` and
returning by `d` neither clamp and cancel cleanly, and reading `inp` at the probed position
restores `BdWeakQ q`. -/
structure BackwardSafe {input : List Bool} (q : PaddedBdState State) (inp : Option Bool)
    (d : SignType) (pos : Fin (input.length + 2)) : Prop where
  /-- Probing backwards by `-d` from `pos` does not clamp the input head. -/
  neg_noClamp : (pos.val = 0 → -d ≠ .neg) ∧ (pos.val = input.length + 1 → -d ≠ .pos)
  /-- Stepping forward by `d` from the probed position does not clamp the input head. -/
  fwd_noClamp :
    ((moveInputPos pos (-d)).val = 0 → d ≠ .neg) ∧
    ((moveInputPos pos (-d)).val = input.length + 1 → d ≠ .pos)
  /-- Stepping forward by `d` from the probed position returns to `pos`. -/
  move_cancel : moveInputPos (moveInputPos pos (-d)) d = pos
  /-- Matching input symbol `inp` at the probed position restores `BdWeakQ q`. -/
  bdWeakQ_pre : inputAt input (moveInputPos pos (-d)).val = inp →
    BdWeakQ q (moveInputPos pos (-d))

/-- Forward boundary safety: `BdWeakQ` implies no input clamping and is preserved by
`paddedBoundaryTr`. -/
theorem bdWeakQ_forward (M : MultiTapeTM K Bool State) {input : List Bool}
    (hne : 1 ≤ input.length) {q : PaddedBdState State} {pos : Fin (input.length + 2)}
    {w : Fin K → Option Bool} (hwk : BdWeakQ q pos)
    (hok : lmtInpOk q (inputAt input pos.val) = true) :
    ((pos.val = 0 → (paddedBoundaryTr M q (inputAt input pos.val) w).inputTape ≠ .neg) ∧
      (pos.val = input.length + 1 →
        (paddedBoundaryTr M q (inputAt input pos.val) w).inputTape ≠ .pos)) ∧
    BdWeakQ (paddedBoundaryNext M q (inputAt input pos.val) w)
      (moveInputPos pos (paddedBoundaryTr M q (inputAt input pos.val) w).inputTape) := by
  have hlt := pos.isLt
  have hnc0 : (pos.val = 0 → (0 : SignType) ≠ .neg) ∧
      (pos.val = input.length + 1 → (0 : SignType) ≠ .pos) :=
    ⟨fun _ => by decide, fun _ => by decide⟩
  cases q with
  | halt _ _ => simp [lmtInpOk] at hok
  | init =>
    refine ⟨hnc0, ?_⟩
    simpa [paddedBoundaryTr, paddedBoundaryNext, moveInputPos_zero, BdWeakQ] using hwk
  | checkBd q dir outTag =>
    refine ⟨hnc0, ?_⟩
    dsimp only [paddedBoundaryTr, paddedBoundaryNext, BdWeakQ] at hwk ⊢
    rw [Option.getD_some, moveInputPos_zero]
    cases hsym : inputAt input pos.val with
    | some b =>
      have hne_none := mt (inputAt_eq_none_iff input pos.val).mpr (hsym ▸ Option.some_ne_none b)
      simp only [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
      omega
    | none =>
      have hbd_or := (inputAt_eq_none_iff input pos.val).mp hsym
      cases dir <;> simp only [show (2 : Fin 3) ≠ 0 by decide, Bool.false_eq_true,
        ↓reduceIte] at hwk ⊢ <;> omega
  | run q bd outTag =>
    dsimp only [paddedBoundaryTr, paddedBoundaryNext, BdWeakQ] at hwk ⊢
    set act := M.tr q (inputAt input pos.val) w
    cases hact : act.state with
    | none =>
      exact ⟨hnc0, by simpa [moveInputPos_zero, BdWeakQ] using hwk⟩
    | some q' =>
      have hmv_neg : (moveInputPos pos (-1)).val = pos.val - 1 := val_moveInputPos_neg pos
      have hmv_pos : (moveInputPos pos 1).val = min (pos.val + 1) (input.length + 1) :=
        val_moveInputPos_pos pos
      rcases (by omega : bd = 0 ∨ bd = 1 ∨ bd = 2) with rfl | rfl | rfl
      · cases act.inputTape <;>
          simp only [clampInputMove, paddedBoundaryRunNext, Option.getD_some,
            SignType.neg_eq_neg_one, SignType.pos_eq_one, moveInputPos_zero, hmv_pos,
            show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
            show (1 : Fin 3) ≠ 2 by decide, show (0 : SignType) ≠ 1 by decide,
            show (0 : SignType) ≠ -1 by decide, show (1 : SignType) ≠ -1 by decide,
            true_and, false_and, ↓reduceIte] at hwk ⊢ <;>
          exact ⟨⟨fun _ => by decide, fun hp => by omega⟩, by omega⟩
      · cases act.inputTape <;>
          simp only [clampInputMove, paddedBoundaryRunNext, Option.getD_some,
            SignType.neg_eq_neg_one, SignType.pos_eq_one, moveInputPos_zero, hmv_neg, hmv_pos,
            show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
            Bool.false_eq_true, false_and, ↓reduceIte] at hwk ⊢
        · exact ⟨hnc0, hwk⟩
        · exact ⟨⟨fun hp => by omega, fun _ => by decide⟩, by omega⟩
        · exact ⟨⟨fun _ => by decide, fun hp => by omega⟩, by omega⟩
      · cases act.inputTape <;>
          simp only [clampInputMove, paddedBoundaryRunNext, Option.getD_some,
            SignType.neg_eq_neg_one, SignType.pos_eq_one, moveInputPos_zero, hmv_neg,
            show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 0 by decide,
            show (1 : Fin 3) ≠ 2 by decide, show (0 : SignType) ≠ -1 by decide,
            show (0 : SignType) ≠ 1 by decide, show (-1 : SignType) ≠ 1 by decide,
            show (1 : SignType) ≠ -1 by decide,
            true_and, false_and, ↓reduceIte] at hwk ⊢ <;>
          exact ⟨⟨fun hp => by omega, fun _ => by decide⟩, by omega⟩

private theorem backwardSafe_of_noClamp {input : List Bool} {q : PaddedBdState State}
    {inp : Option Bool} {d : SignType} {pos : Fin (input.length + 2)}
    (hnc : (pos.val = 0 → -d ≠ .neg) ∧ (pos.val = input.length + 1 → -d ≠ .pos))
    (hpre : inputAt input (moveInputPos pos (-d)).val = inp →
      BdWeakQ q (moveInputPos pos (-d))) : BackwardSafe q inp d pos := by
  have hrev := noInputClamp_rev_move pos (-d)
  have hcan := moveInputPos_neg_moveInputPos hnc
  rw [neg_neg] at hrev hcan
  exact ⟨hnc, hrev, hcan, hpre⟩

/-- Backward boundary safety: from any configuration satisfying `BdWeakQ (lmtStepNext M r) pos`,
probing `-(r.action M).inputTape` never clamps, stepping back never clamps, and if the landed input
symbol matches `r.input` then the landed position satisfies `BdWeakQ r.state`. -/
theorem bdWeakQ_backward (M : MultiTapeTM K Bool State) {input : List Bool}
    (r : LmtStep K State) {pos : Fin (input.length + 2)}
    (hwk : BdWeakQ (lmtStepNext M r) pos) :
    BackwardSafe r.state r.input (r.action M).inputTape pos := by
  have hlt := pos.isLt
  have hsym_bounds : ∀ (p : Fin (input.length + 2)) (b : Bool),
      inputAt input p.val = some b → 1 ≤ p.val ∧ p.val ≤ input.length := fun p b hb => by
    have hnot := mt (inputAt_eq_none_iff input p.val).mpr (hb ▸ Option.some_ne_none b)
    omega
  have hnc0 : (pos.val = 0 → -(0 : SignType) ≠ .neg) ∧
      (pos.val = input.length + 1 → -(0 : SignType) ≠ .pos) :=
    ⟨fun _ => by decide, fun _ => by decide⟩
  rcases r with ⟨q, inp, w, hok⟩
  dsimp only [lmtStepNext, LmtStep.action] at hwk ⊢
  cases q with
  | halt _ _ => simp [lmtInpOk] at hok
  | init =>
    refine backwardSafe_of_noClamp hnc0 fun hmat => ?_
    obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.mp hok
    have hmat' : inputAt input pos.val = some b := by
      simpa [paddedBoundaryTr, moveInputPos_zero] using hmat
    simpa [paddedBoundaryTr, moveInputPos_zero, BdWeakQ] using hsym_bounds pos b hmat'
  | checkBd q dir outTag =>
    refine backwardSafe_of_noClamp hnc0 fun hmat => ?_
    dsimp only [paddedBoundaryNext, paddedBoundaryTr] at hwk hmat ⊢
    rw [Option.getD_some] at hwk
    rw [neg_zero, moveInputPos_zero] at hmat ⊢
    cases h_inp : inp with
    | some b =>
      have hb := hsym_bounds pos b (h_inp ▸ hmat)
      simp only [BdWeakQ]
      split_ifs <;> omega
    | none =>
      rw [h_inp] at hwk
      cases dir <;> simp only [BdWeakQ, show (2 : Fin 3) ≠ 0 by decide, Bool.false_eq_true,
        ↓reduceIte] at hwk ⊢ <;> omega
  | run q bd outTag =>
    dsimp only [paddedBoundaryTr, paddedBoundaryNext] at hwk ⊢
    set act := M.tr q inp w
    cases hact : act.state with
    | none =>
      rw [hact] at hwk
      exact backwardSafe_of_noClamp hnc0 fun _ => by
        simpa [moveInputPos_zero, BdWeakQ] using hwk
    | some q' =>
      rw [hact, Option.getD_some] at hwk
      have hmv_neg : (moveInputPos pos (-1)).val = pos.val - 1 := val_moveInputPos_neg pos
      have hmv_pos : (moveInputPos pos 1).val = min (pos.val + 1) (input.length + 1) :=
        val_moveInputPos_pos pos
      rcases (by omega : bd = 0 ∨ bd = 1 ∨ bd = 2) with rfl | rfl | rfl
      · have hinp : inp = none := by
          simpa [lmtInpOk, Option.isNone_iff_eq_none] using hok
        cases ha : act.inputTape <;>
          simp only [clampInputMove, paddedBoundaryRunNext, BdWeakQ,
            SignType.neg_eq_neg_one, SignType.pos_eq_one,
            show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
            show (1 : Fin 3) ≠ 2 by decide, show (0 : SignType) ≠ 1 by decide,
            show (0 : SignType) ≠ -1 by decide, show (1 : SignType) ≠ -1 by decide,
            true_and, false_and, ↓reduceIte, ha] at hwk ⊢
        · exact backwardSafe_of_noClamp hnc0 fun _ => by
            simpa [moveInputPos_zero, BdWeakQ] using hwk
        · exact backwardSafe_of_noClamp hnc0 fun _ => by
            simpa [moveInputPos_zero, BdWeakQ] using hwk
        · refine backwardSafe_of_noClamp ⟨fun hp => by omega, fun hp => by omega⟩ fun hmat => ?_
          have hor := (inputAt_eq_none_iff input _).mp (hmat.trans hinp)
          rw [hmv_neg] at hor
          simp only [BdWeakQ, ↓reduceIte, hmv_neg]
          omega
      · obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.mp (by simpa [lmtInpOk] using hok)
        cases ha : act.inputTape <;>
          simp only [clampInputMove, paddedBoundaryRunNext, BdWeakQ,
            SignType.neg_eq_neg_one, SignType.pos_eq_one,
            show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
            Bool.false_eq_true, false_and, ↓reduceIte, ha] at hwk ⊢
        · exact backwardSafe_of_noClamp hnc0 fun hmat => by
            simpa [BdWeakQ, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] using
              hsym_bounds _ b hmat
        · refine backwardSafe_of_noClamp ⟨fun _ => by decide, fun hp => by omega⟩ fun hmat => ?_
          simpa [BdWeakQ, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] using
            hsym_bounds _ b hmat
        · refine backwardSafe_of_noClamp ⟨fun hp => by omega, fun _ => by decide⟩ fun hmat => ?_
          simpa [BdWeakQ, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] using
            hsym_bounds _ b hmat
      · have hinp : inp = none := by
          simpa [lmtInpOk, show (2 : Fin 3) ≠ 1 by decide, Option.isNone_iff_eq_none] using hok
        cases ha : act.inputTape <;>
          simp only [clampInputMove, paddedBoundaryRunNext, BdWeakQ,
            SignType.neg_eq_neg_one, SignType.pos_eq_one,
            show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 0 by decide,
            show (1 : Fin 3) ≠ 2 by decide, show (0 : SignType) ≠ -1 by decide,
            show (0 : SignType) ≠ 1 by decide, show (-1 : SignType) ≠ 1 by decide,
            true_and, false_and, ↓reduceIte, ha] at hwk ⊢
        · exact backwardSafe_of_noClamp hnc0 fun _ => by
            simpa [moveInputPos_zero, BdWeakQ, show (2 : Fin 3) ≠ 0 by decide] using hwk
        · refine backwardSafe_of_noClamp ⟨fun hp => by omega, fun hp => by omega⟩ fun hmat => ?_
          have hor := (inputAt_eq_none_iff input _).mp (hmat.trans hinp)
          have hpos : -(-1 : SignType) = 1 := by decide
          rw [hpos, hmv_pos] at hor
          simp only [BdWeakQ, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, hpos, hmv_pos]
          omega
        · exact backwardSafe_of_noClamp hnc0 fun _ => by
            simpa [moveInputPos_zero, BdWeakQ, show (2 : Fin 3) ≠ 0 by decide] using hwk

end BoundarySafety

/-! ### Canonical enumeration of incoming `LmtStep`s -/

section IncomingSteps

variable {K : ℕ} {State : Type} [Fintype State]

open scoped Classical in
/-- Canonical duplicate-free list of all incoming `LmtStep`s targeting `q`. -/
noncomputable def inSteps (M : MultiTapeTM K Bool State) (q : PaddedBdState State) :
    List (LmtStep K State) :=
  (Finset.univ.filter fun r : LmtStep K State => lmtStepNext M r = q).toList

private theorem inSteps_nodup (M : MultiTapeTM K Bool State) (q : PaddedBdState State) :
    (inSteps M q).Nodup :=
  Finset.nodup_toList _

theorem mem_inSteps (M : MultiTapeTM K Bool State) (q : PaddedBdState State) (r : LmtStep K State) :
    r ∈ inSteps M q ↔ lmtStepNext M r = q := by
  classical
  simp [inSteps]

@[simp] theorem inSteps_init (M : MultiTapeTM K Bool State) : inSteps M .init = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro r hr
  exact paddedBoundaryNext_ne_init M _ _ _ ((mem_inSteps M .init r).mp hr)

open scoped Classical in
/-- Index of `r` inside `inSteps M (lmtStepNext M r)`. -/
noncomputable def stepIdx (M : MultiTapeTM K Bool State) (r : LmtStep K State) :
    Fin (inSteps M (lmtStepNext M r)).length :=
  ⟨(inSteps M (lmtStepNext M r)).idxOf r,
    List.idxOf_lt_length_of_mem ((mem_inSteps M _ r).mpr rfl)⟩

theorem getElem_stepIdx (M : MultiTapeTM K Bool State) (r : LmtStep K State) :
    (inSteps M (lmtStepNext M r))[(stepIdx M r).val]'(stepIdx M r).isLt = r := by
  classical
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem ((mem_inSteps M _ r).mpr rfl))

theorem stepIdx_getElem (M : MultiTapeTM K Bool State) (q : PaddedBdState State)
    (j : Fin (inSteps M q).length) :
    (stepIdx M ((inSteps M q)[j.val]'j.isLt)).val = j.val := by
  classical
  have hq : lmtStepNext M ((inSteps M q)[j.val]'j.isLt) = q :=
    (mem_inSteps M q _).mp (List.getElem_mem j.isLt)
  dsimp only [stepIdx]
  rw [hq]
  exact (inSteps_nodup M q).idxOf_getElem j.val j.isLt

end IncomingSteps

end Cslib.Complexity.LangeMcKenzieTapp
