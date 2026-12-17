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
  `paddedBoundaryTr`, `bdWeakQ_forward_wall`, and `bdWeakQ_backward_wall`.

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

private theorem runFrom_succ_step {K : ℕ} {Symbol : Type*} (M : MultiTapeTM K Symbol State)
    {input : List Symbol} (c : Cfg K Symbol State input) (n : ℕ) :
    M.runFrom c (n + 1) = M.step (M.runFrom c n) := by
  rw [runFrom, Function.iterate_succ_apply', ← runFrom]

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
    apply Cfg.ext
    · rfl
    · rfl
    · funext i z
      simp only [runFrom, Function.iterate_zero_apply]
      induction i using Fin.lastCases <;> simp [Cfg.init]
    · funext i
      simp only [runFrom, Function.iterate_zero_apply]
      induction i using Fin.lastCases <;> simp [Cfg.init]
    · rfl
  | succ n ih =>
    rw [runFrom_succ_step, ih, runFrom_succ_step]
    cases hst : (M.runFrom (M.initCfg input) n).state with
    | none =>
      -- Both machines have halted, so one step leaves both configurations unchanged.
      have hP : P.step (Cfg.mk none (M.runFrom (M.initCfg input) n).inputPos
          (Fin.lastCases (fun _ => none) (M.runFrom (M.initCfg input) n).workTapes)
          (Fin.lastCases 0 (M.runFrom (M.initCfg input) n).workTapePos)
          (M.runFrom (M.initCfg input) n).output) =
          Cfg.mk none (M.runFrom (M.initCfg input) n).inputPos
            (Fin.lastCases (fun _ => none) (M.runFrom (M.initCfg input) n).workTapes)
            (Fin.lastCases 0 (M.runFrom (M.initCfg input) n).workTapePos)
            (M.runFrom (M.initCfg input) n).output := step_of_halt rfl
      have hM : M.step (M.runFrom (M.initCfg input) n) = M.runFrom (M.initCfg input) n :=
        step_of_halt hst
      rw [hM, hst, hP]
    | some q =>
      -- Live step: the first `k` work tapes mirror `M` and the extra tape stays blank at `0`.
      rw [step_of_state (q := q) rfl, step_of_state hst]
      have hPtr : ∀ q' inp w, P.tr q' inp w =
          { inputTape := (M.tr q' inp (fun i => w i.castSucc)).inputTape
            workTapes := Fin.lastCases (none, (0 : SignType))
              (M.tr q' inp (fun i => w i.castSucc)).workTapes
            output := (M.tr q' inp (fun i => w i.castSucc)).output
            state := (M.tr q' inp (fun i => w i.castSucc)).state } :=
        fun _ _ _ => tr_ofTr _ _ _ _ _
      rw [hPtr]
      have hin : (Cfg.mk (some q) (M.runFrom (M.initCfg input) n).inputPos
          (Fin.lastCases (fun _ => none) (M.runFrom (M.initCfg input) n).workTapes)
          (Fin.lastCases 0 (M.runFrom (M.initCfg input) n).workTapePos)
          (M.runFrom (M.initCfg input) n).output).inputSymbol =
          (M.runFrom (M.initCfg input) n).inputSymbol := by
        simp only [Cfg.inputSymbol_eq_inputAt]
      have hw : (fun i : Fin k => (Cfg.mk (some q) (M.runFrom (M.initCfg input) n).inputPos
          (Fin.lastCases (fun _ => none) (M.runFrom (M.initCfg input) n).workTapes)
          (Fin.lastCases 0 (M.runFrom (M.initCfg input) n).workTapePos)
          (M.runFrom (M.initCfg input) n).output).workTapeSymbols i.castSucc) =
          (M.runFrom (M.initCfg input) n).workTapeSymbols :=
        funext fun i => by simp only [Cfg.workTapeSymbols, Fin.lastCases_castSucc]
      rw [hin, hw]
      apply Cfg.ext
      · rfl
      · rfl
      · funext i z
        rw [Action.apply_workTapes_eq_ite]
        induction i using Fin.lastCases with
        | last => simp only [Fin.lastCases_last, Option.getD_none, ite_self]
        | cast j =>
          simp only [Fin.lastCases_castSucc]
          rw [Action.apply_workTapes_eq_ite]
      · funext i
        induction i using Fin.lastCases with
        | last => simp [Action.apply_workTapePos]
        | cast j => simp [Action.apply_workTapePos]
      · rfl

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
  have hp_halt : p.last.state = none := by
    change (P.runFrom (P.initCfg input) t).state = none
    rw [hrun]
    exact hM_halt
  have hp_out : p.last.output = out := by
    change (P.runFrom (P.initCfg input) t).output = out
    rw [hrun]
    exact hM_out
  refine ⟨p, rfl, hp_halt, hp_out, le_rfl, ?_⟩
  let q := MultiTapeNTM.ComputationPath.ofDeterministic M input t
  let S : Fin (k + 1) → Finset ℤ :=
    Fin.lastCases {0} (fun i => MultiTapeNTM.RunPath.visitedByTapeHead q.toRunPath i)
  have hmem : ∀ c ∈ p, ∀ i : Fin (k + 1), c.workTapePos i ∈ S i := by
    rintro _ ⟨idx, rfl⟩ i
    have hidx : p idx = P.runFrom (P.initCfg input) idx.val := rfl
    rw [hidx, hrun]
    induction i using Fin.lastCases with
    | last => simp [S]
    | cast j =>
      simp only [S, Fin.lastCases_castSucc]
      rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
      exact ⟨q.toRunPath idx, ⟨idx, rfl⟩, rfl⟩
  have hsp : p.space ≤ ∑ i : Fin (k + 1), (S i).card :=
    MultiTapeNTM.RunPath.space_le_sum_card p hmem
  rw [Fin.sum_univ_castSucc] at hsp
  have hsum : (∑ i : Fin k, (S i.castSucc).card) = q.space := by
    simp only [S, Fin.lastCases_castSucc, MultiTapeNTM.ComputationPath.space,
      MultiTapeNTM.RunPath.space, MultiTapeNTM.RunPath.spaceUsedByTape]
  have hq_le : q.space ≤ s := hM_sp q
  rw [hsum] at hsp
  simp only [S, Fin.lastCases_last, Finset.card_singleton] at hsp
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
      simp only [Option.getD_some, paddedBoundaryRunNext]
      by_cases h0 : bd = 0
      · simp only [h0, ↓reduceIte]
        split_ifs <;> simp
      · by_cases h2 : bd = 2
        · simp only [h2, ↓reduceIte]
          split_ifs <;> simp
        · simp only [h0, h2, ↓reduceIte]
          cases clampInputMove bd (M.tr q inp w).inputTape <;> simp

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
    rw [step_of_state hst, paddedBoundaryTM_tr]
    apply Cfg.ext
    · exact hst.symm
    · simp [Action.apply_inputPos, paddedBoundaryTr]
    · funext i z
      rw [Action.apply_workTapes_eq_ite]
      simp [paddedBoundaryTr]
    · funext i
      simp [Action.apply_workTapePos, paddedBoundaryTr]
    · simp [Action.apply_output, paddedBoundaryTr]
  induction m with
  | zero => rfl
  | succ m ih => rw [runFrom_succ_step, ih, hstep]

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
  rw [step_of_state (q := .init) rfl, paddedBoundaryTM_tr]
  have hbd1 : posBd (⟨1, by omega⟩ : Fin (input.length + 2)) = 1 := by
    unfold posBd
    have h10 : (1 : ℕ) ≠ 0 := by decide
    have h1n : (1 : ℕ) ≠ input.length + 1 := by omega
    simp only [h10, h1n, ↓reduceIte]
  rw [hbd1]
  apply Cfg.ext <;> rfl

private theorem paddedBoundaryTM_sim_checkBd (M : MultiTapeTM K Bool State) {input : List Bool}
    {cm : Cfg K Bool State input} {cb : Cfg K Bool (PaddedBdState State) input} {q q' : State}
    (hcm_st : cm.state = some q)
    (hact_st : (M.tr q cm.inputSymbol cm.workTapeSymbols).state = some q')
    (hbd1 : posBd cm.inputPos = 1)
    (hdir : clampInputMove (posBd cm.inputPos)
        (M.tr q cm.inputSymbol cm.workTapeSymbols).inputTape = .neg ∨
      clampInputMove (posBd cm.inputPos)
        (M.tr q cm.inputSymbol cm.workTapeSymbols).inputTape = .pos)
    (hcb1 : (paddedBoundaryTM M).step cb =
      (paddedBoundaryTr M (.run q (posBd cm.inputPos) (decOutTag cm.output))
        cm.inputSymbol cm.workTapeSymbols).apply cb)
    (hcb1_ip : ((paddedBoundaryTM M).step cb).inputPos = (M.step cm).inputPos)
    (hcb1_wt : ((paddedBoundaryTM M).step cb).workTapes = (M.step cm).workTapes)
    (hcb1_wp : ((paddedBoundaryTM M).step cb).workTapePos = (M.step cm).workTapePos) :
    ((paddedBoundaryTM M).step cb).state =
        some (.checkBd q'
          (decide (clampInputMove (posBd cm.inputPos)
            (M.tr q cm.inputSymbol cm.workTapeSymbols).inputTape = .pos))
          (stepDecOutTag (decOutTag cm.output)
            (M.tr q cm.inputSymbol cm.workTapeSymbols).output)) ∧
      ((paddedBoundaryTM M).step ((paddedBoundaryTM M).step cb)).inputPos = (M.step cm).inputPos ∧
      ((paddedBoundaryTM M).step ((paddedBoundaryTM M).step cb)).workTapes =
        (M.step cm).workTapes ∧
      ((paddedBoundaryTM M).step ((paddedBoundaryTM M).step cb)).workTapePos =
        (M.step cm).workTapePos ∧
      ((paddedBoundaryTM M).step ((paddedBoundaryTM M).step cb)).state =
        some (.run q' (posBd (M.step cm).inputPos) (decOutTag (M.step cm).output)) := by
  let P := paddedBoundaryTM M
  have hcm_step : M.step cm = (M.tr q cm.inputSymbol cm.workTapeSymbols).apply cm :=
    step_of_state hcm_st
  set act := M.tr q cm.inputSymbol cm.workTapeSymbols
  set d := clampInputMove (posBd cm.inputPos) act.inputTape
  have hd_eq_act : d = act.inputTape := by
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [d, clampInputMove, hbd1, h10, h12, false_and, ↓reduceIte]
  set out' := stepDecOutTag (decOutTag cm.output) act.output
  -- First step enters `.checkBd`.
  have hcb1_st : (P.step cb).state = some (.checkBd q' (decide (d = .pos)) out') := by
    have htr_act : paddedBoundaryTr M (.run q (posBd cm.inputPos) (decOutTag cm.output))
        cm.inputSymbol cm.workTapeSymbols =
        { inputTape := d, workTapes := act.workTapes, output := none,
          state := some (.checkBd q' (decide (d = .pos)) out') } := by
      dsimp only [paddedBoundaryTr, paddedBoundaryRunNext]
      have hact_def : M.tr q cm.inputSymbol cm.workTapeSymbols = act := rfl
      rw [hact_def, hact_st]
      have hd_eq : clampInputMove 1 act.inputTape = d := by rw [← hbd1]
      rcases hdir with hd | hd <;> simp [hbd1, hd_eq, hd, out']
    rw [hcb1, htr_act, Action.apply_state]
  -- Second step probes the landed input symbol to recover `posBd (M.step cm).inputPos`.
  have hcb2 : P.step (P.step cb) =
      (paddedBoundaryTr M (.checkBd q' (decide (d = .pos)) out')
        (P.step cb).inputSymbol (P.step cb).workTapeSymbols).apply (P.step cb) := by
    rw [step_of_state hcb1_st, paddedBoundaryTM_tr]
  have hout'_eq : out' = decOutTag (M.step cm).output := by
    rw [hcm_step, Action.apply_output, decOutTag_append]
  have hcb2_ip : (P.step (P.step cb)).inputPos = (M.step cm).inputPos := by
    rw [hcb2]
    simp [paddedBoundaryTr, Action.apply_inputPos, hcb1_ip]
  have hcb2_wt : (P.step (P.step cb)).workTapes = (M.step cm).workTapes := by
    rw [hcb2]
    funext i z
    rw [Action.apply_workTapes_eq_ite]
    simp [paddedBoundaryTr, hcb1_wt]
  have hcb2_wp : (P.step (P.step cb)).workTapePos = (M.step cm).workTapePos := by
    rw [hcb2]
    funext i
    simp [paddedBoundaryTr, Action.apply_workTapePos, hcb1_wp]
  refine ⟨hcb1_st, hcb2_ip, hcb2_wt, hcb2_wp, ?_⟩
  rw [hcb2, ← hout'_eq]
  simp only [paddedBoundaryTr, Action.apply_state, Option.some.injEq]
  rw [Cfg.inputSymbol_eq_inputAt, hcb1_ip, hcm_step, Action.apply_inputPos, hd_eq_act]
  exact congrArg (fun b => PaddedBdState.run q' b out')
    (posBd_after_checkBd cm.inputPos act.inputTape hbd1)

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
  have hrun2 : P.runFrom cb 2 = P.step (P.step cb) := by
    rw [runFrom, Function.iterate_succ_apply', Function.iterate_one]
  cases hact_st : act.state with
  | none =>
    -- Halting transition of `M`: absorbed into `.halt` in 1 step with zero head movement.
    have htr_halt : paddedBoundaryTr M (.run q (posBd cm.inputPos) (decOutTag cm.output))
        cm.inputSymbol cm.workTapeSymbols =
        { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
          state := some (.halt (decide (stepDecOutTag (decOutTag cm.output) act.output = 1))
            (posBd cm.inputPos)) } := by
      dsimp only [paddedBoundaryTr]
      change (match act.state with | none => _ | some q' => _) = _
      rw [hact_st]
    have hcb1_st : (P.step cb).state =
        some (.halt (decide (decOutTag (M.step cm).output = 1)) (posBd cm.inputPos)) := by
      rw [hcb1, htr_halt, hcm_step, Action.apply_output, decOutTag_append]
      rfl
    have hcb1_wp : (P.step cb).workTapePos = cm.workTapePos := by
      rw [hcb1, htr_halt]
      funext i
      simp [Action.apply_workTapePos, hwp]
    refine ⟨1, le_rfl, by omega, fun r h1 h2 => ?_, fun r h1 h2 i => ?_, ?_⟩
    · obtain rfl : r = 1 := by omega
      exact ⟨.halt _ _, hrun1 ▸ hcb1_st, trivial⟩
    · obtain rfl : r = 1 := by omega
      exact Or.inl (hrun1 ▸ congrFun hcb1_wp i)
    · rw [hcm_step, Action.apply_state, hact_st, hrun1]
      exact ⟨posBd cm.inputPos, hcm_step ▸ hcb1_st⟩
  | some q' =>
    -- Live transition of `M`: 2 steps if leaving interior zone `1`, else 1 step.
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
    have hout'_eq : out' = decOutTag (M.step cm).output := by
      rw [hcm_step, Action.apply_output, decOutTag_append]
    by_cases hneed : posBd cm.inputPos = 1 ∧ (d = .neg ∨ d = .pos)
    · obtain ⟨hcb1_st, hcb2_ip, hcb2_wt, hcb2_wp, hcb2_st⟩ :=
        paddedBoundaryTM_sim_checkBd M hcm_st hact_st hneed.1 hneed.2 hcb1 hcb1_ip hcb1_wt hcb1_wp
      refine ⟨2, by omega, le_rfl, fun r h1 h2 => ?_, fun r h1 h2 i => ?_, ?_⟩
      · rcases show r = 1 ∨ r = 2 by omega with rfl | rfl
        · exact ⟨.checkBd _ _ _, hrun1 ▸ hcb1_st, trivial⟩
        · refine ⟨_, hrun2 ▸ hcb2_st, ?_⟩
          rw [hrun2, hcb2_ip]
          exact paddedBdInv_run_posBd hne _ _ _
      · rcases show r = 1 ∨ r = 2 by omega with rfl | rfl
        · exact Or.inr (hrun1 ▸ congrFun hcb1_wp i)
        · exact Or.inr (hrun2 ▸ congrFun hcb2_wp i)
      · rw [hcm1_st, hrun2]
        exact ⟨hcb2_st, hcb2_ip, hcb2_wt, hcb2_wp⟩
    · have hcb1_st : (P.step cb).state =
          some (.run q' (posBd (M.step cm).inputPos) (decOutTag (M.step cm).output)) := by
        rw [hcb1, htr_live, ← hout'_eq, Action.apply_state, hcm_step, Action.apply_inputPos]
        exact congrArg some (bdNext_direct hne cm.inputPos act.inputTape
          (fun bd => PaddedBdState.run q' bd out') (fun dir => .checkBd q' dir out') hneed)
      refine ⟨1, le_rfl, by omega, fun r h1 h2 => ?_, fun r h1 h2 i => ?_, ?_⟩
      · obtain rfl : r = 1 := by omega
        refine ⟨_, hrun1 ▸ hcb1_st, ?_⟩
        rw [hrun1, hcb1_ip]
        exact paddedBdInv_run_posBd hne _ _ _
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
    · obtain rfl : r = 0 := Nat.le_zero.mp hr
      simp only [runFrom, Function.iterate_zero_apply, hstep0]
      exact ⟨_, rfl, paddedBdInv_run_posBd hne M.q₀ ⟨1, by omega⟩ 0⟩
    · obtain rfl : r = 0 := Nat.le_zero.mp hr
      simp only [runFrom, Function.iterate_zero_apply, hstep0]
      exact ⟨0, le_rfl, rfl⟩
    · simp only [runFrom, Function.iterate_zero_apply, hstep0]
      exact ⟨rfl, rfl, rfl, rfl⟩
  | succ u ih =>
    obtain ⟨τ, hτ_le, hlive, hvis, hmatch⟩ := ih
    set cm := M.runFrom (M.initCfg input) u
    set cb := P.runFrom (P.step (P.initCfg input)) τ
    have hcm_succ : M.runFrom (M.initCfg input) (u + 1) = M.step cm := runFrom_succ_step M _ u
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
        · have hle : τ ≤ r := by omega
          rw [← Nat.add_sub_of_le hle, runFrom_add]
          exact hlive_δ (r - τ) (by omega) (by omega)
      · by_cases hrτ : r ≤ τ
        · obtain ⟨j, hj, hp⟩ := hvis r hrτ i
          exact ⟨j, by omega, hp⟩
        · have hle : τ ≤ r := by omega
          rw [← Nat.add_sub_of_le hle, runFrom_add]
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
      P.runFrom (P.initCfg input) T = P.runFrom (P.initCfg input) (τ + 1) := by
    intro T hT
    rw [← Nat.add_sub_of_le hT, runFrom_add]
    exact paddedBoundaryTM_halt_runFrom M hhalt_at (T - (τ + 1))
  refine ⟨fun T => ?_, fun T i => ?_, fun T hT => ?_⟩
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
  · refine ⟨bdH, ?_⟩
    rw [hafter T (by omega)]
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

private theorem bdWeakQ_forward_wall {n : ℕ} (hne : 1 ≤ n)
    {q' : State} {bd out' : Fin 3} {dAct : SignType} {pos : Fin (n + 2)}
    (hwk : if bd = 0 then pos.val = 0 else if bd = 2 then pos.val = n + 1
      else 1 ≤ pos.val ∧ pos.val ≤ n)
    (isRight : Bool) (hbd : bd = if isRight then 2 else 0) :
    ((pos.val = 0 → clampInputMove bd dAct ≠ .neg) ∧
      (pos.val = n + 1 → clampInputMove bd dAct ≠ .pos)) ∧
    BdWeakQ (paddedBoundaryRunNext q' bd out' (clampInputMove bd dAct))
      (moveInputPos pos (clampInputMove bd dAct)) := by
  have hlt := pos.isLt
  have hval := val_moveInputPos_eq pos (clampInputMove bd dAct)
  let dLeave : SignType := if isRight then .neg else .pos
  by_cases hlv : dAct = dLeave
  · have hd : clampInputMove bd dAct = dLeave := by
      rw [hbd, hlv, clampInputMove]
      cases isRight <;> decide
    rw [hd] at hval ⊢
    cases isRight
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbd
      simp only [hbd, dLeave, Bool.false_eq_true, ↓reduceIte, SignType.cast] at hwk hval ⊢
      refine ⟨⟨fun _ => by decide, fun hp => by omega⟩, ?_⟩
      simp only [paddedBoundaryRunNext, BdWeakQ, ↓reduceIte]
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      simp only [h10, h12, ↓reduceIte]
      omega
    · simp only [↓reduceIte] at hbd
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      simp only [hbd, h20, ↓reduceIte, dLeave, SignType.cast] at hwk hval ⊢
      refine ⟨⟨fun hp => by omega, fun _ => by decide⟩, ?_⟩
      simp only [paddedBoundaryRunNext, h20, BdWeakQ, ↓reduceIte]
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      simp only [h10, h12, ↓reduceIte]
      omega
  · have hd : clampInputMove bd dAct = 0 := by
      rw [hbd, clampInputMove]
      cases isRight <;> cases dAct <;> first | exact absurd rfl hlv | rfl
    rw [hd]
    refine ⟨⟨fun _ => by decide, fun _ => by decide⟩, ?_⟩
    rw [moveInputPos_zero]
    cases isRight
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbd
      simpa only [hbd, paddedBoundaryRunNext, BdWeakQ, show (0 : SignType) ≠ .pos by decide,
        ↓reduceIte] using hwk
    · simp only [↓reduceIte] at hbd
      simpa only [hbd, paddedBoundaryRunNext, BdWeakQ, show (2 : Fin 3) ≠ 0 by decide,
        show (0 : SignType) ≠ .neg by decide, ↓reduceIte] using hwk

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
  cases q with
  | halt _ _ => simp [lmtInpOk] at hok
  | init =>
    simp only [BdWeakQ] at hwk
    simp only [paddedBoundaryTr, paddedBoundaryNext, Option.getD_some, moveInputPos_zero, BdWeakQ]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [h10, h12, ↓reduceIte]
    exact ⟨⟨fun _ => by decide, fun _ => by decide⟩, hwk⟩
  | checkBd q dir outTag =>
    simp only [BdWeakQ] at hwk
    dsimp only [paddedBoundaryTr, paddedBoundaryNext]
    simp only [Option.getD_some, moveInputPos_zero]
    refine ⟨⟨fun _ => by decide, fun _ => by decide⟩, ?_⟩
    cases hsym : inputAt input pos.val with
    | some b =>
      have hne_none : inputAt input pos.val ≠ none := by
        rw [hsym]
        exact Option.some_ne_none b
      have hbounds : ¬ (pos.val = 0 ∨ input.length < pos.val) :=
        mt (inputAt_eq_none_iff input pos.val).mpr hne_none
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      simp only [BdWeakQ, h10, h12, ↓reduceIte]
      omega
    | none =>
      have hbd_or : pos.val = 0 ∨ input.length < pos.val :=
        (inputAt_eq_none_iff input pos.val).mp hsym
      cases dir with
      | true =>
        simp only [↓reduceIte] at hwk ⊢
        simp only [BdWeakQ, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hwk ⊢
        simp only [BdWeakQ, ↓reduceIte]
        omega
  | run q bd outTag =>
    simp only [BdWeakQ] at hwk
    dsimp only [paddedBoundaryTr, paddedBoundaryNext]
    set act := M.tr q (inputAt input pos.val) w
    cases hact : act.state with
    | none =>
      simp only [Option.getD_some, moveInputPos_zero, BdWeakQ]
      exact ⟨⟨fun _ => by decide, fun _ => by decide⟩, hwk⟩
    | some q' =>
      simp only [Option.getD_some]
      by_cases h0 : bd = 0
      · exact bdWeakQ_forward_wall hne hwk false h0
      · by_cases h2 : bd = 2
        · exact bdWeakQ_forward_wall hne hwk true h2
        · -- Interior zone `bd = 1`: `clampInputMove` is the identity, so step directly.
          have hval := val_moveInputPos_eq pos (clampInputMove bd act.inputTape)
          simp only [h0, h2, ↓reduceIte] at hwk ⊢
          have hd : clampInputMove bd act.inputTape = act.inputTape := by
            rw [clampInputMove]
            simp only [h0, h2, false_and, ↓reduceIte]
          rw [hd] at hval ⊢
          cases ha : act.inputTape with
          | neg =>
            rw [ha] at hval
            have hv : (moveInputPos pos .neg).val = pos.val - 1 := by
              simp only [SignType.cast] at hval
              omega
            refine ⟨⟨fun hp => by omega, fun _ => by decide⟩, ?_⟩
            simp only [paddedBoundaryRunNext, h0, h2, BdWeakQ, Bool.false_eq_true, ↓reduceIte, hv]
            omega
          | pos =>
            rw [ha] at hval
            have hv : (moveInputPos pos .pos).val = pos.val + 1 := by
              simp only [SignType.cast] at hval
              omega
            refine ⟨⟨fun _ => by decide, fun hp => by omega⟩, ?_⟩
            simp only [paddedBoundaryRunNext, h0, h2, BdWeakQ, ↓reduceIte, hv]
            omega
          | zero =>
            have hmv0 : moveInputPos pos .zero = pos := moveInputPos_zero pos
            refine ⟨⟨fun _ => by decide, fun _ => by decide⟩, ?_⟩
            have h10 : (1 : Fin 3) ≠ 0 := by decide
            have h12 : (1 : Fin 3) ≠ 2 := by decide
            dsimp only [paddedBoundaryRunNext]
            rw [ite_eq_right h0, ite_eq_right h2]
            dsimp only [BdWeakQ]
            rw [ite_eq_right h10, ite_eq_right h12, hmv0]
            exact hwk

/-- A non-clamping input-head move by `d` is inverted without clamping by `-d`. -/
private theorem moveInputPos_neg_cancel {m : ℕ} (pos : Fin (m + 2)) (d : SignType)
    (hnc : (pos.val = 0 → d ≠ .neg) ∧ (pos.val = m + 1 → d ≠ .pos)) :
    ((moveInputPos pos d).val = 0 → -d ≠ .neg) ∧
    ((moveInputPos pos d).val = m + 1 → -d ≠ .pos) ∧
    moveInputPos (moveInputPos pos d) (-d) = pos := by
  have hv1 := val_moveInputPos_eq pos d
  have hv2 := val_moveInputPos_eq (moveInputPos pos d) (-d)
  have hlt := pos.isLt
  cases d with
  | zero =>
    refine ⟨fun _ => by decide, fun _ => by decide, ?_⟩
    change moveInputPos (moveInputPos pos 0) 0 = pos
    simp only [moveInputPos_zero]
  | neg =>
    have hne0 : pos.val ≠ 0 := fun h0 => hnc.1 h0 rfl
    have hp : (-SignType.neg : SignType) = .pos := rfl
    rw [hp] at hv2 ⊢
    simp only [SignType.cast] at hv1 hv2
    exact ⟨fun _ => by decide, fun h1 => by omega, Fin.ext (by omega)⟩
  | pos =>
    have hne1 : pos.val ≠ m + 1 := fun h1 => hnc.2 h1 rfl
    have hn : (-SignType.pos : SignType) = .neg := rfl
    rw [hn] at hv2 ⊢
    simp only [SignType.cast] at hv1 hv2
    exact ⟨fun h0 => by omega, fun _ => by decide, Fin.ext (by omega)⟩

/-- Cancellation corollary of `moveInputPos_neg_cancel`. -/
theorem moveInputPos_neg_cancel_eq {m : ℕ} (pos : Fin (m + 2)) (d : SignType)
    (hnc : (pos.val = 0 → d ≠ .neg) ∧ (pos.val = m + 1 → d ≠ .pos)) :
    moveInputPos (moveInputPos pos d) (-d) = pos := by
  obtain ⟨_, _, heq⟩ := moveInputPos_neg_cancel pos d hnc
  exact heq

private theorem bdWeakQ_backward_wall {input : List Bool}
    {q q' : State} {bd outTag out' : Fin 3} {inp : Option Bool} {dAct : SignType}
    {pos : Fin (input.length + 2)}
    (hok : lmtInpOk (PaddedBdState.run q bd outTag) inp = true)
    (hwk : BdWeakQ (paddedBoundaryRunNext q' bd out' (clampInputMove bd dAct)) pos)
    (isRight : Bool) (hbd : bd = if isRight then 2 else 0) :
    BackwardSafe (.run q bd outTag) inp (clampInputMove bd dAct) pos := by
  let dLeave : SignType := if isRight then .neg else .pos
  have hinp_none : inp = none := by
    have hne1 : bd ≠ 1 := by
      rw [hbd]
      cases isRight <;> decide
    simpa only [lmtInpOk, hne1, ↓reduceIte, Option.isNone_iff_eq_none] using hok
  by_cases hlv : dAct = dLeave
  · -- Leaving the sentinel wall into interior zone `1`.
    have hd : clampInputMove bd dAct = dLeave := by
      rw [hbd, hlv, clampInputMove]
      cases isRight <;> decide
    rw [hd] at hwk ⊢
    have hwk1 : 1 ≤ pos.val ∧ pos.val ≤ input.length := by
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      cases isRight
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbd
        simpa only [hbd, dLeave, paddedBoundaryRunNext, Bool.false_eq_true, ↓reduceIte, BdWeakQ,
          h10, h12] using hwk
      · simp only [↓reduceIte] at hbd
        simpa only [hbd, dLeave, paddedBoundaryRunNext, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
          BdWeakQ, h10, h12] using hwk
    have hnc : (pos.val = 0 → -dLeave ≠ .neg) ∧ (pos.val = input.length + 1 → -dLeave ≠ .pos) :=
      ⟨fun hp => by omega, fun hp => by omega⟩
    obtain ⟨h1, h2, h3⟩ := moveInputPos_neg_cancel pos (-dLeave) hnc
    rw [neg_neg] at h1 h2 h3
    refine ⟨hnc, ⟨h1, h2⟩, h3, fun hmat => ?_⟩
    rw [hinp_none] at hmat
    have hor := (inputAt_eq_none_iff input _).mp hmat
    have hlt := (moveInputPos pos (-dLeave)).isLt
    have hv := val_moveInputPos_eq pos (-dLeave)
    cases isRight
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbd
      have hn : (-dLeave : SignType) = .neg := rfl
      rw [hn] at hv hor hlt ⊢
      simp only [SignType.cast] at hv
      simp only [hbd, BdWeakQ, ↓reduceIte]
      omega
    · simp only [↓reduceIte] at hbd
      have hp : (-dLeave : SignType) = .pos := rfl
      rw [hp] at hv hor hlt ⊢
      simp only [SignType.cast] at hv
      simp only [hbd, BdWeakQ, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      omega
  · -- Clamped at the sentinel wall (`d = 0`): position does not move.
    have hd : clampInputMove bd dAct = 0 := by
      rw [hbd, clampInputMove]
      cases isRight <;> cases dAct <;> first | exact absurd rfl hlv | rfl
    rw [hd] at hwk ⊢
    have hnc0 : (pos.val = 0 → -(0 : SignType) ≠ .neg) ∧
        (pos.val = input.length + 1 → -(0 : SignType) ≠ .pos) :=
      ⟨fun _ => by decide, fun _ => by decide⟩
    obtain ⟨h1, h2, h3⟩ := moveInputPos_neg_cancel pos (-(0 : SignType)) hnc0
    rw [neg_neg] at h1 h2 h3
    refine ⟨hnc0, ⟨h1, h2⟩, h3, fun _ => ?_⟩
    have hmv0 : moveInputPos pos (-(0 : SignType)) = pos := moveInputPos_zero pos
    rw [hmv0]
    cases isRight
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbd
      simpa only [hbd, paddedBoundaryRunNext, show (0 : SignType) ≠ .pos by decide, ↓reduceIte,
        BdWeakQ] using hwk
    · simp only [↓reduceIte] at hbd
      simpa only [hbd, paddedBoundaryRunNext, show (2 : Fin 3) ≠ 0 by decide,
        show (0 : SignType) ≠ .neg by decide, ↓reduceIte, BdWeakQ] using hwk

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
  have hneg_rev : ∀ (d : SignType),
      ((pos.val = 0 → -d ≠ .neg) ∧ (pos.val = input.length + 1 → -d ≠ .pos)) →
      (((moveInputPos pos (-d)).val = 0 → d ≠ .neg) ∧
        ((moveInputPos pos (-d)).val = input.length + 1 → d ≠ .pos)) ∧
        moveInputPos (moveInputPos pos (-d)) d = pos := fun d hnc => by
    obtain ⟨h1, h2, h3⟩ := moveInputPos_neg_cancel pos (-d) hnc
    rw [neg_neg] at h1 h2 h3
    exact ⟨⟨h1, h2⟩, h3⟩
  rcases r with ⟨q, inp, w, hok⟩
  dsimp only [lmtStepNext, LmtStep.action] at hwk ⊢
  have hmv_neg0 : moveInputPos pos (-(0 : SignType)) = pos := moveInputPos_zero pos
  have hnc0 : (pos.val = 0 → -(0 : SignType) ≠ .neg) ∧
      (pos.val = input.length + 1 → -(0 : SignType) ≠ .pos) :=
    ⟨fun _ => by decide, fun _ => by decide⟩
  obtain ⟨hfwd0, hcan0⟩ := hneg_rev 0 hnc0
  cases q with
  | halt _ _ => simp [lmtInpOk] at hok
  | init =>
    refine ⟨hnc0, hfwd0, hcan0, fun hmat => ?_⟩
    simp only [paddedBoundaryTr, hmv_neg0] at hmat ⊢
    cases h_inp : inp with
    | none => simp [lmtInpOk, h_inp] at hok
    | some b =>
      rw [h_inp] at hmat
      exact hsym_bounds pos b hmat
  | checkBd q dir outTag =>
    refine ⟨hnc0, hfwd0, hcan0, fun hmat => ?_⟩
    simp only [paddedBoundaryTr, hmv_neg0] at hmat ⊢
    dsimp only [paddedBoundaryNext, paddedBoundaryTr] at hwk
    simp only [Option.getD_some] at hwk
    cases h_inp : inp with
    | some b =>
      rw [h_inp] at hmat
      have hb := hsym_bounds pos b hmat
      simp only [BdWeakQ]
      split_ifs <;> omega
    | none =>
      rw [h_inp] at hwk
      cases dir with
      | true =>
        simp only [↓reduceIte, BdWeakQ, show (2 : Fin 3) ≠ 0 by decide] at hwk ⊢
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, BdWeakQ] at hwk ⊢
        omega
  | run q bd outTag =>
    dsimp only [paddedBoundaryTr, paddedBoundaryNext] at hwk ⊢
    set act := M.tr q inp w
    cases hact : act.state with
    | none =>
      rw [hact] at hwk
      simp only [Option.getD_some, BdWeakQ] at hwk
      refine ⟨hnc0, hfwd0, hcan0, fun _ => ?_⟩
      simp only [hmv_neg0, BdWeakQ]
      exact hwk
    | some q' =>
      rw [hact] at hwk
      simp only [Option.getD_some] at hwk
      by_cases h0 : bd = 0
      · exact bdWeakQ_backward_wall hok hwk false h0
      · by_cases h2 : bd = 2
        · exact bdWeakQ_backward_wall hok hwk true h2
        · -- Interior zone `bd = 1`: `inp` is non-blank and `clampInputMove` is the identity.
          have hbd1 : bd = 1 := by omega
          have hinp_some : ∃ b, inp = some b := by
            simp only [lmtInpOk, hbd1, ↓reduceIte, Option.isSome_iff_exists] at hok
            exact hok
          have hd : clampInputMove bd act.inputTape = act.inputTape := by
            rw [clampInputMove]
            simp only [h0, h2, false_and, ↓reduceIte]
          rw [hd] at hwk ⊢
          have hnc : (pos.val = 0 → -act.inputTape ≠ .neg) ∧
              (pos.val = input.length + 1 → -act.inputTape ≠ .pos) := by
            cases ha : act.inputTape with
            | neg =>
              rw [ha] at hwk
              simp only [paddedBoundaryRunNext, h0, h2, BdWeakQ, Bool.false_eq_true,
                ↓reduceIte] at hwk
              exact ⟨fun _ => by decide, fun hp => by omega⟩
            | pos =>
              rw [ha] at hwk
              simp only [paddedBoundaryRunNext, h0, h2, BdWeakQ, ↓reduceIte] at hwk
              exact ⟨fun hp => by omega, fun _ => by decide⟩
            | zero => exact ⟨fun _ => by decide, fun _ => by decide⟩
          obtain ⟨hfwd, hcan⟩ := hneg_rev act.inputTape hnc
          refine ⟨hnc, hfwd, hcan, fun hmat => ?_⟩
          obtain ⟨b, rfl⟩ := hinp_some
          simp only [BdWeakQ, h0, h2, ↓reduceIte]
          exact hsym_bounds _ b hmat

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
  set r := (inSteps M q)[j.val]'j.isLt
  have hq : lmtStepNext M r = q := (mem_inSteps M q r).mp (List.getElem_mem j.isLt)
  dsimp only [stepIdx]
  rw [hq]
  have hlt : (inSteps M q).idxOf r < (inSteps M q).length :=
    List.idxOf_lt_length_of_mem (List.getElem_mem j.isLt)
  have hget : (inSteps M q)[(inSteps M q).idxOf r]'hlt = (inSteps M q)[j.val]'j.isLt :=
    List.getElem_idxOf hlt
  exact ((inSteps_nodup M q).getElem_inj_iff (i := (inSteps M q).idxOf r) (j := j.val)
    (hi := hlt) (hj := j.isLt)).mp hget

end IncomingSteps

end Cslib.Complexity.LangeMcKenzieTapp
