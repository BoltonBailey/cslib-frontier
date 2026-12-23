/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Boundary-aware single-emit normal form (`normalizeBoundaryTM`)

Compiles any binary `MultiTapeTM` `M` and empty-input fallback `emptyAns` into a boundary-tracking
single-emit normal form `Turing.MultiTapeTM.normalizeBoundaryTM M emptyAns` with:

* a fresh zero-in-degree initial state `BdState.init`,
* unconditional `NoInputClamp` along every reachable configuration from `initCfg input` (even when
  `M` does not halt),
* a single output emission upon halting (`BdState.emitHalt ans`), and
* exact time `2 * t + 3` and space `s` preservation on halting deciders.

## Main definitions

* `Turing.MultiTapeTM.stepDecOutTag`, `Turing.MultiTapeTM.decOutTag`: 3-state output summary
  automaton for Boolean deciders.
* `Turing.MultiTapeTM.BdState`, `Turing.MultiTapeTM.BdState.init`,
  `Turing.MultiTapeTM.BdState.emitHalt`: opaque control-state space of `normalizeBoundaryTM`.
* `Turing.MultiTapeTM.clampInputMove`, `Turing.MultiTapeTM.posBd`: input-boundary zone tracking.
* `Turing.MultiTapeTM.normalizeBoundaryTM`: boundary-aware single-emit normal form.

## Main results

* `Turing.MultiTapeTM.decOutTag_append`, `Turing.MultiTapeTM.moveInputPos_clampInputMove`,
  `Turing.MultiTapeTM.posBd_after_checkBd`, `Turing.MultiTapeTM.bdNext_direct`.
* `Turing.MultiTapeTM.card_bdState_le`: explicit state-count bound `≤ 15 * card State + 3`.
* `Turing.MultiTapeTM.normalizeBoundaryTM_noInputClamp`,
  `Turing.MultiTapeTM.normalizeBoundaryTM_spec`,
  `Turing.MultiTapeTM.normalizeBoundaryTM_first_emitHalt`.

## References

* [C. H. Bennett, *Logical Reversibility of Computation*][Bennett1973]
-/

public section

namespace Turing.MultiTapeTM

/-! ### Output-summary tag and boundary-zone arithmetic -/

/-- Output-summary automaton for Boolean deciders: `0` = `[]`, `1` = `[true]`, `2` = other. -/
@[expose] def stepDecOutTag (tag : Fin 3) (o : Option Bool) : Fin 3 :=
  match o with
  | none => tag
  | some b => if tag = 0 then (if b then 1 else 2) else 2

/-- Output tag of a list of Booleans (`0` = `[]`, `1` = `[true]`, `2` = other). -/
@[expose] def decOutTag (w : List Bool) : Fin 3 :=
  if w = [] then 0 else if w = [true] then 1 else 2

/-- Appending an optional output symbol updates `decOutTag` via `stepDecOutTag`. -/
theorem decOutTag_append (w : List Bool) (o : Option Bool) :
    decOutTag (w ++ o.toList) = stepDecOutTag (decOutTag w) o := by
  rcases o with _ | ⟨_ | _⟩ <;> rcases w with _ | ⟨_ | _, _ | ⟨_, _⟩⟩ <;>
    simp [decOutTag, stepDecOutTag]

/-- Effective non-clamping input move given known boundary zone `bd : Fin 3`. -/
@[expose] def clampInputMove (bd : Fin 3) (d : SignType) : SignType :=
  if bd = 0 ∧ d = .neg then 0
  else if bd = 2 ∧ d = .pos then 0
  else d

/-- Boundary zone `bd` of a position `pos : Fin (n + 2)` when `1 ≤ n`. -/
@[expose] def posBd {n : ℕ} (pos : Fin (n + 2)) : Fin 3 :=
  if pos.val = 0 then 0 else if pos.val = n + 1 then 2 else 1

/-- Clamping an input move according to `posBd pos` preserves `moveInputPos pos`. -/
theorem moveInputPos_clampInputMove {n : ℕ} (pos : Fin (n + 2)) (d : SignType) :
    moveInputPos pos (clampInputMove (posBd pos) d) = moveInputPos pos d := by
  have := pos.isLt
  apply Fin.ext
  cases d <;> simp only [clampInputMove, posBd] <;> split_ifs <;> simp_all

/-- Boundary zone computed after stepping off the interior (`posBd pos = 1`) and inspecting the
new input symbol. -/
theorem posBd_after_checkBd {input : List Bool}
    (pos : Fin (input.length + 2)) (dAct : SignType) (hbd1 : posBd pos = 1) :
    (match inputAt input (moveInputPos pos dAct).val with
      | some _ => (1 : Fin 3)
      | none => if decide (dAct = .pos) then 2 else 0) =
    posBd (moveInputPos pos dAct) := by
  have := inputAt_eq_none_iff input (moveInputPos pos dAct).val
  cases hsym : inputAt input (moveInputPos pos dAct).val <;>
    cases dAct <;> simp_all [posBd] <;> grind

/-- Boundary zone update on a direct (non-`checkBd`) transition of a boundary-tracking TM. -/
theorem bdNext_direct {α : Type*} {n : ℕ} (hne : 1 ≤ n) (pos : Fin (n + 2))
    (dAct : SignType) (mkRun : Fin 3 → α) (mkCheck : Bool → α)
    (hno : ¬ (posBd pos = 1 ∧
      (clampInputMove (posBd pos) dAct = .neg ∨ clampInputMove (posBd pos) dAct = .pos))) :
    (if posBd pos = 0 then
       if clampInputMove (posBd pos) dAct = .pos then mkRun 1 else mkRun 0
     else if posBd pos = 2 then
       if clampInputMove (posBd pos) dAct = .neg then mkRun 1 else mkRun 2
     else match clampInputMove (posBd pos) dAct with
       | .zero => mkRun 1
       | .neg => mkCheck false
       | .pos => mkCheck true) =
    mkRun (posBd (moveInputPos pos dAct)) := by
  have := pos.isLt
  by_cases h0 : pos.val = 0
  · cases dAct <;> simp_all [posBd, clampInputMove]; grind
  · by_cases h1 : pos.val = n + 1
    · cases dAct <;> simp_all [posBd, clampInputMove]; grind
    · cases dAct <;> simp_all [posBd, clampInputMove]

/-- A machine satisfying `ComputesInTimeAndSpace input out t s` is halted at time `t` with output
`out`. -/
theorem runFrom_output_eq_of_halted {k : ℕ} {Symbol State : Type*}
    (M : MultiTapeTM k Symbol State) {input out : List Symbol} {t s : ℕ}
    (hM : M.ComputesInTimeAndSpace input out t s) :
    (M.runFrom (M.initCfg input) t).Halted ∧ (M.runFrom (M.initCfg input) t).output = out :=
  hM.runFrom_of_le le_rfl

/-! ### Control state space and transition function of `normalizeBoundaryTM` -/

variable {k : ℕ} {State : Type*}

/-- Internal control state of `normalizeBoundaryTM`: tracks input-boundary zone `bd : Fin 3`
(`0` = left wall `0`, `1` = strictly inside `1 .. n`, `2` = right wall `n + 1`) and output summary
`Fin 3`, with a fresh zero-in-degree `init` state and single-emit halting states `emitHalt b`. -/
private inductive BdStateImpl (State : Type*) where
  | init
  | run (q : State) (bd : Fin 3) (outTag : Fin 3)
  | checkBd (q : State) (dir : Bool) (outTag : Fin 3)
  | emitHalt (ans : Bool)
  deriving DecidableEq

/-- Control state type of `normalizeBoundaryTM`. -/
def BdState (State : Type*) : Type _ := BdStateImpl State

private def bdStateToSum :
    BdStateImpl State → Unit ⊕ (State × Fin 3 × Fin 3) ⊕ (State × Bool × Fin 3) ⊕ Bool
  | .init => .inl ()
  | .run q b o => .inr (.inl (q, b, o))
  | .checkBd q d o => .inr (.inr (.inl (q, d, o)))
  | .emitHalt ans => .inr (.inr (.inr ans))

private theorem bdStateToSum_injective :
    Function.Injective (bdStateToSum (State := State)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [bdStateToSum]

private instance [Finite State] : Finite (BdStateImpl State) := by
  have : Fintype State := Fintype.ofFinite State
  exact Finite.of_injective bdStateToSum bdStateToSum_injective

instance [Finite State] : Finite (BdState State) :=
  inferInstanceAs (Finite (BdStateImpl State))

noncomputable instance : DecidableEq (BdState State) :=
  Classical.decEq _

noncomputable instance [Finite State] : Fintype (BdState State) :=
  Fintype.ofFinite _

/-- Initial control state of `normalizeBoundaryTM`. -/
noncomputable def BdState.init : BdState State := BdStateImpl.init

/-- Halting single-emission control state of `normalizeBoundaryTM`. -/
noncomputable def BdState.emitHalt (ans : Bool) : BdState State :=
  BdStateImpl.emitHalt ans

/-- `BdState.init` is distinct from every `BdState.emitHalt ans`. -/
theorem BdState.init_ne_emitHalt (ans : Bool) :
    (BdState.init : BdState State) ≠ BdState.emitHalt ans := by
  rintro ⟨⟩

/-- `BdState.emitHalt` is injective. -/
theorem BdState.emitHalt_injective :
    Function.Injective (BdState.emitHalt (State := State)) := by
  exact fun _ _ h => BdStateImpl.emitHalt.inj h

/-- Explicit cardinality bound on `BdState State`. -/
theorem card_bdState_le [Fintype State] :
    Fintype.card (BdState State) ≤ 15 * Fintype.card State + 3 := by
  let f : BdState State → Unit ⊕ (State × Fin 3 × Fin 3) ⊕ (State × Bool × Fin 3) ⊕ Bool :=
    bdStateToSum
  have h := Fintype.card_le_of_injective f bdStateToSum_injective
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool] at h
  omega

private noncomputable def normalizeBoundaryTr (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    BdStateImpl State → Option Bool → (Fin k → Option Bool) → Action k Bool (BdStateImpl State)
  | .init, none, _ =>
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := some (.emitHalt emptyAns) }
  | .init, some _, _ =>
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := some (.run M.q₀ 1 0) }
  | .run q bd outTag, inp, work =>
    let act := M.tr q inp work
    let out' := stepDecOutTag outTag act.output
    let d := clampInputMove bd act.inputTape
    let nextSt : BdStateImpl State :=
      match act.state with
      | none => .emitHalt (decide (out' = 1))
      | some q' =>
        if bd = 0 then
          if d = .pos then .run q' 1 out' else .run q' 0 out'
        else if bd = 2 then
          if d = .neg then .run q' 1 out' else .run q' 2 out'
        else
          match d with
          | .zero => .run q' 1 out'
          | .neg => .checkBd q' false out'
          | .pos => .checkBd q' true out'
    { inputTape := d, workTapes := act.workTapes, output := none, state := some nextSt }
  | .checkBd q dir outTag, inp, _ =>
    let bd' : Fin 3 :=
      match inp with
      | some _ => 1
      | none => if dir then 2 else 0
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := some (.run q bd' outTag) }
  | .emitHalt ans, _, _ =>
    { inputTape := 0, workTapes := fun _ => (none, 0), output := some ans, state := none }

private noncomputable def normalizeBoundaryTMImpl
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) : MultiTapeTM k Bool (BdStateImpl State) :=
  ofTr .init (normalizeBoundaryTr M emptyAns)

/-- Boundary-aware single-emit normal form of a binary `MultiTapeTM` `M` parameterized by an
empty-input output bit `emptyAns`. Preserves the number of work tapes `k`, enforces
`NoInputClamp` on every configuration reachable from `initCfg input`, and emits a single bit on
halting (`[emptyAns]` on `input = []`, or `[decide (decOutTag out = 1)]` when `M` halts with
output `out` on a non-empty input). When `M.ComputesInTimeAndSpace input [b] t s` and
`input = [] → emptyAns = b`, it computes `[b]` on `input` within time `2 * t + 3` and space `s`
(`normalizeBoundaryTM_spec`). -/
noncomputable def normalizeBoundaryTM
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) : MultiTapeTM k Bool (BdState State) :=
  normalizeBoundaryTMImpl M emptyAns

private theorem normalizeBoundaryTMImpl_tr (M : MultiTapeTM k Bool State)
    (emptyAns : Bool) (q : BdStateImpl State) (inp : Option Bool) (w : Fin k → Option Bool) :
    (normalizeBoundaryTMImpl M emptyAns).tr q inp w = normalizeBoundaryTr M emptyAns q inp w :=
  tr_ofTr _ _ _ _ _

/-- The initial state of `normalizeBoundaryTM M emptyAns` is `BdState.init`. -/
theorem normalizeBoundaryTM_q₀ (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    (normalizeBoundaryTM M emptyAns).q₀ = BdState.init := by
  rfl

/-- Transition of `normalizeBoundaryTM M emptyAns` from `BdState.init` on an empty input (`none`)
jumps to `BdState.emitHalt emptyAns`. -/
theorem normalizeBoundaryTM_tr_init_none
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (w : Fin k → Option Bool) :
    (normalizeBoundaryTM M emptyAns).tr BdState.init none w =
      { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
        state := some (BdState.emitHalt emptyAns) } := by
  exact tr_ofTr _ _ _ _ _

/-- Transition of `normalizeBoundaryTM M emptyAns` from `BdState.init` on a non-empty input
(`some b`) enters a live non-`init` state without moving heads or emitting output. -/
theorem normalizeBoundaryTM_tr_init_some
    (M : MultiTapeTM k Bool State) (emptyAns b : Bool) (w : Fin k → Option Bool) :
    ((normalizeBoundaryTM M emptyAns).tr BdState.init (some b) w).inputTape = 0 ∧
      ((normalizeBoundaryTM M emptyAns).tr BdState.init (some b) w).workTapes =
        (fun _ => (none, 0)) ∧
      ((normalizeBoundaryTM M emptyAns).tr BdState.init (some b) w).output = none ∧
      ((normalizeBoundaryTM M emptyAns).tr BdState.init (some b) w).state.isSome = true ∧
      ((normalizeBoundaryTM M emptyAns).tr BdState.init (some b) w).state ≠ some BdState.init := by
  simp [BdState, normalizeBoundaryTM, normalizeBoundaryTMImpl, tr_ofTr, BdState.init,
    normalizeBoundaryTr]

/-- Transition of `normalizeBoundaryTM M emptyAns` from `BdState.emitHalt ans` emits `ans` and
halts. -/
theorem normalizeBoundaryTM_tr_emitHalt
    (M : MultiTapeTM k Bool State) (emptyAns ans : Bool) (inp : Option Bool)
    (w : Fin k → Option Bool) :
    (normalizeBoundaryTM M emptyAns).tr (BdState.emitHalt ans) inp w =
      { inputTape := 0, workTapes := fun _ => (none, 0), output := some ans,
        state := none } := by
  exact tr_ofTr _ _ _ _ _

/-- No transition of `normalizeBoundaryTM M emptyAns` returns to `BdState.init`. -/
theorem normalizeBoundaryTM_tr_state_ne_init
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (q : BdState State)
    (inp : Option Bool) (w : Fin k → Option Bool) :
    ((normalizeBoundaryTM M emptyAns).tr q inp w).state ≠ some BdState.init := by
  dsimp only [BdState, normalizeBoundaryTM, normalizeBoundaryTMImpl, BdState.init] at q ⊢
  rw [tr_ofTr]
  cases q <;> simp only [normalizeBoundaryTr] <;> repeat' split
  all_goals simp

/-- `normalizeBoundaryTM M emptyAns` halts and emits output iff its source state is
`BdState.emitHalt ans`. -/
theorem normalizeBoundaryTM_tr_halt_and_out_iff
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (q : BdState State)
    (inp : Option Bool) (w : Fin k → Option Bool) :
    (((normalizeBoundaryTM M emptyAns).tr q inp w).state = none ↔
        ∃ ans, q = BdState.emitHalt ans) ∧
      (((normalizeBoundaryTM M emptyAns).tr q inp w).output.isSome = true ↔
        ∃ ans, q = BdState.emitHalt ans) := by
  dsimp only [BdState, normalizeBoundaryTM, normalizeBoundaryTMImpl, BdState.emitHalt] at q ⊢
  rw [tr_ofTr]
  cases q <;> cases inp <;> simp [normalizeBoundaryTr]

/-! ### Unconditional boundary safety (`normalizeBoundaryTM_noInputClamp`) -/

private theorem normalizeBoundaryTM_empty_runs {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    Mbd.runFrom (Mbd.initCfg []) 1 =
      Cfg.mk (some (.emitHalt emptyAns)) ⟨1, by decide⟩ (fun _ _ => none) (fun _ => 0) [] ∧
    Mbd.runFrom (Mbd.initCfg []) 2 =
      Cfg.mk none ⟨1, by decide⟩ (fun _ _ => none) (fun _ => 0) [emptyAns] := by
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  have h1 : Mbd.runFrom (Mbd.initCfg []) 1 =
      Cfg.mk (some (.emitHalt emptyAns)) ⟨1, by decide⟩ (fun _ _ => none) (fun _ => 0) [] := by
    rw [runFrom, Function.iterate_one, step_of_state (q := .init) rfl, normalizeBoundaryTMImpl_tr,
      show (Mbd.initCfg []).inputSymbol = none from inputSymbol_eq_none_of_boundary (Or.inr rfl)]
    apply Cfg.ext <;> rfl
  refine ⟨h1, ?_⟩
  rw [runFrom_succ, h1, step_of_state (q := .emitHalt emptyAns) rfl, normalizeBoundaryTMImpl_tr]
  apply Cfg.ext <;> rfl

private def BdInvStrong {k : ℕ} {State : Type*} {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) : Prop :=
  match c.state with
  | none => True
  | some .init => c.inputPos.val = 1
  | some (.run _ bd _) => bd = posBd c.inputPos
  | some (.checkBd _ dir _) =>
    if dir then 2 ≤ c.inputPos.val else c.inputPos.val ≤ input.length - 1
  | some (.emitHalt _) => True

private theorem noInputClamp_of_bdInvStrong {k : ℕ} {State : Type*} (M : MultiTapeTM k Bool State)
    (emptyAns : Bool) {input : List Bool} {c : Cfg k Bool (BdStateImpl State) input}
    (h : BdInvStrong c) : (normalizeBoundaryTMImpl M emptyAns).NoInputClamp c := by
  cases hst : c.state with
  | none => simp [NoInputClamp, hst]
  | some q =>
    simp only [NoInputClamp, hst, normalizeBoundaryTMImpl_tr]
    cases q with
    | init | checkBd _ _ _ => cases c.inputSymbol <;> simp [normalizeBoundaryTr]
    | emitHalt _ => simp [normalizeBoundaryTr]
    | run q _ _ =>
      simp only [BdInvStrong, hst] at h
      cases (M.tr q c.inputSymbol c.workTapeSymbols).inputTape <;>
        simp only [normalizeBoundaryTr, h, clampInputMove, posBd] <;> split_ifs <;> simp_all

private theorem normalizeBoundaryTMImpl_step_checkBd (M : MultiTapeTM k Bool State)
    (emptyAns : Bool) {input : List Bool} {c : Cfg k Bool (BdStateImpl State) input}
    {q : State} {dir : Bool} {outTag : Fin 3} (hst : c.state = some (.checkBd q dir outTag)) :
    (normalizeBoundaryTMImpl M emptyAns).step c =
      Cfg.mk (some (.run q (match c.inputSymbol with
        | some _ => 1
        | none => if dir then 2 else 0) outTag)) c.inputPos c.workTapes c.workTapePos c.output := by
  rw [step_of_state hst, normalizeBoundaryTMImpl_tr]
  apply Cfg.ext <;> simp [normalizeBoundaryTr]

private theorem bdInvStrong_step (M : MultiTapeTM k Bool State)
    (emptyAns : Bool) {input : List Bool} (hne : 1 ≤ input.length)
    {c : Cfg k Bool (BdStateImpl State) input} (h : BdInvStrong c) :
    BdInvStrong ((normalizeBoundaryTMImpl M emptyAns).step c) := by
  cases hst : c.state with
  | none => rwa [step_of_halt hst]
  | some q =>
    simp only [BdInvStrong, hst] at h
    have := c.inputPos.isLt
    cases q with
    | emitHalt _ =>
      simp [step_of_state hst, normalizeBoundaryTMImpl_tr, normalizeBoundaryTr, BdInvStrong]
    | init =>
      simp only [step_of_state hst, normalizeBoundaryTMImpl_tr,
        inputSymbolInner (cfg := c) 0 (by omega) (by omega), normalizeBoundaryTr,
        BdInvStrong, Action.apply_state, Action.apply_inputPos, moveInputPos_zero]
      grind [posBd]
    | checkBd _ dir _ =>
      have := inputAt_eq_none_iff input c.inputPos.val
      rw [normalizeBoundaryTMImpl_step_checkBd M emptyAns hst]
      simp only [BdInvStrong, Cfg.inputSymbol_eq_inputAt]
      cases hs : inputAt input c.inputPos.val <;> cases dir <;> grind [posBd]
    | run q _ outTag =>
      rw [step_of_state hst, normalizeBoundaryTMImpl_tr, h]
      dsimp only [normalizeBoundaryTr]
      set act := M.tr q c.inputSymbol c.workTapeSymbols
      cases act.state with
      | none => simp [BdInvStrong]
      | some q' =>
        by_cases hchk : posBd c.inputPos = 1 ∧
            (clampInputMove (posBd c.inputPos) act.inputTape = .neg ∨
              clampInputMove (posBd c.inputPos) act.inputTape = .pos)
        · have ⟨hlo, hhi⟩ : 1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ input.length := by
            have := hchk.1
            grind [posBd]
          cases act.inputTape <;> simp_all [BdInvStrong, clampInputMove]
        · simpa only [BdInvStrong, Action.apply_state, Action.apply_inputPos,
            bdNext_direct hne c.inputPos act.inputTape
              (fun b => BdStateImpl.run q' b (stepDecOutTag outTag act.output))
              (fun dir => .checkBd q' dir (stepDecOutTag outTag act.output)) hchk] using
            (congrArg posBd (moveInputPos_clampInputMove c.inputPos act.inputTape)).symm

/-- `normalizeBoundaryTM` unconditionally satisfies `NoInputClamp` at every step count `r` along
the run from `initCfg input` on any `input : List Bool` (even when `M` does not halt on `input`). -/
theorem normalizeBoundaryTM_noInputClamp {k : ℕ} {State : Type*} (M : MultiTapeTM k Bool State)
    (emptyAns : Bool) (input : List Bool) (r : ℕ) :
    (normalizeBoundaryTM M emptyAns).NoInputClamp
      ((normalizeBoundaryTM M emptyAns).runFrom
        ((normalizeBoundaryTM M emptyAns).initCfg input) r) := by
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  change Mbd.NoInputClamp (Mbd.runFrom (Mbd.initCfg input) r)
  rcases Nat.eq_zero_or_pos input.length with hlen0 | hne
  · obtain rfl := List.eq_nil_of_length_eq_zero hlen0
    obtain ⟨h1, h2⟩ := normalizeBoundaryTM_empty_runs M emptyAns
    rcases r with _ | _ | m
    · exact noInputClamp_of_zero_move (q := .init) rfl (by
        rw [normalizeBoundaryTMImpl_tr]
        cases (Mbd.initCfg []).inputSymbol <;> rfl)
    · rw [h1]
      exact noInputClamp_of_zero_move (q := .emitHalt emptyAns) rfl (by
        rw [normalizeBoundaryTMImpl_tr]
        rfl)
    · rw [runFrom_eq_of_halt Mbd _ (by omega : 2 ≤ m + 2) (by rw [h2]), h2]
      trivial
  · refine noInputClamp_of_bdInvStrong M emptyAns ?_
    induction r with
    | zero => simp [runFrom, Cfg.init, BdInvStrong, Mbd, normalizeBoundaryTMImpl]
    | succ m ih => exact runFrom_succ _ m ▸ bdInvStrong_step M emptyAns hne ih

/-! ### Step-by-step simulation and resource bounds (`normalizeBoundaryTM_spec`) -/

/-- Simulation relation between a configuration `cm` of `M` and a configuration `cb` of
`normalizeBoundaryTMImpl M emptyAns`. -/
private structure BdMatch {k : ℕ} {State : Type*} {input : List Bool}
    (cm : Cfg k Bool State input) (cb : Cfg k Bool (BdStateImpl State) input) : Prop where
  inputPos : cb.inputPos = cm.inputPos
  workTapes : cb.workTapes = cm.workTapes
  workTapePos : cb.workTapePos = cm.workTapePos
  output : cb.output = []
  state : match cm.state with
    | some q => cb.state = some (.run q (posBd cm.inputPos) (decOutTag cm.output))
    | none => cb.state = some (.emitHalt (decide (decOutTag cm.output = 1)))

private theorem normalizeBoundaryTM_step0_nonempty {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool} (hne : 1 ≤ input.length) :
    BdMatch (M.initCfg input)
      ((normalizeBoundaryTMImpl M emptyAns).step
        ((normalizeBoundaryTMImpl M emptyAns).initCfg input)) := by
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  have hin := inputSymbolInner (cfg := Mbd.initCfg input) 0 rfl (by omega)
  rw [step_of_state (q := .init) rfl, normalizeBoundaryTMImpl_tr, hin]
  refine ⟨by simp [normalizeBoundaryTr, Cfg.init],
    funext fun _ => funext fun _ => by
      simp [Action.apply_workTapes_eq_ite, normalizeBoundaryTr, Cfg.init],
    funext fun _ => by simp [normalizeBoundaryTr, Cfg.init],
    by simp [normalizeBoundaryTr, Cfg.init], ?_⟩
  simp [MultiTapeNTM.initCfg, Cfg.init, normalizeBoundaryTr, decOutTag, posBd,
    List.ne_nil_of_length_pos hne]

private theorem normalizeBoundaryTM_sim_live_step
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool} (hne : 1 ≤ input.length)
    {cm : Cfg k Bool State input} {cb : Cfg k Bool (BdStateImpl State) input} {q : State}
    (hcm_st : cm.state = some q) (hm : BdMatch cm cb) :
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ 2 ∧
      (∀ s, 1 ≤ s → s ≤ δ → (Mbd.runFrom cb s).workTapePos = (M.step cm).workTapePos) ∧
      BdMatch (M.step cm) (Mbd.runFrom cb δ) := by
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  have hcb_st : cb.state = some (.run q (posBd cm.inputPos) (decOutTag cm.output)) := by
    simpa only [hcm_st] using hm.state
  set act := M.tr q cm.inputSymbol cm.workTapeSymbols
  set d := clampInputMove (posBd cm.inputPos) act.inputTape
  set out' := stepDecOutTag (decOutTag cm.output) act.output
  have hcm_step : M.step cm = act.apply cm := step_of_state hcm_st
  have hcb1 : Mbd.step cb =
      (normalizeBoundaryTr M emptyAns (.run q (posBd cm.inputPos) (decOutTag cm.output))
        cm.inputSymbol cm.workTapeSymbols).apply cb := by
    rw [step_of_state hcb_st, normalizeBoundaryTMImpl_tr,
      show cb.inputSymbol = cm.inputSymbol by simp [Cfg.inputSymbol_eq_inputAt, hm.inputPos],
      show cb.workTapeSymbols = cm.workTapeSymbols from
        funext fun i => by simp [Cfg.workTapeSymbols, hm.workTapes, hm.workTapePos]]
  have hout'_eq : decOutTag (M.step cm).output = out' :=
    (congrArg (decOutTag ∘ Cfg.output) hcm_step).trans (decOutTag_append _ _)
  have h1_ip : (Mbd.step cb).inputPos = (M.step cm).inputPos := by
    simpa [hcb1, hcm_step, normalizeBoundaryTr, hm.inputPos] using
      moveInputPos_clampInputMove cm.inputPos act.inputTape
  have h1_wt : (Mbd.step cb).workTapes = (M.step cm).workTapes := funext fun _ => funext fun _ => by
    simp [hcb1, hcm_step, Action.apply_workTapes_eq_ite, normalizeBoundaryTr, hm.workTapes,
      hm.workTapePos, act]
  have h1_wp : (Mbd.step cb).workTapePos = (M.step cm).workTapePos := funext fun _ => by
    simp [hcb1, hcm_step, normalizeBoundaryTr, hm.workTapePos, act]
  have h1_out : (Mbd.step cb).output = [] := by simp [hcb1, normalizeBoundaryTr, hm.output]
  cases hact_st : act.state with
  | none =>
    exact ⟨1, le_rfl, by omega, fun s h1 h2 => (show s = 1 by omega) ▸ h1_wp,
      ⟨h1_ip, h1_wt, h1_wp, h1_out, by
        rw [show (M.step cm).state = none by rw [hcm_step, Action.apply_state, hact_st], hout'_eq]
        simp [runFrom, hcb1, normalizeBoundaryTr, act, hact_st, out']⟩⟩
  | some q' =>
    have hcm1_st : (M.step cm).state = some q' := by rw [hcm_step, Action.apply_state, hact_st]
    by_cases hchk : posBd cm.inputPos = 1 ∧ (d = .neg ∨ d = .pos)
    · have hcb1_st : (Mbd.step cb).state = some (.checkBd q' (decide (d = .pos)) out') := by
        have h1d : clampInputMove 1 act.inputTape = d := hchk.1 ▸ rfl
        rcases hchk.2 with hd | hd <;>
          simp [hcb1, normalizeBoundaryTr, show M.tr q cm.inputSymbol cm.workTapeSymbols = act
            from rfl, hact_st, hchk.1, h1d, hd, out']
      have hcb2 := (runFrom_succ cb 1).trans
        (normalizeBoundaryTMImpl_step_checkBd (c := Mbd.step cb) M emptyAns hcb1_st)
      refine ⟨2, by omega, le_rfl, fun s h1 h2 =>
          (show s = 1 ∨ s = 2 by omega).elim (· ▸ h1_wp) (fun h => by simp [h, hcb2, h1_wp]),
        ⟨by simp [hcb2, h1_ip], by simp [hcb2, h1_wt], by simp [hcb2, h1_wp],
         by simp [hcb2, h1_out], ?_⟩⟩
      rw [hcm1_st, hcb2, hout'_eq]
      simpa only [Cfg.inputSymbol_eq_inputAt, h1_ip, hcm_step, Action.apply_inputPos,
        show d = act.inputTape by simp [d, clampInputMove, hchk.1]] using
        congrArg (fun b => some (BdStateImpl.run q' b out'))
          (posBd_after_checkBd cm.inputPos act.inputTape hchk.1)
    · refine ⟨1, le_rfl, by omega, fun s h1 h2 => (show s = 1 by omega) ▸ h1_wp,
        ⟨h1_ip, h1_wt, h1_wp, h1_out, ?_⟩⟩
      rw [hcm1_st, show Mbd.runFrom cb 1 = Mbd.step cb from rfl, hcb1, hout'_eq]
      simpa only [normalizeBoundaryTr, show M.tr q cm.inputSymbol cm.workTapeSymbols = act from rfl,
        hact_st, Action.apply_state, hcm_step, Action.apply_inputPos] using
        congrArg some (bdNext_direct hne cm.inputPos act.inputTape
          (fun bd => BdStateImpl.run q' bd out') (fun dir => .checkBd q' dir out') hchk)

private theorem normalizeBoundaryTM_sim_nonempty {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool} (hne : 1 ≤ input.length) :
    ∀ t : ℕ, ∃ τ : ℕ, τ ≤ 2 * t ∧
      let Mbd := normalizeBoundaryTMImpl M emptyAns
      (∀ r ≤ τ, ∀ i : Fin k, ∃ j ≤ t,
        (Mbd.runFrom (Mbd.step (Mbd.initCfg input)) r).workTapePos i =
          (M.runFrom (M.initCfg input) j).workTapePos i) ∧
      BdMatch (M.runFrom (M.initCfg input) t)
        (Mbd.runFrom (Mbd.step (Mbd.initCfg input)) τ) := by
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  intro t
  induction t with
  | zero =>
    have h0 := normalizeBoundaryTM_step0_nonempty M emptyAns hne
    refine ⟨0, Nat.zero_le _, fun r hr i => ?_, h0⟩
    obtain rfl := Nat.le_zero.mp hr
    exact ⟨0, le_rfl, congrFun h0.workTapePos i⟩
  | succ t ih =>
    obtain ⟨τ, hτ_le, hvis, hm⟩ := ih
    cases hcm_st : (M.runFrom (M.initCfg input) t).state with
    | none =>
      exact ⟨τ, by omega, fun r hr i => let ⟨j, hj, hp⟩ := hvis r hr i; ⟨j, by omega, hp⟩,
        by rwa [runFrom_succ, step_of_halt hcm_st]⟩
    | some q =>
      obtain ⟨δ, hδ1, hδ2, hδ_wp, hδ_m⟩ :=
        normalizeBoundaryTM_sim_live_step M emptyAns hne hcm_st hm
      refine ⟨τ + δ, by omega, fun r hr i => ?_, by rw [runFrom_succ, runFrom_add]; exact hδ_m⟩
      by_cases hrτ : r ≤ τ
      · obtain ⟨j, hj, hp⟩ := hvis r hrτ i
        exact ⟨j, by omega, hp⟩
      · exact ⟨t + 1, le_rfl, by
          rw [show r = τ + (r - τ) by omega, runFrom_add, runFrom_succ]
          exact congrFun (hδ_wp (r - τ) (by omega) (by omega)) i⟩

private theorem normalizeBoundaryTM_spec_empty {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {b : Bool} {t s : ℕ}
    (hM : M.ComputesInTimeAndSpace [] [b] t s) (hempty : emptyAns = b) :
    (normalizeBoundaryTMImpl M emptyAns).ComputesInTimeAndSpace [] [b] (2 * t + 3) s := by
  subst hempty
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  obtain ⟨h1, h2⟩ := normalizeBoundaryTM_empty_runs M emptyAns
  refine ⟨⟨2, by rw [h2], by rw [h2]⟩,
    (runsInTime_of_halted (by rw [h2])).mono (by omega), fun p => ?_⟩
  refine ((MultiTapeNTM.RunPath.space_le_sum_card (S := fun _ => ({0} : Finset ℤ)) p.toRunPath
    fun _ hc i => ?_).trans (by simp)).trans hM.2.2.numTapes_le
  obtain ⟨j, rfl⟩ := hc
  rw [runPath_apply_eq_runFrom, p.head_eq, Finset.mem_singleton]
  rcases j.val with _ | _ | m
  · rfl
  · rw [h1]
  · rw [runFrom_eq_of_halt Mbd _ (by omega : 2 ≤ m + 2) (by rw [h2]), h2]

private theorem normalizeBoundaryTM_nonempty_space {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool} {b : Bool} {t s τ : ℕ}
    (hM : M.ComputesInTimeAndSpace input [b] t s)
    (hvis : ∀ r ≤ τ, ∀ i : Fin k, ∃ j ≤ t,
      ((normalizeBoundaryTMImpl M emptyAns).runFrom
        ((normalizeBoundaryTMImpl M emptyAns).step
          ((normalizeBoundaryTMImpl M emptyAns).initCfg input)) r).workTapePos i =
        (M.runFrom (M.initCfg input) j).workTapePos i)
    (hwp : ((normalizeBoundaryTMImpl M emptyAns).runFrom
        ((normalizeBoundaryTMImpl M emptyAns).step
          ((normalizeBoundaryTMImpl M emptyAns).initCfg input)) τ).workTapePos =
        (M.runFrom (M.initCfg input) t).workTapePos)
    (hst : ((normalizeBoundaryTMImpl M emptyAns).runFrom
        ((normalizeBoundaryTMImpl M emptyAns).step
          ((normalizeBoundaryTMImpl M emptyAns).initCfg input)) τ).state =
        some (.emitHalt b)) :
    (MultiTapeNTM.RunPath.ofDeterministic (normalizeBoundaryTMImpl M emptyAns)
      ((normalizeBoundaryTMImpl M emptyAns).initCfg input) (τ + 2)).space ≤ s := by
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  let q := MultiTapeNTM.ComputationPath.ofDeterministic M input t
  refine (Finset.sum_le_sum fun i _ => Finset.card_le_card fun z hz => ?_).trans (hM.2.2 q)
  rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead] at hz ⊢
  obtain ⟨_, ⟨idx, rfl⟩, rfl⟩ := hz
  change ∃ c ∈ q.toRunPath,
    c.workTapePos i = (Mbd.runFrom (Mbd.initCfg input) idx.val).workTapePos i
  rcases hval : idx.val with _ | r
  · exact ⟨M.initCfg input, ⟨⟨0, Nat.succ_pos _⟩, rfl⟩, rfl⟩
  · rw [runFrom, Function.iterate_succ_apply, ← runFrom]
    by_cases hr : r ≤ τ
    · obtain ⟨j, hj, hpos⟩ := hvis r hr i
      exact ⟨M.runFrom (M.initCfg input) j, ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩, hpos.symm⟩
    · have hr_eq : r = τ + 1 := by
        have hlt : idx.val < τ + 3 := idx.isLt
        omega
      rw [hr_eq, runFrom_succ, step_of_state hst, normalizeBoundaryTMImpl_tr]
      exact ⟨M.runFrom (M.initCfg input) t, ⟨⟨t, Nat.lt_succ_self _⟩, rfl⟩, by
        simpa [normalizeBoundaryTr] using (congrFun hwp i).symm⟩

/-- When `M.ComputesInTimeAndSpace input [b] t s` and `input = [] → emptyAns = b`,
`normalizeBoundaryTM M emptyAns` computes `[b]` on `input` within time `2 * t + 3` and space `s`,
with `NoInputClamp` along every reachable configuration `runFrom (initCfg input) r`. -/
theorem normalizeBoundaryTM_spec {k : ℕ} {State : Type*} (M : MultiTapeTM k Bool State)
    (emptyAns : Bool) {input : List Bool} {b : Bool} {t s : ℕ}
    (hM : M.ComputesInTimeAndSpace input [b] t s)
    (hempty : input = [] → emptyAns = b) :
    (normalizeBoundaryTM M emptyAns).ComputesInTimeAndSpace input [b] (2 * t + 3) s ∧
      ∀ r, (normalizeBoundaryTM M emptyAns).NoInputClamp
        ((normalizeBoundaryTM M emptyAns).runFrom
          ((normalizeBoundaryTM M emptyAns).initCfg input) r) := by
  refine ⟨?_, normalizeBoundaryTM_noInputClamp M emptyAns input⟩
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  change Mbd.ComputesInTimeAndSpace input [b] (2 * t + 3) s
  rcases Nat.eq_zero_or_pos input.length with hlen0 | hne
  · obtain rfl := List.eq_nil_of_length_eq_zero hlen0
    exact normalizeBoundaryTM_spec_empty M emptyAns hM (hempty rfl)
  · obtain ⟨τ, hτ_le, hvis, hm⟩ := normalizeBoundaryTM_sim_nonempty M emptyAns hne t
    obtain ⟨hcm_halt, hcm_out⟩ := runFrom_output_eq_of_halted M hM
    have hemit : (Mbd.runFrom (Mbd.step (Mbd.initCfg input)) τ).state = some (.emitHalt b) := by
      have htag : decide (decOutTag [b] = 1) = b := by cases b <;> decide
      simpa only [Cfg.Halted.eq_def, hcm_halt, hcm_out, htag] using hm.state
    have hhalt_at : (Mbd.runFrom (Mbd.initCfg input) (τ + 2)).Halted ∧
        (Mbd.runFrom (Mbd.initCfg input) (τ + 2)).output = [b] := by
      rw [show τ + 2 = (τ + 1) + 1 by omega, runFrom, Function.iterate_succ_apply, ← runFrom,
        runFrom_succ, step_of_state hemit, normalizeBoundaryTMImpl_tr]
      exact ⟨rfl, by
        simp only [Mbd, Action.apply_output, normalizeBoundaryTr, Option.toList_some, hm.output,
          List.nil_append]⟩
    rw [computesInTimeAndSpace_iff_exists_runPath]
    exact ⟨MultiTapeNTM.RunPath.ofDeterministic Mbd (Mbd.initCfg input) (τ + 2),
      rfl, hhalt_at.1, hhalt_at.2, by dsimp [MultiTapeNTM.RunPath.ofDeterministic]; omega,
      normalizeBoundaryTM_nonempty_space M emptyAns hM hvis hm.workTapePos hemit⟩

/-! ### Live prefix and first `emitHalt` characterization -/

/-- Until `normalizeBoundaryTM` reaches an `emitHalt` state, every configuration along its run is
live and has empty output. -/
private theorem normalizeBoundaryTM_live_at {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (input : List Bool) {m : ℕ}
    (hno : ∀ j < m, ¬ ∃ ans, ((normalizeBoundaryTM M emptyAns).runFrom
        ((normalizeBoundaryTM M emptyAns).initCfg input) j).state =
        some (BdState.emitHalt ans)) :
    (∃ q : BdState State,
      ((normalizeBoundaryTM M emptyAns).runFrom
        ((normalizeBoundaryTM M emptyAns).initCfg input) m).state = some q) ∧
    ((normalizeBoundaryTM M emptyAns).runFrom
      ((normalizeBoundaryTM M emptyAns).initCfg input) m).output = [] := by
  induction m with
  | zero => exact ⟨⟨BdState.init, rfl⟩, rfl⟩
  | succ m ih =>
    obtain ⟨⟨q, hq_st⟩, hq_out⟩ := ih (fun i hi => hno i (by omega))
    have hne : ¬ ∃ ans, q = BdState.emitHalt ans := fun ⟨ans, heq⟩ =>
      hno m (Nat.lt_succ_self m) ⟨ans, heq ▸ hq_st⟩
    set c := (normalizeBoundaryTM M emptyAns).runFrom
      ((normalizeBoundaryTM M emptyAns).initCfg input) m
    obtain ⟨h1, h2⟩ := normalizeBoundaryTM_tr_halt_and_out_iff M emptyAns q
      c.inputSymbol c.workTapeSymbols
    rw [runFrom_succ, step_of_state hq_st]
    exact ⟨Option.ne_none_iff_exists'.mp (mt h1.mp hne), by
      have hout : ((normalizeBoundaryTM M emptyAns).tr q c.inputSymbol c.workTapeSymbols).output =
          none := Option.eq_none_iff_forall_ne_some.mpr fun _ hb => hne (h2.mp (hb ▸ rfl))
      simp only [Action.apply_output, hq_out, hout, Option.toList_none, List.append_nil]⟩

/-- Any halting decider run of `normalizeBoundaryTM M emptyAns` within time `2 * t + 3` hits
`BdState.emitHalt b` for the first time at some step `m₀ ≤ 2 * t + 2`. -/
theorem normalizeBoundaryTM_first_emitHalt {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool} {b : Bool} {t s : ℕ}
    (hMbd_comp : (normalizeBoundaryTM M emptyAns).ComputesInTimeAndSpace input [b] (2 * t + 3) s) :
    ∃ m₀ ≤ 2 * t + 2,
      (∀ j < m₀, ¬ ∃ a, ((normalizeBoundaryTM M emptyAns).runFrom
        ((normalizeBoundaryTM M emptyAns).initCfg input) j).state = some (BdState.emitHalt a)) ∧
      ((normalizeBoundaryTM M emptyAns).runFrom
        ((normalizeBoundaryTM M emptyAns).initCfg input) m₀).state = some (BdState.emitHalt b) := by
  classical
  let Mbd := normalizeBoundaryTM M emptyAns
  obtain ⟨hMbd_halt, hMbd_out⟩ := runFrom_output_eq_of_halted Mbd hMbd_comp
  have hnot_live : ¬ ∀ j < 2 * t + 3, ¬ ∃ ans,
      (Mbd.runFrom (Mbd.initCfg input) j).state = some (BdState.emitHalt ans) := fun hno => by
    obtain ⟨⟨q, hq⟩, _⟩ := normalizeBoundaryTM_live_at M emptyAns input hno
    exact Option.some_ne_none q (hq.symm.trans hMbd_halt)
  have hex : ∃ m, ∃ ans, (Mbd.runFrom (Mbd.initCfg input) m).state =
      some (BdState.emitHalt ans) :=
    by_contra fun h => hnot_live fun j _ hj => h ⟨j, hj⟩
  set m₀ := Nat.find hex
  have hno : ∀ j < m₀, ¬ ∃ ans, (Mbd.runFrom (Mbd.initCfg input) j).state =
      some (BdState.emitHalt ans) := fun j hj => Nat.find_min hex hj
  obtain ⟨ans, hans⟩ := Nat.find_spec hex
  have hm₀_lt : m₀ < 2 * t + 3 :=
    lt_of_not_ge fun hge => hnot_live fun j hj => hno j (by omega)
  have hout_m₀ := (normalizeBoundaryTM_live_at M emptyAns input hno).2
  have hhalt_m₀ : (Mbd.runFrom (Mbd.initCfg input) (m₀ + 1)).Halted ∧
      (Mbd.runFrom (Mbd.initCfg input) (m₀ + 1)).output = [ans] := by
    rw [runFrom_succ, step_of_state hans, normalizeBoundaryTM_tr_emitHalt]
    exact ⟨rfl, by
      simp only [Mbd, m₀, Action.apply_output, hout_m₀, Option.toList_some, List.nil_append]⟩
  have heq := runFrom_eq_of_halt Mbd (Mbd.initCfg input) (by omega : m₀ + 1 ≤ 2 * t + 3) hhalt_m₀.1
  exact ⟨m₀, by omega, hno, (List.cons.inj (hhalt_m₀.2.symm.trans (heq ▸ hMbd_out))).1 ▸ hans⟩

end Turing.MultiTapeTM
