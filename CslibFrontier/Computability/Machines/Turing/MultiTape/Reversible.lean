/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reversible multi-tape Turing machines, `RevTISP`, and Bennett (1973)

Defines reversibility directly as a predicate `Turing.MultiTapeTM.IsReversible` on the library's
canonical deterministic multi-tape Turing machine type `Turing.MultiTapeTM` (no parallel machine
type), together with the reversible time-space classes `Cslib.Complexity.RevTISP` and `RevDTIME`
and Bennett's (1973) clean linear-time reversible simulation [Bennett1973].

## Reversibility and input-head clamping

In upstream `Turing.Cfg`, the read-only input head lives in `Fin (input.length + 2)`, where both
the left endmarker (`0`) and right endmarker (`input.length + 1`) read `none`, and
`Turing.moveInputPos` clamps moves past `0` or `input.length + 1`. Because both endmarkers share
the symbol `none`, on `input = []` any live transition moving left or right on `none` would clamp
one of `{0, 1}` onto the other. `Turing.MultiTapeTM.NoInputClamp` therefore forbids clamping
moves against either boundary wall; `Turing.MultiTapeTM.IsReversible` requires:

1. Every reachable configuration from `tm.initCfg input` satisfies `tm.NoInputClamp` (the machine
   never rams into an input boundary wall).
2. `tm.step` is globally injective on **all** live non-clamping configurations sharing an input
   word (including unreachable ones), matching backward-deterministic configuration graphs
   [Bennett1973].

Notice that halted configurations self-loop under `tm.step`, so injectivity is stated on live
(`¬c.Halted`) configurations. `Turing.MultiTapeTM.IsReversible.of_local` reduces global
reversibility to a local finite transition-table injectivity condition (Bennett's move/write
separation).

## Boundary normal form and Bennett (1973)

* `Turing.MultiTapeTM.normalizeBoundaryTM`: compiles any binary `MultiTapeTM` and empty-input
  fallback `emptyAns` into a boundary-tracking single-emit normal form with a fresh zero-in-degree
  initial state, `NoInputClamp` along every reachable configuration from `initCfg input`, and a
  single output emission upon halting; when `M.ComputesInTimeAndSpace input [b] t s` and
  `input = [] → emptyAns = b`, it computes `[b]` on `input` within time `2 * t + 3` and space `s`.
* `Turing.MultiTapeTM.bennett73TM`: compiles any halting decider via a binary history tape and
  clean reverse uncomputation into an `IsReversible` machine running in time `O(t)` and space
  `O(t + s)` leaving all work tapes blank at halting [Bennett1973], yielding
  `Cslib.Complexity.TISP_subset_RevTISP_timeSpace` and `Cslib.Complexity.RevDTIME_eq_DTIME`.

## Main definitions

* `Turing.MultiTapeTM.NoInputClamp`: a live step does not clamp the input head at `0` or `n + 1`.
* `Turing.MultiTapeTM.IsReversible`: global backward determinism on live non-clamping
  configurations together with boundary safety along runs.
* `Turing.MultiTapeTM.BdState`, `Turing.MultiTapeTM.normalizeBoundaryTM`.
* `Turing.MultiTapeTM.histWidth`, `Turing.MultiTapeTM.Bennett73State`,
  `Turing.MultiTapeTM.bennett73TM`.
* `Cslib.Complexity.RevComputableInTimeAndSpace`, `Cslib.Complexity.RevDecidableInTimeAndSpace`.
* `Cslib.Complexity.RevTISP`, `Cslib.Complexity.RevDTIME`.

## Main results

* `Turing.MultiTapeTM.moveInputPos_injective_of_noClamp`: non-clamping input moves are injective
  for every input length (including `0`).
* `Turing.MultiTapeTM.IsReversible.of_local`: local finite-table criterion for `IsReversible`.
* `Turing.MultiTapeTM.normalizeBoundaryTM_spec`,
  `Turing.MultiTapeTM.normalizeBoundaryTM_noInputClamp`.
* `Turing.MultiTapeTM.histWidth_pos`, `Turing.MultiTapeTM.histWidth_le`.
* `Turing.MultiTapeTM.bennett73TM_isReversible`, `Turing.MultiTapeTM.bennett73TM_spec`.
* `Cslib.Complexity.RevTISP_subset_TISP`, `Cslib.Complexity.RevDTIME_subset_DTIME`,
  `Cslib.Complexity.TISP_subset_RevTISP_timeSpace`, `Cslib.Complexity.RevDTIME_eq_DTIME`:
  Bennett's (1973) clean linear-time reversible simulation [Bennett1973].

## References

* [C. H. Bennett, *Logical Reversibility of Computation*][Bennett1973]
-/

public section

namespace Turing.MultiTapeTM

section Reversibility

variable {k : ℕ} {Symbol State : Type*}

/-- A live step of `tm` from `c` does not clamp the input head against the left boundary `0` or
the right boundary `input.length + 1`. -/
@[expose] def NoInputClamp (tm : MultiTapeTM k Symbol State) {input : List Symbol}
    (c : Cfg k Symbol State input) : Prop :=
  match c.state with
  | none => True
  | some q =>
    let d := (tm.tr q c.inputSymbol c.workTapeSymbols).inputTape
    (c.inputPos.val = 0 → d ≠ .neg) ∧ (c.inputPos.val = input.length + 1 → d ≠ .pos)

/-- Non-clamping input-head moves are strictly injective for every input length `n` (including
`n = 0`). -/
theorem moveInputPos_injective_of_noClamp {n : ℕ} {p₁ p₂ : Fin (n + 2)} {d : SignType}
    (h₁ : (p₁.val = 0 → d ≠ .neg) ∧ (p₁.val = n + 1 → d ≠ .pos))
    (h₂ : (p₂.val = 0 → d ≠ .neg) ∧ (p₂.val = n + 1 → d ≠ .pos))
    (heq : moveInputPos p₁ d = moveInputPos p₂ d) : p₁ = p₂ := by
  have hv1 := val_moveInputPos_eq p₁ d
  have hv2 := val_moveInputPos_eq p₂ d
  have hval : ((moveInputPos p₁ d).val : ℤ) = ((moveInputPos p₂ d).val : ℤ) :=
    congrArg (fun x : Fin (n + 2) => (x.val : ℤ)) heq
  have hp1 := p₁.isLt
  have hp2 := p₂.isLt
  cases d with
  | zero =>
    apply Fin.ext
    simp only [SignType.cast] at hv1 hv2
    omega
  | neg =>
    have h1 : p₁.val ≠ 0 := fun h => h₁.1 h rfl
    have h2 : p₂.val ≠ 0 := fun h => h₂.1 h rfl
    apply Fin.ext
    simp only [SignType.cast] at hv1 hv2
    omega
  | pos =>
    have h1 : p₁.val ≠ n + 1 := fun h => h₁.2 h rfl
    have h2 : p₂.val ≠ n + 1 := fun h => h₂.2 h rfl
    apply Fin.ext
    simp only [SignType.cast] at hv1 hv2
    omega

/-- **Reversibility of a deterministic multi-tape Turing machine** [Bennett1973]:
every reachable step from `initCfg input` respects input-head boundaries (`NoInputClamp`), and
`tm.step` is globally injective on all live non-clamping configurations sharing the same input
word (every non-initial configuration has at most one live non-clamping predecessor). -/
@[expose] def IsReversible (tm : MultiTapeTM k Symbol State) : Prop :=
  (∀ (input : List Symbol) (t : ℕ), tm.NoInputClamp (tm.runFrom (tm.initCfg input) t)) ∧
  (∀ {input : List Symbol} {c₁ c₂ : Cfg k Symbol State input},
    ¬c₁.Halted → ¬c₂.Halted → tm.NoInputClamp c₁ → tm.NoInputClamp c₂ →
      tm.step c₁ = tm.step c₂ → c₁ = c₂)

private theorem option_toList_eq_of_isSome_eq {α : Type*} {w₁ w₂ : List α} {o₁ o₂ : Option α}
    (happend : w₁ ++ o₁.toList = w₂ ++ o₂.toList) (hshape : o₁.isSome = o₂.isSome) :
    w₁ = w₂ ∧ o₁ = o₂ := by
  have hlen : o₁.toList.length = o₂.toList.length := by
    cases o₁ <;> cases o₂ <;> simp at hshape ⊢
  obtain ⟨hw, ho⟩ := List.append_inj' happend hlen
  refine ⟨hw, ?_⟩
  cases o₁ <;> cases o₂ <;> simp_all

private theorem workTapes_eq_of_apply_eq {input : List Symbol}
    {c₁ c₂ : Cfg k Symbol State input} {a₁ a₂ : Action k Symbol State}
    (hstep : a₁.apply c₁ = a₂.apply c₂) (hwp : c₁.workTapePos = c₂.workTapePos)
    (hwsym : c₁.workTapeSymbols = c₂.workTapeSymbols) :
    c₁.workTapes = c₂.workTapes := by
  funext i z
  by_cases hz : z = c₁.workTapePos i
  · rw [hz]
    have h := congrFun hwsym i
    simpa only [Cfg.workTapeSymbols, ← hwp] using h
  · have h := congrFun (congrFun (congrArg Cfg.workTapes hstep) i) z
    rw [Action.apply_workTapes_eq_ite, Action.apply_workTapes_eq_ite, ← hwp] at h
    simpa only [hz, ↓reduceIte] using h

/-- **Local finite-table criterion for global reversibility**: if every reachable step satisfies
`NoInputClamp`, and whenever two transitions `(q₁, inp₁, w₁) ↦ a₁` and `(q₂, inp₂, w₂) ↦ a₂` share
the same target state `a₁.state = a₂.state`:
1. either both emit or neither emits (`a₁.output.isSome = a₂.output.isSome`),
2. matching outputs determine all head moves (`a₁.inputTape = a₂.inputTape` and work head moves),
3. matching outputs, input symbol, and post-write work symbols uniquely determine `(q, w)`,
then `tm.IsReversible`. -/
theorem IsReversible.of_local {tm : MultiTapeTM k Symbol State}
    (hclamp : ∀ (input : List Symbol) (t : ℕ), tm.NoInputClamp (tm.runFrom (tm.initCfg input) t))
    (hout_shape : ∀ q₁ q₂ inp₁ inp₂ w₁ w₂,
      (tm.tr q₁ inp₁ w₁).state = (tm.tr q₂ inp₂ w₂).state →
      (tm.tr q₁ inp₁ w₁).output.isSome = (tm.tr q₂ inp₂ w₂).output.isSome)
    (hmoves : ∀ q₁ q₂ inp₁ inp₂ w₁ w₂,
      (tm.tr q₁ inp₁ w₁).state = (tm.tr q₂ inp₂ w₂).state →
      (tm.tr q₁ inp₁ w₁).output = (tm.tr q₂ inp₂ w₂).output →
      (tm.tr q₁ inp₁ w₁).inputTape = (tm.tr q₂ inp₂ w₂).inputTape ∧
        ∀ i, ((tm.tr q₁ inp₁ w₁).workTapes i).2 = ((tm.tr q₂ inp₂ w₂).workTapes i).2)
    (hlocal : ∀ q₁ q₂ inp w₁ w₂,
      (tm.tr q₁ inp w₁).state = (tm.tr q₂ inp w₂).state →
      (tm.tr q₁ inp w₁).output = (tm.tr q₂ inp w₂).output →
      (∀ i, ((tm.tr q₁ inp w₁).workTapes i).1.getD (w₁ i) =
        ((tm.tr q₂ inp w₂).workTapes i).1.getD (w₂ i)) →
      q₁ = q₂ ∧ w₁ = w₂) :
    tm.IsReversible := by
  refine ⟨hclamp, fun {input c₁ c₂} hlive₁ hlive₂ hnc₁ hnc₂ hstep => ?_⟩
  obtain ⟨q₁, hq₁⟩ := Option.ne_none_iff_exists'.mp hlive₁
  obtain ⟨q₂, hq₂⟩ := Option.ne_none_iff_exists'.mp hlive₂
  rw [step_of_state hq₁, step_of_state hq₂] at hstep
  let a₁ := tm.tr q₁ c₁.inputSymbol c₁.workTapeSymbols
  let a₂ := tm.tr q₂ c₂.inputSymbol c₂.workTapeSymbols
  have hst : a₁.state = a₂.state := congrArg Cfg.state hstep
  have ⟨hc_out, ha_out⟩ : c₁.output = c₂.output ∧ a₁.output = a₂.output :=
    option_toList_eq_of_isSome_eq (congrArg Cfg.output hstep) (hout_shape _ _ _ _ _ _ hst)
  have ⟨hin_mv, hwk_mv⟩ := hmoves _ _ _ _ _ _ hst ha_out
  have hin_pos : c₁.inputPos = c₂.inputPos := by
    have heq : moveInputPos c₁.inputPos a₁.inputTape = moveInputPos c₂.inputPos a₁.inputTape := by
      have h : moveInputPos c₁.inputPos a₁.inputTape = moveInputPos c₂.inputPos a₂.inputTape :=
        congrArg Cfg.inputPos hstep
      rwa [← hin_mv] at h
    exact moveInputPos_injective_of_noClamp
      (by simpa only [NoInputClamp, hq₁] using hnc₁)
      (by rw [hin_mv]; simpa only [NoInputClamp, hq₂] using hnc₂) heq
  have hin_sym : c₁.inputSymbol = c₂.inputSymbol := by
    rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, hin_pos]
  have hwk_pos : c₁.workTapePos = c₂.workTapePos := funext fun i => by
    have h : c₁.workTapePos i + (a₁.workTapes i).2 = c₂.workTapePos i + (a₂.workTapes i).2 :=
      congrFun (congrArg Cfg.workTapePos hstep) i
    rw [← hwk_mv i] at h
    exact add_right_cancel h
  have hpost_sym : ∀ i, (a₁.workTapes i).1.getD (c₁.workTapeSymbols i) =
      (a₂.workTapes i).1.getD (c₂.workTapeSymbols i) := fun i => by
    have h := congrFun (congrFun (congrArg Cfg.workTapes hstep) i) (c₁.workTapePos i)
    rw [Action.apply_workTapes_eq_ite, Action.apply_workTapes_eq_ite, hwk_pos] at h
    simpa only [↓reduceIte, Cfg.workTapeSymbols, hwk_pos] using h
  have htr_eq : a₁ = tm.tr q₁ c₂.inputSymbol c₁.workTapeSymbols :=
    congrArg (fun x => tm.tr q₁ x c₁.workTapeSymbols) hin_sym
  have ⟨hq_eq, hw_sym⟩ := hlocal q₁ q₂ c₂.inputSymbol c₁.workTapeSymbols c₂.workTapeSymbols
    (htr_eq ▸ hst) (htr_eq ▸ ha_out) (fun i => htr_eq ▸ hpost_sym i)
  exact Cfg.ext (by rw [hq₁, hq₂, hq_eq]) hin_pos
    (workTapes_eq_of_apply_eq hstep hwk_pos hw_sym) hwk_pos hc_out

/-- Witness-based variant of `IsReversible.of_local`: if target state determines output-emission
shape (`hout_shape`), determines all head moves via `targetMoves`, and target `(state, output)`
together with the input symbol and post-write work symbols invertibly determine `(q, w)` via
`targetPre`, then `tm.IsReversible`. -/
theorem IsReversible.of_local_witness {tm : MultiTapeTM k Symbol State}
    (hclamp : ∀ (input : List Symbol) (t : ℕ), tm.NoInputClamp (tm.runFrom (tm.initCfg input) t))
    (hout_shape : ∀ q₁ q₂ inp₁ inp₂ w₁ w₂,
      (tm.tr q₁ inp₁ w₁).state = (tm.tr q₂ inp₂ w₂).state →
      (tm.tr q₁ inp₁ w₁).output.isSome = (tm.tr q₂ inp₂ w₂).output.isSome)
    (targetMoves : Option State → SignType × (Fin k → SignType))
    (hmoves : ∀ q inp w,
      ((tm.tr q inp w).inputTape, fun i => ((tm.tr q inp w).workTapes i).2) =
        targetMoves (tm.tr q inp w).state)
    (targetPre : Option State → Option Symbol → Option Symbol → (Fin k → Option Symbol) →
      State × (Fin k → Option Symbol))
    (hpre : ∀ q inp w,
      targetPre (tm.tr q inp w).state (tm.tr q inp w).output inp
        (fun i => ((tm.tr q inp w).workTapes i).1.getD (w i)) = (q, w)) :
    tm.IsReversible := by
  refine IsReversible.of_local hclamp hout_shape ?_ ?_
  · intro q₁ q₂ inp₁ inp₂ w₁ w₂ hst _
    have h1 := hmoves q₁ inp₁ w₁
    have h2 := hmoves q₂ inp₂ w₂
    rw [hst] at h1
    have heq := h1.trans h2.symm
    exact ⟨congrArg Prod.fst heq, fun i => congrFun (congrArg Prod.snd heq) i⟩
  · intro q₁ q₂ inp w₁ w₂ hst hout hpost
    have h1 := hpre q₁ inp w₁
    have h2 := hpre q₂ inp w₂
    rw [hst, hout, funext hpost] at h1
    exact Prod.mk.inj (h1.symm.trans h2)

end Reversibility

/-! ### 1. Boundary-aware single-emit normal form (`normalizeBoundaryTM`) -/

section BoundaryNormalForm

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
  cases o with
  | none => simp [stepDecOutTag]
  | some b =>
    cases w with
    | nil => cases b <;> decide
    | cons a rest =>
      cases rest with
      | nil => cases a <;> cases b <;> decide
      | cons _ _ => cases b <;> simp [decOutTag, stepDecOutTag]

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

private instance {State : Type*} [Finite State] : Finite (BdStateImpl State) :=
  Finite.of_injective
    (fun s : BdStateImpl State => match s with
      | .init => (Sum.inl () : Unit ⊕ ((State × Fin 3 × Fin 3) ⊕ ((State × Bool × Fin 3) ⊕ Bool)))
      | .run q b o => .inr (.inl (q, b, o))
      | .checkBd q d o => .inr (.inr (.inl (q, d, o)))
      | .emitHalt ans => .inr (.inr (.inr ans)))
    (by intro a b h; cases a <;> cases b <;> simp_all)

instance {State : Type*} [Finite State] : Finite (BdState State) :=
  inferInstanceAs (Finite (BdStateImpl State))

noncomputable instance {State : Type*} : DecidableEq (BdState State) :=
  Classical.decEq _

noncomputable instance {State : Type*} [Finite State] : Fintype (BdState State) :=
  Fintype.ofFinite _

/-- Initial control state of `normalizeBoundaryTM`. -/
noncomputable def BdState.init {State : Type*} : BdState State := BdStateImpl.init

/-- Halting single-emission control state of `normalizeBoundaryTM`. -/
noncomputable def BdState.emitHalt {State : Type*} (ans : Bool) : BdState State :=
  BdStateImpl.emitHalt ans

/-- `BdState.init` is distinct from every `BdState.emitHalt ans`. -/
theorem BdState.init_ne_emitHalt {State : Type*} (ans : Bool) :
    (BdState.init : BdState State) ≠ BdState.emitHalt ans := by
  change (BdStateImpl.init : BdStateImpl State) ≠ BdStateImpl.emitHalt ans
  intro h; cases h

/-- `BdState.emitHalt` is injective. -/
theorem BdState.emitHalt_injective {State : Type*} :
    Function.Injective (BdState.emitHalt (State := State)) := by
  intro a b h
  change (BdStateImpl.emitHalt a : BdStateImpl State) = BdStateImpl.emitHalt b at h
  cases h; rfl

/-- Effective non-clamping input move given known boundary zone `bd : Fin 3`. -/
@[expose] def clampInputMove (bd : Fin 3) (d : SignType) : SignType :=
  if bd = 0 ∧ d = .neg then 0
  else if bd = 2 ∧ d = .pos then 0
  else d

private theorem clampInputMove_eq (bd : Fin 3) (d : SignType) :
    clampInputMove bd d =
      if bd = 0 ∧ d = .neg then 0
      else if bd = 2 ∧ d = .pos then 0
      else d := rfl

private noncomputable def normalizeBoundaryTr {k : ℕ} {State : Type*} (M : MultiTapeTM k Bool State)
    (emptyAns : Bool) :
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
    match act.state with
    | none =>
      { inputTape := d, workTapes := act.workTapes, output := none,
        state := some (.emitHalt (decide (out' = 1))) }
    | some q' =>
      let nextSt : BdStateImpl State :=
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

private noncomputable def normalizeBoundaryTMImpl {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) : MultiTapeTM k Bool (BdStateImpl State) :=
  ofTr .init (normalizeBoundaryTr M emptyAns)

/-- Boundary-aware single-emit normal form of a binary `MultiTapeTM` `M` parameterized by an
empty-input output bit `emptyAns`. Preserves the number of work tapes `k`, enforces
`NoInputClamp` on every configuration reachable from `initCfg input`, and emits a single bit on
halting (`[emptyAns]` on `input = []`, or `[decide (decOutTag out = 1)]` when `M` halts with
output `out` on a non-empty input). When `M.ComputesInTimeAndSpace input [b] t s` and
`input = [] → emptyAns = b`, it computes `[b]` on `input` within time `2 * t + 3` and space `s`
(`normalizeBoundaryTM_spec`). -/
noncomputable def normalizeBoundaryTM {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) : MultiTapeTM k Bool (BdState State) :=
  normalizeBoundaryTMImpl M emptyAns

/-- Boundary zone invariant for `normalizeBoundaryTM` on non-empty inputs (`1 ≤ input.length`). -/
private def BdInv {k : ℕ} {State : Type*} {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) : Prop :=
  match c.state with
  | some (.run _ bd _) =>
    (bd = 0 ↔ c.inputPos.val = 0) ∧
      (bd = 2 ↔ c.inputPos.val = input.length + 1) ∧
      (bd = 1 ↔ 1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ input.length)
  | _ => True

private theorem normalizeBoundaryTM_tr_state_ne_init_impl {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (q : BdStateImpl State)
    (inp : Option Bool) (w : Fin k → Option Bool) :
    ((normalizeBoundaryTMImpl M emptyAns).tr q inp w).state ≠ some BdStateImpl.init := by
  rw [normalizeBoundaryTMImpl, tr_ofTr]
  cases q with
  | init => cases inp <;> simp [normalizeBoundaryTr]
  | run q bd outTag =>
    dsimp only [normalizeBoundaryTr]
    cases (M.tr q inp w).state with
    | none => simp
    | some q' =>
      dsimp only
      by_cases h0 : bd = 0
      · simp only [h0, ↓reduceIte]; split_ifs <;> simp
      · by_cases h2 : bd = 2
        · simp only [h2, ↓reduceIte]; split_ifs <;> simp
        · simp only [h0, h2, ↓reduceIte]
          cases clampInputMove bd (M.tr q inp w).inputTape <;> simp
  | checkBd q dir outTag => cases inp <;> simp [normalizeBoundaryTr]
  | emitHalt ans => simp [normalizeBoundaryTr]

private theorem normalizeBoundaryTM_tr_halt_and_out_iff_impl {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (q : BdStateImpl State)
    (inp : Option Bool) (w : Fin k → Option Bool) :
    (((normalizeBoundaryTMImpl M emptyAns).tr q inp w).state = none ↔
        ∃ ans, q = BdStateImpl.emitHalt ans) ∧
      (((normalizeBoundaryTMImpl M emptyAns).tr q inp w).output.isSome = true ↔
        ∃ ans, q = BdStateImpl.emitHalt ans) := by
  rw [normalizeBoundaryTMImpl, tr_ofTr]
  cases q with
  | init => cases inp <;> simp [normalizeBoundaryTr]
  | run q bd outTag =>
    dsimp only [normalizeBoundaryTr]
    cases (M.tr q inp w).state <;> simp
  | checkBd q dir outTag => cases inp <;> simp [normalizeBoundaryTr]
  | emitHalt ans => simp [normalizeBoundaryTr]

/-- The initial state of `normalizeBoundaryTM M emptyAns` is `BdState.init`. -/
theorem normalizeBoundaryTM_q₀ {k : ℕ} {State : Type*} (M : MultiTapeTM k Bool State)
    (emptyAns : Bool) : (normalizeBoundaryTM M emptyAns).q₀ = BdState.init := by
  change (normalizeBoundaryTMImpl M emptyAns).q₀ = BdStateImpl.init
  rfl

/-- Transition of `normalizeBoundaryTM M emptyAns` from `BdState.init` on an empty input (`none`)
jumps to `BdState.emitHalt emptyAns`. -/
theorem normalizeBoundaryTM_tr_init_none {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (w : Fin k → Option Bool) :
    (normalizeBoundaryTM M emptyAns).tr BdState.init none w =
      { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
        state := some (BdState.emitHalt emptyAns) } := by
  change (normalizeBoundaryTMImpl M emptyAns).tr BdStateImpl.init none w =
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := some (BdStateImpl.emitHalt emptyAns) }
  rw [normalizeBoundaryTMImpl, tr_ofTr]
  rfl

/-- Transition of `normalizeBoundaryTM M emptyAns` from `BdState.init` on a non-empty input
(`some b`) enters a live non-`init` state without moving heads or emitting output. -/
theorem normalizeBoundaryTM_tr_init_some {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns b : Bool) (w : Fin k → Option Bool) :
    ((normalizeBoundaryTM M emptyAns).tr BdState.init (some b) w).inputTape = 0 ∧
      ((normalizeBoundaryTM M emptyAns).tr BdState.init (some b) w).workTapes =
        (fun _ => (none, 0)) ∧
      ((normalizeBoundaryTM M emptyAns).tr BdState.init (some b) w).output = none ∧
      ((normalizeBoundaryTM M emptyAns).tr BdState.init (some b) w).state.isSome = true ∧
      ((normalizeBoundaryTM M emptyAns).tr BdState.init (some b) w).state ≠ some BdState.init := by
  change ((normalizeBoundaryTMImpl M emptyAns).tr BdStateImpl.init (some b) w).inputTape = 0 ∧
    ((normalizeBoundaryTMImpl M emptyAns).tr BdStateImpl.init (some b) w).workTapes =
      (fun _ => (none, 0)) ∧
    ((normalizeBoundaryTMImpl M emptyAns).tr BdStateImpl.init (some b) w).output = none ∧
    ((normalizeBoundaryTMImpl M emptyAns).tr BdStateImpl.init (some b) w).state.isSome = true ∧
    ((normalizeBoundaryTMImpl M emptyAns).tr BdStateImpl.init (some b) w).state ≠
      some BdStateImpl.init
  rw [normalizeBoundaryTMImpl, tr_ofTr]
  exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩

/-- Transition of `normalizeBoundaryTM M emptyAns` from `BdState.emitHalt ans` emits `ans` and
halts. -/
theorem normalizeBoundaryTM_tr_emitHalt {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns ans : Bool) (inp : Option Bool)
    (w : Fin k → Option Bool) :
    (normalizeBoundaryTM M emptyAns).tr (BdState.emitHalt ans) inp w =
      { inputTape := 0, workTapes := fun _ => (none, 0), output := some ans,
        state := none } := by
  change (normalizeBoundaryTMImpl M emptyAns).tr (BdStateImpl.emitHalt ans) inp w =
    { inputTape := 0, workTapes := fun _ => (none, 0), output := some ans, state := none }
  rw [normalizeBoundaryTMImpl, tr_ofTr]
  rfl

/-- No transition of `normalizeBoundaryTM M emptyAns` returns to `BdState.init`. -/
theorem normalizeBoundaryTM_tr_state_ne_init {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (q : BdState State)
    (inp : Option Bool) (w : Fin k → Option Bool) :
    ((normalizeBoundaryTM M emptyAns).tr q inp w).state ≠ some BdState.init :=
  normalizeBoundaryTM_tr_state_ne_init_impl M emptyAns q inp w

/-- `normalizeBoundaryTM M emptyAns` halts and emits output iff its source state is
`BdState.emitHalt ans`. -/
theorem normalizeBoundaryTM_tr_halt_and_out_iff {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (q : BdState State)
    (inp : Option Bool) (w : Fin k → Option Bool) :
    (((normalizeBoundaryTM M emptyAns).tr q inp w).state = none ↔
        ∃ ans, q = BdState.emitHalt ans) ∧
      (((normalizeBoundaryTM M emptyAns).tr q inp w).output.isSome = true ↔
        ∃ ans, q = BdState.emitHalt ans) :=
  normalizeBoundaryTM_tr_halt_and_out_iff_impl M emptyAns q inp w

private theorem clampInputMove_noClamp {n : ℕ} {bd : Fin 3} {pos : Fin (n + 2)}
    (h0 : bd = 0 ↔ pos.val = 0) (h2 : bd = 2 ↔ pos.val = n + 1) (d : SignType) :
    (pos.val = 0 → clampInputMove bd d ≠ .neg) ∧
      (pos.val = n + 1 → clampInputMove bd d ≠ .pos) := by
  rw [clampInputMove_eq]
  exact ⟨fun hp0 => by cases d <;> simp [h0.mpr hp0], fun hp2 => by cases d <;> simp [h2.mpr hp2]⟩

private theorem noInputClamp_of_bdInv {k : ℕ} {State : Type*} (M : MultiTapeTM k Bool State)
    (emptyAns : Bool) {input : List Bool} {c : Cfg k Bool (BdStateImpl State) input}
    (hinv : BdInv c) : (normalizeBoundaryTMImpl M emptyAns).NoInputClamp c := by
  cases hst : c.state with
  | none => simp only [NoInputClamp, hst]
  | some q =>
    simp only [NoInputClamp, hst, normalizeBoundaryTMImpl, tr_ofTr]
    cases q with
    | init | checkBd _ _ _ => cases c.inputSymbol <;> simp [normalizeBoundaryTr]
    | emitHalt _ => simp [normalizeBoundaryTr]
    | run q bd outTag =>
      simp only [BdInv, hst] at hinv
      dsimp only [normalizeBoundaryTr]
      cases (M.tr q c.inputSymbol c.workTapeSymbols).state <;>
        exact clampInputMove_noClamp hinv.1 hinv.2.1 _

/-- Boundary zone `bd` of a position `pos : Fin (n + 2)` when `1 ≤ n`. -/
@[expose] def posBd {n : ℕ} (pos : Fin (n + 2)) : Fin 3 :=
  if pos.val = 0 then 0 else if pos.val = n + 1 then 2 else 1

private theorem posBd_eq {n : ℕ} (pos : Fin (n + 2)) :
    posBd pos = if pos.val = 0 then 0 else if pos.val = n + 1 then 2 else 1 := rfl

private theorem bdInv_of_run_state {k : ℕ} {State : Type*} {input : List Bool}
    (hne : 1 ≤ input.length) {cb : Cfg k Bool (BdStateImpl State) input}
    {q : State} {pos : Fin (input.length + 2)} {outTag : Fin 3}
    (hst : cb.state = some (BdStateImpl.run q (posBd pos) outTag)) (hip : cb.inputPos = pos) :
    BdInv cb := by
  have hlt := pos.isLt
  simp only [BdInv, hst, hip, posBd]
  split_ifs with h0 h2
  · exact ⟨by simp [h0], by omega, by omega⟩
  · exact ⟨by omega, by simp [h2], by omega⟩
  · exact ⟨by omega, by omega, by omega⟩

/-- Clamping an input move according to `posBd pos` preserves `moveInputPos pos`. -/
theorem moveInputPos_clampInputMove {n : ℕ} (pos : Fin (n + 2)) (d : SignType) :
    moveInputPos pos (clampInputMove (posBd pos) d) = moveInputPos pos d := by
  have hlt := pos.isLt
  unfold clampInputMove posBd
  cases d with
  | zero => simp
  | neg =>
    by_cases h0 : pos.val = 0
    · simp only [h0, ↓reduceIte, and_self]
      apply Fin.ext; simp [moveInputPos, h0]
    · by_cases h2 : pos.val = n + 1
      · simp [h2]
      · simp [h0, h2]
  | pos =>
    by_cases h0 : pos.val = 0
    · simp [h0]
    · by_cases h2 : pos.val = n + 1
      · have hbd : (if pos.val = 0 then (0 : Fin 3) else if pos.val = n + 1 then 2 else 1) = 2 := by
          simp only [h2, Nat.succ_ne_zero, ↓reduceIte]
        rw [hbd]
        simp only [show (2 : Fin 3) ≠ 0 by decide, false_and, ↓reduceIte, and_self]
        have hv1 := val_moveInputPos_eq pos 0
        have hv2 := val_moveInputPos_eq pos .pos
        simp only [SignType.cast] at hv1 hv2
        exact Fin.ext (by omega)
      · simp [h0, h2]

/-- Boundary zone computed after stepping off the interior (`posBd pos = 1`) and inspecting the
new input symbol. -/
theorem posBd_after_checkBd {input : List Bool}
    (pos : Fin (input.length + 2)) (dAct : SignType) (hbd1 : posBd pos = 1) :
    (match inputAt input (moveInputPos pos dAct).val with
      | some _ => (1 : Fin 3)
      | none => if decide (dAct = .pos) then 2 else 0) =
    posBd (moveInputPos pos dAct) := by
  have hcm_in : 1 ≤ pos.val ∧ pos.val ≤ input.length := by
    have := pos.isLt; rw [posBd_eq] at hbd1; split_ifs at hbd1 <;> omega
  have hlt := (moveInputPos pos dAct).isLt
  cases hsym : inputAt input (moveInputPos pos dAct).val with
  | some b =>
    have hnot := mt (inputAt_eq_none_iff input (moveInputPos pos dAct).val).mpr (by rw [hsym]; simp)
    rw [posBd_eq]; simp [show (moveInputPos pos dAct).val ≠ 0 by omega,
      show (moveInputPos pos dAct).val ≠ input.length + 1 by omega]
  | none =>
    have hor := (inputAt_eq_none_iff input (moveInputPos pos dAct).val).mp hsym
    have hval := val_moveInputPos_eq pos dAct
    cases dAct with
    | zero => simp only [SignType.cast] at hval; omega
    | neg =>
      have h0 : (moveInputPos pos .neg).val = 0 := by simp only [SignType.cast] at hval; omega
      rw [posBd_eq, h0]; simp
    | pos =>
      have h2 : (moveInputPos pos .pos).val = input.length + 1 := by
        simp only [SignType.cast] at hval; omega
      rw [posBd_eq, h2]; simp

private theorem checkBd_move_bounds {n : ℕ} {pos : Fin (n + 2)} {dAct : SignType}
    (h1 : posBd pos = 1) (hdir : clampInputMove (posBd pos) dAct = .neg ∨
      clampInputMove (posBd pos) dAct = .pos) :
    (dAct = .neg ∧ (moveInputPos pos .neg).val ≤ n - 1) ∨
    (dAct = .pos ∧ 2 ≤ (moveInputPos pos .pos).val) := by
  have hlt := pos.isLt
  have hmid : 1 ≤ pos.val ∧ pos.val ≤ n := by rw [posBd_eq] at h1; split_ifs at h1 <;> omega
  have ha : clampInputMove (posBd pos) dAct = dAct := by simp [clampInputMove_eq, h1]
  have hv := val_moveInputPos_eq pos dAct
  rcases hdir with hd | hd
  · have ha' : dAct = .neg := ha.symm.trans hd
    rw [ha'] at hv; simp only [SignType.cast] at hv; exact Or.inl ⟨ha', by omega⟩
  · have ha' : dAct = .pos := ha.symm.trans hd
    rw [ha'] at hv; simp only [SignType.cast] at hv; exact Or.inr ⟨ha', by omega⟩

private theorem runFrom_succ_left {k : ℕ} {Symbol State : Type*} (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) (n : ℕ) :
    tm.runFrom cfg (n + 1) = tm.runFrom (tm.step cfg) n := by
  rw [runFrom, Function.iterate_succ_apply]; rfl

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
  have hval := val_moveInputPos_eq pos dAct
  have hlt := pos.isLt
  by_cases h0 : posBd pos = 0
  · have hp0 : pos.val = 0 := by
      rw [posBd_eq] at h0
      split_ifs at h0 <;> omega
    simp only [h0, ↓reduceIte]
    cases dAct with
    | pos =>
      have hv : (moveInputPos pos .pos).val = 1 := by
        simp only [SignType.cast] at hval
        omega
      rw [posBd_eq, hv]
      simp [clampInputMove_eq, show n ≠ 0 by omega]
    | zero => simp [clampInputMove_eq, posBd_eq, hp0]
    | neg =>
      have hv : (moveInputPos pos .neg).val = 0 := by
        simp only [SignType.cast] at hval
        omega
      rw [posBd_eq, hv]
      simp [clampInputMove_eq]
  · by_cases h2 : posBd pos = 2
    · have hp2 : pos.val = n + 1 := by
        rw [posBd_eq] at h2
        split_ifs at h2 <;> omega
      simp only [h2, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      cases dAct with
      | neg =>
        have hv : (moveInputPos pos .neg).val = n := by
          simp only [SignType.cast] at hval
          omega
        rw [posBd_eq, hv]
        simp [clampInputMove_eq, show n ≠ 0 by omega]
      | zero => simp [clampInputMove_eq, posBd_eq, hp2]
      | pos =>
        have hv : (moveInputPos pos .pos).val = n + 1 := by
          simp only [SignType.cast] at hval
          omega
        rw [posBd_eq, hv]
        simp [clampInputMove_eq]
    · have h1 : posBd pos = 1 := by
        rw [posBd_eq] at h0 h2 ⊢
        split_ifs at h0 h2 ⊢ <;> omega
      have ha0 : dAct = .zero := by
        cases dAct with
        | zero => rfl
        | neg => exact absurd ⟨h1, Or.inl (by simp [clampInputMove_eq, h1])⟩ hno
        | pos => exact absurd ⟨h1, Or.inr (by simp [clampInputMove_eq, h1])⟩ hno
      rw [ha0, show (SignType.zero : SignType) = 0 from rfl, moveInputPos_zero, h1]
      simp [clampInputMove_eq]

/-- A machine satisfying `ComputesInTimeAndSpace input out t s` is halted at time `t` with output
`out`. -/
theorem runFrom_output_eq_of_halted {k : ℕ} {Symbol State : Type*}
    (M : MultiTapeTM k Symbol State) {input out : List Symbol} {t s : ℕ}
    (hM : M.ComputesInTimeAndSpace input out t s) :
    (M.runFrom (M.initCfg input) t).Halted ∧ (M.runFrom (M.initCfg input) t).output = out := by
  have hh : (M.runFrom (M.initCfg input) t).Halted :=
    hM.2.1 (MultiTapeNTM.ComputationPath.ofDeterministic M input t) le_rfl
  obtain ⟨u, hu, huout⟩ := hM.1
  have heq : M.runFrom (M.initCfg input) u = M.runFrom (M.initCfg input) t := by
    rcases le_total u t with hle | hle
    · exact (runFrom_eq_of_halt M _ hle hu).symm
    · exact runFrom_eq_of_halt M _ hle hh
  exact ⟨hh, heq ▸ huout⟩

private theorem normalizeBoundaryTM_empty_runs {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    Mbd.runFrom (Mbd.initCfg []) 1 =
      Cfg.mk (some (.emitHalt emptyAns)) ⟨1, by decide⟩ (fun _ _ => none) (fun _ => 0) [] ∧
    Mbd.runFrom (Mbd.initCfg []) 2 =
      Cfg.mk none ⟨1, by decide⟩ (fun _ _ => none) (fun _ => 0) [emptyAns] := by
  set Mbd := normalizeBoundaryTMImpl M emptyAns
  have hMbd_tr : ∀ q inp w, Mbd.tr q inp w = normalizeBoundaryTr M emptyAns q inp w :=
    fun _ _ _ => tr_ofTr _ _ _ _ _
  have h1 : Mbd.runFrom (Mbd.initCfg []) 1 =
      Cfg.mk (some (.emitHalt emptyAns)) ⟨1, by decide⟩ (fun _ _ => none) (fun _ => 0) [] := by
    rw [runFrom, Function.iterate_one, step_of_state (q := .init) rfl, hMbd_tr]
    have hin : (Mbd.initCfg []).inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inr rfl)
    rw [hin]; apply Cfg.ext <;> rfl
  refine ⟨h1, ?_⟩
  rw [runFrom, Function.iterate_succ_apply', ← runFrom, h1,
    step_of_state (q := .emitHalt emptyAns) rfl, hMbd_tr]
  apply Cfg.ext <;> rfl

private theorem normalizeBoundaryTM_step0_nonempty {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool} (hne : 1 ≤ input.length) :
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    Mbd.step (Mbd.initCfg input) =
      Cfg.mk (some (.run M.q₀ (posBd (⟨1, by omega⟩ : Fin (input.length + 2))) 0))
        ⟨1, by omega⟩ (fun _ _ => none) (fun _ => 0) [] := by
  dsimp only
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  have hin : (Mbd.initCfg input).inputSymbol = some (input[0]'(by omega)) :=
    inputSymbolInner (cfg := Mbd.initCfg input) 0 rfl (by omega)
  rw [step_of_state (q := .init) rfl, show Mbd.tr .init _ _ =
      normalizeBoundaryTr M emptyAns .init _ _ from tr_ofTr _ _ _ _ _, hin]
  have hbd1 : posBd (⟨1, by omega⟩ : Fin (input.length + 2)) = 1 := by
    unfold posBd
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (1 : ℕ) ≠ input.length + 1 by omega]
  rw [hbd1]
  apply Cfg.ext <;> rfl

private theorem normalizeBoundaryTM_sim_step1 {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    {cm : Cfg k Bool State input} {cb : Cfg k Bool (BdStateImpl State) input} {q : State}
    (hcm_st : cm.state = some q)
    (hcb_st : cb.state = some (.run q (posBd cm.inputPos) (decOutTag cm.output)))
    (hin_pos : cb.inputPos = cm.inputPos) (hwt : cb.workTapes = cm.workTapes)
    (hwp : cb.workTapePos = cm.workTapePos) (hout : cb.output = []) :
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    Mbd.step cb =
        (normalizeBoundaryTr M emptyAns (.run q (posBd cm.inputPos) (decOutTag cm.output))
          cm.inputSymbol cm.workTapeSymbols).apply cb ∧
      (Mbd.step cb).inputPos = (M.step cm).inputPos ∧
      (Mbd.step cb).workTapes = (M.step cm).workTapes ∧
      (Mbd.step cb).workTapePos = (M.step cm).workTapePos ∧
      (Mbd.step cb).output = [] := by
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  have hsym_in : cb.inputSymbol = cm.inputSymbol := by
    rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, hin_pos]
  have hsym_wk : cb.workTapeSymbols = cm.workTapeSymbols :=
    funext fun i => by simp only [Cfg.workTapeSymbols, hwt, hwp]
  set act := M.tr q cm.inputSymbol cm.workTapeSymbols
  have hcm_step : M.step cm = act.apply cm := step_of_state hcm_st
  have hcb1 : Mbd.step cb =
      (normalizeBoundaryTr M emptyAns (.run q (posBd cm.inputPos) (decOutTag cm.output))
        cm.inputSymbol cm.workTapeSymbols).apply cb := by
    rw [step_of_state hcb_st, show Mbd.tr _ _ _ = normalizeBoundaryTr M emptyAns _ _ _ from
      tr_ofTr _ _ _ _ _, hsym_in, hsym_wk]
  refine ⟨hcb1, ?_, ?_, ?_, ?_⟩
  · rw [hcb1, hcm_step]
    dsimp only [normalizeBoundaryTr]
    rw [show M.tr q cm.inputSymbol cm.workTapeSymbols = act from rfl]
    cases act.state <;>
      simpa only [Action.apply_inputPos, hin_pos] using
        moveInputPos_clampInputMove cm.inputPos act.inputTape
  · rw [hcb1, hcm_step]
    dsimp only [normalizeBoundaryTr]
    cases act.state <;>
    · funext i z
      rw [Action.apply_workTapes_eq_ite, Action.apply_workTapes_eq_ite, hwt, hwp]
  · rw [hcb1, hcm_step]
    dsimp only [normalizeBoundaryTr]
    rw [show M.tr q cm.inputSymbol cm.workTapeSymbols = act from rfl]
    cases act.state <;>
    · funext i
      simp only [Action.apply_workTapePos, hwp]
  · rw [hcb1]
    dsimp only [normalizeBoundaryTr]
    cases act.state <;> simp [Action.apply_output, hout]

private theorem normalizeBoundaryTM_sim_checkBd {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    {cm : Cfg k Bool State input} {cb1 : Cfg k Bool (BdStateImpl State) input}
    {q q' : State} (hcm_st : cm.state = some q) (hbd1 : posBd cm.inputPos = 1)
    (hcb1_st : cb1.state = some (.checkBd q'
      (decide (clampInputMove (posBd cm.inputPos)
        (M.tr q cm.inputSymbol cm.workTapeSymbols).inputTape = .pos))
      (stepDecOutTag (decOutTag cm.output) (M.tr q cm.inputSymbol cm.workTapeSymbols).output)))
    (hcb1_ip : cb1.inputPos = (M.step cm).inputPos)
    (hcb1_wt : cb1.workTapes = (M.step cm).workTapes)
    (hcb1_wp : cb1.workTapePos = (M.step cm).workTapePos)
    (hcb1_out : cb1.output = []) :
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    (Mbd.step cb1).inputPos = (M.step cm).inputPos ∧
      (Mbd.step cb1).workTapes = (M.step cm).workTapes ∧
      (Mbd.step cb1).workTapePos = (M.step cm).workTapePos ∧
      (Mbd.step cb1).output = [] ∧
      (Mbd.step cb1).state =
        some (.run q' (posBd (M.step cm).inputPos) (decOutTag (M.step cm).output)) := by
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  set act := M.tr q cm.inputSymbol cm.workTapeSymbols
  set d := clampInputMove (posBd cm.inputPos) act.inputTape
  set out' := stepDecOutTag (decOutTag cm.output) act.output
  have hcm_step : M.step cm = act.apply cm := step_of_state hcm_st
  have hcb2 : Mbd.step cb1 =
      (normalizeBoundaryTr M emptyAns (.checkBd q' (decide (d = .pos)) out')
        cb1.inputSymbol cb1.workTapeSymbols).apply cb1 := by
    rw [step_of_state hcb1_st, show Mbd.tr _ _ _ = normalizeBoundaryTr M emptyAns _ _ _ from
      tr_ofTr _ _ _ _ _]
  refine ⟨by rw [hcb2]; simp [normalizeBoundaryTr, Action.apply_inputPos, hcb1_ip],
    by rw [hcb2]; funext i z; rw [Action.apply_workTapes_eq_ite]
       simp [normalizeBoundaryTr, hcb1_wt],
    by rw [hcb2]; funext i; simp [normalizeBoundaryTr, Action.apply_workTapePos, hcb1_wp],
    by rw [hcb2]; simp [normalizeBoundaryTr, Action.apply_output, hcb1_out], ?_⟩
  have hout'_eq : out' = decOutTag (M.step cm).output := by
    rw [hcm_step, Action.apply_output, decOutTag_append]
  have hd_eq_act : d = act.inputTape := by
    simp only [d, clampInputMove, hbd1, show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, false_and, ↓reduceIte]
  rw [hcb2, ← hout'_eq]
  simp only [normalizeBoundaryTr, Action.apply_state, Option.some.injEq]
  rw [Cfg.inputSymbol_eq_inputAt, hcb1_ip, hcm_step, Action.apply_inputPos, hd_eq_act]
  exact congrArg (fun b => BdStateImpl.run q' b out')
    (posBd_after_checkBd cm.inputPos act.inputTape hbd1)

private theorem normalizeBoundaryTM_sim_live_step_checkBd {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool} (hne : 1 ≤ input.length)
    {cm : Cfg k Bool State input} {cb : Cfg k Bool (BdStateImpl State) input} {q q' : State}
    (hcm_st : cm.state = some q)
    (hact_st : (M.tr q cm.inputSymbol cm.workTapeSymbols).state = some q')
    (hbd1 : posBd cm.inputPos = 1)
    (hdir :
      clampInputMove (posBd cm.inputPos) (M.tr q cm.inputSymbol cm.workTapeSymbols).inputTape =
        .neg ∨
      clampInputMove (posBd cm.inputPos) (M.tr q cm.inputSymbol cm.workTapeSymbols).inputTape =
        .pos)
    (hcb1 : (normalizeBoundaryTMImpl M emptyAns).step cb =
      (normalizeBoundaryTr M emptyAns (.run q (posBd cm.inputPos) (decOutTag cm.output))
        cm.inputSymbol cm.workTapeSymbols).apply cb)
    (hcb1_ip : ((normalizeBoundaryTMImpl M emptyAns).step cb).inputPos = (M.step cm).inputPos)
    (hcb1_wt : ((normalizeBoundaryTMImpl M emptyAns).step cb).workTapes = (M.step cm).workTapes)
    (hcb1_wp : ((normalizeBoundaryTMImpl M emptyAns).step cb).workTapePos = (M.step cm).workTapePos)
    (hcb1_out : ((normalizeBoundaryTMImpl M emptyAns).step cb).output = []) :
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    (∀ s, 1 ≤ s → s ≤ 2 → BdInv (Mbd.runFrom cb s)) ∧
      (∀ s, 1 ≤ s → s ≤ 2 → (Mbd.runFrom cb s).workTapePos = (M.step cm).workTapePos) ∧
      (Mbd.runFrom cb 2).inputPos = (M.step cm).inputPos ∧
      (Mbd.runFrom cb 2).workTapes = (M.step cm).workTapes ∧
      (Mbd.runFrom cb 2).output = [] ∧
      (Mbd.runFrom cb 2).state =
        some (.run q' (posBd (M.step cm).inputPos) (decOutTag (M.step cm).output)) := by
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  set act := M.tr q cm.inputSymbol cm.workTapeSymbols
  set d := clampInputMove (posBd cm.inputPos) act.inputTape
  set out' := stepDecOutTag (decOutTag cm.output) act.output
  have hcb1_st : (Mbd.step cb).state = some (.checkBd q' (decide (d = .pos)) out') := by
    rw [hcb1]
    dsimp only [normalizeBoundaryTr]
    rw [show M.tr q cm.inputSymbol cm.workTapeSymbols = act from rfl, hact_st]
    simp only [hbd1, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte, Action.apply_state]
    rcases hdir with hd | hd <;>
      simp [show clampInputMove 1 act.inputTape = d from by rw [← hbd1], hd, out']
  obtain ⟨h2_ip, h2_wt, h2_wp, h2_out, h2_st⟩ :=
    normalizeBoundaryTM_sim_checkBd M emptyAns hcm_st hbd1
      hcb1_st hcb1_ip hcb1_wt hcb1_wp hcb1_out
  have hrun1 : Mbd.runFrom cb 1 = Mbd.step cb := by rw [runFrom, Function.iterate_one]
  have hrun2 : Mbd.runFrom cb 2 = Mbd.step (Mbd.step cb) := by
    rw [runFrom, Function.iterate_succ_apply', Function.iterate_one]
  refine ⟨fun s h1 h2 => ?_, fun s h1 h2 => ?_, by rw [hrun2, h2_ip], by rw [hrun2, h2_wt],
    by rw [hrun2, h2_out], by rw [hrun2, h2_st]⟩
  · rcases show s = 1 ∨ s = 2 by omega with rfl | rfl
    · rw [hrun1]; simp only [BdInv, hcb1_st]
    · rw [hrun2]; exact bdInv_of_run_state hne h2_st h2_ip
  · rcases show s = 1 ∨ s = 2 by omega with rfl | rfl
    · rw [hrun1, hcb1_wp]
    · rw [hrun2, h2_wp]

private theorem normalizeBoundaryTM_sim_live_step {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool} (hne : 1 ≤ input.length)
    {cm : Cfg k Bool State input} {cb : Cfg k Bool (BdStateImpl State) input} {q : State}
    (hcm_st : cm.state = some q)
    (hcb_st : cb.state = some (.run q (posBd cm.inputPos) (decOutTag cm.output)))
    (hin_pos : cb.inputPos = cm.inputPos) (hwt : cb.workTapes = cm.workTapes)
    (hwp : cb.workTapePos = cm.workTapePos) (hout : cb.output = []) :
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ 2 ∧
      (∀ s, 1 ≤ s → s ≤ δ → BdInv (Mbd.runFrom cb s)) ∧
      (∀ s, 1 ≤ s → s ≤ δ → (Mbd.runFrom cb s).workTapePos = (M.step cm).workTapePos) ∧
      (Mbd.runFrom cb δ).inputPos = (M.step cm).inputPos ∧
      (Mbd.runFrom cb δ).workTapes = (M.step cm).workTapes ∧
      (Mbd.runFrom cb δ).output = [] ∧
      (match (M.step cm).state with
        | some q' => (Mbd.runFrom cb δ).state =
            some (.run q' (posBd (M.step cm).inputPos) (decOutTag (M.step cm).output))
        | none => (Mbd.runFrom cb δ).state =
            some (.emitHalt (decide (decOutTag (M.step cm).output = 1))) ∨
          ((Mbd.runFrom cb δ).state = none ∧
            (Mbd.runFrom cb δ).output = [decide (decOutTag (M.step cm).output = 1)])) := by
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  set act := M.tr q cm.inputSymbol cm.workTapeSymbols
  have hcm_step : M.step cm = act.apply cm := step_of_state hcm_st
  obtain ⟨hcb1, hcb1_ip, hcb1_wt, hcb1_wp, hcb1_out⟩ :=
    normalizeBoundaryTM_sim_step1 M emptyAns hcm_st hcb_st hin_pos hwt hwp hout
  have hrun1 : Mbd.runFrom cb 1 = Mbd.step cb := by rw [runFrom, Function.iterate_one]
  cases hact_st : act.state with
  | none =>
    have hcb1_st : (Mbd.step cb).state =
        some (.emitHalt (decide (decOutTag (M.step cm).output = 1))) := by
      rw [hcb1, hcm_step, Action.apply_output, decOutTag_append]
      dsimp only [normalizeBoundaryTr]
      rw [show M.tr q cm.inputSymbol cm.workTapeSymbols = act from rfl, hact_st]; rfl
    refine ⟨1, le_rfl, by omega, fun s h1 h2 => ?_, fun s h1 h2 => ?_,
      by rw [hrun1, hcb1_ip], by rw [hrun1, hcb1_wt], by rw [hrun1, hcb1_out], ?_⟩
    · obtain rfl : s = 1 := by omega
      rw [hrun1]; simp only [BdInv, hcb1_st]
    · obtain rfl : s = 1 := by omega
      rw [hrun1, hcb1_wp]
    · rw [hcm_step, Action.apply_state, hact_st]
      exact Or.inl (by rw [hrun1, hcb1_st, hcm_step])
  | some q' =>
    set d := clampInputMove (posBd cm.inputPos) act.inputTape
    set out' := stepDecOutTag (decOutTag cm.output) act.output
    have hcm1_st : (M.step cm).state = some q' := by rw [hcm_step, Action.apply_state, hact_st]
    by_cases hneedCheck : posBd cm.inputPos = 1 ∧ (d = .neg ∨ d = .pos)
    · obtain ⟨hinv2, hwp2, hip2, hwt2, hout2, hst2⟩ :=
        normalizeBoundaryTM_sim_live_step_checkBd M emptyAns hne hcm_st hact_st
          hneedCheck.1 hneedCheck.2 hcb1 hcb1_ip hcb1_wt hcb1_wp hcb1_out
      exact ⟨2, by omega, le_rfl, hinv2, hwp2, hip2, hwt2, hout2, by rw [hcm1_st]; exact hst2⟩
    · have hcb1_st : (Mbd.step cb).state =
          some (.run q' (posBd (M.step cm).inputPos) (decOutTag (M.step cm).output)) := by
        rw [hcb1, show decOutTag (M.step cm).output = out' from by
          rw [hcm_step, Action.apply_output, decOutTag_append]]
        dsimp only [normalizeBoundaryTr]
        rw [show M.tr q cm.inputSymbol cm.workTapeSymbols = act from rfl, hact_st,
          Action.apply_state, hcm_step, Action.apply_inputPos]
        exact congrArg some (bdNext_direct hne cm.inputPos act.inputTape
          (fun bd => BdStateImpl.run q' bd out') (fun dir => .checkBd q' dir out') hneedCheck)
      refine ⟨1, le_rfl, by omega, fun s h1 h2 => ?_, fun s h1 h2 => ?_,
        by rw [hrun1, hcb1_ip], by rw [hrun1, hcb1_wt], by rw [hrun1, hcb1_out],
        by rw [hcm1_st, hrun1, hcb1_st]⟩
      · obtain rfl : s = 1 := by omega
        rw [hrun1]; exact bdInv_of_run_state hne hcb1_st hcb1_ip
      · obtain rfl : s = 1 := by omega
        rw [hrun1, hcb1_wp]

/-- Step-by-step simulation of `M` after the initial step of `normalizeBoundaryTMImpl M emptyAns`
on a non-empty input `1 ≤ input.length`: every `t` steps of `M` correspond to `τ ≤ 2 * t` steps
from `Mbd.step (Mbd.initCfg input)` matching `M`'s work-tape state after `t` steps, visiting only
work-tape head positions visited by `M` within step `t`, and preserving `BdInv`. -/
private theorem normalizeBoundaryTM_sim_nonempty {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool} (hne : 1 ≤ input.length) :
    ∀ t : ℕ, ∃ τ : ℕ, τ ≤ 2 * t ∧
      let cm := M.runFrom (M.initCfg input) t
      let Mbd := normalizeBoundaryTMImpl M emptyAns
      let cb := Mbd.runFrom (Mbd.step (Mbd.initCfg input)) τ
      (∀ r ≤ τ, BdInv (Mbd.runFrom (Mbd.step (Mbd.initCfg input)) r)) ∧
      (∀ r ≤ τ, ∀ i : Fin k,
        ∃ j ≤ t,
          (Mbd.runFrom (Mbd.step (Mbd.initCfg input)) r).workTapePos i =
            (M.runFrom (M.initCfg input) j).workTapePos i) ∧
      cb.inputPos = cm.inputPos ∧ cb.workTapes = cm.workTapes ∧
      cb.workTapePos = cm.workTapePos ∧ cb.output = [] ∧
      (match cm.state with
        | some q => cb.state = some (.run q (posBd cm.inputPos) (decOutTag cm.output))
        | none => cb.state = some (.emitHalt (decide (decOutTag cm.output = 1))) ∨
            (cb.state = none ∧ cb.output = [decide (decOutTag cm.output = 1)])) := by
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  have hstep0 := normalizeBoundaryTM_step0_nonempty M emptyAns hne
  intro t
  induction t with
  | zero =>
    refine ⟨0, Nat.zero_le _, ?_⟩
    simp only [runFrom, Function.iterate_zero_apply, hstep0]
    refine ⟨fun r hr => ?_, fun r hr i => ?_, rfl, rfl, rfl, trivial, rfl⟩
    · obtain rfl : r = 0 := Nat.le_zero.mp hr
      exact bdInv_of_run_state hne rfl rfl
    · obtain rfl : r = 0 := Nat.le_zero.mp hr
      exact ⟨0, le_rfl, rfl⟩
  | succ t ih =>
    obtain ⟨τ, hτ_le, hinv, hvis, hin_pos, hwt, hwp, hout, hst⟩ := ih
    set cm := M.runFrom (M.initCfg input) t
    have hcm_succ : M.runFrom (M.initCfg input) (t + 1) = M.step cm := by
      rw [runFrom, Function.iterate_succ_apply']
      rfl
    cases hcm_st : cm.state with
    | none =>
      refine ⟨τ, by omega, hinv,
        fun r hr i => let ⟨j, hj, hp⟩ := hvis r hr i; ⟨j, by omega, hp⟩, ?_⟩
      rw [hcm_succ, step_of_halt hcm_st]
      exact ⟨hin_pos, hwt, hwp, hout, by rw [hcm_st]; simpa only [hcm_st] using hst⟩
    | some q =>
      simp only [hcm_st] at hst
      obtain ⟨δ, hδ1, hδ2, hδ_inv, hδ_wp, hδ_ip, hδ_wt, hδ_out, hδ_st⟩ :=
        normalizeBoundaryTM_sim_live_step M emptyAns hne hcm_st hst hin_pos hwt hwp hout
      refine ⟨τ + δ, by omega, fun r hr => ?_, fun r hr i => ?_, ?_⟩
      · by_cases hrτ : r ≤ τ
        · exact hinv r hrτ
        · rw [show r = τ + (r - τ) by omega, runFrom_add]
          exact hδ_inv (r - τ) (by omega) (by omega)
      · by_cases hrτ : r ≤ τ
        · obtain ⟨j, hj, hpos⟩ := hvis r hrτ i
          exact ⟨j, by omega, hpos⟩
        · refine ⟨t + 1, le_rfl, ?_⟩
          rw [show r = τ + (r - τ) by omega, runFrom_add, hcm_succ]
          exact congrFun (hδ_wp (r - τ) (by omega) (by omega)) i
      · rw [hcm_succ, runFrom_add]
        exact ⟨hδ_ip, hδ_wt, hδ_wp δ hδ1 le_rfl, hδ_out, hδ_st⟩

private theorem normalizeBoundaryTM_spec_empty {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {b : Bool} {t s : ℕ}
    (hM : M.ComputesInTimeAndSpace [] [b] t s) (hempty : emptyAns = b) :
    (normalizeBoundaryTMImpl M emptyAns).ComputesInTimeAndSpace [] [b] (2 * t + 3) s ∧
      ∀ r, (normalizeBoundaryTMImpl M emptyAns).NoInputClamp
        ((normalizeBoundaryTMImpl M emptyAns).runFrom
          ((normalizeBoundaryTMImpl M emptyAns).initCfg []) r) := by
  subst hempty
  set Mbd := normalizeBoundaryTMImpl M emptyAns with hMbd
  obtain ⟨h1, h2⟩ := normalizeBoundaryTM_empty_runs M emptyAns
  rw [← hMbd] at h1 h2
  have hcomp : Mbd.ComputesInTimeAndSpace [] [emptyAns] (2 * t + 3) s := by
    refine ⟨⟨2, by rw [h2], by rw [h2]⟩,
      (runsInTime_of_halted (by rw [h2])).mono (by omega), fun p => ?_⟩
    have hwp : ∀ c ∈ p.toRunPath, ∀ i, c.workTapePos i ∈ ({0} : Finset ℤ) := by
      rintro _ ⟨j, rfl⟩ i
      rw [runPath_apply_eq_runFrom, p.head_eq, Finset.mem_singleton]
      rcases j.val with _ | _ | m
      · rfl
      · rw [h1]
      · rw [runFrom_eq_of_halt Mbd _ (by omega : 2 ≤ m + 2) (by rw [h2]), h2]
    exact ((MultiTapeNTM.RunPath.space_le_sum_card p.toRunPath hwp).trans (by simp)).trans
      hM.2.2.numTapes_le
  refine ⟨hcomp, fun r => ?_⟩
  rcases r with _ | _ | m
  · exact noInputClamp_of_bdInv M emptyAns
      (by simp [runFrom, Cfg.init, BdInv, hMbd, normalizeBoundaryTMImpl])
  · rw [h1]; exact noInputClamp_of_bdInv M emptyAns (by simp [BdInv])
  · rw [runFrom_eq_of_halt Mbd _ (by omega : 2 ≤ m + 2) (by rw [h2]), h2]
    trivial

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
          some (.emitHalt b) ∨
      (((normalizeBoundaryTMImpl M emptyAns).runFrom
        ((normalizeBoundaryTMImpl M emptyAns).step
          ((normalizeBoundaryTMImpl M emptyAns).initCfg input)) τ).state = none ∧
        ((normalizeBoundaryTMImpl M emptyAns).runFrom
          ((normalizeBoundaryTMImpl M emptyAns).step
            ((normalizeBoundaryTMImpl M emptyAns).initCfg input)) τ).output = [b])) :
    (MultiTapeNTM.RunPath.ofDeterministic (normalizeBoundaryTMImpl M emptyAns)
      ((normalizeBoundaryTMImpl M emptyAns).initCfg input) (τ + 2)).space ≤ s := by
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  let p := MultiTapeNTM.RunPath.ofDeterministic Mbd (Mbd.initCfg input) (τ + 2)
  let q := MultiTapeNTM.ComputationPath.ofDeterministic M input t
  have hrun_shift (r : ℕ) : Mbd.runFrom (Mbd.initCfg input) (r + 1) =
      Mbd.runFrom (Mbd.step (Mbd.initCfg input)) r := by
    rw [runFrom, Function.iterate_succ_apply]; rfl
  have hsub : ∀ i : Fin k,
      MultiTapeNTM.RunPath.visitedByTapeHead p i ⊆
        MultiTapeNTM.RunPath.visitedByTapeHead q.toRunPath i := by
    intro i z hz
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead] at hz ⊢
    obtain ⟨_, ⟨idx, rfl⟩, rfl⟩ := hz
    change ∃ c ∈ q.toRunPath,
      c.workTapePos i = (Mbd.runFrom (Mbd.initCfg input) idx.val).workTapePos i
    rcases hval : idx.val with _ | r
    · exact ⟨M.initCfg input, ⟨⟨0, Nat.succ_pos _⟩, rfl⟩, rfl⟩
    · rw [hrun_shift]
      by_cases hr : r ≤ τ
      · obtain ⟨j, hj, hpos⟩ := hvis r hr i
        exact ⟨M.runFrom (M.initCfg input) j, ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩, hpos.symm⟩
      · have hr_eq : r = τ + 1 := by
          have hlt : idx.val < τ + 3 := idx.isLt
          omega
        rw [hr_eq, runFrom, Function.iterate_succ_apply', ← runFrom]
        refine ⟨M.runFrom (M.initCfg input) t, ⟨⟨t, Nat.lt_succ_self _⟩, rfl⟩, ?_⟩
        rcases hst with hemit | ⟨hh, _⟩
        · rw [step_of_state hemit, show Mbd.tr _ _ _ = normalizeBoundaryTr M emptyAns _ _ _ from
            tr_ofTr _ _ _ _ _]
          simp only [Action.apply_workTapePos, normalizeBoundaryTr, SignType.coe_zero, add_zero]
          exact (congrFun hwp i).symm
        · rw [step_of_halt hh]; exact (congrFun hwp i).symm
  exact (Finset.sum_le_sum fun i _ => Finset.card_le_card (hsub i)).trans (hM.2.2 q)

/-- When `M.ComputesInTimeAndSpace input [b] t s` and `input = [] → emptyAns = b`,
`normalizeBoundaryTMImpl M emptyAns` computes `[b]` on `input` within time `2 * t + 3` and
space `s`, with `NoInputClamp` along every reachable configuration `runFrom (initCfg input) r`. -/
private theorem normalizeBoundaryTM_spec_impl {k : ℕ} {State : Type*} (M : MultiTapeTM k Bool State)
    (emptyAns : Bool) {input : List Bool} {b : Bool} {t s : ℕ}
    (hM : M.ComputesInTimeAndSpace input [b] t s)
    (hempty : input = [] → emptyAns = b) :
    (normalizeBoundaryTMImpl M emptyAns).ComputesInTimeAndSpace input [b] (2 * t + 3) s ∧
      ∀ r, (normalizeBoundaryTMImpl M emptyAns).NoInputClamp
        ((normalizeBoundaryTMImpl M emptyAns).runFrom
          ((normalizeBoundaryTMImpl M emptyAns).initCfg input) r) := by
  set Mbd := normalizeBoundaryTMImpl M emptyAns with hMbd
  rcases Nat.eq_zero_or_pos input.length with hlen0 | hne
  · obtain rfl : input = [] := List.eq_nil_of_length_eq_zero hlen0
    exact normalizeBoundaryTM_spec_empty M emptyAns hM (hempty rfl)
  · obtain ⟨τ, hτ_le, hinv, hvis, _, _, hwp, hout, hst⟩ :=
      normalizeBoundaryTM_sim_nonempty M emptyAns hne t
    obtain ⟨hcm_halt, hcm_out⟩ := runFrom_output_eq_of_halted M hM
    have htag : decide (decOutTag (M.runFrom (M.initCfg input) t).output = 1) = b := by
      rw [hcm_out]; cases b <;> decide
    simp only [Cfg.Halted] at hcm_halt
    rw [hcm_halt, htag] at hst
    have hrun_shift (r : ℕ) : Mbd.runFrom (Mbd.initCfg input) (r + 1) =
        Mbd.runFrom (Mbd.step (Mbd.initCfg input)) r := by
      rw [runFrom, Function.iterate_succ_apply]; rfl
    have hhalt_at : (Mbd.runFrom (Mbd.initCfg input) (τ + 2)).Halted ∧
        (Mbd.runFrom (Mbd.initCfg input) (τ + 2)).output = [b] := by
      rcases hst with hemit | ⟨hh, ho⟩
      · have hstep : Mbd.runFrom (Mbd.initCfg input) (τ + 2) =
            Mbd.step (Mbd.runFrom (Mbd.step (Mbd.initCfg input)) τ) := by
          rw [show τ + 2 = (τ + 1) + 1 by omega, hrun_shift, runFrom,
            Function.iterate_succ_apply']; rfl
        rw [hstep, step_of_state hemit,
          show Mbd.tr _ _ _ = normalizeBoundaryTr M emptyAns _ _ _ from tr_ofTr _ _ _ _ _]
        exact ⟨rfl, by
          simp only [Action.apply_output, normalizeBoundaryTr, Option.toList_some]
          rw [hout]; rfl⟩
      · rw [show τ + 2 = (τ + 1) + 1 by omega, hrun_shift,
          runFrom_eq_of_halt Mbd _ (Nat.le_succ τ) hh]
        exact ⟨hh, ho⟩
    have hcomp : Mbd.ComputesInTimeAndSpace input [b] (2 * t + 3) s := by
      rw [computesInTimeAndSpace_iff_exists_runPath]
      exact ⟨MultiTapeNTM.RunPath.ofDeterministic Mbd (Mbd.initCfg input) (τ + 2),
        rfl, hhalt_at.1, hhalt_at.2, by dsimp [MultiTapeNTM.RunPath.ofDeterministic]; omega,
        normalizeBoundaryTM_nonempty_space M emptyAns hM hvis hwp hst⟩
    refine ⟨hcomp, fun r => ?_⟩
    rcases r with _ | r
    · exact noInputClamp_of_bdInv M emptyAns
        (by simp [runFrom, Cfg.init, BdInv, hMbd, normalizeBoundaryTMImpl])
    · rw [hrun_shift]
      by_cases hr : r ≤ τ
      · exact noInputClamp_of_bdInv M emptyAns (hinv r hr)
      · have hh2 : (Mbd.runFrom (Mbd.step (Mbd.initCfg input)) (τ + 1)).state = none := by
          simpa only [show τ + 2 = (τ + 1) + 1 by omega, hrun_shift] using hhalt_at.1
        rw [runFrom_eq_of_halt Mbd _ (by omega : τ + 1 ≤ r) hh2, NoInputClamp, hh2]
        trivial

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
          ((normalizeBoundaryTM M emptyAns).initCfg input) r) :=
  normalizeBoundaryTM_spec_impl M emptyAns hM hempty

end BoundaryNormalForm

/-! ### 2. Bennett (1973) clean reversible history-tape simulation -/

section Bennett1973

/-- Cyclic permutation of `Option Bool` (`none ↦ some true ↦ some false ↦ none`) used for
reversible origin-marker creation on tape `k`. -/
private def cycleOptBool : Option Bool → Option Bool
  | none => some true
  | some true => some false
  | some false => none

/-- Inverse cyclic permutation (`some true ↦ none ↦ some false ↦ some true`). -/
private def cycleOptBoolInv : Option Bool → Option Bool
  | some true => none
  | none => some false
  | some false => some true

private theorem cycleOptBoolInv_cycleOptBool (x : Option Bool) :
    cycleOptBoolInv (cycleOptBool x) = x := by
  cases x with | none => rfl | some b => cases b <;> rfl

private theorem cycleOptBool_cycleOptBoolInv (x : Option Bool) :
    cycleOptBool (cycleOptBoolInv x) = x := by
  cases x with | none => rfl | some b => cases b <;> rfl

/-- Live (non-halting-emitter) states of `BdStateImpl State`. -/
private abbrev LiveBd (State : Type) := { s : BdStateImpl State // ∀ ans, s ≠ .emitHalt ans }

/-- Non-initial states of `BdStateImpl State` (every live successor of `normalizeBoundaryTM` is
non-initial). -/
private abbrev NonInitBd (State : Type) := { s : BdStateImpl State // s ≠ .init }

/-- One history record saved on the binary history tape per forward step of `M_bd`. -/
private abbrev HistRecord (k : ℕ) (State : Type) :=
  LiveBd State × Option Bool × (Fin k → Option Bool)

private noncomputable instance {State : Type} [Fintype State] : Fintype (LiveBd State) :=
  Fintype.ofFinite _

private noncomputable instance {State : Type} [Fintype State] : Fintype (NonInitBd State) :=
  Fintype.ofFinite _

/-- Fixed positive bit-width sufficient to encode one step history record of `bennett73TM`. -/
noncomputable def histWidth (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  Nat.size (Fintype.card (HistRecord k State)) + 1

/-- `histWidth k State` is always positive. -/
theorem histWidth_pos (k : ℕ) (State : Type) [Fintype State] : 1 ≤ histWidth k State :=
  Nat.succ_pos _

/-- Explicit upper bound on `histWidth k State` in terms of `k` and `Fintype.card State`. -/
theorem histWidth_le (k : ℕ) (State : Type) [Fintype State] :
    histWidth k State ≤ 2 * k + Nat.log2 (15 * Fintype.card State + 1) + 4 := by
  let toSum : LiveBd State → Unit ⊕ (State × Fin 3 × Fin 3) ⊕ (State × Bool × Fin 3)
    | ⟨.init, _⟩ => .inl ()
    | ⟨.run q b o, _⟩ => .inr (.inl (q, b, o))
    | ⟨.checkBd q d o, _⟩ => .inr (.inr (q, d, o))
    | ⟨.emitHalt a, h⟩ => absurd rfl (h a)
  have hlive : Fintype.card (LiveBd State) ≤ 15 * Fintype.card State + 1 := by
    have h := Fintype.card_le_of_injective toSum (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      cases a <;> cases b <;>
        first | exact absurd rfl (ha _) | exact absurd rfl (hb _) | simp_all [toSum])
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool] at h
    omega
  have hhist : Fintype.card (HistRecord k State) ≤
      (15 * Fintype.card State + 1) * 2 ^ (2 * k + 2) := by
    simp only [HistRecord, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
    have h3 : 3 * 3 ^ k ≤ 2 ^ (2 * k + 2) := by
      rw [← Nat.pow_succ', show (2 * k + 2 : ℕ) = 2 * (k + 1) by omega, Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    exact Nat.mul_le_mul hlive h3
  have hC : 15 * Fintype.card State + 1 < 2 ^ (Nat.log2 (15 * Fintype.card State + 1) + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self one_lt_two _
  have hp : 2 ^ (Nat.log2 (15 * Fintype.card State + 1) + 1) * 2 ^ (2 * k + 2) =
      2 ^ (2 * k + Nat.log2 (15 * Fintype.card State + 1) + 3) := by
    rw [← Nat.pow_add]
    ring_nf
  exact Nat.succ_le_succ (Nat.size_le.2 (hp ▸ lt_of_le_of_lt hhist
    (Nat.mul_lt_mul_of_pos_right hC (by positivity))))

/-- Fixed-width binary encoding of a `HistRecord`. -/
private noncomputable def encodeHist {k : ℕ} {State : Type} [Fintype State]
    (r : HistRecord k State) : List Bool :=
  Cslib.BitString.binaryWord (histWidth k State) (Fintype.equivFin (HistRecord k State) r).val

private theorem length_encodeHist {k : ℕ} {State : Type} [Fintype State]
    (r : HistRecord k State) : (encodeHist r).length = histWidth k State := by
  refine Cslib.BitString.length_binaryWord ?_
  have hlt := (Fintype.equivFin (HistRecord k State) r).isLt
  have hsz : Fintype.card (HistRecord k State) < 2 ^ (histWidth k State) := by
    have h1 : Fintype.card (HistRecord k State) <
        2 ^ Nat.size (Fintype.card (HistRecord k State)) := Nat.lt_size_self _
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
  exact lt_trans hlt hsz

private theorem encodeHist_injective {k : ℕ} {State : Type} [Fintype State] :
    Function.Injective (encodeHist (k := k) (State := State)) := by
  intro r₁ r₂ h
  have hv := congrArg Cslib.BitString.binaryValue h
  simp only [encodeHist, Cslib.BitString.binaryValue_binaryWord] at hv
  exact (Fintype.equivFin (HistRecord k State)).injective (Fin.ext hv)

/-- Strict suffix bit lists of length `< W`. -/
private abbrev StrictBits (W : ℕ) := { l : List Bool // l.length < W }

/-- Full bit lists of length `= W`. -/
private abbrev FullBits (W : ℕ) := { l : List Bool // l.length = W }

/-- Decode a full `W`-bit list back to its unique `HistRecord`, if any. -/
private noncomputable def decodeHist? {k : ℕ} {State : Type} [Fintype State]
    (bs : List Bool) : Option (HistRecord k State) :=
  Function.extend encodeHist some (fun _ => none) bs

private theorem decodeHist?_encodeHist {k : ℕ} {State : Type} [Fintype State]
    (r : HistRecord k State) : decodeHist? (encodeHist r) = some r :=
  Function.Injective.extend_apply encodeHist_injective some (fun _ => none) r

private theorem decodeHist?_eq_some_iff {k : ℕ} {State : Type} [Fintype State] {bs : List Bool}
    {r : HistRecord k State} : decodeHist? bs = some r ↔ encodeHist r = bs := by
  constructor
  · intro h
    by_cases hex : ∃ r' : HistRecord k State, encodeHist r' = bs
    · obtain ⟨r', rfl⟩ := hex
      rw [decodeHist?_encodeHist] at h
      cases h
      rfl
    · have hnone : decodeHist? (k := k) (State := State) bs = none :=
        Function.extend_apply' some (fun _ => none) bs hex
      rw [hnone] at h
      cases h
  · rintro rfl
    exact decodeHist?_encodeHist r

/-- Every `LiveBd` state has a non-halting, non-initial successor under `normalizeBoundaryTM`. -/
private noncomputable def liveBdNext {k : ℕ} {State : Type}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) : HistRecord k State → NonInitBd State
  | (⟨q, hlive⟩, inp, w) =>
    let act := (normalizeBoundaryTMImpl M emptyAns).tr q inp w
    have hne_none : act.state ≠ none := by
      intro h
      obtain ⟨ans, hans⟩ := (normalizeBoundaryTM_tr_halt_and_out_iff_impl M emptyAns q inp w).1.mp h
      exact hlive ans hans
    ⟨act.state.get (Option.isSome_iff_ne_none.mpr hne_none), fun heq => by
      apply normalizeBoundaryTM_tr_state_ne_init_impl M emptyAns q inp w
      rw [← heq, Option.some_get]⟩

private theorem liveBdNext_spec {k : ℕ} {State : Type}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) : ∀ (r : HistRecord k State),
    match r with
    | (⟨q, _⟩, inp, w) =>
      ((normalizeBoundaryTMImpl M emptyAns).tr q inp w).state =
        some (liveBdNext M emptyAns r).val
  | (⟨_, _⟩, _, _) => by
    simp only [liveBdNext, Option.some_get]

/-- Internal control state of Bennett's (1973) zero-error-state globally bijective history-tape
simulator `bennett73TM` on `normalizeBoundaryTM M emptyAns`. -/
private inductive Bennett73StateImpl (k : ℕ) (State : Type) [Fintype State] where
  | boot
  | bootMove
  | fwd (q : BdStateImpl State) (v : Bool)
  | fwdMove (r : HistRecord k State) (v : Bool)
  | swapCell (v : Bool) (q : NonInitBd State)
      (rest : StrictBits (histWidth k State)) (mode : Option Bool)
  | afterSwap (v : Bool) (q : NonInitBd State)
      (rest : StrictBits (histWidth k State)) (outMode : Option Bool)
  | decodePop (v : Bool) (q : NonInitBd State)
      (bits : FullBits (histWidth k State))
  | rev (q : BdStateImpl State) (v : Bool)
  | revWrite (r : HistRecord k State) (v : Bool)
  | finishErase (v : Bool)
  | finishHalt (v : Bool)
  deriving DecidableEq

/-- Control state type of Bennett's (1973) clean reversible history-tape simulator
`bennett73TM`. -/
def Bennett73State (k : ℕ) (State : Type) [Fintype State] : Type :=
  Bennett73StateImpl k State

private instance {W : ℕ} : Finite (StrictBits W) := by
  let f : StrictBits W → (Fin W → Option Bool) := fun l i => l.val[i.val]?
  refine Finite.of_injective f fun a b h => Subtype.ext ?_
  have heq : ∀ i < W, a.val[i]? = b.val[i]? := fun i hi => congrFun h ⟨i, hi⟩
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < W
  · exact heq i hi
  · rw [List.getElem?_eq_none (by have := a.property; omega),
      List.getElem?_eq_none (by have := b.property; omega)]

private instance {W : ℕ} : Finite (FullBits W) := by
  let f : FullBits W → (Fin W → Bool) := fun l i => l.val[i.val]'(l.property.symm ▸ i.isLt)
  refine Finite.of_injective f fun a b h => Subtype.ext ?_
  refine List.ext_getElem (a.property.trans b.property.symm) fun i hi₁ _ => ?_
  simpa [f] using congrFun h ⟨i, a.property ▸ hi₁⟩

private instance {k : ℕ} {State : Type} [Fintype State] : Finite (Bennett73StateImpl k State) := by
  let S := BdStateImpl State
  let W := histWidth k State
  let R := HistRecord k State
  let NI := NonInitBd State
  let toSum : Bennett73StateImpl k State →
      Unit ⊕ Unit ⊕ (S × Bool) ⊕ (R × Bool) ⊕ (Bool × NI × StrictBits W × Option Bool) ⊕
      (Bool × NI × StrictBits W × Option Bool) ⊕ (Bool × NI × FullBits W) ⊕
      (S × Bool) ⊕ (R × Bool) ⊕ Bool ⊕ Bool
    | .boot => .inl ()
    | .bootMove => .inr (.inl ())
    | .fwd q v => .inr (.inr (.inl (q, v)))
    | .fwdMove r v => .inr (.inr (.inr (.inl (r, v))))
    | .swapCell v q rs m => .inr (.inr (.inr (.inr (.inl (v, q, rs, m)))))
    | .afterSwap v q rs m => .inr (.inr (.inr (.inr (.inr (.inl (v, q, rs, m))))))
    | .decodePop v q bs => .inr (.inr (.inr (.inr (.inr (.inr (.inl (v, q, bs)))))))
    | .rev q v => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (q, v))))))))
    | .revWrite r v => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, v)))))))))
    | .finishErase v => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v)))))))))
    | .finishHalt v => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr v)))))))))
  exact Finite.of_injective toSum fun x y h => by cases x <;> cases y <;> simp_all [toSum]

instance {k : ℕ} {State : Type} [Fintype State] : Finite (Bennett73State k State) :=
  inferInstanceAs (Finite (Bennett73StateImpl k State))

noncomputable instance {k : ℕ} {State : Type} [Fintype State] :
    DecidableEq (Bennett73State k State) :=
  Classical.decEq _

noncomputable instance {k : ℕ} {State : Type} [Fintype State] :
    Fintype (Bennett73State k State) :=
  Fintype.ofFinite _

/-- Initial control state of `bennett73TM`. -/
noncomputable def Bennett73State.boot {k : ℕ} {State : Type} [Fintype State] :
    Bennett73State k State :=
  Bennett73StateImpl.boot

/-- Final halting single-emission state of `bennett73TM`. -/
noncomputable def Bennett73State.finishHalt {k : ℕ} {State : Type} [Fintype State] (v : Bool) :
    Bennett73State k State :=
  Bennett73StateImpl.finishHalt v

/-- `Bennett73State.boot` is distinct from every `Bennett73State.finishHalt v`. -/
theorem Bennett73State.boot_ne_finishHalt {k : ℕ} {State : Type} [Fintype State] (v : Bool) :
    (Bennett73State.boot : Bennett73State k State) ≠ Bennett73State.finishHalt v := by
  change (Bennett73StateImpl.boot : Bennett73StateImpl k State) ≠ Bennett73StateImpl.finishHalt v
  intro h; cases h

/-- `Bennett73State.finishHalt` is injective. -/
theorem Bennett73State.finishHalt_injective {k : ℕ} {State : Type} [Fintype State] :
    Function.Injective (Bennett73State.finishHalt (k := k) (State := State)) := by
  intro a b h
  change (Bennett73StateImpl.finishHalt a : Bennett73StateImpl k State) =
    Bennett73StateImpl.finishHalt b at h
  cases h; rfl

/-- Lift a `Fin k` work-tape action to `Fin (k + 1)` with a specified action on history tape `k`. -/
private def liftWorkAction {k : ℕ} (w : Fin k → Option (Option Bool) × SignType)
    (h : Option (Option Bool) × SignType) : Fin (k + 1) → Option (Option Bool) × SignType :=
  Fin.lastCases h w

/-- Pure write-only action (zero head moves) on tapes `0 .. k - 1`. -/
private def writeOnlyAction {k : ℕ} {St : Type*} (w : Fin k → Option (Option Bool))
    (next : Option St) : Action (k + 1) Bool St where
  inputTape := 0
  workTapes := liftWorkAction (fun i => (w i, 0)) (none, 0)
  output := none
  state := next

/-- Pure head-move action (no tape writes). -/
private def moveOnlyAction {k : ℕ} {St : Type*} (dIn : SignType) (dW : Fin k → SignType)
    (dHist : SignType) (next : Option St) : Action (k + 1) Bool St where
  inputTape := dIn
  workTapes := liftWorkAction (fun i => (none, dW i)) (none, dHist)
  output := none
  state := next

/-- Action touching only history tape `k`. -/
private def histOnlyAction {k : ℕ} {St : Type*} (hWrite : Option (Option Bool)) (dHist : SignType)
    (next : Option St) : Action (k + 1) Bool St where
  inputTape := 0
  workTapes := liftWorkAction (fun _ => (none, 0)) (hWrite, dHist)
  output := none
  state := next

/-- Post-write work symbols after applying `M_bd.tr` to a history record. -/
private noncomputable def postWork {k : ℕ} {State : Type}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) : HistRecord k State → Fin k → Option Bool
  | (⟨q, _⟩, inp, w), i =>
    (((normalizeBoundaryTMImpl M emptyAns).tr q inp w).workTapes i).1.getD (w i)

/-- Head of a nonempty `FullBits W` (`1 ≤ W`). -/
private def fullBitsHead {W : ℕ} (hW : 1 ≤ W) (bs : FullBits W) : Bool :=
  bs.val.head (by intro h; have := bs.property; simp [h] at this; omega)

/-- Tail of a nonempty `FullBits W` (`1 ≤ W`), returning a `StrictBits W`. -/
private def fullBitsTail {W : ℕ} (hW : 1 ≤ W) (bs : FullBits W) : StrictBits W :=
  ⟨bs.val.tail, by
    cases h : bs.val with
    | nil => have := bs.property; simp [h] at this; omega
    | cons _ tl =>
      have := bs.property
      simp only [h, List.length_cons] at this
      simp only [List.tail_cons]
      omega⟩

private theorem cons_fullBitsHead_tail {W : ℕ} (hW : 1 ≤ W) (bs : FullBits W) :
    fullBitsHead hW bs :: (fullBitsTail hW bs).val = bs.val := by
  cases h : bs.val with
  | nil => have := bs.property; simp [h] at this; omega
  | cons b tl => simp [fullBitsHead, fullBitsTail, h]

open scoped Classical in
/-- Transition function of `bennett73TM M emptyAns`: zero error states, locally bijective at
every live transition. -/
private noncomputable def bennett73Tr {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    Bennett73StateImpl k State → Option Bool → (Fin (k + 1) → Option Bool) →
      Action (k + 1) Bool (Bennett73StateImpl k State) :=
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  let W := histWidth k State
  let hW : 1 ≤ W := histWidth_pos k State
  fun st inp work =>
    let wM : Fin k → Option Bool := fun i => work i.castSucc
    let wH : Option Bool := work (Fin.last k)
    match st with
    | .boot =>
      histOnlyAction (some (cycleOptBool wH)) 0 (some .bootMove)
    | .bootMove =>
      histOnlyAction none 1 (some (.fwd .init false))
    | .fwd q v =>
      if h : ∃ ans, q = .emitHalt ans then
        -- Turn around at the unique halting state, XORing `ans` into `v` (self-inverse bijection!)
        let ans := match q with | .emitHalt a => a | _ => false
        moveOnlyAction 0 (fun _ => 0) 0 (some (.rev q (xor v ans)))
      else
        have hlive : ∀ ans, q ≠ .emitHalt ans := fun ans heq => h ⟨ans, heq⟩
        let act := Mbd.tr q inp wM
        writeOnlyAction (fun i => (act.workTapes i).1) (some (.fwdMove (⟨q, hlive⟩, inp, wM) v))
    | .fwdMove r v =>
      let (⟨qR, _⟩, inpR, wR) := r
      let act := Mbd.tr qR inpR wR
      let q' := liveBdNext M emptyAns r
      let bs : FullBits W := ⟨encodeHist r, length_encodeHist r⟩
      moveOnlyAction act.inputTape (fun i => (act.workTapes i).2) 0
        (some (.swapCell v q' (fullBitsTail hW bs) (some (fullBitsHead hW bs))))
    | .swapCell v q rest mode =>
      -- `Prod.swap (mode, wH)`: writes `mode` onto tape `k` and passes `wH` into `afterSwap`!
      histOnlyAction (some mode) 0 (some (.afterSwap v q rest wH))
    | .afterSwap v q rest outMode =>
      match outMode with
      | none =>
        -- Finished pushing one bit: advance tape `k` by `+1`
        match h : rest.val with
        | [] => histOnlyAction none 1 (some (.fwd q.val v))
        | b :: tl =>
          histOnlyAction none 1
            (some (.swapCell v q ⟨tl, by have := rest.property; simp [h] at this; omega⟩ (some b)))
      | some b =>
        -- Finished popping bit `b`: if `rest.length + 1 < W`, move `-1` to pop next bit;
        -- if `rest.length + 1 = W`, enter `decodePop` with the full `W`-bit record!
        if h : rest.val.length + 1 < W then
          histOnlyAction none (-1)
            (some (.swapCell v q ⟨b :: rest.val, by simp only [List.length_cons]; exact h⟩ none))
        else
          histOnlyAction none 0
            (some (.decodePop v q
              ⟨b :: rest.val, by have := rest.property; simp only [List.length_cons]; omega⟩))
    | .decodePop v q bits =>
      open scoped Classical in
      match decodeHist? bits.val with
      | some r =>
        if liveBdNext M emptyAns r = q then
          let (⟨qR, _⟩, inpR, wR) := r
          let act := Mbd.tr qR inpR wR
          moveOnlyAction (-act.inputTape) (fun i => -(act.workTapes i).2) 0 (some (.revWrite r v))
        else
          moveOnlyAction 0 (fun _ => 0) 0
            (some (.swapCell v q (fullBitsTail hW bits) (some (fullBitsHead hW bits))))
      | none =>
        moveOnlyAction 0 (fun _ => 0) 0
          (some (.swapCell v q (fullBitsTail hW bits) (some (fullBitsHead hW bits))))
    | .rev q v =>
      if h : q = .init then
        histOnlyAction none (-1) (some (.finishErase v))
      else
        histOnlyAction none (-1) (some (.swapCell v ⟨q, h⟩ ⟨[], hW⟩ none))
    | .revWrite r v =>
      open scoped Classical in
      let (⟨qR, _⟩, inpR, wR) := r
      if inp = inpR ∧ ∀ i, wM i = postWork M emptyAns r i then
        writeOnlyAction (fun i => some (wR i)) (some (.rev qR v))
      else
        writeOnlyAction (fun _ => none) (some (.fwdMove r v))
    | .finishErase v =>
      histOnlyAction (some (cycleOptBoolInv wH)) 0 (some (.finishHalt v))
    | .finishHalt v =>
      { inputTape := 0, workTapes := fun _ => (none, 0), output := some v, state := none }

private noncomputable def bennett73TMImpl {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    MultiTapeTM (k + 1) Bool (Bennett73StateImpl k State) :=
  ofTr .boot (bennett73Tr M emptyAns)

/-- **Bennett (1973) reversible history-tape simulation** of a `MultiTapeTM` decider: simulates
`normalizeBoundaryTM M emptyAns` forward while pushing fixed-width history records onto tape `k`,
XORs the verdict into finite control at halting, and runs backwards erasing tape `k` and
uncomputing all `k` work tapes back to blank before emitting `[b]` and halting [Bennett1973]. -/
noncomputable def bennett73TM {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    MultiTapeTM (k + 1) Bool (Bennett73State k State) :=
  bennett73TMImpl M emptyAns

/-- The initial state of `bennett73TM M emptyAns` is `Bennett73State.boot`. -/
theorem bennett73TM_q₀ {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    (bennett73TM M emptyAns).q₀ = Bennett73State.boot := by
  change (bennett73TMImpl M emptyAns).q₀ = Bennett73StateImpl.boot
  rfl

/-- Transition of `bennett73TM M emptyAns` from `Bennett73State.boot` leaves the input and work
tapes `0 .. k - 1` untouched, keeps history head `k` stationary while marking its origin cell,
emits no output, and steps into a live non-`boot` state. -/
theorem bennett73TM_tr_boot {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (inp : Option Bool)
    (work : Fin (k + 1) → Option Bool) :
    ((bennett73TM M emptyAns).tr Bennett73State.boot inp work).inputTape = 0 ∧
      (∀ i : Fin k,
        ((bennett73TM M emptyAns).tr Bennett73State.boot inp work).workTapes i.castSucc =
          (none, 0)) ∧
      (((bennett73TM M emptyAns).tr Bennett73State.boot inp work).workTapes (Fin.last k)).1.isSome =
        true ∧
      (((bennett73TM M emptyAns).tr Bennett73State.boot inp work).workTapes (Fin.last k)).2 = 0 ∧
      ((bennett73TM M emptyAns).tr Bennett73State.boot inp work).output = none ∧
      ((bennett73TM M emptyAns).tr Bennett73State.boot inp work).state.isSome = true ∧
      ((bennett73TM M emptyAns).tr Bennett73State.boot inp work).state ≠
        some Bennett73State.boot := by
  change ((bennett73TMImpl M emptyAns).tr Bennett73StateImpl.boot inp work).inputTape = 0 ∧
    (∀ i : Fin k,
      ((bennett73TMImpl M emptyAns).tr Bennett73StateImpl.boot inp work).workTapes i.castSucc =
        (none, 0)) ∧
    (((bennett73TMImpl M emptyAns).tr Bennett73StateImpl.boot inp work).workTapes
        (Fin.last k)).1.isSome = true ∧
    (((bennett73TMImpl M emptyAns).tr Bennett73StateImpl.boot inp work).workTapes
        (Fin.last k)).2 = 0 ∧
    ((bennett73TMImpl M emptyAns).tr Bennett73StateImpl.boot inp work).output = none ∧
    ((bennett73TMImpl M emptyAns).tr Bennett73StateImpl.boot inp work).state.isSome = true ∧
    ((bennett73TMImpl M emptyAns).tr Bennett73StateImpl.boot inp work).state ≠
      some Bennett73StateImpl.boot
  rw [bennett73TMImpl, tr_ofTr]
  dsimp only [bennett73Tr, histOnlyAction]
  refine ⟨rfl, fun i => by simp [liftWorkAction], by simp [liftWorkAction],
    by simp [liftWorkAction], rfl, rfl, fun h => by cases h⟩

/-- Transition of `bennett73TM M emptyAns` from `Bennett73State.finishHalt v` emits `v` and
halts. -/
theorem bennett73TM_tr_finishHalt {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns v : Bool) (inp : Option Bool)
    (work : Fin (k + 1) → Option Bool) :
    (bennett73TM M emptyAns).tr (Bennett73State.finishHalt v) inp work =
      { inputTape := 0, workTapes := fun _ => (none, 0), output := some v,
        state := none } := by
  change (bennett73TMImpl M emptyAns).tr (Bennett73StateImpl.finishHalt v) inp work =
    { inputTape := 0, workTapes := fun _ => (none, 0), output := some v, state := none }
  rw [bennett73TMImpl, tr_ofTr]
  rfl

private theorem bennett73TM_tr_state_props_impl {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (q : Bennett73StateImpl k State) (inp : Option Bool) (w : Fin (k + 1) → Option Bool) :
    ((bennett73TMImpl M emptyAns).tr q inp w).state ≠ some .boot ∧
      (((bennett73TMImpl M emptyAns).tr q inp w).state = none ↔ ∃ v, q = .finishHalt v) ∧
      (((bennett73TMImpl M emptyAns).tr q inp w).output.isSome = true ↔
        ∃ v, q = .finishHalt v) := by
  rw [bennett73TMImpl, tr_ofTr]
  cases q with
  | finishHalt _ => dsimp only [bennett73Tr]; simp
  | boot | bootMove | fwdMove _ _ | swapCell _ _ _ _ | finishErase _ =>
    dsimp only [bennett73Tr]; simp [histOnlyAction, moveOnlyAction]
  | fwd _ _ =>
    dsimp only [bennett73Tr]
    split_ifs
    · refine ⟨by simp only [moveOnlyAction, ne_eq, Option.some.injEq, reduceCtorEq,
          not_false_eq_true], ?_⟩
      simp only [moveOnlyAction, reduceCtorEq, Option.isSome_none, Bool.false_eq_true,
        false_iff, not_exists]
      exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · refine ⟨by simp only [writeOnlyAction, ne_eq, Option.some.injEq, reduceCtorEq,
          not_false_eq_true], ?_⟩
      simp only [writeOnlyAction, reduceCtorEq, Option.isSome_none, Bool.false_eq_true,
        false_iff, not_exists]
      exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | afterSwap _ _ rest outMode =>
    rcases rest with ⟨restL, _⟩
    dsimp only [bennett73Tr]
    cases outMode with
    | none => cases restL <;> simp [histOnlyAction]
    | some _ => split_ifs <;> simp [histOnlyAction]
  | decodePop _ _ bits =>
    dsimp only [bennett73Tr]
    cases decodeHist? (k := k) (State := State) bits.val with
    | none => simp [moveOnlyAction]
    | some _ => dsimp only; split_ifs <;> simp [moveOnlyAction]
  | rev _ _ => dsimp only [bennett73Tr]; split_ifs <;> simp [histOnlyAction]
  | revWrite _ _ => dsimp only [bennett73Tr]; split_ifs <;> simp [writeOnlyAction]

/-- No transition of `bennett73TM M emptyAns` targets `Bennett73State.boot`. -/
theorem bennett73TM_tr_state_ne_boot {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (q : Bennett73State k State)
    (inp : Option Bool) (work : Fin (k + 1) → Option Bool) :
    ((bennett73TM M emptyAns).tr q inp work).state ≠ some Bennett73State.boot :=
  (bennett73TM_tr_state_props_impl M emptyAns q inp work).1

private theorem bennett73TM_tr_halt_and_out_iff_impl {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (q : Bennett73StateImpl k State) (inp : Option Bool) (w : Fin (k + 1) → Option Bool) :
    (((bennett73TMImpl M emptyAns).tr q inp w).state = none ↔ ∃ v, q = .finishHalt v) ∧
      (((bennett73TMImpl M emptyAns).tr q inp w).output.isSome = true ↔
        ∃ v, q = .finishHalt v) :=
  (bennett73TM_tr_state_props_impl M emptyAns q inp w).2

/-- `bennett73TM M emptyAns` halts and emits output iff its source state is
`Bennett73State.finishHalt v`. -/
theorem bennett73TM_tr_halt_and_out_iff {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (q : Bennett73State k State)
    (inp : Option Bool) (work : Fin (k + 1) → Option Bool) :
    (((bennett73TM M emptyAns).tr q inp work).state = none ↔
        ∃ v, q = Bennett73State.finishHalt v) ∧
      (((bennett73TM M emptyAns).tr q inp work).output.isSome = true ↔
        ∃ v, q = Bennett73State.finishHalt v) :=
  bennett73TM_tr_halt_and_out_iff_impl M emptyAns q inp work

private theorem liftWorkAction_castSucc {k : ℕ} (w : Fin k → Option (Option Bool) × SignType)
    (h : Option (Option Bool) × SignType) (i : Fin k) :
    liftWorkAction w h i.castSucc = w i := by
  simp [liftWorkAction]

private theorem liftWorkAction_last {k : ℕ} (w : Fin k → Option (Option Bool) × SignType)
    (h : Option (Option Bool) × SignType) :
    liftWorkAction w h (Fin.last k) = h := by
  simp [liftWorkAction]

private theorem fullBitsTail_length_succ {W : ℕ} (hW : 1 ≤ W) (bs : FullBits W) :
    (fullBitsTail hW bs).val.length + 1 = W := by
  have h := congrArg List.length (cons_fullBitsHead_tail hW bs)
  simpa only [List.length_cons, bs.property] using h

/-- Target-determined head moves for `bennett73TM` (depends solely on target state `st`). -/
private noncomputable def b73TargetMoves {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    Option (Bennett73StateImpl k State) → SignType × (Fin (k + 1) → SignType) :=
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  let W := histWidth k State
  fun st => match st with
  | none => (0, fun _ => 0)
  | some .boot => (0, fun _ => 0)
  | some .bootMove => (0, fun _ => 0)
  | some (.fwd _ _) => (0, Fin.lastCases 1 fun _ => 0)
  | some (.fwdMove _ _) => (0, fun _ => 0)
  | some (.swapCell _ q rest mode) =>
    match mode with
    | none => (0, Fin.lastCases (-1) fun _ => 0)
    | some b =>
      if rest.val.length + 1 < W then (0, Fin.lastCases 1 fun _ => 0)
      else
        open scoped Classical in
        match decodeHist? (b :: rest.val) with
        | some r =>
          if liveBdNext M emptyAns r = q then
            let act := Mbd.tr r.1.val r.2.1 r.2.2
            (act.inputTape, Fin.lastCases 0 fun i => (act.workTapes i).2)
          else (0, fun _ => 0)
        | none => (0, fun _ => 0)
  | some (.afterSwap _ _ _ _) => (0, fun _ => 0)
  | some (.decodePop _ _ _) => (0, fun _ => 0)
  | some (.rev _ _) => (0, fun _ => 0)
  | some (.revWrite r _) =>
    let act := Mbd.tr r.1.val r.2.1 r.2.2
    (-act.inputTape, Fin.lastCases 0 fun i => -(act.workTapes i).2)
  | some (.finishErase _) => (0, Fin.lastCases (-1) fun _ => 0)
  | some (.finishHalt _) => (0, fun _ => 0)

open scoped Classical in
/-- Target-determined local preimage `(q, w)` for `bennett73TM`. -/
private noncomputable def b73TargetPre {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    Option (Bennett73StateImpl k State) → Option Bool → Option Bool → (Fin (k + 1) → Option Bool) →
      Bennett73StateImpl k State × (Fin (k + 1) → Option Bool) :=
  let W := histWidth k State
  let hW : 1 ≤ W := histWidth_pos k State
  fun st out inp postW =>
    let pM : Fin k → Option Bool := fun i => postW i.castSucc
    let pH : Option Bool := postW (Fin.last k)
    match st with
    | none => (.finishHalt (out.getD false), postW)
    | some .boot => (.boot, postW)
    | some .bootMove =>
      (.boot, Fin.lastCases (cycleOptBoolInv pH) pM)
    | some (.fwd q v) =>
      if h : q = .init then (.bootMove, postW)
      else (.afterSwap v ⟨q, h⟩ ⟨[], hW⟩ none, postW)
    | some (.fwdMove r v) =>
      open scoped Classical in
      if inp = r.2.1 ∧ ∀ i, pM i = postWork M emptyAns r i then
        (.fwd r.1.val v, Fin.lastCases pH r.2.2)
      else (.revWrite r v, postW)
    | some (.swapCell v q rest mode) =>
      match mode with
      | none =>
        match h : rest.val with
        | [] => (.rev q.val v, postW)
        | b :: tl =>
          (.afterSwap v q ⟨tl, by have := rest.property; simp [h] at this; omega⟩ (some b), postW)
      | some b =>
        if h : rest.val.length + 1 < W then
          (.afterSwap v q ⟨b :: rest.val, by simp only [List.length_cons]; exact h⟩ none, postW)
        else
          open scoped Classical in
          match decodeHist? (b :: rest.val) with
          | some r =>
            if liveBdNext M emptyAns r = q then (.fwdMove r v, postW)
            else
              (.decodePop v q
                ⟨b :: rest.val, by have := rest.property; simp only [List.length_cons]; omega⟩,
                    postW)
          | none =>
            (.decodePop v q
              ⟨b :: rest.val, by have := rest.property; simp only [List.length_cons]; omega⟩, postW)
    | some (.afterSwap v q rest outMode) =>
      (.swapCell v q rest pH, Fin.lastCases outMode pM)
    | some (.decodePop v q bits) =>
      (.afterSwap v q (fullBitsTail hW bits) (some (fullBitsHead hW bits)), postW)
    | some (.rev q v) =>
      open scoped Classical in
      if h : ∃ ans, q = .emitHalt ans then
        let ans := match q with | .emitHalt a => a | _ => false
        (.fwd q (xor v ans), postW)
      else
        have hlive : ∀ ans, q ≠ .emitHalt ans := fun ans heq => h ⟨ans, heq⟩
        let r : HistRecord k State := (⟨q, hlive⟩, inp, pM)
        (.revWrite r v, Fin.lastCases pH (postWork M emptyAns r))
    | some (.revWrite r v) =>
      (.decodePop v (liveBdNext M emptyAns r) ⟨encodeHist r, length_encodeHist r⟩, postW)
    | some (.finishErase v) => (.rev .init v, postW)
    | some (.finishHalt v) =>
      (.finishErase v, Fin.lastCases (cycleOptBool pH) pM)

private theorem liftWorkAction_snd {k : ℕ}
    (f : Fin k → Option (Option Bool) × SignType) (h : Option (Option Bool) × SignType)
    (i : Fin (k + 1)) :
    (liftWorkAction f h i).2 = Fin.lastCases h.2 (fun j => (f j).2) i := by
  induction i using Fin.lastCases <;> simp [liftWorkAction]

private theorem fin_lastCases_const {k : ℕ} {α : Type*} (a : α) (i : Fin (k + 1)) :
    Fin.lastCases (motive := fun _ => α) a (fun _ => a) i = a := by
  induction i using Fin.lastCases <;> simp

private theorem liftWorkAction_noop_getD {k : ℕ}
    (dW : Fin k → SignType) (dH : SignType) (x : Fin (k + 1) → Option Bool) :
    (fun i => (liftWorkAction (fun j => (none, dW j)) (none, dH) i).1.getD (x i)) = x :=
  funext fun i => by induction i using Fin.lastCases <;> simp [liftWorkAction]

private theorem fin_lastCases_self {k : ℕ} {α : Type*} (x : Fin (k + 1) → α) :
    Fin.lastCases (x (Fin.last k)) (fun j : Fin k => x j.castSucc) = x :=
  funext fun i => by induction i using Fin.lastCases <;> simp

private theorem bennett73TM_moves_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (q : Bennett73StateImpl k State) (inp : Option Bool) (w : Fin (k + 1) → Option Bool) :
    let a := (bennett73TMImpl M emptyAns).tr q inp w
    (a.inputTape, fun i => (a.workTapes i).2) = b73TargetMoves M emptyAns a.state := by
  classical
  simp only [show (bennett73TMImpl M emptyAns).tr q inp w = bennett73Tr M emptyAns q inp w from
    tr_ofTr _ _ _ _ _]
  cases q with
  | boot | bootMove | swapCell _ _ _ _ | finishErase _ =>
    simp only [bennett73Tr, histOnlyAction, b73TargetMoves, liftWorkAction_snd, fin_lastCases_const]
  | finishHalt _ => simp only [bennett73Tr, b73TargetMoves]
  | fwd _ _ =>
    dsimp only [bennett73Tr]
    split_ifs <;>
      simp only [moveOnlyAction, writeOnlyAction, b73TargetMoves, liftWorkAction_snd,
        fin_lastCases_const]
  | fwdMove r _ =>
    dsimp only [bennett73Tr]
    have hcons := cons_fullBitsHead_tail (histWidth_pos k State) ⟨encodeHist r, length_encodeHist r⟩
    have hlen :=
      fullBitsTail_length_succ (histWidth_pos k State) ⟨encodeHist r, length_encodeHist r⟩
    simp only [moveOnlyAction, b73TargetMoves, hlen, lt_irrefl, ↓reduceIte, hcons,
      decodeHist?_encodeHist, liftWorkAction_snd]
  | afterSwap _ _ rest outMode =>
    rcases rest with ⟨restL, hrest⟩
    dsimp only [bennett73Tr]
    cases outMode with
    | none =>
      cases restL with
      | nil => simp only [histOnlyAction, b73TargetMoves, liftWorkAction_snd]
      | cons _ tl =>
        have hlt : tl.length + 1 < histWidth k State := by simpa only [List.length_cons] using hrest
        simp only [histOnlyAction, b73TargetMoves, hlt, ↓reduceIte, liftWorkAction_snd]
    | some _ =>
      split_ifs <;>
        simp only [histOnlyAction, b73TargetMoves, liftWorkAction_snd, fin_lastCases_const]
  | decodePop _ _ bits =>
    dsimp only [bennett73Tr]
    have hcons := cons_fullBitsHead_tail (histWidth_pos k State) bits
    have hlen := fullBitsTail_length_succ (histWidth_pos k State) bits
    rcases hdec : decodeHist? bits.val with _ | r
    · simp only [hdec, moveOnlyAction, b73TargetMoves, hlen, lt_irrefl, ↓reduceIte, hcons,
        liftWorkAction_snd, fin_lastCases_const]
    · dsimp only
      split_ifs with hq <;>
        simp only [moveOnlyAction, b73TargetMoves, hlen, lt_irrefl, ↓reduceIte, hcons, hdec, hq,
          liftWorkAction_snd, fin_lastCases_const]
  | rev _ _ =>
    dsimp only [bennett73Tr]
    split_ifs <;> simp only [histOnlyAction, b73TargetMoves, liftWorkAction_snd]
  | revWrite _ _ =>
    dsimp only [bennett73Tr]
    split_ifs <;>
      simp only [writeOnlyAction, b73TargetMoves, liftWorkAction_snd, fin_lastCases_const]

private theorem bennett73TM_pre_eq_afterSwap {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (v : Bool) (q : NonInitBd State)
    (rest : StrictBits (histWidth k State)) (outMode : Option Bool) (inp : Option Bool)
    (w : Fin (k + 1) → Option Bool) :
    let a := bennett73Tr M emptyAns (.afterSwap v q rest outMode) inp w
    b73TargetPre M emptyAns a.state a.output inp (fun i => (a.workTapes i).1.getD (w i)) =
      (.afterSwap v q rest outMode, w) := by
  classical
  rcases rest with ⟨restL, hrest⟩
  dsimp only [bennett73Tr]
  cases outMode with
  | none =>
    cases restL with
    | nil =>
      simp only [histOnlyAction, b73TargetPre, q.property, ↓reduceDIte, Prod.mk.injEq, true_and]
      exact liftWorkAction_noop_getD _ _ w
    | cons b tl =>
      have hlt : tl.length + 1 < histWidth k State := by simpa only [List.length_cons] using hrest
      simp only [histOnlyAction, b73TargetPre, hlt, ↓reduceDIte, Prod.mk.injEq, true_and]
      exact liftWorkAction_noop_getD _ _ w
  | some b =>
    split_ifs <;>
      (simp only [histOnlyAction, b73TargetPre, fullBitsTail, fullBitsHead, List.tail_cons,
         List.head_cons, Prod.mk.injEq, true_and]
       exact liftWorkAction_noop_getD _ _ w)

private theorem bennett73TM_pre_eq_decodePop {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (v : Bool) (q : NonInitBd State)
    (bits : FullBits (histWidth k State)) (inp : Option Bool) (w : Fin (k + 1) → Option Bool) :
    let a := bennett73Tr M emptyAns (.decodePop v q bits) inp w
    b73TargetPre M emptyAns a.state a.output inp (fun i => (a.workTapes i).1.getD (w i)) =
      (.decodePop v q bits, w) := by
  classical
  dsimp only [bennett73Tr]
  have hcons := cons_fullBitsHead_tail (histWidth_pos k State) bits
  have hlen := fullBitsTail_length_succ (histWidth_pos k State) bits
  rcases hdec : decodeHist? bits.val with _ | r
  · simp only [hdec, moveOnlyAction, b73TargetPre, hlen, lt_irrefl, ↓reduceDIte, hcons,
      Prod.mk.injEq, true_and]
    exact liftWorkAction_noop_getD _ _ w
  · dsimp only
    split_ifs with hq
    · subst hq
      simp only [moveOnlyAction, b73TargetPre, Prod.mk.injEq]
      exact ⟨congrArg _ (Subtype.ext (decodeHist?_eq_some_iff.mp hdec)),
        liftWorkAction_noop_getD _ _ w⟩
    · simp only [moveOnlyAction, b73TargetPre, hlen, lt_irrefl, ↓reduceDIte, hcons, hdec, hq,
        ↓reduceIte, Prod.mk.injEq, true_and]
      exact liftWorkAction_noop_getD _ _ w

private theorem bennett73TM_pre_eq_revWrite {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (r : HistRecord k State) (v : Bool)
    (inp : Option Bool) (w : Fin (k + 1) → Option Bool) :
    let a := bennett73Tr M emptyAns (.revWrite r v) inp w
    b73TargetPre M emptyAns a.state a.output inp (fun i => (a.workTapes i).1.getD (w i)) =
      (.revWrite r v, w) := by
  classical
  dsimp only [bennett73Tr]
  split_ifs with hm
  · obtain ⟨hinp, hpw⟩ := hm
    have hne : ¬ ∃ ans, r.1.val = .emitHalt ans := fun ⟨ans, h⟩ => r.1.property ans h
    have hr_eq : (⟨r.1.val, fun ans h => hne ⟨ans, h⟩⟩, inp,
        fun i : Fin k => (liftWorkAction (fun j => (some (r.2.2 j), (0 : SignType))) (none, 0)
          i.castSucc).1.getD (w i.castSucc)) = r := by
      rcases r with ⟨⟨rq, hlive⟩, rinp, rwM⟩
      simp only [liftWorkAction_castSucc, Option.getD_some] at hinp ⊢
      subst hinp; rfl
    simp only [writeOnlyAction, b73TargetPre, hne, ↓reduceDIte, hr_eq, Prod.mk.injEq, true_and]
    funext i
    induction i using Fin.lastCases with
    | last => simp [liftWorkAction_last]
    | cast j => simp [hpw j]
  · have hnot : ¬ (inp = r.2.1 ∧ ∀ i : Fin k,
        (liftWorkAction (fun _ : Fin k => (none, (0 : SignType))) (none, 0) i.castSucc).1.getD
          (w i.castSucc) = postWork M emptyAns r i) := by
      simpa only [liftWorkAction_castSucc, Option.getD_none] using hm
    simp only [writeOnlyAction, b73TargetPre, hnot, ↓reduceIte, Prod.mk.injEq, true_and]
    exact liftWorkAction_noop_getD _ _ w

private theorem bennett73TM_pre_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (q : Bennett73StateImpl k State) (inp : Option Bool) (w : Fin (k + 1) → Option Bool) :
    let a := (bennett73TMImpl M emptyAns).tr q inp w
    b73TargetPre M emptyAns a.state a.output inp (fun i => (a.workTapes i).1.getD (w i)) =
      (q, w) := by
  classical
  simp only [show (bennett73TMImpl M emptyAns).tr q inp w = bennett73Tr M emptyAns q inp w from
    tr_ofTr _ _ _ _ _]
  cases q with
  | boot | swapCell _ _ _ _ | finishErase _ =>
    simp only [bennett73Tr, histOnlyAction, b73TargetPre, liftWorkAction_last,
      liftWorkAction_castSucc, Option.getD_some, Option.getD_none, cycleOptBoolInv_cycleOptBool,
      cycleOptBool_cycleOptBoolInv, Prod.mk.injEq, true_and]
    exact fin_lastCases_self w
  | bootMove =>
    simp only [bennett73Tr, histOnlyAction, b73TargetPre, ↓reduceDIte, Prod.mk.injEq, true_and]
    exact liftWorkAction_noop_getD _ _ w
  | fwd q v =>
    dsimp only [bennett73Tr]
    split_ifs with hemit
    · obtain ⟨ans, rfl⟩ := hemit
      have hex : ∃ ans₁,
          (BdStateImpl.emitHalt ans : BdStateImpl State) = BdStateImpl.emitHalt ans₁ := ⟨ans, rfl⟩
      simp only [moveOnlyAction, b73TargetPre, hex, ↓reduceDIte,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Prod.mk.injEq, true_and]
      exact liftWorkAction_noop_getD _ _ w
    · have hmatch : inp = inp ∧ ∀ i : Fin k,
          (((normalizeBoundaryTMImpl M emptyAns).tr q inp
            (fun j => w j.castSucc)).workTapes i).1.getD (w i.castSucc) =
          postWork M emptyAns (⟨q, fun ans h => hemit ⟨ans, h⟩⟩, inp, fun j => w j.castSucc) i :=
        ⟨rfl, fun _ => rfl⟩
      simp only [writeOnlyAction, b73TargetPre, liftWorkAction_castSucc, liftWorkAction_last,
        Option.getD_none, hmatch, implies_true, ↓reduceIte, Prod.mk.injEq, true_and]
      exact fin_lastCases_self w
  | fwdMove r v =>
    dsimp only [bennett73Tr]
    have hcons := cons_fullBitsHead_tail (histWidth_pos k State) ⟨encodeHist r, length_encodeHist r⟩
    have hlen :=
      fullBitsTail_length_succ (histWidth_pos k State) ⟨encodeHist r, length_encodeHist r⟩
    simp only [moveOnlyAction, b73TargetPre, hlen, lt_irrefl, ↓reduceDIte, hcons,
      decodeHist?_encodeHist, ↓reduceIte, Prod.mk.injEq, true_and]
    exact liftWorkAction_noop_getD _ _ w
  | afterSwap v q rest outMode =>
    exact bennett73TM_pre_eq_afterSwap M emptyAns v q rest outMode inp w
  | decodePop v q bits =>
    exact bennett73TM_pre_eq_decodePop M emptyAns v q bits inp w
  | rev q v =>
    dsimp only [bennett73Tr]
    split_ifs with hq
    · subst hq
      simp only [histOnlyAction, b73TargetPre, Prod.mk.injEq, true_and]
      exact liftWorkAction_noop_getD _ _ w
    · simp only [histOnlyAction, b73TargetPre, Prod.mk.injEq, true_and]
      exact liftWorkAction_noop_getD _ _ w
  | revWrite r v => exact bennett73TM_pre_eq_revWrite M emptyAns r v inp w
  | finishHalt v => simp only [bennett73Tr, b73TargetPre, Option.getD_none]; rfl

/-- `bennett73TM` satisfies global local transition injectivity (needs only `NoInputClamp` along
runs to yield `IsReversible`). -/
private theorem bennett73TM_isReversible_of_noClamp {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (hclamp : ∀ (input : List Bool) (t : ℕ),
      (bennett73TMImpl M emptyAns).NoInputClamp
        ((bennett73TMImpl M emptyAns).runFrom ((bennett73TMImpl M emptyAns).initCfg input) t)) :
    (bennett73TMImpl M emptyAns).IsReversible :=
  IsReversible.of_local_witness hclamp
    (fun q₁ q₂ inp₁ inp₂ w₁ w₂ hst => by
      have h₁ := bennett73TM_tr_halt_and_out_iff_impl M emptyAns q₁ inp₁ w₁
      have h₂ := bennett73TM_tr_halt_and_out_iff_impl M emptyAns q₂ inp₂ w₂
      rw [Bool.eq_iff_iff, h₁.2, h₂.2, ← h₁.1, ← h₂.1, hst])
    (b73TargetMoves M emptyAns) (bennett73TM_moves_eq M emptyAns)
    (b73TargetPre M emptyAns) (bennett73TM_pre_eq M emptyAns)

/-- History tape contents storing `some true` at cell `0` followed by the concatenated bit records
`recs.reverse.flatMap encodeHist` at cells `1, 2, ...`, and `none` elsewhere. -/
private noncomputable def b73HistTape {k : ℕ} {State : Type} [Fintype State]
    (recs : List (HistRecord k State)) (z : ℤ) : Option Bool :=
  if z = 0 then some true
  else if 0 < z then (recs.reverse.flatMap encodeHist)[(z - 1).toNat]?
  else none

private def b73Cfg {k : ℕ} {State : Type} [Fintype State] {input : List Bool}
    (st : Option (Bennett73StateImpl k State)) (c : Cfg k Bool (BdStateImpl State) input)
    (hTape : ℤ → Option Bool) (hPos : ℤ) (out : List Bool) :
    Cfg (k + 1) Bool (Bennett73StateImpl k State) input where
  state := st
  inputPos := c.inputPos
  workTapes := Fin.lastCases hTape c.workTapes
  workTapePos := Fin.lastCases hPos c.workTapePos
  output := out

private theorem apply_liftWorkAction_b73Cfg {k : ℕ} {State : Type} [Fintype State]
    {input : List Bool} (dIn : SignType) (w : Fin k → Option (Option Bool))
    (dW : Fin k → SignType) (hWrite : Option (Option Bool)) (dHist : SignType)
    (next st : Option (Bennett73StateImpl k State)) (c : Cfg k Bool (BdStateImpl State) input)
    (hTape : ℤ → Option Bool) (hPos : ℤ) (out : List Bool) :
    (Action.mk dIn (liftWorkAction (fun i => (w i, dW i)) (hWrite, dHist)) none next).apply
        (b73Cfg st c hTape hPos out) =
      b73Cfg next
        (Cfg.mk c.state (moveInputPos c.inputPos dIn)
          (fun i z =>
            if z = c.workTapePos i then (w i).getD (c.workTapes i z) else c.workTapes i z)
          (fun i => c.workTapePos i + (dW i : ℤ)) c.output)
        (match hWrite with | none => hTape | some sym => Function.update hTape hPos sym)
        (hPos + (dHist : ℤ)) out := by
  apply Cfg.ext
  · rfl
  · simp [Action.apply_inputPos, b73Cfg]
  · funext i z; rw [Action.apply_workTapes_eq_ite]
    induction i using Fin.lastCases with
    | last => cases hWrite <;> simp [liftWorkAction_last, b73Cfg, Function.update]
    | cast j => simp [liftWorkAction_castSucc, b73Cfg]
  · funext i; induction i using Fin.lastCases with
    | last => simp [Action.apply_workTapePos, liftWorkAction_last, b73Cfg]
    | cast j => simp [Action.apply_workTapePos, liftWorkAction_castSucc, b73Cfg]
  · simp [Action.apply_output, b73Cfg]

private theorem apply_histOnlyAction_b73Cfg {k : ℕ} {State : Type} [Fintype State]
    {input : List Bool} (hWrite : Option (Option Bool)) (dHist : SignType)
    (next st : Option (Bennett73StateImpl k State)) (c : Cfg k Bool (BdStateImpl State) input)
    (hTape : ℤ → Option Bool) (hPos : ℤ) (out : List Bool) :
    (histOnlyAction (k := k) hWrite dHist next).apply (b73Cfg st c hTape hPos out) =
      b73Cfg next c
        (match hWrite with | none => hTape | some sym => Function.update hTape hPos sym)
        (hPos + (dHist : ℤ)) out := by
  simpa [histOnlyAction, b73Cfg] using
    apply_liftWorkAction_b73Cfg 0 (fun _ => none) (fun _ => 0) hWrite dHist next st c hTape hPos out

private theorem apply_moveOnlyAction_b73Cfg {k : ℕ} {State : Type} [Fintype State]
    {input : List Bool} (dIn : SignType) (dW : Fin k → SignType) (dHist : SignType)
    (next st : Option (Bennett73StateImpl k State)) (c : Cfg k Bool (BdStateImpl State) input)
    (hTape : ℤ → Option Bool) (hPos : ℤ) (out : List Bool) :
    (moveOnlyAction (k := k) dIn dW dHist next).apply (b73Cfg st c hTape hPos out) =
      b73Cfg next
        (Cfg.mk c.state (moveInputPos c.inputPos dIn) c.workTapes
          (fun i => c.workTapePos i + (dW i : ℤ)) c.output)
        hTape (hPos + (dHist : ℤ)) out := by
  simpa [moveOnlyAction, b73Cfg] using
    apply_liftWorkAction_b73Cfg dIn (fun _ => none) dW none dHist next st c hTape hPos out

private theorem apply_writeOnlyAction_b73Cfg {k : ℕ} {State : Type} [Fintype State]
    {input : List Bool} (w : Fin k → Option (Option Bool))
    (next st : Option (Bennett73StateImpl k State)) (c : Cfg k Bool (BdStateImpl State) input)
    (hTape : ℤ → Option Bool) (hPos : ℤ) (out : List Bool) :
    (writeOnlyAction (k := k) w next).apply (b73Cfg st c hTape hPos out) =
      b73Cfg next
        (Cfg.mk c.state c.inputPos
          (fun i z =>
            if z = c.workTapePos i then (w i).getD (c.workTapes i z) else c.workTapes i z)
          c.workTapePos c.output)
        hTape hPos out := by
  simpa [writeOnlyAction, b73Cfg] using
    apply_liftWorkAction_b73Cfg 0 w (fun _ => 0) none 0 next st c hTape hPos out

private theorem b73_tr {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (st : Bennett73StateImpl k State) (inp : Option Bool) (w : Fin (k + 1) → Option Bool) :
    (bennett73TMImpl M emptyAns).tr st inp w = bennett73Tr M emptyAns st inp w :=
  tr_ofTr _ _ _ _ _

private theorem b73_step_swapCell {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (v : Bool) (q' : NonInitBd State) (rest : StrictBits (histWidth k State))
    (mode : Option Bool) (c : Cfg k Bool (BdStateImpl State) input)
    (hTape : ℤ → Option Bool) (hPos : ℤ) (out : List Bool) :
    (bennett73TMImpl M emptyAns).step (b73Cfg (some (.swapCell v q' rest mode)) c hTape hPos out) =
      b73Cfg (some (.afterSwap v q' rest (hTape hPos))) c
        (Function.update hTape hPos mode) hPos out := by
  rw [step_of_state (q := .swapCell v q' rest mode) rfl, bennett73TMImpl, tr_ofTr]
  have hwH : (b73Cfg (some (.swapCell v q' rest mode)) c hTape hPos out).workTapeSymbols
      (Fin.last k) = hTape hPos := by
    simp [Cfg.workTapeSymbols, b73Cfg]
  simp only [bennett73Tr, hwH, apply_histOnlyAction_b73Cfg, SignType.coe_zero, add_zero]

private theorem noInputClamp_of_zero_move {k : ℕ} {Symbol State : Type*}
    {tm : MultiTapeTM k Symbol State} {input : List Symbol} {c : Cfg k Symbol State input}
    {q : State} (hq : c.state = some q)
    (hd : (tm.tr q c.inputSymbol c.workTapeSymbols).inputTape = 0) :
    tm.NoInputClamp c := by
  simp only [NoInputClamp, hq, hd]
  exact ⟨fun _ => by decide, fun _ => by decide⟩

private theorem b73_swapCell_two_steps_inv {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (v : Bool) (q' : NonInitBd State) (rest : StrictBits (histWidth k State))
    (mode : Option Bool) (c : Cfg k Bool (BdStateImpl State) input)
    (hTape : ℤ → Option Bool) (hPos lo hi : ℤ) (hlo : lo ≤ hPos) (hhi : hPos ≤ hi)
    {s : ℕ} (hs : s < 2) :
    let B := bennett73TMImpl M emptyAns
    let cfg := B.runFrom (b73Cfg (some (.swapCell v q' rest mode)) c hTape hPos []) s
    B.NoInputClamp cfg ∧ (∀ i : Fin k, cfg.workTapePos i.castSucc = c.workTapePos i) ∧
      lo ≤ cfg.workTapePos (Fin.last k) ∧ cfg.workTapePos (Fin.last k) ≤ hi := by
  let B := bennett73TMImpl M emptyAns
  rcases s with _ | _ | s
  · exact ⟨noInputClamp_of_zero_move (q := .swapCell v q' rest mode) rfl (by rw [b73_tr]; rfl),
      fun i => by simp [runFrom, b73Cfg], by simpa [runFrom, b73Cfg] using hlo,
      by simpa [runFrom, b73Cfg] using hhi⟩
  · have hrun1 : B.runFrom (b73Cfg (some (.swapCell v q' rest mode)) c hTape hPos []) 1 =
        b73Cfg (some (.afterSwap v q' rest (hTape hPos))) c
          (Function.update hTape hPos mode) hPos [] := by
      rw [runFrom, Function.iterate_one]
      exact b73_step_swapCell M emptyAns v q' rest mode c hTape hPos []
    dsimp only; rw [hrun1]
    have hd0 : ∀ inp w, (B.tr (.afterSwap v q' rest (hTape hPos)) inp w).inputTape = 0 := by
      intro inp w; rw [b73_tr]; dsimp only [bennett73Tr]
      cases hTape hPos with
      | none => rcases rest with ⟨restL, _⟩; cases restL <;> rfl
      | some _ => split_ifs <;> rfl
    exact ⟨noInputClamp_of_zero_move (q := .afterSwap v q' rest (hTape hPos)) rfl (hd0 _ _),
      fun i => by simp [b73Cfg], by simpa [b73Cfg] using hlo, by simpa [b73Cfg] using hhi⟩
  · omega

private theorem noInputClamp_rev_move {n : ℕ} {p : Fin (n + 2)} {d : SignType}
    (h : (p.val = 0 → d ≠ .neg) ∧ (p.val = n + 1 → d ≠ .pos)) :
    ((moveInputPos p d).val = 0 → -d ≠ .neg) ∧
      ((moveInputPos p d).val = n + 1 → -d ≠ .pos) := by
  have hv := val_moveInputPos_eq p d
  have hp := p.isLt
  cases d with
  | zero => exact ⟨fun _ => by decide, fun _ => by decide⟩
  | neg =>
    have hne0 : p.val ≠ 0 := fun h0 => h.1 h0 rfl
    simp only [SignType.cast] at hv
    exact ⟨fun _ => by decide, fun hn => by omega⟩
  | pos =>
    have hne1 : p.val ≠ n + 1 := fun h1 => h.2 h1 rfl
    simp only [SignType.cast] at hv
    exact ⟨fun h0 => by omega, fun _ => by decide⟩

private theorem moveInputPos_neg_moveInputPos {n : ℕ} {p : Fin (n + 2)} {d : SignType}
    (h : (p.val = 0 → d ≠ .neg) ∧ (p.val = n + 1 → d ≠ .pos)) :
    moveInputPos (moveInputPos p d) (-d) = p := by
  have hv1 := val_moveInputPos_eq p d
  have hv2 := val_moveInputPos_eq (moveInputPos p d) (-d)
  have hp := p.isLt
  apply Fin.ext
  cases d with
  | zero => simp
  | neg =>
    have hne0 : p.val ≠ 0 := fun h0 => h.1 h0 rfl
    have hneg : (-SignType.neg : SignType) = .pos := rfl
    rw [hneg] at hv2 ⊢
    simp only [SignType.cast] at hv1 hv2
    omega
  | pos =>
    have hne1 : p.val ≠ n + 1 := fun h1 => h.2 h1 rfl
    have hpos : (-SignType.pos : SignType) = .neg := rfl
    rw [hpos] at hv2 ⊢
    simp only [SignType.cast] at hv1 hv2
    omega

private theorem b73_push_bits_tape_cons (hTape : ℤ → Option Bool) (base : ℤ) (b b' : Bool)
    (tl : List Bool) :
    (fun z =>
        if ∃ j : ℕ, j ≤ tl.length ∧ z = base + 1 + j then (b' :: tl)[(z - (base + 1)).toNat]?
        else Function.update hTape base (some b) z) =
      (fun z =>
        if ∃ j : ℕ, j ≤ (b' :: tl).length ∧ z = base + j then (b :: b' :: tl)[(z - base).toNat]?
        else hTape z) := by
  funext z
  by_cases hz : z = base
  · rw [hz]
    have hno : ¬ ∃ j : ℕ, j ≤ tl.length ∧ base = base + 1 + j := by rintro ⟨j, _, heq⟩; omega
    have hyes : ∃ j : ℕ, j ≤ (b' :: tl).length ∧ base = base + j := ⟨0, Nat.zero_le _, by simp⟩
    rw [ite_eq_right hno, ite_eq_left hyes]; simp
  · by_cases hex : ∃ j : ℕ, j ≤ tl.length ∧ z = base + 1 + j
    · obtain ⟨j, hj, rfl⟩ := hex
      have hex1 : ∃ j' : ℕ, j' ≤ tl.length ∧ base + 1 + (j : ℤ) = base + 1 + j' := ⟨j, hj, rfl⟩
      have hex2 : ∃ j' : ℕ, j' ≤ (b' :: tl).length ∧ base + 1 + (j : ℤ) = base + j' :=
        ⟨j + 1, by simp only [List.length_cons]; omega, by push_cast; ring⟩
      rw [ite_eq_left hex1, ite_eq_left hex2,
        show (base + 1 + (j : ℤ) - (base + 1)).toNat = j by omega,
        show (base + 1 + (j : ℤ) - base).toNat = j + 1 by omega]; rfl
    · have hex2 : ¬ ∃ j' : ℕ, j' ≤ (b' :: tl).length ∧ z = base + j' := by
        rintro ⟨j', hj', rfl⟩
        rcases j' with _ | j'
        · exact hz (by simp)
        · exact hex ⟨j', by simp only [List.length_cons] at hj'; omega, by push_cast; ring⟩
      rw [ite_eq_right hex, ite_eq_right hex2]; simp [hz]

private theorem b73_push_bits_nil {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) (q' : NonInitBd State) (v : Bool)
    (hrest : ([] : List Bool).length < histWidth k State) (hTape : ℤ → Option Bool) (base : ℤ)
    (b : Bool) (hblank : ∀ j : ℕ, j ≤ ([] : List Bool).length → hTape (base + j) = none) :
    let B := bennett73TMImpl M emptyAns
    let start := b73Cfg (some (.swapCell v q' ⟨[], hrest⟩ (some b))) c hTape base []
    let hTape' : ℤ → Option Bool := fun z =>
      if ∃ j : ℕ, j ≤ ([] : List Bool).length ∧ z = base + j then [b][(z - base).toNat]?
      else hTape z
    B.runFrom start 2 = b73Cfg (some (.fwd q'.val v)) c hTape' (base + 1) [] ∧
      ∀ s < 2, B.NoInputClamp (B.runFrom start s) ∧
        (∀ i : Fin k, (B.runFrom start s).workTapePos i.castSucc = c.workTapePos i) ∧
        base ≤ (B.runFrom start s).workTapePos (Fin.last k) ∧
        (B.runFrom start s).workTapePos (Fin.last k) ≤ base + (([] : List Bool).length + 1) := by
  let B := bennett73TMImpl M emptyAns
  have h0 : hTape base = none := by simpa using hblank 0 (by omega)
  let rest : StrictBits (histWidth k State) := ⟨[], hrest⟩
  let start := b73Cfg (some (.swapCell v q' rest (some b))) c hTape base []
  have hst1 : B.step start =
      b73Cfg (some (.afterSwap v q' rest none)) c
        (Function.update hTape base (some b)) base [] := by
    simpa only [h0] using b73_step_swapCell M emptyAns v q' rest (some b) c hTape base []
  have hst2 : B.step (B.step start) =
      b73Cfg (some (.fwd q'.val v)) c (Function.update hTape base (some b)) (base + 1) [] := by
    rw [hst1, step_of_state (q := .afterSwap v q' rest none) rfl, b73_tr]
    simp only [bennett73Tr, rest, apply_histOnlyAction_b73Cfg, SignType.coe_one]
  have htape_eq : Function.update hTape base (some b) = fun z =>
      if ∃ j : ℕ, j ≤ ([] : List Bool).length ∧ z = base + j then [b][(z - base).toNat]?
      else hTape z := by
    funext z; by_cases hz : z = base
    · subst hz; simp [Function.update]
    · simp [Function.update, hz]
  refine ⟨?_, fun s hs => b73_swapCell_two_steps_inv M emptyAns v q' rest (some b) c hTape base base
      (base + (([] : List Bool).length + 1)) le_rfl (by omega) hs⟩
  change B.runFrom start 2 = _
  rw [runFrom_succ_left, runFrom_succ_left, runFrom, Function.iterate_zero_apply, hst2, htape_eq]

private theorem b73_push_bits {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) (q' : NonInitBd State) (v : Bool) :
    ∀ (restL : List Bool) (hrest : restL.length < histWidth k State)
      (hTape : ℤ → Option Bool) (base : ℤ) (b : Bool),
      (∀ j : ℕ, j ≤ restL.length → hTape (base + j) = none) →
      let start := b73Cfg (some (.swapCell v q' ⟨restL, hrest⟩ (some b))) c hTape base []
      let hTape' : ℤ → Option Bool := fun z =>
        if ∃ j : ℕ, j ≤ restL.length ∧ z = base + j then (b :: restL)[(z - base).toNat]?
        else hTape z
      (bennett73TMImpl M emptyAns).runFrom start (2 * (restL.length + 1)) =
        b73Cfg (some (.fwd q'.val v)) c hTape' (base + (restL.length + 1)) [] ∧
      ∀ s < 2 * (restL.length + 1),
        (bennett73TMImpl M emptyAns).NoInputClamp ((bennett73TMImpl M emptyAns).runFrom start s) ∧
        (∀ i : Fin k, ((bennett73TMImpl M emptyAns).runFrom start s).workTapePos i.castSucc =
          c.workTapePos i) ∧
        base ≤ ((bennett73TMImpl M emptyAns).runFrom start s).workTapePos (Fin.last k) ∧
        ((bennett73TMImpl M emptyAns).runFrom start s).workTapePos (Fin.last k) ≤
          base + (restL.length + 1) := by
  let B := bennett73TMImpl M emptyAns
  intro restL
  induction restL with
  | nil =>
    intro hrest hTape base b hblank
    simpa only [List.length_nil, Nat.zero_add, Nat.mul_one, Int.natCast_zero, zero_add] using
      b73_push_bits_nil M emptyAns c q' v hrest hTape base b hblank
  | cons b' tl ih =>
    intro hrest hTape base b hblank
    have htl_lt : tl.length < histWidth k State := by simp only [List.length_cons] at hrest; omega
    let rest : StrictBits (histWidth k State) := ⟨b' :: tl, hrest⟩
    let rest' : StrictBits (histWidth k State) := ⟨tl, htl_lt⟩
    have h0 : hTape base = none := by simpa using hblank 0 (Nat.zero_le _)
    let start := b73Cfg (some (.swapCell v q' rest (some b))) c hTape base []
    let hTape1 := Function.update hTape base (some b)
    have hst1 : B.step start = b73Cfg (some (.afterSwap v q' rest none)) c hTape1 base [] := by
      simpa only [h0] using b73_step_swapCell M emptyAns v q' rest (some b) c hTape base []
    have hst2 : B.step (B.step start) =
        b73Cfg (some (.swapCell v q' rest' (some b'))) c hTape1 (base + 1) [] := by
      rw [hst1, step_of_state (q := .afterSwap v q' rest none) rfl, b73_tr]
      simp only [bennett73Tr, rest, rest', apply_histOnlyAction_b73Cfg, SignType.coe_one]
    have hblank' : ∀ j : ℕ, j ≤ tl.length → hTape1 (base + 1 + j) = none := fun j hj => by
      rw [show hTape1 (base + 1 + (j : ℤ)) = hTape (base + 1 + (j : ℤ)) from
        Function.update_of_ne (by omega) _ _,
        show base + 1 + (j : ℤ) = base + ((j + 1 : ℕ) : ℤ) by push_cast; ring]
      exact hblank (j + 1) (by simp only [List.length_cons]; omega)
    obtain ⟨hrec_end, hrec_steps⟩ := ih htl_lt hTape1 (base + 1) b' hblank'
    refine ⟨?_, fun s hs => ?_⟩
    · change B.runFrom start (2 * ((b' :: tl).length + 1)) = _
      rw [show 2 * ((b' :: tl).length + 1) = 2 * (tl.length + 1) + 2 by
        simp only [List.length_cons]; omega, runFrom_succ_left, runFrom_succ_left, hst2, hrec_end,
        b73_push_bits_tape_cons hTape base b b' tl]
      congr 1; simp only [List.length_cons]; push_cast; ring
    · by_cases hs2 : s < 2
      · exact b73_swapCell_two_steps_inv M emptyAns v q' rest (some b) c hTape base base
          (base + ((b' :: tl).length + 1)) le_rfl (by omega) hs2
      · change B.NoInputClamp (B.runFrom start s) ∧
          (∀ i : Fin k, (B.runFrom start s).workTapePos i.castSucc = c.workTapePos i) ∧
          base ≤ (B.runFrom start s).workTapePos (Fin.last k) ∧
          (B.runFrom start s).workTapePos (Fin.last k) ≤ base + ((b' :: tl).length + 1)
        rw [show s = (s - 2) + 2 by omega, runFrom_succ_left, runFrom_succ_left, hst2]
        obtain ⟨hnc, hwk, hlo, hhi⟩ := hrec_steps (s - 2)
          (by simp only [List.length_cons] at hs ⊢; omega)
        dsimp only [rest'] at hnc hwk hlo hhi ⊢
        refine ⟨hnc, hwk, by omega, ?_⟩
        simp only [List.length_cons] at hhi ⊢; push_cast at hhi ⊢; omega

private theorem b73_pop_bits_tape_one (hTape : ℤ → Option Bool) (base : ℤ) :
    Function.update hTape base none =
      fun z => if ∃ j : ℕ, j < 1 ∧ z = base + j then none else hTape z := by
  funext z; by_cases hz : z = base
  · rw [hz, ite_eq_left (⟨0, Nat.one_pos, by simp⟩ : ∃ j : ℕ, j < 1 ∧ base = base + j)]
    simp
  · have hno : ¬ ∃ j : ℕ, j < 1 ∧ z = base + j := by
      rintro ⟨j, hj, rfl⟩
      obtain rfl : j = 0 := by omega
      exact hz (by simp)
    rw [ite_eq_right hno]; exact Function.update_of_ne hz _ _

private theorem b73_pop_bits_tape_succ (hTape : ℤ → Option Bool) (base : ℤ) (m' : ℕ) :
    (fun z => if ∃ j : ℕ, j < m' + 1 ∧ z = base + j then none
        else Function.update hTape (base + ((m' + 1 : ℕ) : ℤ)) none z) =
      (fun z => if ∃ j : ℕ, j < m' + 2 ∧ z = base + j then none else hTape z) := by
  funext z
  by_cases hz : z = base + ((m' + 1 : ℕ) : ℤ)
  · subst hz
    rw [ite_eq_left (⟨m' + 1, by omega, rfl⟩ : ∃ j : ℕ, j < m' + 2 ∧ _ = base + j)]
    split_ifs <;> simp
  · have hiff : (∃ j : ℕ, j < m' + 1 ∧ z = base + j) ↔ (∃ j : ℕ, j < m' + 2 ∧ z = base + j) := by
      refine ⟨fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩, ?_⟩
      rintro ⟨j, hj, h⟩
      by_cases hje : j = m' + 1
      · exact absurd (hje ▸ h) hz
      · exact ⟨j, by omega, h⟩
    by_cases hex : ∃ j : ℕ, j < m' + 1 ∧ z = base + j
    · rw [ite_eq_left hex, ite_eq_left (hiff.mp hex)]
    · rw [ite_eq_right hex, ite_eq_right (mt hiff.mpr hex)]
      exact Function.update_of_ne hz _ _

private theorem b73_pop_bits_one {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) (q' : NonInitBd State) (v : Bool)
    (base : ℤ) (bs : FullBits (histWidth k State)) (hTape : ℤ → Option Bool)
    (acc : StrictBits (histWidth k State)) (hsum : acc.val.length + 1 = histWidth k State)
    (hmem : ∀ j : ℕ, j < 1 → hTape (base + j) = bs.val[j]?)
    (hacc : ∀ j : ℕ, 1 ≤ j → j < histWidth k State → acc.val[j - 1]? = bs.val[j]?) :
    let B := bennett73TMImpl M emptyAns
    let start := b73Cfg (some (.swapCell v q' acc none)) c hTape (base + (0 : ℕ)) []
    let hTape' : ℤ → Option Bool := fun z =>
      if ∃ j : ℕ, j < 1 ∧ z = base + j then none else hTape z
    B.runFrom start 2 = b73Cfg (some (.decodePop v q' bs)) c hTape' base [] ∧
      ∀ s < 2, B.NoInputClamp (B.runFrom start s) ∧
        (∀ i : Fin k, (B.runFrom start s).workTapePos i.castSucc = c.workTapePos i) ∧
        base ≤ (B.runFrom start s).workTapePos (Fin.last k) ∧
        (B.runFrom start s).workTapePos (Fin.last k) ≤ base + (1 : ℕ) := by
  let B := bennett73TMImpl M emptyAns
  have h0_lt : 0 < bs.val.length := by rw [bs.property]; omega
  let b := bs.val[0]'h0_lt
  have hcur : hTape (base + (0 : ℕ)) = some b := by
    simpa [b, List.getElem?_eq_getElem h0_lt] using hmem 0 Nat.one_pos
  let start := b73Cfg (some (.swapCell v q' acc none)) c hTape (base + (0 : ℕ)) []
  let hTape1 := Function.update hTape (base + (0 : ℕ)) none
  have hst1 : B.step start =
      b73Cfg (some (.afterSwap v q' acc (some b))) c hTape1 (base + (0 : ℕ)) [] := by
    simpa only [hcur] using b73_step_swapCell M emptyAns v q' acc none c hTape (base + (0 : ℕ)) []
  have hnotlt : ¬ acc.val.length + 1 < histWidth k State := by omega
  have hbs_eq : (⟨b :: acc.val, by simp only [List.length_cons]; omega⟩ :
      FullBits (histWidth k State)) = bs := by
    refine Subtype.ext (List.ext_getElem (by simp only [List.length_cons, bs.property]; omega)
      fun j hj₁ hj₂ => ?_)
    rcases j with _ | j'
    · rfl
    · have hj'_lt : j' < acc.val.length := by simp only [List.length_cons] at hj₁; omega
      have h := hacc (j' + 1) (by omega) (by rw [← bs.property]; exact hj₂)
      rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hj'_lt, List.getElem?_eq_getElem hj₂] at h
      exact Option.some.inj h
  have hst2 : B.step (B.step start) = b73Cfg (some (.decodePop v q' bs)) c hTape1 base [] := by
    rw [hst1, step_of_state (q := .afterSwap v q' acc (some b)) rfl, b73_tr]
    dsimp only [bennett73Tr]
    rw [dite_eq_right hnotlt, hbs_eq, apply_histOnlyAction_b73Cfg]; simp
  refine ⟨?_, fun s hs => b73_swapCell_two_steps_inv M emptyAns v q' acc none c hTape
      (base + (0 : ℕ)) base (base + (1 : ℕ)) (by omega) (by omega) hs⟩
  change B.runFrom start 2 = _
  rw [runFrom_succ_left, runFrom_succ_left, runFrom, Function.iterate_zero_apply, hst2]
  simpa only [hTape1, Int.natCast_zero, add_zero] using
    congrArg (fun t => b73Cfg (some (.decodePop v q' bs)) c t base [])
      (b73_pop_bits_tape_one hTape base)

private theorem b73_pop_bits_two_steps {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) (q' : NonInitBd State) (v : Bool)
    (base : ℤ) (bs : FullBits (histWidth k State)) (m' : ℕ) (hTape : ℤ → Option Bool)
    (acc : StrictBits (histWidth k State))
    (hm_lt : m' + 1 < bs.val.length) (hltW : acc.val.length + 1 < histWidth k State)
    (hmem : ∀ j : ℕ, j < m' + 2 → hTape (base + j) = bs.val[j]?)
    (hacc : ∀ j : ℕ, m' + 2 ≤ j → j < histWidth k State → acc.val[j - (m' + 2)]? = bs.val[j]?) :
    let B := bennett73TMImpl M emptyAns
    let b := bs.val[m' + 1]'hm_lt
    let start := b73Cfg (some (.swapCell v q' acc none)) c hTape (base + (m' + 1 : ℕ)) []
    let hTape1 := Function.update hTape (base + ((m' + 1 : ℕ) : ℤ)) none
    let acc' : StrictBits (histWidth k State) :=
      ⟨b :: acc.val, by simp only [List.length_cons]; exact hltW⟩
    B.step (B.step start) = b73Cfg (some (.swapCell v q' acc' none)) c hTape1 (base + m') [] ∧
      (∀ j : ℕ, j < m' + 1 → hTape1 (base + j) = bs.val[j]?) ∧
      (∀ j : ℕ, m' + 1 ≤ j → j < histWidth k State → acc'.val[j - (m' + 1)]? = bs.val[j]?) := by
  intro B b start hTape1 acc'
  have hcur : hTape (base + ((m' + 1 : ℕ) : ℤ)) = some b := by
    simpa [b, List.getElem?_eq_getElem hm_lt] using hmem (m' + 1) (Nat.lt_succ_self _)
  have hst1 : B.step start =
      b73Cfg (some (.afterSwap v q' acc (some b))) c hTape1 (base + (m' + 1 : ℕ)) [] := by
    simpa only [hcur] using
      b73_step_swapCell M emptyAns v q' acc none c hTape (base + (m' + 1 : ℕ)) []
  refine ⟨?_, fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · rw [hst1, step_of_state (q := .afterSwap v q' acc (some b)) rfl, b73_tr]
    dsimp only [bennett73Tr]
    rw [dite_eq_left hltW, apply_histOnlyAction_b73Cfg]
    simp only [SignType.coe_neg_one]
    congr 1
    push_cast
    ring
  · have hne : base + (j : ℤ) ≠ base + ((m' + 1 : ℕ) : ℤ) := by omega
    simp only [hTape1, Function.update, hne]
    exact hmem j (by omega)
  · by_cases hjeq : j = m' + 1
    · subst hjeq
      simp [acc', b, List.getElem?_eq_getElem hm_lt]
    · rw [show j - (m' + 1) = (j - (m' + 2)) + 1 by omega]
      simpa only [acc', List.getElem?_cons_succ] using hacc j (by omega) hj2

private theorem b73_pop_bits {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) (q' : NonInitBd State) (v : Bool)
    (base : ℤ) (bs : FullBits (histWidth k State)) :
    ∀ (m : ℕ), m ≤ histWidth k State →
      ∀ (hTape : ℤ → Option Bool) (acc : StrictBits (histWidth k State)),
      acc.val.length + m = histWidth k State →
      (∀ j : ℕ, j < m → hTape (base + j) = bs.val[j]?) →
      (∀ j : ℕ, m ≤ j → j < histWidth k State → acc.val[j - m]? = bs.val[j]?) →
      1 ≤ m →
      let start := b73Cfg (some (.swapCell v q' acc none)) c hTape (base + (m - 1 : ℕ)) []
      let hTape' : ℤ → Option Bool := fun z =>
        if ∃ j : ℕ, j < m ∧ z = base + j then none else hTape z
      (bennett73TMImpl M emptyAns).runFrom start (2 * m) =
        b73Cfg (some (.decodePop v q' bs)) c hTape' base [] ∧
      ∀ s < 2 * m,
        (bennett73TMImpl M emptyAns).NoInputClamp ((bennett73TMImpl M emptyAns).runFrom start s) ∧
        (∀ i : Fin k, ((bennett73TMImpl M emptyAns).runFrom start s).workTapePos i.castSucc =
          c.workTapePos i) ∧
        base ≤ ((bennett73TMImpl M emptyAns).runFrom start s).workTapePos (Fin.last k) ∧
        ((bennett73TMImpl M emptyAns).runFrom start s).workTapePos (Fin.last k) ≤ base + m := by
  let B := bennett73TMImpl M emptyAns
  intro m
  induction m with
  | zero =>
    intro _ _ _ _ _ _ h1
    omega
  | succ m ih =>
    intro hm hTape acc hsum hmem hacc _
    rcases m with _ | m'
    · exact b73_pop_bits_one M emptyAns c q' v base bs hTape acc hsum hmem hacc
    · have hm_lt : m' + 1 < bs.val.length := by rw [bs.property]; omega
      have hltW : acc.val.length + 1 < histWidth k State := by omega
      let b := bs.val[m' + 1]'hm_lt
      let start := b73Cfg (some (.swapCell v q' acc none)) c hTape (base + (m' + 1 : ℕ)) []
      let hTape1 := Function.update hTape (base + ((m' + 1 : ℕ) : ℤ)) none
      let acc' : StrictBits (histWidth k State) :=
        ⟨b :: acc.val, by simp only [List.length_cons]; exact hltW⟩
      obtain ⟨hst2, hmem', hacc'⟩ :=
        b73_pop_bits_two_steps M emptyAns c q' v base bs m' hTape acc hm_lt hltW hmem hacc
      obtain ⟨hrec_end, hrec_steps⟩ := ih (by omega) hTape1 acc'
        (by simp only [acc', List.length_cons]; omega) hmem' hacc' (Nat.succ_pos m')
      refine ⟨?_, fun s hs => ?_⟩
      · change B.runFrom start (2 * (m' + 2)) = _
        rw [show 2 * (m' + 2) = 2 * (m' + 1) + 2 by omega,
          runFrom_succ_left, runFrom_succ_left, hst2]
        simpa only [Nat.add_sub_cancel, hTape1, b73_pop_bits_tape_succ hTape base m'] using hrec_end
      · by_cases hs2 : s < 2
        · exact b73_swapCell_two_steps_inv M emptyAns v q' acc none c hTape (base + (m' + 1 : ℕ))
            base (base + ((m' + 2 : ℕ) : ℤ)) (by omega) (by omega) hs2
        · change B.NoInputClamp (B.runFrom start s) ∧
            (∀ i : Fin k, (B.runFrom start s).workTapePos i.castSucc = c.workTapePos i) ∧
            base ≤ (B.runFrom start s).workTapePos (Fin.last k) ∧
            (B.runFrom start s).workTapePos (Fin.last k) ≤ base + ((m' + 2 : ℕ) : ℤ)
          rw [show s = (s - 2) + 2 by omega, runFrom_succ_left, runFrom_succ_left, hst2]
          simp only [Nat.add_sub_cancel] at hrec_steps
          obtain ⟨hnc, hwk, hlo, hhi⟩ := hrec_steps (s - 2) (by omega)
          exact ⟨hnc, hwk, hlo, hhi.trans (by omega)⟩

private def BdInvStrong {k : ℕ} {State : Type*} {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) : Prop :=
  match c.state with
  | none => True
  | some .init => c.inputPos.val = 1
  | some (.run _ bd _) => bd = posBd c.inputPos
  | some (.checkBd _ dir _) =>
    if dir then 2 ≤ c.inputPos.val else c.inputPos.val ≤ input.length - 1
  | some (.emitHalt _) => True

private theorem bdInv_of_bdInvStrong {k : ℕ} {State : Type*} {input : List Bool}
    (hne : 1 ≤ input.length) {c : Cfg k Bool (BdStateImpl State) input}
    (h : BdInvStrong c) : BdInv c := by
  cases hst : c.state with
  | none => simp only [BdInv, hst]
  | some q =>
    simp only [BdInv, hst]
    cases q with
    | init | checkBd _ _ _ | emitHalt _ => trivial
    | run _ bd _ =>
      simp only [BdInvStrong, hst] at h
      have hlt := c.inputPos.isLt
      unfold posBd at h
      split_ifs at h with h0 h2
      · subst h; exact ⟨by simp [h0], by omega, by omega⟩
      · subst h; exact ⟨by omega, by simp [h2], by omega⟩
      · subst h; exact ⟨by omega, by omega, by omega⟩

private theorem bdInvStrong_step_run {k : ℕ} {State : Type*} (M : MultiTapeTM k Bool State)
    (emptyAns : Bool) {input : List Bool} (hne : 1 ≤ input.length)
    {c : Cfg k Bool (BdStateImpl State) input} (q : State) (outTag : Fin 3) :
    BdInvStrong ((normalizeBoundaryTr M emptyAns (.run q (posBd c.inputPos) outTag)
      c.inputSymbol c.workTapeSymbols).apply c) := by
  set act := M.tr q c.inputSymbol c.workTapeSymbols
  dsimp only [normalizeBoundaryTr]
  rw [show M.tr q c.inputSymbol c.workTapeSymbols = act from rfl]
  cases hact : act.state with
  | none => simp only [BdInvStrong, Action.apply_state]
  | some q' =>
    let d := clampInputMove (posBd c.inputPos) act.inputTape
    by_cases hchk : posBd c.inputPos = 1 ∧ (d = .neg ∨ d = .pos)
    · obtain ⟨h1, hdir⟩ := hchk
      simp only [h1, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
      rcases checkBd_move_bounds h1 hdir with ⟨ha', hbd⟩ | ⟨ha', hbd⟩
      · rw [ha']; simp only [clampInputMove_eq, show (1 : Fin 3) ≠ 0 by decide,
          show (1 : Fin 3) ≠ 2 by decide, false_and, ↓reduceIte, BdInvStrong,
          Action.apply_state, Action.apply_inputPos, Bool.false_eq_true]; exact hbd
      · rw [ha']; simp only [clampInputMove_eq, show (1 : Fin 3) ≠ 0 by decide,
          show (1 : Fin 3) ≠ 2 by decide, false_and, ↓reduceIte, BdInvStrong,
          Action.apply_state, Action.apply_inputPos]; exact hbd
    · have hnext := bdNext_direct hne c.inputPos act.inputTape
        (fun b => BdStateImpl.run q' b (stepDecOutTag outTag act.output))
        (fun dir => .checkBd q' dir (stepDecOutTag outTag act.output)) hchk
      simp only [BdInvStrong, Action.apply_state, Action.apply_inputPos]
      exact (congrArg (fun st => BdInvStrong
          (Cfg.mk (some st) (moveInputPos c.inputPos d) c.workTapes c.workTapePos c.output))
        hnext).mpr
        (congrArg posBd (moveInputPos_clampInputMove c.inputPos act.inputTape).symm)

private theorem bdInvStrong_step {k : ℕ} {State : Type*} (M : MultiTapeTM k Bool State)
    (emptyAns : Bool) {input : List Bool} (hne : 1 ≤ input.length)
    {c : Cfg k Bool (BdStateImpl State) input} (h : BdInvStrong c) :
    BdInvStrong ((normalizeBoundaryTMImpl M emptyAns).step c) := by
  set Mbd := normalizeBoundaryTMImpl M emptyAns with hMbd
  have hMbd_tr : ∀ q inp w, Mbd.tr q inp w = normalizeBoundaryTr M emptyAns q inp w :=
    fun q inp w => by rw [hMbd, normalizeBoundaryTMImpl, tr_ofTr]
  cases hst : c.state with
  | none =>
    have hself : Mbd.step c = c := by
      simpa [runFrom] using runFrom_eq_of_halt Mbd c (Nat.zero_le 1) hst
    rw [hself]; exact h
  | some q =>
    rw [step_of_state hst, hMbd_tr]
    cases q with
    | emitHalt ans => simp only [BdInvStrong, Action.apply_state, normalizeBoundaryTr]
    | init =>
      simp only [BdInvStrong, hst] at h
      have hin : c.inputSymbol = some (input[0]'(by omega)) :=
        inputSymbolInner (cfg := c) 0 (by omega) (by omega)
      simp only [BdInvStrong, Action.apply_state, Action.apply_inputPos, normalizeBoundaryTr, hin,
        moveInputPos_zero]
      unfold posBd
      simp only [h, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ input.length + 1 by omega,
        ↓reduceIte]
    | checkBd q dir outTag =>
      simp only [BdInvStrong, hst] at h
      simp only [BdInvStrong, Action.apply_state, Action.apply_inputPos, normalizeBoundaryTr,
        moveInputPos_zero, Cfg.inputSymbol_eq_inputAt, posBd_eq]
      have hlt := c.inputPos.isLt
      cases hs : inputAt input c.inputPos.val with
      | some b =>
        have hnot := mt (inputAt_eq_none_iff input c.inputPos.val).mpr (by rw [hs]; simp)
        simp [show c.inputPos.val ≠ 0 by omega, show c.inputPos.val ≠ input.length + 1 by omega]
      | none =>
        have hor := (inputAt_eq_none_iff input c.inputPos.val).mp hs
        cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        · simp [show c.inputPos.val = 0 by omega]
        · simp [show c.inputPos.val = input.length + 1 by omega]
    | run q bd outTag =>
      simp only [BdInvStrong, hst] at h
      subst h
      exact bdInvStrong_step_run M emptyAns hne q outTag

/-- `normalizeBoundaryTMImpl` unconditionally satisfies `NoInputClamp` at every step count `r`
along the run from `initCfg input` on any `input : List Bool` (even when `M` does not halt on
`input`). -/
private theorem normalizeBoundaryTM_noInputClamp_impl {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (input : List Bool) (r : ℕ) :
    (normalizeBoundaryTMImpl M emptyAns).NoInputClamp
      ((normalizeBoundaryTMImpl M emptyAns).runFrom
        ((normalizeBoundaryTMImpl M emptyAns).initCfg input) r) := by
  set Mbd := normalizeBoundaryTMImpl M emptyAns with hMbd
  rcases Nat.eq_zero_or_pos input.length with hlen0 | hne
  · obtain rfl : input = [] := List.eq_nil_of_length_eq_zero hlen0
    obtain ⟨h1, h2⟩ := normalizeBoundaryTM_empty_runs M emptyAns
    rcases r with _ | _ | m
    · exact noInputClamp_of_bdInv M emptyAns (by simp [runFrom, Cfg.init, BdInv, hMbd,
        normalizeBoundaryTMImpl])
    · rw [h1]; exact noInputClamp_of_bdInv M emptyAns (by simp [BdInv])
    · rw [runFrom_eq_of_halt Mbd _ (by omega : 2 ≤ m + 2) (by rw [h2]), h2]; trivial
  · have hstrong : ∀ m, BdInvStrong (Mbd.runFrom (Mbd.initCfg input) m) := by
      intro m
      induction m with
      | zero => simp [runFrom, Cfg.init, BdInvStrong, hMbd, normalizeBoundaryTMImpl]
      | succ m ih =>
        rw [runFrom, Function.iterate_succ_apply', ← runFrom]
        exact bdInvStrong_step M emptyAns hne ih
    exact noInputClamp_of_bdInv M emptyAns (bdInv_of_bdInvStrong hne (hstrong r))

private theorem length_flatMap_encodeHist {k : ℕ} {State : Type} [Fintype State]
    (recs : List (HistRecord k State)) :
    (recs.reverse.flatMap encodeHist).length = recs.length * histWidth k State := by
  induction recs with
  | nil => simp
  | cons r tl ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.length_append,
      List.length_cons, ih, length_encodeHist]
    ring

private theorem b73HistTape_nil {k : ℕ} {State : Type} [Fintype State] :
    b73HistTape ([] : List (HistRecord k State)) =
      Function.update (fun _ : ℤ => (none : Option Bool)) 0 (some true) := by
  funext z
  unfold b73HistTape
  by_cases hz : z = 0
  · subst hz; simp
  · simp [Function.update, hz]

private theorem b73HistTape_at_offset {k : ℕ} {State : Type} [Fintype State]
    (recs : List (HistRecord k State)) (m j : ℕ) :
    b73HistTape recs (1 + (m : ℤ) + j) = (recs.reverse.flatMap encodeHist)[m + j]? := by
  unfold b73HistTape
  have hne0 : (1 : ℤ) + m + j ≠ 0 := by omega
  have hpos : (0 : ℤ) < 1 + m + j := by omega
  rw [ite_eq_right hne0, ite_eq_left hpos]
  congr 1; omega

private theorem b73HistTape_blank_after {k : ℕ} {State : Type} [Fintype State]
    (recs : List (HistRecord k State)) (j : ℕ) :
    b73HistTape recs (1 + ((recs.length * histWidth k State : ℕ) : ℤ) + j) = none := by
  rw [b73HistTape_at_offset]
  exact List.getElem?_eq_none (by rw [length_flatMap_encodeHist]; omega)

private theorem b73HistTape_cons_outside {k : ℕ} {State : Type} [Fintype State]
    (recs : List (HistRecord k State)) (r : HistRecord k State) {z : ℤ}
    (hnot : ¬ ∃ j : ℕ, j < histWidth k State ∧
      z = 1 + ((recs.length * histWidth k State : ℕ) : ℤ) + j) :
    b73HistTape (r :: recs) z = b73HistTape recs z := by
  unfold b73HistTape
  simp only [List.reverse_cons, List.flatMap_append, List.flatMap_singleton]
  by_cases hz0 : z = 0
  · simp [hz0]
  · simp only [hz0, ↓reduceIte]
    by_cases hpos : 0 < z
    · simp only [hpos, ↓reduceIte]
      by_cases hlt : (z - 1).toNat < recs.length * histWidth k State
      · exact List.getElem?_append_left (by rw [length_flatMap_encodeHist]; exact hlt)
      · have hge : recs.length * histWidth k State + histWidth k State ≤ (z - 1).toNat := by
          by_contra hlt2
          exact hnot ⟨(z - 1).toNat - recs.length * histWidth k State, by omega, by omega⟩
        rw [List.getElem?_eq_none (by
              rw [List.length_append, length_flatMap_encodeHist, length_encodeHist]; omega),
          List.getElem?_eq_none (by rw [length_flatMap_encodeHist]; omega)]
    · simp [hpos]

private theorem b73HistTape_cons_mem {k : ℕ} {State : Type} [Fintype State]
    (recs : List (HistRecord k State)) (r : HistRecord k State) {j : ℕ}
    (_hj : j < histWidth k State) :
    b73HistTape (r :: recs) (1 + ((recs.length * histWidth k State : ℕ) : ℤ) + j) =
      (encodeHist r)[j]? := by
  rw [b73HistTape_at_offset]
  simp only [List.reverse_cons, List.flatMap_append, List.flatMap_singleton]
  rw [List.getElem?_append_right (by rw [length_flatMap_encodeHist]; omega),
    length_flatMap_encodeHist, Nat.add_sub_cancel_left]

private theorem b73HistTape_push_eq {k : ℕ} {State : Type} [Fintype State]
    (recs : List (HistRecord k State)) (r : HistRecord k State) :
    let W := histWidth k State
    let base : ℤ := 1 + (recs.length * W : ℕ)
    let bs : FullBits W := ⟨encodeHist r, length_encodeHist r⟩
    let rest := fullBitsTail (histWidth_pos k State) bs
    let b := fullBitsHead (histWidth_pos k State) bs
    (fun z => if ∃ j : ℕ, j ≤ rest.val.length ∧ z = base + j then (b :: rest.val)[(z - base).toNat]?
      else b73HistTape recs z) = b73HistTape (r :: recs) := by
  intro W base bs rest b
  have hcons : b :: rest.val = encodeHist r := cons_fullBitsHead_tail (histWidth_pos k State) bs
  have hrlen : rest.val.length + 1 = W := fullBitsTail_length_succ (histWidth_pos k State) bs
  funext z; rw [hcons]
  by_cases hex : ∃ j : ℕ, j ≤ rest.val.length ∧ z = base + j
  · obtain ⟨j, hj, rfl⟩ := hex
    rw [ite_eq_left ⟨j, hj, rfl⟩, show (base + (j : ℤ) - base).toNat = j by omega]
    exact (b73HistTape_cons_mem recs r (by omega)).symm
  · rw [ite_eq_right hex]
    exact (b73HistTape_cons_outside recs r fun ⟨j, hj, hz⟩ => hex ⟨j, by omega, hz⟩).symm

private theorem b73HistTape_pop_eq {k : ℕ} {State : Type} [Fintype State]
    (recs : List (HistRecord k State)) (r : HistRecord k State) :
    let W := histWidth k State
    let base : ℤ := 1 + (recs.length * W : ℕ)
    (fun z => if ∃ j : ℕ, j < W ∧ z = base + j then none else b73HistTape (r :: recs) z) =
      b73HistTape recs := by
  intro W base; funext z
  by_cases hex : ∃ j : ℕ, j < W ∧ z = base + j
  · obtain ⟨j, hj, rfl⟩ := hex
    rw [ite_eq_left ⟨j, hj, rfl⟩]
    exact (b73HistTape_blank_after recs j).symm
  · rw [ite_eq_right hex]
    exact b73HistTape_cons_outside recs r hex

private theorem b73_fwdStep_step1 {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) (q : LiveBd State) (v : Bool)
    (recs : List (HistRecord k State)) (hc_st : c.state = some q.val) (hc_out : c.output = []) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let W := histWidth k State
    let r : HistRecord k State := (q, c.inputSymbol, c.workTapeSymbols)
    let c' := Mbd.step c
    let q' := liveBdNext M emptyAns r
    let base : ℤ := 1 + (recs.length * W : ℕ)
    let start := b73Cfg (some (.fwd q.val v)) c (b73HistTape recs) base []
    let cMid : Cfg k Bool (BdStateImpl State) input :=
      Cfg.mk c.state c.inputPos c'.workTapes c.workTapePos []
    c'.state = some q'.val ∧ c'.output = [] ∧
      B.step start = b73Cfg (some (.fwdMove r v)) cMid (b73HistTape recs) base [] := by
  intro B Mbd W r c' q' base start cMid
  have hne_emit : ¬ ∃ ans, q.val = .emitHalt ans := fun ⟨ans, h⟩ => q.property ans h
  have hc'_eq : c' = (Mbd.tr q.val c.inputSymbol c.workTapeSymbols).apply c := step_of_state hc_st
  have hc'_out : c'.output = [] := by
    rw [hc'_eq, Action.apply_output, hc_out]
    cases ho : (Mbd.tr q.val c.inputSymbol c.workTapeSymbols).output with
    | none => rfl
    | some _ =>
      have hso : (Mbd.tr q.val c.inputSymbol c.workTapeSymbols).output.isSome = true := by
        rw [ho]
        rfl
      exact absurd ((normalizeBoundaryTM_tr_halt_and_out_iff_impl M emptyAns _ _ _).2.mp hso)
        hne_emit
  refine ⟨by rw [hc'_eq, Action.apply_state]; exact liveBdNext_spec M emptyAns r, hc'_out, ?_⟩
  rw [step_of_state (q := .fwd q.val v) rfl, b73_tr]
  dsimp only [bennett73Tr]
  rw [dite_eq_right hne_emit, apply_writeOnlyAction_b73Cfg]
  have hin : start.inputSymbol = c.inputSymbol := by
    simp only [Cfg.inputSymbol_eq_inputAt, start, b73Cfg]
  have hwM : (fun i : Fin k => start.workTapeSymbols i.castSucc) = c.workTapeSymbols :=
    funext fun i => by simp only [Cfg.workTapeSymbols, start, b73Cfg, Fin.lastCases_castSucc]
  simp only [hin, hwM]
  refine Cfg.ext (by simp [b73Cfg, r]) rfl ?_ rfl rfl
  funext i z
  induction i using Fin.lastCases with
  | last => simp [b73Cfg]
  | cast j =>
    have hcMid_wt : cMid.workTapes j z = if z = c.workTapePos j then
        ((Mbd.tr q.val c.inputSymbol c.workTapeSymbols).workTapes j).1.getD (c.workTapes j z)
      else c.workTapes j z := by
      change c'.workTapes j z = _
      rw [hc'_eq, Action.apply_workTapes_eq_ite]
    simpa only [b73Cfg, Fin.lastCases_castSucc] using hcMid_wt.symm

private theorem b73_fwdStep_step2 {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) (q : LiveBd State) (v : Bool)
    (recs : List (HistRecord k State)) (hc_st : c.state = some q.val) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let W := histWidth k State
    let r : HistRecord k State := (q, c.inputSymbol, c.workTapeSymbols)
    let c' := Mbd.step c
    let q' := liveBdNext M emptyAns r
    let base : ℤ := 1 + (recs.length * W : ℕ)
    let cMid : Cfg k Bool (BdStateImpl State) input :=
      Cfg.mk c.state c.inputPos c'.workTapes c.workTapePos []
    let bs : FullBits W := ⟨encodeHist r, length_encodeHist r⟩
    B.step (b73Cfg (some (.fwdMove r v)) cMid (b73HistTape recs) base []) =
      b73Cfg (some (.swapCell v q' (fullBitsTail (histWidth_pos k State) bs)
        (some (fullBitsHead (histWidth_pos k State) bs)))) c' (b73HistTape recs) base [] := by
  intro B Mbd W r c' q' base cMid bs
  have hc'_eq : c' = (Mbd.tr q.val c.inputSymbol c.workTapeSymbols).apply c := step_of_state hc_st
  rw [step_of_state (q := .fwdMove r v) rfl, b73_tr]
  dsimp only [bennett73Tr]
  rw [apply_moveOnlyAction_b73Cfg]
  apply Cfg.ext
  · rfl
  · simp only [b73Cfg, cMid, hc'_eq, Action.apply_inputPos, Mbd, r]
  · funext i z
    induction i using Fin.lastCases <;> simp [b73Cfg, cMid]
  · funext i
    induction i using Fin.lastCases with
    | last => simp [b73Cfg]
    | cast j =>
      simp only [b73Cfg, Fin.lastCases_castSucc, cMid, hc'_eq, Action.apply_workTapePos, Mbd, r]
  · rfl

private theorem b73_fwdStep_head_inv {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) (q : LiveBd State) (v : Bool)
    (recs : List (HistRecord k State))
    (hc_st : c.state = some q.val) (hc_out : c.output = [])
    (hnc : (normalizeBoundaryTMImpl M emptyAns).NoInputClamp c) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let W := histWidth k State
    let r : HistRecord k State := (q, c.inputSymbol, c.workTapeSymbols)
    let c' := Mbd.step c
    let start := b73Cfg (some (.fwd q.val v)) c (b73HistTape recs) (1 + (recs.length * W : ℕ)) []
    ∀ s < 2,
      B.NoInputClamp (B.runFrom start s) ∧
      (∀ i : Fin k, (B.runFrom start s).workTapePos i.castSucc = c.workTapePos i ∨
        (B.runFrom start s).workTapePos i.castSucc = c'.workTapePos i) ∧
      (1 : ℤ) + (recs.length * W : ℕ) ≤ (B.runFrom start s).workTapePos (Fin.last k) ∧
      (B.runFrom start s).workTapePos (Fin.last k) ≤ 1 + ((r :: recs).length * W : ℕ) := by
  intro B Mbd W r c' start s hs
  have hne_emit : ¬ ∃ ans, q.val = .emitHalt ans := fun ⟨ans, h⟩ => q.property ans h
  obtain ⟨_, _, hst1⟩ := b73_fwdStep_step1 M emptyAns c q v recs hc_st hc_out
  have hle_next : recs.length * W ≤ (recs.length + 1) * W :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  rcases s with _ | _ | s
  · refine ⟨noInputClamp_of_zero_move (q := .fwd q.val v) rfl (by
        rw [b73_tr]
        dsimp only [bennett73Tr]
        rw [dite_eq_right hne_emit]
        rfl),
      fun i => Or.inl (by simp [runFrom, start, b73Cfg]),
      by simp only [runFrom, Function.iterate_zero_apply, start, b73Cfg, Fin.lastCases_last]
         exact le_rfl, ?_⟩
    simp only [runFrom, Function.iterate_zero_apply, start, b73Cfg, Fin.lastCases_last,
      List.length_cons]
    exact Int.add_le_add_left (Int.ofNat_le.mpr hle_next) 1
  · rw [runFrom_succ_left B start 0, runFrom, Function.iterate_zero_apply, hst1]
    refine ⟨?_, fun i => Or.inl (by simp [b73Cfg]),
      by simp only [b73Cfg, Fin.lastCases_last]; exact le_rfl, ?_⟩
    · simp only [NoInputClamp, b73Cfg]
      rw [b73_tr]
      simp only [bennett73Tr, moveOnlyAction]
      simpa only [NoInputClamp, hc_st] using hnc
    · simp only [b73Cfg, Fin.lastCases_last, List.length_cons]
      exact Int.add_le_add_left (Int.ofNat_le.mpr hle_next) 1
  · omega

private theorem b73_fwdStep {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) (q : LiveBd State) (v : Bool)
    (recs : List (HistRecord k State))
    (hc_st : c.state = some q.val) (hc_out : c.output = [])
    (hnc : (normalizeBoundaryTMImpl M emptyAns).NoInputClamp c) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let W := histWidth k State
    let r : HistRecord k State := (q, c.inputSymbol, c.workTapeSymbols)
    let c' := Mbd.step c
    let q' := liveBdNext M emptyAns r
    let start := b73Cfg (some (.fwd q.val v)) c (b73HistTape recs) (1 + (recs.length * W : ℕ)) []
    c'.state = some q'.val ∧ c'.output = [] ∧
      B.runFrom start (2 * W + 2) =
        b73Cfg (some (.fwd q'.val v)) c' (b73HistTape (r :: recs))
          (1 + ((r :: recs).length * W : ℕ)) [] ∧
      ∀ s < 2 * W + 2,
        B.NoInputClamp (B.runFrom start s) ∧
        (∀ i : Fin k, (B.runFrom start s).workTapePos i.castSucc = c.workTapePos i ∨
          (B.runFrom start s).workTapePos i.castSucc = c'.workTapePos i) ∧
        (1 : ℤ) + (recs.length * W : ℕ) ≤ (B.runFrom start s).workTapePos (Fin.last k) ∧
        (B.runFrom start s).workTapePos (Fin.last k) ≤ 1 + ((r :: recs).length * W : ℕ) := by
  intro B Mbd W r c' q' start
  let base : ℤ := 1 + (recs.length * W : ℕ)
  let bs : FullBits W := ⟨encodeHist r, length_encodeHist r⟩
  let rest := fullBitsTail (histWidth_pos k State) bs
  let b := fullBitsHead (histWidth_pos k State) bs
  obtain ⟨hc'_st, hc'_out, hst1⟩ := b73_fwdStep_step1 M emptyAns c q v recs hc_st hc_out
  have hst2 : B.step (B.step start) =
      b73Cfg (some (.swapCell v q' rest (some b))) c' (b73HistTape recs) base [] := by
    rw [hst1]
    exact b73_fwdStep_step2 M emptyAns c q v recs hc_st
  have hrest_len : rest.val.length + 1 = W := fullBitsTail_length_succ (histWidth_pos k State) bs
  obtain ⟨hpush_end, hpush_steps⟩ := b73_push_bits M emptyAns c' q' v rest.val rest.property
    (b73HistTape recs) base b (fun j _ => b73HistTape_blank_after recs j)
  have hbase_next :
      base + ((rest.val.length : ℤ) + 1) = 1 + (((r :: recs).length * W : ℕ) : ℤ) := by
    have hcast : ((rest.val.length : ℤ) + 1) = ((rest.val.length + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hcast, hrest_len]
    simp only [base, List.length_cons]
    push_cast
    ring
  refine ⟨hc'_st, hc'_out, ?_, fun s hs => ?_⟩
  · rw [show 2 * W + 2 = 2 * (rest.val.length + 1) + 2 by omega,
      runFrom_succ_left, runFrom_succ_left, hst2]
    exact hpush_end.trans (by rw [b73HistTape_push_eq recs r, hbase_next])
  · by_cases hs2 : s < 2
    · exact b73_fwdStep_head_inv M emptyAns c q v recs hc_st hc_out hnc s hs2
    · rw [show s = (s - 2) + 2 by omega, runFrom_succ_left, runFrom_succ_left, hst2]
      obtain ⟨hnc_s, hwk_s, hlo_s, hhi_s⟩ := hpush_steps (s - 2) (by omega)
      exact ⟨hnc_s, fun i => Or.inr (hwk_s i), hlo_s, hhi_s.trans_eq hbase_next⟩

private theorem noInputClamp_raw_of_state {k : ℕ} {Symbol State : Type*}
    {tm : MultiTapeTM k Symbol State} {input : List Symbol} {c : Cfg k Symbol State input}
    {q : State} (hnc : tm.NoInputClamp c) (hc_st : c.state = some q) :
    (c.inputPos.val = 0 → (tm.tr q c.inputSymbol c.workTapeSymbols).inputTape ≠ .neg) ∧
      (c.inputPos.val = input.length + 1 →
        (tm.tr q c.inputSymbol c.workTapeSymbols).inputTape ≠ .pos) := by
  simpa only [NoInputClamp, hc_st] using hnc

private theorem b73_revStep_decode {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) (q : LiveBd State) (v : Bool)
    (recs : List (HistRecord k State)) (hc_st : c.state = some q.val)
    (hnc : (normalizeBoundaryTMImpl M emptyAns).NoInputClamp c) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let r : HistRecord k State := (q, c.inputSymbol, c.workTapeSymbols)
    let c' := Mbd.step c
    let q' := liveBdNext M emptyAns r
    let base : ℤ := 1 + (recs.length * histWidth k State : ℕ)
    let bs : FullBits (histWidth k State) := ⟨encodeHist r, length_encodeHist r⟩
    let cMid : Cfg k Bool (BdStateImpl State) input :=
      Cfg.mk c.state c.inputPos c'.workTapes c.workTapePos []
    B.step (b73Cfg (some (.decodePop v q' bs)) c' (b73HistTape recs) base []) =
      b73Cfg (some (.revWrite r v)) cMid (b73HistTape recs) base [] := by
  intro B Mbd r c' q' base bs cMid
  have hc'_eq : c' = (Mbd.tr q.val c.inputSymbol c.workTapeSymbols).apply c := step_of_state hc_st
  rw [step_of_state (q := .decodePop v q' bs) rfl, b73_tr]
  dsimp only [bennett73Tr]
  rw [show bs.val = encodeHist r from rfl, decodeHist?_encodeHist]
  simp only [q', ↓reduceIte, apply_moveOnlyAction_b73Cfg, SignType.coe_zero, add_zero]
  refine Cfg.ext rfl ?_ rfl ?_ rfl
  · simp only [b73Cfg, cMid, hc'_eq, Action.apply_inputPos]
    exact moveInputPos_neg_moveInputPos (noInputClamp_raw_of_state hnc hc_st)
  · funext i
    induction i using Fin.lastCases with
    | last => simp [b73Cfg]
    | cast j =>
      simp only [b73Cfg, Fin.lastCases_castSucc, cMid, hc'_eq, Action.apply_workTapePos,
        SignType.coe_neg]
      ring

private theorem b73_revStep_write {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) (q : LiveBd State) (v : Bool)
    (recs : List (HistRecord k State)) (hc_st : c.state = some q.val) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let r : HistRecord k State := (q, c.inputSymbol, c.workTapeSymbols)
    let c' := Mbd.step c
    let base : ℤ := 1 + (recs.length * histWidth k State : ℕ)
    let cMid : Cfg k Bool (BdStateImpl State) input :=
      Cfg.mk c.state c.inputPos c'.workTapes c.workTapePos []
    B.step (b73Cfg (some (.revWrite r v)) cMid (b73HistTape recs) base []) =
      b73Cfg (some (.rev q.val v)) c (b73HistTape recs) base [] := by
  intro B Mbd r c' base cMid
  have hc'_eq : c' = (Mbd.tr q.val c.inputSymbol c.workTapeSymbols).apply c := step_of_state hc_st
  rw [step_of_state (q := .revWrite r v) rfl, b73_tr]
  dsimp only [bennett73Tr]
  have hmatch : (b73Cfg (some (.revWrite r v)) cMid (b73HistTape recs) base []).inputSymbol =
      r.2.1 ∧ ∀ i : Fin k,
        (b73Cfg (some (.revWrite r v)) cMid (b73HistTape recs) base []).workTapeSymbols
          i.castSucc = postWork M emptyAns r i :=
    ⟨by simp only [Cfg.inputSymbol_eq_inputAt, b73Cfg, cMid, r], fun i => by
      simp only [Cfg.workTapeSymbols, b73Cfg, Fin.lastCases_castSucc, cMid, hc'_eq,
        Action.apply_workTapes_eq_ite, ↓reduceIte, postWork, r, Mbd]⟩
  rw [ite_eq_left hmatch, apply_writeOnlyAction_b73Cfg]
  apply Cfg.ext <;> try rfl
  funext i z
  induction i using Fin.lastCases with
  | last => simp [b73Cfg]
  | cast j =>
    simp only [b73Cfg, Fin.lastCases_castSucc, cMid, hc'_eq, Action.apply_workTapes_eq_ite,
      Option.getD_some, r, Cfg.workTapeSymbols]
    split_ifs with hz <;> [subst hz; skip] <;> rfl

private theorem b73_revStep_tail_inv {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) (q : LiveBd State) (v : Bool)
    (recs : List (HistRecord k State)) (hc_st : c.state = some q.val)
    (hnc : (normalizeBoundaryTMImpl M emptyAns).NoInputClamp c) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let W := histWidth k State
    let r : HistRecord k State := (q, c.inputSymbol, c.workTapeSymbols)
    let c' := Mbd.step c
    let q' := liveBdNext M emptyAns r
    let base : ℤ := 1 + (recs.length * W : ℕ)
    let bs : FullBits W := ⟨encodeHist r, length_encodeHist r⟩
    ∀ j < 2,
      let cfg := B.runFrom (b73Cfg (some (.decodePop v q' bs)) c' (b73HistTape recs) base []) j
      B.NoInputClamp cfg ∧
      (∀ i : Fin k, cfg.workTapePos i.castSucc = c.workTapePos i ∨
        cfg.workTapePos i.castSucc = c'.workTapePos i) ∧
      base ≤ cfg.workTapePos (Fin.last k) ∧
      cfg.workTapePos (Fin.last k) ≤ 1 + ((r :: recs).length * W : ℕ) := by
  intro B Mbd W r c' q' base bs j hj
  have hc'_eq : c' = (Mbd.tr q.val c.inputSymbol c.workTapeSymbols).apply c := step_of_state hc_st
  have hle_next : recs.length * W ≤ (recs.length + 1) * W :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  rcases j with _ | _ | j
  · rw [runFrom, Function.iterate_zero_apply]
    have hnc_dec :
        B.NoInputClamp (b73Cfg (some (.decodePop v q' bs)) c' (b73HistTape recs) base []) := by
      simp only [NoInputClamp, b73Cfg]
      rw [b73_tr]
      dsimp only [bennett73Tr, bs]
      rw [decodeHist?_encodeHist]
      simp only [q', ↓reduceIte, moveOnlyAction, hc'_eq, Action.apply_inputPos, Mbd, r]
      exact noInputClamp_rev_move (noInputClamp_raw_of_state hnc hc_st)
    refine ⟨hnc_dec, fun i => Or.inr (by simp only [b73Cfg, Fin.lastCases_castSucc]),
      by simp [b73Cfg], ?_⟩
    simp only [b73Cfg, Fin.lastCases_last, List.length_cons]
    exact Int.add_le_add_left (Int.ofNat_le.mpr hle_next) 1
  · rw [runFrom, Function.iterate_one, b73_revStep_decode M emptyAns c q v recs hc_st hnc]
    refine ⟨noInputClamp_of_zero_move (q := .revWrite r v) rfl (by
        rw [b73_tr]
        dsimp only [bennett73Tr]
        split_ifs <;> rfl),
      fun i => Or.inl (by simp [b73Cfg]),
      by simp only [b73Cfg, Fin.lastCases_last]; exact le_rfl, ?_⟩
    simp only [b73Cfg, Fin.lastCases_last, List.length_cons]
    exact Int.add_le_add_left (Int.ofNat_le.mpr hle_next) 1
  · omega

private theorem b73_revStep {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdStateImpl State) input) (q : LiveBd State) (v : Bool)
    (recs : List (HistRecord k State))
    (hc_st : c.state = some q.val) (_hc_out : c.output = [])
    (hnc : (normalizeBoundaryTMImpl M emptyAns).NoInputClamp c) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let W := histWidth k State
    let r : HistRecord k State := (q, c.inputSymbol, c.workTapeSymbols)
    let c' := Mbd.step c
    let q' := liveBdNext M emptyAns r
    let start :=
      b73Cfg (some (.rev q'.val v)) c' (b73HistTape (r :: recs))
        (1 + ((r :: recs).length * W : ℕ)) []
    B.runFrom start (2 * W + 3) =
      b73Cfg (some (.rev q.val v)) c (b73HistTape recs) (1 + (recs.length * W : ℕ)) [] ∧
      ∀ s < 2 * W + 3,
        B.NoInputClamp (B.runFrom start s) ∧
        (∀ i : Fin k, (B.runFrom start s).workTapePos i.castSucc = c.workTapePos i ∨
          (B.runFrom start s).workTapePos i.castSucc = c'.workTapePos i) ∧
        (1 : ℤ) + (recs.length * W : ℕ) ≤ (B.runFrom start s).workTapePos (Fin.last k) ∧
        (B.runFrom start s).workTapePos (Fin.last k) ≤ 1 + ((r :: recs).length * W : ℕ) := by
  let B := bennett73TMImpl M emptyAns
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  let W := histWidth k State
  have hW : 1 ≤ W := histWidth_pos k State
  let r : HistRecord k State := (q, c.inputSymbol, c.workTapeSymbols)
  let c' := Mbd.step c
  let q' := liveBdNext M emptyAns r
  let base : ℤ := 1 + (recs.length * W : ℕ)
  let top : ℤ := 1 + ((r :: recs).length * W : ℕ)
  let start := b73Cfg (some (.rev q'.val v)) c' (b73HistTape (r :: recs)) top []
  have htop_eq : top = base + (W : ℕ) := by
    simp only [top, base, List.length_cons]; push_cast; ring
  have hst1 : B.step start = b73Cfg (some (.swapCell v q' ⟨[], hW⟩ none)) c'
      (b73HistTape (r :: recs)) (base + ((W - 1 : ℕ) : ℤ)) [] := by
    rw [step_of_state (q := .rev q'.val v) rfl, b73_tr]
    dsimp only [bennett73Tr]
    rw [dite_eq_right q'.property, apply_histOnlyAction_b73Cfg]
    simp only [SignType.coe_neg_one,
      show top + (-1 : ℤ) = base + ((W - 1 : ℕ) : ℤ) by rw [htop_eq]; omega]
  let bs : FullBits W := ⟨encodeHist r, length_encodeHist r⟩
  obtain ⟨hpop_end, hpop_steps⟩ := b73_pop_bits M emptyAns c' q' v base bs W le_rfl
    (b73HistTape (r :: recs)) ⟨[], hW⟩ (by simp [W]) (fun j hj => b73HistTape_cons_mem recs r hj)
    (fun j h1 _ => by dsimp only [W] at h1; omega) hW
  have hpop_tape := b73HistTape_pop_eq recs r
  have hle_next : recs.length * histWidth k State ≤ (recs.length + 1) * histWidth k State :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨?_, fun s hs => ?_⟩
  · change B.runFrom start (2 * W + 3) = _
    rw [show 2 * W + 3 = 1 + (2 * W + 2) by omega, runFrom_add,
      show B.runFrom start 1 = B.step start by rw [runFrom, Function.iterate_one], hst1,
      runFrom_add, hpop_end, hpop_tape,
      show B.runFrom (b73Cfg (some (.decodePop v q' bs)) c' (b73HistTape recs) base []) 2 =
        B.step (B.step (b73Cfg (some (.decodePop v q' bs)) c' (b73HistTape recs) base [])) by
        rw [runFrom, Function.iterate_succ_apply', Function.iterate_one],
      b73_revStep_decode M emptyAns c q v recs hc_st hnc,
      b73_revStep_write M emptyAns c q v recs hc_st]
  · rcases s with _ | s
    · refine ⟨noInputClamp_of_zero_move (q := .rev q'.val v) rfl (by
          rw [b73_tr]; dsimp only [bennett73Tr]; rw [dite_eq_right q'.property]; rfl),
        fun i => Or.inr (by simp [runFrom, b73Cfg]),
        by simp only [runFrom, Function.iterate_zero_apply, b73Cfg, Fin.lastCases_last,
             List.length_cons]; exact_mod_cast (by omega :
             1 + recs.length * histWidth k State ≤ 1 + (recs.length + 1) * histWidth k State),
        by simp [runFrom, b73Cfg]⟩
    · rw [runFrom_succ_left, hst1]
      by_cases hs1 : s < 2 * W
      · obtain ⟨hnc_s, hwk_s, hlo_s, hhi_s⟩ := hpop_steps s hs1
        exact ⟨hnc_s, fun i => Or.inr (hwk_s i), hlo_s, by simpa only [← htop_eq] using hhi_s⟩
      · rw [show s = 2 * W + (s - 2 * W) by omega, runFrom_add, hpop_end, hpop_tape]
        exact b73_revStep_tail_inv M emptyAns c q v recs hc_st hnc (s - 2 * W) (by omega)

private theorem normalizeBoundaryTM_live_until_emitHalt {k : ℕ} {State : Type}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (input : List Bool) :
    ∀ m : ℕ,
      (∀ j < m, ¬ ∃ ans, ((normalizeBoundaryTMImpl M emptyAns).runFrom
          ((normalizeBoundaryTMImpl M emptyAns).initCfg input) j).state = some (.emitHalt ans)) →
      (∀ j ≤ m, ∃ q : BdStateImpl State,
        ((normalizeBoundaryTMImpl M emptyAns).runFrom
            ((normalizeBoundaryTMImpl M emptyAns).initCfg input) j).state = some q ∧
          ((normalizeBoundaryTMImpl M emptyAns).runFrom
            ((normalizeBoundaryTMImpl M emptyAns).initCfg input) j).output = []) := by
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  intro m
  induction m with
  | zero =>
    intro _ j hj
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    exact ⟨.init, rfl, rfl⟩
  | succ m ih =>
    intro hno j hj
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact ih (fun i hi => hno i (by omega)) j (Nat.lt_succ_iff.mp hlt)
    · obtain ⟨q, hq_st, hq_out⟩ := ih (fun i hi => hno i (by omega)) m le_rfl
      have hne : ¬ ∃ ans, q = .emitHalt ans := fun ⟨ans, heq⟩ =>
        hno m (Nat.lt_succ_self m) ⟨ans, by rw [hq_st, heq]⟩
      have hstep : Mbd.runFrom (Mbd.initCfg input) (m + 1) =
          (Mbd.tr q (Mbd.runFrom (Mbd.initCfg input) m).inputSymbol
            (Mbd.runFrom (Mbd.initCfg input) m).workTapeSymbols).apply
            (Mbd.runFrom (Mbd.initCfg input) m) := by
        rw [runFrom, Function.iterate_succ_apply', ← runFrom]
        exact step_of_state hq_st
      have hst_ne : (Mbd.tr q (Mbd.runFrom (Mbd.initCfg input) m).inputSymbol
          (Mbd.runFrom (Mbd.initCfg input) m).workTapeSymbols).state ≠ none := by
        intro hnone
        exact hne ((normalizeBoundaryTM_tr_halt_and_out_iff_impl M emptyAns _ _ _).1.mp hnone)
      cases hns : (Mbd.tr q (Mbd.runFrom (Mbd.initCfg input) m).inputSymbol
          (Mbd.runFrom (Mbd.initCfg input) m).workTapeSymbols).state with
      | none => exact absurd hns hst_ne
      | some q' =>
        have hout_none : (Mbd.tr q (Mbd.runFrom (Mbd.initCfg input) m).inputSymbol
            (Mbd.runFrom (Mbd.initCfg input) m).workTapeSymbols).output = none := by
          cases ho : (Mbd.tr q (Mbd.runFrom (Mbd.initCfg input) m).inputSymbol
              (Mbd.runFrom (Mbd.initCfg input) m).workTapeSymbols).output with
          | none => rfl
          | some b =>
            have hso : ((normalizeBoundaryTMImpl M emptyAns).tr q
                (Mbd.runFrom (Mbd.initCfg input) m).inputSymbol
                (Mbd.runFrom (Mbd.initCfg input) m).workTapeSymbols).output.isSome = true := by
              change (Mbd.tr q _ _).output.isSome = true
              rw [ho]; rfl
            exact absurd
              ((normalizeBoundaryTM_tr_halt_and_out_iff_impl M emptyAns _ _ _).2.mp hso) hne
        refine ⟨q', ?_, ?_⟩
        · rw [hstep, Action.apply_state, hns]
        · rw [hstep, Action.apply_output, hq_out, hout_none]; rfl

private theorem b73_boot {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (input : List Bool) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    B.runFrom (B.initCfg input) 2 =
      b73Cfg (some (.fwd .init false)) (Mbd.initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 [] ∧
    ∀ s < 2,
      B.NoInputClamp (B.runFrom (B.initCfg input) s) ∧
      (∀ i : Fin k, (B.runFrom (B.initCfg input) s).workTapePos i.castSucc = 0) ∧
      (0 : ℤ) ≤ (B.runFrom (B.initCfg input) s).workTapePos (Fin.last k) ∧
      (B.runFrom (B.initCfg input) s).workTapePos (Fin.last k) ≤ 1 := by
  let B := bennett73TMImpl M emptyAns
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  have hinit_eq : B.initCfg input =
      b73Cfg (some .boot) (Mbd.initCfg input) (fun _ => none) 0 [] := by
    apply Cfg.ext <;> try rfl
    · funext i z; induction i using Fin.lastCases <;> simp [b73Cfg, Cfg.init]
    · funext i; induction i using Fin.lastCases <;> simp [b73Cfg, Cfg.init]
  have h1 : B.runFrom (B.initCfg input) 1 =
      b73Cfg (some .bootMove) (Mbd.initCfg input)
        (b73HistTape (k := k) (State := State) []) 0 [] := by
    rw [runFrom, Function.iterate_one, step_of_state (q := .boot) rfl, b73_tr]
    have hwH : (B.initCfg input).workTapeSymbols (Fin.last k) = none := rfl
    dsimp only [bennett73Tr]
    rw [hwH, hinit_eq, apply_histOnlyAction_b73Cfg]
    simp only [cycleOptBool, SignType.coe_zero, add_zero, b73HistTape_nil]
  have h2 : B.runFrom (B.initCfg input) 2 =
      b73Cfg (some (.fwd .init false)) (Mbd.initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 [] := by
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, h1,
      step_of_state (q := .bootMove) rfl, b73_tr]
    simp only [bennett73Tr, apply_histOnlyAction_b73Cfg, SignType.coe_one, zero_add]
  refine ⟨h2, fun s hs => ?_⟩
  rcases s with _ | _ | s
  · refine ⟨noInputClamp_of_zero_move (q := .boot) rfl (by rw [b73_tr]; rfl),
      fun i => rfl, by simp [runFrom, Cfg.init], by simp [runFrom, Cfg.init]⟩
  · rw [h1]
    refine ⟨noInputClamp_of_zero_move (q := .bootMove) rfl (by rw [b73_tr]; rfl),
      fun i => by simp [b73Cfg, Cfg.init], by simp [b73Cfg], by simp [b73Cfg]⟩
  · omega

private theorem b73_finish_steps {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (input : List Bool) (v : Bool) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let start :=
      b73Cfg (some (.rev .init v)) (Mbd.initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 []
    B.runFrom start 1 =
      b73Cfg (some (.finishErase v)) (Mbd.initCfg input)
        (b73HistTape (k := k) (State := State) []) 0 [] ∧
    B.runFrom start 2 =
      b73Cfg (some (.finishHalt v)) (Mbd.initCfg input) (fun _ => none) 0 [] ∧
    B.runFrom start 3 =
      Cfg.mk none (Mbd.initCfg input).inputPos (fun _ _ => none) (fun _ => 0) [v] := by
  let B := bennett73TMImpl M emptyAns
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  let start := b73Cfg (some (.rev .init v)) (Mbd.initCfg input)
    (b73HistTape (k := k) (State := State) []) 1 []
  have h1 : B.runFrom start 1 = b73Cfg (some (.finishErase v)) (Mbd.initCfg input)
      (b73HistTape (k := k) (State := State) []) 0 [] := by
    rw [runFrom, Function.iterate_one, step_of_state (q := .rev .init v) rfl, b73_tr]
    simp only [bennett73Tr, ↓reduceDIte, start, apply_histOnlyAction_b73Cfg, SignType.coe_neg_one,
      add_neg_cancel]
  have h2 : B.runFrom start 2 =
      b73Cfg (some (.finishHalt v)) (Mbd.initCfg input) (fun _ => none) 0 [] := by
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, h1,
      step_of_state (q := .finishErase v) rfl, b73_tr]
    have hwH : (b73Cfg (some (.finishErase v)) (Mbd.initCfg input)
        (b73HistTape (k := k) (State := State) []) 0 []).workTapeSymbols (Fin.last k) =
        some true := by
      simp [Cfg.workTapeSymbols, b73Cfg, b73HistTape_nil]
    dsimp only [bennett73Tr]
    rw [hwH, apply_histOnlyAction_b73Cfg]
    simp only [cycleOptBoolInv, SignType.coe_zero, add_zero, b73HistTape_nil]
    congr 1; funext z; simp [Function.update]
  refine ⟨h1, h2, ?_⟩
  rw [runFrom, Function.iterate_succ_apply', ← runFrom, h2,
    step_of_state (q := .finishHalt v) rfl, b73_tr]
  dsimp only [bennett73Tr]
  refine Cfg.ext rfl (by simp [Action.apply_inputPos, b73Cfg]) ?_ ?_
    (by simp [Action.apply_output, b73Cfg])
  · funext i z; rw [Action.apply_workTapes_eq_ite]
    induction i using Fin.lastCases <;> simp [b73Cfg, Cfg.init]
  · funext i; induction i using Fin.lastCases <;>
      simp [Action.apply_workTapePos, b73Cfg, Cfg.init]

private theorem b73_finish {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (input : List Bool) (v : Bool) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let start :=
      b73Cfg (some (.rev .init v)) (Mbd.initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 []
    B.runFrom start 3 =
      Cfg.mk none (Mbd.initCfg input).inputPos (fun _ _ => none) (fun _ => 0) [v] ∧
    ∀ s < 3,
      B.NoInputClamp (B.runFrom start s) ∧
      (∀ i : Fin k, (B.runFrom start s).workTapePos i.castSucc = 0) ∧
      (0 : ℤ) ≤ (B.runFrom start s).workTapePos (Fin.last k) ∧
      (B.runFrom start s).workTapePos (Fin.last k) ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := b73_finish_steps M emptyAns input v
  refine ⟨h3, fun s hs => ?_⟩
  rcases s with _ | _ | _ | s
  · refine ⟨noInputClamp_of_zero_move (q := .rev .init v) rfl (by
        rw [b73_tr]; dsimp only [bennett73Tr]; rw [dite_eq_left rfl]; rfl),
      fun i => by simp [runFrom, b73Cfg, Cfg.init],
      by simp [runFrom, b73Cfg], by simp [runFrom, b73Cfg]⟩
  · rw [h1]
    refine ⟨noInputClamp_of_zero_move (q := .finishErase v) rfl (by rw [b73_tr]; rfl),
      fun i => by simp [b73Cfg, Cfg.init], by simp [b73Cfg], by simp [b73Cfg]⟩
  · rw [h2]
    refine ⟨noInputClamp_of_zero_move (q := .finishHalt v) rfl (by rw [b73_tr]; rfl),
      fun i => by simp [b73Cfg, Cfg.init], by simp [b73Cfg], by simp [b73Cfg]⟩
  · omega

private theorem b73_step_workTapePos_mem {k : ℕ} {Symbol State : Type*}
    {M : MultiTapeTM k Symbol State} {input : List Symbol} {m : ℕ} {i : Fin k} {z : ℤ}
    (h : z = (M.runFrom (M.initCfg input) m).workTapePos i ∨
      z = (M.step (M.runFrom (M.initCfg input) m)).workTapePos i) :
    ∃ j ≤ m + 1, z = (M.runFrom (M.initCfg input) j).workTapePos i := by
  rcases h with h1 | h2
  · exact ⟨m, Nat.le_succ m, h1⟩
  · exact ⟨m + 1, le_rfl, by rw [runFrom, Function.iterate_succ_apply', ← runFrom]; exact h2⟩

private theorem b73_fwd_step_extend {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (input : List Bool) {m : ℕ}
    {recs : List (HistRecord k State)} {qLive : LiveBd State}
    (hlen : recs.length = m)
    (hqm_st : ((normalizeBoundaryTMImpl M emptyAns).runFrom
      ((normalizeBoundaryTMImpl M emptyAns).initCfg input) m).state = some qLive.val)
    (hqm_out : ((normalizeBoundaryTMImpl M emptyAns).runFrom
      ((normalizeBoundaryTMImpl M emptyAns).initCfg input) m).output = [])
    (hfwd_end : (bennett73TMImpl M emptyAns).runFrom
      (b73Cfg (some (.fwd .init false)) ((normalizeBoundaryTMImpl M emptyAns).initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 []) (m * (2 * histWidth k State + 2)) =
      b73Cfg (some (.fwd qLive.val false)) ((normalizeBoundaryTMImpl M emptyAns).runFrom
        ((normalizeBoundaryTMImpl M emptyAns).initCfg input) m)
        (b73HistTape recs) (1 + (m * histWidth k State : ℕ)) [])
    (hfwd_steps : ∀ s < m * (2 * histWidth k State + 2),
      let cfg := (bennett73TMImpl M emptyAns).runFrom
        (b73Cfg (some (.fwd .init false)) ((normalizeBoundaryTMImpl M emptyAns).initCfg input)
          (b73HistTape (k := k) (State := State) []) 1 []) s
      (bennett73TMImpl M emptyAns).NoInputClamp cfg ∧
      (∀ i : Fin k, ∃ j ≤ m, cfg.workTapePos i.castSucc =
        ((normalizeBoundaryTMImpl M emptyAns).runFrom
          ((normalizeBoundaryTMImpl M emptyAns).initCfg input) j).workTapePos i) ∧
      (1 : ℤ) ≤ cfg.workTapePos (Fin.last k) ∧
      cfg.workTapePos (Fin.last k) ≤ 1 + (m * histWidth k State : ℕ)) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let W := histWidth k State
    let c_m := Mbd.runFrom (Mbd.initCfg input) m
    let r : HistRecord k State := (qLive, c_m.inputSymbol, c_m.workTapeSymbols)
    let q' := liveBdNext M emptyAns r
    (Mbd.runFrom (Mbd.initCfg input) (m + 1)).state = some q'.val ∧
    B.runFrom (b73Cfg (some (.fwd .init false)) (Mbd.initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 []) ((m + 1) * (2 * W + 2)) =
      b73Cfg (some (.fwd q'.val false)) (Mbd.runFrom (Mbd.initCfg input) (m + 1))
        (b73HistTape (r :: recs)) (1 + ((m + 1) * W : ℕ)) [] ∧
    ∀ s < (m + 1) * (2 * W + 2),
      let cfg := B.runFrom (b73Cfg (some (.fwd .init false)) (Mbd.initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 []) s
      B.NoInputClamp cfg ∧
      (∀ i : Fin k, ∃ j ≤ m + 1, cfg.workTapePos i.castSucc =
        (Mbd.runFrom (Mbd.initCfg input) j).workTapePos i) ∧
      (1 : ℤ) ≤ cfg.workTapePos (Fin.last k) ∧
      cfg.workTapePos (Fin.last k) ≤ 1 + ((m + 1) * W : ℕ) := by
  subst hlen
  intro B Mbd W c_m r q'
  have hc_succ : Mbd.runFrom (Mbd.initCfg input) (recs.length + 1) = Mbd.step c_m := by
    rw [runFrom, Function.iterate_succ_apply', ← runFrom]
  obtain ⟨hc'_st, _, hstep_end, hstep_all⟩ := b73_fwdStep M emptyAns c_m qLive false recs hqm_st
    hqm_out (normalizeBoundaryTM_noInputClamp_impl M emptyAns input recs.length)
  refine ⟨by rw [hc_succ]; exact hc'_st, ?_, fun s hs => ?_⟩
  · rw [Nat.succ_mul, runFrom_add, hfwd_end, hstep_end, ← hc_succ]
    rfl
  · by_cases hlt : s < recs.length * (2 * W + 2)
    · obtain ⟨hnc_s, hwk_s, hlo_s, hhi_s⟩ := hfwd_steps s hlt
      refine ⟨hnc_s, fun i => let ⟨j, hj, hp⟩ := hwk_s i; ⟨j, by omega, hp⟩, hlo_s,
        hhi_s.trans (Int.add_le_add_left (Int.ofNat_le.mpr
          (Nat.mul_le_mul_right W (Nat.le_succ _))) 1)⟩
    · rw [show s = recs.length * (2 * W + 2) + (s - recs.length * (2 * W + 2)) by omega,
        runFrom_add, hfwd_end]
      have hs' : s - recs.length * (2 * W + 2) < 2 * W + 2 := by rw [Nat.succ_mul] at hs; omega
      obtain ⟨hnc_s, hwk_s, hlo_s, hhi_s⟩ := hstep_all _ hs'
      exact ⟨hnc_s, fun i => b73_step_workTapePos_mem (hwk_s i),
        (by omega : (1 : ℤ) ≤ 1 + (recs.length * W : ℕ)).trans hlo_s, hhi_s⟩

private theorem b73_rev_step_extend {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (input : List Bool) {m : ℕ}
    {recs : List (HistRecord k State)} {qLive : LiveBd State} (v : Bool)
    (hlen : recs.length = m)
    (hqm_st : ((normalizeBoundaryTMImpl M emptyAns).runFrom
      ((normalizeBoundaryTMImpl M emptyAns).initCfg input) m).state = some qLive.val)
    (hqm_out : ((normalizeBoundaryTMImpl M emptyAns).runFrom
      ((normalizeBoundaryTMImpl M emptyAns).initCfg input) m).output = [])
    (hrev_m_end : (bennett73TMImpl M emptyAns).runFrom
      (b73Cfg (some (.rev qLive.val v)) ((normalizeBoundaryTMImpl M emptyAns).runFrom
        ((normalizeBoundaryTMImpl M emptyAns).initCfg input) m)
        (b73HistTape recs) (1 + (m * histWidth k State : ℕ)) []) (m * (2 * histWidth k State + 3)) =
      b73Cfg (some (.rev .init v)) ((normalizeBoundaryTMImpl M emptyAns).initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 [])
    (hrev_m_steps : ∀ s < m * (2 * histWidth k State + 3),
      let cfg := (bennett73TMImpl M emptyAns).runFrom
        (b73Cfg (some (.rev qLive.val v)) ((normalizeBoundaryTMImpl M emptyAns).runFrom
          ((normalizeBoundaryTMImpl M emptyAns).initCfg input) m)
          (b73HistTape recs) (1 + (m * histWidth k State : ℕ)) []) s
      (bennett73TMImpl M emptyAns).NoInputClamp cfg ∧
      (∀ i : Fin k, ∃ j ≤ m, cfg.workTapePos i.castSucc =
        ((normalizeBoundaryTMImpl M emptyAns).runFrom
          ((normalizeBoundaryTMImpl M emptyAns).initCfg input) j).workTapePos i) ∧
      (1 : ℤ) ≤ cfg.workTapePos (Fin.last k) ∧
      cfg.workTapePos (Fin.last k) ≤ 1 + (m * histWidth k State : ℕ)) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let W := histWidth k State
    let c_m := Mbd.runFrom (Mbd.initCfg input) m
    let r : HistRecord k State := (qLive, c_m.inputSymbol, c_m.workTapeSymbols)
    let q' := liveBdNext M emptyAns r
    B.runFrom (b73Cfg (some (.rev q'.val v)) (Mbd.runFrom (Mbd.initCfg input) (m + 1))
        (b73HistTape (r :: recs)) (1 + ((m + 1) * W : ℕ)) []) ((m + 1) * (2 * W + 3)) =
      b73Cfg (some (.rev .init v)) (Mbd.initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 [] ∧
    ∀ s < (m + 1) * (2 * W + 3),
      let cfg := B.runFrom (b73Cfg (some (.rev q'.val v)) (Mbd.runFrom (Mbd.initCfg input) (m + 1))
        (b73HistTape (r :: recs)) (1 + ((m + 1) * W : ℕ)) []) s
      B.NoInputClamp cfg ∧
      (∀ i : Fin k, ∃ j ≤ m + 1, cfg.workTapePos i.castSucc =
        (Mbd.runFrom (Mbd.initCfg input) j).workTapePos i) ∧
      (1 : ℤ) ≤ cfg.workTapePos (Fin.last k) ∧
      cfg.workTapePos (Fin.last k) ≤ 1 + ((m + 1) * W : ℕ) := by
  subst hlen
  intro B Mbd W c_m r q'
  have hc_succ : Mbd.runFrom (Mbd.initCfg input) (recs.length + 1) = Mbd.step c_m := by
    rw [runFrom, Function.iterate_succ_apply', ← runFrom]
  obtain ⟨hstep_end, hstep_all⟩ := b73_revStep M emptyAns c_m qLive v recs hqm_st hqm_out
    (normalizeBoundaryTM_noInputClamp_impl M emptyAns input recs.length)
  refine ⟨?_, fun s hs => ?_⟩
  · rw [Nat.succ_mul recs.length (2 * W + 3),
      Nat.add_comm (recs.length * (2 * W + 3)) (2 * W + 3), runFrom_add, hc_succ]
    exact (congrArg (fun x => B.runFrom x (recs.length * (2 * W + 3))) hstep_end).trans hrev_m_end
  · by_cases hlt : s < 2 * W + 3
    · rw [hc_succ]
      obtain ⟨hnc_s, hwk_s, hlo_s, hhi_s⟩ := hstep_all s hlt
      exact ⟨hnc_s, fun i => b73_step_workTapePos_mem (hwk_s i),
        (by omega : (1 : ℤ) ≤ 1 + (recs.length * W : ℕ)).trans hlo_s, hhi_s⟩
    · rw [show s = (2 * W + 3) + (s - (2 * W + 3)) by omega, runFrom_add, hc_succ,
        show (recs.length + 1) * W = (r :: recs).length * W from rfl, hstep_end]
      have hs' : s - (2 * W + 3) < recs.length * (2 * W + 3) := by rw [Nat.succ_mul] at hs; omega
      obtain ⟨hnc_s, hwk_s, hlo_s, hhi_s⟩ := hrev_m_steps _ hs'
      exact ⟨hnc_s, fun i => let ⟨j, hj, hp⟩ := hwk_s i; ⟨j, by omega, hp⟩, hlo_s,
        hhi_s.trans (Int.add_le_add_left (Int.ofNat_le.mpr
          (Nat.mul_le_mul_right W (Nat.le_succ _))) 1)⟩

private theorem b73_fwd_rev_steps {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (input : List Bool) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let W := histWidth k State
    let h0 := b73HistTape (k := k) (State := State) []
    ∀ m : ℕ,
      (∀ j < m, ¬ ∃ ans, (Mbd.runFrom (Mbd.initCfg input) j).state = some (.emitHalt ans)) →
      ∃ (recs : List (HistRecord k State)) (q_m : BdStateImpl State),
        recs.length = m ∧
        (Mbd.runFrom (Mbd.initCfg input) m).state = some q_m ∧
        B.runFrom (b73Cfg (some (.fwd .init false)) (Mbd.initCfg input) h0 1 [])
          (m * (2 * W + 2)) =
          b73Cfg (some (.fwd q_m false)) (Mbd.runFrom (Mbd.initCfg input) m)
            (b73HistTape recs) (1 + (m * W : ℕ)) [] ∧
        (∀ s < m * (2 * W + 2),
          let cfg := B.runFrom
            (b73Cfg (some (.fwd .init false)) (Mbd.initCfg input) h0 1 []) s
          B.NoInputClamp cfg ∧
          (∀ i : Fin k, ∃ j ≤ m, cfg.workTapePos i.castSucc =
            (Mbd.runFrom (Mbd.initCfg input) j).workTapePos i) ∧
          (1 : ℤ) ≤ cfg.workTapePos (Fin.last k) ∧
          cfg.workTapePos (Fin.last k) ≤ 1 + (m * W : ℕ)) ∧
        ∀ v : Bool,
          B.runFrom
            (b73Cfg (some (.rev q_m v)) (Mbd.runFrom (Mbd.initCfg input) m)
              (b73HistTape recs) (1 + (m * W : ℕ)) [])
            (m * (2 * W + 3)) =
            b73Cfg (some (.rev .init v)) (Mbd.initCfg input) h0 1 [] ∧
          ∀ s < m * (2 * W + 3),
            let cfg := B.runFrom
              (b73Cfg (some (.rev q_m v)) (Mbd.runFrom (Mbd.initCfg input) m)
                (b73HistTape recs) (1 + (m * W : ℕ)) []) s
            B.NoInputClamp cfg ∧
            (∀ i : Fin k, ∃ j ≤ m, cfg.workTapePos i.castSucc =
              (Mbd.runFrom (Mbd.initCfg input) j).workTapePos i) ∧
            (1 : ℤ) ≤ cfg.workTapePos (Fin.last k) ∧
            cfg.workTapePos (Fin.last k) ≤ 1 + (m * W : ℕ) := by
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  dsimp only
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨[], .init, rfl, rfl, by simp [runFrom], fun _ hs => by simp at hs,
      fun _ => ⟨by simp [runFrom], fun _ hs => by simp at hs⟩⟩
  | succ m ih =>
    intro hno
    obtain ⟨recs, q_m, hlen, hqm_st, hfwd_end, hfwd_steps, hrev⟩ :=
      ih (fun j hj => hno j (by omega))
    obtain ⟨q_m', hqm_st', hqm_out⟩ :=
      normalizeBoundaryTM_live_until_emitHalt M emptyAns input (m + 1) hno m (Nat.le_succ m)
    obtain rfl : q_m = q_m' := Option.some.inj (hqm_st.symm.trans hqm_st')
    let qLive : LiveBd State :=
      ⟨q_m, fun ans h => hno m (Nat.lt_succ_self m) ⟨ans, by rw [hqm_st, h]⟩⟩
    let c_m := Mbd.runFrom (Mbd.initCfg input) m
    let r : HistRecord k State := (qLive, c_m.inputSymbol, c_m.workTapeSymbols)
    let q' := liveBdNext M emptyAns r
    obtain ⟨hq'_st, hfwd_next_end, hfwd_next_steps⟩ :=
      b73_fwd_step_extend (qLive := qLive) M emptyAns input hlen hqm_st hqm_out hfwd_end hfwd_steps
    refine ⟨r :: recs, q'.val, by simp [hlen], hq'_st, hfwd_next_end, hfwd_next_steps, fun v => ?_⟩
    obtain ⟨hrev_m_end, hrev_m_steps⟩ := hrev v
    exact b73_rev_step_extend (qLive := qLive) M emptyAns input v hlen hqm_st hqm_out
      hrev_m_end hrev_m_steps

private theorem b73_halting_trace_run {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (input : List Bool)
    {m₀ : ℕ} {ans : Bool} {recs : List (HistRecord k State)}
    (hfwd_end : (bennett73TMImpl M emptyAns).runFrom
      (b73Cfg (some (.fwd .init false)) ((normalizeBoundaryTMImpl M emptyAns).initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 []) (m₀ * (2 * histWidth k State + 2)) =
      b73Cfg (some (.fwd (.emitHalt ans) false)) ((normalizeBoundaryTMImpl M emptyAns).runFrom
        ((normalizeBoundaryTMImpl M emptyAns).initCfg input) m₀)
        (b73HistTape recs) (1 + (m₀ * histWidth k State : ℕ)) [])
    (hrev_end : (bennett73TMImpl M emptyAns).runFrom
      (b73Cfg (some (.rev (.emitHalt ans) ans)) ((normalizeBoundaryTMImpl M emptyAns).runFrom
        ((normalizeBoundaryTMImpl M emptyAns).initCfg input) m₀)
        (b73HistTape recs) (1 + (m₀ * histWidth k State : ℕ)) [])
      (m₀ * (2 * histWidth k State + 3)) =
      b73Cfg (some (.rev .init ans)) ((normalizeBoundaryTMImpl M emptyAns).initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 []) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let W := histWidth k State
    let s1 := 2 + m₀ * (2 * W + 2)
    let s2 := s1 + 1
    let s3 := s2 + m₀ * (2 * W + 3)
    B.runFrom (B.initCfg input) s2 =
      b73Cfg (some (.rev (.emitHalt ans) ans)) (Mbd.runFrom (Mbd.initCfg input) m₀)
        (b73HistTape recs) (1 + (m₀ * W : ℕ)) [] ∧
    B.runFrom (B.initCfg input) s3 =
      b73Cfg (some (.rev .init ans)) (Mbd.initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 [] ∧
    B.runFrom (B.initCfg input) ((4 * W + 5) * m₀ + 6) =
      Cfg.mk none (Mbd.initCfg input).inputPos (fun _ _ => none) (fun _ => 0) [ans] := by
  let B := bennett73TMImpl M emptyAns
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  let W := histWidth k State
  obtain ⟨hboot_end, _⟩ := b73_boot M emptyAns input
  obtain ⟨hfin_end, _⟩ := b73_finish M emptyAns input ans
  have hturn : B.step
      (b73Cfg (some (.fwd (.emitHalt ans) false)) (Mbd.runFrom (Mbd.initCfg input) m₀)
        (b73HistTape recs) (1 + (m₀ * W : ℕ)) []) =
      b73Cfg (some (.rev (.emitHalt ans) ans)) (Mbd.runFrom (Mbd.initCfg input) m₀)
        (b73HistTape recs) (1 + (m₀ * W : ℕ)) [] := by
    rw [step_of_state (q := .fwd (.emitHalt ans) false) rfl, b73_tr]
    dsimp only [bennett73Tr]
    rw [dite_eq_left ⟨ans, rfl⟩, apply_moveOnlyAction_b73Cfg]
    apply Cfg.ext <;> simp [b73Cfg]
  have hs2 : B.runFrom (B.initCfg input) (2 + m₀ * (2 * W + 2) + 1) =
      b73Cfg (some (.rev (.emitHalt ans) ans)) (Mbd.runFrom (Mbd.initCfg input) m₀)
        (b73HistTape recs) (1 + (m₀ * W : ℕ)) [] := by
    rw [runFrom_add, runFrom_add, hboot_end, hfwd_end,
      show B.runFrom _ 1 = B.step _ by rw [runFrom, Function.iterate_one], hturn]
  have hs3 : B.runFrom (B.initCfg input) (2 + m₀ * (2 * W + 2) + 1 + m₀ * (2 * W + 3)) =
      b73Cfg (some (.rev .init ans)) (Mbd.initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 [] := by
    rw [runFrom_add, hs2, hrev_end]
  refine ⟨hs2, hs3, ?_⟩
  rw [show (4 * W + 5) * m₀ + 6 = (2 + m₀ * (2 * W + 2) + 1 + m₀ * (2 * W + 3)) + 3 by ring,
    runFrom_add, hs3, hfin_end]

private theorem b73_halting_trace_bounds {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (input : List Bool)
    {m₀ : ℕ} {ans : Bool} {recs : List (HistRecord k State)}
    (hfwd_end : (bennett73TMImpl M emptyAns).runFrom
      (b73Cfg (some (.fwd .init false)) ((normalizeBoundaryTMImpl M emptyAns).initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 []) (m₀ * (2 * histWidth k State + 2)) =
      b73Cfg (some (.fwd (.emitHalt ans) false)) ((normalizeBoundaryTMImpl M emptyAns).runFrom
        ((normalizeBoundaryTMImpl M emptyAns).initCfg input) m₀)
        (b73HistTape recs) (1 + (m₀ * histWidth k State : ℕ)) [])
    (hfwd_steps : ∀ s < m₀ * (2 * histWidth k State + 2),
      let cfg := (bennett73TMImpl M emptyAns).runFrom
        (b73Cfg (some (.fwd .init false)) ((normalizeBoundaryTMImpl M emptyAns).initCfg input)
          (b73HistTape (k := k) (State := State) []) 1 []) s
      (bennett73TMImpl M emptyAns).NoInputClamp cfg ∧
      (∀ i : Fin k, ∃ j ≤ m₀, cfg.workTapePos i.castSucc =
        ((normalizeBoundaryTMImpl M emptyAns).runFrom
          ((normalizeBoundaryTMImpl M emptyAns).initCfg input) j).workTapePos i) ∧
      (1 : ℤ) ≤ cfg.workTapePos (Fin.last k) ∧
      cfg.workTapePos (Fin.last k) ≤ 1 + (m₀ * histWidth k State : ℕ))
    (hrev_end : (bennett73TMImpl M emptyAns).runFrom
      (b73Cfg (some (.rev (.emitHalt ans) ans)) ((normalizeBoundaryTMImpl M emptyAns).runFrom
        ((normalizeBoundaryTMImpl M emptyAns).initCfg input) m₀)
        (b73HistTape recs) (1 + (m₀ * histWidth k State : ℕ)) [])
      (m₀ * (2 * histWidth k State + 3)) =
      b73Cfg (some (.rev .init ans)) ((normalizeBoundaryTMImpl M emptyAns).initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 [])
    (hrev_steps : ∀ s < m₀ * (2 * histWidth k State + 3),
      let cfg := (bennett73TMImpl M emptyAns).runFrom
        (b73Cfg (some (.rev (.emitHalt ans) ans)) ((normalizeBoundaryTMImpl M emptyAns).runFrom
          ((normalizeBoundaryTMImpl M emptyAns).initCfg input) m₀)
          (b73HistTape recs) (1 + (m₀ * histWidth k State : ℕ)) []) s
      (bennett73TMImpl M emptyAns).NoInputClamp cfg ∧
      (∀ i : Fin k, ∃ j ≤ m₀, cfg.workTapePos i.castSucc =
        ((normalizeBoundaryTMImpl M emptyAns).runFrom
          ((normalizeBoundaryTMImpl M emptyAns).initCfg input) j).workTapePos i) ∧
      (1 : ℤ) ≤ cfg.workTapePos (Fin.last k) ∧
      cfg.workTapePos (Fin.last k) ≤ 1 + (m₀ * histWidth k State : ℕ)) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let W := histWidth k State
    let T := (4 * W + 5) * m₀ + 6
    ∀ u ≤ T,
      B.NoInputClamp (B.runFrom (B.initCfg input) u) ∧
      (∀ i : Fin k, ∃ j ≤ m₀, (B.runFrom (B.initCfg input) u).workTapePos i.castSucc =
        (Mbd.runFrom (Mbd.initCfg input) j).workTapePos i) ∧
      (0 : ℤ) ≤ (B.runFrom (B.initCfg input) u).workTapePos (Fin.last k) ∧
      (B.runFrom (B.initCfg input) u).workTapePos (Fin.last k) ≤ 1 + (m₀ * W : ℕ) := by
  let B := bennett73TMImpl M emptyAns
  let W := histWidth k State
  obtain ⟨hboot_end, hboot_steps⟩ := b73_boot M emptyAns input
  obtain ⟨_, hfin_steps⟩ := b73_finish M emptyAns input ans
  obtain ⟨hs2_run, hs3_run, hrun_T⟩ := b73_halting_trace_run M emptyAns input hfwd_end hrev_end
  let s1 := 2 + m₀ * (2 * W + 2)
  let s2 := s1 + 1
  let s3 := s2 + m₀ * (2 * W + 3)
  let T := (4 * W + 5) * m₀ + 6
  have hT_eq : T = s3 + 3 := by dsimp only [T, s3, s2, s1]; ring
  dsimp only
  intro u hu
  by_cases hu0 : u < 2
  · obtain ⟨hnc, hwk, hlo, hhi⟩ := hboot_steps u hu0
    exact ⟨hnc, fun i => ⟨0, Nat.zero_le _, hwk i⟩, hlo, hhi.trans (by omega)⟩
  · by_cases hu1 : u < s1
    · rw [show u = 2 + (u - 2) by omega, runFrom_add, hboot_end]
      obtain ⟨hnc, hwk, hlo, hhi⟩ := hfwd_steps (u - 2) (by dsimp only [s1, W] at hu1; omega)
      exact ⟨hnc, hwk, (by omega : (0 : ℤ) ≤ 1).trans hlo, hhi⟩
    · by_cases hu2 : u = s1
      · rw [hu2]
        dsimp only [s1]
        rw [runFrom_add, hboot_end, hfwd_end]
        refine ⟨noInputClamp_of_zero_move (q := .fwd (.emitHalt ans) false) rfl (by
            rw [b73_tr]; dsimp only [bennett73Tr]; rw [dite_eq_left ⟨ans, rfl⟩]; rfl),
          fun i => ⟨m₀, le_rfl, by simp only [b73Cfg, Fin.lastCases_castSucc]⟩,
          by simp only [b73Cfg, Fin.lastCases_last]; omega,
          by simp only [b73Cfg, Fin.lastCases_last]; exact le_rfl⟩
      · by_cases hu3 : u < s3
        · rw [show u = s2 + (u - s2) by dsimp only [s2] at *; omega, runFrom_add, hs2_run]
          obtain ⟨hnc, hwk, hlo, hhi⟩ :=
            hrev_steps (u - s2) (by dsimp only [s3, s2, W] at hu3; omega)
          exact ⟨hnc, hwk, (by omega : (0 : ℤ) ≤ 1).trans hlo, hhi⟩
        · by_cases hu4 : u < T
          · rw [show u = s3 + (u - s3) by omega, runFrom_add, hs3_run]
            obtain ⟨hnc, hwk, hlo, hhi⟩ := hfin_steps (u - s3) (by omega)
            exact ⟨hnc, fun i => ⟨0, Nat.zero_le _, hwk i⟩, hlo, hhi.trans (by omega)⟩
          · obtain rfl : u = T := Nat.le_antisymm hu (Nat.not_lt.mp hu4)
            rw [hrun_T]
            exact ⟨trivial, fun i => ⟨0, Nat.zero_le _, rfl⟩, le_rfl,
              show (0 : ℤ) ≤ 1 + (m₀ * W : ℕ) by omega⟩

private theorem b73_halting_trace {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (input : List Bool)
    {m₀ : ℕ} {ans : Bool}
    (hno : ∀ j < m₀, ¬ ∃ a,
      ((normalizeBoundaryTMImpl M emptyAns).runFrom
        ((normalizeBoundaryTMImpl M emptyAns).initCfg input) j).state = some (.emitHalt a))
    (hans : ((normalizeBoundaryTMImpl M emptyAns).runFrom
      ((normalizeBoundaryTMImpl M emptyAns).initCfg input) m₀).state = some (.emitHalt ans)) :
    let B := bennett73TMImpl M emptyAns
    let Mbd := normalizeBoundaryTMImpl M emptyAns
    let W := histWidth k State
    let T := (4 * W + 5) * m₀ + 6
    B.runFrom (B.initCfg input) T =
      Cfg.mk none (Mbd.initCfg input).inputPos (fun _ _ => none) (fun _ => 0) [ans] ∧
    (∀ u, B.NoInputClamp (B.runFrom (B.initCfg input) u)) ∧
    (∀ u ≤ T,
      (∀ i : Fin k, ∃ j ≤ m₀, (B.runFrom (B.initCfg input) u).workTapePos i.castSucc =
        (Mbd.runFrom (Mbd.initCfg input) j).workTapePos i) ∧
      (0 : ℤ) ≤ (B.runFrom (B.initCfg input) u).workTapePos (Fin.last k) ∧
      (B.runFrom (B.initCfg input) u).workTapePos (Fin.last k) ≤ 1 + (m₀ * W : ℕ)) := by
  let B := bennett73TMImpl M emptyAns
  let W := histWidth k State
  obtain ⟨recs, q_m, _, hqm_st, hfwd_end, hfwd_steps, hrev⟩ :=
    b73_fwd_rev_steps M emptyAns input m₀ hno
  obtain rfl : q_m = .emitHalt ans := Option.some.inj (hqm_st.symm.trans hans)
  obtain ⟨hrev_end, hrev_steps⟩ := hrev ans
  obtain ⟨_, _, hrun_T⟩ := b73_halting_trace_run M emptyAns input hfwd_end hrev_end
  have hbounds := b73_halting_trace_bounds M emptyAns input hfwd_end hfwd_steps hrev_end hrev_steps
  let T := (4 * W + 5) * m₀ + 6
  refine ⟨hrun_T, fun u => ?_, fun u hu => (hbounds u hu).2⟩
  by_cases hu : u ≤ T
  · exact (hbounds u hu).1
  · rw [runFrom_eq_of_halt B _ (by omega : T ≤ u)
      (by change (B.runFrom (B.initCfg input) T).state = none; rw [hrun_T]), hrun_T]
    trivial

/-- `bennett73TM M emptyAns` is unconditionally globally reversible for every binary `MultiTapeTM`
`M` and empty-input answer `emptyAns` [Bennett1973]. -/
private theorem bennett73TM_isReversible_impl {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    (bennett73TMImpl M emptyAns).IsReversible := by
  classical
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  refine bennett73TM_isReversible_of_noClamp M emptyAns fun input u => ?_
  by_cases hex : ∃ m, ∃ ans, (Mbd.runFrom (Mbd.initCfg input) m).state = some (.emitHalt ans)
  · set m₀ := Nat.find hex with hm₀_def
    have hno : ∀ j < m₀, ¬ ∃ ans, (Mbd.runFrom (Mbd.initCfg input) j).state =
        some (.emitHalt ans) := fun j hj => Nat.find_min hex hj
    obtain ⟨ans, hans⟩ := Nat.find_spec hex
    rw [← hm₀_def] at hans
    exact (b73_halting_trace M emptyAns input hno hans).2.1 u
  · obtain ⟨hboot_end, hboot_steps⟩ := b73_boot M emptyAns input
    by_cases hu0 : u < 2
    · exact (hboot_steps u hu0).1
    · have hno : ∀ j < u + 1, ¬ ∃ ans, (Mbd.runFrom (Mbd.initCfg input) j).state =
          some (.emitHalt ans) := fun j _ h => hex ⟨j, h⟩
      obtain ⟨_, _, _, _, _, hfwd_steps, _⟩ := b73_fwd_rev_steps M emptyAns input (u + 1) hno
      rw [show u = 2 + (u - 2) by omega, runFrom_add, hboot_end]
      have hW : 1 ≤ histWidth k State := histWidth_pos k State
      have hsub : u - 2 ≤ u := Nat.sub_le u 2
      exact (hfwd_steps (u - 2) (by nlinarith)).1

private theorem normalizeBoundaryTM_first_emitHalt {k : ℕ} {State : Type}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool} {b : Bool} {t s : ℕ}
    (hMbd_comp : (normalizeBoundaryTMImpl M emptyAns).ComputesInTimeAndSpace input [b]
      (2 * t + 3) s) :
    ∃ m₀ ≤ 2 * t + 2,
      (∀ j < m₀, ¬ ∃ a, ((normalizeBoundaryTMImpl M emptyAns).runFrom
        ((normalizeBoundaryTMImpl M emptyAns).initCfg input) j).state = some (.emitHalt a)) ∧
      ((normalizeBoundaryTMImpl M emptyAns).runFrom
        ((normalizeBoundaryTMImpl M emptyAns).initCfg input) m₀).state = some (.emitHalt b) := by
  classical
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  have hMbd_halt : (Mbd.runFrom (Mbd.initCfg input) (2 * t + 3)).Halted :=
    hMbd_comp.2.1 (MultiTapeNTM.ComputationPath.ofDeterministic Mbd input (2 * t + 3)) le_rfl
  have hex : ∃ m, ∃ ans, (Mbd.runFrom (Mbd.initCfg input) m).state = some (.emitHalt ans) := by
    by_contra hno_ex
    obtain ⟨q, hq, _⟩ := normalizeBoundaryTM_live_until_emitHalt M emptyAns input (2 * t + 3)
      (fun j _ h => hno_ex ⟨j, h⟩) (2 * t + 3) le_rfl
    have hnone : (Mbd.runFrom (Mbd.initCfg input) (2 * t + 3)).state = none := hMbd_halt
    rw [show Mbd = normalizeBoundaryTMImpl M emptyAns from rfl, hq] at hnone
    cases hnone
  set m₀ := Nat.find hex with hm₀_def
  have hno : ∀ j < m₀, ¬ ∃ ans, (Mbd.runFrom (Mbd.initCfg input) j).state =
      some (.emitHalt ans) := fun j hj => Nat.find_min hex hj
  obtain ⟨ans, hans⟩ := Nat.find_spec hex
  rw [← hm₀_def] at hans
  have hm₀_lt : m₀ < 2 * t + 3 := by
    by_contra hge
    obtain ⟨q, hq, _⟩ :=
      normalizeBoundaryTM_live_until_emitHalt M emptyAns input m₀ hno (2 * t + 3) (by omega)
    have hnone : (Mbd.runFrom (Mbd.initCfg input) (2 * t + 3)).state = none := hMbd_halt
    rw [show Mbd = normalizeBoundaryTMImpl M emptyAns from rfl, hq] at hnone
    cases hnone
  have hMbd_halt_m₀ : (Mbd.runFrom (Mbd.initCfg input) (m₀ + 1)).Halted ∧
      (Mbd.runFrom (Mbd.initCfg input) (m₀ + 1)).output = [ans] := by
    obtain ⟨_, _, hout_m₀⟩ :=
      normalizeBoundaryTM_live_until_emitHalt M emptyAns input m₀ hno m₀ le_rfl
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, step_of_state hans,
      show Mbd.tr (.emitHalt ans) _ _ = normalizeBoundaryTr M emptyAns (.emitHalt ans) _ _ from
        tr_ofTr _ _ _ _ _]
    refine ⟨rfl, ?_⟩
    change (Mbd.runFrom (Mbd.initCfg input) m₀).output ++ [ans] = [ans]
    rw [show Mbd = normalizeBoundaryTMImpl M emptyAns from rfl, hout_m₀]; rfl
  have hans_eq : ans = b := by
    obtain ⟨u, hu_halt, hu_out⟩ := hMbd_comp.1
    have heq : Mbd.runFrom (Mbd.initCfg input) (m₀ + 1) = Mbd.runFrom (Mbd.initCfg input) u := by
      rcases le_total (m₀ + 1) u with hle | hle
      · exact (runFrom_eq_of_halt Mbd _ hle hMbd_halt_m₀.1).symm
      · exact runFrom_eq_of_halt Mbd _ hle hu_halt
    exact (List.cons.inj (hMbd_halt_m₀.2.symm.trans (by rw [heq, hu_out]))).1
  exact ⟨m₀, by omega, hno, hans_eq ▸ hans⟩

private theorem bennett73TM_spec_space {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool} {b : Bool}
    {t s m₀ : ℕ} (hm₀_le : m₀ ≤ 2 * t + 2)
    (hMbd_comp : (normalizeBoundaryTMImpl M emptyAns).ComputesInTimeAndSpace input [b]
      (2 * t + 3) s)
    (hpos_bound : ∀ u ≤ (4 * histWidth k State + 5) * m₀ + 6,
      (∀ i : Fin k, ∃ j ≤ m₀,
        ((bennett73TMImpl M emptyAns).runFrom
          ((bennett73TMImpl M emptyAns).initCfg input) u).workTapePos i.castSucc =
          ((normalizeBoundaryTMImpl M emptyAns).runFrom
            ((normalizeBoundaryTMImpl M emptyAns).initCfg input) j).workTapePos i) ∧
      (0 : ℤ) ≤ ((bennett73TMImpl M emptyAns).runFrom
        ((bennett73TMImpl M emptyAns).initCfg input) u).workTapePos (Fin.last k) ∧
      ((bennett73TMImpl M emptyAns).runFrom
        ((bennett73TMImpl M emptyAns).initCfg input) u).workTapePos (Fin.last k) ≤
        1 + (m₀ * histWidth k State : ℕ)) :
    (MultiTapeNTM.RunPath.ofDeterministic (bennett73TMImpl M emptyAns)
      ((bennett73TMImpl M emptyAns).initCfg input) ((4 * histWidth k State + 5) * m₀ + 6)).space ≤
      s + histWidth k State * (2 * t + 2) + 2 := by
  let B := bennett73TMImpl M emptyAns
  let Mbd := normalizeBoundaryTMImpl M emptyAns
  let W := histWidth k State
  let p := MultiTapeNTM.RunPath.ofDeterministic B (B.initCfg input) ((4 * W + 5) * m₀ + 6)
  let q := MultiTapeNTM.ComputationPath.ofDeterministic Mbd input m₀
  let S : Fin (k + 1) → Finset ℤ :=
    Fin.lastCases (Finset.Icc (0 : ℤ) (1 + (m₀ * W : ℕ)))
      (fun i => MultiTapeNTM.RunPath.visitedByTapeHead q.toRunPath i)
  have hmem : ∀ c ∈ p, ∀ i : Fin (k + 1), c.workTapePos i ∈ S i := by
    rintro _ ⟨idx, rfl⟩ i
    change (B.runFrom (B.initCfg input) idx.val).workTapePos i ∈ S i
    obtain ⟨hwk, hlo, hhi⟩ := hpos_bound idx.val (Nat.lt_succ_iff.mp idx.isLt)
    induction i using Fin.lastCases with
    | last => simp only [S, Fin.lastCases_last, Finset.mem_Icc]; exact ⟨hlo, hhi⟩
    | cast j =>
      simp only [S, Fin.lastCases_castSucc]
      rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
      obtain ⟨r_idx, hr_le, hr_eq⟩ := hwk j
      exact ⟨q.toRunPath ⟨r_idx, Nat.lt_succ_of_le hr_le⟩,
        ⟨⟨r_idx, Nat.lt_succ_of_le hr_le⟩, rfl⟩, hr_eq.symm⟩
  have hsp_le : p.space ≤ ∑ i : Fin (k + 1), (S i).card :=
    MultiTapeNTM.RunPath.space_le_sum_card p hmem
  rw [Fin.sum_univ_castSucc] at hsp_le
  have hsum_k : (∑ i : Fin k, (S i.castSucc).card) ≤ s := by
    have heq : (∑ i : Fin k, (S i.castSucc).card) = q.space := by
      simp only [S, Fin.lastCases_castSucc, MultiTapeNTM.ComputationPath.space,
        MultiTapeNTM.RunPath.space, MultiTapeNTM.RunPath.spaceUsedByTape]
    rw [heq]; exact hMbd_comp.2.2 q
  have hcard_last : (S (Fin.last k)).card = m₀ * W + 2 := by
    simp only [S, Fin.lastCases_last, Int.card_Icc]; omega
  have hmul_le : m₀ * W ≤ W * (2 * t + 2) := by
    rw [Nat.mul_comm m₀ W]; exact Nat.mul_le_mul_left W hm₀_le
  change p.space ≤ s + W * (2 * t + 2) + 2
  omega

/-- **Bennett (1973) clean reversible simulation specification**: simulating a halting decider `M`
(running in time `t` and space `s` on `input`) via `bennett73TM M emptyAns` yields a globally
`IsReversible` decider running in time `O(t)` and space `O(t + s)` that leaves every work tape
blank and every work head at `0` upon halting [Bennett1973]. -/
private theorem bennett73TM_spec_impl {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool} {b : Bool} {t s : ℕ}
    (hM : M.ComputesInTimeAndSpace input [b] t s)
    (hempty : input = [] → emptyAns = b) :
    let W := histWidth k State
    let B := bennett73TMImpl M emptyAns
    B.ComputesInTimeAndSpace input [b]
      ((4 * W + 5) * (2 * t + 2) + 6) (s + W * (2 * t + 2) + 2) ∧
    ∃ T ≤ (4 * W + 5) * (2 * t + 2) + 6,
      (B.runFrom (B.initCfg input) T).Halted ∧
      (B.runFrom (B.initCfg input) T).output = [b] ∧
      (B.runFrom (B.initCfg input) T).workTapes = (fun _ _ => none) ∧
      (B.runFrom (B.initCfg input) T).workTapePos = (fun _ => 0) ∧
      (B.runFrom (B.initCfg input) T).inputPos = (B.initCfg input).inputPos := by
  let B := bennett73TMImpl M emptyAns
  let W := histWidth k State
  obtain ⟨hMbd_comp, _⟩ := normalizeBoundaryTM_spec_impl M emptyAns hM hempty
  obtain ⟨m₀, hm₀_le, hno, hans⟩ := normalizeBoundaryTM_first_emitHalt M emptyAns hMbd_comp
  obtain ⟨hrun_T, _, hpos_bound⟩ := b73_halting_trace M emptyAns input hno hans
  let T := (4 * W + 5) * m₀ + 6
  have hT_le : T ≤ (4 * W + 5) * (2 * t + 2) + 6 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ hm₀_le) 6
  have hcomp : B.ComputesInTimeAndSpace input [b]
      ((4 * W + 5) * (2 * t + 2) + 6) (s + W * (2 * t + 2) + 2) := by
    rw [computesInTimeAndSpace_iff_exists_runPath]
    exact ⟨MultiTapeNTM.RunPath.ofDeterministic B (B.initCfg input) T, rfl,
      by change (B.runFrom (B.initCfg input) T).state = none; rw [hrun_T],
      by change (B.runFrom (B.initCfg input) T).output = [b]; rw [hrun_T], hT_le,
      bennett73TM_spec_space M emptyAns hm₀_le hMbd_comp hpos_bound⟩
  exact ⟨hcomp, T, hT_le, by change (B.runFrom (B.initCfg input) T).state = none; rw [hrun_T],
    by rw [hrun_T], by rw [hrun_T], by rw [hrun_T],
    by
      rw [hrun_T]
      rfl⟩

/-- `normalizeBoundaryTM` unconditionally satisfies `NoInputClamp` at every step count `r` along
the run from `initCfg input` on any `input : List Bool` (even when `M` does not halt on `input`). -/
theorem normalizeBoundaryTM_noInputClamp {k : ℕ} {State : Type*} (M : MultiTapeTM k Bool State)
    (emptyAns : Bool) (input : List Bool) (r : ℕ) :
    (normalizeBoundaryTM M emptyAns).NoInputClamp
      ((normalizeBoundaryTM M emptyAns).runFrom
        ((normalizeBoundaryTM M emptyAns).initCfg input) r) :=
  normalizeBoundaryTM_noInputClamp_impl M emptyAns input r

/-- `bennett73TM M emptyAns` is unconditionally globally reversible for every binary `MultiTapeTM`
`M` and empty-input answer `emptyAns` [Bennett1973]. -/
theorem bennett73TM_isReversible {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    (bennett73TM M emptyAns).IsReversible :=
  bennett73TM_isReversible_impl M emptyAns

/-- **Bennett (1973) clean reversible simulation specification**: simulating a halting decider `M`
(running in time `t` and space `s` on `input`) via `bennett73TM M emptyAns` yields a globally
`IsReversible` decider running in time `O(t)` and space `O(t + s)` that leaves every work tape
blank, every work head at `0`, and the input head back at its initial position upon halting
[Bennett1973]. -/
theorem bennett73TM_spec {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool} {b : Bool} {t s : ℕ}
    (hM : M.ComputesInTimeAndSpace input [b] t s)
    (hempty : input = [] → emptyAns = b) :
    let W := histWidth k State
    (bennett73TM M emptyAns).ComputesInTimeAndSpace input [b]
      ((4 * W + 5) * (2 * t + 2) + 6) (s + W * (2 * t + 2) + 2) ∧
    ∃ T ≤ (4 * W + 5) * (2 * t + 2) + 6,
      ((bennett73TM M emptyAns).runFrom ((bennett73TM M emptyAns).initCfg input) T).Halted ∧
      ((bennett73TM M emptyAns).runFrom ((bennett73TM M emptyAns).initCfg input) T).output = [b] ∧
      ((bennett73TM M emptyAns).runFrom ((bennett73TM M emptyAns).initCfg input) T).workTapes =
        (fun _ _ => none) ∧
      ((bennett73TM M emptyAns).runFrom ((bennett73TM M emptyAns).initCfg input) T).workTapePos =
        (fun _ => 0) ∧
      ((bennett73TM M emptyAns).runFrom ((bennett73TM M emptyAns).initCfg input) T).inputPos =
        ((bennett73TM M emptyAns).initCfg input).inputPos :=
  bennett73TM_spec_impl M emptyAns hM hempty

end Bennett1973

end Turing.MultiTapeTM

/-! ### 3. Reversible time-space complexity classes (`RevTISP`, `RevDTIME`) -/

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Filter

variable {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
  {enc : α ↪ List Bool} {A : Set α}

/-- Computability by a reversible deterministic multi-tape Turing machine with binary alphabet and
finitely many states within the supplied time and space bounds. -/
@[expose] def RevComputableInTimeAndSpace (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (t s : α → ℕ) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
    tm.IsReversible ∧ tm.ComputesFunInTimeAndSpace encIn encOut f t s

/-- Decidability of a set by an `IsReversible` `MultiTapeTM` within the supplied bounds. -/
@[expose] def RevDecidableInTimeAndSpace (L : Set α) (enc : α ↪ List Bool)
    (t s : α → ℕ) : Prop :=
  RevComputableInTimeAndSpace (indicator L) enc encBool t s

/-- Any reversibly computable function is deterministically computable in the same bounds. -/
theorem RevComputableInTimeAndSpace.computableInTimeAndSpace {f : α → β} {t s : α → ℕ}
    (h : RevComputableInTimeAndSpace f encIn encOut t s) :
    ComputableInTimeAndSpace f encIn encOut t s :=
  let ⟨k, State, hfin, tm, _, htm⟩ := h
  ⟨k, State, hfin, tm, htm⟩

/-- `RevComputableInTimeAndSpace` is monotone in both resource bounds. -/
theorem RevComputableInTimeAndSpace.mono {f : α → β} {t s t' s' : α → ℕ}
    (h : RevComputableInTimeAndSpace f encIn encOut t s)
    (ht : ∀ a, t a ≤ t' a) (hs : ∀ a, s a ≤ s' a) :
    RevComputableInTimeAndSpace f encIn encOut t' s' :=
  let ⟨k, State, hfin, tm, hrev, htm⟩ := h
  ⟨k, State, hfin, tm, hrev, htm.mono ht hs⟩

/-- Any reversibly decidable language is deterministically decidable in the same bounds. -/
theorem RevDecidableInTimeAndSpace.decidableInTimeAndSpace {L : Set α} {t s : α → ℕ}
    (h : RevDecidableInTimeAndSpace L enc t s) : DecidableInTimeAndSpace L enc t s :=
  h.computableInTimeAndSpace

/-- **Simultaneous reversible deterministic time and space (`RevTISP`)** [Bennett1973]:
languages decided by a single halting `IsReversible` machine within time `O(t n)` and visited
work-tape space `O(s n)` simultaneously. -/
@[expose] def RevTISP (enc : α ↪ List Bool) (t s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c₁ c₂ : ℕ, RevDecidableInTimeAndSpace A enc (fun a => c₁ * t (enc a).length + c₂)
    fun a => c₁ * s (enc a).length + c₂}

/-- **Reversible deterministic time (`RevDTIME`)**: `RevTISP enc t t` [Bennett1973]. -/
abbrev RevDTIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) := RevTISP enc t t

/-- `RevTISP ⊆ TISP`. -/
theorem RevTISP_subset_TISP {α : Type} {enc : α ↪ List Bool} {t s : ℕ → ℕ} :
    RevTISP enc t s ⊆ TISP enc t s := by
  rintro A ⟨c₁, c₂, h⟩
  rw [mem_TISP_iff_computableInO]
  refine ⟨c₁ + c₂ + 1, h.decidableInTimeAndSpace.mono (fun a => ?_) (fun a => ?_), fun a => ?_⟩
  · nlinarith
  · nlinarith
  · simp only [encBool_apply, List.length_singleton]; nlinarith

/-- `RevDTIME ⊆ DTIME`. -/
theorem RevDTIME_subset_DTIME {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ} :
    RevDTIME enc t ⊆ DTIME enc t :=
  RevTISP_subset_TISP.trans TISP_subset_DTIME

/-- `RevTISP` is monotone in both bounds up to affine rescaling. -/
theorem RevTISP_mono_of_le_mul_add {t₁ t₂ s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (hs : ∀ n, s₁ n ≤ C * s₂ n + C) :
    RevTISP enc t₁ s₁ ⊆ RevTISP enc t₂ s₂ := by
  rintro A ⟨c₁, c₂, hA⟩
  refine ⟨c₁ * C, c₁ * C + c₂, hA.mono (fun a => ?_) fun a => ?_⟩
  · have := ht (enc a).length; nlinarith
  · have := hs (enc a).length; nlinarith

/-- **Bennett (1973) linear-time reversible simulation**: every language in `TISP enc t s` is
decidable by an `IsReversible` `MultiTapeTM` in time `O(t n)` and space `O(t n + s n)`
[Bennett1973]. -/
theorem TISP_subset_RevTISP_timeSpace {α : Type} {enc : α ↪ List Bool} {t s : ℕ → ℕ} :
    TISP enc t s ⊆ RevTISP enc t (fun n => t n + s n) := by
  classical
  rintro A hA
  rw [mem_TISP_iff_computableInO] at hA
  obtain ⟨c, ⟨k, State, hfin, tm, htm⟩, -⟩ := hA
  have : Fintype State := Fintype.ofFinite State
  let emptyAns : Bool :=
    if h : ∃ a : α, enc a = [] then indicator A (Classical.choose h) else false
  let W := histWidth k State
  refine ⟨(8 * W + 10) * c + 2 * W * c + c + 1,
    (8 * W + 10) * (c + 1) + 2 * W * (c + 1) + c + 8,
    k + 1, Bennett73State k State, inferInstance, bennett73TM tm emptyAns,
    bennett73TM_isReversible tm emptyAns, fun a => ?_⟩
  have ha := htm a
  simp only [encBool_apply] at ha ⊢
  have hempty : enc a = [] → emptyAns = indicator A a := by
    intro hnil
    have hex : ∃ a' : α, enc a' = [] := ⟨a, hnil⟩
    simp only [emptyAns, hex, ↓reduceDIte]
    have heq : Classical.choose hex = a :=
      enc.injective ((Classical.choose_spec hex).trans hnil.symm)
    rw [heq]
  obtain ⟨hcomp, -⟩ := bennett73TM_spec tm emptyAns ha hempty
  have ht_bd : (4 * W + 5) * (2 * (c * (t (enc a).length + 1)) + 2) + 6 ≤
      ((8 * W + 10) * c + 2 * W * c + c + 1) * t (enc a).length +
        ((8 * W + 10) * (c + 1) + 2 * W * (c + 1) + c + 8) := by
    have hl : (4 * W + 5) * (2 * (c * (t (enc a).length + 1)) + 2) + 6 =
        (8 * W + 10) * c * t (enc a).length + (8 * W + 10) * (c + 1) + 6 := by ring
    have hr : ((8 * W + 10) * c + 2 * W * c + c + 1) * t (enc a).length +
        ((8 * W + 10) * (c + 1) + 2 * W * (c + 1) + c + 8) =
        (8 * W + 10) * c * t (enc a).length + (8 * W + 10) * (c + 1) + 6 +
          ((2 * W * c + c + 1) * t (enc a).length + 2 * W * (c + 1) + c + 2) := by ring
    rw [hl, hr]; exact Nat.le_add_right _ _
  have hs_bd : c * (s (enc a).length + 1) + W * (2 * (c * (t (enc a).length + 1)) + 2) + 2 ≤
      ((8 * W + 10) * c + 2 * W * c + c + 1) * (t (enc a).length + s (enc a).length) +
        ((8 * W + 10) * (c + 1) + 2 * W * (c + 1) + c + 8) := by
    have hl : c * (s (enc a).length + 1) + W * (2 * (c * (t (enc a).length + 1)) + 2) + 2 =
        c * s (enc a).length + 2 * W * c * t (enc a).length +
          2 * W * (c + 1) + c + 2 := by ring
    have hr : ((8 * W + 10) * c + 2 * W * c + c + 1) * (t (enc a).length + s (enc a).length) +
        ((8 * W + 10) * (c + 1) + 2 * W * (c + 1) + c + 8) =
        c * s (enc a).length + 2 * W * c * t (enc a).length + 2 * W * (c + 1) + c + 2 +
          (((8 * W + 10) * c + c + 1) * t (enc a).length +
            ((8 * W + 10) * c + 2 * W * c + 1) * s (enc a).length +
            (8 * W + 10) * (c + 1) + 6) := by ring
    rw [hl, hr]; exact Nat.le_add_right _ _
  exact ⟨hcomp.1, hcomp.2.1.mono ht_bd, hcomp.2.2.mono hs_bd⟩

/-- **Bennett (1973) reversible deterministic time**: `RevDTIME enc t = DTIME enc t`
[Bennett1973]. -/
theorem RevDTIME_eq_DTIME {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ} :
    RevDTIME enc t = DTIME enc t := by
  refine Set.Subset.antisymm RevDTIME_subset_DTIME fun A hA => ?_
  have h1 : A ∈ RevTISP enc t (fun n => t n + t n) :=
    TISP_subset_RevTISP_timeSpace (DTIME_subset_TISP hA)
  exact RevTISP_mono_of_le_mul_add (C := 2) (fun n => by omega) (fun n => by omega) h1

end Cslib.Complexity
