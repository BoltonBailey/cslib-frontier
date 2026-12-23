/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.InputFromTape
import Mathlib.Basic.Finite.Sum

/-!
# Nondeterministic machines that sweep their input

A nondeterministic multi-tape machine *sweeps its input* (`Turing.MultiTapeNTM.SweepsInput`) when
every transition moves the input head right and the machine halts only while that head reads a
blank. Where the input head of such a machine stands at a given time depends only on the time and
the length of the input, not on the run.

Every problem decided in nondeterministic time `t` is decided by a sweeping machine within time
`t` plus `2 n + 2` steps, for inputs of length `n`
(`Turing.MultiTapeNTM.DecidableInTime.exists_sweepsInput`). The new machine has two more work
tapes. In its first `n + 1` steps it copies the input to the first of them; in the next `n + 1`
steps it returns both heads to the first cell and marks the cell before the input on the second.
It then simulates the old machine on the copy, laid out as `Turing.MultiTapeTM.inCfg` lays out a
virtual input tape: the mark tells the left end of the copy from the right one. Unlike
`Turing.MultiTapeTM.inputFromTape`, which leaves the real input head at rest, the new machine keeps
moving it right, so that head has long reached the right end of the input.

This is the usual first step of making a computation's access to its input oblivious.

## Main definitions

* `Turing.MultiTapeNTM.SweepsInput`: a machine that sweeps its input.

## Main results

* `Turing.MultiTapeNTM.DecidableInTime.exists_sweepsInput`: nondeterministic time `t` is
  nondeterministic time `t + 2 n + 2` on sweeping machines.
-/

public section

namespace Turing.MultiTapeNTM

/-- A machine *sweeps its input* when every transition moves the input head right, and a
transition into the halted state is taken only while the input head reads a blank. -/
@[expose] def SweepsInput {k : ℕ} {Symbol State : Type*} (ntm : MultiTapeNTM k Symbol State) :
    Prop :=
  ∀ q s w a, ntm.Tr q s w a → a.inputTape = .pos ∧ (a.state = none → s = none)

namespace Sweep

variable {k : ℕ} {State : Type} {x : List Bool}

/-! ### The machine -/

/-- The tape that holds the copy of the input. -/
private abbrev tapeA : Fin (k + 2) := Fin.natAdd k 0

/-- The flag tape, which marks the cell before the copy. -/
private abbrev tapeB : Fin (k + 2) := Fin.natAdd k 1

/-- The states: `inl false` copies the input, `inl true` returns to its start, and `inr q`
simulates the state `q`. -/
private abbrev St (State : Type) : Type := Bool ⊕ State

/-- An action of the new machine: the input head moves right, the old tapes act by `old`, and the
two new tapes by `a` and `b`. -/
private def act (old : Fin k → Option (Option Bool) × SignType)
    (a b : Option (Option Bool) × SignType) (out : Option Bool) (s : Option (St State)) :
    Action (k + 2) Bool (St State) :=
  ⟨.pos, Fin.append old ![a, b], out, s⟩

/-- Nothing happens on the old tapes. -/
private def idle : Fin k → Option (Option Bool) × SignType := fun _ => (none, 0)

/-- The sweeping machine that simulates `ntm` on a copy of its input. -/
private def sweep (ntm : MultiTapeNTM k Bool State) : MultiTapeNTM (k + 2) Bool (St State) where
  q₀ := .inl false
  Tr q s w a :=
    match q with
    | .inl false =>
      match s with
      | some b => a = act idle (some (some b), .pos) (none, .pos) none (some (.inl false))
      | none => a = act idle (none, .neg) (none, .neg) none (some (.inl true))
    | .inl true =>
      match w tapeA with
      | some _ => a = act idle (none, .neg) (none, .neg) none (some (.inl true))
      | none => a = act idle (none, .pos) (some (some true), .pos) none (some (.inr ntm.q₀))
    | .inr q =>
      ∃ b : Action k Bool State, ntm.Tr q (w tapeA) (fun j => w (Fin.castAdd 2 j)) b ∧
        (b.state = none → s = none) ∧
        a = act b.workTapes (none, MultiTapeTM.clampMove (w tapeA) (w tapeB) b.inputTape)
          (none, MultiTapeTM.clampMove (w tapeA) (w tapeB) b.inputTape) b.output
          (b.state.map .inr)

private theorem sweepsInput_sweep (ntm : MultiTapeNTM k Bool State) : (sweep ntm).SweepsInput := by
  rintro (b | q) s w a h
  · cases b
    · cases s <;> (obtain rfl : a = _ := h) <;> exact ⟨rfl, fun hn => by cases hn⟩
    · simp only [sweep] at h
      cases hw : w tapeA <;> rw [hw] at h <;> subst h <;> exact ⟨rfl, fun hn => by cases hn⟩
  · obtain ⟨b, -, hs, rfl⟩ := h
    exact ⟨rfl, fun hn => hs (Option.map_eq_none_iff.1 hn)⟩

/-! ### The configurations of the copying phase -/

/-- A configuration of the new machine with blank old tapes: the heads of both new tapes stand on
cell `p`. -/
private def prepCfg (x : List Bool) (s : St State) (i : Fin (x.length + 2))
    (a b : ℤ → Option Bool) (p : ℤ) : Cfg (k + 2) Bool (St State) x :=
  ⟨some s, i, Fin.append (fun _ _ => none) ![a, b], Fin.append (fun _ => 0) ![p, p], []⟩

/-- The configuration after `t ≤ n` steps: `t` bits are copied. -/
private def copyCfg (x : List Bool) (t : ℕ) (h : t ≤ x.length) : Cfg (k + 2) Bool (St State) x :=
  prepCfg x (.inl false) ⟨t + 1, by omega⟩ (tapeOfList (x.take t)) (fun _ => none) t

/-- The configuration after `n + 1 + j` steps, for `j ≤ n`: the heads have come back `j` cells. -/
private def backCfg (x : List Bool) (j : ℕ) : Cfg (k + 2) Bool (St State) x :=
  prepCfg x (.inl true) ⟨x.length + 1, by omega⟩ (tapeOfList x) (fun _ => none)
    (x.length - 1 - j)

/-- A configuration of the simulating phase: the work tapes hold a configuration `c` of `ntm` as
`MultiTapeTM.inCfg` lays it out, and the real input head stands at the right end. -/
private def lift (c : Cfg k Bool State x) : Cfg (k + 2) Bool (St State) x :=
  ⟨c.state.map .inr, ⟨x.length + 1, by omega⟩, (MultiTapeTM.inCfg true c x).workTapes,
    (MultiTapeTM.inCfg true c x).workTapePos, c.output⟩

/-- The configuration of the new machine after `t ≤ 2 n + 2` steps. -/
private def pre (ntm : MultiTapeNTM k Bool State) (x : List Bool) (t : ℕ) :
    Cfg (k + 2) Bool (St State) x :=
  if h : t ≤ x.length then copyCfg x t h
  else if t ≤ 2 * x.length + 1 then backCfg x (t - x.length - 1)
  else lift (ntm.initCfg x)

private theorem append_tapeA {α : Type*} (f : Fin k → α) (a b : α) :
    Fin.append f ![a, b] tapeA = a :=
  Fin.append_right f ![a, b] 0

private theorem append_tapeB {α : Type*} (f : Fin k → α) (a b : α) :
    Fin.append f ![a, b] tapeB = b :=
  Fin.append_right f ![a, b] 1

/-- Two configurations of the new machine agree when their old and new tapes agree. -/
private theorem cfg_ext {c d : Cfg (k + 2) Bool (St State) x} (hs : c.state = d.state)
    (hi : c.inputPos = d.inputPos)
    (ht : ∀ j : Fin k, c.workTapes (Fin.castAdd 2 j) = d.workTapes (Fin.castAdd 2 j))
    (hta : c.workTapes tapeA = d.workTapes tapeA) (htb : c.workTapes tapeB = d.workTapes tapeB)
    (hp : ∀ j : Fin k, c.workTapePos (Fin.castAdd 2 j) = d.workTapePos (Fin.castAdd 2 j))
    (hpa : c.workTapePos tapeA = d.workTapePos tapeA)
    (hpb : c.workTapePos tapeB = d.workTapePos tapeB) (ho : c.output = d.output) : c = d := by
  refine Cfg.ext hs hi (funext fun i => ?_) (funext fun i => ?_) ho
  · refine Fin.addCases ht (fun i => ?_) i
    match i with
    | 0 => exact hta
    | 1 => exact htb
  · refine Fin.addCases hp (fun i => ?_) i
    match i with
    | 0 => exact hpa
    | 1 => exact hpb

/-- What one action of the new machine does to a configuration with blank old tapes. -/
private theorem apply_prepCfg {s s' : St State} {i i' : Fin (x.length + 2)}
    {a b a' b' : ℤ → Option Bool} {p p' : ℤ} {wa wb : Option (Option Bool)} {d : SignType}
    (hi : moveInputPos i .pos = i')
    (ha : (match wa with | none => a | some v => Function.update a p v) = a')
    (hb : (match wb with | none => b | some v => Function.update b p v) = b')
    (hp : p + d = p') :
    (act (k := k) idle (wa, d) (wb, d) none (some s')).apply (prepCfg x s i a b p) =
      prepCfg x s' i' a' b' p' := by
  apply cfg_ext
  case hs => rfl
  case hi => exact hi
  case ho => rfl
  all_goals intros
  all_goals simp only [Action.apply_workTapes, Action.apply_workTapePos, act, prepCfg, idle,
    Fin.append_left, append_tapeA, append_tapeB, SignType.coe_zero, add_zero]
  exacts [by cases wa <;> exact ha, by cases wb <;> exact hb, hp, hp]

private theorem moveInputPos_pos_of_lt {t : ℕ} (h : t < x.length) :
    moveInputPos (⟨t + 1, by omega⟩ : Fin (x.length + 2)) .pos = ⟨t + 1 + 1, by omega⟩ :=
  moveInputPos_pos_of_ne_right _ (by change t + 1 ≠ x.length + 1; omega)

/-! ### The steps of the copying phase -/

/-- A running configuration with a single allowed action steps only to its result. -/
private theorem step_iff_of_forall {k : ℕ} {State : Type} {ntm : MultiTapeNTM k Bool State}
    {c d : Cfg k Bool State x} {q : State} {a : Action k Bool State} (hc : c.state = some q)
    (h : ∀ b, ntm.Tr q c.inputSymbol c.workTapeSymbols b ↔ b = a) :
    ntm.Step c d ↔ d = a.apply c := by
  simp only [Step, hc, h, exists_eq_left]

private theorem workTapeSymbols_prepCfg_tapeA (s : St State) (i : Fin (x.length + 2))
    (a b : ℤ → Option Bool) (p : ℤ) :
    (prepCfg (k := k) x s i a b p).workTapeSymbols tapeA = a p := by
  simp only [Cfg.workTapeSymbols, prepCfg, append_tapeA]

private theorem step_copyCfg {ntm : MultiTapeNTM k Bool State} {t : ℕ} (h : t < x.length)
    (d : Cfg (k + 2) Bool (St State) x) :
    (sweep ntm).Step (copyCfg x t h.le) d ↔ d = copyCfg x (t + 1) h := by
  have hin : (copyCfg (k := k) (State := State) x t h.le).inputSymbol = some x[t] :=
    inputSymbolInner t (Nat.add_comm _ _) h
  rw [step_iff_of_forall (q := .inl false)
    (a := act idle (some (some x[t]), .pos) (none, .pos) none (some (.inl false))) rfl
    (fun b => by rw [hin]; rfl)]
  rw [show (act idle (some (some x[t]), .pos) (none, .pos) none (some (.inl false))).apply
      (copyCfg x t h.le) = copyCfg (k := k) (State := State) x (t + 1) h from
    apply_prepCfg (moveInputPos_pos_of_lt h) (update_tapeOfList_take x h) rfl
      (by simp [SignType.cast])]

private theorem step_copyCfg_length {ntm : MultiTapeNTM k Bool State}
    (d : Cfg (k + 2) Bool (St State) x) :
    (sweep ntm).Step (copyCfg x x.length le_rfl) d ↔ d = backCfg x 0 := by
  have hin : (copyCfg (k := k) (State := State) x x.length le_rfl).inputSymbol = none :=
    inputSymbol_eq_none_of_boundary (.inr rfl)
  rw [step_iff_of_forall (q := .inl false)
    (a := act idle (none, .neg) (none, .neg) none (some (.inl true))) rfl
    (fun b => by rw [hin]; rfl)]
  rw [show (act idle (none, .neg) (none, .neg) none (some (.inl true))).apply
      (copyCfg x x.length le_rfl) = backCfg (k := k) (State := State) x 0 from
    apply_prepCfg moveInputPos_rightBoundary (congrArg tapeOfList List.take_length) rfl
      (by simp [SignType.cast]; ring)]

private theorem step_backCfg {ntm : MultiTapeNTM k Bool State} {j : ℕ} (h : j < x.length)
    (d : Cfg (k + 2) Bool (St State) x) :
    (sweep ntm).Step (backCfg x j) d ↔ d = backCfg x (j + 1) := by
  have hA : (backCfg (k := k) (State := State) x j).workTapeSymbols tapeA =
      some (x[x.length - 1 - j]'(by omega)) := by
    refine (workTapeSymbols_prepCfg_tapeA ..).trans ?_
    rw [show (x.length : ℤ) - 1 - j = (x.length - 1 - j : ℕ) by omega, tapeOfList_ofNat,
      List.getElem?_eq_getElem (show x.length - 1 - j < x.length by omega)]
  rw [step_iff_of_forall (q := .inl true)
    (a := act idle (none, .neg) (none, .neg) none (some (.inl true))) rfl
    (fun b => by simp only [sweep]; rw [hA])]
  rw [show (act idle (none, .neg) (none, .neg) none (some (.inl true))).apply (backCfg x j) =
      backCfg (k := k) (State := State) x (j + 1) from
    apply_prepCfg moveInputPos_rightBoundary rfl rfl (by simp [SignType.cast]; ring)]

private theorem step_backCfg_length {ntm : MultiTapeNTM k Bool State}
    (d : Cfg (k + 2) Bool (St State) x) :
    (sweep ntm).Step (backCfg x x.length) d ↔ d = lift (ntm.initCfg x) := by
  have hp : (x.length : ℤ) - 1 - x.length = -1 := by ring
  have hA : (backCfg (k := k) (State := State) x x.length).workTapeSymbols tapeA = none := by
    refine (workTapeSymbols_prepCfg_tapeA ..).trans ?_
    rw [hp]
    exact tapeOfList_negSucc x 0
  rw [step_iff_of_forall (q := .inl true)
    (a := act idle (none, .pos) (some (some true), .pos) none (some (.inr ntm.q₀))) rfl
    (fun b => by simp only [sweep]; rw [hA])]
  suffices (act idle (none, .pos) (some (some true), .pos) none (some (.inr ntm.q₀))).apply
      (backCfg x x.length) = lift (ntm.initCfg x) by rw [this]
  have h1 : (((1 : Fin (x.length + 2)).val : ℕ) : ℤ) - 1 = 0 := by simp
  refine (apply_prepCfg (i' := ⟨x.length + 1, by omega⟩) (p' := 0) moveInputPos_rightBoundary
    (a' := tapeOfList x) rfl (b' := Function.update (fun _ => none) (-1) (some true))
    (by rw [hp]) (by rw [hp]; simp [SignType.cast])).trans ?_
  apply cfg_ext
  case hs => rfl
  case hi => rfl
  case ho => rfl
  all_goals intros
  all_goals simp only [lift, prepCfg, initCfg, Cfg.init, MultiTapeTM.inCfg_workTapes_castAdd,
    MultiTapeTM.inCfg_workTapes_vip, MultiTapeTM.inCfg_workTapes_flag,
    MultiTapeTM.inCfg_workTapePos_castAdd, MultiTapeTM.inCfg_workTapePos_natAdd, Fin.append_left,
    append_tapeA, append_tapeB, h1]

/-- **The copying phase is deterministic.** -/
private theorem step_pre {ntm : MultiTapeNTM k Bool State} {t : ℕ} (h : t < 2 * x.length + 2)
    (d : Cfg (k + 2) Bool (St State) x) :
    (sweep ntm).Step (pre ntm x t) d ↔ d = pre ntm x (t + 1) := by
  rcases lt_trichotomy t x.length with ht | ht | ht
  · rw [pre, pre, dite_eq_left ht.le, dite_eq_left (Nat.succ_le_of_lt ht)]
    exact step_copyCfg ht d
  · subst ht
    rw [pre, pre, dite_eq_left le_rfl, dite_eq_right (by omega), ite_eq_left (by omega),
      show x.length + 1 - x.length - 1 = 0 by omega]
    exact step_copyCfg_length d
  · obtain ⟨j, rfl⟩ : ∃ j, t = x.length + 1 + j := ⟨t - x.length - 1, by omega⟩
    rw [pre, dite_eq_right (by omega), ite_eq_left (by omega),
      show x.length + 1 + j - x.length - 1 = j by omega]
    rcases lt_or_eq_of_le (show j ≤ x.length by omega) with hj | hj
    · rw [pre, dite_eq_right (by omega), ite_eq_left (by omega),
        show x.length + 1 + j + 1 - x.length - 1 = j + 1 by omega]
      exact step_backCfg hj d
    · rw [hj, pre, dite_eq_right (by omega), ite_eq_right (by omega)]
      exact step_backCfg_length d

private theorem pre_zero (ntm : MultiTapeNTM k Bool State) :
    pre ntm x 0 = (sweep ntm).initCfg x := by
  rw [pre, dite_eq_left (Nat.zero_le _)]
  apply cfg_ext
  case hs => rfl
  case hi => exact Fin.ext (by simp [copyCfg, prepCfg, initCfg, sweep])
  case ho => rfl
  all_goals intros
  all_goals simp only [copyCfg, prepCfg, initCfg, Cfg.init, Fin.append_left, append_tapeA,
    append_tapeB, Nat.cast_zero]
  exact tapeOfList_nil

private theorem pre_end (ntm : MultiTapeNTM k Bool State) :
    pre ntm x (2 * x.length + 2) = lift (ntm.initCfg x) := by
  rw [pre, dite_eq_right (by omega), ite_eq_right (by omega)]

private theorem not_halted_pre {ntm : MultiTapeNTM k Bool State} {t : ℕ}
    (h : t < 2 * x.length + 2) : ¬(pre ntm x t).Halted := by
  unfold pre
  split_ifs with h1 h2
  · simp [Cfg.Halted, copyCfg, prepCfg]
  · simp [Cfg.Halted, backCfg, prepCfg]
  · omega

/-! ### The simulating phase -/

private theorem inputSymbol_lift (c : Cfg k Bool State x) : (lift c).inputSymbol = none :=
  inputSymbol_eq_none_of_boundary (.inr rfl)

private theorem workTapeSymbols_lift_old (c : Cfg k Bool State x) :
    (fun j => (lift c).workTapeSymbols (Fin.castAdd 2 j)) = c.workTapeSymbols :=
  funext fun j => MultiTapeTM.inCfg_workTapeSymbols_castAdd (mark := true) (outerInput := x) c j

/-- The copy shows the symbol under the input head of the simulated configuration. -/
private theorem workTapeSymbols_lift_tapeA (c : Cfg k Bool State x) :
    (lift c).workTapeSymbols tapeA = c.inputSymbol :=
  MultiTapeTM.inCfg_workTapeSymbols_vip (mark := true) (outerInput := x) c

/-- The clamped move of the two new heads follows the input head. -/
private theorem add_clampMove (c : Cfg k Bool State x) (d : SignType) :
    (c.inputPos.val : ℤ) - 1 + (MultiTapeTM.clampMove ((lift c).workTapeSymbols tapeA)
        ((lift c).workTapeSymbols tapeB) d : ℤ) =
      ((moveInputPos c.inputPos d).val : ℤ) - 1 := by
  rw [workTapeSymbols_lift_tapeA, show (lift c).workTapeSymbols tapeB =
      if c.inputPos.val = 0 then some true else none from
    MultiTapeTM.inCfg_workTapeSymbols_flag (mark := true) (outerInput := x) c]
  exact (MultiTapeTM.val_moveInputPos_sub_one_eq_clampMove true c d).symm

/-- The action of the new machine that performs the action `b` of `ntm`. -/
private def simAct (c : Cfg k Bool State x) (b : Action k Bool State) :
    Action (k + 2) Bool (St State) :=
  let m := MultiTapeTM.clampMove ((lift c).workTapeSymbols tapeA)
    ((lift c).workTapeSymbols tapeB) b.inputTape
  act b.workTapes (none, m) (none, m) b.output (b.state.map .inr)

private theorem apply_simAct (c : Cfg k Bool State x) (b : Action k Bool State) :
    (simAct c b).apply (lift c) = lift (b.apply c) := by
  apply cfg_ext
  case hs => rfl
  case hi => exact moveInputPos_rightBoundary
  case ho => rfl
  all_goals intros
  all_goals simp only [Action.apply_workTapes, Action.apply_workTapePos, simAct, act, lift,
    MultiTapeTM.inCfg_workTapes_castAdd, MultiTapeTM.inCfg_workTapes_vip,
    MultiTapeTM.inCfg_workTapes_flag, MultiTapeTM.inCfg_workTapePos_castAdd,
    MultiTapeTM.inCfg_workTapePos_natAdd, Fin.append_left, append_tapeA, append_tapeB]
  exacts [add_clampMove c b.inputTape, add_clampMove c b.inputTape]

private theorem tr_sim {ntm : MultiTapeNTM k Bool State} (c : Cfg k Bool State x) (q : State)
    (a : Action (k + 2) Bool (St State)) :
    (sweep ntm).Tr (.inr q) (lift c).inputSymbol (lift c).workTapeSymbols a ↔
      ∃ b, ntm.Tr q c.inputSymbol c.workTapeSymbols b ∧ a = simAct c b := by
  simp only [sweep, simAct, workTapeSymbols_lift_tapeA, workTapeSymbols_lift_old,
    inputSymbol_lift, implies_true, true_and]

/-- **The simulating phase takes exactly the steps of `ntm`.** -/
private theorem step_lift {ntm : MultiTapeNTM k Bool State} (c : Cfg k Bool State x)
    (d : Cfg (k + 2) Bool (St State) x) :
    (sweep ntm).Step (lift c) d ↔ ∃ c', ntm.Step c c' ∧ d = lift c' := by
  rcases hq : c.state with _ | q
  · have hl : (lift c).Halted := by simp [Cfg.Halted, lift, hq]
    rw [step_of_halt hl]
    refine ⟨fun h => ⟨c, (step_of_halt hq).2 rfl, h⟩, ?_⟩
    rintro ⟨c', hc', rfl⟩
    rw [(step_of_halt hq).1 hc']
  · have hl : (lift c).state = some (.inr q) := by simp [lift, hq]
    simp only [Step, hl, hq, tr_sim]
    constructor
    · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b.apply c, ⟨b, hb, rfl⟩, apply_simAct c b⟩
    · rintro ⟨c', ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨simAct c b, ⟨b, hb, rfl⟩, (apply_simAct c b).symm⟩

/-! ### Computation paths -/

/-- The copying phase as a run path. -/
private def prePath (ntm : MultiTapeNTM k Bool State) (x : List Bool) :
    (sweep ntm).RunPath x :=
  ⟨2 * x.length + 2, fun i => pre ntm x i, fun i => (step_pre i.isLt _).2 rfl⟩

/-- The configurations of `ntm`, lifted to the new machine. -/
private def liftHom (ntm : MultiTapeNTM k Bool State) (x : List Bool) :
    (ntm.stepRel x).Hom ((sweep ntm).stepRel x) :=
  ⟨lift, fun {c c'} h => (step_lift c _).2 ⟨c', h, rfl⟩⟩

/-- A computation path of the new machine goes through the copying phase. -/
private theorem apply_eq_pre {ntm : MultiTapeNTM k Bool State}
    (p : (sweep ntm).ComputationPath x) (i : ℕ) (hi : i < p.length + 1)
    (h : i ≤ 2 * x.length + 2) : p.toRunPath ⟨i, hi⟩ = pre ntm x i := by
  induction i with
  | zero => exact p.head_eq.trans (pre_zero ntm).symm
  | succ i ih =>
    have hstep := p.step ⟨i, by omega⟩
    change (sweep ntm).Step (p.toRunPath ⟨i, by omega⟩) (p.toRunPath ⟨i + 1, hi⟩) at hstep
    rw [ih (by omega) (by omega)] at hstep
    exact (step_pre (by omega) _).1 hstep

/-- After the copying phase, a computation path of the new machine follows one of `ntm`. -/
private theorem exists_path_of_apply {ntm : MultiTapeNTM k Bool State}
    (p : (sweep ntm).ComputationPath x) (j : ℕ) (hj : 2 * x.length + 2 + j < p.length + 1) :
    ∃ q : ntm.ComputationPath x, q.time = j ∧
      p.toRunPath ⟨2 * x.length + 2 + j, hj⟩ = lift q.last := by
  induction j with
  | zero =>
    refine ⟨⟨RelSeries.singleton _ (ntm.initCfg x), rfl⟩, rfl, ?_⟩
    exact (apply_eq_pre p _ hj le_rfl).trans (pre_end ntm)
  | succ j ih =>
    obtain ⟨q, hq, hlast⟩ := ih (by omega)
    have hstep := p.step ⟨2 * x.length + 2 + j, by omega⟩
    change (sweep ntm).Step (p.toRunPath ⟨2 * x.length + 2 + j, by omega⟩)
      (p.toRunPath ⟨2 * x.length + 2 + (j + 1), hj⟩) at hstep
    rw [hlast] at hstep
    obtain ⟨c, hc, he⟩ := (step_lift _ _).1 hstep
    obtain ⟨q', hq', hl'⟩ := q.exists_snoc hc
    exact ⟨q', by omega, by rw [hl']; exact he⟩

private theorem exists_path_of_le {ntm : MultiTapeNTM k Bool State}
    (p : (sweep ntm).ComputationPath x) (h : 2 * x.length + 2 ≤ p.time) :
    ∃ q : ntm.ComputationPath x, q.time = p.time - (2 * x.length + 2) ∧
      p.last = lift q.last := by
  have h' : 2 * x.length + 2 ≤ p.length := h
  obtain ⟨q, hq, he⟩ := exists_path_of_apply p (p.length - (2 * x.length + 2)) (by omega)
  refine ⟨q, hq, ?_⟩
  rw [← he]
  exact congrArg p.toRunPath (Fin.ext (by simp; omega))

private theorem runsInTime_sweep {ntm : MultiTapeNTM k Bool State} {t : ℕ}
    (h : ntm.RunsInTime x t) : (sweep ntm).RunsInTime x (2 * x.length + 2 + t) := by
  intro p hp
  obtain ⟨q, hq, he⟩ := exists_path_of_le p (by omega)
  have hq' := h q (by omega)
  simp [he, Cfg.Halted, lift, show q.last.state = none from hq']

private theorem accepts_sweep {ntm : MultiTapeNTM k Bool State} :
    (sweep ntm).Accepts x ↔ ntm.Accepts x := by
  constructor
  · rintro ⟨p, hhalt, hout⟩
    have h : 2 * x.length + 2 ≤ p.time := by
      by_contra hlt
      have hlast : p.last = pre ntm x p.length :=
        apply_eq_pre p p.length (by omega)
          (by unfold ComputationPath.time RunPath.time at hlt; omega)
      exact not_halted_pre (ntm := ntm) (x := x) (t := p.length)
        (by unfold ComputationPath.time RunPath.time at hlt; omega) (hlast ▸ hhalt)
    obtain ⟨q, -, he⟩ := exists_path_of_le p h
    rw [he] at hhalt hout
    exact ⟨q, Option.map_eq_none_iff.1 hhalt, hout⟩
  · rintro ⟨q, hhalt, hout⟩
    have hconn : (prePath ntm x).last = (q.toRunPath.map (liftHom ntm x)).head := by
      change pre ntm x (2 * x.length + 2) = lift q.head
      rw [q.head_eq, pre_end]
    refine ⟨⟨(prePath ntm x).smash (q.toRunPath.map (liftHom ntm x)) hconn, ?_⟩, ?_⟩
    · rw [RelSeries.head_smash]
      exact pre_zero ntm
    · change ((prePath ntm x).smash _ hconn).last.Halted ∧
        ((prePath ntm x).smash _ hconn).last.output = [true]
      rw [RelSeries.last_smash, RelSeries.last_map]
      exact ⟨by simp [Cfg.Halted, liftHom, lift, show q.last.state = none from hhalt], hout⟩

end Sweep

/-- **A sweeping machine for every nondeterministic time bound**: a problem decided in time `t` is
decided in time `t` plus `2 n + 2`, for instances of encoded length `n`, by a machine that sweeps
its input. -/
theorem DecidableInTime.exists_sweepsInput {α : Type*} {A : Set α} {enc : α ↪ List Bool}
    {t : α → ℕ} (h : DecidableInTime A enc t) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (ntm : MultiTapeNTM k Bool State),
      ntm.SweepsInput ∧ ntm.DecidesInTime enc A fun a => 2 * (enc a).length + 2 + t a := by
  obtain ⟨k, State, _, ntm, hdec⟩ := h
  exact ⟨k + 2, Bool ⊕ State, inferInstance, Sweep.sweep ntm, Sweep.sweepsInput_sweep ntm,
    fun a => ⟨Sweep.runsInTime_sweep (hdec a).1, (hdec a).2.trans Sweep.accepts_sweep.symm⟩⟩

end Turing.MultiTapeNTM
