/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Configuration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.OutputSummary

/-!
# Replaying nondeterministic choices with fair coins

A nondeterministic machine with finitely many states and a binary alphabet has finitely many
actions. Its choice table `Turing.MultiTapeNTM.choiceTable` is one fixed finite fair-coin table
that replays a computation path from a list of coins. At a running configuration it scans the
permitted actions in a fixed order (`Turing.MultiTapeNTM.actions`), one coin per candidate: the
coin `true` takes the current candidate, the coin `false` moves on, and the last candidate is
taken under either coin. A step of the nondeterministic machine choosing the candidate of
(zero-based) index `j` therefore costs the coins `false^j true`, at most `Nat.card` of the action
type. Every coin list thus selects permitted actions, except at a stuck configuration, which has
none; there the table rejects: it halts without output.

The table emits nothing while it simulates. It records in its finite control whether the
simulated output is empty, exactly `[true]` or something else
(`Turing.OutputSummary`), and when the simulated machine halts it emits
`true` exactly when the simulated output is `[true]`.
So a running prefix of output `[true]` is never mistaken for acceptance. A halted table ignores
the remaining coins, which allows padding.

## Main definitions

* `Turing.MultiTapeNTM.actions`: the permitted actions, in a fixed order.
* `Turing.MultiTapeNTM.choiceTable`: the fair-coin table replaying choices. Its states
  `Turing.MultiTapeNTM.ChoiceTable.ScanState` record the simulated state, the candidate index
  and the track `Turing.OutputSummary` of the simulated output.

## Main results

* `Turing.MultiTapeNTM.accepts_of_runClosedCoins_choiceTable`: a coin list on which the table
  emits `[true]` encodes an accepting computation path.
* `Turing.MultiTapeNTM.exists_runClosedCoins_choiceTable`: a computation path of `t` steps ending
  halted with output `[true]` is encoded by at most `Nat.card (Action k Bool State) * t` coins,
  followed by arbitrary padding.
* `Turing.MultiTapeNTM.runsInTime_choiceTable`, `Turing.MultiTapeNTM.runsInSpace_choiceTable`:
  halting time `Nat.card (Action k Bool State) * T + 1` and exact work-space preservation for
  `choiceTable`.
-/

@[expose] public section

namespace Turing.MultiTapeNTM

variable {k : ℕ} {State : Type} [Finite State] {input : List Bool}

/-- The actions permitted by `ntm` at a state and read symbols, in a fixed order. -/
noncomputable def actions (ntm : MultiTapeNTM k Bool State) (state : State) (symbol : Option Bool)
    (work : Fin k → Option Bool) : List (Turing.Action k Bool State) :=
  (Set.toFinite {action | ntm.Tr state symbol work action}).toFinset.toList

variable (ntm : MultiTapeNTM k Bool State)

theorem mem_actions {state : State} {symbol : Option Bool} {work : Fin k → Option Bool}
    {action : Turing.Action k Bool State} :
    action ∈ ntm.actions state symbol work ↔ ntm.Tr state symbol work action := by
  simp [actions]

/-- There are at most as many permitted actions as actions. -/
theorem length_actions_le (state : State) (symbol : Option Bool) (work : Fin k → Option Bool) :
    (ntm.actions state symbol work).length ≤ Nat.card (Turing.Action k Bool State) := by
  classical
  have := Fintype.ofFinite (Turing.Action k Bool State)
  rw [actions, Finset.length_toList, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

namespace ChoiceTable

/-- The states of the choice table: the simulated state, the index of the candidate action, and
the track of the simulated output. -/
abbrev ScanState (k : ℕ) (State : Type) :=
  State × Fin (Nat.card (Turing.Action k Bool State) + 1) × OutputSummary

/-- Take a simulated action. Its output is recorded in the track instead of being emitted; when
it halts, `true` is emitted exactly when the simulated output is `[true]`. -/
noncomputable def perform (track : OutputSummary) (action : Turing.Action k Bool State) :
    Turing.Action k Bool (ScanState k State) :=
  match action.state with
  | some next =>
    ⟨action.inputTape, action.workTapes, none, some (next, 0, track.append action.output)⟩
  | none =>
    ⟨action.inputTape, action.workTapes,
      if track.append action.output = .accept then some true else none, none⟩

/-- One instruction of the choice table: take or skip the candidate `j`, or reject if there is
no such candidate. -/
noncomputable def scan : ScanState k State → Option Bool → (Fin k → Option Bool) → Bool →
    Turing.Action k Bool (ScanState k State)
  | (state, j, track), symbol, work, bit =>
    let candidates := ntm.actions state symbol work
    match candidates[j.val]? with
    | none => Action.idle none
    | some action =>
      if bit || j.val + 1 = candidates.length then perform track action
      else Action.idle (some (state, ⟨min (j.val + 1) (Nat.card (Turing.Action k Bool State)),
        Nat.lt_succ_of_le (min_le_right _ _)⟩, track))

end ChoiceTable

/-- **The choice table.** A fixed finite fair-coin table replaying the choices of `ntm`, one coin
per candidate action. -/
noncomputable def choiceTable : MultiTapePTM k Bool (ChoiceTable.ScanState k State) where
  initial := (ntm.q₀, 0, .empty)
  tr s symbol work _ bit := .step (ChoiceTable.scan ntm s symbol work bit) Empty.elim Empty.elim

namespace ChoiceTable

/-- A running instruction of the choice table applies `scan`. -/
theorem step_choiceTable {cfg : Cfg k Bool (ScanState k State) input} {s : ScanState k State}
    (h : cfg.state = some s) (bit : Bool) :
    (ntm.choiceTable.withCoin bit).toTM.step cfg =
      (scan ntm s cfg.inputSymbol cfg.workTapeSymbols bit).apply cfg := by
  rw [MultiTapeTM.step_of_state h, MultiTapeMachine.toTM, MultiTapeTM.tr_ofTr]
  rfl

/-- The table simulating the running configuration `c` in state `state`, before candidate `j`. -/
def scanCfg (c : Cfg k Bool State input) (state : State)
    (j : Fin (Nat.card (Turing.Action k Bool State) + 1)) : Cfg k Bool (ScanState k State) input :=
  ⟨some (state, j, OutputSummary.ofList c.output), c.inputPos, c.workTapes, c.workTapePos, []⟩

/-- The halted table after simulating the halted configuration `c`. -/
def haltCfg (c : Cfg k Bool State input) : Cfg k Bool (ScanState k State) input :=
  ⟨none, c.inputPos, c.workTapes, c.workTapePos, if c.output = [true] then [true] else []⟩

/-- The table simulating a configuration, before its first candidate. -/
noncomputable def simCfg (c : Cfg k Bool State input) : Cfg k Bool (ScanState k State) input :=
  match c.state with
  | some state => scanCfg c state 0
  | none => haltCfg c

/-- The table starts by simulating the initial configuration. -/
theorem initCfg_choiceTable (input : List Bool) :
    ntm.choiceTable.toNTM.initCfg input = simCfg (ntm.initCfg input) := rfl

omit [Finite State] in
/-- Taking a candidate simulates its step. -/
theorem apply_perform (c : Cfg k Bool State input) (state : State)
    (j : Fin (Nat.card (Turing.Action k Bool State) + 1)) (action : Turing.Action k Bool State) :
    (perform (OutputSummary.ofList c.output) action).apply (scanCfg c state j) =
      simCfg (action.apply c) := by
  rcases hs : action.state with _ | next
  · have hacc : (OutputSummary.ofList c.output).append action.output = .accept ↔
        c.output ++ action.output.toList = [true] := by
      rw [← OutputSummary.ofList_append, OutputSummary.ofList_eq_accept_iff]
    simp only [perform, hs, simCfg, haltCfg, Action.apply, scanCfg, Cfg.mk.injEq, true_and,
      List.nil_append, hacc]
    split_ifs <;> rfl
  · simp only [perform, hs, simCfg, scanCfg, Action.apply, Cfg.mk.injEq, Option.toList_none,
      List.append_nil, and_true]
    rw [OutputSummary.ofList_append]

variable {ntm}

section scan

variable {state : State} {symbol : Option Bool} {work : Fin k → Option Bool}
  {j : Fin (Nat.card (Turing.Action k Bool State) + 1)} {track : OutputSummary}
  {action : Turing.Action k Bool State}

theorem scan_of_getElem?_eq_none (hj : (ntm.actions state symbol work)[j.val]? = none)
    (bit : Bool) : scan ntm (state, j, track) symbol work bit = Action.idle none := by
  simp [scan, hj]

theorem scan_of_take (hj : (ntm.actions state symbol work)[j.val]? = some action) {bit : Bool}
    (hbit : bit = true ∨ j.val + 1 = (ntm.actions state symbol work).length) :
    scan ntm (state, j, track) symbol work bit = perform track action := by
  have hcond : (bit || decide (j.val + 1 = (ntm.actions state symbol work).length)) = true := by
    rcases hbit with rfl | h <;> simp [*]
  simp only [scan, hj, hcond, ↓reduceIte]

theorem scan_of_skip (hj : (ntm.actions state symbol work)[j.val]? = some action)
    (hlast : j.val + 1 ≠ (ntm.actions state symbol work).length) :
    scan ntm (state, j, track) symbol work false = Action.idle (some (state, ⟨j.val + 1,
      Nat.lt_succ_of_le (by
        have := ntm.length_actions_le state symbol work
        have := (List.getElem?_eq_some_iff.mp hj).1
        omega)⟩, track)) := by
  have hle : j.val + 1 ≤ Nat.card (Turing.Action k Bool State) := by
    have := ntm.length_actions_le state symbol work
    have := (List.getElem?_eq_some_iff.mp hj).1
    omega
  simp only [scan, hj, Bool.false_or, decide_eq_true_eq, hlast, ↓reduceIte, min_eq_left hle]

end scan

variable {c : Cfg k Bool State input} {state : State}
  {j : Fin (Nat.card (Turing.Action k Bool State) + 1)} {action : Turing.Action k Bool State}

/-- Skipping a candidate that is not the last moves to the next candidate. -/
theorem step_scanCfg_skip
    (hj : (ntm.actions state c.inputSymbol c.workTapeSymbols)[j.val]? = some action)
    (hlast : j.val + 1 ≠ (ntm.actions state c.inputSymbol c.workTapeSymbols).length) :
    (ntm.choiceTable.withCoin false).toTM.step (scanCfg c state j) =
      scanCfg c state ⟨j.val + 1, Nat.lt_succ_of_le (by
        have := ntm.length_actions_le state c.inputSymbol c.workTapeSymbols
        have := (List.getElem?_eq_some_iff.mp hj).1
        omega)⟩ := by
  rw [step_choiceTable ntm rfl]
  change (scan ntm (state, j, _) c.inputSymbol c.workTapeSymbols false).apply _ = _
  rw [scan_of_skip hj hlast, Action.apply_idle]
  rfl

/-- Taking a candidate, under the coin `true` or as the last candidate, simulates its step. -/
theorem step_scanCfg_take
    (hj : (ntm.actions state c.inputSymbol c.workTapeSymbols)[j.val]? = some action) {bit : Bool}
    (hbit : bit = true ∨ j.val + 1 = (ntm.actions state c.inputSymbol c.workTapeSymbols).length) :
    (ntm.choiceTable.withCoin bit).toTM.step (scanCfg c state j) = simCfg (action.apply c) := by
  rw [step_choiceTable ntm rfl]
  change (scan ntm (state, j, _) c.inputSymbol c.workTapeSymbols bit).apply _ = _
  rw [scan_of_take hj hbit]
  exact apply_perform c state j action

/-- Without a candidate `j`, the table rejects: it halts without output. -/
theorem step_scanCfg_reject
    (hj : (ntm.actions state c.inputSymbol c.workTapeSymbols)[j.val]? = none) (bit : Bool) :
    (ntm.choiceTable.withCoin bit).toTM.step (scanCfg c state j) =
      ⟨none, c.inputPos, c.workTapes, c.workTapePos, []⟩ := by
  rw [step_choiceTable ntm rfl]
  change (scan ntm (state, j, _) c.inputSymbol c.workTapeSymbols bit).apply _ = _
  rw [scan_of_getElem?_eq_none hj, Action.apply_idle]
  rfl

/-! ### Soundness -/

/-- The configurations reachable by replaying coins: simulating a reachable running
configuration, rejected, or accepted after an accepting computation path. -/
def Replayable (ntm : MultiTapeNTM k Bool State) (input : List Bool)
    (b : Cfg k Bool (ScanState k State) input) : Prop :=
  (∃ (p : ntm.ComputationPath input) (state : State) (j : _), p.last.state = some state ∧
    b = scanCfg p.last state j) ∨
  (b.state = none ∧ b.output = []) ∨
  (b.state = none ∧ b.output = [true] ∧ ntm.Accepts input)

/-- Every coin preserves replayability. -/
theorem Replayable.step {b : Cfg k Bool (ScanState k State) input}
    (h : Replayable ntm input b) (bit : Bool) :
    Replayable ntm input ((ntm.choiceTable.withCoin bit).toTM.step b) := by
  rcases h with ⟨p, state, j, hstate, rfl⟩ | ⟨hhalt, hout⟩ | ⟨hhalt, hout, hacc⟩
  · rcases hj : (ntm.actions state p.last.inputSymbol p.last.workTapeSymbols)[j.val]? with
      _ | action
    · rw [step_scanCfg_reject hj]
      exact .inr (.inl ⟨rfl, rfl⟩)
    have hmem := List.mem_of_getElem? hj
    have hstep : ntm.Step p.last (action.apply p.last) := by
      simp only [Step, hstate]
      exact ⟨action, (ntm.mem_actions).mp hmem, rfl⟩
    obtain ⟨q, -, hq⟩ := ComputationPath.exists_snoc p hstep
    have htake : ∀ bit : Bool,
        bit = true ∨ j.val + 1 = (ntm.actions state p.last.inputSymbol
          p.last.workTapeSymbols).length →
        Replayable ntm input
          ((ntm.choiceTable.withCoin bit).toTM.step (scanCfg p.last state j)) := by
      intro bit hbit
      rw [step_scanCfg_take hj hbit, ← hq]
      rcases hs : q.last.state with _ | next
      · simp only [simCfg, hs, haltCfg]
        by_cases hout : q.last.output = [true]
        · exact .inr (.inr ⟨rfl, by simp [hout], q, hs, hout⟩)
        · exact .inr (.inl ⟨rfl, by simp [hout]⟩)
      · simp only [simCfg, hs]
        exact .inl ⟨q, next, 0, hs, rfl⟩
    by_cases hlast : j.val + 1 = (ntm.actions state p.last.inputSymbol
        p.last.workTapeSymbols).length
    · exact htake bit (.inr hlast)
    · cases bit
      · rw [step_scanCfg_skip hj hlast]
        exact .inl ⟨p, state, _, hstate, rfl⟩
      · exact htake true (.inl rfl)
  · rw [MultiTapeTM.step_of_halt hhalt]
    exact .inr (.inl ⟨hhalt, hout⟩)
  · rw [MultiTapeTM.step_of_halt hhalt]
    exact .inr (.inr ⟨hhalt, hout, hacc⟩)

/-! ### Completeness -/

/-- One step is replayed by at most `Nat.card` coins (none when halted). -/
theorem exists_coins_step {c c' : Cfg k Bool State input} (h : ntm.Step c c') :
    ∃ coins : List Bool, coins.length ≤ Nat.card (Turing.Action k Bool State) ∧
      ntm.choiceTable.stepCoins coins (simCfg c) = simCfg c' := by
  rcases hstate : c.state with _ | state
  · obtain rfl := (step_of_halt hstate).mp h
    exact ⟨[], Nat.zero_le _, rfl⟩
  · simp only [Step, hstate] at h
    obtain ⟨action, htr, rfl⟩ := h
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ((ntm.mem_actions).mpr htr)
    have hlen := ntm.length_actions_le state c.inputSymbol c.workTapeSymbols
    -- skip the first `i` candidates
    have hskip : ∀ i (hi : i ≤ j), ntm.choiceTable.stepCoins (List.replicate i false)
        (scanCfg c state 0) = scanCfg c state ⟨i, by omega⟩ := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [List.replicate_succ', MultiTapePTM.stepCoins_append, ih (by omega),
          MultiTapePTM.stepCoins_cons, MultiTapePTM.stepCoins_nil]
        obtain ⟨a, ha⟩ : ∃ a, (ntm.actions state c.inputSymbol c.workTapeSymbols)[i]? = some a :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        exact step_scanCfg_skip (j := ⟨i, by omega⟩) ha (by change i + 1 ≠ _; omega)
    refine ⟨List.replicate j false ++ [true], by
      simp only [List.length_append, List.length_replicate, List.length_singleton]; omega, ?_⟩
    rw [MultiTapePTM.stepCoins_append]
    simp only [simCfg, hstate]
    rw [hskip j le_rfl, MultiTapePTM.stepCoins_cons, MultiTapePTM.stepCoins_nil]
    exact step_scanCfg_take (j := ⟨j, by omega⟩) (by simp [← hget]) (.inl rfl)

/-- A run path is replayed from the simulation of its head by at most `Nat.card` coins per step.
Halted steps need no coins. -/
theorem exists_coins_runPath (p : ntm.RunPath input) :
    ∃ coins : List Bool, coins.length ≤ Nat.card (Turing.Action k Bool State) * p.length ∧
      ntm.choiceTable.stepCoins coins (simCfg p.head) = simCfg p.last := by
  induction p using RelSeries.inductionOn' with
  | singleton c => exact ⟨[], by simp, rfl⟩
  | snoc p c hc ih =>
    obtain ⟨coins, hlen, hcoins⟩ := ih
    simp only [RelSeries.head_snoc, RelSeries.last_snoc, RelSeries.snoc_length]
    obtain ⟨more, hmore, hstep⟩ := exists_coins_step hc
    refine ⟨coins ++ more, ?_, ?_⟩
    · rw [List.length_append, Nat.mul_succ]
      omega
    · rw [MultiTapePTM.stepCoins_append, hcoins, hstep]

/-- A halted table ignores further coins. -/
theorem stepCoins_haltCfg (c : Cfg k Bool State input) (coins : List Bool) :
    ntm.choiceTable.stepCoins coins (haltCfg c) = haltCfg c := by
  induction coins with
  | nil => rfl
  | cons bit coins ih =>
    rw [MultiTapePTM.stepCoins_cons, MultiTapeTM.step_of_halt rfl]
    exact ih

end ChoiceTable

open ChoiceTable

variable {ntm}

/-- **Soundness.** A coin list on which the choice table emits `[true]` encodes an accepting
computation path. -/
theorem accepts_of_runClosedCoins_choiceTable {coins : List Bool}
    (h : ntm.choiceTable.runClosedCoins coins input = [true]) : ntm.Accepts input := by
  have hinit : Replayable ntm input (ntm.choiceTable.toNTM.initCfg input) :=
    .inl ⟨⟨RelSeries.singleton _ (ntm.initCfg input), rfl⟩, ntm.q₀, 0, rfl, rfl⟩
  have hreplay : ∀ (coins : List Bool) (b : Cfg k Bool (ScanState k State) input),
      Replayable ntm input b → Replayable ntm input (ntm.choiceTable.stepCoins coins b) := by
    intro coins
    induction coins with
    | nil => exact fun _ hb => hb
    | cons bit coins ih => exact fun b hb => ih _ (hb.step bit)
  have hout : (ntm.choiceTable.stepCoins coins (ntm.choiceTable.toNTM.initCfg input)).output =
      [true] := by
    rw [MultiTapePTM.initCfg_toNTM, ← MultiTapePTM.tapes_runClosedConfigFromCoins]
    exact h
  rcases hreplay coins _ hinit with ⟨p, state, j, -, hb⟩ | ⟨-, hnil⟩ | ⟨-, -, hacc⟩
  · rw [hb] at hout
    simp [scanCfg] at hout
  · rw [hnil] at hout
    simp at hout
  · exact hacc

/-- **Completeness.** A computation path of `t` steps ending halted with output `[true]` is
encoded by at most `Nat.card (Action k Bool State) * t` coins, after which any padding is
ignored. -/
theorem exists_runClosedCoins_choiceTable (p : ntm.ComputationPath input) (hhalt : p.last.Halted)
    (hout : p.last.output = [true]) :
    ∃ coins : List Bool, coins.length ≤ Nat.card (Turing.Action k Bool State) * p.time ∧
      ∀ padding, ntm.choiceTable.runClosedCoins (coins ++ padding) input = [true] := by
  obtain ⟨coins, hlen, hcoins⟩ := exists_coins_runPath p.toRunPath
  refine ⟨coins, hlen, fun padding => ?_⟩
  have hsim : simCfg p.last = haltCfg p.last := by
    simp only [simCfg, show p.last.state = none from hhalt]
  rw [MultiTapePTM.runClosedCoins, MultiTapePTM.tapes_runClosedConfigFromCoins,
    ← MultiTapePTM.initCfg_toNTM, initCfg_choiceTable, ← p.head_eq,
    MultiTapePTM.stepCoins_append, hcoins, hsim, stepCoins_haltCfg]
  simp [haltCfg, hout]

private theorem choiceTable_runPath_invariant (p : ntm.choiceTable.toNTM.RunPath input)
    (hhead : p.head = ntm.choiceTable.toNTM.initCfg input) :
    ∃ q : ntm.ComputationPath input,
      (∀ i, RunPath.visitedByTapeHead p i ⊆ RunPath.visitedByTapeHead q.toRunPath i) ∧
      (p.last.state = none ∨
        ∃ (state : State) (j : Fin (Nat.card (Turing.Action k Bool State) + 1)),
          q.last.state = some state ∧ p.last = scanCfg q.last state j ∧
          p.length ≤ Nat.card (Turing.Action k Bool State) * q.time + j.val) := by
  induction p using RelSeries.inductionOn' with
  | singleton x =>
    subst hhead
    exact ⟨⟨RelSeries.singleton _ (ntm.initCfg input), rfl⟩, fun i z hz => by
      simpa [RunPath.mem_visitedByTapeHead, RelSeries.mem_def, RelSeries.singleton,
        MultiTapeNTM.initCfg, Cfg.init] using hz, Or.inr ⟨ntm.q₀, 0, rfl, rfl, by simp⟩⟩
  | snoc p d hd ih =>
    obtain ⟨q, hvis, hlast⟩ := ih (by simpa using hhead)
    have hsame (hc : d.workTapePos = p.last.workTapePos) (i : Fin k) :
        RunPath.visitedByTapeHead (p.snoc d hd) i ⊆ RunPath.visitedByTapeHead q.toRunPath i := by
      rw [RunPath.visitedByTapeHead_snoc, hc]
      exact Finset.insert_subset
        (hvis i ((RunPath.mem_visitedByTapeHead p).mpr ⟨p.last, p.last_mem, rfl⟩)) (hvis i)
    obtain ⟨bit, rfl⟩ := (ntm.choiceTable.step_toNTM_iff).mp hd
    simp only [RelSeries.last_snoc, RelSeries.snoc_length]
    rcases hlast with hhalt | ⟨state, j, hstate, hscan, hlen⟩
    · exact ⟨q, hsame (by rw [MultiTapeTM.step_of_halt hhalt]),
        Or.inl (by simpa [MultiTapeTM.step_of_halt hhalt] using hhalt)⟩
    · have hscan_wp : q.last.workTapePos = p.last.workTapePos := congrArg Cfg.workTapePos hscan.symm
      rcases hj : (ntm.actions state q.last.inputSymbol q.last.workTapeSymbols)[j.val]? with
        _ | action
      · exact ⟨q, hsame ((congrArg Cfg.workTapePos ((congrArg _ hscan).trans
          (step_scanCfg_reject hj bit))).trans hscan_wp),
          Or.inl (by simp [hscan, step_scanCfg_reject hj])⟩
      · have hlen_j := (List.getElem?_eq_some_iff.mp hj).1
        have hlen_card := ntm.length_actions_le state q.last.inputSymbol q.last.workTapeSymbols
        have hstep : ntm.Step q.last (action.apply q.last) := by
          simp only [Step, hstate]
          exact ⟨action, (ntm.mem_actions).mp (List.mem_of_getElem? hj), rfl⟩
        let q' : ntm.ComputationPath input :=
          ⟨q.toRunPath.snoc (action.apply q.last) hstep, by simpa using q.head_eq⟩
        by_cases htake :
            bit = true ∨
              j.val + 1 = (ntm.actions state q.last.inputSymbol q.last.workTapeSymbols).length
        · have heq :
              (ntm.choiceTable.withCoin bit).toTM.step p.last = simCfg (action.apply q.last) := by
            rw [hscan, step_scanCfg_take hj htake]
          have hvis' (i : Fin k) :
              RunPath.visitedByTapeHead (p.snoc _ hd) i ⊆
                RunPath.visitedByTapeHead q'.toRunPath i := by
            rw [RunPath.visitedByTapeHead_snoc, heq,
              show (simCfg (action.apply q.last)).workTapePos i =
                (action.apply q.last).workTapePos i by
                cases h : action.state <;> simp [simCfg, h, scanCfg, haltCfg]]
            simpa [q', RunPath.visitedByTapeHead_snoc] using Finset.insert_subset_insert _ (hvis i)
          cases hs : action.state with
          | none => exact ⟨q', hvis', Or.inl (by simp [heq, simCfg, hs, haltCfg])⟩
          | some next =>
            refine ⟨q', hvis', Or.inr ⟨next, 0, by simp [q', hs],
              by simpa [q', simCfg, hs] using heq, ?_⟩⟩
            have hq't : q'.time = q.time + 1 := RelSeries.snoc_length q.toRunPath _ hstep
            rw [hq't, Nat.mul_succ, Fin.val_zero, Nat.add_zero]
            omega
        · obtain ⟨rfl, hne⟩ : bit = false ∧
              j.val + 1 ≠ (ntm.actions state q.last.inputSymbol q.last.workTapeSymbols).length := by
            simpa [not_or] using htake
          exact ⟨q, hsame ((congrArg Cfg.workTapePos ((congrArg _ hscan).trans
            (step_scanCfg_skip hj hne))).trans hscan_wp),
            Or.inr ⟨state, _, hstate, by simpa [hscan] using step_scanCfg_skip hj hne,
              by dsimp only; omega⟩⟩

/-- **Choice-table halting time**: if `ntm` halts on `input` within `T` steps, then
`ntm.choiceTable` halts on every coin branch within `Nat.card (Action k Bool State) * T + 1`
steps. -/
theorem runsInTime_choiceTable (ntm : MultiTapeNTM k Bool State) {T : ℕ}
    (ht : ntm.RunsInTime input T) :
    ntm.choiceTable.toNTM.RunsInTime input (Nat.card (Turing.Action k Bool State) * T + 1) := by
  intro p htime
  rcases choiceTable_runPath_invariant p.toRunPath p.head_eq with
    ⟨q, -, hhalt | ⟨state, j, hstate, -, hlen⟩⟩
  · exact hhalt
  · exfalso
    have hlt : q.time < T := by
      by_contra hge
      have h := ht q (Nat.le_of_not_lt hge)
      simp [Cfg.Halted, hstate] at h
    have hmul : Nat.card (Turing.Action k Bool State) * q.time +
        Nat.card (Turing.Action k Bool State) ≤ Nat.card (Turing.Action k Bool State) * T := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hlt
    have hj := j.isLt
    change Nat.card (Turing.Action k Bool State) * T + 1 ≤ p.toRunPath.length at htime
    omega

/-- **Choice-table work space**: `ntm.choiceTable` preserves work-tape space bounds identically. -/
theorem runsInSpace_choiceTable (ntm : MultiTapeNTM k Bool State) {S : ℕ}
    (hs : ntm.RunsInSpace input S) :
    ntm.choiceTable.toNTM.RunsInSpace input S := fun p => by
  obtain ⟨q, hvis, -⟩ := choiceTable_runPath_invariant p.toRunPath p.head_eq
  calc p.space = ∑ i, (RunPath.visitedByTapeHead p.toRunPath i).card := rfl
    _ ≤ ∑ i, (RunPath.visitedByTapeHead q.toRunPath i).card :=
      Finset.sum_le_sum fun i _ => Finset.card_le_card (hvis i)
    _ ≤ S := hs q

end Turing.MultiTapeNTM
