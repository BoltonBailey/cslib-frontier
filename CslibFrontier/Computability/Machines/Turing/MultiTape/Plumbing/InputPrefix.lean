/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WhileInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin

/-!
# A stored prefix before the read-only input

A machine can read a prepared work word followed by the real input. It uses one additional work
tape for the prefix and never copies the suffix. A simulated step acts on the original work
tapes, then a routing step handles crossing the join. The route reads a blank after moving
towards the join, so it distinguishes that blank from the boundary at the opposite end.
-/

namespace Turing.MultiTapeTM.InputPrefix

public section

/-- Whether the simulated head reads the stored prefix or the physical input. -/
inductive Region where
  /-- The left blank or a symbol of the stored prefix. -/
  | stored
  /-- A symbol of the physical input or its right blank. -/
  | input
  deriving DecidableEq

instance : Finite Region := Finite.of_injective
  (fun r => match r with | .stored => false | .input => true)
  (by intro a b h; cases a <;> cases b <;> simp_all)

/-- A simulated instruction is followed by a routing step, including at the first halt. -/
inductive Control (Q : Type) where
  /-- Run an instruction using the active input head. -/
  | run (region : Region) (q : Q)
  /-- Check for a crossing after the movement and enter the next state. -/
  | route (region : Region) (checkJoin : Bool) (next : Option Q)

instance {Q : Type} [Finite Q] : Finite (Control Q) := by
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite Region
  exact Finite.of_injective
    (fun c => match c with
      | .run r q => (Sum.inl (r, q) : (Region × Q) ⊕ (Region × Bool × Option Q))
      | .route r d q => .inr (r, d, q))
    (by intro a b h; cases a <;> cases b <;> simp_all)

variable {k : ℕ} {Symbol Q : Type} {input : List Symbol}

private def execute (r : Region) (head : Option Symbol) (a : Turing.Action k Symbol Q) :
    Turing.Action (k + 1) Symbol (Control Q) where
  state := some (.route r (decide (a.inputTape = if r = .stored then .pos else .neg)) a.state)
  inputTape := if r = .input then a.inputTape else 0
  workTapes := Fin.lastCases
    (none, if r = .stored ∧ (a.inputTape ≠ .neg ∨ head.isSome) then a.inputTape else 0)
    a.workTapes
  output := a.output

private def route (r : Region) (checkJoin : Bool) (q : Option Q) (input pre : Option Symbol) :
    Turing.Action (k + 1) Symbol (Control Q) :=
  let intoInput := r = .stored ∧ checkJoin ∧ pre.isNone
  let intoPrefix := r = .input ∧ checkJoin ∧ input.isNone
  { state := q.map (.run (if intoInput then .input else if intoPrefix then .stored else r))
    inputTape := if intoInput then .pos else 0
    workTapes := Fin.lastCases (none, if intoPrefix then .neg else 0) (fun _ => (none, 0))
    output := none }

/-- Simulate a machine on a prepared nonempty prefix and the physical input. The extra tape
holds the prefix, blank on each side, with its head at the first symbol at entry. The physical
input head starts on its left blank. -/
noncomputable def machine (tm : MultiTapeTM k Symbol Q) : MultiTapeTM (k + 1) Symbol (Control Q) :=
  MultiTapeTM.ofTr (.run .stored tm.q₀) fun state input work =>
    match state with
    | .run r q =>
      let pre := work (Fin.last k)
      execute r pre (tm.tr q (if r = .stored then pre else input) (fun i => work i.castSucc))
    | .route r d q => route r d q input (work (Fin.last k))

/-- The simulator enters the stored-prefix phase. -/
theorem machine_q₀ (tm : MultiTapeTM k Symbol Q) :
    (machine tm).q₀ = .run .stored tm.q₀ := by
  simp [machine]

private def prefixTape (pre : List Symbol) (z : ℤ) : Option Symbol := inputAt pre z.toNat

private theorem prefixTape_eq_shiftedWord (pre : List Symbol) :
    prefixTape pre = fun z => tapeOfList pre (z - 1) := by
  funext z
  unfold prefixTape inputAt
  split_ifs with hz
  · exact ((tapeOfList_eq_none_iff _ _).mpr (Or.inl (by omega))).symm
  · rw [show z - 1 = ((z.toNat - 1 : ℕ) : ℤ) by omega, tapeOfList_ofNat]

private theorem prefixTape_isNone (pre : List Symbol) (z : ℤ) :
    (prefixTape pre z).isNone = true ↔ z ≤ 0 ∨ (pre.length : ℤ) < z := by
  rw [Option.isNone_iff_eq_none]
  unfold prefixTape inputAt
  split
  · have : z ≤ 0 := by omega
    simp [this]
  · rw [List.getElem?_eq_none_iff]
    omega

private theorem prefixTape_isSome (pre : List Symbol) (z : ℤ) :
    (prefixTape pre z).isSome = true ↔ 0 < z ∧ z ≤ (pre.length : ℤ) := by
  rw [← Bool.not_eq_false, Option.isSome_eq_false_iff, prefixTape_isNone]
  omega

private def region (pre : List Symbol) (p : ℕ) : Region :=
  if p ≤ pre.length then .stored else .input

private def physicalPos (pre input : List Symbol) (p : Fin ((pre ++ input).length + 2)) :
    Fin (input.length + 2) :=
  ⟨p.val - pre.length, by have := p.isLt; simp only [List.length_append] at this; omega⟩

private theorem movePos {n : ℕ} (p : Fin (n + 2)) (d : SignType) :
    (moveInputPos p d).val = match d with
      | .zero => p.val
      | .pos => min (p.val + 1) (n + 1)
      | .neg => p.val - 1 := by
  cases d with
  | zero => exact congrArg Fin.val (moveInputPos_zero p)
  | pos => exact val_moveInputPos_pos p
  | neg => exact val_moveInputPos_neg p

/-- A stable simulator configuration stores the prefix on its last work tape. The physical
input head is parked at the left blank while the virtual head reads the prefix. For an empty
prefix, a virtual head at position one enters directly in the physical-input phase. -/
def config (pre : List Symbol) (c : Cfg k Symbol Q (pre ++ input)) :
    Cfg (k + 1) Symbol (Control Q) input where
  state := c.state.map (.run (region pre c.inputPos.val))
  inputPos := physicalPos pre input c.inputPos
  workTapes := Fin.lastCases (prefixTape pre) c.workTapes
  workTapePos := Fin.lastCases (min c.inputPos.val (pre.length + 1) : ℕ) c.workTapePos
  output := c.output

/-- A nonempty prepared prefix occupies cells starting at one. All other word heads start
at zero, and the physical input head starts on the left blank. -/
theorem config_wordsCfg (pre : List Symbol) (hpre : pre ≠ []) (q : Option Q)
    (ws : Fin k → List Symbol) (out : List Symbol) :
    config pre (wordsCfg (pre ++ input) q ws out) =
      ⟨q.map (.run .stored), 0, Fin.lastCases (fun z => tapeOfList pre (z - 1))
        (fun i => tapeOfList (ws i)), Fin.lastCases 1 (fun _ => 0), out⟩ := by
  have hlen : 1 ≤ pre.length := List.length_pos_of_ne_nil hpre
  refine Cfg.ext ?_ ?_ ?_ ?_ rfl
  · simp [config, wordsCfg, region, hlen]
  · exact Fin.ext (Nat.sub_eq_zero_of_le hlen)
  · simp only [config, wordsCfg, prefixTape_eq_shiftedWord]
  · simp [config, wordsCfg]

/-- The simulator halts exactly when its stable source configuration has halted. -/
theorem config_halted_iff (pre : List Symbol) (c : Cfg k Symbol Q (pre ++ input)) :
    (config pre c).Halted ↔ c.Halted := Option.map_eq_none_iff

/-- Stable configurations retain the original machine's output. -/
@[simp] theorem config_output (pre : List Symbol) (c : Cfg k Symbol Q (pre ++ input)) :
    (config pre c).output = c.output := by simp [config]

/-- The original work heads keep their coordinates in a stable simulator configuration. -/
@[simp] theorem config_workTapePos (pre : List Symbol) (c : Cfg k Symbol Q (pre ++ input))
    (i : Fin k) : (config pre c).workTapePos i.castSucc = c.workTapePos i := by
  simp [config]

/-- Stable simulator configurations keep the contents of the original work tapes. -/
@[simp] theorem config_workTapes (pre : List Symbol) (c : Cfg k Symbol Q (pre ++ input))
    (i : Fin k) : (config pre c).workTapes i.castSucc = c.workTapes i := by
  simp [config]

private theorem workSymbol_config (pre : List Symbol) (c : Cfg k Symbol Q (pre ++ input))
    (i : Fin k) : (config pre c).workTapeSymbols i.castSucc = c.workTapeSymbols i := by
  simp only [Cfg.workTapeSymbols, config_workTapes, config_workTapePos]

private theorem activeSymbol_config (pre : List Symbol) (c : Cfg k Symbol Q (pre ++ input)) :
    (if region pre c.inputPos.val = .stored then (config pre c).workTapeSymbols (Fin.last k)
      else (config pre c).inputSymbol) = c.inputSymbol := by
  rw [c.inputSymbol_eq_inputAt]
  by_cases hp : c.inputPos.val ≤ pre.length
  · simp only [region, hp, ite_true, config, Cfg.workTapeSymbols, Fin.lastCases_last,
      min_eq_left (hp.trans (Nat.le_succ _)), prefixTape, Int.toNat_natCast, inputAt]
    by_cases hz : c.inputPos.val = 0
    · simp [hz]
    · have hi : c.inputPos.val - 1 < pre.length := by omega
      simp [hz, List.getElem?_append, hi]
  · rw [ite_eq_right (by simp [region, hp]), Cfg.inputSymbol_eq_inputAt]
    have hz : c.inputPos.val ≠ 0 := by omega
    have hv : (config pre c).inputPos.val = c.inputPos.val - pre.length := by rfl
    simp only [inputAt, hv, show c.inputPos.val - pre.length ≠ 0 by omega, hz, ite_false,
      List.getElem?_append, show ¬c.inputPos.val - 1 < pre.length by omega]
    congr 1
    omega

private theorem firstStep (tm : MultiTapeTM k Symbol Q) (pre : List Symbol)
    (c : Cfg k Symbol Q (pre ++ input)) (q : Q) (hq : c.state = some q) :
    (machine tm).step (config pre c) =
      (execute (region pre c.inputPos.val) ((config pre c).workTapeSymbols (Fin.last k))
        (tm.tr q c.inputSymbol c.workTapeSymbols)).apply (config pre c) := by
  have hstate : (config pre c).state = some (.run (region pre c.inputPos.val) q) := by
    simp [config, hq]
  rw [step_of_state hstate]
  simp only [machine, tr_ofTr, activeSymbol_config, workSymbol_config]

/-- Every live instruction on the concatenated input executes in two native steps. The second
step completes any boundary crossing, even if the instruction halts. -/
theorem step_step_config (tm : MultiTapeTM k Symbol Q) (pre : List Symbol)
    (c : Cfg k Symbol Q (pre ++ input)) (q : Q) (hq : c.state = some q) :
    (machine tm).step ((machine tm).step (config pre c)) = config pre (tm.step c) := by
  let r := region pre c.inputPos.val
  let a := tm.tr q c.inputSymbol c.workTapeSymbols
  let mid := (execute r ((config pre c).workTapeSymbols (Fin.last k)) a).apply (config pre c)
  have hfirst : (machine tm).step (config pre c) = mid := firstStep tm pre c q hq
  have hmid : mid.state =
      some (.route r (decide (a.inputTape = if r = .stored then .pos else .neg)) a.state) := rfl
  rw [hfirst, step_of_state hmid, step_of_state hq]
  simp only [machine, tr_ofTr]
  change (route r _ a.state mid.inputSymbol (mid.workTapeSymbols (Fin.last k))).apply mid =
    config pre (a.apply c)
  have hmidInput : mid.inputPos =
      moveInputPos (physicalPos pre input c.inputPos) (if r = .input then a.inputTape else 0) := rfl
  have hmidHead : mid.workTapePos (Fin.last k) =
      (min c.inputPos.val (pre.length + 1) : ℕ) +
        (if r = .stored ∧ (a.inputTape ≠ .neg ∨
          (prefixTape pre (min c.inputPos.val (pre.length + 1) : ℕ)).isSome)
          then a.inputTape else 0 : SignType) := by
    simp [mid, execute, config, Action.apply, Cfg.workTapeSymbols]
  have hmidRead : mid.workTapeSymbols (Fin.last k) =
      prefixTape pre (mid.workTapePos (Fin.last k)) := by
    simp [Cfg.workTapeSymbols, mid, execute, config, Action.apply]
  have hright :
      (r = .stored ∧
        decide (a.inputTape = if r = .stored then .pos else .neg) = true ∧
        (mid.workTapeSymbols (Fin.last k)).isNone = true) ↔
      c.inputPos.val = pre.length ∧ a.inputTape = .pos := by
    by_cases hp : c.inputPos.val ≤ pre.length
    · have hpr : r = .stored := by simp [r, region, hp]
      by_cases hd : a.inputTape = .pos
      · rw [hmidRead, hmidHead]
        have hd' : a.inputTape ≠ .neg := by rw [hd]; decide
        have hguard : r = .stored ∧ (a.inputTape ≠ .neg ∨
            (prefixTape pre (min c.inputPos.val (pre.length + 1) : ℕ)).isSome) :=
          ⟨hpr, Or.inl hd'⟩
        rw [ite_eq_left hguard]
        simp only [hpr, hd, min_eq_left (hp.trans (Nat.le_succ _)), SignType.cast,
          prefixTape_isNone, and_true, true_and, ite_true, decide_true]
        omega
      · simp only [hpr, ite_true, hd, decide_false, Bool.false_eq_true, false_and,
          and_false]
    · simp [show r = .input by simp [r, region, hp], show c.inputPos.val ≠ pre.length by omega]
  have hleft :
      (r = .input ∧
        decide (a.inputTape = if r = .stored then .pos else .neg) = true ∧
        mid.inputSymbol.isNone = true) ↔
      c.inputPos.val = pre.length + 1 ∧ a.inputTape = .neg := by
    by_cases hp : c.inputPos.val ≤ pre.length
    · simp [show r = .stored by simp [r, region, hp],
        show c.inputPos.val ≠ pre.length + 1 by omega]
    · have hpr : r = .input := by simp [r, region, hp]
      by_cases hd : a.inputTape = .neg
      · have hne : physicalPos pre input c.inputPos ≠ 0 := by
          intro h
          have := congrArg Fin.val h
          change c.inputPos.val - pre.length = 0 at this
          omega
        rw [Cfg.inputSymbol_eq_inputAt, hmidInput]
        simp only [hpr, reduceCtorEq, ite_false, ite_true, hd]
        rw [moveInputPos_neg_of_ne_left _ hne]
        simp only [inputAt, physicalPos, true_and, decide_true, and_true]
        have hb := c.inputPos.isLt
        simp only [List.length_append] at hb
        by_cases hz : c.inputPos.val - pre.length - 1 = 0
        · simp [show c.inputPos.val = pre.length + 1 by omega]
        · have hn : c.inputPos.val - pre.length - 1 - 1 < input.length := by omega
          simp [hz, List.getElem?_eq_getElem hn, show c.inputPos.val ≠ pre.length + 1 by omega]
      · simp only [hpr, reduceCtorEq, ite_false, hd, decide_false, Bool.false_eq_true,
          false_and, and_false]
  have hbound := c.inputPos.isLt
  simp only [List.length_append] at hbound
  refine Cfg.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) ?_
  · simp only [Action.apply_state, route, config, Action.apply_inputPos]
    simp only [hright, hleft]
    apply congrArg (fun r => a.state.map (Control.run r))
    simp only [r, region, movePos, List.length_append]
    cases a.inputTape <;> simp only [reduceCtorEq, and_true, and_false, ite_false] <;>
      split_ifs <;> first | rfl | exfalso; omega
  · apply Fin.ext
    simp only [Action.apply_inputPos, route, config, hmidInput, physicalPos]
    simp only [hright]
    by_cases hp : c.inputPos.val ≤ pre.length <;>
      cases a.inputTape <;> by_cases hlast : c.inputPos.val = pre.length <;>
      simp only [r, region, hp, hlast, le_refl, ite_true, ite_false, reduceCtorEq,
        and_true, and_false, movePos, List.length_append] <;> omega
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [mid, execute, route, config, Action.apply]
    · simp [mid, execute, route, config, Action.apply]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Action.apply_workTapePos, route, config, Fin.lastCases_last, hmidHead,
        prefixTape_isSome, Action.apply_inputPos]
      simp only [hleft]
      by_cases hp : c.inputPos.val ≤ pre.length <;>
        cases a.inputTape <;>
        simp only [r, region, hp, ite_true, ite_false, reduceCtorEq, and_true, and_false,
          true_and, false_and, ne_eq, not_false_eq_true, not_true_eq_false, true_or, false_or,
          movePos, List.length_append, SignType.cast] <;>
        (try split_ifs) <;> (try dsimp) <;> omega
    · simp [mid, execute, route, config, Action.apply]
  · simp [mid, execute, route, config, Action.apply]

/-- At even times, the simulator agrees with the corresponding source configuration.
Both runs remain stationary after their first halt. -/
theorem runFrom_config (tm : MultiTapeTM k Symbol Q) (pre : List Symbol)
    (c : Cfg k Symbol Q (pre ++ input)) (t : ℕ) :
    (machine tm).runFrom (config pre c) (2 * t) = config pre (tm.runFrom c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ, runFrom_add, ih, runFrom_succ, runFrom_succ, runFrom_succ]
    generalize tm.runFrom c t = d
    change (machine tm).step ((machine tm).step (config pre d)) = config pre (tm.step d)
    cases h : d.state with
    | none =>
      have hhalt : (config pre d).Halted := (config_halted_iff pre d).mpr h
      rw [step_of_halt hhalt, step_of_halt hhalt, step_of_halt h]
    | some q => exact step_step_config tm pre d q h

/-- Routing doubles the first halting time, with no early halts at odd times. -/
theorem haltsAt_config (tm : MultiTapeTM k Symbol Q) (pre : List Symbol)
    (c : Cfg k Symbol Q (pre ++ input)) {t : ℕ} (ht : tm.HaltsAt c t) :
    (machine tm).HaltsAt (config pre c) (2 * t) := by
  refine ⟨?_, ?_⟩
  · rw [runFrom_config, config_halted_iff]
    exact ht.halted
  · intro j hj hhalt
    have htime : j / 2 < t := by omega
    have hrun := ht.not_halted htime
    have hj' : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
    rcases hj' with heven | hodd
    · rw [heven, runFrom_config, config_halted_iff] at hhalt
      exact hrun hhalt
    · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hrun
      rw [hodd, runFrom_succ, runFrom_config, firstStep tm pre _ q hq] at hhalt
      exact Option.some_ne_none _ hhalt

/-- At the intermediate time, the original work heads have already moved to their next
source positions. This accounts for the original workspace at both native phases. -/
theorem workTapePos_runFrom_odd (tm : MultiTapeTM k Symbol Q) (pre : List Symbol)
    (c : Cfg k Symbol Q (pre ++ input)) (t : ℕ) (i : Fin k) :
    ((machine tm).runFrom (config pre c) (2 * t + 1)).workTapePos i.castSucc =
      (tm.runFrom c (t + 1)).workTapePos i := by
  rw [runFrom_succ, runFrom_config, runFrom_succ]
  generalize tm.runFrom c t = d
  cases h : d.state with
  | none =>
    rw [step_of_halt ((config_halted_iff pre d).mpr h), step_of_halt h, config_workTapePos]
  | some q =>
    rw [firstStep tm pre d q h, step_of_state h]
    simp [execute, Action.apply]

/-- The added work head stays within the prefix and its two blanks, including during routing. -/
theorem prefixHead_runFrom (tm : MultiTapeTM k Symbol Q) (pre : List Symbol)
    (c : Cfg k Symbol Q (pre ++ input)) (t : ℕ) :
    let x := ((machine tm).runFrom (config pre c) t).workTapePos (Fin.last k)
    0 ≤ x ∧ x ≤ (pre.length : ℤ) + 1 := by
  dsimp only
  have hstable (d : Cfg k Symbol Q (pre ++ input)) :
      0 ≤ (config pre d).workTapePos (Fin.last k) ∧
        (config pre d).workTapePos (Fin.last k) ≤ (pre.length : ℤ) + 1 := by
    simp only [config, Fin.lastCases_last]
    omega
  have hparity : t = 2 * (t / 2) ∨ t = 2 * (t / 2) + 1 := by omega
  rcases hparity with heven | hodd
  · rw [heven, runFrom_config]
    exact hstable _
  · rw [hodd, runFrom_succ, runFrom_config]
    generalize tm.runFrom c (t / 2) = d
    cases h : d.state with
    | none =>
      rw [step_of_halt ((config_halted_iff pre d).mpr h)]
      exact hstable _
    | some q =>
      let a := tm.tr q d.inputSymbol d.workTapeSymbols
      have hz : ((0 : SignType) : ℤ) = 0 := rfl
      cases hr : region pre d.inputPos.val with
      | stored =>
        -- Routing onto the real input leaves the prefix head where the first step put it.
        let mid := (machine tm).step (config pre d)
        have hmid : mid.state = some (.route .stored (decide (a.inputTape = .pos)) a.state) := by
          dsimp only [mid]
          rw [firstStep tm pre d q h, hr]
          simp only [Action.apply_state, execute, ite_true, a]
        have hh := congrArg (fun c => c.workTapePos (Fin.last k)) (step_step_config tm pre d q h)
        change ((machine tm).step mid).workTapePos (Fin.last k) = _ at hh
        rw [step_of_state hmid, machine, tr_ofTr] at hh
        simp only [Action.apply_workTapePos, route, Fin.lastCases_last, reduceCtorEq,
          false_and, ite_false, hz, add_zero] at hh
        change 0 ≤ mid.workTapePos (Fin.last k) ∧ mid.workTapePos (Fin.last k) ≤ _
        rw [hh]
        exact hstable _
      | input =>
        -- The first step moves only the physical input head.
        rw [firstStep tm pre d q h, hr]
        simpa only [Action.apply_workTapePos, execute, Fin.lastCases_last, reduceCtorEq,
          false_and, ite_false, hz, add_zero] using hstable d

/-- Through (2t) simulator steps the original work tapes use the source workspace through
(t) steps. The extra tape visits at most the length of the prefix plus its two blanks. -/
theorem space_runPath_le (tm : MultiTapeTM k Symbol Q) (pre : List Symbol)
    (c : Cfg k Symbol Q (pre ++ input)) (t : ℕ) :
    (MultiTapeNTM.RunPath.ofDeterministic (machine tm) (config pre c) (2 * t)).space ≤
      (MultiTapeNTM.RunPath.ofDeterministic tm c t).space + (pre.length + 2) := by
  let source := MultiTapeNTM.RunPath.ofDeterministic tm c t
  let sim := MultiTapeNTM.RunPath.ofDeterministic (machine tm) (config pre c) (2 * t)
  have hcore (i : Fin k) : sim.spaceUsedByTape i.castSucc ≤ source.spaceUsedByTape i := by
    apply sim.spaceUsedByTape_le_card
    rintro _ ⟨j, rfl⟩
    have hj : j.val < 2 * t + 1 := j.isLt
    apply source.mem_visitedByTapeHead.mpr
    have hparity : j.val = 2 * (j.val / 2) ∨ j.val = 2 * (j.val / 2) + 1 := by omega
    rcases hparity with heven | hodd
    · let m : Fin (source.length + 1) := ⟨j.val / 2, by change j.val / 2 < t + 1; omega⟩
      refine ⟨source m, ⟨m, rfl⟩, ?_⟩
      change (tm.runFrom c (j.val / 2)).workTapePos i =
        ((machine tm).runFrom (config pre c) j.val).workTapePos i.castSucc
      nth_rw 2 [heven]
      rw [runFrom_config, config_workTapePos]
    · let m : Fin (source.length + 1) := ⟨j.val / 2 + 1, by change _ < t + 1; omega⟩
      refine ⟨source m, ⟨m, rfl⟩, ?_⟩
      change (tm.runFrom c (j.val / 2 + 1)).workTapePos i =
        ((machine tm).runFrom (config pre c) j.val).workTapePos i.castSucc
      nth_rw 2 [hodd]
      exact (workTapePos_runFrom_odd tm pre c (j.val / 2) i).symm
  have hextra : sim.spaceUsedByTape (Fin.last k) ≤ pre.length + 2 := by
    refine (sim.spaceUsedByTape_le_card (S := Finset.Icc 0 ((pre.length : ℤ) + 1)) ?_).trans
      (by simp)
    rintro _ ⟨j, rfl⟩
    exact Finset.mem_Icc.mpr (prefixHead_runFrom tm pre c j.val)
  change sim.space ≤ source.space + (pre.length + 2)
  simp only [MultiTapeNTM.RunPath.space, Fin.sum_univ_castSucc]
  exact Nat.add_le_add (Finset.sum_le_sum fun i _ => hcore i) hextra

end

end Turing.MultiTapeTM.InputPrefix
