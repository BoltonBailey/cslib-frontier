/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Games.ParitySmallProgressUB
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Checked tests for Jurdziński small progress measures (`ParitySmallProgressUB`)

Module-client checks exercising positive, negative, mixed, combinatorial trace-count, and boundary
behavior of `CslibFrontier.Algorithms.Games.ParitySmallProgressUB`:

* (a) 3-vertex, 3-priority Even-wins game verifying `leastProgressMeasure`, `evenStrategy`,
  `fintype_card_progVal`, and `evenWinsFrom_iff_leastProgressMeasure_ne_top`;
* (b) 2-vertex, 3-priority Odd-wins odd cycle verifying `leastProgressMeasure` hits `⊤`,
  `oddWinsFrom_iff_leastProgressMeasure_eq_top`, and `odd_positional_beats_history_strategy`
  (including `ConformsTo` and prefix-history matching);
* (c) 4-vertex, 3-priority (`d = 3`) mixed winning-region game computing `leastProgressMeasure`,
  `evenStrategy`, `positional_determinacy`, an explicit 6-step `StrictLiftTrace` matching
  `leastProgressMeasure` with `strictLiftEdgeWork_le_of_d_le_three`, `inEdgeTriggerWork_le`,
  `maxTotalRank_le_of_d_le_three`, and `win_vertex_lift_lt_n_of_d_le_three`, plus
  `exists_strictLiftTrace_eq_leastProgressMeasure`;
* (d) 1-player Even games (`d = 2` co-Büchi and `d = 4` multi-vertex mixed-priority cycle) checking
  `onePlayerEvenSolve`, `onePlayerEven_win_iff_evenCycle`, and `maxTotalRank_le_of_d_le_three`;
* (e) `n = 0` empty-game boundary (`d = 0` and `d = 3`) and `d = 1` boundary
  (`leastProgressMeasure_eq_bot_of_d_le_one`);
* (f) balanced `n = 3, d = 4` (`k = 2`) witness attaining equality `6 = 3 * 2` in
  `maxRank_discrete_balanced_bound` and checking `maxRank_am_gm_bound` and `maxRank_le_two_pow`;
* complete axiom audit via `#guard_msgs (whitespace := lax) in #print axioms` on all 77 public
  theorems and all 9 public instances, strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Games.ParitySmallProgressUB

open Cslib.Algorithms.Games.ParitySPM

/-! ### (a) Even-wins 3-priority game -/

private def evenWin3Game : ParityGame 3 3 where
  owner := ![.even, .odd, .even]
  prio := ![2, 1, 1]
  edge u v :=
    match u.val, v.val with
    | 0, 1 => true
    | 1, 0 => true
    | 1, 2 => true
    | 2, 0 => true
    | _, _ => false
  total v := by
    fin_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩

example : evenWin3Game.maxRank = 3 ∧ evenWin3Game.edgeCount = 4 := by decide

example : Fintype.card (ProgVal evenWin3Game) = 4 := by
  rw [fintype_card_progVal]
  decide

example :
    (leastProgressMeasure evenWin3Game 0).rank = 0 ∧
    (leastProgressMeasure evenWin3Game 1).rank = 2 ∧
    (leastProgressMeasure evenWin3Game 2).rank = 1 := by decide

example :
    evenStrategy evenWin3Game (leastProgressMeasure evenWin3Game) 0 = 1 ∧
    evenStrategy evenWin3Game (leastProgressMeasure evenWin3Game) 2 = 0 := by decide

example : EvenWinsFrom evenWin3Game 0 ∧ EvenWinsFrom evenWin3Game 1 ∧
    EvenWinsFrom evenWin3Game 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [evenWinsFrom_iff_leastProgressMeasure_ne_top] <;>
    decide

/-! ### (b) Odd-wins odd-cycle game -/

private def oddCycleGame : ParityGame 2 3 where
  owner := ![.even, .odd]
  prio := ![1, 1]
  edge u v :=
    match u.val, v.val with
    | 0, 1 => true
    | 1, 0 => true
    | _, _ => false
  total v := by
    fin_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

example :
    leastProgressMeasure oddCycleGame 0 = ⊤ ∧
    leastProgressMeasure oddCycleGame 1 = ⊤ := by decide

example :
    OddWinsFrom oddCycleGame 0 ∧ OddWinsFrom oddCycleGame 1 ∧ ¬ EvenWinsFrom oddCycleGame 0 := by
  have h0 : OddWinsFrom oddCycleGame 0 :=
    (oddWinsFrom_iff_leastProgressMeasure_eq_top oddCycleGame 0).mpr (by decide)
  have h1 : OddWinsFrom oddCycleGame 1 :=
    (oddWinsFrom_iff_leastProgressMeasure_eq_top oddCycleGame 1).mpr (by decide)
  exact ⟨h0, h1, fun hEv => not_evenWinsFrom_and_oddWinsFrom oddCycleGame 0 ⟨hEv, h0⟩⟩

example :
    let σH : List (Fin 2) → Fin 2 := fun _ => 1
    ∃ σO : Fin 2 → Fin 2, ∃ π : ℕ → Fin 2,
      IsValidPlay oddCycleGame π ∧ π 0 = 0 ∧ ConformsTo oddCycleGame .odd σO π ∧
      (∀ t : ℕ, oddCycleGame.owner (π t) = .even →
        π (t + 1) = σH ((List.range (t + 1)).map π)) ∧
      OddWinsPlay oddCycleGame π := by
  intro σH
  obtain ⟨σO, hO⟩ := (oddWinsFrom_iff_leastProgressMeasure_eq_top oddCycleGame 0).mpr (by decide)
  have hH : ∀ h : List (Fin 2), (hne : h ≠ []) →
      oddCycleGame.owner (h.getLast hne) = .even →
      oddCycleGame.edge (h.getLast hne) (σH h) = true := by
    intro h hne hown
    have h0 : h.getLast hne = 0 := by
      generalize h.getLast hne = v at hown ⊢
      fin_cases v
      · rfl
      · simp [oddCycleGame] at hown
    rw [h0]
    decide
  exact ⟨σO, odd_positional_beats_history_strategy hO (Set.mem_singleton 0) σH hH⟩

/-! ### (c) Mixed winning-region 4-vertex / 3-priority game -/

private def mixedGame4 : ParityGame 4 3 where
  owner := ![.even, .odd, .odd, .even]
  prio := ![2, 1, 1, 1]
  edge u v :=
    match u.val, v.val with
    | 0, 1 => true
    | 0, 2 => true
    | 1, 0 => true
    | 2, 3 => true
    | 2, 0 => true
    | 3, 2 => true
    | _, _ => false
  total v := by
    fin_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩

example :
    (leastProgressMeasure mixedGame4 0).rank = 0 ∧
    (leastProgressMeasure mixedGame4 1).rank = 1 ∧
    leastProgressMeasure mixedGame4 2 = ⊤ ∧
    leastProgressMeasure mixedGame4 3 = ⊤ := by decide

example : evenStrategy mixedGame4 (leastProgressMeasure mixedGame4) 0 = 1 := by decide

example :
    EvenWinsFrom mixedGame4 0 ∧ EvenWinsFrom mixedGame4 1 ∧
    OddWinsFrom mixedGame4 2 ∧ OddWinsFrom mixedGame4 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (evenWinsFrom_iff_leastProgressMeasure_ne_top mixedGame4 0).mpr (by decide)
  · exact (evenWinsFrom_iff_leastProgressMeasure_ne_top mixedGame4 1).mpr (by decide)
  · exact (oddWinsFrom_iff_leastProgressMeasure_eq_top mixedGame4 2).mpr (by decide)
  · exact (oddWinsFrom_iff_leastProgressMeasure_eq_top mixedGame4 3).mpr (by decide)

private def mixedTrace : List (Fin 4) := [1, 2, 3, 2, 3, 2]

private theorem mixedTrace_valid : StrictLiftTrace mixedGame4 mixedTrace (fun _ => ⊥) := by
  simp only [mixedTrace, StrictLiftTrace]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩

example :
    applyLifts mixedGame4 mixedTrace (fun _ => ⊥) = leastProgressMeasure mixedGame4 := by
  apply strictLiftTrace_eq_leastProgressMeasure
  intro v
  fin_cases v <;> decide

example :
    strictLiftEdgeWork mixedGame4 mixedTrace = 9 ∧
    strictLiftEdgeWork mixedGame4 mixedTrace ≤ mixedGame4.edgeCount * mixedGame4.maxRank ∧
    inEdgeTriggerWork mixedGame4 mixedTrace ≤ mixedGame4.edgeCount * mixedGame4.maxRank ∧
    strictLiftEdgeWork mixedGame4 mixedTrace ≤ mixedGame4.edgeCount * (4 + 1) ∧
    mixedGame4.maxTotalRank ≤ 4 * (4 + 1) :=
  ⟨by decide, strictLiftEdgeWork_le mixedTrace_valid, inEdgeTriggerWork_le mixedTrace_valid,
    strictLiftEdgeWork_le_of_d_le_three (by omega) mixedTrace_valid,
    maxTotalRank_le_of_d_le_three mixedGame4 (by omega)⟩

example :
    ∃ vs : List (Fin 4),
      StrictLiftTrace mixedGame4 vs (fun _ => ⊥) ∧
      applyLifts mixedGame4 vs (fun _ => ⊥) = leastProgressMeasure mixedGame4 :=
  exists_strictLiftTrace_eq_leastProgressMeasure mixedGame4

example :
    ∃ σO : Fin 4 → Fin 4,
      IsWinningStrategyEvenOn mixedGame4 (evenStrategy mixedGame4 (leastProgressMeasure mixedGame4))
        {v | leastProgressMeasure mixedGame4 v ≠ ⊤} ∧
      IsWinningStrategyOddOn mixedGame4 σO {v | leastProgressMeasure mixedGame4 v = ⊤} :=
  positional_determinacy mixedGame4

example : mixedTrace.count 1 < 4 :=
  win_vertex_lift_lt_n_of_d_le_three (by omega) mixedTrace_valid (by decide)

/-! ### (d) `d = 2` co-Büchi and `d = 4` multi-vertex cycle 1-player Even checks -/

private def coBuchiOnePlayer : ParityGame 3 2 where
  owner := ![.even, .even, .even]
  prio := ![0, 1, 1]
  edge u v :=
    match u.val, v.val with
    | 0, 0 => true
    | 1, 0 => true
    | 1, 2 => true
    | 2, 2 => true
    | _, _ => false
  total v := by
    fin_cases v
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

example :
    onePlayerEvenSolve coBuchiOnePlayer 0 = true ∧
    onePlayerEvenSolve coBuchiOnePlayer 1 = true ∧
    onePlayerEvenSolve coBuchiOnePlayer 2 = false := by decide

example :
    leastProgressMeasure coBuchiOnePlayer 0 ≠ ⊤ ∧
    leastProgressMeasure coBuchiOnePlayer 1 ≠ ⊤ ∧
    leastProgressMeasure coBuchiOnePlayer 2 = ⊤ := by
  have h1 : IsOnePlayerEven coBuchiOnePlayer := fun v => by fin_cases v <;> rfl
  refine ⟨(onePlayerEvenSolve_iff_leastProgressMeasure h1 0).mp (by decide),
    (onePlayerEvenSolve_iff_leastProgressMeasure h1 1).mp (by decide), ?_⟩
  by_contra hne
  have htrue := (onePlayerEvenSolve_iff_leastProgressMeasure h1 2).mpr hne
  exact absurd htrue (by decide)

example : coBuchiOnePlayer.maxTotalRank ≤ 3 * (3 + 1) :=
  maxTotalRank_le_of_d_le_three coBuchiOnePlayer (by omega)

private def cycle4OnePlayer : ParityGame 4 4 where
  owner := ![.even, .even, .even, .even]
  prio := ![2, 1, 3, 3]
  edge u v :=
    match u.val, v.val with
    | 0, 1 => true
    | 1, 0 => true
    | 2, 1 => true
    | 2, 3 => true
    | 3, 3 => true
    | _, _ => false
  total v := by
    fin_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩

example :
    onePlayerEvenSolve cycle4OnePlayer 0 = true ∧
    onePlayerEvenSolve cycle4OnePlayer 1 = true ∧
    onePlayerEvenSolve cycle4OnePlayer 2 = true ∧
    onePlayerEvenSolve cycle4OnePlayer 3 = false := by decide

example :
    (∃ c : Fin 4, ReachInLe cycle4OnePlayer 2 c (4 - 1) ∧ HasBoundedEvenCycle cycle4OnePlayer c) ∧
    ¬ (∃ c : Fin 4, ReachInLe cycle4OnePlayer 3 c (4 - 1) ∧
      HasBoundedEvenCycle cycle4OnePlayer c) := by
  have h1 : IsOnePlayerEven cycle4OnePlayer := fun v => by fin_cases v <;> rfl
  refine ⟨(onePlayerEven_win_iff_evenCycle h1 2).mp
    ((onePlayerEvenSolve_iff_leastProgressMeasure h1 2).mp (by decide)), fun h3 => ?_⟩
  have hne := (onePlayerEven_win_iff_evenCycle h1 3).mpr h3
  have htrue := (onePlayerEvenSolve_iff_leastProgressMeasure h1 3).mpr hne
  exact absurd htrue (by decide)

/-! ### (e) `n = 0` and `d = 1` boundary checks -/

private def emptyGame (d : ℕ) : ParityGame 0 d where
  owner v := Fin.elim0 v
  prio v := Fin.elim0 v
  edge v := Fin.elim0 v
  total v := Fin.elim0 v

example :
    (emptyGame 0).maxRank = 1 ∧ (emptyGame 0).maxTotalRank = 0 ∧ (emptyGame 0).edgeCount = 0 ∧
    (emptyGame 3).maxRank = 1 ∧ (emptyGame 3).maxTotalRank = 0 := by decide

example : Fintype.card (ProgVal (emptyGame 3)) = 2 := by
  rw [fintype_card_progVal]
  decide

private def allZeroGame : ParityGame 2 1 where
  owner := ![.even, .odd]
  prio := ![0, 0]
  edge u v :=
    match u.val, v.val with
    | 0, 1 => true
    | 1, 0 => true
    | _, _ => false
  total v := by
    fin_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

example : leastProgressMeasure allZeroGame = fun _ => ⊥ :=
  leastProgressMeasure_eq_bot_of_d_le_one allZeroGame le_rfl

/-! ### (f) Balanced `n = 3, d = 4` (`k = 2`) discrete ceiling witness -/

private def balancedBoundGame : ParityGame 3 4 where
  owner := ![.even, .odd, .even]
  prio := ![1, 1, 3]
  edge u v :=
    match u.val, v.val with
    | 0, 1 => true
    | 1, 2 => true
    | 2, 0 => true
    | _, _ => false
  total v := by
    fin_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩

example :
    balancedBoundGame.maxRank = 6 ∧
    balancedBoundGame.maxRank =
      (3 / (4 / 2) + 2) ^ (3 % (4 / 2)) * (3 / (4 / 2) + 1) ^ (4 / 2 - 3 % (4 / 2)) ∧
    balancedBoundGame.maxRank ≤
      (3 / (4 / 2) + 2) ^ (3 % (4 / 2)) * (3 / (4 / 2) + 1) ^ (4 / 2 - 3 % (4 / 2)) ∧
    (4 / 2) ^ (4 / 2) * balancedBoundGame.maxRank ≤ (3 + 4 / 2) ^ (4 / 2) ∧
    balancedBoundGame.maxRank ≤ 2 ^ 3 :=
  ⟨by decide, by decide, maxRank_discrete_balanced_bound balancedBoundGame (by omega),
    maxRank_am_gm_bound balancedBoundGame, maxRank_le_two_pow balancedBoundGame⟩

/-! ### Complete axiom audit on all 77 public theorems and 9 public instances -/

/--
info: 'Cslib.Algorithms.Games.ParitySPM.Player.other_other'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.Player.other_other

/--
info: 'Cslib.Algorithms.Games.ParitySPM.inducedPlay_conforms_even'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.inducedPlay_conforms_even

/--
info: 'Cslib.Algorithms.Games.ParitySPM.inducedPlay_conforms_odd'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.inducedPlay_conforms_odd

/--
info: 'Cslib.Algorithms.Games.ParitySPM.winsPlay_other_iff_not'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.winsPlay_other_iff_not

/--
info: 'Cslib.Algorithms.Games.ParitySPM.winsPlay_shift_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.winsPlay_shift_iff

/--
info: 'Cslib.Algorithms.Games.ParitySPM.oddPrio_odd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.oddPrio_odd

/--
info: 'Cslib.Algorithms.Games.ParitySPM.oddPrio_strictAnti'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.oddPrio_strictAnti

/--
info: 'Cslib.Algorithms.Games.ParitySPM.oddPrio_oddIdx'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.oddPrio_oddIdx

/--
info: 'Cslib.Algorithms.Games.ParitySPM.OddTuple.rank_lt_maxRank'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.OddTuple.rank_lt_maxRank

/--
info: 'Cslib.Algorithms.Games.ParitySPM.ProgVal.rank_le_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.ProgVal.rank_le_iff

/--
info: 'Cslib.Algorithms.Games.ParitySPM.ProgVal.rank_bot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.ProgVal.rank_bot

/--
info: 'Cslib.Algorithms.Games.ParitySPM.maxRank_le_two_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.maxRank_le_two_pow

/--
info: 'Cslib.Algorithms.Games.ParitySPM.OddTuple.trunc_coord_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.OddTuple.trunc_coord_lt

/--
info: 'Cslib.Algorithms.Games.ParitySPM.OddTuple.trunc_coord_ge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.OddTuple.trunc_coord_ge

/--
info: 'Cslib.Algorithms.Games.ParitySPM.edgeProgress_top'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.edgeProgress_top

/--
info: 'Cslib.Algorithms.Games.ParitySPM.le_liftAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.le_liftAt

/--
info: 'Cslib.Algorithms.Games.ParitySPM.potential_lt_of_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.potential_lt_of_lt

/--
info: 'Cslib.Algorithms.Games.ParitySPM.exists_strictLiftTrace_eq_leastProgressMeasure'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.exists_strictLiftTrace_eq_leastProgressMeasure

/--
info: 'Cslib.Algorithms.Games.ParitySPM.ParityGame.mem_outNeighbors'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.ParityGame.mem_outNeighbors

/--
info: 'Cslib.Algorithms.Games.ParitySPM.ParityGame.outNeighbors_nonempty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.ParityGame.outNeighbors_nonempty

/--
info: 'Cslib.Algorithms.Games.ParitySPM.ParityGame.sum_indeg_eq_edgeCount'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.ParityGame.sum_indeg_eq_edgeCount

/--
info: 'Cslib.Algorithms.Games.ParitySPM.inducedPlay_valid'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.inducedPlay_valid

/--
info: 'Cslib.Algorithms.Games.ParitySPM.exists_unique_dominantPrio'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.exists_unique_dominantPrio

/--
info: 'Cslib.Algorithms.Games.ParitySPM.isDominantPrio_iff_max_infOften'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.isDominantPrio_iff_max_infOften

/--
info: 'Cslib.Algorithms.Games.ParitySPM.evenWinsPlay_iff_not_oddWinsPlay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.evenWinsPlay_iff_not_oddWinsPlay

/--
info: 'Cslib.Algorithms.Games.ParitySPM.evenWinsPlay_iff_forall_odd_dominated'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.evenWinsPlay_iff_forall_odd_dominated

/--
info: 'Cslib.Algorithms.Games.ParitySPM.not_evenWinsFrom_and_oddWinsFrom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.not_evenWinsFrom_and_oddWinsFrom

/--
info: 'Cslib.Algorithms.Games.ParitySPM.odd_positional_beats_history_strategy'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.odd_positional_beats_history_strategy

/--
info: 'Cslib.Algorithms.Games.ParitySPM.truncLen_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.truncLen_le

/--
info: 'Cslib.Algorithms.Games.ParitySPM.oddPrio_ge_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.oddPrio_ge_iff

/--
info: 'Cslib.Algorithms.Games.ParitySPM.ParityGame.sum_oddCount_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.ParityGame.sum_oddCount_le

/--
info: 'Cslib.Algorithms.Games.ParitySPM.OddTuple.ext'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.OddTuple.ext

/--
info: 'Cslib.Algorithms.Games.ParitySPM.OddTuple.eqAux_zero_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.OddTuple.eqAux_zero_iff

/--
info: 'Cslib.Algorithms.Games.ParitySPM.OddTuple.ltFrom_zero_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.OddTuple.ltFrom_zero_iff

/--
info: 'Cslib.Algorithms.Games.ParitySPM.fintype_card_oddTuple'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.fintype_card_oddTuple

/--
info: 'Cslib.Algorithms.Games.ParitySPM.fintype_card_progVal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.fintype_card_progVal

/--
info: 'Cslib.Algorithms.Games.ParitySPM.ProgVal.rank_lt_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.ProgVal.rank_lt_iff

/--
info: 'Cslib.Algorithms.Games.ParitySPM.ProgVal.rank_le_maxRank'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.ProgVal.rank_le_maxRank

/--
info: 'Cslib.Algorithms.Games.ParitySPM.nat_am_gm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.nat_am_gm

/--
info: 'Cslib.Algorithms.Games.ParitySPM.maxRank_am_gm_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.maxRank_am_gm_bound

/--
info: 'Cslib.Algorithms.Games.ParitySPM.maxRank_discrete_balanced_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.maxRank_discrete_balanced_bound

/--
info: 'Cslib.Algorithms.Games.ParitySPM.maxRank_ceil_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.maxRank_ceil_bound

/--
info: 'Cslib.Algorithms.Games.ParitySPM.maxRank_div_exact_of_dvd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.maxRank_div_exact_of_dvd

/--
info: 'Cslib.Algorithms.Games.ParitySPM.maxRank_le_succ_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.maxRank_le_succ_pow

/--
info: 'Cslib.Algorithms.Games.ParitySPM.progStep_le_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.progStep_le_iff

/--
info: 'Cslib.Algorithms.Games.ParitySPM.progStep_mono'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.progStep_mono

/--
info: 'Cslib.Algorithms.Games.ParitySPM.lift_mono'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.lift_mono

/--
info: 'Cslib.Algorithms.Games.ParitySPM.liftAll_mono'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.liftAll_mono

/--
info: 'Cslib.Algorithms.Games.ParitySPM.isParityProgressMeasure_iff_lift_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.isParityProgressMeasure_iff_lift_le

/--
info: 'Cslib.Algorithms.Games.ParitySPM.isParityProgressMeasure_iff_liftAll_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.isParityProgressMeasure_iff_liftAll_le

/--
info: 'Cslib.Algorithms.Games.ParitySPM.evenStrategy_valid'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.evenStrategy_valid

/--
info: 'Cslib.Algorithms.Games.ParitySPM.soundness_evenStrategy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.soundness_evenStrategy

/--
info: 'Cslib.Algorithms.Games.ParitySPM.no_odd_dominated_cycle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.no_odd_dominated_cycle

/--
info: 'Cslib.Algorithms.Games.ParitySPM.potential_le_maxTotalRank'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.potential_le_maxTotalRank

/--
info: 'Cslib.Algorithms.Games.ParitySPM.leastProgressMeasure_fixed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.leastProgressMeasure_fixed

/--
info: 'Cslib.Algorithms.Games.ParitySPM.leastProgressMeasure_isProgressMeasure'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.leastProgressMeasure_isProgressMeasure

/--
info: 'Cslib.Algorithms.Games.ParitySPM.leastProgressMeasure_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.leastProgressMeasure_le

/--
info: 'Cslib.Algorithms.Games.ParitySPM.completeness_oddStrategy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.completeness_oddStrategy

/--
info: 'Cslib.Algorithms.Games.ParitySPM.evenWinsFrom_iff_leastProgressMeasure_ne_top'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.evenWinsFrom_iff_leastProgressMeasure_ne_top

/--
info: 'Cslib.Algorithms.Games.ParitySPM.oddWinsFrom_iff_leastProgressMeasure_eq_top'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.oddWinsFrom_iff_leastProgressMeasure_eq_top

/--
info: 'Cslib.Algorithms.Games.ParitySPM.positional_determinacy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.positional_determinacy

/--
info: 'Cslib.Algorithms.Games.ParitySPM.strictLiftTrace_count_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.strictLiftTrace_count_le

/--
info: 'Cslib.Algorithms.Games.ParitySPM.strictLiftTrace_length_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.strictLiftTrace_length_le

/--
info: 'Cslib.Algorithms.Games.ParitySPM.strictLiftEdgeWork_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.strictLiftEdgeWork_le

/--
info: 'Cslib.Algorithms.Games.ParitySPM.inEdgeTriggerWork_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.inEdgeTriggerWork_le

/--
info: 'Cslib.Algorithms.Games.ParitySPM.strictLiftTrace_eq_leastProgressMeasure'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.strictLiftTrace_eq_leastProgressMeasure

/--
info: 'Cslib.Algorithms.Games.ParitySPM.strictLiftEdgeWork_am_gm_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.strictLiftEdgeWork_am_gm_bound

/--
info: 'Cslib.Algorithms.Games.ParitySPM.strictLiftEdgeWork_ceil_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.strictLiftEdgeWork_ceil_bound

/--
info: 'Cslib.Algorithms.Games.ParitySPM.strictLiftEdgeWork_poly_fixed_d'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.strictLiftEdgeWork_poly_fixed_d

/--
info: 'Cslib.Algorithms.Games.ParitySPM.syncLiftEdgeWork_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.syncLiftEdgeWork_le

/--
info: 'Cslib.Algorithms.Games.ParitySPM.maxRank_le_of_d_le_three'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.maxRank_le_of_d_le_three

/--
info: 'Cslib.Algorithms.Games.ParitySPM.strictLiftEdgeWork_le_of_d_le_three'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.strictLiftEdgeWork_le_of_d_le_three

/--
info: 'Cslib.Algorithms.Games.ParitySPM.maxTotalRank_le_of_d_le_three'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.maxTotalRank_le_of_d_le_three

/--
info: 'Cslib.Algorithms.Games.ParitySPM.leastProgressMeasure_eq_bot_of_d_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.leastProgressMeasure_eq_bot_of_d_le_one

/--
info: 'Cslib.Algorithms.Games.ParitySPM.win_vertex_lift_lt_n_of_d_le_three'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.win_vertex_lift_lt_n_of_d_le_three

/--
info: 'Cslib.Algorithms.Games.ParitySPM.onePlayerEven_win_iff_evenCycle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.onePlayerEven_win_iff_evenCycle

/--
info: 'Cslib.Algorithms.Games.ParitySPM.onePlayerEvenSolve_iff_leastProgressMeasure'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.onePlayerEvenSolve_iff_leastProgressMeasure

/--
info: 'Cslib.Algorithms.Games.ParitySPM.OddTuple.instDecidableEq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.OddTuple.instDecidableEq

/--
info: 'Cslib.Algorithms.Games.ParitySPM.OddTuple.instLT'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.OddTuple.instLT

/--
info: 'Cslib.Algorithms.Games.ParitySPM.OddTuple.instLE'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.OddTuple.instLE

/--
info: 'Cslib.Algorithms.Games.ParitySPM.OddTuple.instDecidableLT'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.OddTuple.instDecidableLT

/--
info: 'Cslib.Algorithms.Games.ParitySPM.OddTuple.instDecidableLE'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.OddTuple.instDecidableLE

/--
info: 'Cslib.Algorithms.Games.ParitySPM.OddTuple.instLinearOrder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.OddTuple.instLinearOrder

/--
info: 'Cslib.Algorithms.Games.ParitySPM.OddTuple.instOrderBot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.OddTuple.instOrderBot

/--
info: 'Cslib.Algorithms.Games.ParitySPM.OddTuple.instFintype'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.OddTuple.instFintype

/--
info: 'Cslib.Algorithms.Games.ParitySPM.ProgVal.instFintype'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algorithms.Games.ParitySPM.ProgVal.instFintype

end CslibFrontierTests.Algorithms.Games.ParitySmallProgressUB
