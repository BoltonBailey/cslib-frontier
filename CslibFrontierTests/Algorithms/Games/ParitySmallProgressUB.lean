/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Games.ParitySmallProgressUB
import Mathlib.Data.Fin.VecNotation -- shake: keep
import Mathlib.Tactic.FinCases

/-!
# Checked tests for Jurdziński small progress measures (`ParitySmallProgressUB`)

Module-client checks exercising positive, negative, mixed, combinatorial trace-count, and boundary
behavior of `CslibFrontier.Algorithms.Games.ParitySmallProgressUB` directly over
`Cslib.Automata.Omega.ParityGame`:

* (a) 3-vertex, 3-priority Even-wins game verifying `leastProgressMeasure`, `evenStrategy`,
  `fintype_card_progVal`, and `mem_winEven_iff_leastProgressMeasure_ne_top`;
* (b) 2-vertex, 3-priority Odd-wins odd cycle verifying `leastProgressMeasure` hits `⊤`,
  `mem_winOdd_iff_leastProgressMeasure_eq_top`, and `ParityGame.PosWinsOddFrom` against an explicit
  history-dependent Even strategy;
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
  `maxRank_discrete_balanced_bound` and checking `maxRank_am_gm_bound` and `maxRank_le_two_pow`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Games.ParitySmallProgressUB

open Cslib.Automata.Omega Cslib.Algorithms.Games.ParitySPM

/-! ### (a) Even-wins 3-priority game -/

private abbrev evenWin3Game : ParityGame (Fin 3) where
  owner := ![true, false, true]
  prio := ![2, 1, 1]
  adj u v :=
    (match u.val, v.val with
    | 0, 1 => true
    | 1, 0 => true
    | 1, 2 => true
    | 2, 0 => true
    | _, _ => false) = true
  sinkFree v := by
    fin_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩

private theorem evenWin3Game_prio : ∀ v : Fin 3, evenWin3Game.prio v < 3 := by
  intro v; fin_cases v <;> decide

example : maxRank evenWin3Game 3 = 3 ∧ edgeCount evenWin3Game = 4 := by decide

example : Fintype.card (ProgVal evenWin3Game 3) = 4 := by
  rw [fintype_card_progVal]
  decide

example :
    (leastProgressMeasure evenWin3Game 3 0).rank = 0 ∧
    (leastProgressMeasure evenWin3Game 3 1).rank = 2 ∧
    (leastProgressMeasure evenWin3Game 3 2).rank = 1 := by decide

example :
    evenStrategy evenWin3Game 3 (leastProgressMeasure evenWin3Game 3) 0 = 1 ∧
    evenStrategy evenWin3Game 3 (leastProgressMeasure evenWin3Game 3) 2 = 0 := by decide

example : (0 : Fin 3) ∈ evenWin3Game.winEven ∧ (1 : Fin 3) ∈ evenWin3Game.winEven ∧
    (2 : Fin 3) ∈ evenWin3Game.winEven := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [mem_winEven_iff_leastProgressMeasure_ne_top evenWin3Game 3 evenWin3Game_prio] <;>
    decide

/-! ### (b) Odd-wins odd-cycle game -/

private abbrev oddCycleGame : ParityGame (Fin 2) where
  owner := ![true, false]
  prio := ![1, 1]
  adj u v :=
    (match u.val, v.val with
    | 0, 1 => true
    | 1, 0 => true
    | _, _ => false) = true
  sinkFree v := by
    fin_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

private theorem oddCycleGame_prio : ∀ v : Fin 2, oddCycleGame.prio v < 3 := by
  intro v; fin_cases v <;> decide

example :
    leastProgressMeasure oddCycleGame 3 0 = ⊤ ∧
    leastProgressMeasure oddCycleGame 3 1 = ⊤ := by decide

example :
    (0 : Fin 2) ∈ oddCycleGame.winOdd ∧ (1 : Fin 2) ∈ oddCycleGame.winOdd ∧
    (0 : Fin 2) ∉ oddCycleGame.winEven := by
  have h0 : (0 : Fin 2) ∈ oddCycleGame.winOdd :=
    (mem_winOdd_iff_leastProgressMeasure_eq_top oddCycleGame 3 oddCycleGame_prio 0).mpr (by decide)
  have h1 : (1 : Fin 2) ∈ oddCycleGame.winOdd :=
    (mem_winOdd_iff_leastProgressMeasure_eq_top oddCycleGame 3 oddCycleGame_prio 1).mpr (by decide)
  have hnot : (0 : Fin 2) ∉ oddCycleGame.winEven := fun hEv =>
    (mem_winEven_iff_leastProgressMeasure_ne_top oddCycleGame 3 oddCycleGame_prio 0).mp hEv
      (by decide)
  exact ⟨h0, h1, hnot⟩

example :
    let σH : HistStrategy (Fin 2) := fun _ => 1
    ∃ τ : PosStrategy (Fin 2),
      oddCycleGame.PosWinsOddFrom τ 0 ∧
      oddCycleGame.OddWinsPlay (oddCycleGame.playOf σH τ.toHist 0) := by
  intro σH
  obtain ⟨τ, hτ⟩ := completeness_oddStrategy oddCycleGame 3 oddCycleGame_prio
  have h0 : oddCycleGame.PosWinsOddFrom τ 0 := hτ 0 (by decide)
  have hH : oddCycleGame.IsLegalHist true σH := by
    intro h hown
    have hv0 : h.val.getLast h.property = 0 := by
      generalize h.val.getLast h.property = v at hown ⊢
      fin_cases v
      · rfl
      · simp at hown
    rw [hv0]
    decide
  exact ⟨τ, h0, h0.2 σH hH⟩

/-! ### (c) Mixed winning-region 4-vertex / 3-priority game -/

private abbrev mixedGame4 : ParityGame (Fin 4) where
  owner := ![true, false, false, true]
  prio := ![2, 1, 1, 1]
  adj u v :=
    (match u.val, v.val with
    | 0, 1 => true
    | 0, 2 => true
    | 1, 0 => true
    | 2, 3 => true
    | 2, 0 => true
    | 3, 2 => true
    | _, _ => false) = true
  sinkFree v := by
    fin_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩

private theorem mixedGame4_prio : ∀ v : Fin 4, mixedGame4.prio v < 3 := by
  intro v; fin_cases v <;> decide

example :
    (leastProgressMeasure mixedGame4 3 0).rank = 0 ∧
    (leastProgressMeasure mixedGame4 3 1).rank = 1 ∧
    leastProgressMeasure mixedGame4 3 2 = ⊤ ∧
    leastProgressMeasure mixedGame4 3 3 = ⊤ := by decide

example : evenStrategy mixedGame4 3 (leastProgressMeasure mixedGame4 3) 0 = 1 := by decide

example :
    (0 : Fin 4) ∈ mixedGame4.winEven ∧ (1 : Fin 4) ∈ mixedGame4.winEven ∧
    (2 : Fin 4) ∈ mixedGame4.winOdd ∧ (3 : Fin 4) ∈ mixedGame4.winOdd := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mem_winEven_iff_leastProgressMeasure_ne_top mixedGame4 3 mixedGame4_prio 0).mpr
      (by decide)
  · exact (mem_winEven_iff_leastProgressMeasure_ne_top mixedGame4 3 mixedGame4_prio 1).mpr
      (by decide)
  · exact (mem_winOdd_iff_leastProgressMeasure_eq_top mixedGame4 3 mixedGame4_prio 2).mpr
      (by decide)
  · exact (mem_winOdd_iff_leastProgressMeasure_eq_top mixedGame4 3 mixedGame4_prio 3).mpr
      (by decide)

private def mixedTrace : List (Fin 4) := [1, 2, 3, 2, 3, 2]

private theorem mixedTrace_valid : StrictLiftTrace mixedGame4 3 mixedTrace (fun _ => ⊥) := by
  simp only [mixedTrace, StrictLiftTrace]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩

example :
    applyLifts mixedGame4 3 mixedTrace (fun _ => ⊥) = leastProgressMeasure mixedGame4 3 := by
  apply strictLiftTrace_eq_leastProgressMeasure
  intro v
  fin_cases v <;> decide

example :
    strictLiftEdgeWork mixedGame4 mixedTrace = 9 ∧
    strictLiftEdgeWork mixedGame4 mixedTrace ≤ edgeCount mixedGame4 * maxRank mixedGame4 3 ∧
    inEdgeTriggerWork mixedGame4 mixedTrace ≤ edgeCount mixedGame4 * maxRank mixedGame4 3 ∧
    strictLiftEdgeWork mixedGame4 mixedTrace ≤ edgeCount mixedGame4 * (4 + 1) ∧
    maxTotalRank mixedGame4 3 ≤ 4 * (4 + 1) :=
  ⟨by decide, strictLiftEdgeWork_le mixedTrace_valid, inEdgeTriggerWork_le mixedTrace_valid,
    strictLiftEdgeWork_le_of_d_le_three (by omega) mixedTrace_valid,
    maxTotalRank_le_of_d_le_three mixedGame4 3 (by omega)⟩

example :
    ∃ vs : List (Fin 4),
      StrictLiftTrace mixedGame4 3 vs (fun _ => ⊥) ∧
      applyLifts mixedGame4 3 vs (fun _ => ⊥) = leastProgressMeasure mixedGame4 3 :=
  exists_strictLiftTrace_eq_leastProgressMeasure mixedGame4 3

example :
    ∃ τ : PosStrategy (Fin 4),
      (∀ v : Fin 4, leastProgressMeasure mixedGame4 3 v ≠ ⊤ →
        mixedGame4.PosWinsEvenFrom
          (evenStrategy mixedGame4 3 (leastProgressMeasure mixedGame4 3)) v) ∧
      (∀ v : Fin 4, leastProgressMeasure mixedGame4 3 v = ⊤ → mixedGame4.PosWinsOddFrom τ v) :=
  positional_determinacy mixedGame4 3 mixedGame4_prio

example : mixedTrace.count 1 < 4 :=
  win_vertex_lift_lt_n_of_d_le_three (by omega) mixedTrace_valid (by decide)

/-! ### (d) `d = 2` co-Büchi and `d = 4` multi-vertex cycle 1-player Even checks -/

private abbrev coBuchiOnePlayer : ParityGame (Fin 3) where
  owner := ![true, true, true]
  prio := ![0, 1, 1]
  adj u v :=
    (match u.val, v.val with
    | 0, 0 => true
    | 1, 0 => true
    | 1, 2 => true
    | 2, 2 => true
    | _, _ => false) = true
  sinkFree v := by
    fin_cases v
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

private theorem coBuchiOnePlayer_prio : ∀ v : Fin 3, coBuchiOnePlayer.prio v < 2 := by
  intro v; fin_cases v <;> decide

example :
    onePlayerEvenSolve coBuchiOnePlayer 0 = true ∧
    onePlayerEvenSolve coBuchiOnePlayer 1 = true ∧
    onePlayerEvenSolve coBuchiOnePlayer 2 = false := by decide

example :
    leastProgressMeasure coBuchiOnePlayer 2 0 ≠ ⊤ ∧
    leastProgressMeasure coBuchiOnePlayer 2 1 ≠ ⊤ ∧
    leastProgressMeasure coBuchiOnePlayer 2 2 = ⊤ := by
  have h1 : IsOnePlayerEven coBuchiOnePlayer := fun v => by fin_cases v <;> rfl
  refine ⟨(onePlayerEvenSolve_iff_leastProgressMeasure coBuchiOnePlayer_prio h1 0).mp (by decide),
    (onePlayerEvenSolve_iff_leastProgressMeasure coBuchiOnePlayer_prio h1 1).mp (by decide), ?_⟩
  by_contra hne
  have htrue := (onePlayerEvenSolve_iff_leastProgressMeasure coBuchiOnePlayer_prio h1 2).mpr hne
  exact absurd htrue (by decide)

example : maxTotalRank coBuchiOnePlayer 2 ≤ 3 * (3 + 1) :=
  maxTotalRank_le_of_d_le_three coBuchiOnePlayer 2 (by omega)

private abbrev cycle4OnePlayer : ParityGame (Fin 4) where
  owner := ![true, true, true, true]
  prio := ![2, 1, 3, 3]
  adj u v :=
    (match u.val, v.val with
    | 0, 1 => true
    | 1, 0 => true
    | 2, 1 => true
    | 2, 3 => true
    | 3, 3 => true
    | _, _ => false) = true
  sinkFree v := by
    fin_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩

private theorem cycle4OnePlayer_prio : ∀ v : Fin 4, cycle4OnePlayer.prio v < 4 := by
  intro v; fin_cases v <;> decide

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
  refine ⟨(onePlayerEven_win_iff_evenCycle cycle4OnePlayer_prio h1 2).mp
    ((onePlayerEvenSolve_iff_leastProgressMeasure cycle4OnePlayer_prio h1 2).mp (by decide)),
    fun h3 => ?_⟩
  have hne := (onePlayerEven_win_iff_evenCycle cycle4OnePlayer_prio h1 3).mpr h3
  have htrue := (onePlayerEvenSolve_iff_leastProgressMeasure cycle4OnePlayer_prio h1 3).mpr hne
  exact absurd htrue (by decide)

/-! ### (e) `n = 0` and `d = 1` boundary checks -/

private abbrev emptyGame : ParityGame (Fin 0) where
  owner v := Fin.elim0 v
  prio v := Fin.elim0 v
  adj _ _ := False
  sinkFree v := Fin.elim0 v

example :
    maxRank emptyGame 0 = 1 ∧ maxTotalRank emptyGame 0 = 0 ∧ edgeCount emptyGame = 0 ∧
    maxRank emptyGame 3 = 1 ∧ maxTotalRank emptyGame 3 = 0 := by decide

example : Fintype.card (ProgVal emptyGame 3) = 2 := by
  rw [fintype_card_progVal]
  decide

private abbrev allZeroGame : ParityGame (Fin 2) where
  owner := ![true, false]
  prio := ![0, 0]
  adj u v :=
    (match u.val, v.val with
    | 0, 1 => true
    | 1, 0 => true
    | _, _ => false) = true
  sinkFree v := by
    fin_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

private theorem allZeroGame_prio : ∀ v : Fin 2, allZeroGame.prio v < 1 := by
  intro v; fin_cases v <;> decide

example : leastProgressMeasure allZeroGame 1 = fun _ => ⊥ :=
  leastProgressMeasure_eq_bot_of_d_le_one allZeroGame 1 allZeroGame_prio le_rfl

/-! ### (f) Balanced `n = 3, d = 4` (`k = 2`) discrete ceiling witness -/

private abbrev balancedBoundGame : ParityGame (Fin 3) where
  owner := ![true, false, true]
  prio := ![1, 1, 3]
  adj u v :=
    (match u.val, v.val with
    | 0, 1 => true
    | 1, 2 => true
    | 2, 0 => true
    | _, _ => false) = true
  sinkFree v := by
    fin_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩

example :
    maxRank balancedBoundGame 4 = 6 ∧
    maxRank balancedBoundGame 4 =
      (3 / (4 / 2) + 2) ^ (3 % (4 / 2)) * (3 / (4 / 2) + 1) ^ (4 / 2 - 3 % (4 / 2)) ∧
    maxRank balancedBoundGame 4 ≤
      (3 / (4 / 2) + 2) ^ (3 % (4 / 2)) * (3 / (4 / 2) + 1) ^ (4 / 2 - 3 % (4 / 2)) ∧
    (4 / 2) ^ (4 / 2) * maxRank balancedBoundGame 4 ≤ (3 + 4 / 2) ^ (4 / 2) ∧
    maxRank balancedBoundGame 4 ≤ 2 ^ 3 :=
  ⟨by decide, by decide, maxRank_discrete_balanced_bound balancedBoundGame 4 (by omega),
    maxRank_am_gm_bound balancedBoundGame 4, maxRank_le_two_pow balancedBoundGame 4⟩

end CslibFrontierTests.Algorithms.Games.ParitySmallProgressUB
