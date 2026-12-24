/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.BenOr.Liveness

/-! Quorum-phase safety for Ben-Or's binary consensus (checked as a `module` client with ordinary
imports): threshold values (`majorityThreshold`), `decide`-checked runs on `Fin 3, t = 1` and
`Fin 5, t = 2` covering the 1-phase unanimous fast path without coin use, split-input phase
schedules rescued by a lucky coin flip, single-process Stage-2 decision locking all estimates for
the next phase, phased mid-stage crashes (`CrashSchedule` and `crashRun` with post-decision crash
preserving uniform agreement), and failure at `n = 2, t = 1` (`2 * t = n`). -/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.BenOr

open Cslib.Distributed.BenOr Filter
open scoped ENNReal

/-! ### Majority threshold arithmetic -/

example : majorityThreshold 1 = 1 := rfl
example : majorityThreshold 3 = 2 := rfl
example : majorityThreshold 4 = 3 := rfl
example : majorityThreshold 5 = 3 := rfl

/-! ### `Fin 3, t = 1` (`2 * 1 < 3`): `decide`-checked concrete executions -/

-- 1. Unanimous `true` input on `Fin 3, t = 1` with process `2` omitted (`honestQuorum {2}`):
-- even when every coin is adversarially `false`, all 3 processes decide `true` after 1 phase.
example :
    let sched : ℕ → PhaseSchedule (Fin 3) := fun _ => PhaseSchedule.honestQuorum {2}
    let coins : ℕ → Fin 3 → Bool := fun _ _ => false
    let s₁ := run 1 sched coins (fun _ => true) 1
    ∀ p : Fin 3, s₁ p = ⟨true, some true⟩ := by
  decide

-- 2. Split input `[false, true, true]` on `Fin 3, t = 1` under an asymmetric asynchronous schedule:
-- `0` hears `{0, 1}` (`none`), `1` hears `{1, 2}` (`some true`), `2` hears `{0, 2}` (`none`);
-- in Stage 2, `0` hears `{0, 2}` (`none, none` -> flips coin), while `1` and `2` hear `{1, 2}`
-- (one `some true` -> adopt `true` without reaching the decision threshold `t + 1 = 2`).
-- An unlucky Phase-0 coin (`false`) leaves the system in its initial split state, whereas a lucky
-- Phase-0 coin (`true`) aligns all estimates at `r = 1` and forces unanimous decision `true` at
-- `r = 2` even when Phase-1 coins are all `false`.
private def fin3AdvSched : PhaseSchedule (Fin 3) where
  q1
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {0, 2}
  q2
    | 0 => {0, 2}
    | 1 => {1, 2}
    | 2 => {1, 2}

private def fin3SplitInp : Fin 3 → Bool
  | 0 => false
  | 1 => true
  | 2 => true

example :
    let sched : ℕ → PhaseSchedule (Fin 3) := fun _ => fin3AdvSched
    let unluckyCoins : ℕ → Fin 3 → Bool := fun _ _ => false
    let luckyCoins : ℕ → Fin 3 → Bool
      | 0, _ => true
      | _ + 1, _ => false
    let sUnlucky₁ := run 1 sched unluckyCoins fin3SplitInp 1
    let sLucky₁ := run 1 sched luckyCoins fin3SplitInp 1
    let sLucky₂ := run 1 sched luckyCoins fin3SplitInp 2
    (∀ p : Fin 3, (sUnlucky₁ p).decided = none) ∧
    (sUnlucky₁ 0).est = false ∧ (sUnlucky₁ 1).est = true ∧ (sUnlucky₁ 2).est = true ∧
    (∀ p : Fin 3, sLucky₁ p = ⟨true, none⟩) ∧
    (∀ p : Fin 3, sLucky₂ p = ⟨true, some true⟩) := by
  decide

-- 3. Asymmetric Stage-2 decision + single-phase lock-in on `Fin 3, t = 1`:
-- `0` and `1` hear `{1, 2}` in Stage 1 (both propose `some true`), while `2` hears `{0, 1}`
-- (`none`). In Stage 2, `0` hears `{0, 1}` (two `some true`s >= `t + 1 = 2` -> `0` decides `true`
-- at `r = 1`), whereas `1` and `2` hear `{1, 2}` (only one `some true` -> `decided = none` at
-- `r = 1`, yet both lock `est = true` despite `false` coins and decide `true` at `r = 2`).
private def fin3PartialDecideSched : PhaseSchedule (Fin 3) where
  q1
    | 0 => {1, 2}
    | 1 => {1, 2}
    | 2 => {0, 1}
  q2
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {1, 2}

example :
    let sched : ℕ → PhaseSchedule (Fin 3) := fun _ => fin3PartialDecideSched
    let coins : ℕ → Fin 3 → Bool := fun _ _ => false
    let s₁ := run 1 sched coins fin3SplitInp 1
    let s₂ := run 1 sched coins fin3SplitInp 2
    s₁ 0 = ⟨true, some true⟩ ∧
    s₁ 1 = ⟨true, none⟩ ∧
    s₁ 2 = ⟨true, none⟩ ∧
    (∀ p : Fin 3, s₂ p = ⟨true, some true⟩) := by
  decide

-- 4. Dynamic mid-stage crash trace (`CrashSchedule` on `Fin 3, t = 1`):
-- Process `0` decides `true` at `r = 1` under `fin3PartialDecideSched` and immediately crashes
-- before Phase 1 (`crashed1 1 = {0}, crashed2 1 = {0}`). Process `0`'s state freezes at
-- `⟨true, some true⟩`, while surviving processes `1` and `2` hear only `{1, 2}` in Phase 1 and
-- both decide `true` at `r = 2`.
private def fin3PostDecisionCrash : CrashSchedule (Fin 3) where
  crashed1
    | 0 => ∅
    | _ + 1 => {0}
  crashed2
    | 0 => ∅
    | _ + 1 => {0}
  q1
    | 0 => fin3PartialDecideSched.q1
    | _ + 1 => fun _ => {1, 2}
  q2
    | 0 => fin3PartialDecideSched.q2
    | _ + 1 => fun _ => {1, 2}

private theorem valid_fin3PostDecisionCrash : fin3PostDecisionCrash.Valid 1 where
  t_lt_card := by decide
  crashed1_subset r := by cases r <;> (dsimp only [fin3PostDecisionCrash]; decide)
  crashed2_subset r := by cases r <;> (dsimp only [fin3PostDecisionCrash]; decide)
  card_crashed2 r := by cases r <;> (dsimp only [fin3PostDecisionCrash]; decide)
  card_q1 r := by cases r <;> (dsimp only [fin3PostDecisionCrash]; decide)
  card_q2 r := by cases r <;> (dsimp only [fin3PostDecisionCrash]; decide)
  disjoint_q1 r := by cases r <;> (dsimp only [fin3PostDecisionCrash]; decide)
  disjoint_q2 r := by cases r <;> (dsimp only [fin3PostDecisionCrash]; decide)

example :
    let coins : ℕ → Fin 3 → Bool := fun _ _ => false
    let c₁ := crashRun 1 fin3PostDecisionCrash coins fin3SplitInp 1
    let c₂ := crashRun 1 fin3PostDecisionCrash coins fin3SplitInp 2
    c₁ 0 = ⟨true, some true⟩ ∧
    c₁ 1 = ⟨true, none⟩ ∧
    c₁ 2 = ⟨true, none⟩ ∧
    (∀ p : Fin 3, c₂ p = ⟨true, some true⟩) := by
  decide

example {coins : ℕ → Fin 3 → Bool} {inp : Fin 3 → Bool} {r₁ r₂ : ℕ} {p₁ p₂ : Fin 3}
    {b₁ b₂ : Bool}
    (hd₁ : (crashRun 1 fin3PostDecisionCrash coins inp r₁ p₁).decided = some b₁)
    (hd₂ : (crashRun 1 fin3PostDecisionCrash coins inp r₂ p₂).decided = some b₂) :
    b₁ = b₂ :=
  crashRun_agreement (by decide) valid_fin3PostDecisionCrash hd₁ hd₂

-- 5. Sharpness of `2 * t < |P|` at `n = 2, t = 1` (`2 * 1 = 2`):
-- With singleton `n - t = 1` quorums (`{p}`), `1 < majorityThreshold 2 = 2`, so even on unanimous
-- `true` input and unanimous `true` coins, no process ever proposes `some true` or decides.
private def fin2SingletonSched : PhaseSchedule (Fin 2) where
  q1 p := {p}
  q2 p := {p}

example :
    fin2SingletonSched.Valid 1 ∧
    (∀ p : Fin 2,
      (run 1 (fun _ => fin2SingletonSched) (fun _ _ => true) (fun _ => true) 3 p).decided = none) :=
  ⟨⟨by decide, by decide, by decide⟩, by decide⟩

/-! ### `Fin 5, t = 2` (`2 * 2 < 5`): `decide`-checked concrete executions -/

-- 1. Unanimous `false` input on `Fin 5, t = 2` with two crashed processes `{3, 4}`:
-- all 5 processes decide `false` in Phase 0 even with all-`true` coins.
example :
    let sched : ℕ → PhaseSchedule (Fin 5) := fun _ => PhaseSchedule.honestQuorum {3, 4}
    let coins : ℕ → Fin 5 → Bool := fun _ _ => true
    let s₁ := run 2 sched coins (fun _ => false) 1
    ∀ p : Fin 5, s₁ p = ⟨false, some false⟩ := by
  decide

-- 2. Split 3-vs-2 input `[true, true, true, false, false]` on `Fin 5, t = 2` (`majority = 3`,
-- `t + 1 = 3`): `0` hears `{0, 1, 2}` (`some true`), `1..4` hear `{2, 3, 4}` (`none`);
-- in Stage 2, `0` and `1` hear `{0, 1, 2}` (one `some true` -> adopt `true`, `< 3` so undecided),
-- while `2, 3, 4` hear `{2, 3, 4}` (all `none` -> flip coins). A lucky `true` coin flip aligns all
-- 5 processes at `r = 1` and decides `true` across all 5 processes at `r = 2`.
private def fin5AdvSched : PhaseSchedule (Fin 5) where
  q1
    | 0 => {0, 1, 2}
    | _ => {2, 3, 4}
  q2
    | 0 => {0, 1, 2}
    | 1 => {0, 1, 2}
    | _ => {2, 3, 4}

private def fin5SplitInp : Fin 5 → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | _ => false

example :
    let sched : ℕ → PhaseSchedule (Fin 5) := fun _ => fin5AdvSched
    let luckyCoins : ℕ → Fin 5 → Bool
      | 0, _ => true
      | _ + 1, _ => false
    let s₁ := run 2 sched luckyCoins fin5SplitInp 1
    let s₂ := run 2 sched luckyCoins fin5SplitInp 2
    fin5AdvSched.Valid 2 ∧
    (∀ p : Fin 5, s₁ p = ⟨true, none⟩) ∧
    (∀ p : Fin 5, s₂ p = ⟨true, some true⟩) :=
  ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩

/-! ### Quorum-truncation and empty-quorum regression witnesses -/

-- Positive witnesses: `valid_honestQuorum`, `Valid.mono`, and quorum nonemptiness for both
-- `PhaseSchedule.Valid` and `CrashSchedule.Valid`.
example :
    (PhaseSchedule.honestQuorum ({4} : Finset (Fin 5))).Valid 1 ∧
    (PhaseSchedule.honestQuorum ({4} : Finset (Fin 5))).Valid 2 ∧
    ∀ p : Fin 5,
      ((PhaseSchedule.honestQuorum ({4} : Finset (Fin 5))).q1 p).Nonempty ∧
      ((PhaseSchedule.honestQuorum ({4} : Finset (Fin 5))).q2 p).Nonempty := by
  have h1 : (PhaseSchedule.honestQuorum ({4} : Finset (Fin 5))).Valid 1 :=
    PhaseSchedule.valid_honestQuorum (by decide) (by decide)
  have h2 : (PhaseSchedule.honestQuorum ({4} : Finset (Fin 5))).Valid 2 :=
    h1.mono (by decide) (by decide)
  exact ⟨h1, h2, fun p => ⟨h1.q1_nonempty p, h1.q2_nonempty p⟩⟩

example :
    (fin3PostDecisionCrash.q1 0 0).Nonempty ∧ (fin3PostDecisionCrash.q2 0 0).Nonempty :=
  ⟨valid_fin3PostDecisionCrash.q1_nonempty 0 (by decide),
    valid_fin3PostDecisionCrash.q2_nonempty 0 (by decide)⟩

-- Negative regression witness for `PhaseSchedule.Valid`: the empty phase schedule is rejected on
-- `Fin 3, t = 3` (and universally for every finite type `P` and fault bound `t`).
theorem empty_phaseSchedule_not_valid (P : Type*) [Fintype P] (t : ℕ) :
    ¬ (⟨fun _ => ∅, fun _ => ∅⟩ : PhaseSchedule P).Valid t := by
  intro hv
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le t) hv.t_lt_card)
  exact (hv.q1_nonempty p).ne_empty rfl

example : ¬ (⟨fun _ => ∅, fun _ => ∅⟩ : PhaseSchedule (Fin 3)).Valid 3 :=
  empty_phaseSchedule_not_valid (Fin 3) 3

-- Negative regression witness for `CrashSchedule.Valid`: the silent zero-crash schedule delivering
-- zero messages is rejected on `Fin 3, t = 3` (and universally for every `P` and `t`).
theorem silent_zeroCrashSchedule_not_valid (P : Type*) [Fintype P] (t : ℕ) :
    ¬ (⟨fun _ => ∅, fun _ => ∅, fun _ _ => ∅, fun _ _ => ∅⟩ : CrashSchedule P).Valid t := by
  intro hv
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le t) hv.t_lt_card)
  exact (hv.q1_nonempty 0 (Finset.notMem_empty p)).ne_empty rfl

example :
    ¬ (⟨fun _ => ∅, fun _ => ∅, fun _ _ => ∅, fun _ _ => ∅⟩ : CrashSchedule (Fin 3)).Valid 3 :=
  silent_zeroCrashSchedule_not_valid (Fin 3) 3

end CslibFrontierTests.Distributed.BenOr
