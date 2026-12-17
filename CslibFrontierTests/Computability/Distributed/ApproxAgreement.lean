/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.ApproxAgreement.Protocol
import Mathlib.Algebra.Order.Ring.Rat

/-! Unit-interval fixed-horizon approximate Byzantine agreement tests (checked as a `module` client
with ordinary imports): kernel-evaluated (`decide +kernel`) `ℚ` checks on `trimmed`, `midTrim`, and
`multisetMidTrim` (outlier rejection, permutation invariance, exact `(hi - lo) / 2` contraction
tightness, and the `Fin 5, t = 1` single-hop non-contraction witness showing `5t < n` is tight for
`asyncApproxProtocol`), concrete multi-round synchronous runs on `Fin 4, t = 1` against
equivocating and rushing adversaries, concrete multi-round asynchronous LTS traces on
`Fin 6, t = 1` (`R = 2`) with Byzantine equivocation, replay flooding, and out-of-order round
buffering, plus instantiations of all unit-interval solvability and `2 ≤ n ≤ 3t` impossibility
theorems. -/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.ApproxAgreement

open Cslib Cslib.Distributed Cslib.Distributed.AsyncByzantine Cslib.Distributed.ApproxAgreement
open Cslib.Distributed.Byzantine (SyncProtocol)

/-! ### Part 1: Kernel-evaluated `trimmed`, `midTrim`, and `multisetMidTrim` over `ℚ` -/

-- Outlier rejection and permutation invariance on `ℚ`: extreme faulty values `-1000` and `1000`
-- are discarded when `t = 1`.
example :
    trimmed 1 ([-1000, 1, 0, 1000] : List ℚ) = [0, 1] ∧
    midTrim 1 ([-1000, 1, 0, 1000] : List ℚ) = 1 / 2 ∧
    midTrim 1 ([1000, 0, -1000, 1] : List ℚ) = 1 / 2 ∧
    multisetMidTrim 1 (Multiset.ofList ([1000, 0, -1000, 1] : List ℚ)) = 1 / 2 := by
  decide +kernel

-- Degenerate `xs.length ≤ 2 * t` fallback returns `0`.
example :
    trimmed 2 ([1, 2, 3, 4] : List ℚ) = [] ∧
    midTrim 2 ([1, 2, 3, 4] : List ℚ) = 0 := by
  decide +kernel

-- Tightness of `(hi - lo) / 2` in synchronous (`n = 4, t = 1`) and asynchronous (`n = 6, m = 5,
-- t = 1`) views: two honest recipients can differ by exactly `1 / 2` after one round.
example :
    let sync₁ : List ℚ := [0, 0, 1, -50]
    let sync₂ : List ℚ := [0, 0, 1, 50]
    let async₁ : List ℚ := [0, 0, 1, 1, -50]
    let async₂ : List ℚ := [0, 1, 1, 1, 50]
    midTrim 1 sync₁ = 0 ∧
    midTrim 1 sync₂ = 1 / 2 ∧
    |midTrim 1 sync₁ - midTrim 1 sync₂| = (1 - 0) / 2 ∧
    midTrim 1 async₁ = 1 / 2 ∧
    midTrim 1 async₂ = 1 ∧
    |midTrim 1 async₁ - midTrim 1 async₂| = (1 - 0) / 2 := by
  decide +kernel

-- Sharpness of `5 * t < |P|` for single-hop `midTrim 1` when `|P| = 5, t = 1` (`m = n - t = 4`):
-- with honest inputs `[0, 0, 1, 1]` and one equivocating sender, two recipients of `4` values can
-- see `[0, 0, 0, 1]` and `[0, 1, 1, 1]`, producing `0` and `1` (zero contraction).
example :
    midTrim 1 ([0, 0, 0, 1] : List ℚ) = 0 ∧
    midTrim 1 ([0, 1, 1, 1] : List ℚ) = 1 := by
  decide +kernel

/-! ### Part 2: Concrete synchronous executions on `Fin 4, t = 1` (`3 * 1 < 4`) -/

private def syncInp : Fin 4 → ℚ
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 1
  | 3 => 999

-- Faulty process `3` equivocates every round, sending `-100` to `0, 1` and `+100` to `2`.
private def syncAdv (_r : ℕ) (_src : Fin 4) (dest : Fin 4) : ℚ :=
  if dest = 2 then 100 else -100

-- Kernel check across rounds `0, 1, 2, 3`: honest outputs stay in `[0, 1]` and contract by `1 / 2`
-- every round (`1 → 1/2 → 1/4 → 1/8`).
example :
    let π := syncApproxProtocol (Fin 4) ℚ 1
    let d := π.decision {3} syncAdv syncInp
    -- Round 0: `[0, 1/2, 1]`, spread `1`
    d 0 0 = 0 ∧ d 0 1 = 1 / 2 ∧ d 0 2 = 1 ∧
    -- Round 1: `0, 1` see `[-100, 0, 1/2, 1]` → `1/4`; `2` sees `[0, 1/2, 1, 100]` → `3/4`
    d 1 0 = 1 / 4 ∧ d 1 1 = 1 / 4 ∧ d 1 2 = 3 / 4 ∧
    |d 1 0 - d 1 2| ≤ 1 / 2 ∧
    -- Round 2: `0, 1` see `[-100, 1/4, 1/4, 3/4]` → `1/4`; `2` sees `[1/4, 1/4, 3/4, 100]` → `1/2`
    d 2 0 = 1 / 4 ∧ d 2 1 = 1 / 4 ∧ d 2 2 = 1 / 2 ∧
    |d 2 0 - d 2 2| ≤ 1 / 4 ∧
    -- Round 3: `0, 1` see `[-100, 1/4, 1/4, 1/2]` → `1/4`; `2` sees `[1/4, 1/4, 1/2, 100]` → `3/8`
    d 3 0 = 1 / 4 ∧ d 3 1 = 1 / 4 ∧ d 3 2 = 3 / 8 ∧
    |d 3 0 - d 3 2| ≤ 1 / 8 := by
  decide +kernel

-- Rushing adversary inspecting the live round state `σ` before choosing equivocating values.
example :
    let π := syncApproxProtocol (Fin 4) ℚ 1
    let strat : ℕ → (Fin 4 → ℚ) → Fin 4 → Fin 4 → ℚ :=
      fun _ σ _ dest => if dest = 0 then σ 0 - 50 else σ 2 + 50
    let s₂ := π.adaptiveState {3} strat syncInp 2
    0 ≤ s₂ 0 ∧ s₂ 2 ≤ 1 ∧ |s₂ 0 - s₂ 2| ≤ 1 / 4 := by
  decide +kernel

/-! ### Part 3: Concrete asynchronous LTS traces (`decide +kernel`) -/

private def execAsyncStep {P S M V : Type*} [DecidableEq P] [DecidableEq M]
    (π : AsyncProtocol P V S M) (s : State P S M V) : Action P M → State P S M V
  | .deliver e => π.recvHonest e s
  | .byzRecv src dest body => π.recvByz src dest body s
  | .stutter => s

private def execAsync {P S M V : Type*} [DecidableEq P] [DecidableEq M]
    (π : AsyncProtocol P V S M) (s : State P S M V) :
    List (Action P M) → State P S M V
  | [] => s
  | a :: xl => execAsync π (execAsyncStep π s a) xl

private def validAsyncStepBool {P S M V : Type*} [DecidableEq P] [DecidableEq M]
    (F : Finset P) (s : State P S M V) : Action P M → Bool
  | .deliver e => decide (e ∈ s.msgs ∧ e.dest ∉ F)
  | .byzRecv src dest _ => decide (src ∈ F ∧ dest ∉ F)
  | .stutter => true

private def validAsyncTraceBool {P S M V : Type*} [DecidableEq P] [DecidableEq M]
    (π : AsyncProtocol P V S M) (F : Finset P) (s : State P S M V) :
    List (Action P M) → Bool
  | [] => true
  | a :: xl =>
    validAsyncStepBool F s a &&
      validAsyncTraceBool π F (execAsyncStep π s a) xl

private lemma mTr_of_validAsyncTraceBool {P S M V : Type*} [DecidableEq P] [DecidableEq M]
    (π : AsyncProtocol P V S M) (F : Finset P)
    (s : State P S M V) (xl : List (Action P M))
    (hv : validAsyncTraceBool π F s xl = true) :
    (π.lts F).MTr s xl (execAsync π s xl) := by
  induction xl generalizing s with
  | nil => exact LTS.MTr.refl
  | cons a xl ih =>
    simp only [validAsyncTraceBool, Bool.and_eq_true] at hv
    have hstep : (π.lts F).Tr s a (execAsyncStep π s a) := by
      cases a with
      | deliver e =>
        simp only [validAsyncStepBool, decide_eq_true_eq] at hv
        exact ⟨hv.1.1, hv.1.2, rfl⟩
      | byzRecv src dest body =>
        simp only [validAsyncStepBool, decide_eq_true_eq] at hv
        exact ⟨hv.1.1, hv.1.2, rfl⟩
      | stutter => rfl
    exact LTS.MTr.stepL hstep (ih (execAsyncStep π s a) hv.2)

-- Local deduplication & future-round cascade check on `Fin 6, t = 1, R = 2`:
-- process `4` buffers round-`1` messages *before* finishing round `0`, ignores duplicate or
-- equivocated round-`0` messages from faulty sender `5`, and cascades straight from round `0` to
-- round `2` (delivering its output) in a single `asyncApproxStep` once its 5th round-`0` sender
-- arrives!
example :
    let st₀ := asyncApproxInit (Fin 6) (1 : ℚ)
    -- The trace below exhibits these five round-1 messages before process 4 broadcasts.
    -- Sender 5 also equivocates in round 0.
    let preEvents : List (Fin 6 × RoundMsg ℚ) :=
      [(0, ⟨1, 1 / 4⟩), (1, ⟨1, 1 / 4⟩), (2, ⟨1, 3 / 4⟩), (3, ⟨1, 3 / 4⟩), (5, ⟨1, 50⟩),
       (5, ⟨0, 50⟩), (5, ⟨0, -50⟩),
       (1, ⟨0, 0⟩), (2, ⟨0, 1 / 2⟩), (3, ⟨0, 1⟩)]
    let stPre := preEvents.foldl
      (fun s ev => (asyncApproxStep 1 2 s ev.1 ev.2).nextState) st₀
    -- `stPre` has 4 round-0 senders `{1, 2, 3, 5}` (`< 6 - 1 = 5`), so it is still at round 0,
    -- and sender `5`'s second equivocated value `-50` was rejected in favor of `50`.
    let finalRes := asyncApproxStep 1 2 stPre 4 ⟨0, 1⟩
    stPre.round = 0 ∧
    stPre.heard 0 5 = some 50 ∧
    -- Delivering the 5th round-0 sender `4` advances round `0 → 1` (`est = (1/2 + 1)/2 = 3/4`)
    -- AND immediately cascades `1 → 2` using the 5 pre-buffered round-1 values (`est = 1/2`)!
    -- Any stale round-0 message arriving afterwards (`msg.round < st.round`) is ignored.
    let staleRes := asyncApproxStep 1 2 finalRes.nextState 0 ⟨0, 0⟩
    finalRes.nextState.round = 2 ∧
    finalRes.delivered = some (1 / 2) ∧
    finalRes.outgoing = broadcastAll (Fin 6) ⟨1, 3 / 4⟩ ∧
    staleRes.nextState.heard 0 0 = none ∧
    staleRes.outgoing = 0 ∧
    staleRes.delivered = none := by
  decide +kernel

-- Full reachable 2-round asynchronous trace on `Fin 6, t = 1` (`5 * 1 < 6`):
-- Correct processes `0..4` have inputs `0, 0, 1/2, 1, 1`. Faulty process `5` equivocates.
-- In both rounds `0, 1` omit `4` and `2, 3` omit `0`. Process `4` omits `0` in round 0 but
-- receives the entire round-1 quorum from `{0, 1, 2, 3, 5}` before it completes round 0.
private def asyncInp6 : Fin 6 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 1 / 2
  | 3 => 1
  | 4 => 1
  | 5 => 777

private def asyncTrace6 : List (Action (Fin 6) (RoundMsg ℚ)) :=
  -- Round 0 for `0, 1` (senders `{0, 1, 2, 3, 5}` with faulty `-50`, plus duplicate `5` replay):
  -- multiset `[-50, 0, 0, 1/2, 1]` → `trimmed 1 = [0, 0, 1/2]` → round-1 proposal `1/4`.
  [.byzRecv 5 0 ⟨0, -50⟩, .byzRecv 5 0 ⟨0, 999⟩,
   .deliver ⟨0, 0, ⟨0, 0⟩⟩, .deliver ⟨1, 0, ⟨0, 0⟩⟩,
   .deliver ⟨2, 0, ⟨0, 1 / 2⟩⟩, .deliver ⟨3, 0, ⟨0, 1⟩⟩,
   .byzRecv 5 1 ⟨0, -50⟩,
   .deliver ⟨0, 1, ⟨0, 0⟩⟩, .deliver ⟨1, 1, ⟨0, 0⟩⟩,
   .deliver ⟨2, 1, ⟨0, 1 / 2⟩⟩, .deliver ⟨3, 1, ⟨0, 1⟩⟩,
   -- Round 0 for `2, 3` (senders `{1, 2, 3, 4, 5}` with faulty `+50`):
   -- multiset `[0, 1/2, 1, 1, 50]` → `trimmed 1 = [1/2, 1, 1]` → round-1 proposal `3/4`.
   .byzRecv 5 2 ⟨0, 50⟩,
   .deliver ⟨1, 2, ⟨0, 0⟩⟩, .deliver ⟨2, 2, ⟨0, 1 / 2⟩⟩,
   .deliver ⟨3, 2, ⟨0, 1⟩⟩, .deliver ⟨4, 2, ⟨0, 1⟩⟩,
   .byzRecv 5 3 ⟨0, 50⟩,
   .deliver ⟨1, 3, ⟨0, 0⟩⟩, .deliver ⟨2, 3, ⟨0, 1 / 2⟩⟩,
   .deliver ⟨3, 3, ⟨0, 1⟩⟩, .deliver ⟨4, 3, ⟨0, 1⟩⟩,
   -- Process 4 buffers a round-1 quorum entirely from other senders.
   .deliver ⟨0, 4, ⟨1, 1 / 4⟩⟩, .deliver ⟨1, 4, ⟨1, 1 / 4⟩⟩,
   .deliver ⟨2, 4, ⟨1, 3 / 4⟩⟩, .deliver ⟨3, 4, ⟨1, 3 / 4⟩⟩, .byzRecv 5 4 ⟨1, 50⟩,
   -- The fifth round-0 sender advances 4 twice, proposing 3/4 and deciding 1/2.
   .byzRecv 5 4 ⟨0, 50⟩, .byzRecv 5 4 ⟨0, -50⟩,
   .deliver ⟨1, 4, ⟨0, 0⟩⟩, .deliver ⟨2, 4, ⟨0, 1 / 2⟩⟩,
   .deliver ⟨3, 4, ⟨0, 1⟩⟩, .deliver ⟨4, 4, ⟨0, 1⟩⟩,
   -- Round 1 for `0, 1` (senders `{0, 1, 2, 3, 5}` with faulty `-50`):
   -- `[-50, 1/4, 1/4, 3/4, 3/4]` → `trimmed 1 = [1/4, 1/4, 3/4]` → `(1/4 + 3/4)/2 = 1/2`.
   .byzRecv 5 0 ⟨1, -50⟩,
   .deliver ⟨0, 0, ⟨1, 1 / 4⟩⟩, .deliver ⟨1, 0, ⟨1, 1 / 4⟩⟩,
   .deliver ⟨2, 0, ⟨1, 3 / 4⟩⟩, .deliver ⟨3, 0, ⟨1, 3 / 4⟩⟩,
   .byzRecv 5 1 ⟨1, -50⟩,
   .deliver ⟨0, 1, ⟨1, 1 / 4⟩⟩, .deliver ⟨1, 1, ⟨1, 1 / 4⟩⟩,
   .deliver ⟨2, 1, ⟨1, 3 / 4⟩⟩, .deliver ⟨3, 1, ⟨1, 3 / 4⟩⟩,
   -- Round 1 for `2, 3` (senders `{1, 2, 3, 4, 5}` with faulty `+50`):
   -- `[1/4, 3/4, 3/4, 3/4, 50]` → `trimmed 1 = [3/4, 3/4, 3/4]` → `3/4`.
   .byzRecv 5 2 ⟨1, 50⟩,
   .deliver ⟨1, 2, ⟨1, 1 / 4⟩⟩, .deliver ⟨2, 2, ⟨1, 3 / 4⟩⟩,
   .deliver ⟨3, 2, ⟨1, 3 / 4⟩⟩, .deliver ⟨4, 2, ⟨1, 3 / 4⟩⟩,
   .byzRecv 5 3 ⟨1, 50⟩,
   .deliver ⟨1, 3, ⟨1, 1 / 4⟩⟩, .deliver ⟨2, 3, ⟨1, 3 / 4⟩⟩,
   .deliver ⟨3, 3, ⟨1, 3 / 4⟩⟩, .deliver ⟨4, 3, ⟨1, 3 / 4⟩⟩]

theorem asyncApprox_fin6_round2_reachable :
    let π := asyncApproxProtocol (Fin 6) ℚ 1 2
    let sFinal := execAsync π (π.start {5} asyncInp6) asyncTrace6
    π.Reachable {5} asyncInp6 sFinal ∧
    sFinal.ProcDecided 0 (1 / 2) ∧
    sFinal.ProcDecided 1 (1 / 2) ∧
    sFinal.ProcDecided 2 (3 / 4) ∧
    sFinal.ProcDecided 3 (3 / 4) ∧
    sFinal.ProcDecided 4 (1 / 2) ∧
    |(1 / 2 : ℚ) - 3 / 4| ≤ 1 / 4 := by
  intro π sFinal
  have hv : validAsyncTraceBool π {5} (π.start {5} asyncInp6) asyncTrace6 = true := by
    decide +kernel
  refine ⟨⟨asyncTrace6, mTr_of_validAsyncTraceBool π {5} _ asyncTrace6 hv⟩, ?_⟩
  decide +kernel

-- Reachable non-contraction counterexample on `Fin 5, t = 1` (`|P| = 5 = 5 * t`):
-- `asyncApproxProtocol (Fin 5) ℚ 1 1` fails `1 / 2`-agreement because correct processes `0` and
-- `2` can reach `ProcDecided 0 0` and `ProcDecided 2 1`!
private def asyncInp5 : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 0

private def asyncTrace5 : List (Action (Fin 5) (RoundMsg ℚ)) :=
  [.byzRecv 4 0 ⟨0, 0⟩,
   .deliver ⟨0, 0, ⟨0, 0⟩⟩, .deliver ⟨1, 0, ⟨0, 0⟩⟩, .deliver ⟨2, 0, ⟨0, 1⟩⟩,
   .byzRecv 4 2 ⟨0, 1⟩,
   .deliver ⟨0, 2, ⟨0, 0⟩⟩, .deliver ⟨2, 2, ⟨0, 1⟩⟩, .deliver ⟨3, 2, ⟨0, 1⟩⟩]

example : ¬ (asyncApproxProtocol (Fin 5) ℚ 1 1).SolvesUnitAsyncApproxAgreement 1 (1 / 2) := by
  intro hsol
  let π := asyncApproxProtocol (Fin 5) ℚ 1 1
  let sFinal := execAsync π (π.start {4} asyncInp5) asyncTrace5
  have hv : validAsyncTraceBool π {4} (π.start {4} asyncInp5) asyncTrace5 = true := by
    decide +kernel
  have hreach : π.Reachable {4} asyncInp5 sFinal :=
    ⟨asyncTrace5, mTr_of_validAsyncTraceBool π {4} _ asyncTrace5 hv⟩
  have hd0 : sFinal.ProcDecided 0 0 := by decide +kernel
  have hd2 : sFinal.ProcDecided 2 1 := by decide +kernel
  have hx : ∀ k : Fin 5, k ∉ ({4} : Finset (Fin 5)) → asyncInp5 k ∈ Set.Icc (0 : ℚ) 1 := by
    intro k _
    change 0 ≤ asyncInp5 k ∧ asyncInp5 k ≤ 1
    revert k
    decide +kernel
  have habs := hsol.agreement {4} (by decide) asyncInp5 hx sFinal hreach
    0 (by decide) 2 (by decide) 0 1 hd0 hd2
  norm_num at habs

end CslibFrontierTests.Distributed.ApproxAgreement
