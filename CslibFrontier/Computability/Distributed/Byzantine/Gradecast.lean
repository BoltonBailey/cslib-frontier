/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Byzantine.PhaseKing
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Computability.Distributed.PartialSynchrony.Basic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Feldman–Micali 3-Round Synchronous Gradecast (`n > 3 * t`)

This module formalizes Protocol Gradecast (`gradecastOutput` and its message-bounded bitstring
form `boundedGradecastOutput`), Claim T1-1, honest communication bounds, and the three
graded-broadcast correctness properties as steps toward `#11037`, after
[Feldman and Micali][FeldmanMicali1997] (§3, p. 888 for message bounds; §5.2, p. 893 for Protocol
Gradecast, Theorem 1, and Claim T1-1; pp. 893–894 for the proof and remarks), for any finite party
type `P` tolerating a corrupted set `F : Finset P` with `F.card ≤ t` and `3 * t < Fintype.card P`.

Printed page 892 of [Feldman and Micali][FeldmanMicali1997], which states the graded-broadcast
definition (Section 5.1), is missing from the public MIT CSAIL scan and paywalled on SIAM, so it
remains unread (`#11037`); results-inventory registration remains open under `#11037` until p. 892
is verified directly at the source. The multi-tape Turing-machine polynomial-time half of Theorem 1
is proved in `CslibFrontier.Computability.Distributed.Byzantine.GradecastPolyTime`, and the
downstream Graded Verifiable Secret Sharing consumer (`GradedSV` / `GradedR`, §6.2–6.3) is in
`CslibFrontier.Computability.Distributed.Byzantine.GradedVSS`.

## Source-to-Lean mapping

* Parties `1, …, n` map to an arbitrary finite type `P` (`[Fintype P] [DecidableEq P]`), corrupted
  parties to `F : Finset P` with `F.card ≤ t` and `3 * t < Fintype.card P`, and the round-by-round
  schedule to `sched : GradecastSchedule P Val`.
* Communication rounds 1–3 map to `round1Inbox`, `round2Inbox`, and `round3Inbox`, and local
  decisions `(val, grade)` map to `gradecastOutput F dealer t sched i : GradecastOutput Val`.
* For bitstring messages (`Val = List Bool`) with message bound `k : ℕ`, `boundedRound1Inbox`,
  `boundedRound2Inbox`, and `boundedRound3Inbox` truncate every incoming message at each round to
  its `k`-bit prefix (`Option.map (List.take k)`), matching the message-bound mechanism of
  [FeldmanMicali1997] p. 888. `claim_T1_1` proves that no honest party sends a message longer than
  `k` in rounds 1–3, `boundedGradecastHonestBitsSent_le` bounds total honest communication, and
  `boundedGradecastOutput_eq_gradecastOutput_truncate` bridges the truncated execution back to
  `gradecastOutput`.
* All three graded-broadcast step theorems (`validity`, `agreement_of_pos_grade`,
  `grade_gap_le_one`, and their message-bounded counterparts) quantify over arbitrary party indices
  `i, j : P` under the deterministic output rule, so they immediately restrict to good parties
  `∉ F`.

## Deviations from [FeldmanMicali1997] §5.2

1. **Thresholds (`n - t` and `t + 1` vs. `2n / 3` and `n / 3`):** This formalization uses explicit
   `n - t` and `t + 1` with `3 * t < n` (`n = Fintype.card P`) and `F.card ≤ t` instead of `2n / 3`
   and `n / 3` under fewer than `n / 3` faults. These coincide at `n = 3 * t + 1` and
   `n = 3 * t + 2`, and differ for `n ≥ 3 * t + 3` (for example, at `n = 7, t = 1`, `t + 1 = 2`
   whereas `⌈7 / 3⌉ = 3`), while preserving all three graded-broadcast steps whenever `3 * t < n`.
2. **Round count (`3` vs. "four-round"):** Counts the `3` communication rounds rather than counting
   the final local output phase as a fourth round.
3. **Grade-0 output value (`default` vs. `ε`):** Outputs `default` of an arbitrary
   `[Inhabited Val]` (which is `[]` for `Val = List Bool`) instead of a distinguished empty string.
4. **Adversary model (static `F` and message table vs. dynamic rushing / adaptive faults):**
   `GradecastSchedule` fixes the corrupted set `F` (`F.card ≤ t`) and message table
   `(byzR1, byzR2, byzR3)` upfront. Because honest transitions are deterministic, quantifying over
   all `sched : GradecastSchedule P Val` captures dynamic rushing message choices on a fixed
   corrupted set `F` (analogous to
   `Cslib.Distributed.Byzantine.SyncProtocol.adaptiveState_eq_state`),
   while adaptive corruption chosen mid-execution is covered only by reducing to the final
   corrupted set.
5. **Optional honest-dealer input (`Option Val`):** `dealerInput : Option Val` allows an honest
   dealer to send nothing (`none`); `validity` explicitly assumes `sched.dealerInput = some v`,
   while `gradecastOutput_eq_zero_of_none` handles the silent honest dealer (`none`).
6. **Uniqueness condition on `uniqueAboveOn` thresholds:** Both `round3HonestVote` and
   `decideOutput` extract a value via `Cslib.Distributed.Byzantine.uniqueAboveOn`, which returns
   `none` when two distinct non-`none` values simultaneously meet the threshold. When `3 * t < n`
   and `F.card ≤ t`, at most one value can appear `n - t` times and at most one value can appear
   `t + 1` times in any party's round-3 inbox, so ties never occur in protocol runs; on arbitrary
   inboxes passed directly to `decideOutput`, ties fall through to `⟨default, 0⟩`.

## Model choice and sibling placement

* **Why a dedicated model alongside `SyncProtocol`, `AuthProtocol`, and
  `AsyncByzantine.Protocol`:** `Cslib.Distributed.Byzantine.SyncProtocol` models arbitrary-round
  protocols where every process starts with a local input (`P → In`) and produces a per-process
  output; `Cslib.Distributed.Byzantine.AuthProtocol` models authenticated signature chains
  (`DolevStrong`); and `Cslib.Distributed.AsyncByzantine.Protocol` models unbounded asynchronous
  executions. Gradecast is a fixed 3-round unauthenticated synchronous dealer-broadcast primitive
  with an asymmetric `Option Val` dealer, per-round Byzantine schedules, and a graded output
  `GradecastOutput Val` (`val : Val`, `grade : Fin 3`). Generalizing `P` to `[Fintype P]` aligns it
  with sibling `Byzantine` modules while keeping `gradecastOutput` directly `decide`-computable and
  reusing `PhaseKing` (`uniqueAboveOn`, `card_filter_le_sdiff_add`) and
  `Cslib.Distributed.PartialSynchrony.prevoteQuorum_unique`.

## Main definitions

* `Cslib.Distributed.Byzantine.Gradecast.GradecastSchedule`: 3-round Byzantine message schedule.
* `Cslib.Distributed.Byzantine.Gradecast.GradecastOutput`: `(val, grade)` output with
  `grade : Fin 3`.
* `Cslib.Distributed.Byzantine.Gradecast.round1Inbox`,
  `Cslib.Distributed.Byzantine.Gradecast.round2Inbox`,
  `Cslib.Distributed.Byzantine.Gradecast.round3HonestVote` (with interface lemma
  `Cslib.Distributed.Byzantine.Gradecast.unique_round3_vote`),
  `Cslib.Distributed.Byzantine.Gradecast.round3Inbox`,
  `Cslib.Distributed.Byzantine.Gradecast.decideOutput`,
  `Cslib.Distributed.Byzantine.Gradecast.gradecastOutput`: round transitions and final output.
* `Cslib.Distributed.Byzantine.Gradecast.GradecastSchedule.truncate`,
  `Cslib.Distributed.Byzantine.Gradecast.boundedRound1Inbox`,
  `Cslib.Distributed.Byzantine.Gradecast.boundedRound2Sent`,
  `Cslib.Distributed.Byzantine.Gradecast.boundedRound2Inbox`,
  `Cslib.Distributed.Byzantine.Gradecast.boundedRound3HonestVote`,
  `Cslib.Distributed.Byzantine.Gradecast.boundedRound3Sent`,
  `Cslib.Distributed.Byzantine.Gradecast.boundedRound3Inbox`,
  `Cslib.Distributed.Byzantine.Gradecast.boundedGradecastOutput`,
  `Cslib.Distributed.Byzantine.Gradecast.boundedGradecastHonestBitsSent`: message-bounded bitstring
  Gradecast with per-round `k`-bit prefix truncation and honest bit-communication counter.

## Main results

* `Cslib.Distributed.Byzantine.Gradecast.uniqueAboveJoin_eq_some_iff`: threshold characterization of
  `(uniqueAboveOn ... thr msgs).join = some v`, reused by `GradecastPolyTime`.
* `Cslib.Distributed.Byzantine.Gradecast.validity`: honest-dealer validity (property 3 in the proof
  of Theorem 1, [FeldmanMicali1997] §5.2, pp. 893–894; step toward `#11037`).
* `Cslib.Distributed.Byzantine.Gradecast.agreement_of_pos_grade`: positive-grade agreement
  (property 1 in the proof of Theorem 1, [FeldmanMicali1997] §5.2, pp. 893–894; step toward
  `#11037`).
* `Cslib.Distributed.Byzantine.Gradecast.grade_gap_le_one`: graded consistency (property 2 in the
  proof of Theorem 1, [FeldmanMicali1997] §5.2, pp. 893–894; step toward `#11037`):
  `grade i ≤ grade j + 1`, equivalent on `Fin 3` to grade `2` at `i` forcing grade `≥ 1` at `j`.
* `Cslib.Distributed.Byzantine.Gradecast.gradecastOutput_eq_zero_of_none`: silent honest dealer
  yields `⟨default, 0⟩` at every party.
* `Cslib.Distributed.Byzantine.Gradecast.claim_T1_1`: Claim T1-1 ([FeldmanMicali1997] §5.2, p. 893):
  no honest player sends a message longer than `k` bits in rounds 1–3.
* `Cslib.Distributed.Byzantine.Gradecast.boundedGradecastHonestBitsSent_le`: honest communication
  bound `(2 * (univ \ F).card + if dealer ∈ F then 0 else 1) * Fintype.card P * k`.
* `Cslib.Distributed.Byzantine.Gradecast.boundedGradecastOutput_eq_gradecastOutput_truncate`:
  exact equivalence between per-round truncated Gradecast and `gradecastOutput` on the truncated
  schedule.
* `Cslib.Distributed.Byzantine.Gradecast.boundedGradecast_validity`,
  `Cslib.Distributed.Byzantine.Gradecast.boundedGradecast_agreement_of_pos_grade`,
  `Cslib.Distributed.Byzantine.Gradecast.boundedGradecast_grade_gap_le_one`,
  `Cslib.Distributed.Byzantine.Gradecast.boundedGradecast_output_length_le`: graded-broadcast
  correctness and output-length bound for message-bounded Gradecast.

## References

* [P. Feldman, S. Micali, *An Optimal Probabilistic Protocol for Synchronous Byzantine
  Agreement*][FeldmanMicali1997]
-/

public section

namespace Cslib.Distributed.Byzantine.Gradecast

open Cslib.Distributed.Byzantine

/-! ### 1. Multiplicity Counting and Extraction via `uniqueAboveOn` -/

private def countSome {P Val : Type*} [Fintype P] [DecidableEq Val]
    (msgs : P → Option Val) (v : Val) : ℕ :=
  (Finset.univ.filter fun j => msgs j = some v).card

private theorem le_countSome_of_subset {P Val : Type*} [Fintype P] [DecidableEq Val]
    {msgs : P → Option Val} {S : Finset P} {v : Val}
    (hS : ∀ j ∈ S, msgs j = some v) :
    S.card ≤ countSome msgs v := by
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hS j hj

private theorem filter_isSome_filter_eq {P Val : Type*} [Fintype P] [DecidableEq Val]
    (msgs : P → Option Val) (v : Val) :
    ((Finset.univ.filter fun j : P => (msgs j).isSome).filter fun j =>
      msgs j = some v) =
      Finset.univ.filter fun j => msgs j = some v := by
  ext j
  simp +contextual

/-- Characterization of `(uniqueAboveOn ... thr msgs).join = some v` for `1 ≤ thr`: `v` is the
unique value occurring as `some v` at least `thr` times in `msgs`. -/
theorem uniqueAboveJoin_eq_some_iff {P Val : Type*} [Fintype P] [DecidableEq Val]
    {thr : ℕ} (hthr : 1 ≤ thr) {msgs : P → Option Val} {v : Val} :
    (uniqueAboveOn (Finset.univ.filter fun j => (msgs j).isSome) thr msgs).join = some v ↔
      thr ≤ (Finset.univ.filter fun j => msgs j = some v).card ∧
        ∀ w, thr ≤ (Finset.univ.filter fun j => msgs j = some w).card → w = v := by
  rw [Option.join_eq_some_iff, uniqueAboveOn_eq_some_iff hthr]
  simp only [filter_isSome_filter_eq]
  constructor
  · rintro ⟨hv, huniq⟩
    exact ⟨hv, fun w hw => Option.some.inj (huniq (some w) (filter_isSome_filter_eq msgs w ▸ hw))⟩
  · rintro ⟨hv, huniq⟩
    refine ⟨hv, fun w hw => ?_⟩
    cases w with
    | none =>
        have h0 : ((Finset.univ.filter fun j : P => (msgs j).isSome).filter fun j =>
            msgs j = none).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j hj hnone => by
            simp [hnone] at hj)
        omega
    | some w => exact congrArg some (huniq w (filter_isSome_filter_eq msgs w ▸ hw))

private theorem uniqueAboveJoin_gradeTwo_eq_some_iff {P Val : Type*} [Fintype P] [DecidableEq Val]
    {t : ℕ} (h3t : 3 * t < Fintype.card P) {msgs : P → Option Val} {v : Val} :
    (uniqueAboveOn (Finset.univ.filter fun j => (msgs j).isSome)
      (Fintype.card P - t) msgs).join = some v ↔
      Fintype.card P - t ≤ countSome msgs v := by
  rw [Option.join_eq_some_iff, uniqueAboveOn_eq_some_iff_of_lt_two_mul, countSome,
    filter_isSome_filter_eq]
  have hcard : (Finset.univ.filter fun j : P => (msgs j).isSome).card ≤ Fintype.card P := by
    finset_card
  omega

/-! ### 2. Synchronous Three-Round Model and Transition Semantics -/

/-- Synchronous Byzantine message schedule for one Gradecast instance on party set `P`. When
`dealer ∉ F`, the dealer honestly distributes `dealerInput`; otherwise `byzR1` determines each
receiver's round-1 input. In rounds 2 and 3, `byzR2 s i` and `byzR3 s i` supply messages from
Byzantine senders `s ∈ F`. -/
structure GradecastSchedule (P : Type*) (Val : Type*) where
  /-- Round-1 value broadcast when the dealer is honest. -/
  dealerInput : Option Val
  /-- Per-receiver round-1 values injected by a Byzantine dealer. -/
  byzR1 : P → Option Val
  /-- Round-2 echo messages `byzR2 s i` sent from Byzantine party `s` to `i`. -/
  byzR2 : P → P → Option Val
  /-- Round-3 vote messages `byzR3 s i` sent from Byzantine party `s` to `i`. -/
  byzR3 : P → P → Option Val

/-- Gradecast output pair `(val, grade)` where `grade ∈ {0, 1, 2}`. -/
structure GradecastOutput (Val : Type*) where
  /-- Value output by a party at the end of Gradecast. -/
  val : Val
  /-- Confidence grade in `{0, 1, 2}` assigned to the output. -/
  grade : Fin 3
  deriving @[expose] DecidableEq

/-- Round-1 value delivered to party `i` from `dealer`. -/
@[expose] def round1Inbox {P Val : Type*} [DecidableEq P] (F : Finset P) (dealer : P)
    (sched : GradecastSchedule P Val) (i : P) : Option Val :=
  if dealer ∈ F then sched.byzR1 i else sched.dealerInput

/-- Round-2 inbox of receiver `i` indexed by sender `s`. Honest senders `s ∉ F` echo their
round-1 inbox `round1Inbox F dealer sched s`. -/
@[expose] def round2Inbox {P Val : Type*} [DecidableEq P] (F : Finset P) (dealer : P)
    (sched : GradecastSchedule P Val) (i s : P) : Option Val :=
  if s ∈ F then sched.byzR2 s i else round1Inbox F dealer sched s

/-- Round-3 vote computed by an honest party `s`: `some v*` if `v*` is the unique value sent by
at least `Fintype.card P - t` senders in `round2Inbox` (equivalent to existence when
`3 * t < Fintype.card P`), and `none` otherwise. -/
@[expose] def round3HonestVote {P Val : Type*} [Fintype P] [DecidableEq P] [DecidableEq Val]
    (F : Finset P) (dealer : P) (t : ℕ)
    (sched : GradecastSchedule P Val) (s : P) : Option Val :=
  (uniqueAboveOn (Finset.univ.filter fun j => (round2Inbox F dealer sched s j).isSome)
    (Fintype.card P - t) (round2Inbox F dealer sched s)).join

/-- Round-3 inbox of receiver `i` indexed by sender `s`. Honest senders `s ∉ F` send
`round3HonestVote F dealer t sched s`. -/
@[expose] def round3Inbox {P Val : Type*} [Fintype P] [DecidableEq P] [DecidableEq Val]
    (F : Finset P) (dealer : P) (t : ℕ)
    (sched : GradecastSchedule P Val) (i s : P) : Option Val :=
  if s ∈ F then sched.byzR3 s i else round3HonestVote F dealer t sched s

/-- Local Gradecast decision function applied by party `i` to its round-3 inbox `msgs`:
- `⟨v*, 2⟩` if `v*` is the unique value with `{j | msgs j = some v*}.card ≥ Fintype.card P - t`
- `⟨v*, 1⟩` otherwise if `v*` is the unique value with `{j | msgs j = some v*}.card ≥ t + 1`
  (ties, where two distinct values both reach `t + 1`, yield `⟨default, 0⟩`)
- `⟨default, 0⟩` otherwise. -/
@[expose] def decideOutput {P Val : Type*} [Fintype P] [DecidableEq Val] [Inhabited Val]
    (t : ℕ) (msgs : P → Option Val) : GradecastOutput Val :=
  let someSenders := Finset.univ.filter fun j => (msgs j).isSome
  match (uniqueAboveOn someSenders (Fintype.card P - t) msgs).join with
  | some v => ⟨v, 2⟩
  | none =>
      match (uniqueAboveOn someSenders (t + 1) msgs).join with
      | some v => ⟨v, 1⟩
      | none => ⟨default, 0⟩

/-- Final Gradecast output `(val, grade)` of party `i` under schedule `sched`. -/
@[expose] def gradecastOutput {P Val : Type*} [Fintype P] [DecidableEq P] [DecidableEq Val]
    [Inhabited Val] (F : Finset P) (dealer : P) (t : ℕ)
    (sched : GradecastSchedule P Val) (i : P) : GradecastOutput Val :=
  decideOutput t (round3Inbox F dealer t sched i)

private theorem decideOutput_spec {P Val : Type*} [Fintype P] [DecidableEq Val] [Inhabited Val]
    {t : ℕ} (h3t : 3 * t < Fintype.card P) (msgs : P → Option Val) :
    (∃ v, Fintype.card P - t ≤ countSome msgs v ∧ decideOutput t msgs = ⟨v, 2⟩) ∨
    (∃ v, (∀ w, ¬ Fintype.card P - t ≤ countSome msgs w) ∧ t + 1 ≤ countSome msgs v ∧
      (∀ w, t + 1 ≤ countSome msgs w → w = v) ∧ decideOutput t msgs = ⟨v, 1⟩) ∨
    ((∀ w, ¬ Fintype.card P - t ≤ countSome msgs w) ∧
      (¬ ∃ v, t + 1 ≤ countSome msgs v ∧ ∀ w, t + 1 ≤ countSome msgs w → w = v) ∧
      decideOutput t msgs = ⟨default, 0⟩) := by
  dsimp only [decideOutput]
  cases hm₂ :
      (uniqueAboveOn (Finset.univ.filter fun j => (msgs j).isSome)
        (Fintype.card P - t) msgs).join with
  | some v =>
      left
      exact ⟨v, (uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mp hm₂, rfl⟩
  | none =>
      have hno2 : ∀ w, ¬ Fintype.card P - t ≤ countSome msgs w := fun w hw => by
        have := (uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mpr hw
        simp [hm₂] at this
      cases hm₁ :
          (uniqueAboveOn (Finset.univ.filter fun j => (msgs j).isSome) (t + 1) msgs).join with
      | some v =>
          right; left
          obtain ⟨hv, huniq⟩ := (uniqueAboveJoin_eq_some_iff (Nat.succ_pos t)).mp hm₁
          exact ⟨v, hno2, hv, huniq, rfl⟩
      | none =>
          right; right
          refine ⟨hno2, ?_, rfl⟩
          rintro ⟨v, hv, huniq⟩
          have := (uniqueAboveJoin_eq_some_iff (Nat.succ_pos t)).mpr ⟨hv, huniq⟩
          simp [hm₁] at this

private theorem decideOutput_eq_two_of_count {P Val : Type*} [Fintype P] [DecidableEq Val]
    [Inhabited Val] {t : ℕ} (h3t : 3 * t < Fintype.card P) {msgs : P → Option Val} {v : Val}
    (hv : Fintype.card P - t ≤ countSome msgs v) :
    decideOutput t msgs = ⟨v, 2⟩ := by
  rcases decideOutput_spec h3t msgs with ⟨w, hw, h⟩ | ⟨_, hno, _⟩ | ⟨hno, _⟩
  · have hwv : w = v := Option.some.inj
        (((uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mpr hw).symm.trans
          ((uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mpr hv))
    exact hwv ▸ h
  · exact absurd hv (hno v)
  · exact absurd hv (hno v)

/-! ### 3. Core Gradecast Correctness Steps (`#11037`) -/

/-- Interface lemma for `round3HonestVote`: when `3 * t < Fintype.card P` and `F.card ≤ t`, no two
parties accumulate `Fintype.card P - t` round-2 echoes for distinct values, so no two honest
parties send distinct round-3 votes `v₁ ≠ v₂`. -/
theorem unique_round3_vote {P Val : Type*} [Fintype P] [DecidableEq P] [DecidableEq Val]
    {t : ℕ} (h3t : 3 * t < Fintype.card P) {F : Finset P} (hF : F.card ≤ t) (dealer : P)
    (sched : GradecastSchedule P Val) {i₁ i₂ : P} {v₁ v₂ : Val}
    (h₁ : round3HonestVote F dealer t sched i₁ = some v₁)
    (h₂ : round3HonestVote F dealer t sched i₂ = some v₂) :
    v₁ = v₂ :=
  Cslib.Distributed.PartialSynchrony.prevoteQuorum_unique
    (honestEcho := round1Inbox F dealer sched)
    (m₁ := round2Inbox F dealer sched i₁)
    (m₂ := round2Inbox F dealer sched i₂)
    h3t hF
    (fun s hs _ hw => by simp only [round2Inbox, hs, ↓reduceIte] at hw; exact hw)
    (fun s hs _ hw => by simp only [round2Inbox, hs, ↓reduceIte] at hw; exact hw)
    ((uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mp h₁)
    ((uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mp h₂)

private theorem round3_pos_count_unique {P Val : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq Val] {t : ℕ} (h3t : 3 * t < Fintype.card P) {F : Finset P} (hF : F.card ≤ t)
    (dealer : P) (sched : GradecastSchedule P Val) {i₁ i₂ : P} {v₁ v₂ : Val}
    (h₁ : t + 1 ≤ countSome (round3Inbox F dealer t sched i₁) v₁)
    (h₂ : t + 1 ≤ countSome (round3Inbox F dealer t sched i₂) v₂) :
    v₁ = v₂ := by
  have hs₁ : ∃ s₁ ∈ Finset.univ.filter (fun s => round3Inbox F dealer t sched i₁ s = some v₁),
      s₁ ∉ F := by
    finset_card [countSome]
  have hs₂ : ∃ s₂ ∈ Finset.univ.filter (fun s => round3Inbox F dealer t sched i₂ s = some v₂),
      s₂ ∉ F := by
    finset_card [countSome]
  obtain ⟨s₁, hs₁Mem, hs₁Honest⟩ := hs₁
  obtain ⟨s₂, hs₂Mem, hs₂Honest⟩ := hs₂
  have hm₁ := (Finset.mem_filter.mp hs₁Mem).2
  have hm₂ := (Finset.mem_filter.mp hs₂Mem).2
  simp only [round3Inbox, hs₁Honest, hs₂Honest, ↓reduceIte] at hm₁ hm₂
  exact unique_round3_vote h3t hF dealer sched hm₁ hm₂

/-- Honest-dealer validity (property 3 in the proof of Theorem 1,
[Feldman and Micali][FeldmanMicali1997], §5.2, pp. 893–894; step toward `#11037`): when
`3 * t < Fintype.card P`, `F.card ≤ t`, and an honest dealer `dealer ∉ F` distributes `some v`,
every party `i` outputs `⟨v, 2⟩`. -/
theorem validity {P Val : Type*} [Fintype P] [DecidableEq P] [DecidableEq Val] [Inhabited Val]
    {t : ℕ} (h3t : 3 * t < Fintype.card P) {F : Finset P} (hF : F.card ≤ t) {dealer : P}
    (hd : dealer ∉ F) (sched : GradecastSchedule P Val) {v : Val}
    (hinit : sched.dealerInput = some v) (i : P) :
    gradecastOutput F dealer t sched i = ⟨v, 2⟩ := by
  have hHcard : Fintype.card P - t ≤ (Finset.univ \ F).card := by finset_card
  have hr3Vote : ∀ s, s ∉ F → round3HonestVote F dealer t sched s = some v := by
    intro s _
    rw [round3HonestVote, uniqueAboveJoin_gradeTwo_eq_some_iff h3t]
    refine le_trans hHcard (le_countSome_of_subset fun u hu => ?_)
    have huh := (Finset.mem_sdiff.mp hu).right
    simp [round2Inbox, round1Inbox, huh, hd, hinit]
  have hr3Count : Fintype.card P - t ≤ countSome (round3Inbox F dealer t sched i) v := by
    refine le_trans hHcard (le_countSome_of_subset fun s hs => ?_)
    have hsh := (Finset.mem_sdiff.mp hs).right
    simp only [round3Inbox, hsh, ↓reduceIte]
    exact hr3Vote s hsh
  exact decideOutput_eq_two_of_count h3t hr3Count

private theorem grade_pos_le_count {P Val : Type*} [Fintype P] [DecidableEq Val] [Inhabited Val]
    {t : ℕ} (h3t : 3 * t < Fintype.card P) {msgs : P → Option Val}
    (hpos : 1 ≤ (decideOutput t msgs).grade.val) :
    t + 1 ≤ countSome msgs (decideOutput t msgs).val := by
  rcases decideOutput_spec h3t msgs with ⟨v, hv, h⟩ | ⟨v, _, hv, _, h⟩ | ⟨_, _, h⟩ <;>
    simp only [h] at hpos ⊢
  · omega
  · exact hv
  · simp at hpos

/-- Positive-grade agreement (property 1 in the proof of Theorem 1,
[Feldman and Micali][FeldmanMicali1997], §5.2, pp. 893–894; step toward `#11037`): when
`3 * t < Fintype.card P` and `F.card ≤ t`, any two parties `i, j` outputting grades `≥ 1` agree on
their output value. -/
theorem agreement_of_pos_grade {P Val : Type*} [Fintype P] [DecidableEq P] [DecidableEq Val]
    [Inhabited Val] {t : ℕ} (h3t : 3 * t < Fintype.card P) {F : Finset P} (hF : F.card ≤ t)
    (dealer : P) (sched : GradecastSchedule P Val) {i j : P}
    (hi : 1 ≤ (gradecastOutput F dealer t sched i).grade.val)
    (hj : 1 ≤ (gradecastOutput F dealer t sched j).grade.val) :
    (gradecastOutput F dealer t sched i).val = (gradecastOutput F dealer t sched j).val :=
  round3_pos_count_unique h3t hF dealer sched
    (grade_pos_le_count h3t hi) (grade_pos_le_count h3t hj)

private theorem grade_eq_two_le_count {P Val : Type*} [Fintype P] [DecidableEq Val] [Inhabited Val]
    {t : ℕ} (h3t : 3 * t < Fintype.card P) {msgs : P → Option Val}
    (h2 : (decideOutput t msgs).grade = 2) :
    Fintype.card P - t ≤ countSome msgs (decideOutput t msgs).val := by
  rcases decideOutput_spec h3t msgs with ⟨v, hv, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ <;>
    simp only [h] at h2 ⊢
  · exact hv
  all_goals simp at h2

private theorem gradeOne_le_of_gradeTwo {P Val : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq Val] {t : ℕ} (h3t : 3 * t < Fintype.card P) {F : Finset P} (hF : F.card ≤ t)
    (dealer : P) (sched : GradecastSchedule P Val) {i : P} {v : Val}
    (h₂ : Fintype.card P - t ≤ countSome (round3Inbox F dealer t sched i) v) (j : P) :
    t + 1 ≤ countSome (round3Inbox F dealer t sched j) v := by
  have hHonest : ∀ s ∉ F, round3Inbox F dealer t sched i s = round3Inbox F dealer t sched j s :=
    fun s hs => by simp only [round3Inbox, hs, ↓reduceIte]
  have hi := card_filter_le_sdiff_add (F := F) hHonest (some v)
  have hj : ((Finset.univ \ F).filter fun s => round3Inbox F dealer t sched j s = some v).card ≤
      countSome (round3Inbox F dealer t sched j) v :=
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  simp only [countSome] at h₂ hj ⊢
  omega

/-- Graded consistency (property 2 in the proof of Theorem 1,
[Feldman and Micali][FeldmanMicali1997], §5.2, pp. 893–894; step toward `#11037`): when
`3 * t < Fintype.card P` and `F.card ≤ t`, output grades of any two parties `i, j` satisfy
`grade i ≤ grade j + 1` (equivalently on `Fin 3`, grade `2` at `i` forces grade `≥ 1` at `j` and
`|grade i - grade j| ≤ 1`). -/
theorem grade_gap_le_one {P Val : Type*} [Fintype P] [DecidableEq P] [DecidableEq Val]
    [Inhabited Val] {t : ℕ} (h3t : 3 * t < Fintype.card P) {F : Finset P} (hF : F.card ≤ t)
    (dealer : P) (sched : GradecastSchedule P Val) (i j : P) :
    (gradecastOutput F dealer t sched i).grade.val ≤
      (gradecastOutput F dealer t sched j).grade.val + 1 := by
  have hilt : (gradecastOutput F dealer t sched i).grade.val < 3 := Fin.isLt _
  by_cases hi : (gradecastOutput F dealer t sched i).grade = 2
  · have hj₁ : t + 1 ≤ countSome (round3Inbox F dealer t sched j)
        (gradecastOutput F dealer t sched i).val :=
      gradeOne_le_of_gradeTwo h3t hF dealer sched (grade_eq_two_le_count h3t hi) j
    have hjUniq : ∀ w, t + 1 ≤ countSome (round3Inbox F dealer t sched j) w →
        w = (gradecastOutput F dealer t sched i).val :=
      fun w hw => round3_pos_count_unique h3t hF dealer sched hw hj₁
    rcases decideOutput_spec h3t (round3Inbox F dealer t sched j) with
        ⟨_, _, hj⟩ | ⟨_, _, _, _, hj⟩ | ⟨_, hno, _⟩
    · simp only [gradecastOutput, hj]; omega
    · simp only [gradecastOutput, hj]; omega
    · exact absurd ⟨_, hj₁, hjUniq⟩ hno
  · have hne : (gradecastOutput F dealer t sched i).grade.val ≠ 2 :=
      fun h => hi (Fin.ext h)
    omega

/-- Silent honest-dealer rejection: when `3 * t < Fintype.card P`, `F.card ≤ t`, and an honest
dealer `dealer ∉ F` sends nothing (`sched.dealerInput = none`), no honest party sends a round-3
vote and every party `i` outputs `⟨default, 0⟩`. -/
theorem gradecastOutput_eq_zero_of_none {P Val : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq Val] [Inhabited Val] {t : ℕ} (h3t : 3 * t < Fintype.card P)
    {F : Finset P} (hF : F.card ≤ t) {dealer : P} (hd : dealer ∉ F)
    (sched : GradecastSchedule P Val) (hnone : sched.dealerInput = none) (i : P) :
    gradecastOutput F dealer t sched i = ⟨default, 0⟩ := by
  have hvote_none : ∀ s, round3HonestVote F dealer t sched s = none := by
    intro s
    cases hv : round3HonestVote F dealer t sched s with
    | none => rfl
    | some v =>
        have hcnt := (uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mp hv
        have hsub : (Finset.univ.filter fun u => round2Inbox F dealer sched s u = some v) ⊆ F := by
          intro u hu
          by_contra huF
          have hm := (Finset.mem_filter.mp hu).2
          simp [round2Inbox, round1Inbox, huF, hd, hnone] at hm
        have hle : countSome (round2Inbox F dealer sched s) v ≤ F.card :=
          Finset.card_le_card hsub
        omega
  have hr3_le : ∀ v, countSome (round3Inbox F dealer t sched i) v ≤ F.card := by
    intro v
    refine Finset.card_le_card fun s hs => ?_
    by_contra hsF
    have hm := (Finset.mem_filter.mp hs).2
    simp [round3Inbox, hsF, hvote_none s] at hm
  rcases decideOutput_spec h3t (round3Inbox F dealer t sched i) with
      ⟨v, hv, _⟩ | ⟨v, _, hv, _, _⟩ | ⟨_, _, h0⟩
  · have := hr3_le v; omega
  · have := hr3_le v; omega
  · exact h0

/-! ### 4. Message-Length Bound `k`, Claim T1-1, and Honest Communication Bound (§5.2) -/

/-- Truncate every bitstring message in a schedule to its `k`-bit prefix. -/
@[expose] def GradecastSchedule.truncate {P : Type*} (k : ℕ)
    (sched : GradecastSchedule P (List Bool)) : GradecastSchedule P (List Bool) where
  dealerInput := sched.dealerInput.map (List.take k)
  byzR1 i := (sched.byzR1 i).map (List.take k)
  byzR2 s i := (sched.byzR2 s i).map (List.take k)
  byzR3 s i := (sched.byzR3 s i).map (List.take k)

/-- Round-1 inbox under message bound `k`: receiver `i` truncates the incoming round-1 message from
`dealer` to its `k`-bit prefix ([FeldmanMicali1997], p. 888). -/
@[expose] def boundedRound1Inbox {P : Type*} [DecidableEq P] (k : ℕ) (F : Finset P) (dealer : P)
    (sched : GradecastSchedule P (List Bool)) (i : P) : Option (List Bool) :=
  (round1Inbox F dealer sched i).map (List.take k)

/-- Raw round-2 message sent by party `s` to `i` under message bound `k`: honest senders echo their
truncated round-1 inbox `boundedRound1Inbox k F dealer sched s`, while faulty senders `s ∈ F` may
inject arbitrary-length strings `sched.byzR2 s i`. -/
@[expose] def boundedRound2Sent {P : Type*} [DecidableEq P] (k : ℕ) (F : Finset P) (dealer : P)
    (sched : GradecastSchedule P (List Bool)) (s i : P) : Option (List Bool) :=
  if s ∈ F then sched.byzR2 s i else boundedRound1Inbox k F dealer sched s

/-- Round-2 inbox of receiver `i` under message bound `k`: receiver `i` truncates every incoming
round-2 message to its `k`-bit prefix. -/
@[expose] def boundedRound2Inbox {P : Type*} [DecidableEq P] (k : ℕ) (F : Finset P) (dealer : P)
    (sched : GradecastSchedule P (List Bool)) (i s : P) : Option (List Bool) :=
  (boundedRound2Sent k F dealer sched s i).map (List.take k)

/-- Round-3 vote computed by honest party `s` from its truncated round-2 inbox. -/
@[expose] def boundedRound3HonestVote {P : Type*} [Fintype P] [DecidableEq P] (k : ℕ)
    (F : Finset P) (dealer : P) (t : ℕ) (sched : GradecastSchedule P (List Bool)) (s : P) :
    Option (List Bool) :=
  (uniqueAboveOn (Finset.univ.filter fun j => (boundedRound2Inbox k F dealer sched s j).isSome)
    (Fintype.card P - t) (boundedRound2Inbox k F dealer sched s)).join

/-- Raw round-3 message sent by party `s` to `i` under message bound `k`: honest senders send
`boundedRound3HonestVote`, while faulty senders `s ∈ F` may inject arbitrary-length strings. -/
@[expose] def boundedRound3Sent {P : Type*} [Fintype P] [DecidableEq P] (k : ℕ) (F : Finset P)
    (dealer : P) (t : ℕ) (sched : GradecastSchedule P (List Bool)) (s i : P) : Option (List Bool) :=
  if s ∈ F then sched.byzR3 s i else boundedRound3HonestVote k F dealer t sched s

/-- Round-3 inbox of receiver `i` under message bound `k`: receiver `i` truncates every incoming
round-3 message to its `k`-bit prefix. -/
@[expose] def boundedRound3Inbox {P : Type*} [Fintype P] [DecidableEq P] (k : ℕ) (F : Finset P)
    (dealer : P) (t : ℕ) (sched : GradecastSchedule P (List Bool)) (i s : P) : Option (List Bool) :=
  (boundedRound3Sent k F dealer t sched s i).map (List.take k)

/-- Final Gradecast output `(val, grade)` of party `i` under message bound `k`. -/
@[expose] def boundedGradecastOutput {P : Type*} [Fintype P] [DecidableEq P] (k : ℕ) (F : Finset P)
    (dealer : P) (t : ℕ) (sched : GradecastSchedule P (List Bool)) (i : P) :
    GradecastOutput (List Bool) :=
  decideOutput t (boundedRound3Inbox k F dealer t sched i)

private theorem option_map_take_length_le {k : ℕ} {m : Option (List Bool)} {v : List Bool}
    (h : m.map (List.take k) = some v) : v.length ≤ k := by
  cases m with
  | none => simp at h
  | some bs =>
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact List.length_take_le k bs

private theorem option_map_take_id {k : ℕ} {m : Option (List Bool)}
    (hlen : ∀ v, m = some v → v.length ≤ k) :
    m.map (List.take k) = m := by
  cases m with
  | none => rfl
  | some bs =>
      simp only [Option.map_some, Option.some.injEq]
      exact List.take_of_length_le (hlen bs rfl)

private theorem boundedRound2Sent_length_le {P : Type*} [DecidableEq P] (k : ℕ) {F : Finset P}
    (dealer : P) (sched : GradecastSchedule P (List Bool)) {s : P} (hs : s ∉ F) (i : P)
    {v : List Bool} (hv : boundedRound2Sent k F dealer sched s i = some v) :
    v.length ≤ k := by
  simp only [boundedRound2Sent, hs, ↓reduceIte, boundedRound1Inbox] at hv
  exact option_map_take_length_le hv

private theorem mem_image_of_uniqueAboveOn_eq_some {P V : Type*} [DecidableEq V] {dom : Finset P}
    {k : ℕ} {f : P → V} {v : V} (h : uniqueAboveOn dom k f = some v) :
    ∃ p ∈ dom, f p = v := by
  have hv : v ∈ (dom.image f).filter (fun v => k ≤ (dom.filter (fun p => f p = v)).card) := by
    rw [Cslib.ForMathlib.Finset.uniqueElem?_eq_some_iff.mp h]
    exact Finset.mem_singleton_self v
  exact Finset.mem_image.mp (Finset.mem_filter.mp hv).1

private theorem boundedRound3HonestVote_length_le {P : Type*} [Fintype P] [DecidableEq P] (k : ℕ)
    (F : Finset P) (dealer : P) (t : ℕ) (sched : GradecastSchedule P (List Bool)) (s : P)
    {v : List Bool} (hv : boundedRound3HonestVote k F dealer t sched s = some v) :
    v.length ≤ k := by
  rw [boundedRound3HonestVote, Option.join_eq_some_iff] at hv
  obtain ⟨j, _, hj⟩ := mem_image_of_uniqueAboveOn_eq_some hv
  exact option_map_take_length_le hj

/-- Static-fault intermediate step toward Claim T1-1 ([Feldman and Micali][FeldmanMicali1997],
§5.2, p. 893; `#11037`): in any execution of message-bounded Gradecast with message bound `k`
where an honest dealer's input has bit-length at most `k`, no honest party `s ∉ F` sends a message
of bit-length greater than `k` in round 1, 2, or 3. -/
theorem claim_T1_1 {P : Type*} [Fintype P] [DecidableEq P] (k : ℕ) {F : Finset P} {dealer : P}
    (t : ℕ) (sched : GradecastSchedule P (List Bool))
    (hdealerLen : dealer ∉ F → ∀ v, sched.dealerInput = some v → v.length ≤ k)
    {s : P} (hs : s ∉ F) (i : P) :
    (s = dealer → ∀ v, round1Inbox F dealer sched i = some v → v.length ≤ k) ∧
    (∀ v, boundedRound2Sent k F dealer sched s i = some v → v.length ≤ k) ∧
    (∀ v, boundedRound3Sent k F dealer t sched s i = some v → v.length ≤ k) := by
  refine ⟨?_, fun _ hv => boundedRound2Sent_length_le k dealer sched hs i hv, fun v hv => ?_⟩
  · rintro rfl v hv
    simp only [round1Inbox, hs, ↓reduceIte] at hv
    exact hdealerLen hs v hv
  · simp only [boundedRound3Sent, hs, ↓reduceIte] at hv
    exact boundedRound3HonestVote_length_le k F dealer t sched s hv

/-- Total number of bits transmitted by honest parties (`∉ F`) across rounds 1, 2, and 3 of
message-bounded Gradecast. -/
@[expose] def boundedGradecastHonestBitsSent {P : Type*} [Fintype P] [DecidableEq P]
    (k : ℕ) (F : Finset P) (dealer : P) (t : ℕ)
    (sched : GradecastSchedule P (List Bool)) : ℕ :=
  (if dealer ∈ F then 0 else ∑ i : P, ((round1Inbox F dealer sched i).getD []).length) +
  ∑ s ∈ Finset.univ \ F, ∑ i : P, ((boundedRound2Sent k F dealer sched s i).getD []).length +
  ∑ s ∈ Finset.univ \ F, ∑ i : P, ((boundedRound3Sent k F dealer t sched s i).getD []).length

/-- Bounded-communication consequence of Claim T1-1: when an honest dealer's input has length at
most `k`, the total number of bits transmitted by all honest parties across rounds 1–3 is at most
`(2 * (univ \ F).card + if dealer ∈ F then 0 else 1) * Fintype.card P * k`. -/
theorem boundedGradecastHonestBitsSent_le {P : Type*} [Fintype P] [DecidableEq P]
    (k : ℕ) (F : Finset P) (dealer : P) (t : ℕ)
    (sched : GradecastSchedule P (List Bool))
    (hdealerLen : dealer ∉ F → ∀ v, sched.dealerInput = some v → v.length ≤ k) :
    boundedGradecastHonestBitsSent k F dealer t sched ≤
      (2 * (Finset.univ \ F).card + if dealer ∈ F then 0 else 1) * Fintype.card P * k := by
  have hgetD : ∀ {m : Option (List Bool)}, (∀ v, m = some v → v.length ≤ k) →
      (m.getD []).length ≤ k := by
    intro m hm
    cases m with
    | none => simp
    | some v => simpa using hm v rfl
  have hr1 : (if dealer ∈ F then 0 else ∑ i : P, ((round1Inbox F dealer sched i).getD []).length) ≤
      (if dealer ∈ F then 0 else 1) * Fintype.card P * k := by
    split_ifs with hd
    · simp
    · calc
        ∑ i : P, ((round1Inbox F dealer sched i).getD []).length
          ≤ ∑ _i : P, k := Finset.sum_le_sum fun i _ => hgetD fun v hv => by
            simp only [round1Inbox, hd, ↓reduceIte] at hv
            exact hdealerLen hd v hv
        _ = 1 * Fintype.card P * k := by simp
  have hr2 : ∑ s ∈ Finset.univ \ F, ∑ i : P,
        ((boundedRound2Sent k F dealer sched s i).getD []).length ≤
      (Finset.univ \ F).card * Fintype.card P * k := by
    calc
      ∑ s ∈ Finset.univ \ F, ∑ i : P, ((boundedRound2Sent k F dealer sched s i).getD []).length
        ≤ ∑ _s ∈ Finset.univ \ F, ∑ _i : P, k :=
          Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun i _ =>
            hgetD fun v hv =>
              boundedRound2Sent_length_le k dealer sched (Finset.mem_sdiff.mp hs).2 i hv
      _ = (Finset.univ \ F).card * Fintype.card P * k := by simp [Nat.mul_assoc]
  have hr3 : ∑ s ∈ Finset.univ \ F, ∑ i : P,
        ((boundedRound3Sent k F dealer t sched s i).getD []).length ≤
      (Finset.univ \ F).card * Fintype.card P * k := by
    calc
      ∑ s ∈ Finset.univ \ F, ∑ i : P, ((boundedRound3Sent k F dealer t sched s i).getD []).length
        ≤ ∑ _s ∈ Finset.univ \ F, ∑ _i : P, k :=
          Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun i _ =>
            hgetD fun v hv => by
              have hsF := (Finset.mem_sdiff.mp hs).2
              simp only [boundedRound3Sent, hsF, ↓reduceIte] at hv
              exact boundedRound3HonestVote_length_le k F dealer t sched s hv
      _ = (Finset.univ \ F).card * Fintype.card P * k := by simp [Nat.mul_assoc]
  unfold boundedGradecastHonestBitsSent
  calc
    (if dealer ∈ F then 0 else ∑ i : P, ((round1Inbox F dealer sched i).getD []).length) +
        ∑ s ∈ Finset.univ \ F, ∑ i : P, ((boundedRound2Sent k F dealer sched s i).getD []).length +
        ∑ s ∈ Finset.univ \ F, ∑ i : P,
          ((boundedRound3Sent k F dealer t sched s i).getD []).length
      ≤ (if dealer ∈ F then 0 else 1) * Fintype.card P * k +
        (Finset.univ \ F).card * Fintype.card P * k +
        (Finset.univ \ F).card * Fintype.card P * k := by omega
    _ = (2 * (Finset.univ \ F).card + if dealer ∈ F then 0 else 1) * Fintype.card P * k := by
      simp only [Nat.two_mul, Nat.add_mul]
      omega

private theorem boundedRound1Inbox_eq_truncate {P : Type*} [DecidableEq P] (k : ℕ) (F : Finset P)
    (dealer : P) (sched : GradecastSchedule P (List Bool)) (i : P) :
    boundedRound1Inbox k F dealer sched i = round1Inbox F dealer (sched.truncate k) i := by
  simp only [boundedRound1Inbox, round1Inbox, GradecastSchedule.truncate]
  split_ifs <;> rfl

private theorem boundedRound2Inbox_eq_truncate {P : Type*} [DecidableEq P] (k : ℕ) (F : Finset P)
    (dealer : P) (sched : GradecastSchedule P (List Bool)) (i s : P) :
    boundedRound2Inbox k F dealer sched i s = round2Inbox F dealer (sched.truncate k) i s := by
  simp only [boundedRound2Inbox, boundedRound2Sent, round2Inbox]
  split_ifs with hs
  · rfl
  · rw [option_map_take_id (m := boundedRound1Inbox k F dealer sched s)
        (fun _ hv => option_map_take_length_le hv),
      boundedRound1Inbox_eq_truncate]

private theorem boundedRound3HonestVote_eq_truncate {P : Type*} [Fintype P] [DecidableEq P] (k : ℕ)
    (F : Finset P) (dealer : P) (t : ℕ) (sched : GradecastSchedule P (List Bool)) (s : P) :
    boundedRound3HonestVote k F dealer t sched s =
      round3HonestVote F dealer t (sched.truncate k) s := by
  have h2 : boundedRound2Inbox k F dealer sched s = round2Inbox F dealer (sched.truncate k) s :=
    funext (boundedRound2Inbox_eq_truncate k F dealer sched s)
  simp only [boundedRound3HonestVote, round3HonestVote, h2]

private theorem boundedRound3Inbox_eq_truncate {P : Type*} [Fintype P] [DecidableEq P] (k : ℕ)
    (F : Finset P) (dealer : P) (t : ℕ) (sched : GradecastSchedule P (List Bool)) (i s : P) :
    boundedRound3Inbox k F dealer t sched i s = round3Inbox F dealer t (sched.truncate k) i s := by
  simp only [boundedRound3Inbox, boundedRound3Sent, round3Inbox]
  split_ifs with hs
  · rfl
  · rw [option_map_take_id (fun _ hv => boundedRound3HonestVote_length_le k F dealer t sched s hv),
      boundedRound3HonestVote_eq_truncate]

/-- Exact equivalence between per-round message-bounded Gradecast and `gradecastOutput` on the
`k`-bit truncated schedule `sched.truncate k` (using Claim T1-1 to show honest round-2 and round-3
messages survive truncation unchanged). -/
theorem boundedGradecastOutput_eq_gradecastOutput_truncate {P : Type*} [Fintype P] [DecidableEq P]
    (k : ℕ) (F : Finset P) (dealer : P) (t : ℕ) (sched : GradecastSchedule P (List Bool)) (i : P) :
    boundedGradecastOutput k F dealer t sched i =
      gradecastOutput F dealer t (sched.truncate k) i := by
  have h3 : boundedRound3Inbox k F dealer t sched i =
      round3Inbox F dealer t (sched.truncate k) i :=
    funext (boundedRound3Inbox_eq_truncate k F dealer t sched i)
  simp only [boundedGradecastOutput, gradecastOutput, h3]

/-- Message-bounded honest-dealer validity (Theorem 1, property 3 with message bound `k`,
[FeldmanMicali1997] §5.2, pp. 893–894; step toward `#11037`): when `3 * t < Fintype.card P`,
`F.card ≤ t`, `dealer ∉ F`, `sched.dealerInput = some v`, and `v.length ≤ k`, every party `i`
outputs `⟨v, 2⟩`. -/
theorem boundedGradecast_validity {P : Type*} [Fintype P] [DecidableEq P] (k : ℕ) {t : ℕ}
    (h3t : 3 * t < Fintype.card P) {F : Finset P} (hF : F.card ≤ t) {dealer : P}
    (hd : dealer ∉ F) (sched : GradecastSchedule P (List Bool)) {v : List Bool}
    (hinit : sched.dealerInput = some v) (hlen : v.length ≤ k) (i : P) :
    boundedGradecastOutput k F dealer t sched i = ⟨v, 2⟩ := by
  rw [boundedGradecastOutput_eq_gradecastOutput_truncate]
  refine validity h3t hF hd (sched.truncate k) ?_ i
  simp [GradecastSchedule.truncate, hinit, List.take_of_length_le hlen]

/-- Message-bounded positive-grade agreement (Theorem 1, property 1 with message bound `k`,
[FeldmanMicali1997] §5.2, pp. 893–894; step toward `#11037`): holds for arbitrary raw schedules
`sched` regardless of Byzantine message lengths. -/
theorem boundedGradecast_agreement_of_pos_grade {P : Type*} [Fintype P] [DecidableEq P] (k : ℕ)
    {t : ℕ} (h3t : 3 * t < Fintype.card P) {F : Finset P} (hF : F.card ≤ t) (dealer : P)
    (sched : GradecastSchedule P (List Bool)) {i j : P}
    (hi : 1 ≤ (boundedGradecastOutput k F dealer t sched i).grade.val)
    (hj : 1 ≤ (boundedGradecastOutput k F dealer t sched j).grade.val) :
    (boundedGradecastOutput k F dealer t sched i).val =
      (boundedGradecastOutput k F dealer t sched j).val := by
  simp only [boundedGradecastOutput_eq_gradecastOutput_truncate] at hi hj ⊢
  exact agreement_of_pos_grade h3t hF dealer (sched.truncate k) hi hj

/-- Message-bounded graded consistency (Theorem 1, property 2 with message bound `k`,
[FeldmanMicali1997] §5.2, pp. 893–894; step toward `#11037`): holds for arbitrary raw schedules
`sched` regardless of Byzantine message lengths. -/
theorem boundedGradecast_grade_gap_le_one {P : Type*} [Fintype P] [DecidableEq P] (k : ℕ) {t : ℕ}
    (h3t : 3 * t < Fintype.card P) {F : Finset P} (hF : F.card ≤ t) (dealer : P)
    (sched : GradecastSchedule P (List Bool)) (i j : P) :
    (boundedGradecastOutput k F dealer t sched i).grade.val ≤
      (boundedGradecastOutput k F dealer t sched j).grade.val + 1 := by
  simp only [boundedGradecastOutput_eq_gradecastOutput_truncate]
  exact grade_gap_le_one h3t hF dealer (sched.truncate k) i j

/-- Every party's message-bounded Gradecast output value has bit-length at most `k`. -/
theorem boundedGradecast_output_length_le {P : Type*} [Fintype P] [DecidableEq P] (k : ℕ)
    (F : Finset P) (dealer : P) (t : ℕ) (sched : GradecastSchedule P (List Bool)) (i : P) :
    (boundedGradecastOutput k F dealer t sched i).val.length ≤ k := by
  dsimp only [boundedGradecastOutput, decideOutput]
  cases hm₂ :
      (uniqueAboveOn
        (Finset.univ.filter fun j => (boundedRound3Inbox k F dealer t sched i j).isSome)
        (Fintype.card P - t) (boundedRound3Inbox k F dealer t sched i)).join with
  | some v =>
      rw [Option.join_eq_some_iff] at hm₂
      obtain ⟨j, _, hj⟩ := mem_image_of_uniqueAboveOn_eq_some hm₂
      exact option_map_take_length_le hj
  | none =>
      cases hm₁ :
          (uniqueAboveOn
            (Finset.univ.filter fun j => (boundedRound3Inbox k F dealer t sched i j).isSome)
            (t + 1) (boundedRound3Inbox k F dealer t sched i)).join with
      | some v =>
          rw [Option.join_eq_some_iff] at hm₁
          obtain ⟨j, _, hj⟩ := mem_image_of_uniqueAboveOn_eq_some hm₁
          exact option_map_take_length_le hj
      | none => exact Nat.zero_le k

end Cslib.Distributed.Byzantine.Gradecast
