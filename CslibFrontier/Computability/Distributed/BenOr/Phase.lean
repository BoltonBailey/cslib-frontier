/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Tactic.FinsetCard

/-!
# Quorum-phase model and single-phase transitions for Ben-Or's binary consensus

This module defines the quorum-phase state (`ProcState`), valid `n - t` Stage-1/Stage-2 phase
schedules (`PhaseSchedule`, `PhaseSchedule.Valid`), threshold and Stage-1/Stage-2 transition rules
(`majorityThreshold`, `stage1Proposal`, `stage2Update`, `phaseStep`, `run`, `adaptiveRun`), and the
single-phase alignment, unanimity, and lock-in properties (`stage1Proposal_unique`,
`phaseStep_lucky_coin`, `phaseStep_of_est_eq`, `IsUnanimous.phaseStep`, `phaseStep_lock_in`) after
[BenOr1983], §3, Protocol A (printed p. 28).

## Main definitions

* `Cslib.Distributed.BenOr.ProcState`, `Cslib.Distributed.BenOr.initState`: per-process estimate and
  write-once decision register.
* `Cslib.Distributed.BenOr.PhaseSchedule`, `Cslib.Distributed.BenOr.PhaseSchedule.Valid`:
  per-recipient Stage-1 and Stage-2 phase quorums of size at least `|P| - t`.
* `Cslib.Distributed.BenOr.majorityThreshold`, `Cslib.Distributed.BenOr.reportCount`,
  `Cslib.Distributed.BenOr.stage1Proposal`, `Cslib.Distributed.BenOr.proposalCount`,
  `Cslib.Distributed.BenOr.stage2Update`: Stage-1 and Stage-2 protocol transitions.
* `Cslib.Distributed.BenOr.phaseStep`, `Cslib.Distributed.BenOr.run`,
  `Cslib.Distributed.BenOr.adaptiveRun`, `Cslib.Distributed.BenOr.IsUnanimous`,
  `Cslib.Distributed.BenOr.AllDecided`: fixed and adaptive phase executions and state predicates.

## Main results

* `Cslib.Distributed.BenOr.adaptiveRun_eq_run`: adaptive vs fixed quorum-schedule trace equivalence.
* `Cslib.Distributed.BenOr.stage1Proposal_unique`: at most one value `b` is proposed in Stage 1.
* `Cslib.Distributed.BenOr.phaseStep_lucky_coin`, `Cslib.Distributed.BenOr.phaseStep_of_est_eq`,
  `Cslib.Distributed.BenOr.IsUnanimous.phaseStep`, `Cslib.Distributed.BenOr.phaseStep_lock_in`:
  single-phase coin alignment, unanimous preservation, and lock-in.

## References

* [M. Ben-Or, *Another advantage of free choice: completely asynchronous agreement
  protocols*][BenOr1983]
-/

public section

namespace Cslib.Distributed.BenOr

/-! ### Process states and asynchronous phase schedules -/

/-- Local state of a process at a phase boundary in Ben-Or's binary consensus protocol. -/
@[ext]
structure ProcState where
  /-- Current binary estimate carried into the next phase. -/
  est : Bool
  /-- Write-once decision register (`some b` once decided, `none` otherwise). -/
  decided : Option Bool
  deriving @[expose] DecidableEq

/-- Initial process states for input assignment `inp : P → Bool`. -/
@[expose] def initState {P : Type*} (inp : P → Bool) (p : P) : ProcState :=
  ⟨inp p, none⟩

/-- Initial estimate of process `p` equals its input `inp p`. -/
@[simp]
theorem initState_est {P : Type*} (inp : P → Bool) (p : P) :
    (initState inp p).est = inp p := rfl

/-- Initial decision register of process `p` is `none`. -/
@[simp]
theorem initState_decided {P : Type*} (inp : P → Bool) (p : P) :
    (initState inp p).decided = none := rfl

/-- Per-recipient quorum schedule for one two-stage phase of Ben-Or's protocol.
In Stage 1, process `p` receives reports from `q1 p`; in Stage 2, `p` receives proposals from
`q2 p`. Allowing distinct sender sets per recipient captures recipient-varying quorum delivery
within a phase boundary. -/
@[ext]
structure PhaseSchedule (P : Type*) where
  /-- Senders whose Stage-1 (`report`) messages arrive at process `p` before `p` advances. -/
  q1 : P → Finset P
  /-- Senders whose Stage-2 (`propose`) messages arrive at process `p` before `p` advances. -/
  q2 : P → Finset P

/-- A phase schedule is valid for fault bound `t` if `t < |P|` (ruling out `Nat.sub` truncation
and empty quorums) and every process receives Stage-1 and Stage-2 messages from at least `|P| - t`
distinct senders (written subtraction-free as `|P| ≤ (q p).card + t`). -/
structure PhaseSchedule.Valid {P : Type*} [Fintype P] (sched : PhaseSchedule P) (t : ℕ) :
    Prop where
  /-- Fault bound stays strictly below the process count so quorums are nonempty. -/
  t_lt_card : t < Fintype.card P
  /-- Stage-1 quorum size bound (`|P| - t ≤ (sched.q1 p).card`, subtraction-free). -/
  card_q1 : ∀ p, Fintype.card P ≤ (sched.q1 p).card + t
  /-- Stage-2 quorum size bound (`|P| - t ≤ (sched.q2 p).card`, subtraction-free). -/
  card_q2 : ∀ p, Fintype.card P ≤ (sched.q2 p).card + t

/-- Every Stage-1 quorum in a valid `PhaseSchedule` is nonempty. -/
theorem PhaseSchedule.Valid.q1_nonempty {P : Type*} [Fintype P] {sched : PhaseSchedule P} {t : ℕ}
    (h : sched.Valid t) (p : P) : (sched.q1 p).Nonempty :=
  Finset.card_pos.mp (by have := h.t_lt_card; have := h.card_q1 p; omega)

/-- Every Stage-2 quorum in a valid `PhaseSchedule` is nonempty. -/
theorem PhaseSchedule.Valid.q2_nonempty {P : Type*} [Fintype P] {sched : PhaseSchedule P} {t : ℕ}
    (h : sched.Valid t) (p : P) : (sched.q2 p).Nonempty :=
  Finset.card_pos.mp (by have := h.t_lt_card; have := h.card_q2 p; omega)

/-- A schedule valid for fault threshold `t` is valid for any larger threshold `t' ≥ t` still
satisfying `t' < |P|`. -/
theorem PhaseSchedule.Valid.mono {P : Type*} [Fintype P] {sched : PhaseSchedule P} {t t' : ℕ}
    (h : sched.Valid t) (ht : t ≤ t') (ht' : t' < Fintype.card P) : sched.Valid t' where
  t_lt_card := ht'
  card_q1 p := (h.card_q1 p).trans (Nat.add_le_add_left ht _)
  card_q2 p := (h.card_q2 p).trans (Nat.add_le_add_left ht _)

/-- Static quorum schedule in which every process hears from all non-faulty processes `univ \ F`. -/
@[expose] def PhaseSchedule.honestQuorum {P : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) : PhaseSchedule P where
  q1 _ := Finset.univ \ F
  q2 _ := Finset.univ \ F

/-- Whenever at most `t` processes are faulty and `t < |P|`, `honestQuorum F` is a valid `n - t`
schedule. -/
theorem PhaseSchedule.valid_honestQuorum {P : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {t : ℕ} (ht : t < Fintype.card P) (hF : F.card ≤ t) :
    (PhaseSchedule.honestQuorum F).Valid t := by
  have hcard : Fintype.card P ≤ (Finset.univ \ F).card + t := by finset_card
  exact ⟨ht, fun _ => hcard, fun _ => hcard⟩

/-! ### Threshold arithmetic -/

/-- Strict majority threshold `⌊n / 2⌋ + 1`. -/
@[expose] def majorityThreshold (n : ℕ) : ℕ := n / 2 + 1

/-! ### Stage 1 (`report`) and proposal uniqueness -/

/-- Number of senders in `S` whose current estimate equals `b`. -/
@[expose] def reportCount {P : Type*} (st : P → ProcState) (S : Finset P) (b : Bool) : ℕ :=
  (S.filter fun j => (st j).est = b).card

/-- Stage-1 proposal computed from received reports in `S`: propose `some b` if at least
`majorityThreshold |P|` senders in `S` reported `b`, and `none` otherwise. -/
@[expose] def stage1Proposal {P : Type*} [Fintype P] (st : P → ProcState)
    (S : Finset P) : Option Bool :=
  if majorityThreshold (Fintype.card P) ≤ reportCount st S true then some true
  else if majorityThreshold (Fintype.card P) ≤ reportCount st S false then some false
  else none

/-- Symmetric characterization of when `stage1Proposal` emits `some b`. -/
@[simp]
theorem stage1Proposal_eq_some_iff {P : Type*} [Fintype P] (st : P → ProcState)
    (S : Finset P) (b : Bool) :
    stage1Proposal st S = some b ↔
      majorityThreshold (Fintype.card P) ≤ reportCount st S b := by
  cases b <;> dsimp only [stage1Proposal] <;> split_ifs with ht hf
  · exact ⟨(fun h => nomatch h), fun _ => by finset_card [reportCount, majorityThreshold]⟩
  all_goals simp [*]

/-- Symmetric characterization of when `stage1Proposal` emits `none`. -/
theorem stage1Proposal_eq_none_iff {P : Type*} [Fintype P] (st : P → ProcState)
    (S : Finset P) :
    stage1Proposal st S = none ↔
      ∀ b : Bool, reportCount st S b < majorityThreshold (Fintype.card P) := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, stage1Proposal_eq_some_iff, not_le]

/-- **Stage-1 proposal uniqueness:** across the entire network, no two Stage-1 quorums `S₁` and
`S₂` can produce conflicting `some` proposals from the same state `st`, because two strict
majorities cannot be disjoint in `P`. -/
theorem stage1Proposal_unique {P : Type*} [Fintype P] (st : P → ProcState)
    (S₁ S₂ : Finset P) {b₁ b₂ : Bool}
    (h₁ : stage1Proposal st S₁ = some b₁) (h₂ : stage1Proposal st S₂ = some b₂) :
    b₁ = b₂ := by
  finset_card [stage1Proposal_eq_some_iff, reportCount, majorityThreshold]

private lemma stage1Proposal_of_forall_est {P : Type*} [Fintype P] {st : P → ProcState}
    {S : Finset P} {t : ℕ} {b : Bool} (ht : 2 * t < Fintype.card P)
    (hS : Fintype.card P ≤ S.card + t) (hest : ∀ j ∈ S, (st j).est = b) :
    stage1Proposal st S = some b := by
  rw [stage1Proposal_eq_some_iff, reportCount, Finset.filter_true_of_mem hest]
  simp only [majorityThreshold]
  omega

/-! ### Stage 2 (`propose`) and phase execution -/

/-- Number of senders in `S` whose Stage-2 proposal equals `some b`. -/
@[expose] def proposalCount {P : Type*} (prop : P → Option Bool) (S : Finset P) (b : Bool) : ℕ :=
  (S.filter fun j => prop j = some b).card

private lemma proposalCount_pos_iff {P : Type*} (prop : P → Option Bool) (S : Finset P)
    (b : Bool) : 1 ≤ proposalCount prop S b ↔ ∃ j ∈ S, prop j = some b :=
  Finset.card_pos.trans Finset.filter_nonempty_iff

/-- Stage-2 local state transition for a process in state `cur` receiving Stage-2 proposals from
senders `S` with coin bit `coin` under fault threshold `t`. -/
@[expose] def stage2Update {P : Type*} (t : ℕ) (prop : P → Option Bool)
    (S : Finset P) (coin : Bool) (cur : ProcState) : ProcState where
  est :=
    if 1 ≤ proposalCount prop S true then true
    else if 1 ≤ proposalCount prop S false then false
    else coin
  decided :=
    match cur.decided with
    | some d => some d
    | none =>
      if t + 1 ≤ proposalCount prop S true then some true
      else if t + 1 ≤ proposalCount prop S false then some false
      else none

private lemma stage2Update_est_of_unique {P : Type*} {t : ℕ} {prop : P → Option Bool}
    (huniq : ∀ j₁ j₂ b₁ b₂, prop j₁ = some b₁ → prop j₂ = some b₂ → b₁ = b₂)
    {S : Finset P} {coin : Bool} {cur : ProcState} {b : Bool}
    (hex : ∃ j ∈ S, prop j = some b) :
    (stage2Update t prop S coin cur).est = b := by
  obtain ⟨j, hjS, hjb⟩ := hex
  have hpos : 1 ≤ proposalCount prop S b := (proposalCount_pos_iff prop S b).mpr ⟨j, hjS, hjb⟩
  cases b
  · have hno : ¬ 1 ≤ proposalCount prop S true := fun h => by
      obtain ⟨j', _, hj't⟩ := (proposalCount_pos_iff prop S true).mp h
      cases huniq j j' false true hjb hj't
    simp only [stage2Update, hno, ↓reduceIte, hpos]
  · simp only [stage2Update, hpos, ↓reduceIte]

private lemma stage2Update_est_of_all_none {P : Type*} {t : ℕ} {prop : P → Option Bool}
    {S : Finset P} {coin : Bool} {cur : ProcState}
    (hnone : ∀ j ∈ S, prop j = none) :
    (stage2Update t prop S coin cur).est = coin := by
  have hno (b : Bool) : ¬ 1 ≤ proposalCount prop S b := fun h => by
    obtain ⟨j, hj, hjb⟩ := (proposalCount_pos_iff prop S b).mp h
    exact Option.some_ne_none b (hjb.symm.trans (hnone j hj))
  simp only [stage2Update, hno true, hno false, ↓reduceIte]

private lemma stage2Update_decided_eq_some_iff_of_none {P : Type*} {t : ℕ} {prop : P → Option Bool}
    (huniq : ∀ j₁ j₂ b₁ b₂, prop j₁ = some b₁ → prop j₂ = some b₂ → b₁ = b₂)
    {S : Finset P} {coin : Bool} {cur : ProcState} (hd : cur.decided = none) (b : Bool) :
    (stage2Update t prop S coin cur).decided = some b ↔
      t + 1 ≤ proposalCount prop S b := by
  have not_both : ¬ (t + 1 ≤ proposalCount prop S true ∧ t + 1 ≤ proposalCount prop S false) := by
    rintro ⟨ht, hf⟩
    obtain ⟨j₁, _, hj₁⟩ := (proposalCount_pos_iff prop S true).mp (by omega)
    obtain ⟨j₂, _, hj₂⟩ := (proposalCount_pos_iff prop S false).mp (by omega)
    cases huniq j₁ j₂ true false hj₁ hj₂
  dsimp only [stage2Update]
  rw [hd]
  cases b <;> split_ifs with ht hf
  · exact ⟨(fun h => nomatch h), fun hf' => (not_both ⟨ht, hf'⟩).elim⟩
  all_goals simp [*]

/-- Execute one two-stage phase of Ben-Or's protocol on global state `st` under quorum-phase
schedule `sched` and coin assignment `coins`. -/
@[expose] def phaseStep {P : Type*} [Fintype P] (t : ℕ) (sched : PhaseSchedule P)
    (coins : P → Bool) (st : P → ProcState) (p : P) : ProcState :=
  stage2Update t (fun j => stage1Proposal st (sched.q1 j)) (sched.q2 p) (coins p) (st p)

/-- Execute `r` phases of Ben-Or's protocol from initial inputs `inp` under schedule sequence
`sched` and coin sequence `coins`. -/
@[expose] def run {P : Type*} [Fintype P] (t : ℕ) (sched : ℕ → PhaseSchedule P)
    (coins : ℕ → P → Bool) (inp : P → Bool) : ℕ → P → ProcState
  | 0 => initState inp
  | r + 1 => phaseStep t (sched r) (coins r) (run t sched coins inp r)

/-- Execute `r` phases against an adaptive state-based scheduler `strat` that inspects the global
state at the start of each phase before choosing that phase's quorums. -/
@[expose] def adaptiveRun {P : Type*} [Fintype P] (t : ℕ)
    (strat : ℕ → (P → ProcState) → PhaseSchedule P)
    (coins : ℕ → P → Bool) (inp : P → Bool) : ℕ → P → ProcState
  | 0 => initState inp
  | r + 1 =>
    let st := adaptiveRun t strat coins inp r
    phaseStep t (strat r st) (coins r) st

/-- An adaptive scheduler produces the same trace as the fixed schedule sequence of quorums it
chooses along the run. -/
theorem adaptiveRun_eq_run {P : Type*} [Fintype P] (t : ℕ)
    (strat : ℕ → (P → ProcState) → PhaseSchedule P)
    (coins : ℕ → P → Bool) (inp : P → Bool) :
    ∀ r, adaptiveRun t strat coins inp r =
      run t (fun k => strat k (adaptiveRun t strat coins inp k)) coins inp r
  | 0 => rfl
  | r + 1 => congrArg (phaseStep t _ (coins r)) (adaptiveRun_eq_run t strat coins inp r)

/-- Every process currently carries the same binary estimate. -/
@[expose] def IsUnanimous {P : Type*} (st : P → ProcState) : Prop :=
  ∃ b : Bool, ∀ p : P, (st p).est = b

/-- Every process has decided, and all decided values coincide. -/
@[expose] def AllDecided {P : Type*} (st : P → ProcState) : Prop :=
  ∃ b : Bool, ∀ p : P, (st p).decided = some b

/-! ### Lucky coin, unanimous progress, and lock-in -/

/-- **Lucky-coin alignment:** for any state `st` and schedule `sched` (even without quorum size
bounds), there exists a bit `b : Bool` such that if every process's coin in this phase equals `b`,
every process ends the phase with estimate `b`. -/
theorem phaseStep_lucky_coin {P : Type*} [Fintype P] (t : ℕ) (sched : PhaseSchedule P)
    (st : P → ProcState) :
    ∃ b : Bool, ∀ p : P, (phaseStep t sched (fun _ => b) st p).est = b := by
  let prop : P → Option Bool := fun j => stage1Proposal st (sched.q1 j)
  have huniq : ∀ j₁ j₂ b₁ b₂, prop j₁ = some b₁ → prop j₂ = some b₂ → b₁ = b₂ :=
    fun j₁ j₂ _ _ => stage1Proposal_unique st (sched.q1 j₁) (sched.q1 j₂)
  by_cases hex : ∃ j b, prop j = some b
  · obtain ⟨j₀, b, hjb⟩ := hex
    refine ⟨b, fun p => ?_⟩
    by_cases hp : ∃ j ∈ sched.q2 p, ∃ b', prop j = some b'
    · obtain ⟨j, hjS, b', hjb'⟩ := hp
      exact huniq j j₀ b' b hjb' hjb ▸ stage2Update_est_of_unique huniq ⟨j, hjS, hjb'⟩
    · exact stage2Update_est_of_all_none fun j hj =>
        Option.eq_none_iff_forall_ne_some.mpr fun b' hb' => hp ⟨j, hj, b', hb'⟩
  · exact ⟨false, fun p => stage2Update_est_of_all_none fun j _ =>
      Option.eq_none_iff_forall_ne_some.mpr fun b' hb' => hex ⟨j, b', hb'⟩⟩

/-- From any state where all processes hold estimate `b`, one valid phase preserves estimate `b` on
every process and sets every undecided process's decision register to `some b`, independent of
`coins`. -/
theorem phaseStep_of_est_eq {P : Type*} [Fintype P] {t : ℕ} {sched : PhaseSchedule P}
    (ht : 2 * t < Fintype.card P) (hv : sched.Valid t) (coins : P → Bool)
    {st : P → ProcState} {b : Bool} (hest : ∀ p, (st p).est = b) (p : P) :
    (phaseStep t sched coins st p).est = b ∧
      ((st p).decided = none → (phaseStep t sched coins st p).decided = some b) := by
  let prop : P → Option Bool := fun j => stage1Proposal st (sched.q1 j)
  have hprop (j : P) : prop j = some b :=
    stage1Proposal_of_forall_est ht (hv.card_q1 j) fun k _ => hest k
  have huniq : ∀ j₁ j₂ b₁ b₂, prop j₁ = some b₁ → prop j₂ = some b₂ → b₁ = b₂ :=
    fun j₁ j₂ _ _ h₁ h₂ => Option.some.inj ((hprop j₁ ▸ h₁).symm.trans (hprop j₂ ▸ h₂))
  have hge : t + 1 ≤ proposalCount prop (sched.q2 p) b := by
    have hq2 := hv.card_q2 p
    simp only [proposalCount, hprop, Finset.filter_true]
    omega
  exact ⟨stage2Update_est_of_unique huniq
      ((proposalCount_pos_iff prop (sched.q2 p) b).mp (by omega)),
    fun hd => (stage2Update_decided_eq_some_iff_of_none huniq hd b).mpr hge⟩

/-- `IsUnanimous` is preserved across any valid phase under arbitrary coins. -/
theorem IsUnanimous.phaseStep {P : Type*} [Fintype P] {t : ℕ} {sched : PhaseSchedule P}
    {st : P → ProcState} (hu : IsUnanimous st) (ht : 2 * t < Fintype.card P)
    (hv : sched.Valid t) (coins : P → Bool) :
    IsUnanimous (BenOr.phaseStep t sched coins st) :=
  hu.imp fun _ hb p => (phaseStep_of_est_eq ht hv coins hb p).1

/-- **Single-phase lock-in:** if process `p` newly decides `b` in Stage 2 of a valid phase, then
**every** process `q` adopts next estimate `b` in that phase, regardless of `coins`. -/
theorem phaseStep_lock_in {P : Type*} [Fintype P] {t : ℕ} {sched : PhaseSchedule P}
    (hv : sched.Valid t) {coins : P → Bool}
    {st : P → ProcState} {p : P} {b : Bool}
    (hnone : (st p).decided = none)
    (hdec : (phaseStep t sched coins st p).decided = some b) (q : P) :
    (phaseStep t sched coins st q).est = b := by
  classical
  let prop : P → Option Bool := fun j => stage1Proposal st (sched.q1 j)
  have huniq : ∀ j₁ j₂ b₁ b₂, prop j₁ = some b₁ → prop j₂ = some b₂ → b₁ = b₂ :=
    fun j₁ j₂ _ _ h₁ h₂ => stage1Proposal_unique st (sched.q1 j₁) (sched.q1 j₂) h₁ h₂
  have hcnt : t + 1 ≤ proposalCount prop (sched.q2 p) b :=
    (stage2Update_decided_eq_some_iff_of_none huniq hnone b).mp hdec
  obtain ⟨j, hj⟩ : ∃ j, j ∈ ((sched.q2 p).filter fun j => prop j = some b) ∩ sched.q2 q := by
    finset_card [proposalCount, hv.card_q2 q]
  rw [Finset.mem_inter, Finset.mem_filter] at hj
  exact stage2Update_est_of_unique huniq ⟨j, hj.2, hj.1.2⟩

end Cslib.Distributed.BenOr
