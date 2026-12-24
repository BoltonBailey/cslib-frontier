/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.BenOr.Phase
import CslibFrontier.Tactic.FinsetCard

/-!
# Quorum-phase model and deterministic safety for Ben-Or's binary consensus

Fischer, Lynch, and Paterson (`Cslib.FLP.Consensus.ge_one_not_exists`) proved that no deterministic
asynchronous consensus protocol can tolerate even a single crash fault on two or more processes.
Ben-Or ([BenOr1983], §3, Protocol A, printed p. 28) introduced a two-stage binary consensus
protocol for `2 * t < Fintype.card P` using quorums of size `n - t` (`n = Fintype.card P`) and a
Stage-2 coin flip when no concrete proposal arrives.

This module formalizes **quorum-phase deterministic safety** after [BenOr1983], §3, Protocol A
(printed p. 28; compare Theorem 1(ii)–(iii) on printed p. 29): it defines the two-stage phase
transition over per-recipient `n - t` quorums (`PhaseSchedule.Valid`), connects quorum-phase runs to
phased dynamic mid-stage crashes (`CrashSchedule.Valid`, `crashRun`), proves that deterministic
safety (Stage-1 proposal uniqueness, 1-phase unanimous validity without coin use, single-phase
estimate lock-in, cross-phase uniform agreement, and input integrity) holds unconditionally for
**every** coin sequence, and exhibits an explicit non-terminating execution on `Fin 3, t = 1` for
every static deterministic coin fallback.

**Model scope (#7120):** `PhaseSchedule` and `CrashSchedule` group execution by synchronous phase
boundaries over `n - t` Stage-1/Stage-2 sender sets, rather than modeling the primitive
message-buffer and arbitrary cross-round step-interleaving scheduler of [BenOr1983], §2 (printed
pp. 27–28). Companion module `CslibFrontier.Computability.Distributed.BenOr.Liveness` proves a
**pre-coin phase-scheduler termination step** (`probRun`) toward Theorem 1(i) of [BenOr1983] (and
for a separate common-coin variant), while termination against full §2 asynchronous schedulers
remains open in #7120.

## Quorum-phase abstraction and non-halting write-once decisions

In [BenOr1983], §3, Protocol A (printed p. 28), messages carry their round number `r` and stage tag
(`(1, r, x_P)` in step 1; `(2, r, v, D)` or `(2, r, ?)` in step 2), and each process waits for
`n - t` messages of the matching `(stage, r)` tag before advancing. Here a single phase is modeled
by a per-recipient quorum pair `PhaseSchedule P` (`q1`, `q2 : P → Finset P`) satisfying
`PhaseSchedule.Valid t` (`t < n`, `n ≤ (q1 p).card + t`, and `n ≤ (q2 p).card + t`).

Each process maintains `ProcState` (`est : Bool`, write-once `decided : Option Bool`, matching §2
printed p. 27) and continues executing subsequent phases after deciding (`step 4` of Protocol A,
printed p. 28) so slower processes still collect `n - t` messages. `CrashSchedule` and
`crashRun_eq_run` verify that phased mid-stage crashes—where processes in `crashed1 r ⊆ crashed2 r`
stop sending and freeze their local states—coincide on all surviving processes with `run` on a
valid `PhaseSchedule`, giving uniform agreement even across processes that crash immediately after
deciding (`crashRun_agreement`).

In each phase `r` on state `st : P → ProcState` with `n = Fintype.card P` (matching steps 1–3 of
Protocol A, [BenOr1983], §3, printed p. 28, with `0`-indexed `r : ℕ`):

1. **Stage 1 (`stage1Proposal`, Protocol A steps 1–2):** process `j` collects reports from `q1 j`.
   If strictly more than `n / 2` (`majorityThreshold n = n / 2 + 1`) senders in `q1 j` reported
   `b`, `j` proposes `some b` (`(2, r, b, D)`); otherwise `j` proposes `none` (`(2, r, ?)`).
2. **Stage 2 (`stage2Update`, Protocol A step 3):** process `p` collects Stage-2 proposals from
   `q2 p`.
   - **Adopt (step 3(a)):** if at least `1` sender in `q2 p` proposed `some b`, set next estimate
     `est := b`; otherwise (step 3(c): all proposals in `q2 p` are `none`) set `est := coins r p`.
   - **Decide (step 3(b)):** if `decided = none` and strictly more than `t` (`t + 1`) senders in
     `q2 p` proposed `some b`, set `decided := some b`.

## Main definitions (core phase types re-exported from `BenOr.Phase`)

* `Cslib.Distributed.BenOr.ProcState`: per-process estimate and write-once decision register.
* `Cslib.Distributed.BenOr.PhaseSchedule`, `Cslib.Distributed.BenOr.PhaseSchedule.Valid`:
  per-recipient Stage-1 and Stage-2 phase quorums of size at least `|P| - t`.
* `Cslib.Distributed.BenOr.majorityThreshold`: strict majority threshold `n / 2 + 1`.
* `Cslib.Distributed.BenOr.reportCount`, `Cslib.Distributed.BenOr.stage1Proposal`: Stage-1 report
  tally and proposal rule.
* `Cslib.Distributed.BenOr.proposalCount`, `Cslib.Distributed.BenOr.stage2Update`: Stage-2 proposal
  tally and local state update.
* `Cslib.Distributed.BenOr.initState`, `Cslib.Distributed.BenOr.phaseStep`,
  `Cslib.Distributed.BenOr.run`, `Cslib.Distributed.BenOr.adaptiveRun`: phase execution against
  fixed and adaptive state-based schedules.
* `Cslib.Distributed.BenOr.IsUnanimous`, `Cslib.Distributed.BenOr.AllDecided`,
  `Cslib.Distributed.BenOr.EstimateLocked`: unanimous-estimate, global-decision, and
  decision-locks-estimate predicates.
* `Cslib.Distributed.BenOr.CrashSchedule`, `Cslib.Distributed.BenOr.crashRun`: dynamic mid-stage
  crash executions with frozen post-crash states.

## Main results

* `Cslib.Distributed.BenOr.adaptiveRun_eq_run`: an adaptive state-based scheduler produces the same
  trace as the fixed sequence of quorums it selects along the run.
* `Cslib.Distributed.BenOr.stage1Proposal_unique`: at most one value `b` is proposed as `some b` in
  Stage 1 across the entire network, for any quorums.
* `Cslib.Distributed.BenOr.phaseStep_lucky_coin`: for any state and Stage-1/Stage-2 quorums, there
  exists a bit `b` such that coin assignment `fun _ => b` aligns every process's next estimate to
  `b`.
* `Cslib.Distributed.BenOr.phaseStep_lock_in`: under `sched.Valid t`, if any process newly decides
  `b` in Stage 2, every process sets its next estimate to `b` regardless of the coins.
* `Cslib.Distributed.BenOr.run_validity`: unanimous input `b` causes every process to decide `b` at
  the end of phase `0`, without reading any coin.
* `Cslib.Distributed.BenOr.run_decide_next_phase`: once any process has decided `b` by phase `r`,
  every process has decided `b` by phase `r + 1`.
* `Cslib.Distributed.BenOr.run_agreement`: no two processes ever decide conflicting values, in the
  same phase or across different phases.
* `Cslib.Distributed.BenOr.run_exists_inp_eq_of_decided`: any value decided in any phase was the
  initial input of at least one process.
* `Cslib.Distributed.BenOr.crashRun_eq_run`, `Cslib.Distributed.BenOr.crashRun_agreement`:
  simulation of dynamic mid-stage crash executions and uniform agreement across crashed and
  surviving processes.
* `Cslib.Distributed.BenOr.exists_nonterminating_of_fixed_coin`: on `Fin 3, t = 1`, every static
  deterministic coin fallback `Fin 3 → Bool` admits an input and a valid crash-free schedule under
  which no process ever decides.

## References

* [M. Ben-Or, *Another advantage of free choice: completely asynchronous agreement
  protocols*][BenOr1983]
-/

public section

namespace Cslib.Distributed.BenOr

/-! ### Decision monotonicity, lock-in invariant, and deterministic safety -/

private lemma phaseStep_decided_stable {P : Type*} [Fintype P] {t : ℕ} {sched : PhaseSchedule P}
    {coins : P → Bool} {st : P → ProcState} {p : P} {b : Bool}
    (hd : (st p).decided = some b) :
    (phaseStep t sched coins st p).decided = some b := by
  simp only [phaseStep, stage2Update, hd]

private lemma run_decided_stable_add {P : Type*} [Fintype P] {t : ℕ} {sched : ℕ → PhaseSchedule P}
    {coins : ℕ → P → Bool} {inp : P → Bool} {r₁ : ℕ} {p : P} {b : Bool}
    (hd : (run t sched coins inp r₁ p).decided = some b) :
    ∀ d : ℕ, (run t sched coins inp (r₁ + d) p).decided = some b
  | 0 => hd
  | d + 1 => phaseStep_decided_stable (run_decided_stable_add hd d)

/-- Write-once monotonicity of `decided` across any number of phases. -/
theorem run_decided_stable {P : Type*} [Fintype P] {t : ℕ} {sched : ℕ → PhaseSchedule P}
    {coins : ℕ → P → Bool} {inp : P → Bool} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {p : P} {b : Bool}
    (hd : (run t sched coins inp r₁ p).decided = some b) :
    (run t sched coins inp r₂ p).decided = some b :=
  match r₂, Nat.exists_eq_add_of_le hr with | _, ⟨d, rfl⟩ => run_decided_stable_add hd d

/-- Lock invariant: whenever any process has decided `b`, every process carries estimate `b`.
Preserved across all valid phases once `2 * t < |P|`. -/
@[expose] def EstimateLocked {P : Type*} (st : P → ProcState) : Prop :=
  ∀ p b, (st p).decided = some b → ∀ q, (st q).est = b

/-- `EstimateLocked` holds vacuously in the initial state before any process has decided. -/
theorem estimateLocked_initState {P : Type*} (inp : P → Bool) :
    EstimateLocked (initState inp) := by
  intro p b hd; cases hd

/-- `EstimateLocked` is preserved across any valid phase when `2 * t < |P|`. -/
theorem EstimateLocked.phaseStep {P : Type*} [Fintype P] {t : ℕ} {sched : PhaseSchedule P}
    {st : P → ProcState} (hinv : EstimateLocked st)
    (ht : 2 * t < Fintype.card P) (hv : sched.Valid t) (coins : P → Bool) :
    EstimateLocked (BenOr.phaseStep t sched coins st) := by
  intro p b hd q
  cases hcur : (st p).decided with
  | none => exact phaseStep_lock_in hv hcur hd q
  | some d =>
    cases Option.some.inj ((phaseStep_decided_stable hcur).symm.trans hd)
    exact (phaseStep_of_est_eq ht hv coins (hinv p b hcur) q).1

private lemma estimateLocked_run {P : Type*} [Fintype P] {t : ℕ} {sched : ℕ → PhaseSchedule P}
    (ht : 2 * t < Fintype.card P) (coins : ℕ → P → Bool) (inp : P → Bool) :
    ∀ r, (∀ k < r, (sched k).Valid t) → EstimateLocked (run t sched coins inp r)
  | 0, _ => estimateLocked_initState inp
  | r + 1, hv =>
    (estimateLocked_run ht coins inp r (fun k hk => hv k (Nat.lt_succ_of_lt hk))).phaseStep
      ht (hv r (Nat.lt_succ_self r)) (coins r)

/-- When `EstimateLocked st` holds and all processes share estimate `b`, one valid phase leaves
every process with `decided = some b`. -/
theorem phaseStep_allDecided_of_est_eq {P : Type*} [Fintype P] {t : ℕ} {sched : PhaseSchedule P}
    (ht : 2 * t < Fintype.card P) (hv : sched.Valid t) (coins : P → Bool)
    {st : P → ProcState} (hlock : EstimateLocked st)
    {b : Bool} (hest : ∀ p, (st p).est = b) (p : P) :
    (phaseStep t sched coins st p).decided = some b := by
  cases hd : (st p).decided with
  | none => exact (phaseStep_of_est_eq ht hv coins hest p).2 hd
  | some d => exact (hest p).symm.trans (hlock p d hd p) ▸ phaseStep_decided_stable hd

/-- **Quorum-phase unanimous validity** (quorum-phase counterpart of Theorem 1(ii), [BenOr1983],
§3, printed p. 29): if all processes start with input `b`, every process decides `b` after phase
`0` (`r = 1`), without depending on any coin value. -/
theorem run_validity {P : Type*} [Fintype P] {t : ℕ} {sched : ℕ → PhaseSchedule P}
    (ht : 2 * t < Fintype.card P) (hv₀ : (sched 0).Valid t) (coins : ℕ → P → Bool)
    {inp : P → Bool} {b : Bool} (hinp : ∀ p, inp p = b) (p : P) :
    (run t sched coins inp 1 p).decided = some b :=
  (phaseStep_of_est_eq ht hv₀ (coins 0) hinp p).2 rfl

/-- **Quorum-phase next-phase global decision** (quorum-phase counterpart of Theorem 1(iii),
[BenOr1983], §3, printed p. 29): once any process `p` has decided `b` by phase `r`, every process
`q` has decided `b` by phase `r + 1`. -/
theorem run_decide_next_phase {P : Type*} [Fintype P] {t : ℕ} {sched : ℕ → PhaseSchedule P}
    (ht : 2 * t < Fintype.card P) {r : ℕ} (hv : ∀ k ≤ r, (sched k).Valid t)
    {coins : ℕ → P → Bool} {inp : P → Bool} {p : P} {b : Bool}
    (hd : (run t sched coins inp r p).decided = some b) (q : P) :
    (run t sched coins inp (r + 1) q).decided = some b := by
  have hlock := estimateLocked_run ht coins inp r (fun k hk => hv k (Nat.le_of_lt hk))
  exact phaseStep_allDecided_of_est_eq ht (hv r le_rfl) (coins r) hlock (hlock p b hd) q

/-- **Cross-phase agreement:** in any valid execution with `2 * t < |P|` and arbitrary coins, no
two processes ever decide different values, whether in the same phase or in different phases. -/
theorem run_agreement {P : Type*} [Fintype P] {t : ℕ} {sched : ℕ → PhaseSchedule P}
    (ht : 2 * t < Fintype.card P) {r₁ r₂ : ℕ}
    (hv : ∀ k < max r₁ r₂, (sched k).Valid t)
    {coins : ℕ → P → Bool} {inp : P → Bool} {p₁ p₂ : P} {b₁ b₂ : Bool}
    (hd₁ : (run t sched coins inp r₁ p₁).decided = some b₁)
    (hd₂ : (run t sched coins inp r₂ p₂).decided = some b₂) :
    b₁ = b₂ := by
  have hlock := estimateLocked_run ht coins inp (max r₁ r₂) hv
  exact (hlock p₁ b₁ (run_decided_stable (Nat.le_max_left r₁ r₂) hd₁) p₁).symm.trans
    (hlock p₂ b₂ (run_decided_stable (Nat.le_max_right r₁ r₂) hd₂) p₁)

/-- **Input integrity (strong binary validity):** whenever any process decides `b` in any phase,
at least one process started with initial input `b`. -/
theorem run_exists_inp_eq_of_decided {P : Type*} [Fintype P] {t : ℕ} {sched : ℕ → PhaseSchedule P}
    (ht : 2 * t < Fintype.card P) {r : ℕ} (hv : ∀ k < r, (sched k).Valid t)
    {coins : ℕ → P → Bool} {inp : P → Bool} {p : P} {b : Bool}
    (hd : (run t sched coins inp r p).decided = some b) :
    ∃ q : P, inp q = b := by
  rcases r with _ | r
  · cases hd
  · obtain ⟨q₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card P)
    by_cases hunan : ∀ q : P, inp q = inp q₀
    · exact ⟨q₀, run_agreement ht (r₁ := 1) (r₂ := r + 1) (fun k hk => hv k (by omega))
        (run_validity ht (hv 0 (Nat.zero_lt_succ r)) coins hunan p) hd⟩
    · obtain ⟨q₁, hq₁⟩ := not_forall.mp hunan
      refine if hb : inp q₀ = b then ⟨q₀, hb⟩ else ⟨q₁, ?_⟩
      cases b <;> cases h0 : inp q₀ <;> cases h1 : inp q₁ <;> simp_all

/-! ### Dynamic mid-stage crash simulation and uniform agreement -/

/-- Phased schedule with cumulative mid-stage crashes: `crashed1 r` is the set of
processes that have crashed before completing Stage 1 of phase `r`, and `crashed2 r` is the set of
processes that have crashed before completing Stage 2 of phase `r`. Crashed processes stop sending
in subsequent stages and freeze their local state. -/
structure CrashSchedule (P : Type*) where
  /-- Cumulative processes crashed prior to completing Stage 1 of phase `r`. -/
  crashed1 : ℕ → Finset P
  /-- Cumulative processes crashed prior to completing Stage 2 of phase `r`. -/
  crashed2 : ℕ → Finset P
  /-- Stage-1 sender quorums for processes completing Stage 1 of phase `r`. -/
  q1 : ℕ → P → Finset P
  /-- Stage-2 sender quorums for processes completing Stage 2 of phase `r`. -/
  q2 : ℕ → P → Finset P

/-- Validity of a dynamic crash schedule for fault bound `t`: `t < |P|` (ruling out `Nat.sub`
truncation and silent zero-message schedules), crashes grow monotonically with at most `t` crashes
in any phase, surviving processes receive at least `|P| - t` messages per stage (written
subtraction-free as `|P| ≤ (q r p).card + t`), Stage-1 quorums in phase `r + 1` exclude processes
already crashed in phase `r`, and Stage-2 quorums exclude processes crashed before completing
Stage 1. -/
structure CrashSchedule.Valid {P : Type*} [Fintype P] (cs : CrashSchedule P) (t : ℕ) : Prop where
  /-- Fault bound stays strictly below the process count so surviving quorums are nonempty. -/
  t_lt_card : t < Fintype.card P
  /-- Processes crashed before Stage 1 remain crashed through Stage 2. -/
  crashed1_subset : ∀ r, cs.crashed1 r ⊆ cs.crashed2 r
  /-- Processes crashed in phase `r` remain crashed in phase `r + 1`. -/
  crashed2_subset : ∀ r, cs.crashed2 r ⊆ cs.crashed1 (r + 1)
  /-- At most `t` processes crash in total by Stage 2 of any phase. -/
  card_crashed2 : ∀ r, (cs.crashed2 r).card ≤ t
  /-- Surviving Stage-1 recipients collect at least `|P| - t` reports (subtraction-free). -/
  card_q1 : ∀ r, ∀ p ∉ cs.crashed1 r, Fintype.card P ≤ (cs.q1 r p).card + t
  /-- Surviving Stage-2 recipients collect at least `|P| - t` proposals (subtraction-free). -/
  card_q2 : ∀ r, ∀ p ∉ cs.crashed2 r, Fintype.card P ≤ (cs.q2 r p).card + t
  /-- Stage-1 quorums in phase `r + 1` exclude senders that crashed in phase `r`. -/
  disjoint_q1 : ∀ r, ∀ p ∉ cs.crashed1 (r + 1), Disjoint (cs.q1 (r + 1) p) (cs.crashed2 r)
  /-- Stage-2 quorums exclude senders that crashed before completing Stage 1. -/
  disjoint_q2 : ∀ r, ∀ p ∉ cs.crashed2 r, Disjoint (cs.q2 r p) (cs.crashed1 r)

/-- Every surviving Stage-1 recipient in a valid `CrashSchedule` receives a nonempty quorum. -/
theorem CrashSchedule.Valid.q1_nonempty {P : Type*} [Fintype P] {cs : CrashSchedule P} {t : ℕ}
    (hv : cs.Valid t) (r : ℕ) {p : P} (hp : p ∉ cs.crashed1 r) : (cs.q1 r p).Nonempty :=
  Finset.card_pos.mp (by have := hv.t_lt_card; have := hv.card_q1 r p hp; omega)

/-- Every surviving Stage-2 recipient in a valid `CrashSchedule` receives a nonempty quorum. -/
theorem CrashSchedule.Valid.q2_nonempty {P : Type*} [Fintype P] {cs : CrashSchedule P} {t : ℕ}
    (hv : cs.Valid t) (r : ℕ) {p : P} (hp : p ∉ cs.crashed2 r) : (cs.q2 r p).Nonempty :=
  Finset.card_pos.mp (by have := hv.t_lt_card; have := hv.card_q2 r p hp; omega)

/-- One phase of Ben-Or's protocol with mid-stage crashes: processes in `crashed1` emit no Stage-2
proposal, and processes in `crashed2` freeze their local state (including any prior decision). -/
@[expose] def crashStep {P : Type*} [Fintype P] [DecidableEq P] (t : ℕ)
    (crashed1 crashed2 : Finset P) (q1 q2 : P → Finset P)
    (coins : P → Bool) (st : P → ProcState) (p : P) : ProcState :=
  if p ∈ crashed2 then st p
  else
    let prop : P → Option Bool := fun j =>
      if j ∈ crashed1 then none else stage1Proposal st (q1 j)
    stage2Update t prop (q2 p) (coins p) (st p)

/-- Execute `r` phases under a dynamic mid-stage crash schedule `cs`. -/
@[expose] def crashRun {P : Type*} [Fintype P] [DecidableEq P] (t : ℕ) (cs : CrashSchedule P)
    (coins : ℕ → P → Bool) (inp : P → Bool) : ℕ → P → ProcState
  | 0 => initState inp
  | r + 1 => crashStep t (cs.crashed1 r) (cs.crashed2 r) (cs.q1 r) (cs.q2 r) (coins r)
      (crashRun t cs coins inp r)

/-- Total `PhaseSchedule` sequence extending `cs` by assigning the surviving set `univ \ crashed2 r`
as a dummy quorum for already-crashed processes (whose states no surviving recipient ever reads). -/
@[expose] def CrashSchedule.toSchedule {P : Type*} [Fintype P] [DecidableEq P]
    (cs : CrashSchedule P) (r : ℕ) : PhaseSchedule P where
  q1 p := if p ∈ cs.crashed1 r then Finset.univ \ cs.crashed2 r else cs.q1 r p
  q2 p := if p ∈ cs.crashed2 r then Finset.univ \ cs.crashed2 r else cs.q2 r p

/-- Extending a valid dynamic crash schedule via `toSchedule` yields a valid `PhaseSchedule` in
every phase. -/
theorem CrashSchedule.Valid.valid_toSchedule {P : Type*} [Fintype P] [DecidableEq P]
    {cs : CrashSchedule P} {t : ℕ} (hv : cs.Valid t) (r : ℕ) :
    (cs.toSchedule r).Valid t := by
  have hsdiff : Fintype.card P ≤ (Finset.univ \ cs.crashed2 r).card + t := by
    finset_card [hv.card_crashed2 r]
  refine ⟨hv.t_lt_card, fun p => ?_, fun p => ?_⟩ <;> simp only [toSchedule] <;> split_ifs with hp
  exacts [hsdiff, hv.card_q1 r p hp, hsdiff, hv.card_q2 r p hp]

private lemma crashStep_eq_phaseStep_toSchedule {P : Type*} [Fintype P] [DecidableEq P]
    {t : ℕ} {cs : CrashSchedule P} {r : ℕ} {coins : P → Bool}
    {stC stR : P → ProcState} {p : P} (hp2 : p ∉ cs.crashed2 r)
    (hd2 : Disjoint (cs.q2 r p) (cs.crashed1 r))
    (hpEq : stC p = stR p)
    (hq1Eq : ∀ j ∉ cs.crashed1 r, ∀ k ∈ cs.q1 r j, stC k = stR k) :
    crashStep t (cs.crashed1 r) (cs.crashed2 r) (cs.q1 r) (cs.q2 r) coins stC p =
      phaseStep t (cs.toSchedule r) coins stR p := by
  have hprop (j : P) (hj : j ∈ cs.q2 r p) :
      (if j ∈ cs.crashed1 r then none else stage1Proposal stC (cs.q1 r j)) =
        stage1Proposal stR ((cs.toSchedule r).q1 j) := by
    have hj1 : j ∉ cs.crashed1 r := Finset.disjoint_left.mp hd2 hj
    have hrc (b : Bool) : reportCount stC (cs.q1 r j) b = reportCount stR (cs.q1 r j) b :=
      congrArg Finset.card (Finset.filter_congr fun k hk => by rw [hq1Eq j hj1 k hk])
    simp only [CrashSchedule.toSchedule, hj1, ↓reduceIte, stage1Proposal, hrc]
  have hq2 : (cs.toSchedule r).q2 p = cs.q2 r p := ite_eq_right hp2
  have hfilt (b : Bool) :
      proposalCount (fun j => if j ∈ cs.crashed1 r then none else stage1Proposal stC (cs.q1 r j))
        (cs.q2 r p) b =
      proposalCount (fun j => stage1Proposal stR ((cs.toSchedule r).q1 j))
        ((cs.toSchedule r).q2 p) b := by
    rw [hq2]
    exact congrArg Finset.card (Finset.filter_congr fun j hj => by simp only [hprop j hj])
  simp only [crashStep, phaseStep, hp2, ↓reduceIte, hpEq, stage2Update, hfilt]

/-- **Dynamic crash simulation:** at phase `0` on all processes, and after phase `r + 1` on every
process `p ∉ cs.crashed2 r`, `crashRun` coincides identically with `run` on `cs.toSchedule`. -/
theorem crashRun_eq_run {P : Type*} [Fintype P] [DecidableEq P] {t : ℕ} {cs : CrashSchedule P}
    (hv : cs.Valid t) (coins : ℕ → P → Bool) (inp : P → Bool) :
    (∀ p, crashRun t cs coins inp 0 p = run t cs.toSchedule coins inp 0 p) ∧
    ∀ r, ∀ p ∉ cs.crashed2 r,
      crashRun t cs coins inp (r + 1) p = run t cs.toSchedule coins inp (r + 1) p :=
  ⟨fun _ => rfl, Nat.rec
    (fun p hp2 => crashStep_eq_phaseStep_toSchedule hp2 (hv.disjoint_q2 0 p hp2)
      rfl fun _ _ _ _ => rfl)
    fun r ih p hp2 => crashStep_eq_phaseStep_toSchedule hp2 (hv.disjoint_q2 (r + 1) p hp2)
      (ih p fun h => hp2 (hv.crashed1_subset (r + 1) (hv.crashed2_subset r h)))
      fun j hj1 k hk => ih k (Finset.disjoint_left.mp (hv.disjoint_q1 r j hj1) hk)⟩

private lemma crashRun_decided_origin {P : Type*} [Fintype P] [DecidableEq P] {t : ℕ}
    {cs : CrashSchedule P} (hv : cs.Valid t) {coins : ℕ → P → Bool} {inp : P → Bool}
    {r : ℕ} {p : P} {b : Bool} (hd : (crashRun t cs coins inp r p).decided = some b) :
    ∃ r₀, (run t cs.toSchedule coins inp (r₀ + 1) p).decided = some b := by
  induction r with
  | zero => cases hd
  | succ r ih =>
    by_cases hp : p ∈ cs.crashed2 r
    · simp only [crashRun, crashStep, hp, ↓reduceIte] at hd
      exact ih hd
    · exact ⟨r, (crashRun_eq_run hv coins inp).2 r p hp ▸ hd⟩

/-- **Uniform agreement under dynamic crashes:** even if a process decides in some phase and
immediately crashes afterward, its decision agrees with the decision of every other process across
all phases. -/
theorem crashRun_agreement {P : Type*} [Fintype P] [DecidableEq P] {t : ℕ} {cs : CrashSchedule P}
    (ht : 2 * t < Fintype.card P) (hv : cs.Valid t)
    {coins : ℕ → P → Bool} {inp : P → Bool} {r₁ r₂ : ℕ} {p₁ p₂ : P} {b₁ b₂ : Bool}
    (hd₁ : (crashRun t cs coins inp r₁ p₁).decided = some b₁)
    (hd₂ : (crashRun t cs coins inp r₂ p₂).decided = some b₂) :
    b₁ = b₂ := by
  obtain ⟨_, hrun₁⟩ := crashRun_decided_origin hv hd₁
  obtain ⟨_, hrun₂⟩ := crashRun_decided_origin hv hd₂
  exact run_agreement ht (fun k _ => hv.valid_toSchedule k) hrun₁ hrun₂

/-! ### Non-termination under deterministic static coin fallbacks (`Fin 3, t = 1`) -/

/-- Adversarial quorum-phase schedule on `Fin 3` (`t = 1`, quorum size `2 = 3 - 1`, zero crashes):
processes `1` and `2` always observe one `some` proposal from `1` (adopting it without reaching
the decision threshold `2`), while process `0` observes two `none` proposals and invokes its
fallback coin. -/
private def fin3SplitSchedule : PhaseSchedule (Fin 3) where
  q1
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {0, 2}
  q2
    | 0 => {0, 2}
    | 1 => {1, 2}
    | 2 => {1, 2}

private lemma valid_fin3SplitSchedule : fin3SplitSchedule.Valid 1 :=
  ⟨by decide, by decide, by decide⟩

private def fin3SplitInput (c₀ : Bool) : Fin 3 → Bool
  | 0 => c₀
  | 1 => !c₀
  | 2 => !c₀

private lemma phaseStep_fin3SplitSchedule_three :
    ∀ (c₀ c₁ c₂ : Bool) (p : Fin 3),
      phaseStep 1 fin3SplitSchedule
          (fun i => if i = 0 then c₀ else if i = 1 then c₁ else c₂)
          (initState (fin3SplitInput c₀)) p =
        initState (fin3SplitInput c₀) p := by
  decide

private lemma phaseStep_fin3SplitSchedule_fixed (fallback : Fin 3 → Bool) :
    phaseStep 1 fin3SplitSchedule fallback (initState (fin3SplitInput (fallback 0))) =
      initState (fin3SplitInput (fallback 0)) := by
  have hfb : fallback = fun i : Fin 3 =>
      if i = 0 then fallback 0 else if i = 1 then fallback 1 else fallback 2 :=
    funext fun ⟨k, hk⟩ => by rcases k with _ | _ | _ | k <;> first | rfl | omega
  funext p
  conv_lhs => rw [hfb]
  exact phaseStep_fin3SplitSchedule_three (fallback 0) (fallback 1) (fallback 2) p

/-- **Necessity of fresh randomization (`Fin 3, t = 1`):** for every static deterministic coin
fallback `fallback : Fin 3 → Bool`, there exist an input assignment `inp` and a valid crash-free
quorum-phase schedule `sched` (`sched.Valid 1`) such that **no process ever decides** in any phase
`r : ℕ`. -/
theorem exists_nonterminating_of_fixed_coin (fallback : Fin 3 → Bool) :
    ∃ (inp : Fin 3 → Bool) (sched : PhaseSchedule (Fin 3)),
      sched.Valid 1 ∧
        ∀ (r : ℕ) (p : Fin 3),
          (run 1 (fun _ => sched) (fun _ => fallback) inp r p).decided = none := by
  refine ⟨fin3SplitInput (fallback 0), fin3SplitSchedule, valid_fin3SplitSchedule, fun r p => ?_⟩
  have hfix : run 1 (fun _ => fin3SplitSchedule) (fun _ => fallback)
      (fin3SplitInput (fallback 0)) r = initState (fin3SplitInput (fallback 0)) :=
    Nat.rec rfl (fun _ ih => by
      simpa only [run, ih] using phaseStep_fin3SplitSchedule_fixed fallback) r
  exact congrArg (fun st => (st p).decided) hfix

end Cslib.Distributed.BenOr
