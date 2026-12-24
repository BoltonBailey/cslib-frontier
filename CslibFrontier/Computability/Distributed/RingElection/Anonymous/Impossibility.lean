/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.RingElection.Anonymous.Waves
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Data.Finset.Card

/-!
# Synchronous and Asynchronous Symmetry Impossibility Steps on Anonymous Rings

Synchronous anonymous ring protocols (`AnonProtocol`) and symmetry-based impossibility steps for
both synchronous rounds (`AnonProtocol.not_electsUniqueLeader_sync_of_two_le`) and asynchronous
sequential FIFO waves (`AnonAsyncProtocol.exists_rotWave_trace_leaders_card_ne_one`) on oriented
rings `Fin n` with `2 ≤ n` (steps towards [Angluin][Angluin1980b]).

## Main definitions

* `Cslib.Distributed.RingElection.AnonProtocol`, `AnonProtocol.unidir`: synchronous bidirectional
  (and unidirectional) anonymous ring protocols, with `stateFrom`, `run`, `leaders`, and
  `ElectsUniqueLeader`.

* `Cslib.Distributed.RingElection.AnonAsyncProtocol.IsFairExecution`,
  `Cslib.Distributed.RingElection.AnonAsyncProtocol.ElectsUniqueLeaderFair`: fair infinite FIFO
  executions and fair maximal-run unique leader election.

## Main results

* `Cslib.Distributed.RingElection.AnonProtocol.stateFrom_shift_eq`,
  `Cslib.Distributed.RingElection.AnonProtocol.state_shift_eq`: rotational equivariance and
  invariance of synchronous rounds on `Fin n`.
* `Cslib.Distributed.RingElection.AnonProtocol.leaders_card_eq_zero_or_self`: in any round, either
  `0` or all `n` nodes declare leadership.
* `Cslib.Distributed.RingElection.AnonProtocol.not_electsUniqueLeader_sync_of_two_le`:
  synchronous-round symmetry step on `Fin n` (`2 ≤ n`, after `[Angluin1980b]`).
* `Cslib.Distributed.RingElection.AnonAsyncProtocol.exists_rotWave_trace_leaders_card_ne_one`,
  `Cslib.Distributed.RingElection.AnonAsyncProtocol.exists_fair_maximal_rotWave_run`,
  `Cslib.Distributed.RingElection.AnonAsyncProtocol.not_electsUniqueLeaderFair_of_two_le`:
  rotational-wave uniformity and fair maximal-run impossibility steps on `Fin n` (`2 ≤ n`, after
  `[Angluin1980b]`).

## References

* [D. Angluin, *Local and Global Properties in Networks of Processors*][Angluin1980b]
-/

public section

namespace Cslib.Distributed.RingElection

open Cslib

/-! ### Synchronous anonymous ring protocols -/

/-- A deterministic synchronous message-passing protocol for an anonymous oriented ring.

Every node starts in the common initial state `init`. In round `r`, each node `i` sends
`toPred r s` counter-clockwise to `i - 1` and `toSucc r s` clockwise to `i + 1`, then updates its
state via `recv r s fromPred fromSucc` where `fromPred` arrived from `i - 1` and `fromSucc`
arrived from `i + 1`. Because an `AnonProtocol` may depend on the ring size `n`, impossibility
applies even when `n` is known to all nodes. -/
structure AnonProtocol (S M : Type*) where
  /-- Common initial local state shared by all nodes before round `0`. -/
  init : S
  /-- Message sent counter-clockwise to predecessor `i - 1` in round `r`. -/
  toPred : ℕ → S → M
  /-- Message sent clockwise to successor `i + 1` in round `r`. -/
  toSucc : ℕ → S → M
  /-- Next state after round `r` from own state, message from `i - 1`, and message from `i + 1`. -/
  recv : ℕ → S → M → M → S
  /-- Boolean output predicate indicating whether a node declares itself leader. -/
  isLeader : S → Bool

namespace AnonProtocol

variable {S M : Type*} (P : AnonProtocol S M)

/-- Embed a unidirectional clockwise anonymous protocol (where each node sends `send r s` only to
`i + 1` and updates solely from its own state and the message received from `i - 1`) as an
`AnonProtocol`. The counter-clockwise field `toPred` is ignored by `recv`. -/
@[expose] def unidir (init : S) (send : ℕ → S → M) (recv : ℕ → S → M → S) (isLeader : S → Bool) :
    AnonProtocol S M where
  init := init
  toPred := send
  toSucc := send
  recv r s fromPred _ := recv r s fromPred
  isLeader := isLeader

/-- State of node `i : Fin n` after `r` synchronous rounds from an arbitrary initial state
assignment `s₀ : Fin n → S`. -/
@[expose] def stateFrom {n : ℕ} [NeZero n] (s₀ : Fin n → S) : ℕ → Fin n → S
  | 0, i => s₀ i
  | r + 1, i =>
    P.recv r (stateFrom s₀ r i)
      (P.toSucc r (stateFrom s₀ r (i - 1)))
      (P.toPred r (stateFrom s₀ r (i + 1)))

/-- State of node `i : Fin n` after `r` synchronous rounds from the anonymous uniform initial
configuration `fun _ => P.init`. -/
@[expose] def run (n : ℕ) [NeZero n] (r : ℕ) (i : Fin n) : S :=
  P.stateFrom (fun _ => P.init) r i

@[simp] theorem stateFrom_zero {n : ℕ} [NeZero n] (s₀ : Fin n → S) (i : Fin n) :
    P.stateFrom s₀ 0 i = s₀ i := rfl

@[simp] theorem run_zero (n : ℕ) [NeZero n] (i : Fin n) : P.run n 0 i = P.init := rfl

/-- Shifting node indices by `+ k` mod `n` commutes with every synchronous round on `Fin n`. -/
theorem stateFrom_shift_eq {n : ℕ} [NeZero n] (s₀ : Fin n → S) (k : Fin n) (r : ℕ) (i : Fin n) :
    P.stateFrom s₀ r (i + k) = P.stateFrom (fun j => s₀ (j + k)) r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [stateFrom, stateFrom, add_sub_right_comm, add_right_comm, ih, ih, ih]

/-- From a uniform initial state on `Fin n`, shifting any node index by `+ k` mod `n` leaves its
state unchanged after every synchronous round `r`. -/
theorem state_shift_eq (n : ℕ) [NeZero n] (r : ℕ) (i k : Fin n) :
    P.run n r (i + k) = P.run n r i :=
  P.stateFrom_shift_eq (fun _ => P.init) k r i

private theorem run_eq (n : ℕ) [NeZero n] (r : ℕ) (i j : Fin n) :
    P.run n r i = P.run n r j :=
  add_sub_cancel j i ▸ P.state_shift_eq n r j (i - j)

private theorem isLeader_run_forall_of_exists (n : ℕ) [NeZero n] (r : ℕ)
    (hex : ∃ i : Fin n, P.isLeader (P.run n r i) = true) :
    ∀ i : Fin n, P.isLeader (P.run n r i) = true :=
  let ⟨i₀, hi₀⟩ := hex
  fun i => P.run_eq n r i i₀ ▸ hi₀

/-- The set of nodes declaring `isLeader = true` after `r` rounds on `Fin n`. -/
@[expose] def leaders (n : ℕ) [NeZero n] (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => P.isLeader (P.run n r i) = true

/-- Unique leader election at round `r`: exactly one node in `Fin n` declares `isLeader = true`. -/
@[expose] def ElectsUniqueLeader (n : ℕ) [NeZero n] (r : ℕ) : Prop :=
  (P.leaders n r).card = 1

/-- `ElectsUniqueLeader` is equivalent to unique existence
`∃! i, P.isLeader (P.run n r i) = true`. -/
theorem electsUniqueLeader_iff_existsUnique (n : ℕ) [NeZero n] (r : ℕ) :
    P.ElectsUniqueLeader n r ↔ ∃! i : Fin n, P.isLeader (P.run n r i) = true := by
  rw [ElectsUniqueLeader, Finset.card_eq_one]
  simp only [Finset.eq_singleton_iff_unique_mem, leaders, Finset.mem_filter, Finset.mem_univ,
    true_and, ExistsUnique]

/-- After any round `r`, the number of leaders in an anonymous `n`-ring is either `0` or `n`. -/
theorem leaders_card_eq_zero_or_self (n : ℕ) [NeZero n] (r : ℕ) :
    (P.leaders n r).card = 0 ∨ (P.leaders n r).card = n := by
  by_cases hex : ∃ i : Fin n, P.isLeader (P.run n r i) = true
  · refine Or.inr (Eq.trans (congrArg Finset.card (Finset.eq_univ_iff_forall.mpr fun i => ?_))
      (Fintype.card_fin n))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, P.isLeader_run_forall_of_exists n r hex i⟩
  · exact Or.inl (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      hex ⟨i, (Finset.mem_filter.mp hi).2⟩))

/-- A synchronous-round symmetry step on anonymous oriented rings `Fin n` (a step towards
[Angluin][Angluin1980b], not the general processor-network covering endpoint): for `2 ≤ n`, no
deterministic `AnonProtocol`—bidirectional or unidirectional, even parameterized by `n`—elects a
unique leader in any synchronous round `r`. -/
theorem not_electsUniqueLeader_sync_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (r : ℕ) :
    ¬ P.ElectsUniqueLeader n r := by
  rw [ElectsUniqueLeader]
  rcases P.leaders_card_eq_zero_or_self n r with h0 | hn_eq <;> omega

end AnonProtocol

/-! ### Asynchronous FIFO rotational-wave impossibility step -/

namespace AnonAsyncProtocol

open Cslib.ωSequence

variable {S M : Type*} (P : AnonAsyncProtocol S M)

/-- A fair infinite asynchronous FIFO execution from `P.initConfig n`: every delivery event `e`
enabled at any step `m` is eventually executed at some step `j ≥ m`. -/
@[expose] def IsFairExecution (n : ℕ) [NeZero n]
    (ss : ωSequence (AnonAsyncConfig n S M)) (xs : ωSequence (AnonEvent n)) : Prop :=
  ss 0 = P.initConfig n ∧
    (P.lts n).OmegaExecution ss xs ∧
    ∀ m e, (ss m).Enabled e → ∃ j, m ≤ j ∧ xs j = e

/-- Fair asynchronous unique leader election on `Fin n`: every quiescent terminal execution
reaches leader count `1`, and every fair infinite execution eventually stabilizes to leader count
`1` (fixing only the cardinality `card = 1`, not requiring a fixed leader identity across steps). -/
@[expose] def ElectsUniqueLeaderFair (n : ℕ) [NeZero n] : Prop :=
  (∀ sched cfg, (P.lts n).MTr (P.initConfig n) sched cfg → (P.lts n).IsTerminal cfg →
    (P.configLeaders cfg).card = 1) ∧
  (∀ ss xs, P.IsFairExecution n ss xs →
    ∃ M, ∀ m, M ≤ m → (P.configLeaders (ss m)).card = 1)

private def fairWaveStep (k : ℕ) (st : S × List M × List M) :
    Option (RingDir × (S × List M × List M)) :=
  let (s, cs, cp) := st
  let stepClk (m : M) (ms : List M) :=
    let out := P.recvFromPred s m
    some (RingDir.clockwise, (out.nextState, ms ++ out.toSucc, cp ++ out.toPred))
  let stepCtr (m : M) (mp : List M) :=
    let out := P.recvFromSucc s m
    some (RingDir.counter, (out.nextState, cs ++ out.toSucc, mp ++ out.toPred))
  if k % 2 = 0 then
    match cs, cp with
    | m :: ms, _ => stepClk m ms
    | [], m :: mp => stepCtr m mp
    | [], [] => none
  else
    match cp, cs with
    | m :: mp, _ => stepCtr m mp
    | [], m :: ms => stepClk m ms
    | [], [] => none

private def fairWaveRun : ℕ → List RingDir × (S × List M × List M)
  | 0 => ([], (P.init, P.initToSucc, P.initToPred))
  | k + 1 =>
    let (dirs, st) := fairWaveRun k
    match P.fairWaveStep k st with
    | none => (dirs, st)
    | some (d, st') => (dirs ++ [d], st')

private def dirWave (n : ℕ) : RingDir → List (AnonEvent n)
  | .clockwise => clockwiseWave n
  | .counter => counterWave n

private theorem rotSchedule_append_singleton (n : ℕ) (dirs : List RingDir) (d : RingDir) :
    rotSchedule n (dirs ++ [d]) = rotSchedule n dirs ++ dirWave n d := by
  cases d <;> simp [rotSchedule, dirWave, List.flatMap_append]

private theorem fairWaveStep_none_iff (k : ℕ) (s : S) (cs cp : List M) :
    P.fairWaveStep k (s, cs, cp) = none ↔ cs = [] ∧ cp = [] := by
  unfold fairWaveStep
  split_ifs <;> cases cs <;> cases cp <;> simp

private theorem fairWaveStep_exec {n : ℕ} [NeZero n] {cfg : AnonAsyncConfig n S M}
    {k : ℕ} {s : S} {cs cp : List M} {d : RingDir} {st' : S × List M × List M}
    (huni : cfg.IsUniform s cs cp) (hstep : P.fairWaveStep k (s, cs, cp) = some (d, st')) :
    (P.lts n).MTr cfg (dirWave n d) (P.exec cfg (dirWave n d)) ∧
      (P.exec cfg (dirWave n d)).IsUniform st'.1 st'.2.1 st'.2.2 := by
  unfold fairWaveStep at hstep
  split_ifs at hstep <;> cases cs <;> cases cp <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hstep <;>
    obtain ⟨rfl, rfl⟩ := hstep
  all_goals first
    | exact P.mtr_clockwiseWave_uniform huni
    | exact P.mtr_counterWave_uniform huni

private theorem isTerminal_of_uniform_nil {n : ℕ} [NeZero n] {cfg : AnonAsyncConfig n S M}
    {s : S} (huni : cfg.IsUniform s [] []) : (P.lts n).IsTerminal cfg := by
  rintro ⟨dir, t⟩ _ ⟨hen, _⟩
  cases dir
  · exact hen (huni.2.1 (t - 1))
  · exact hen (huni.2.2 (t + 1))

private theorem configLeaders_card_ne_one_of_uniform {n : ℕ} (hn : 2 ≤ n)
    {cfg : AnonAsyncConfig n S M} {s : S} {cs cp : List M} (huni : cfg.IsUniform s cs cp) :
    (P.configLeaders cfg).card ≠ 1 := by
  by_cases hs : P.isLeader s = true <;> simp [configLeaders, huni.1, hs]
  omega

private theorem fairWaveRun_spec {n : ℕ} [NeZero n] (W : ℕ) :
    let res := P.fairWaveRun W
    let cfg := P.exec (P.initConfig n) (rotSchedule n res.1)
    (P.lts n).MTr (P.initConfig n) (rotSchedule n res.1) cfg ∧
      cfg.IsUniform res.2.1 res.2.2.1 res.2.2.2 ∧
      (res.1.length = W ∨ (res.2.2.1 = [] ∧ res.2.2.2 = [])) := by
  induction W with
  | zero =>
    exact ⟨LTS.MTr.refl, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, Or.inl rfl⟩
  | succ W ih =>
    obtain ⟨hmtr, huni, hdone⟩ := ih
    dsimp only [fairWaveRun]
    cases hst : P.fairWaveStep W (P.fairWaveRun W).2 with
    | none =>
      exact ⟨hmtr, huni, Or.inr ((P.fairWaveStep_none_iff W _ _ _).mp hst)⟩
    | some pair =>
      rcases pair with ⟨d, st'⟩
      obtain ⟨hw_mtr, hw_uni⟩ := P.fairWaveStep_exec huni hst
      have hlen : (P.fairWaveRun W).1.length = W := by
        rcases hdone with h | ⟨hcs, hcp⟩
        · exact h
        · have hnone := (P.fairWaveStep_none_iff W (P.fairWaveRun W).2.1 _ _).mpr ⟨hcs, hcp⟩
          exact absurd (hnone.symm.trans hst) nofun
      have hexec : P.exec (P.initConfig n) (rotSchedule n ((P.fairWaveRun W).1 ++ [d])) =
          P.exec (P.exec (P.initConfig n) (rotSchedule n (P.fairWaveRun W).1)) (dirWave n d) := by
        simp [rotSchedule_append_singleton, exec, List.foldl_append]
      refine ⟨?_, hexec ▸ hw_uni, Or.inl (by simp [hlen])⟩
      rw [hexec, rotSchedule_append_singleton]
      exact hmtr.comp (P.lts n) hw_mtr

/-- A sequential-FIFO-wave symmetry step on anonymous oriented rings `Fin n` (a step towards
[Angluin][Angluin1980b], not the general asynchronous processor-network endpoint): from
`P.initConfig n` (`2 ≤ n`), for every target wave count `W` there exists an explicit direction
list `dirs` whose sequential FIFO wave schedule `rotSchedule n dirs` is enabled in `P.lts n`,
either completes `W` nonempty waves (`dirs.length = W`) or reaches a quiescent terminal
configuration (`(P.lts n).IsTerminal`), ends in a uniform configuration `cfg.IsUniform s cs cp`,
and has leader cardinality `≠ 1`. -/
theorem exists_rotWave_trace_leaders_card_ne_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (W : ℕ) :
    ∃ dirs cfg,
      (P.lts n).MTr (P.initConfig n) (rotSchedule n dirs) cfg ∧
      (dirs.length = W ∨ (P.lts n).IsTerminal cfg) ∧
      (∃ s cs cp, cfg.IsUniform s cs cp) ∧
      (P.configLeaders cfg).card ≠ 1 := by
  obtain ⟨hmtr, huni, hdone⟩ := P.fairWaveRun_spec (n := n) W
  exact ⟨(P.fairWaveRun W).1, _, hmtr,
    hdone.imp_right fun ⟨hcs, hcp⟩ => P.isTerminal_of_uniform_nil (hcs ▸ hcp ▸ huni),
    ⟨_, _, _, huni⟩, P.configLeaders_card_ne_one_of_uniform hn huni⟩

private theorem fairWaveStep_serves_nonempty {k : ℕ} {s : S} {cs cp : List M}
    {d : RingDir} {st' : S × List M × List M}
    (hstep : P.fairWaveStep k (s, cs, cp) = some (d, st'))
    {d₂ : RingDir} {st'' : S × List M × List M}
    (hstep₂ : P.fairWaveStep (k + 1) st' = some (d₂, st'')) :
    (cs ≠ [] → d = .clockwise ∨ d₂ = .clockwise) ∧
      (cp ≠ [] → d = .counter ∨ d₂ = .counter) := by
  unfold fairWaveStep at hstep hstep₂
  have hpar : (k % 2 = 0 ∧ (k + 1) % 2 ≠ 0) ∨ (k % 2 ≠ 0 ∧ (k + 1) % 2 = 0) := by omega
  rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [h1, h2, ↓reduceIte] at hstep hstep₂ <;>
    cases cs <;> cases cp <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hstep <;>
    rcases hstep with ⟨rfl, rfl⟩
  all_goals first
    | exact ⟨fun h => absurd rfl h, fun _ => Or.inl rfl⟩
    | exact ⟨fun _ => Or.inl rfl, fun h => absurd rfl h⟩
    | (simp only [List.cons_append, Option.some.injEq, Prod.mk.injEq] at hstep₂
       first
       | exact ⟨fun _ => Or.inl rfl, fun _ => Or.inr hstep₂.1.symm⟩
       | exact ⟨fun _ => Or.inr hstep₂.1.symm, fun _ => Or.inl rfl⟩)

private theorem mem_dirWave {n : ℕ} (e : AnonEvent n) : e ∈ dirWave n e.dir := by
  rcases e with ⟨dir, t⟩
  cases dir with
  | clockwise => exact List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
  | counter => exact List.mem_map.mpr ⟨-t, List.mem_finRange (-t), by simp⟩

/-- Prefix-coherent fair maximal rotational-wave run on `Fin n` (`2 ≤ n`): starting from
`P.initConfig n`, the fair directional FIFO wave construction either terminates at a quiescent
uniform configuration with leader count `≠ 1`, or yields an infinite strongly fair asynchronous
execution (`IsFairExecution`) visiting uniform configurations with leader count `≠ 1` infinitely
often (refuting eventual stabilization to leader count `1`). -/
theorem exists_fair_maximal_rotWave_run {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (∃ dirs cfg,
      (P.lts n).MTr (P.initConfig n) (rotSchedule n dirs) cfg ∧
      (P.lts n).IsTerminal cfg ∧
      (∃ s cs cp, cfg.IsUniform s cs cp) ∧
      (P.configLeaders cfg).card ≠ 1) ∨
    (∃ ss xs,
      P.IsFairExecution n ss xs ∧
      ∀ M, ∃ m, M ≤ m ∧ (∃ s cs cp, (ss m).IsUniform s cs cp) ∧
        (P.configLeaders (ss m)).card ≠ 1) := by
  by_cases hterm : ∃ W, (P.fairWaveRun W).2.2.1 = [] ∧ (P.fairWaveRun W).2.2.2 = []
  · obtain ⟨W, hcs, hcp⟩ := hterm
    obtain ⟨hmtr, huni, _⟩ := P.fairWaveRun_spec (n := n) W
    exact Or.inl ⟨(P.fairWaveRun W).1, _, hmtr,
      P.isTerminal_of_uniform_nil (hcs ▸ hcp ▸ huni),
      ⟨_, _, _, huni⟩, P.configLeaders_card_ne_one_of_uniform hn huni⟩
  · right
    have hstep_some : ∀ k, ∃ d st', P.fairWaveStep k (P.fairWaveRun k).2 = some (d, st') := fun k =>
      match h : P.fairWaveStep k (P.fairWaveRun k).2 with
      | none => absurd ⟨k, (P.fairWaveStep_none_iff k _ _ _).mp h⟩ hterm
      | some p => ⟨p.1, p.2, rfl⟩
    let dirOf (k : ℕ) : RingDir := Classical.choose (hstep_some k)
    have hstep_eq (k : ℕ) :
        P.fairWaveStep k (P.fairWaveRun k).2 = some (dirOf k, (P.fairWaveRun (k + 1)).2) := by
      obtain ⟨st', hst'⟩ := Classical.choose_spec (hstep_some k)
      exact (show (P.fairWaveRun (k + 1)).2 = st' by dsimp only [fairWaveRun]; rw [hst']) ▸ hst'
    let ts : ωSequence (AnonAsyncConfig n S M) :=
      ωSequence.mk fun k => P.exec (P.initConfig n) (rotSchedule n (P.fairWaveRun k).1)
    let xls : ωSequence (List (AnonEvent n)) := ωSequence.mk fun k => dirWave n (dirOf k)
    have hpos (k : ℕ) : 0 < (xls k).length := by
      cases hd : dirOf k <;> simp [xls, dirWave, hd, clockwiseWave, counterWave] <;> omega
    have hstep_mtr (k : ℕ) : (P.lts n).MTr (ts k) (xls k) (ts (k + 1)) := by
      have hrun : (P.fairWaveRun (k + 1)).1 = (P.fairWaveRun k).1 ++ [dirOf k] := by
        dsimp only [fairWaveRun]; rw [hstep_eq k]
      have hts_succ : ts (k + 1) = P.exec (ts k) (xls k) := by
        simp only [ts, xls, get_fun, hrun, rotSchedule_append_singleton, exec, List.foldl_append]
      exact hts_succ ▸ (P.fairWaveStep_exec (P.fairWaveRun_spec (n := n) k).2.1 (hstep_eq k)).1
    have : Inhabited (AnonEvent n) := ⟨⟨.clockwise, ⟨0, by omega⟩⟩⟩
    obtain ⟨ss, hexec, hts⟩ := LTS.OmegaExecution.flatten_mTr hstep_mtr hpos
    refine ⟨ss, xls.flatten, ⟨by simpa [ts, fairWaveRun, rotSchedule, exec] using hts 0, hexec,
      fun m e hen => ?_⟩, fun M => ⟨xls.cumLen M, (cumLen_strictMono hpos).id_le M,
      (hts M).symm ▸ ⟨_, _, _, (P.fairWaveRun_spec (n := n) M).2.1⟩,
      (hts M).symm ▸ P.configLeaders_card_ne_one_of_uniform hn
        (P.fairWaveRun_spec (n := n) M).2.1⟩⟩
    by_contra hno
    push Not at hno
    have hm_le : m ≤ xls.cumLen m := (cumLen_strictMono hpos).id_le m
    have hen_m : (ts m).Enabled e := hts m ▸
      Nat.le_induction hen (fun k hmk ih => (hexec k).2 ▸ P.enabled_step_of_ne (hno k hmk) ih)
        (xls.cumLen m) hm_le
    have huni_m := (P.fairWaveRun_spec (n := n) m).2.1
    obtain ⟨hserve_c, hserve_cc⟩ := P.fairWaveStep_serves_nonempty (hstep_eq m) (hstep_eq (m + 1))
    have hdir : dirOf m = e.dir ∨ dirOf (m + 1) = e.dir := by
      rcases e with ⟨dir, t⟩
      cases dir
      · exact hserve_c (by simpa [AnonAsyncConfig.Enabled, ts, huni_m.2.1 (t - 1)] using hen_m)
      · exact hserve_cc (by simpa [AnonAsyncConfig.Enabled, ts, huni_m.2.2 (t + 1)] using hen_m)
    have hhit (k' : ℕ) (hk' : m ≤ k') (hd : dirOf k' = e.dir) : False := by
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp
        (show e ∈ xls k' by simpa [xls, hd] using mem_dirWave e)
      have hle : m ≤ xls.cumLen k' + i :=
        hm_le.trans (((cumLen_strictMono hpos).monotone hk').trans (Nat.le_add_right _ _))
      exact hno (xls.cumLen k' + i) hle ((xls.flatten_get_add hi hpos).trans hget)
    exact hdir.elim (hhit m le_rfl) (hhit (m + 1) (Nat.le_succ m))

/-- Fair asynchronous FIFO ring impossibility step on `Fin n` (`2 ≤ n`, after `[Angluin1980b]`,
not the general asynchronous processor-network covering endpoint): no deterministic anonymous FIFO
ring protocol on `2 ≤ n` nodes elects a unique leader across all fair maximal executions. -/
theorem not_electsUniqueLeaderFair_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ¬ P.ElectsUniqueLeaderFair n := by
  intro ⟨hterm_elec, hinf_elec⟩
  rcases P.exists_fair_maximal_rotWave_run hn with
    ⟨dirs, cfg, hmtr, hterm, _, hne⟩ | ⟨ss, xs, hfair, hio⟩
  · exact hne (hterm_elec _ cfg hmtr hterm)
  · obtain ⟨M, hstab⟩ := hinf_elec ss xs hfair
    obtain ⟨m, hm, _, hne⟩ := hio M
    exact hne (hstab m hm)

end AnonAsyncProtocol

end Cslib.Distributed.RingElection
