/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.AtomicCommit.ThreePhaseCommit.Defs
import CslibFrontier.Foundations.Semantics.LTS.PartialStep

/-!
# Safety and Survivor-Termination Proofs for Global-Phase Three-Phase Commit

This module proves decision stability, Skeen's non-blocking state invariant, `AC1` Uniform
Agreement, `AC2` Abort Validity, `AC3` fault-free commit, and non-blocking survivor termination
across arbitrary recursive coordinator crashes for the global-phase `3PC` model defined in
`CslibFrontier.Computability.Distributed.AtomicCommit.ThreePhaseCommit.Defs`.

## Main results

* `Cslib.Distributed.AtomicCommit.threePC_decision_stable_globalPhase`: local decisions are
  irreversible in the global-phase `3PC` step.
* `Cslib.Distributed.AtomicCommit.threePC_no_uncertain_and_committed_globalPhase`: global-phase
  `3PC` step toward Skeen's non-blocking state invariant across normal and backup-recovery steps.
* `Cslib.Distributed.AtomicCommit.threePC_agreement_globalPhase`: global-phase `3PC` step toward
  `UniformAgreement` (`AC1`) across operational and crashed sites.
* `Cslib.Distributed.AtomicCommit.threePC_abort_of_vote_no_globalPhase`: global-phase `3PC` step
  toward `AbortValidity` (`AC2`).
* `Cslib.Distributed.AtomicCommit.threePC_failureFree_commit_globalPhase`: crash-free all-`yes`
  execution of the global-phase `3PC` model reaches `AllDecided _ .commit` (`AC3`).
* `Cslib.Distributed.AtomicCommit.threePCTerminate_mTr_globalPhase`: when `s.coord ∉ s.alive` and
  `b ∈ s.alive`, `threePCTerminate b s` is reached by a crash-free `threePCLts` execution and
  decides unanimously across `s.alive` in agreement with crashed sites.
* `Cslib.Distributed.AtomicCommit.threePC_nonblocking_termination_globalPhase`: every reachable
  `ThreePCState` with `s.alive.Nonempty` terminates among `s.alive` across recursive coordinator
  crashes in the global-phase `3PC` model.

## References

* [D. Skeen, *Nonblocking Commit Protocols*][Skeen1981]
-/

public section

namespace Cslib.Distributed.AtomicCommit

open Cslib

/-! ### Global-phase state invariant, safety, and survivor termination steps -/

section ThreePCSafety

variable {P : Type*} [DecidableEq P] [Fintype P] {coord₀ : P} {votes : P → Vote}

attribute [local grind =] ThreePCLocalState.isCommittable ThreePCLocalState.decision
  ThreePCState.decision ThreePCAction.isCrashFree backupPhase threePCStart threePCTerminate

private theorem step_threePC_decision_stable {s s' : ThreePCState P} {act : ThreePCAction P}
    (hstep : threePCStep? votes s act = some s') {p : P} {d : Decision}
    (hd : s.decision p = some d) : s'.decision p = some d := by
  cases act <;> dsimp only [threePCStep?] at hstep <;> split_ifs at hstep <;> cases hstep <;>
    cases hst : s.localState p <;> grind

/-- Global-phase FSA step toward [Skeen1981], §5 (pp. 140–141), not the cited message-passing `3PC`
result (#7289): local decisions are irreversible along all reachable transitions of `threePCLts`
(normal phase steps, crashes, and backup coordinator failovers). -/
theorem threePC_decision_stable_globalPhase {s s' : ThreePCState P}
    (hreach : (threePCLts votes).CanReach s s') {p : P} {d : Decision}
    (hd : s.decision p = some d) : s'.decision p = some d :=
  hreach.elim fun _ hmtr => (threePCLts votes).mtrInv_of_trInv
    (fun _ _ _ h => step_threePC_decision_stable h) _ _ _ hmtr hd

/-- Inductive global invariant of Skeen's `3PC` across arbitrary single-site transitions, crashes,
and recursive backup coordinator elections. -/
private structure ThreePCInvariant (votes : P → Vote) (s : ThreePCState P) : Prop where
  noninit_votes : ∀ p, s.localState p ≠ .init → s.localState p = .aborted ∨ votes p = .yes
  committable_all_yes :
    ∀ p, (s.localState p).isCommittable = true → ∀ q, votes q = .yes ∧ s.localState q ≠ .init
  aborted_disjoint_alive_committable :
    ∀ q, s.localState q = .aborted → ∀ p ∈ s.alive, (s.localState p).isCommittable = false
  committed_disjoint_aborted :
    ∀ p q, s.localState p = .committed → s.localState q ≠ .aborted
  committed_imp_alive_committable :
    ∀ p, s.localState p = .committed → ∀ q ∈ s.alive, (s.localState q).isCommittable = true
  phase_collecting :
    s.phase = .collectingVotes → ∀ p, (s.localState p).isCommittable = false
  phase_preCommitting :
    s.phase = .preCommitting →
      (∀ q, votes q = .yes ∧ s.localState q ≠ .init) ∧ (∀ q, s.localState q ≠ .aborted)
  phase_committing :
    s.phase = .committing →
      (∀ q, votes q = .yes ∧ s.localState q ≠ .init) ∧
      (∀ q, s.localState q ≠ .aborted) ∧
      (∀ q ∈ s.alive, (s.localState q).isCommittable = true)
  phase_aborting :
    s.phase = .aborting →
      (∀ q, s.localState q ≠ .committed) ∧
      (∀ q ∈ s.alive, (s.localState q).isCommittable = false)

omit [DecidableEq P] in
private theorem threePCInvariant_start (c : P) :
    ThreePCInvariant votes (threePCStart P c) := by
  constructor <;> grind

private theorem threePCInvariant_step {s s' : ThreePCState P} {act : ThreePCAction P}
    (hinv : ThreePCInvariant votes s) (hstep : threePCStep? votes s act = some s') :
    ThreePCInvariant votes s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hinv
  cases act <;> dsimp only [threePCStep?] at hstep <;> split at hstep <;> cases hstep
  case startPreCommit.isTrue hg =>
    have hall (q : P) : s.localState q = .uncertain :=
      hg.2.2.2 q (hg.2.2.1.symm ▸ Finset.mem_univ q)
    constructor <;> grind
  case electBackup.isTrue b hg =>
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_⟩ <;>
      intro hph <;> unfold backupPhase at hph <;> split_ifs at hph with hab hcom hpre
    · rcases hpre with ⟨_, _, _⟩
      grind
    · rcases hcom with ⟨_, _, _⟩
      grind
    · rcases hab with ⟨_, _, _⟩
      grind
    · have halive_nc : ∀ q ∈ s.alive, (s.localState q).isCommittable = false := fun q hq => by
        cases hst : s.localState q <;> grind
      exact ⟨fun q hqc => by
        have := h5 q hqc b hg.2
        grind, halive_nc⟩
  all_goals constructor <;> grind

private theorem threePCInvariant_of_reachable {s : ThreePCState P}
    (hreach : ThreePCReachable coord₀ votes s) : ThreePCInvariant votes s :=
  hreach.elim fun _ hmtr => (threePCLts votes).mtrInv_of_trInv
    (fun _ _ _ hstep hinv => threePCInvariant_step hinv hstep) _ _ _ hmtr
    (threePCInvariant_start coord₀)

/-- Global-phase FSA step toward [Skeen1981], §4, Theorem 1 (p. 138), not the cited message-passing
`3PC` result (#7289): in every reachable configuration of `threePCLts` (across single-site phase
steps, fail-stop crashes, and survivor-polling backup failovers), if any operational site is
`.init` or `.uncertain`, then no site—operational or crashed—has decided `.commit`. -/
theorem threePC_no_uncertain_and_committed_globalPhase {s : ThreePCState P}
    (hreach : ThreePCReachable coord₀ votes s)
    (hunc : ∃ q ∈ s.alive, s.localState q = .init ∨ s.localState q = .uncertain) :
    ∀ p, s.decision p ≠ some .commit := fun p hp => by
  obtain ⟨q, hq_al, hq_st⟩ := hunc
  have := (threePCInvariant_of_reachable hreach).committed_imp_alive_committable p
    (ThreePCLocalState.decision_eq_some_commit_iff.mp hp) q hq_al
  grind

/-- Global-phase FSA step toward [Skeen1981], §§4–5 (pp. 138–141), not the cited message-passing
`3PC` result (#7289): in every reachable configuration of `threePCLts`, all decided sites
(operational or crashed) satisfy `UniformAgreement` (`AC1`). -/
theorem threePC_agreement_globalPhase {s : ThreePCState P}
    (hreach : ThreePCReachable coord₀ votes s) :
    UniformAgreement s.decision := fun p q d₁ d₂ hp hq => by
  have := (threePCInvariant_of_reachable hreach).committed_disjoint_aborted
  cases d₁ <;> cases d₂ <;> cases h₁ : s.localState p <;> cases h₂ : s.localState q <;> grind

/-- Global-phase FSA step toward [Skeen1981], §§4–5 (pp. 138–141), not the cited message-passing
`3PC` result (#7289): if any site voted `.no`, no site decides `.commit` in any reachable
configuration of `threePCLts` (`AC2`). -/
theorem threePC_abort_of_vote_no_globalPhase {s : ThreePCState P}
    (hreach : ThreePCReachable coord₀ votes s) :
    AbortValidity votes s.decision := fun ⟨p, hp⟩ q hq => by
  have := (threePCInvariant_of_reachable hreach).committable_all_yes q
    ((ThreePCLocalState.decision_eq_some_commit_iff.mp hq).symm ▸ rfl) p
  grind

/-! ### Crash-free batch execution helpers, `AC3`, and non-blocking backup termination -/

private def CrashFreeMTr (votes : P → Vote) (s₁ s₂ : ThreePCState P) : Prop :=
  ∃ tr, (∀ a ∈ tr, a.isCrashFree = true) ∧ (threePCLts votes).MTr s₁ tr s₂

private theorem CrashFreeMTr.step {s₁ s₂ s₃ : ThreePCState P} {a : ThreePCAction P}
    (ha : a.isCrashFree = true) (htr : threePCStep? votes s₁ a = some s₂)
    (hrest : CrashFreeMTr votes s₂ s₃) : CrashFreeMTr votes s₁ s₃ :=
  let ⟨tr, hcf, hmtr⟩ := hrest
  ⟨a :: tr, List.forall_mem_cons.mpr ⟨ha, hcf⟩, .stepL htr hmtr⟩

private theorem CrashFreeMTr.trans {s₁ s₂ s₃ : ThreePCState P}
    (h₁ : CrashFreeMTr votes s₁ s₂) (h₂ : CrashFreeMTr votes s₂ s₃) :
    CrashFreeMTr votes s₁ s₃ :=
  h₁.elim fun _ ⟨hcf₁, hm₁⟩ => h₂.elim fun _ ⟨hcf₂, hm₂⟩ =>
    ⟨_, List.forall_mem_append.mpr ⟨hcf₁, hcf₂⟩, hm₁.comp _ hm₂⟩

private theorem CrashFreeMTr.invariant {s₁ s₂ : ThreePCState P} (h : CrashFreeMTr votes s₁ s₂)
    (hinv : ThreePCInvariant votes s₁) : ThreePCInvariant votes s₂ :=
  let ⟨_, _, hm⟩ := h
  (threePCLts votes).mtrInv_of_trInv (fun _ _ _ hstep hi => threePCInvariant_step hi hstep) _ _ _
    hm hinv

/-- Generic crash-free sweep applying `actOf q` to every site `q ∈ R ⊆ s.alive` whose local state
satisfies `pred`, updating `R`'s local states to `target`. -/
private theorem crashFree_sweep {s : ThreePCState P} {actOf : P → ThreePCAction P}
    {pred : ThreePCLocalState → Prop} {target : P → ThreePCLocalState}
    (hcf_act : ∀ p, (actOf p).isCrashFree = true)
    (hstep_of : ∀ (q : P) (st : P → ThreePCLocalState), q ∈ s.alive → pred (st q) →
      threePCStep? votes { s with localState := st } (actOf q) =
        some { s with localState := Function.update st q (target q) }) :
    ∀ R : Finset P, R ⊆ s.alive →
      ∀ st : P → ThreePCLocalState, (∀ r ∈ R, pred (st r)) →
        CrashFreeMTr votes { s with localState := st }
          { s with localState := fun p => if p ∈ R then target p else st p } := by
  intro R
  induction R using Finset.induction_on with
  | empty => exact fun _ _ _ => ⟨[], by simp, .refl⟩
  | @insert q R hqR ih =>
    intro hsub st hst_R
    have hrest := ih (Finset.insert_subset_iff.mp hsub).2 (Function.update st q (target q))
      fun r hr => by
        have := hst_R r (by grind)
        grind
    rw [show (fun p => if p ∈ R then target p else Function.update st q (target q) p) =
        (fun p => if p ∈ insert q R then target p else st p) from funext fun p => by grind] at hrest
    exact .step (hcf_act q) (hstep_of q st (hsub (Finset.mem_insert_self q R))
      (hst_R q (Finset.mem_insert_self q R))) hrest

/-- Sweep all operational sites in `s.alive` whose local state satisfies `pred`. -/
private theorem crashFree_sweep_filter {s : ThreePCState P} {actOf : P → ThreePCAction P}
    {pred : ThreePCLocalState → Prop} [DecidablePred pred] {target : P → ThreePCLocalState}
    (hcf_act : ∀ p, (actOf p).isCrashFree = true)
    (hstep_of : ∀ (q : P) (st : P → ThreePCLocalState), q ∈ s.alive → pred (st q) →
      threePCStep? votes { s with localState := st } (actOf q) =
        some { s with localState := Function.update st q (target q) }) :
    CrashFreeMTr votes s
      { s with localState := fun p =>
          if p ∈ s.alive ∧ pred (s.localState p) then target p else s.localState p } := by
  simpa [Finset.mem_filter] using crashFree_sweep (s := s) (votes := votes) hcf_act hstep_of
    (s.alive.filter fun p => pred (s.localState p)) (Finset.filter_subset _ _) s.localState
    fun _ hr => (Finset.mem_filter.mp hr).2

/-- Sweep `{p ∈ s.alive | pred (s.localState p)}` when every operational site outside that filter
already equals `dst`, yielding unanimous `dst` across `s.alive`. -/
private theorem crashFree_sweep_alive_to {s : ThreePCState P} {actOf : P → ThreePCAction P}
    {pred : ThreePCLocalState → Prop} {dst : ThreePCLocalState}
    (hcf_act : ∀ p, (actOf p).isCrashFree = true)
    (hstep_of : ∀ (q : P) (st : P → ThreePCLocalState), q ∈ s.alive → pred (st q) →
      threePCStep? votes { s with localState := st } (actOf q) =
        some { s with localState := Function.update st q dst })
    (halive_exhaust : ∀ p ∈ s.alive, ¬ pred (s.localState p) → s.localState p = dst) :
    CrashFreeMTr votes s
      { s with localState := fun p => if p ∈ s.alive then dst else s.localState p } := by
  classical
  have hcf := crashFree_sweep_filter (votes := votes) (target := fun _ => dst) hcf_act hstep_of
  rwa [show (fun p => if p ∈ s.alive ∧ pred (s.localState p) then dst else s.localState p) =
      (fun p => if p ∈ s.alive then dst else s.localState p) from funext fun p => by grind] at hcf

private theorem crashFree_castVotes {s : ThreePCState P} (hph : s.phase = .collectingVotes) :
    CrashFreeMTr votes s
      { s with localState := fun p =>
          if p ∈ s.alive ∧ s.localState p = .init then
            (if votes p = .yes then .uncertain else .aborted)
          else s.localState p } :=
  crashFree_sweep_filter (actOf := .castVote) (pred := (· = .init)) (fun _ => rfl)
    fun q st hq_al hq_init => by simp [threePCStep?, hq_al, hph, hq_init]

/-- Complete an active `.committing` phase (under `ThreePCInvariant`) into unanimous `.committed`
across `s.alive`. -/
private theorem crashFree_finish_from_committing {s : ThreePCState P}
    (hinv : ThreePCInvariant votes s) (hc : s.coord ∈ s.alive) (hph : s.phase = .committing) :
    CrashFreeMTr votes s
      { s with localState := fun p => if p ∈ s.alive then .committed else s.localState p } :=
  crashFree_sweep_alive_to (actOf := .stepCommit) (pred := (· = .preCommitted)) (fun _ => rfl)
    (fun q st hq_al hq_pre => by rw [threePCStep?, ite_eq_left ⟨hc, hq_al, hph, hq_pre⟩])
    fun p hpal hnpre => by
      have := (hinv.phase_committing hph).2.2 p hpal
      cases hstp : s.localState p <;> grind

/-- Complete an active `.aborting` phase (under `ThreePCInvariant`) into unanimous `.aborted`
across `s.alive`. -/
private theorem crashFree_finish_from_aborting {s : ThreePCState P}
    (hinv : ThreePCInvariant votes s) (hc : s.coord ∈ s.alive) (hph : s.phase = .aborting) :
    CrashFreeMTr votes s
      { s with localState := fun p => if p ∈ s.alive then .aborted else s.localState p } :=
  crashFree_sweep_alive_to (actOf := .stepAbort)
    (pred := fun st => st = .init ∨ st = .uncertain) (fun _ => rfl)
    (fun q st hq_al hq_iu => by rw [threePCStep?, ite_eq_left ⟨hc, hq_al, hph, hq_iu⟩])
    fun p hpal hniu => by
      have := (hinv.phase_aborting hph).2 p hpal
      cases hstp : s.localState p <;> grind

/-- Complete an active `.preCommitting` phase (under `ThreePCInvariant`) into unanimous `.committed`
across `s.alive` by sweeping `.uncertain` sites to `.preCommitted`, stepping `finishPreCommit`, and
completing Phase 3 via `crashFree_finish_from_committing`. -/
private theorem crashFree_finish_from_preCommitting {s : ThreePCState P}
    (hinv : ThreePCInvariant votes s) (hc : s.coord ∈ s.alive) (hph : s.phase = .preCommitting) :
    CrashFreeMTr votes s
      { s with
        phase := .committing
        localState := fun p => if p ∈ s.alive then .committed else s.localState p } := by
  obtain ⟨hyes_ni, hnab⟩ := hinv.phase_preCommitting hph
  let st₁ : P → ThreePCLocalState := fun p =>
    if p ∈ s.alive ∧ s.localState p = .uncertain then .preCommitted else s.localState p
  have hcf₁ := crashFree_sweep_filter (votes := votes) (actOf := .stepPreCommit)
    (pred := (· = .uncertain)) (target := fun _ => .preCommitted) (fun _ => rfl)
    fun q st hq_al hq_unc => by rw [threePCStep?, ite_eq_left ⟨hc, hq_al, hph, hq_unc⟩]
  have hinv₁ : ThreePCInvariant votes { s with localState := st₁ } := hcf₁.invariant hinv
  have hstep_fin : threePCStep? votes { s with localState := st₁ } .finishPreCommit = some
      { s with phase := .committing, localState := Function.update st₁ s.coord .committed } := by
    rw [threePCStep?, ite_eq_left ⟨hc, hph, (hinv₁.phase_preCommitting hph).2 s.coord,
      fun q hq => by cases hstq : s.localState q <;> grind⟩]
  have hcf₂ := crashFree_finish_from_committing (threePCInvariant_step hinv₁ hstep_fin) hc rfl
  refine hcf₁.trans (.step rfl hstep_fin ?_)
  convert hcf₂ using 2
  funext p
  grind

/-- Complete any non-`.collectingVotes` active phase (`.preCommitting`, `.committing`, or
`.aborting`) across `s.alive`. -/
private theorem crashFree_finish_nonCollecting {s : ThreePCState P}
    (hinv : ThreePCInvariant votes s) (hc : s.coord ∈ s.alive)
    (hph : s.phase ≠ .collectingVotes) :
    CrashFreeMTr votes s
      { s with
        phase := if s.phase = .aborting then .aborting else .committing
        localState := fun p =>
          if p ∈ s.alive then (if s.phase = .aborting then .aborted else .committed)
          else s.localState p } := by
  cases hp : s.phase with
  | collectingVotes => exact absurd hp hph
  | preCommitting => simpa [hp] using crashFree_finish_from_preCommitting hinv hc hp
  | committing => simpa [hp] using crashFree_finish_from_committing hinv hc hp
  | aborting => simpa [hp] using crashFree_finish_from_aborting hinv hc hp

/-- From a `.collectingVotes` state where all sites are alive and `.uncertain`, run
`startPreCommit` and finish into unanimous `.committed`. -/
private theorem crashFree_startPreCommit_finish {s : ThreePCState P}
    (hinv : ThreePCInvariant votes s) (hc : s.coord ∈ s.alive) (hph : s.phase = .collectingVotes)
    (hal : s.alive = Finset.univ) (hunc : ∀ q ∈ s.alive, s.localState q = .uncertain) :
    CrashFreeMTr votes s
      { s with phase := .committing, localState := fun _ => .committed } := by
  have hstep_pre : threePCStep? votes s .startPreCommit = some
      { s with
        phase := .preCommitting
        localState := Function.update s.localState s.coord .preCommitted } := by
    rw [threePCStep?, ite_eq_left ⟨hc, hph, hal, hunc⟩]
  simpa [hal] using CrashFreeMTr.step rfl hstep_pre
    (crashFree_finish_from_preCommitting (threePCInvariant_step hinv hstep_pre) hc rfl)

/-- Global-phase FSA step toward [Skeen1981], §5, Figure 7 (p. 140), not the cited message-passing
`3PC` result (#7289): when all sites vote `.yes`, `threePCLts` admits a crash-free execution from
`threePCStart P coord₀` reaching `AllDecided s.decision .commit` with `s.alive = Finset.univ`
(`AC3`). -/
theorem threePC_failureFree_commit_globalPhase (coord₀ : P) (hyes : ∀ p, votes p = .yes) :
    ∃ tr s, (∀ a ∈ tr, a.isCrashFree = true) ∧
      (threePCLts votes).MTr (threePCStart P coord₀) tr s ∧
      AllDecided s.decision .commit ∧ s.alive = Finset.univ := by
  have hcf₁ : CrashFreeMTr votes (threePCStart P coord₀)
      { threePCStart P coord₀ with localState := fun _ => .uncertain } := by
    simpa [threePCStart, hyes] using
      crashFree_castVotes (votes := votes) (s := threePCStart P coord₀) rfl
  obtain ⟨tr, hcf, hmtr⟩ := hcf₁.trans (crashFree_startPreCommit_finish
    (hcf₁.invariant (threePCInvariant_start coord₀)) (Finset.mem_univ _) rfl rfl fun _ _ => rfl)
  exact ⟨tr, _, hcf, hmtr, fun _ => rfl, rfl⟩

/-- Global-phase FSA and survivor-polling step toward [Skeen1981], pp. 140–141, not the cited
message-passing Central Site Termination Protocol result (#7289): from any reachable configuration
`s` with `s.coord ∉ s.alive` and `b ∈ s.alive`, electing `b` via `backupPhase` and sweeping
`s.alive` reaches `threePCTerminate b s` along a crash-free `threePCLts` trace, deciding
unanimously across `s.alive` while preserving `UniformAgreement` and `AbortValidity`. -/
theorem threePCTerminate_mTr_globalPhase {s : ThreePCState P}
    (hreach : ThreePCReachable coord₀ votes s) (hcrashed : s.coord ∉ s.alive) {b : P}
    (hb : b ∈ s.alive) :
    ∃ tr d, (∀ a ∈ tr, a.isCrashFree = true) ∧
      (threePCLts votes).MTr s tr (threePCTerminate b s) ∧
      OperationalDecided s.alive (threePCTerminate b s).decision d ∧
      UniformAgreement (threePCTerminate b s).decision ∧
      AbortValidity votes (threePCTerminate b s).decision := by
  have hstep_el : threePCStep? votes s (.electBackup b) =
      some { s with coord := b, phase := backupPhase s.alive s.localState } := by
    rw [threePCStep?, ite_eq_left ⟨hcrashed, hb⟩]
  have hne : backupPhase s.alive s.localState ≠ .collectingVotes := by
    unfold backupPhase
    split_ifs <;> decide
  obtain ⟨tr, hcf, hmtr⟩ : CrashFreeMTr votes s (threePCTerminate b s) :=
    .step rfl hstep_el (by
      have hfin := crashFree_finish_nonCollecting
        (threePCInvariant_of_reachable (LTS.CanReach.stepR hreach hstep_el)) hb hne
      unfold threePCTerminate
      cases h : backupPhase s.alive s.localState <;>
        first | exact absurd h hne | simpa [h] using hfin)
  have hreach_fin : ThreePCReachable coord₀ votes (threePCTerminate b s) :=
    LTS.CanReach.trans hreach ⟨tr, hmtr⟩
  exact ⟨tr, if backupPhase s.alive s.localState = .aborting then .abort else .commit, hcf, hmtr,
    fun p hp => by cases h : backupPhase s.alive s.localState <;> grind,
    threePC_agreement_globalPhase hreach_fin, threePC_abort_of_vote_no_globalPhase hreach_fin⟩

/-- A crash-free run from reachable `s` that keeps `s.alive` and decides `d` on it witnesses
survivor termination. -/
private theorem threePC_termination_of_crashFree {s s' : ThreePCState P}
    (hreach : ThreePCReachable coord₀ votes s) (hcf : CrashFreeMTr votes s s')
    (halive : s'.alive = s.alive) (d : Decision) (hdec : OperationalDecided s.alive s'.decision d) :
    ∃ tr s' d, (∀ a ∈ tr, a.isCrashFree = true) ∧ (threePCLts votes).MTr s tr s' ∧
      s'.alive = s.alive ∧ OperationalDecided s.alive s'.decision d ∧
      UniformAgreement s'.decision ∧ AbortValidity votes s'.decision :=
  let ⟨tr, hcf, hmtr⟩ := hcf
  have hreach' := LTS.CanReach.trans hreach ⟨tr, hmtr⟩
  ⟨tr, s', d, hcf, hmtr, halive, hdec, threePC_agreement_globalPhase hreach',
    threePC_abort_of_vote_no_globalPhase hreach'⟩

/-- Global-phase FSA and survivor-polling step toward [Skeen1981], §§4–5 (pp. 138–141), not the
cited message-passing `3PC` result (#7289): from every reachable configuration `s` of `threePCLts`
(after arbitrary recursive primary and backup coordinator crashes) with `s.alive.Nonempty`, there
is a crash-free `threePCLts` execution among `s.alive` reaching unanimous survivor termination
satisfying `UniformAgreement` and `AbortValidity`. -/
theorem threePC_nonblocking_termination_globalPhase {s : ThreePCState P}
    (hreach : ThreePCReachable coord₀ votes s) (halive : s.alive.Nonempty) :
    ∃ tr s' d, (∀ a ∈ tr, a.isCrashFree = true) ∧
      (threePCLts votes).MTr s tr s' ∧
      s'.alive = s.alive ∧
      OperationalDecided s.alive s'.decision d ∧
      UniformAgreement s'.decision ∧
      AbortValidity votes s'.decision := by
  by_cases hc : s.coord ∈ s.alive
  · have hinv := threePCInvariant_of_reachable hreach
    by_cases hph : s.phase = .collectingVotes
    · have hcf₀ := crashFree_castVotes (votes := votes) hph
      let st₁ : P → ThreePCLocalState := fun p =>
        if p ∈ s.alive ∧ s.localState p = .init then
          (if votes p = .yes then .uncertain else .aborted)
        else s.localState p
      let s₁ : ThreePCState P := { s with localState := st₁ }
      have hinv₁ := hcf₀.invariant hinv
      by_cases hall_ok : s.alive = Finset.univ ∧ ∀ q ∈ s.alive, s₁.localState q = .uncertain
      · exact threePC_termination_of_crashFree hreach
          (hcf₀.trans (crashFree_startPreCommit_finish hinv₁ hc hph hall_ok.1 hall_ok.2))
          rfl .commit fun _ _ => rfl
      · have hstep_ab : threePCStep? votes s₁ .primaryAbort =
            some { s₁ with
              phase := .aborting
              localState := Function.update s₁.localState s.coord .aborted } := by
          have := hinv₁.phase_collecting hph
          have hab : s.alive ≠ Finset.univ ∨ ∃ q, s₁.localState q = .aborted := by
            by_contra! h
            refine hall_ok ⟨h.1, fun q hq => ?_⟩
            have := And.intro (this q) (h.2 q)
            cases hst : s.localState q <;> grind
          have hc_nc : ¬(s₁.localState s.coord).isCommittable = true := by
            have := this s.coord
            grind
          rw [threePCStep?, ite_eq_left ⟨hc, hph, hc_nc, hab⟩]
        exact threePC_termination_of_crashFree hreach (hcf₀.trans (.step rfl hstep_ab
          (crashFree_finish_from_aborting (threePCInvariant_step hinv₁ hstep_ab) hc rfl)))
          rfl .abort fun p hp => by grind
    · exact threePC_termination_of_crashFree hreach (crashFree_finish_nonCollecting hinv hc hph)
        rfl (if s.phase = .aborting then .abort else .commit) fun p hp => by grind
  · obtain ⟨b, hb⟩ := halive
    obtain ⟨tr, d, hcf, hmtr, hdec, hagr, hval⟩ := threePCTerminate_mTr_globalPhase hreach hc hb
    exact ⟨tr, _, d, hcf, hmtr,
      by cases backupPhase s.alive s.localState <;> grind, hdec, hagr, hval⟩

end ThreePCSafety

end Cslib.Distributed.AtomicCommit
