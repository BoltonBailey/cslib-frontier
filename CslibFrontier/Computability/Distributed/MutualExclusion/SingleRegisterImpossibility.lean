/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
import CslibFrontier.Foundations.Semantics.LTS.PartialStep

/-!
# Single-Register Covering-Write Mutual Exclusion Impossibility

This module formalizes deterministic asynchronous multi-writer atomic read/write register protocols
(`MutexProtocol P Reg Val State`, with `.remainder`, `.trying`, `.cs`, and `.exit` regions in
`MutexSection`) and proves the 1-register covering-write base step
(`not_deadlockFreeMutex_of_single_register`) toward [BurnsLynch1993], Theorem 5.1 (p. 177).

Here `MutexProtocol.EntryProgress` asks for some process to reach `.cs` from an initially trying
state under `MutexProtocol.WeakFair` (scheduling `.trying` and `.exit`) and
`MutexProtocol.CSEventuallyExits`, whereas [BurnsLynch1993] (§§2–3, pp. 173–175) asks for a region
change in each nonnull fair history. The proof handles `Fintype.card Reg ≤ 1` (`2 ≤ Fintype.card P`)
via one blind write overwriting another process's writes (specializing Lemma 5.2's
indistinguishability replay and Lemma 5.4's covering-write argument, pp. 177, 180); the full
`Fintype.card P ≤ Fintype.card Reg` bound stays open under #7296.

## Main definitions

* `Cslib.Distributed.MutualExclusion.MutexSection`,
  `Cslib.Distributed.MutualExclusion.RegStep`,
  `Cslib.Distributed.MutualExclusion.MutexProtocol`,
  `Cslib.Distributed.MutualExclusion.MutexConfig`,
  `Cslib.Distributed.MutualExclusion.MutexAction`: general deterministic asynchronous atomic
  read/write register mutual-exclusion protocols and their `Cslib.LTS` semantics
  (`MutuallyExclusive`, `WeakFair`, `CSEventuallyExits`, and `EntryProgress`). The impossibility
  proof needs mutual exclusion and entry progress.

## Main results

* `Cslib.Distributed.MutualExclusion.not_deadlockFreeMutex_of_single_register`: Single-Register
  Impossibility Step toward [BurnsLynch1993], Theorem 5.1 (#7296) — for `2 ≤ Fintype.card P` and
  `Fintype.card Reg ≤ 1`, no `MutexProtocol P Reg Val State` has both mutual exclusion and
  entry progress.

## References

* [J. E. Burns, N. A. Lynch, *Bounds on Shared Memory for Mutual Exclusion*][BurnsLynch1993]
-/

public section

namespace Cslib.Distributed.MutualExclusion

open Cslib Cslib.ωSequence

/-- Standard four-phase section partition of a shared-memory mutual-exclusion process. -/
inductive MutexSection where
  /-- Noncritical remainder section. -/
  | remainder
  /-- Entry / doorway / waiting section trying to enter `cs`. -/
  | trying
  /-- Critical section (`CS`). -/
  | cs
  /-- Exit protocol resetting shared variables before returning to `remainder`. -/
  | exit
  deriving @[expose] DecidableEq

/-- Elementary atomic step of a process over multi-writer atomic read/write registers `Reg` with
value domain `Val` (no read-modify-write primitives). -/
inductive RegStep (Reg Val State : Type*) where
  /-- Internal local transition neither reading nor writing shared memory. -/
  | localStep (next : State)
  /-- Atomic read of shared register `r`, branching to `cont v` on observed value `v`. -/
  | read (r : Reg) (cont : Val → State)
  /-- Atomic blind write `r := val`, transitioning to local state `next`. -/
  | write (r : Reg) (val : Val) (next : State)

namespace RegStep

/-- Whether `st'` is a possible successor local state of a `RegStep`. -/
@[expose]
def NextState {Reg Val State : Type*} : RegStep Reg Val State → State → Prop
  | .localStep next, st' => st' = next
  | .read _ cont, st' => ∃ v, cont v = st'
  | .write _ _ next, st' => st' = next

/-- Whether a `RegStep` is a shared-register write. -/
@[expose]
def isWrite {Reg Val State : Type*} : RegStep Reg Val State → Bool
  | .write _ _ _ => true
  | .localStep _ | .read _ _ => false

end RegStep

/-- General deterministic asynchronous mutual-exclusion protocol over processes `P`, atomic
multi-writer read/write registers `Reg` with values in `Val`, and local process states `State`. -/
structure MutexProtocol (P Reg Val State : Type*) where
  /-- Initial contents of shared registers. -/
  initMem : Reg → Val
  /-- Initial local state of each process. -/
  initLocal : P → State
  /-- Section classification (`remainder`, `trying`, `cs`, `exit`) of a process's local state. -/
  sectionOf : P → State → MutexSection
  /-- Invocation transition when `p` leaves `.remainder` to acquire the lock. -/
  enterTrying : P → State → State
  /-- Deterministic protocol step of `p` while in `.trying` or `.exit`. -/
  step : P → State → RegStep Reg Val State
  /-- Environment transition when `p` leaves `.cs` into `.exit` or `.remainder`. -/
  exitCS : P → State → State
  /-- An exit event really leaves the critical section. -/
  exitCS_section : ∀ p st, sectionOf p st = .cs →
    sectionOf p (exitCS p st) = .exit ∨ sectionOf p (exitCS p st) = .remainder
  /-- Every process starts in `.remainder`. -/
  init_remainder : ∀ p, sectionOf p (initLocal p) = .remainder
  /-- Leaving `.remainder` places `p` into `.trying` or `.cs`. -/
  enterTrying_section : ∀ p st, sectionOf p st = .remainder →
    sectionOf p (enterTrying p st) = .trying ∨ sectionOf p (enterTrying p st) = .cs
  /-- A trying step keeps `p` in `.trying` or enters `.cs` (never silently aborting to
  `.remainder` or `.exit` without first entering `.cs`). -/
  trying_step_section : ∀ p st, sectionOf p st = .trying →
    ∀ st', (step p st).NextState st' →
      sectionOf p st' = .trying ∨ sectionOf p st' = .cs

/-- Global configuration of a `MutexProtocol`: shared register memory and local process states. -/
@[ext]
structure MutexConfig (P Reg Val State : Type*) where
  /-- Shared register contents. -/
  mem : Reg → Val
  /-- Local state of each process. -/
  localState : P → State

instance {P Reg Val State : Type*}
    [Fintype P] [Fintype Reg] [DecidableEq Val] [DecidableEq State] :
    DecidableEq (MutexConfig P Reg Val State) :=
  fun a b =>
    decidable_of_iff
      ((∀ r, a.mem r = b.mem r) ∧ (∀ p, a.localState p = b.localState p))
      ⟨fun ⟨hm, hl⟩ => MutexConfig.ext (funext hm) (funext hl),
        fun h => h ▸ ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- Transition labels of a `MutexProtocol` LTS. -/
inductive MutexAction (P : Type*) where
  /-- Process `p` leaves `.remainder` via `enterTrying`. -/
  | enter (p : P)
  /-- Active process `p` (in `.trying` or `.exit`) executes one atomic `RegStep`. -/
  | step (p : P)
  /-- Process `p` leaves `.cs` via `exitCS`. -/
  | exit (p : P)
  /-- Stuttering step preserving the configuration. -/
  | stutter
  deriving @[expose] DecidableEq

namespace MutexConfig

variable {P Reg Val State : Type*}

/-- Process `p` is in its critical section under `π`. -/
@[expose]
def inCS (c : MutexConfig P Reg Val State) (π : MutexProtocol P Reg Val State) (p : P) : Prop :=
  π.sectionOf p (c.localState p) = .cs

/-- Process `p` is in its trying section under `π`. -/
@[expose]
def isTrying (c : MutexConfig P Reg Val State) (π : MutexProtocol P Reg Val State) (p : P) : Prop :=
  π.sectionOf p (c.localState p) = .trying

/-- Process `p` has an active protocol step enabled (`.trying` or `.exit`). -/
@[expose]
def isActive (c : MutexConfig P Reg Val State) (π : MutexProtocol P Reg Val State) (p : P) : Prop :=
  π.sectionOf p (c.localState p) = .trying ∨ π.sectionOf p (c.localState p) = .exit

instance (c : MutexConfig P Reg Val State) (π : MutexProtocol P Reg Val State) (p : P) :
    Decidable (c.inCS π p) :=
  inferInstanceAs (Decidable (π.sectionOf p (c.localState p) = MutexSection.cs))

instance (c : MutexConfig P Reg Val State) (π : MutexProtocol P Reg Val State) (p : P) :
    Decidable (c.isTrying π p) :=
  inferInstanceAs (Decidable (π.sectionOf p (c.localState p) = MutexSection.trying))

instance (c : MutexConfig P Reg Val State) (π : MutexProtocol P Reg Val State) (p : P) :
    Decidable (c.isActive π p) :=
  inferInstanceAs
    (Decidable
      (π.sectionOf p (c.localState p) = MutexSection.trying ∨
        π.sectionOf p (c.localState p) = MutexSection.exit))

end MutexConfig

namespace MutexProtocol

variable {P Reg Val State : Type*}

/-- Initial configuration `(initMem, initLocal)` of `π`. -/
@[expose]
def initConfig (π : MutexProtocol P Reg Val State) : MutexConfig P Reg Val State where
  mem := π.initMem
  localState := π.initLocal

/-- Execute `p`'s atomic `RegStep` on configuration `c`. -/
@[expose]
def execRegStep [DecidableEq P] [DecidableEq Reg]
    (π : MutexProtocol P Reg Val State) (c : MutexConfig P Reg Val State) (p : P) :
    MutexConfig P Reg Val State :=
  match π.step p (c.localState p) with
  | .localStep next =>
    { c with localState := Function.update c.localState p next }
  | .read r cont =>
    { c with localState := Function.update c.localState p (cont (c.mem r)) }
  | .write r val next =>
    { mem := Function.update c.mem r val
      localState := Function.update c.localState p next }

/-- Computable single-step transition evaluator for `π`. -/
@[expose]
def step? [DecidableEq P] [DecidableEq Reg]
    (π : MutexProtocol P Reg Val State) (c : MutexConfig P Reg Val State) (μ : MutexAction P) :
    Option (MutexConfig P Reg Val State) :=
  match μ with
  | .enter p =>
    if π.sectionOf p (c.localState p) = .remainder then
      some
        { c with localState := Function.update c.localState p (π.enterTrying p (c.localState p)) }
    else none
  | .step p =>
    if c.isActive π p then
      some (π.execRegStep c p)
    else none
  | .exit p =>
    if c.inCS π p then
      some { c with localState := Function.update c.localState p (π.exitCS p (c.localState p)) }
    else none
  | .stutter => some c

/-- Computable multi-step trace evaluator for `π.step?`. -/
@[expose]
def stepTrace? [DecidableEq P] [DecidableEq Reg]
    (π : MutexProtocol P Reg Val State) (c : MutexConfig P Reg Val State)
    (μs : List (MutexAction P)) : Option (MutexConfig P Reg Val State) :=
  μs.foldlM π.step? c

/-- Labelled transition system of `π`. -/
@[expose]
def lts [DecidableEq P] [DecidableEq Reg] (π : MutexProtocol P Reg Val State) :
    LTS (MutexConfig P Reg Val State) (MutexAction P) where
  Tr c μ c' := π.step? c μ = some c'

theorem stepTrace?_eq_some_iff [DecidableEq P] [DecidableEq Reg]
    (π : MutexProtocol P Reg Val State) {c c' : MutexConfig P Reg Val State}
    {μs : List (MutexAction P)} :
    π.stepTrace? c μs = some c' ↔ π.lts.MTr c μs c' :=
  LTS.foldlM_eq_some_iff_mTr π.step? c c' μs

/-- Reachability from `π.initConfig` in `π.lts`. -/
@[expose]
def Reachable [DecidableEq P] [DecidableEq Reg]
    (π : MutexProtocol P Reg Val State) (c : MutexConfig P Reg Val State) : Prop :=
  π.lts.CanReach π.initConfig c

theorem Reachable.init [DecidableEq P] [DecidableEq Reg] (π : MutexProtocol P Reg Val State) :
    π.Reachable π.initConfig :=
  LTS.CanReach.refl π.lts π.initConfig

theorem Reachable.step_tr [DecidableEq P] [DecidableEq Reg] {π : MutexProtocol P Reg Val State}
    {c c' : MutexConfig P Reg Val State} {μ : MutexAction P}
    (hr : π.Reachable c) (htr : π.lts.Tr c μ c') : π.Reachable c' := by
  obtain ⟨μs, hmtr⟩ := hr
  exact ⟨μs ++ [μ], hmtr.stepR π.lts htr⟩

theorem Reachable.mTr [DecidableEq P] [DecidableEq Reg] {π : MutexProtocol P Reg Val State}
    {c c' : MutexConfig P Reg Val State} {μs : List (MutexAction P)}
    (hr : π.Reachable c) (hmtr : π.lts.MTr c μs c') : π.Reachable c' := by
  obtain ⟨μs₀, hmtr₀⟩ := hr
  exact ⟨μs₀ ++ μs, hmtr₀.comp π.lts hmtr⟩

/-- **Mutual Exclusion**: in every reachable configuration, at most one process is in `.cs`. -/
@[expose]
def MutuallyExclusive [DecidableEq P] [DecidableEq Reg]
    (π : MutexProtocol P Reg Val State) : Prop :=
  ∀ c, π.Reachable c → ∀ p q, c.inCS π p → c.inCS π q → p = q

/-- Weak step fairness for active processes (`.trying` or `.exit`); processes in `.remainder` may
remain quiescent indefinitely. -/
@[expose]
def WeakFair (π : MutexProtocol P Reg Val State)
    (ss : ωSequence (MutexConfig P Reg Val State)) (μs : ωSequence (MutexAction P)) : Prop :=
  ∀ p i, (∀ k ≥ i, (ss k).isActive π p) → ∃ k ≥ i, μs k = .step p

/-- Every process entering `.cs` eventually exits `.cs`. -/
@[expose]
def CSEventuallyExits (π : MutexProtocol P Reg Val State)
    (ss : ωSequence (MutexConfig P Reg Val State)) (μs : ωSequence (MutexAction P)) : Prop :=
  ∀ p i, (ss i).inCS π p → ∃ k ≥ i, μs k = .exit p

/-- The environment's exit guarantee on an execution gives genuine nonmembership in the
critical section at some later state. -/
theorem CSEventuallyExits.eventually_not_inCS [DecidableEq P] [DecidableEq Reg]
    {π : MutexProtocol P Reg Val State} {ss : ωSequence (MutexConfig P Reg Val State)}
    {μs : ωSequence (MutexAction P)} (h : π.CSEventuallyExits ss μs)
    (hexec : π.lts.OmegaExecution ss μs) {p : P} {i : ℕ} (hi : (ss i).inCS π p) :
    ∃ j > i, ¬ (ss j).inCS π p := by
  obtain ⟨k, hk, hact⟩ := h p i hi
  refine ⟨k + 1, Nat.lt_succ_of_le hk, ?_⟩
  have htr : π.step? (ss k) (μs k) = some (ss (k + 1)) := hexec k
  rw [hact] at htr
  simp only [step?, Option.ite_none_right_eq_some, Option.some.injEq] at htr
  obtain ⟨hcs, hnext⟩ := htr
  rw [← hnext]
  simp only [MutexConfig.inCS, Function.update_self]
  rcases π.exitCS_section p _ hcs with hx | hx <;> simp [hx]

/-- **Entry progress** (critical-section entry from an initially trying state): in every infinite
execution from a reachable configuration with at least one trying process, assuming `WeakFair`
(scheduling active processes in `.trying` or `.exit`) and `CSEventuallyExits`, some process
eventually reaches `.cs` (`∃ k q, (ss k).inCS π q`).

Whereas [BurnsLynch1993] (§3, pp. 174–175) defines global progress as some process changing regions
in each nonnull fair history (stepping every process outside `.remainder`), this predicate asks for
some process to reach `.cs` from an initially trying state under `WeakFair` and
`CSEventuallyExits`. -/
@[expose]
def EntryProgress [DecidableEq P] [DecidableEq Reg] (π : MutexProtocol P Reg Val State) : Prop :=
  ∀ ss μs, π.Reachable (ss 0) → π.lts.OmegaExecution ss μs →
    π.WeakFair ss μs → π.CSEventuallyExits ss μs →
    (∃ p, (ss 0).isTrying π p) → ∃ k q, (ss k).inCS π q

end MutexProtocol

/-! ### Covering-write proof of the single-register impossibility step -/

section SingleRegisterImpossibility

variable {P Reg Val State : Type*} [DecidableEq P] [DecidableEq Reg]

/-- Iterate `k` solo `execRegStep` transitions of process `p` from `c`. -/
private def soloIter (π : MutexProtocol P Reg Val State) (p : P) :
    ℕ → MutexConfig P Reg Val State → MutexConfig P Reg Val State
  | 0, c => c
  | k + 1, c => soloIter π p k (π.execRegStep c p)

private theorem soloIter_succ_right (π : MutexProtocol P Reg Val State) (p : P) :
    ∀ k (c : MutexConfig P Reg Val State),
      soloIter π p (k + 1) c = π.execRegStep (soloIter π p k c) p
  | 0, _ => rfl
  | k + 1, c => soloIter_succ_right π p k (π.execRegStep c p)

private theorem soloIter_add (π : MutexProtocol P Reg Val State) (p : P) :
    ∀ m n (c : MutexConfig P Reg Val State),
      soloIter π p (m + n) c = soloIter π p n (soloIter π p m c)
  | 0, _, _ => by simp [soloIter]
  | m + 1, n, c => by
    rw [Nat.succ_add]
    exact soloIter_add π p m n (π.execRegStep c p)

private theorem execRegStep_nextState (π : MutexProtocol P Reg Val State)
    (c : MutexConfig P Reg Val State) (p : P) :
    (π.step p (c.localState p)).NextState ((π.execRegStep c p).localState p) := by
  unfold MutexProtocol.execRegStep
  cases hst : π.step p (c.localState p) with
  | localStep next => simp [RegStep.NextState]
  | read r cont => exact ⟨c.mem r, by simp⟩
  | write r val next => simp [RegStep.NextState]

private theorem execRegStep_other {π : MutexProtocol P Reg Val State}
    {c : MutexConfig P Reg Val State} {p q : P} (hq : q ≠ p) :
    (π.execRegStep c p).localState q = c.localState q := by
  unfold MutexProtocol.execRegStep
  cases π.step p (c.localState p) <;> simp [Function.update_of_ne hq]

private theorem execRegStep_mem_of_not_write {π : MutexProtocol P Reg Val State}
    {c : MutexConfig P Reg Val State} {p : P}
    (hnw : (π.step p (c.localState p)).isWrite = false) :
    (π.execRegStep c p).mem = c.mem := by
  unfold MutexProtocol.execRegStep
  cases h : π.step p (c.localState p) <;> simp_all [RegStep.isWrite]

private theorem soloIter_mem_of_no_write (π : MutexProtocol P Reg Val State) (p : P) :
    ∀ m (c : MutexConfig P Reg Val State),
      (∀ i < m, (π.step p ((soloIter π p i c).localState p)).isWrite = false) →
      (soloIter π p m c).mem = c.mem
  | 0, _, _ => rfl
  | m + 1, c, hnw => by
    rw [soloIter_succ_right, execRegStep_mem_of_not_write (hnw m (Nat.lt_succ_self m))]
    exact soloIter_mem_of_no_write π p m c (fun i hi => hnw i (Nat.lt_succ_of_lt hi))

private theorem execRegStep_congr {π : MutexProtocol P Reg Val State}
    {a b : MutexConfig P Reg Val State} {p : P}
    (hmem : a.mem = b.mem) (hloc : a.localState p = b.localState p) :
    (π.execRegStep a p).mem = (π.execRegStep b p).mem ∧
      (π.execRegStep a p).localState p = (π.execRegStep b p).localState p := by
  unfold MutexProtocol.execRegStep
  rw [hloc, hmem]
  cases π.step p (b.localState p) <;> simp

/-- Solo steps of `p` leave every other process's local state unchanged. -/
private theorem soloIter_other (π : MutexProtocol P Reg Val State) (p : P) {q : P} (hq : q ≠ p) :
    ∀ k (c : MutexConfig P Reg Val State), (soloIter π p k c).localState q = c.localState q
  | 0, _ => rfl
  | k + 1, _ => (soloIter_other π p hq k _).trans (execRegStep_other hq)

/-- A process trying at `c` that does not enter `.cs` during its first `m` solo steps is still
trying after them. -/
private theorem soloIter_isTrying {π : MutexProtocol P Reg Val State} {p : P}
    {c : MutexConfig P Reg Val State} (htry : c.isTrying π p) :
    ∀ m, (∀ j < m, ¬ (soloIter π p (j + 1) c).inCS π p) → (soloIter π p m c).isTrying π p
  | 0, _ => htry
  | m + 1, hcs => by
    have ih := soloIter_isTrying htry m fun j hj => hcs j (by omega)
    have hm := hcs m (by omega)
    rw [soloIter_succ_right] at hm ⊢
    exact (π.trying_step_section p _ ih _ (execRegStep_nextState π _ p)).resolve_right hm

/-- Replaying `k` solo steps of `p` from a configuration `b` that agrees with `a` on `mem` and
`localState p`, when `a`'s `k` solo steps stay in `.trying`, produces a valid `MTr` from `b`
matching `soloIter π p k a` on `mem` and `localState p`. -/
private theorem soloIter_replay (π : MutexProtocol P Reg Val State) (p : P) :
    ∀ k (a b : MutexConfig P Reg Val State),
      a.mem = b.mem → a.localState p = b.localState p →
      (∀ j < k, (soloIter π p j a).isTrying π p) →
      (soloIter π p k a).mem = (soloIter π p k b).mem ∧
        (soloIter π p k a).localState p = (soloIter π p k b).localState p ∧
        π.lts.MTr b (List.replicate k (.step p)) (soloIter π p k b)
  | 0, _, b, hmem, hloc, _ => ⟨hmem, hloc, .refl⟩
  | k + 1, a, b, hmem, hloc, htry => by
    have htry0_a : a.isTrying π p := htry 0 (Nat.zero_lt_succ k)
    have hact_b : b.isActive π p := Or.inl (hloc ▸ htry0_a)
    have htr_b : π.lts.Tr b (.step p) (π.execRegStep b p) := by
      simp [MutexProtocol.lts, MutexProtocol.step?, hact_b]
    obtain ⟨hmem1, hloc1⟩ := execRegStep_congr hmem hloc
    obtain ⟨hmem_k, hloc_k, hmtr_k⟩ :=
      soloIter_replay π p k (π.execRegStep a p) (π.execRegStep b p) hmem1 hloc1
        (fun j hj => htry (j + 1) (Nat.succ_lt_succ hj))
    exact ⟨hmem_k, hloc_k, .stepL htr_b hmtr_k⟩

/-- Under weak-fairness `EntryProgress`, any process `p` invoking `enterTrying` solo from
`π.initConfig` (while all `q ≠ p` remain quiescently in `.remainder`) enters `.cs` after some
minimal number `k` of solo `execRegStep` transitions, staying in `.trying` for all `j < k`. -/
private theorem solo_enters_cs_from_init {π : MutexProtocol P Reg Val State}
    (hdf : π.EntryProgress) (p : P) :
    let c_enter :=
      { π.initConfig with
        localState := Function.update π.initConfig.localState p (π.enterTrying p (π.initLocal p)) }
    π.Reachable c_enter ∧
      ∃ k, (soloIter π p k c_enter).inCS π p ∧
        (∀ j < k, (soloIter π p j c_enter).isTrying π p) ∧
        (∀ q ≠ p, (soloIter π p k c_enter).localState q = π.initLocal q) := by
  intro c_enter
  have htr_enter : π.lts.Tr π.initConfig (.enter p) c_enter := by
    simp [MutexProtocol.lts, MutexProtocol.step?, MutexProtocol.initConfig, π.init_remainder p,
      c_enter]
  have hr_enter : π.Reachable c_enter := (MutexProtocol.Reachable.init π).step_tr htr_enter
  have hoth : ∀ k, ∀ q ≠ p, (soloIter π p k c_enter).localState q = π.initLocal q :=
    fun k q hq => (soloIter_other π p hq k c_enter).trans (Function.update_of_ne hq _ _)
  refine ⟨hr_enter, ?_⟩
  rcases π.enterTrying_section p (π.initLocal p) (π.init_remainder p) with htry0 | hcs0
  · have htry_enter : c_enter.isTrying π p := by
      simp [MutexConfig.isTrying, c_enter, MutexProtocol.initConfig, htry0]
    have hex_cs : ∃ m, (soloIter π p m c_enter).inCS π p := by
      by_contra! hnever_cs
      have hall_try m : (soloIter π p m c_enter).isTrying π p :=
        soloIter_isTrying htry_enter m fun j _ => hnever_cs (j + 1)
      -- Every other process stays in `.remainder`, so no process ever reaches `.cs`.
      have hno_cs : ∀ i q, ¬ (soloIter π p i c_enter).inCS π q := fun i q hcs => by
        rcases eq_or_ne q p with rfl | hqp
        · exact hnever_cs i hcs
        · simp [MutexConfig.inCS, hoth i q hqp, π.init_remainder q] at hcs
      let ss : ωSequence (MutexConfig P Reg Val State) := ⟨fun m => soloIter π p m c_enter⟩
      let μs : ωSequence (MutexAction P) := ⟨fun _ => .step p⟩
      have hexec : π.lts.OmegaExecution ss μs := fun m => by
        change π.lts.Tr (soloIter π p m c_enter) (.step p) (soloIter π p (m + 1) c_enter)
        rw [soloIter_succ_right]
        exact Option.ite_none_right_eq_some.mpr ⟨Or.inl (hall_try m), rfl⟩
      have hfair : π.WeakFair ss μs := fun q i hact_all => by
        rcases eq_or_ne q p with rfl | hqp
        · exact ⟨i, le_rfl, rfl⟩
        · simpa [ss, MutexConfig.isActive, hoth i q hqp, π.init_remainder q] using
            hact_all i le_rfl
      have hcs_exit : π.CSEventuallyExits ss μs := fun q i hcs_i => (hno_cs i q hcs_i).elim
      obtain ⟨k, q, hcs_kq⟩ := hdf ss μs hr_enter hexec hfair hcs_exit ⟨p, htry_enter⟩
      exact hno_cs k q hcs_kq
    exact ⟨Nat.find hex_cs, Nat.find_spec hex_cs, fun j hj => soloIter_isTrying htry_enter j
      fun i hi => Nat.find_min hex_cs (by omega), hoth _⟩
  · exact ⟨0,
      by simpa [soloIter, MutexConfig.inCS, c_enter, MutexProtocol.initConfig] using hcs0,
      fun _ h => absurd h (Nat.not_lt_zero _), hoth 0⟩

/-- From any reachable configuration `c` whose shared memory still equals `π.initMem` and where
`p₁ ≠ p₀` is still at `π.initLocal p₁`, `p₁` can enter trying and replay its solo run into `.cs`
without modifying `c.localState p₀`. -/
private theorem run_second_solo_into_cs {π : MutexProtocol P Reg Val State}
    (hdf : π.EntryProgress) {c : MutexConfig P Reg Val State} (hr : π.Reachable c)
    {p₀ p₁ : P} (hp_ne : p₀ ≠ p₁)
    (hmem : c.mem = π.initMem) (hloc₁ : c.localState p₁ = π.initLocal p₁) :
    ∃ c', π.Reachable c' ∧ c'.inCS π p₁ ∧ c'.localState p₀ = c.localState p₀ := by
  let c_enter₁ : MutexConfig P Reg Val State :=
    { π.initConfig with
      localState := Function.update π.initConfig.localState p₁ (π.enterTrying p₁ (π.initLocal p₁)) }
  obtain ⟨_, k₁, hcs₁, htry₁, _⟩ := solo_enters_cs_from_init hdf p₁
  let b₁ : MutexConfig P Reg Val State :=
    { c with localState := Function.update c.localState p₁ (π.enterTrying p₁ (c.localState p₁)) }
  have htr_b₁ : π.lts.Tr c (.enter p₁) b₁ := by
    simp [MutexProtocol.lts, MutexProtocol.step?, hloc₁, π.init_remainder p₁, b₁]
  have hb₁_loc₁ : c_enter₁.localState p₁ = b₁.localState p₁ := by
    dsimp only [c_enter₁, b₁, MutexProtocol.initConfig]
    rw [Function.update_self, Function.update_self, hloc₁]
  obtain ⟨_, hloc_c', hmtr_c'⟩ := soloIter_replay π p₁ k₁ c_enter₁ b₁ hmem.symm hb₁_loc₁ htry₁
  refine ⟨soloIter π p₁ k₁ b₁, (hr.step_tr htr_b₁).mTr hmtr_c', ?_, ?_⟩
  · unfold MutexConfig.inCS at hcs₁ ⊢
    rwa [← hloc_c']
  · exact (soloIter_other π p₁ hp_ne k₁ b₁).trans (Function.update_of_ne hp_ne _ _)

/-- Intermediate 1-register covering-write base step toward the `Fintype.card P ≤ Fintype.card Reg`
space lower bound of [BurnsLynch1993] (Theorem 5.1, p. 177; tracked in #7296): for
`2 ≤ Fintype.card P` processes and `Fintype.card Reg ≤ 1` atomic multi-writer read/write registers,
no deterministic asynchronous `MutexProtocol` has both mutual exclusion and entry progress.

Here `MutexProtocol` includes `.remainder`, `.trying`, `.cs`, and `.exit` (`MutexSection`), and
`MutexProtocol.EntryProgress` asks for some process to reach `.cs` from an initially trying state
under `MutexProtocol.WeakFair` (scheduling `.trying` and `.exit`) and
`MutexProtocol.CSEventuallyExits`, whereas [BurnsLynch1993] (§§2–3, pp. 173–175) asks for a region
change in each nonnull fair history. The proof uses one poised blind write to erase the second
process's writes, specializing the indistinguishability and covering-write arguments of
[BurnsLynch1993], Lemmas 5.2 and 5.4 (pp. 177, 180). -/
theorem not_deadlockFreeMutex_of_single_register
    {P Reg Val State : Type*} [Fintype P] [Fintype Reg] [DecidableEq P] [DecidableEq Reg]
    (hP : 2 ≤ Fintype.card P) (hReg : Fintype.card Reg ≤ 1)
    (π : MutexProtocol P Reg Val State) :
    ¬ (π.MutuallyExclusive ∧ π.EntryProgress) := by
  rintro ⟨hme, hdf⟩
  obtain ⟨p₀, p₁, hp_ne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card P)
  have : Subsingleton Reg := Fintype.card_le_one_iff_subsingleton.mp hReg
  let c_enter₀ : MutexConfig P Reg Val State :=
    { π.initConfig with
      localState := Function.update π.initConfig.localState p₀ (π.enterTrying p₀ (π.initLocal p₀)) }
  obtain ⟨hr_enter₀, k₀, hcs₀, htry₀, hoth₀⟩ := solo_enters_cs_from_init hdf p₀
  -- First show `p₀`'s solo entry must perform at least one shared-register write before `.cs`.
  have hex_write :
      ∃ j, j < k₀ ∧ (π.step p₀ ((soloIter π p₀ j c_enter₀).localState p₀)).isWrite = true := by
    by_contra hno_w
    have hnw_all : ∀ j < k₀,
        (π.step p₀ ((soloIter π p₀ j c_enter₀).localState p₀)).isWrite = false :=
      fun j hj => Bool.eq_false_iff.mpr fun hw => hno_w ⟨j, hj, hw⟩
    obtain ⟨_, _, hmtr_d₀⟩ := soloIter_replay π p₀ k₀ c_enter₀ c_enter₀ rfl rfl htry₀
    obtain ⟨d₂, hr_d₂, hcs_d₂_1, hp₀_eq⟩ := run_second_solo_into_cs hdf
      (hr_enter₀.mTr hmtr_d₀) hp_ne
      (soloIter_mem_of_no_write π p₀ k₀ c_enter₀ hnw_all)
      (hoth₀ p₁ hp_ne.symm)
    have hcs_d₂_0 : d₂.inCS π p₀ := by simpa only [MutexConfig.inCS, hp₀_eq] using hcs₀
    exact hp_ne (hme d₂ hr_d₂ p₀ p₁ hcs_d₂_0 hcs_d₂_1)
  -- Pick the first write index `j < k₀` along `p₀`'s solo entry.
  let j := Nat.find hex_write
  obtain ⟨hj_lt, hj_write⟩ := Nat.find_spec hex_write
  have hnw_pre : ∀ i < j,
      (π.step p₀ ((soloIter π p₀ i c_enter₀).localState p₀)).isWrite = false :=
    fun i hi => Bool.eq_false_iff.mpr fun hw => Nat.find_min hex_write hi ⟨lt_trans hi hj_lt, hw⟩
  let c₀ := soloIter π p₀ j c_enter₀
  change (π.step p₀ (c₀.localState p₀)).isWrite = true at hj_write
  obtain ⟨_, _, hmtr_c₀⟩ :=
    soloIter_replay π p₀ j c_enter₀ c_enter₀ rfl rfl (fun i hi => htry₀ i (lt_trans hi hj_lt))
  have hc₀_p₁ : c₀.localState p₁ = π.initLocal p₁ :=
    (soloIter_other π p₀ hp_ne.symm j c_enter₀).trans (Function.update_of_ne hp_ne.symm _ _)
  -- While `p₀` pauses poised at `c₀`, run `p₁` solo into `.cs`.
  obtain ⟨c₁, hr_c₁, hc₁_cs₁, hc₁_p₀⟩ := run_second_solo_into_cs hdf
    (hr_enter₀.mTr hmtr_c₀) hp_ne
    (soloIter_mem_of_no_write π p₀ j c_enter₀ hnw_pre) hc₀_p₁
  -- Fire `p₀`'s poised write from `c₁`, covering `p₁`'s traces in the single register!
  have hc₁_try₀ : c₁.isTrying π p₀ := by
    simpa only [MutexConfig.isTrying, hc₁_p₀] using htry₀ j hj_lt
  let c₂ := π.execRegStep c₁ p₀
  have hr_c₂ : π.Reachable c₂ :=
    hr_c₁.step_tr (μ := .step p₀) (Option.ite_none_right_eq_some.mpr ⟨Or.inl hc₁_try₀, rfl⟩)
  have hc₂_cs₁ : c₂.inCS π p₁ := by
    simpa only [MutexConfig.inCS, execRegStep_other hp_ne.symm, c₂] using hc₁_cs₁
  let a₂ := soloIter π p₀ (j + 1) c_enter₀
  have hcover : a₂.mem = c₂.mem ∧ a₂.localState p₀ = c₂.localState p₀ := by
    have ha₂ : a₂ = π.execRegStep c₀ p₀ := soloIter_succ_right π p₀ j c_enter₀
    simp only [ha₂, c₂, MutexProtocol.execRegStep, hc₁_p₀]
    cases hstep₀ : π.step p₀ (c₀.localState p₀) with
    | localStep _ | read _ _ => simp [hstep₀, RegStep.isWrite] at hj_write
    | write r val _ => exact ⟨funext fun r' => by simp [Subsingleton.elim r' r], by simp⟩
  -- Replay `p₀`'s remaining `k₀ - (j + 1)` solo steps into `.cs` while `p₁` stays in `.cs`!
  let rem := k₀ - (j + 1)
  have hrem_add : (j + 1) + rem = k₀ := Nat.add_sub_of_le (Nat.succ_le_of_lt hj_lt)
  have htry_rem : ∀ i < rem, (soloIter π p₀ i a₂).isTrying π p₀ := fun i hi =>
    soloIter_add π p₀ (j + 1) i c_enter₀ ▸ htry₀ ((j + 1) + i) (by omega)
  obtain ⟨_, hloc_c₃_0, hmtr_c₃⟩ :=
    soloIter_replay π p₀ rem a₂ c₂ hcover.1 hcover.2 htry_rem
  let c₃ := soloIter π p₀ rem c₂
  have hr_c₃ : π.Reachable c₃ := hr_c₂.mTr hmtr_c₃
  have hc₃_cs₀ : c₃.inCS π p₀ := by
    simpa only [MutexConfig.inCS, c₃, a₂, ← hloc_c₃_0, ← soloIter_add, hrem_add] using hcs₀
  have hc₃_cs₁ : c₃.inCS π p₁ := by
    simpa only [MutexConfig.inCS, soloIter_other π p₀ hp_ne.symm, c₃] using hc₂_cs₁
  exact hp_ne (hme c₃ hr_c₃ p₀ p₁ hc₃_cs₀ hc₃_cs₁)

end SingleRegisterImpossibility

end Cslib.Distributed.MutualExclusion
