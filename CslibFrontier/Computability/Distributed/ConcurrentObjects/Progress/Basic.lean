/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Core definitions for non-blocking progress systems

Operational transition-system model (`StepLabel`, `ProgressSystem`, `ProgressSystem.lts`,
`ProgressSystem.Reachable`, `ProgressSystem.InfiniteExec`, `ProgressSystem.soloIter`) and the
three classical non-blocking progress predicates:

* **Wait-freedom** (`ProgressSystem.IsWaitFree`): in every infinite execution starting from a
  reachable state, any process `p` with a pending operation that takes infinitely many
  implementation steps eventually completes an operation ([Herlihy1991], §2.3, p. 129;
  [MoirShavit2007], §1.1.3, p. 1-5).
* **Lock-freedom** (`ProgressSystem.IsLockFree`): in every infinite execution starting from a
  reachable state in which infinitely many implementation steps are taken, infinitely many
  operations complete ([HerlihyLuchangcoMoir2003], §1, p. 1; [MoirShavit2007], §1.1.3, p. 1-5).
* **Obstruction-freedom** (`ProgressSystem.IsObstructionFree`): from every reachable state, any
  process `p` with a pending operation completes within finitely many steps when scheduled in
  isolation (`soloIter`; [HerlihyLuchangcoMoir2003], §1, p. 1; [MoirShavit2007], §1.1.3, p. 1-5).

## Main definitions

* `Cslib.Distributed.ConcurrentObjects.StepLabel`: transition label (`invoke` or `exec`).
* `Cslib.Distributed.ConcurrentObjects.ProgressSystem`: asynchronous concurrent-object transition
  system with relational invocations and deterministic per-process implementation steps over
  `Cslib.LTS`.
* `Cslib.Distributed.ConcurrentObjects.ProgressSystem.IsWaitFree`,
  `Cslib.Distributed.ConcurrentObjects.ProgressSystem.IsLockFree`,
  `Cslib.Distributed.ConcurrentObjects.ProgressSystem.IsObstructionFree`: the three non-blocking
  progress properties.

## References

* [M. Herlihy, *Wait-Free Synchronization*][Herlihy1991]
* [M. Herlihy, V. Luchangco, M. Moir, *Obstruction-Free Synchronization: Double-Ended Queues as an
  Example*][HerlihyLuchangcoMoir2003]
* [M. Moir, N. Shavit, *Concurrent Data Structures*][MoirShavit2007]
-/

public section

namespace Cslib.Distributed.ConcurrentObjects

open Cslib

/-- Label of an asynchronous step in a `ProgressSystem`: either an idle process `proc` invoking a
new operation, or an active process `proc` executing one implementation step (which finishes its
pending operation iff `completed = true`). -/
inductive StepLabel (P : Type*) where
  /-- Idle process `proc` begins a new pending operation. -/
  | invoke (proc : P)
  /-- Active process `proc` executes one implementation step; `completed = true` iff its pending
  operation finishes on this step. -/
  | exec (proc : P) (completed : Bool)
  deriving @[expose] DecidableEq

namespace StepLabel

variable {P : Type*}

/-- Process taking the step. -/
@[expose]
def proc : StepLabel P → P
  | .invoke p => p
  | .exec p _ => p

/-- Whether the step is an implementation step (rather than a new invocation). -/
@[expose]
def isExec : StepLabel P → Bool
  | .invoke _ => false
  | .exec _ _ => true

/-- Whether the step completes a pending operation. -/
@[expose]
def isCompleted : StepLabel P → Bool
  | .invoke _ => false
  | .exec _ done => done

@[simp]
theorem proc_invoke (p : P) : (invoke p).proc = p :=
  rfl

@[simp]
theorem proc_exec (p : P) (done : Bool) : (exec p done).proc = p :=
  rfl

@[simp]
theorem isExec_invoke (p : P) : (invoke p).isExec = false :=
  rfl

@[simp]
theorem isExec_exec (p : P) (done : Bool) : (exec p done).isExec = true :=
  rfl

@[simp]
theorem isCompleted_invoke (p : P) : (invoke p).isCompleted = false :=
  rfl

@[simp]
theorem isCompleted_exec (p : P) (done : Bool) : (exec p done).isCompleted = done :=
  rfl

theorem isExec_of_isCompleted {lbl : StepLabel P} (h : lbl.isCompleted = true) :
    lbl.isExec = true := by
  cases lbl with
  | invoke _ => exact Bool.noConfusion h
  | exec _ _ => rfl

end StepLabel

universe u

/-- Operational transition system of a concurrent shared-memory object implementation over
processes `P` with per-process pending operations ([Herlihy1991], §§2.2–2.3, pp. 128–129;
[HerlihyLuchangcoMoir2003], §1, pp. 1–2; [MoirShavit2007], §1.1.3, pp. 1-5–1-6). Invocations
`Invoke` are relational, whereas `step : State → P → State × Bool` is deterministic and always
enabled whenever `Active s p` holds (modeling passive lock or conditional waiting via non-completing
spin steps `.exec p false`, so each active process has a unique `soloIter` trajectory). -/
structure ProgressSystem (P : Type u) where
  /-- Global configuration (shared memory together with per-process local execution phases). -/
  State : Type u
  /-- Initial global configuration. -/
  init : State
  /-- `Active s p` holds when process `p` has an uncompleted pending operation in state `s`. -/
  Active : State → P → Prop
  /-- `Invoke s p s'` transitions idle process `p` into a new pending operation in state `s'`. -/
  Invoke : State → P → State → Prop
  /-- `step s p = (s', done)` executes one implementation step of active process `p`, returning
  the successor state `s'` and whether `p`'s pending operation completed (`done = true`). -/
  step : State → P → State × Bool
  /-- Only an idle process may invoke a new operation. -/
  invoke_only_idle : ∀ {s p s'}, Invoke s p s' → ¬ Active s p
  /-- Invoking an operation makes `p` active. -/
  active_after_invoke : ∀ {s p s'}, Invoke s p s' → Active s' p
  /-- An invocation by `p` does not change whether any other process `q ≠ p` is active. -/
  invoke_frame_active : ∀ {s p q s'}, Invoke s p s' → q ≠ p → (Active s' q ↔ Active s q)
  /-- A non-completing step (`done = false`) keeps `p` active. -/
  active_after_step_false : ∀ {s p}, Active s p → (step s p).2 = false → Active (step s p).1 p
  /-- A completing step (`done = true`) returns `p` to idle. -/
  idle_after_step_true : ∀ {s p}, Active s p → (step s p).2 = true → ¬ Active (step s p).1 p
  /-- An implementation step by `p` does not change whether any other process `q ≠ p` is active. -/
  step_frame_active : ∀ {s p q}, Active s p → q ≠ p → (Active (step s p).1 q ↔ Active s q)

namespace ProgressSystem

variable {P : Type*}

/-- Labelled transition system of a `ProgressSystem`. -/
@[expose]
def lts (sys : ProgressSystem P) : LTS sys.State (StepLabel P) where
  Tr s lbl s' :=
    match lbl with
    | .invoke p => sys.Invoke s p s'
    | .exec p done => sys.Active s p ∧ sys.step s p = (s', done)

/-- State `s` is reachable from `sys.init` via a finite sequence of invocations and implementation
steps. -/
@[expose]
def Reachable (sys : ProgressSystem P) (s : sys.State) : Prop :=
  sys.lts.CanReach sys.init s

/-- Client-side nonvacuity condition for the conditional progress guarantees. All processes
start idle and any idle process in a reachable state may start an operation. -/
@[expose]
def AcceptsInvocations (sys : ProgressSystem P) : Prop :=
  (∀ p, ¬ sys.Active sys.init p) ∧
    ∀ s, sys.Reachable s → ∀ p, ¬ sys.Active s p → ∃ s', sys.Invoke s p s'

theorem Reachable.init (sys : ProgressSystem P) : sys.Reachable sys.init :=
  LTS.CanReach.refl sys.lts sys.init

theorem Reachable.step {sys : ProgressSystem P} {s s' : sys.State} {lbl : StepLabel P}
    (hs : sys.Reachable s) (htr : sys.lts.Tr s lbl s') : sys.Reachable s' := by
  obtain ⟨μs, hmtr⟩ := hs
  exact ⟨μs ++ [lbl], (LTS.MTr.append_iff sys.lts).mpr ⟨s, hmtr, LTS.MTr.single sys.lts htr⟩⟩

theorem Reachable.induction {sys : ProgressSystem P} {motive : sys.State → Prop}
    (hinit : motive sys.init)
    (hstep : ∀ {s lbl s'}, sys.Reachable s → sys.lts.Tr s lbl s' → motive s → motive s')
    {s : sys.State} (hs : sys.Reachable s) : motive s := by
  obtain ⟨μs, hmtr⟩ := hs
  have hinv : sys.lts.TrInv (fun u => sys.Reachable u ∧ motive u) :=
    fun _ _ _ htr ⟨hr, hm⟩ => ⟨hr.step htr, hstep hr htr hm⟩
  exact (LTS.mtrInv_of_trInv hinv sys.init μs s hmtr ⟨Reachable.init sys, hinit⟩).2

/-- An infinite execution of `sys` starting from a reachable state `states 0`. -/
structure InfiniteExec (sys : ProgressSystem P) where
  /-- Sequence of global states visited along the execution. -/
  states : ℕ → sys.State
  /-- Sequence of transition labels taken along the execution. -/
  labels : ℕ → StepLabel P
  /-- The starting state `states 0` is reachable from `sys.init`. -/
  reachable_zero : sys.Reachable (states 0)
  /-- Every index `n` is a valid transition `Tr (states n) (labels n) (states (n + 1))`. -/
  valid : ∀ n, sys.lts.Tr (states n) (labels n) (states (n + 1))

theorem InfiniteExec.reachable {sys : ProgressSystem P} (exec : sys.InfiniteExec) :
    ∀ n, sys.Reachable (exec.states n)
  | 0 => exec.reachable_zero
  | n + 1 => (exec.reachable n).step (exec.valid n)

/-- State reached after `k` solo implementation steps of process `p` starting from `s`. -/
@[expose]
def soloIter (sys : ProgressSystem P) (s : sys.State) (p : P) : ℕ → sys.State
  | 0 => s
  | k + 1 => (sys.step (sys.soloIter s p k) p).1

@[simp]
theorem soloIter_zero (sys : ProgressSystem P) (s : sys.State) (p : P) :
    sys.soloIter s p 0 = s :=
  rfl

@[simp]
theorem soloIter_succ (sys : ProgressSystem P) (s : sys.State) (p : P) (k : ℕ) :
    sys.soloIter s p (k + 1) = (sys.step (sys.soloIter s p k) p).1 :=
  rfl

/-- **Wait-freedom** ([Herlihy1991], §2.3, p. 129; [MoirShavit2007], §1.1.3, p. 1-5): in every
infinite execution from a reachable state, if process `p` has a pending operation at index `t₀` and
takes infinitely many implementation steps at or after `t₀`, then `p` completes its pending
operation at some index `n ≥ t₀`. -/
@[expose]
def IsWaitFree (sys : ProgressSystem P) : Prop :=
  ∀ (exec : sys.InfiniteExec) (p : P) (t₀ : ℕ),
    sys.Active (exec.states t₀) p →
    (∀ M ≥ t₀, ∃ n ≥ M, (exec.labels n).isExec = true ∧ (exec.labels n).proc = p) →
    ∃ n ≥ t₀, exec.labels n = .exec p true

/-- **Lock-freedom** ([HerlihyLuchangcoMoir2003], §1, p. 1; [MoirShavit2007], §1.1.3, p. 1-5): in
every infinite execution from a reachable state in which infinitely many implementation steps are
taken, infinitely many operations complete. -/
@[expose]
def IsLockFree (sys : ProgressSystem P) : Prop :=
  ∀ exec : sys.InfiniteExec,
    (∀ M, ∃ n ≥ M, (exec.labels n).isExec = true) →
    ∀ M, ∃ n ≥ M, (exec.labels n).isCompleted = true

/-- **Obstruction-freedom** ([HerlihyLuchangcoMoir2003], §1, p. 1; [MoirShavit2007], §1.1.3,
p. 1-5): from every reachable state `s`, any active process `p` completes its pending operation
within finitely many steps when scheduled in isolation. -/
@[expose]
def IsObstructionFree (sys : ProgressSystem P) : Prop :=
  ∀ ⦃s : sys.State⦄, sys.Reachable s → ∀ p : P, sys.Active s p →
    ∃ k : ℕ, (sys.step (sys.soloIter s p k) p).2 = true

end ProgressSystem

end Cslib.Distributed.ConcurrentObjects
