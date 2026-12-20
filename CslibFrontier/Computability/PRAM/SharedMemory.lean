/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Stage

/-!
# Programs on synchronous shared memory

A single controller sequences the stages and chooses branches from the current
snapshot. A bounded loop checks its condition once more after the last body
execution. Exhausting the budget with a nonzero condition is a fault, as are
overflow, invalid stores, loads outside memory without a fallback, and conflicting
CREW writes.

The machine receives a fixed program, including the code for each lane. The model
measures its execution. It excludes code generation and instruction storage and
imposes no uniformity condition on families of programs.

* `Program.run_induction` reasons about executed stages, selected branches and loops.
* `Program.work_bounds` relates active work to parallel steps and processor count.
* `Program.run_minCrcw_of_crew` preserves memory and resource usage across write rules.
-/

public section

namespace Cslib.PRAM

/-- Structured synchronous programs. The loop budget bounds the number of body
executions and is separate from the memory condition that controls stopping. -/
inductive Program (P : ℕ) where
  /-- Leave memory unchanged. -/
  | skip
  /-- Execute a single stage. -/
  | stage (body : Stage P)
  /-- Execute two programs in order. -/
  | seq (first second : Program P)
  /-- Evaluate a controller test, then execute exactly one arm. -/
  | branch (condition : Expr) (yes no : Program P)
  /-- Execute `body` while `condition` evaluates to a nonzero word. A run
  that would take more than `budget` bodies returns no successful result. -/
  | whileWithin (budget : ℕ) (condition : Expr) (body : Program P)

/-- Cost of a controller test and branch, including the final test of a loop. -/
@[expose]
def guardUsage (M : ℕ) {w : ℕ} (test : LocalResult (Word w)) : Usage where
  time := test.steps + 1
  work := test.steps + 1
  liveWords := M + test.registers

private def runLoop {M w : ℕ} (body : Memory M w → Option (Result M w))
    (condition : Expr) : ℕ → Memory M w → Option (Result M w)
  | budget, memory => do
      let test ← condition.eval memory
      let guard := guardUsage M test
      if test.value.val = 0 then
        return ⟨memory, guard⟩
      else
        match budget with
        | 0 => none
        | fuel + 1 => do
            let first ← body memory
            let rest ← runLoop body condition fuel first.memory
            return ⟨rest.memory, guard.thenDo (first.usage.thenDo rest.usage)⟩

/-- Run a program on the shared-memory machine. Failed lane evaluation, a CREW
write conflict, and exhaustion of a loop budget all return `none`. -/
def Program.run {P M w : ℕ} (rule : WriteRule) :
    Program P → Memory M w → Option (Result M w)
  | .skip, memory => some ⟨memory, ⟨0, 0, M⟩⟩
  | .stage body, memory => body.run rule memory
  | .seq first second, memory => do
      let mid ← first.run rule memory
      let out ← second.run rule mid.memory
      return ⟨out.memory, mid.usage.thenDo out.usage⟩
  | .branch condition yes no, memory => do
      let test ← condition.eval memory
      let chosen := if test.value.val = 0 then no.run rule memory else yes.run rule memory
      let out ← chosen
      return ⟨out.memory, (guardUsage M test).thenDo out.usage⟩
  | .whileWithin budget condition body, memory =>
      runLoop (body.run rule) condition budget memory

/-- A single program stage executes the same checked memory transition as the stage. -/
theorem Program.run_stage {P M w : ℕ} (rule : WriteRule) (body : Stage P) (memory : Memory M w) :
    (Program.stage body).run rule memory = body.run rule memory := by
  rw [Program.run]

/-- Sequence adds time and work and takes the maximum of the live-word uses. -/
theorem Program.run_seq {P M w : ℕ} {rule : WriteRule} {first second : Program P}
    {memory : Memory M w} {mid out : Result M w}
    (hf : first.run rule memory = some mid) (hs : second.run rule mid.memory = some out) :
    (first.seq second).run rule memory = some ⟨out.memory, mid.usage.thenDo out.usage⟩ := by
  simp only [Program.run, hf, Option.bind_eq_bind, Option.bind_some, hs, Option.pure_def]

/-- A controller branch charges its test and the executed arm. -/
theorem Program.run_branch {P M w : ℕ} {rule : WriteRule} {condition : Expr}
    {yes no : Program P} {memory : Memory M w} {test : LocalResult (Word w)}
    {out : Result M w} (heval : condition.eval memory = some test)
    (hchosen : (if test.value.val = 0 then no else yes).run rule memory = some out) :
    (Program.branch condition yes no).run rule memory =
      some ⟨out.memory, (guardUsage M test).thenDo out.usage⟩ := by
  by_cases h : test.value.val = 0 <;> simp_all [Program.run]

/-- A terminating zero test incurs its read and control cost even with no body execution. -/
theorem Program.run_while_stop {P M w budget : ℕ} {rule : WriteRule} {condition : Expr}
    {body : Program P} {memory : Memory M w} {test : LocalResult (Word w)}
    (heval : condition.eval memory = some test) (hstop : test.value.val = 0) :
    (Program.whileWithin budget condition body).run rule memory =
      some ⟨memory, guardUsage M test⟩ := by
  rw [Program.run, runLoop, heval]
  simp only [Option.bind_eq_bind, Option.bind_some, hstop, ↓reduceIte, Option.pure_def]

/-- A continuing iteration charges its condition and branch, executes the body,
and continues on the updated snapshot. -/
theorem Program.run_while_step {P M w budget : ℕ} {rule : WriteRule} {condition : Expr}
    {body : Program P} {memory : Memory M w} {test : LocalResult (Word w)}
    {first rest : Result M w} (heval : condition.eval memory = some test)
    (hcontinue : test.value.val ≠ 0) (hfirst : body.run rule memory = some first)
    (hrest : (Program.whileWithin budget condition body).run rule first.memory = some rest) :
    (Program.whileWithin (budget + 1) condition body).run rule memory =
      some ⟨rest.memory, (guardUsage M test).thenDo (first.usage.thenDo rest.usage)⟩ := by
  rw [Program.run] at hrest
  rw [Program.run, runLoop, heval]
  simp only [Option.bind_eq_bind, Option.bind_some, hcontinue, ↓reduceIte, hfirst, hrest,
    Option.pure_def]

/-- An empty program keeps shared memory and performs no instructions. -/
theorem Program.run_skip {P M w : ℕ} (rule : WriteRule) (memory : Memory M w) :
    (Program.skip : Program P).run rule memory = some ⟨memory, ⟨0, 0, M⟩⟩ := by
  rw [Program.run]

variable {P M w : ℕ} {rule : WriteRule} {program : Program P}
  {memory : Memory M w} {out : Result M w}

/-- Induction on a successful run. The branch hypothesis only concerns the
arm that ran. The loop hypothesis follows the actual stopping condition. -/
theorem Program.run_induction (run : program.run rule memory = some out)
    (motive : Program P → Memory M w → Result M w → Prop)
    (skip : ∀ m, motive .skip m ⟨m, ⟨0, 0, M⟩⟩)
    (stage : ∀ ⦃s : Stage P⦄ ⦃m r⦄, s.run rule m = some r → motive (.stage s) m r)
    (seq : ∀ ⦃a b m r t⦄, motive a m r → motive b r.memory t →
      motive (.seq a b) m ⟨t.memory, r.usage.thenDo t.usage⟩)
    (branch : ∀ ⦃c : Expr⦄ ⦃yes no m test r⦄, c.eval m = some test →
      motive (if test.value.val = 0 then no else yes) m r →
      motive (.branch c yes no) m ⟨r.memory, (guardUsage M test).thenDo r.usage⟩)
    (stop : ∀ ⦃c : Expr⦄ ⦃n body m test⦄, c.eval m = some test → test.value.val = 0 →
      motive (.whileWithin n c body) m ⟨m, guardUsage M test⟩)
    (step : ∀ ⦃c : Expr⦄ ⦃n body m test r t⦄, c.eval m = some test → test.value.val ≠ 0 →
      motive body m r → motive (.whileWithin n c body) r.memory t →
      motive (.whileWithin (n + 1) c body) m
        ⟨t.memory, (guardUsage M test).thenDo (r.usage.thenDo t.usage)⟩) :
    motive program memory out := by
  induction program generalizing memory out with
  | skip =>
    rw [run_skip] at run
    cases Option.some.inj run
    exact skip _
  | stage s => exact stage ((run_stage rule s memory).symm.trans run)
  | seq a b ha hb =>
    rw [Program.run] at run
    obtain ⟨_, first, next⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_, second, last⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj last
    exact seq (ha first) (hb second)
  | branch c yes no hy hn =>
    rw [Program.run] at run
    obtain ⟨test, eval, next⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_, chosen, last⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj last
    apply branch eval
    split at chosen
    · rw [ite_eq_left ‹_›]
      exact hn chosen
    · rw [ite_eq_right ‹_›]
      exact hy chosen
  | whileWithin n c body hb =>
    rw [Program.run] at run
    induction n using Nat.strongRecOn generalizing memory out with
    | ind n ih =>
      rw [runLoop] at run
      obtain ⟨test, eval, next⟩ := Option.bind_eq_some_iff.mp run
      dsimp only at next
      split at next
      · cases Option.some.inj next
        exact stop eval ‹_›
      · cases n with
        | zero => contradiction
        | succ n =>
          obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.mp next
          obtain ⟨_, tail, last⟩ := Option.bind_eq_some_iff.mp rest
          cases Option.some.inj last
          exact step eval ‹_› (hb first) (ih n (Nat.lt_succ_self n) tail)

/-- Any successful CREW program also succeeds with minimum combining,
with the same final memory and resource counters. -/
theorem Program.run_minCrcw_of_crew (run : program.run .crew memory = some out) :
    program.run .minCrcw memory = some out := by
  apply run_induction run (fun p m r => p.run .minCrcw m = some r)
  · exact fun _ => run_skip _ _
  · intro s m r h
    rw [run_stage]
    exact Stage.run_minCrcw_of_crew h
  · exact fun _ _ _ _ _ => run_seq
  · exact fun _ _ _ _ _ _ => run_branch
  · exact fun _ _ _ _ _ => run_while_stop
  · exact fun _ _ _ _ _ _ _ => run_while_step

/-- Active work lies between elapsed parallel steps and processor count
times elapsed steps. Control steps require one processor even when `P = 0`. -/
theorem Program.work_bounds (run : program.run rule memory = some out) :
    out.usage.time ≤ out.usage.work ∧ out.usage.work ≤ max 1 P * out.usage.time := by
  let bound (u : Usage) := u.time ≤ u.work ∧ u.work ≤ max 1 P * u.time
  have compose {u v} (a : bound u) (b : bound v) : bound (u.thenDo v) := by
    refine ⟨Nat.add_le_add a.1 b.1, ?_⟩
    simp only [Usage.thenDo, Nat.mul_add]
    exact Nat.add_le_add a.2 b.2
  have guard (test : LocalResult (Word w)) : bound (guardUsage M test) :=
    ⟨le_rfl, Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))⟩
  apply run_induction run (fun _ _ r => bound r.usage)
  · intro
    exact ⟨le_rfl, Nat.zero_le _⟩
  · exact fun _ _ _ => Stage.work_bounds
  · exact fun _ _ _ _ _ => compose
  · exact fun _ _ _ _ t _ _ h => compose (guard t) h
  · exact fun _ _ _ _ t _ _ => guard t
  · exact fun _ _ _ _ t _ _ _ _ ha hb => compose (guard t) (compose ha hb)

end Cslib.PRAM
