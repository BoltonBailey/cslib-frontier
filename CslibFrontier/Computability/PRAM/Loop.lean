/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Specification
import Mathlib.Tactic.GCongr

/-!
# Resource bounds for synchronous loops

## Main results

* `Program.FramedSpec.whileWithin` bounds the cost using a decreasing
  invariant index. The program's fuel can be larger than this index.
* `Program.FramedSpec.whileRead` specializes this to a shared status word.
* `Program.FramedSpec.repeat` bounds a fixed number of repetitions.

`Usage.loopLimit` includes the final guard even if the body never runs.
-/

public section

namespace Cslib.PRAM

/-- A bound for a loop, including its final stop test. -/
@[expose] def Usage.loopLimit (guard body : Usage) (remaining : ℕ) : Usage where
  time := remaining * (guard.time + body.time) + guard.time
  work := remaining * (guard.work + body.work) + guard.work
  liveWords := max guard.liveWords body.liveWords

/-- Loop cost is monotone in the guard, body and iteration bounds. -/
@[gcongr] theorem Usage.loopLimit_mono {g g' b b' : Usage} {k k' : ℕ}
    (hg : g ≤ g') (hb : b ≤ b') (hk : k ≤ k') :
    g.loopLimit b k ≤ g'.loopLimit b' k' :=
  ⟨Nat.add_le_add (Nat.mul_le_mul hk (Nat.add_le_add hg.1 hb.1)) hg.1,
    Nat.add_le_add (Nat.mul_le_mul hk (Nat.add_le_add hg.2.1 hb.2.1)) hg.2.1,
    max_le_max hg.2.2 hb.2.2⟩

namespace Program.FramedSpec

variable {P M w : ℕ} {rule : WriteRule} {p : Program P}
  {before : Memory M w} {left : Set (Fin M)}

/-- The loop rule threads the same frame through every iteration and charges
the final guard. Its natural index bounds the iterations still required. -/
theorem whileWithin {condition : Expr} {Invariant : ℕ → Memory M w → Prop}
    {guard body : Usage} (testRun : ∀ ⦃k mem⦄, Invariant k mem →
      ∃ test, condition.eval mem = some test ∧ (guardUsage M test) ≤ guard ∧
        (k = 0 → test.value.val = 0))
    (step : ∀ ⦃k mem test⦄, Invariant (k + 1) mem → condition.eval mem = some test →
      test.value.val ≠ 0 → p.FramedSpec rule mem left body (Invariant k))
    {k budget : ℕ} (enough : k ≤ budget) (start : Invariant k before) :
    (p.whileWithin budget condition).FramedSpec rule before left (guard.loopLimit body k)
      (fun mem => (∃ j, Invariant j mem) ∧
        ∃ test, condition.eval mem = some test ∧ test.value.val = 0) := by
  induction k generalizing budget before with
  | zero =>
    obtain ⟨test, eval, bound, stop⟩ := testRun start
    refine ⟨_, Program.run_while_stop eval (stop rfl), Modifies.refl _ _, bound.trans ?_,
      ⟨0, start⟩, test, eval, stop rfl⟩
    simp [Usage.le_iff, Usage.loopLimit]
  | succ k ih =>
    obtain ⟨test, eval, bound, _⟩ := testRun start
    by_cases stop : test.value.val = 0
    · refine ⟨_, Program.run_while_stop eval stop, Modifies.refl _ _, bound.trans ?_,
        ⟨_, start⟩, test, eval, stop⟩
      exact ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, le_max_left _ _⟩
    cases budget with
    | zero => omega
    | succ budget =>
      obtain ⟨first, run, frame, cost, next⟩ := step start eval stop
      obtain ⟨last, rest, kept, total, post⟩ := ih (Nat.le_of_succ_le_succ enough) next
      refine ⟨_, Program.run_while_step eval stop run rest, frame.trans kept,
        (Usage.thenDo_mono bound (Usage.thenDo_mono cost total)).trans ?_, post⟩
      simp [Usage.le_iff, Usage.loopLimit, Nat.succ_mul]
      omega

/-- For a loop controlled by a shared word, it suffices to reason about its value
in memory. Each guard costs one read and its address calculation, plus dispatch. -/
theorem whileRead {Invariant : ℕ → Memory M w → Prop} {body : Usage}
    (flag : Fin M) (fits : WordRAM.Fits w flag.val)
    (stop : ∀ ⦃mem⦄, Invariant 0 mem → (mem flag).val = 0)
    (step : ∀ ⦃k mem⦄, Invariant (k + 1) mem → (mem flag).val ≠ 0 →
      p.FramedSpec rule mem left body (Invariant k))
    {k budget : ℕ} (enough : k ≤ budget) (start : Invariant k before) :
    (p.whileWithin budget (.readAt flag)).FramedSpec rule before left
      ((⟨3, 3, M + 1⟩ : Usage).loopLimit body k)
      (fun mem => ∃ j, Invariant j mem ∧ (mem flag).val = 0) := by
  have read (mem : Memory M w) := Expr.eval_readAt mem flag fits
  refine (whileWithin (Invariant := Invariant) (condition := .readAt flag)
    (guard := ⟨3, 3, M + 1⟩) (body := body) (p := p) (rule := rule) (left := left)
    ?_ ?_ enough start).map ?_
  · intro i mem inv
    refine ⟨_, read mem, le_rfl, ?_⟩
    rintro rfl
    exact stop inv
  · intro i mem test inv h ok
    rw [read mem, Option.some.injEq] at h
    subst test
    exact step inv ok
  · rintro mem ⟨⟨i, inv⟩, test, h, exit⟩
    rw [read mem, Option.some.injEq] at h
    subst test
    exact ⟨i, inv, exit⟩

end Program.FramedSpec

/-- A statically known number of repetitions of the same program. -/
def Program.repeat {P : ℕ} (body : Program P) : ℕ → Program P
  | 0 => .skip
  | k + 1 => (body.repeat k).seq body

/-- Repetition adds the instruction costs and reuses the local workspace. -/
theorem Program.FramedSpec.repeat {P M w : ℕ} {rule : WriteRule} {program : Program P}
    {memory : Memory M w} {frame : Set (Fin M)} {body : Usage}
    {State : ℕ → Memory M w → Prop} (initial : State 0 memory)
    (step : ∀ i snapshot, State i snapshot →
      program.FramedSpec rule snapshot frame body (State (i + 1))) (k : ℕ) :
    (program.repeat k).FramedSpec rule memory frame
      ⟨k * body.time, k * body.work, max M body.liveWords⟩ (State k) := by
  induction k with
  | zero =>
    exact ⟨_, Program.run_skip _ _, Modifies.refl _ _,
      ⟨Nat.zero_le _, Nat.zero_le _, le_max_left _ _⟩, initial⟩
  | succ k ih =>
    obtain ⟨mid, first, kept, charged, state⟩ := ih
    obtain ⟨out, next, frame', cost, final⟩ := step k mid.memory state
    have time := Nat.add_le_add charged.1 cost.1
    have work := Nat.add_le_add charged.2.1 cost.2.1
    exact ⟨_, Program.run_seq first next, kept.trans frame',
      ⟨by simpa [Nat.succ_mul] using time,
        by simpa [Nat.succ_mul] using work,
        max_le charged.2.2 (cost.2.2.trans (le_max_right _ _))⟩, final⟩

end Cslib.PRAM
