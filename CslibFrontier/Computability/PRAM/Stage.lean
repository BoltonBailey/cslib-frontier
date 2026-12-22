/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Instructions
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Simps.Basic

/-!
# Synchronous PRAM stages

All lanes read the same snapshot and finish before any write is visible.
In CREW, two submissions to the same address invalidate the stage, even if the
submitted words are equal. In minimum-combining CRCW, the least submitted word
wins. The old word participates only if a lane explicitly submits it.

## Main results

`Stage.run_spec` turns local evaluations into a guarantee about every shared word and
its resource use. `Stage.run_none_of_conflict` handles conflicting writes.
`Stage.run_prefix` shows that idle padding preserves both faults and exact costs.

One barrier separates the local computations from the next snapshot. Minimum
arbitration is a primitive of this model. Lean's list operations specify the batch.
-/

public section

namespace Cslib.PRAM

/-- Read and write arbitration of the shared-memory machine. -/
inductive WriteRule where
  /-- Concurrent reads, exclusive writes. -/
  | crew
  /-- Concurrent reads, with minimum as the reduction for concurrent writes. -/
  | minCrcw
  deriving DecidableEq

/-- Steps, active work and a live-word bound of a shared-memory execution. -/
structure Usage where
  /-- Number of parallel steps. -/
  time : ℕ
  /-- Sum of executed instructions across lanes, including the controller. -/
  work : ℕ
  /-- Shared storage plus the sum of per-lane register peaks, maximized over stages. -/
  liveWords : ℕ
  deriving DecidableEq, Repr

/-- The three counters are ordered independently. -/
instance : PartialOrder Usage where
  le a b := a.time ≤ b.time ∧ a.work ≤ b.work ∧ a.liveWords ≤ b.liveWords
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ ab bc := ⟨ab.1.trans bc.1, ab.2.1.trans bc.2.1, ab.2.2.trans bc.2.2⟩
  le_antisymm a b ab ba := by
    cases a
    cases b
    simp only [Usage.mk.injEq]
    exact ⟨le_antisymm ab.1 ba.1,
      le_antisymm ab.2.1 ba.2.1, le_antisymm ab.2.2 ba.2.2⟩

/-- Time, work and live words must each meet the corresponding bound. -/
theorem Usage.le_iff {a b : Usage} :
    a ≤ b ↔ a.time ≤ b.time ∧ a.work ≤ b.work ∧ a.liveWords ≤ b.liveWords := Iff.rfl

/-- Execute two segments in sequence, reusing their local storage. -/
@[expose, simps]
def Usage.thenDo (first second : Usage) : Usage where
  time := first.time + second.time
  work := first.work + second.work
  liveWords := max first.liveWords second.liveWords

/-- Bounds for two segments compose in execution order. -/
@[gcongr] theorem Usage.thenDo_mono {a b c d : Usage} (ha : a ≤ b) (hc : c ≤ d) :
    a.thenDo c ≤ b.thenDo d :=
  ⟨Nat.add_le_add ha.1 hc.1, Nat.add_le_add ha.2.1 hc.2.1, max_le_max ha.2.2 hc.2.2⟩

/-- The final memory and resource use of a successful run. -/
structure Result (M w : ℕ) where
  /-- Memory after committing the writes. -/
  memory : Memory M w
  /-- Resource use of the run on this input. -/
  usage : Usage

/-- A single synchronous memory stage with lane code independent of the input snapshot. -/
structure Stage (P : ℕ) where
  /-- Program of each lane, indexed by its processor number. -/
  lane : Fin P → Lane

variable {P M w : ℕ}

private def candidates (writes : List (Write M w)) (a : Fin M) : List (Word w) :=
  (writes.filter fun wr => wr.address = a).map Write.word

private def commit (writes : List (Write M w)) (memory : Memory M w) : Memory M w :=
  fun a => (candidates writes a).min?.getD (memory a)

/-- A stage charges one barrier, the maximum lane time, the sum of lane
instructions, and the sum of shared capacity and per-lane register peaks. -/
@[expose] def Usage.ofLanes {α : Type} (M : ℕ) (outputs : List (LocalResult α)) : Usage where
  time := 1 + (0 :: outputs.map LocalResult.steps).max (by simp)
  work := 1 + (outputs.map LocalResult.steps).sum
  liveWords := M + (outputs.map LocalResult.registers).sum

private def stageResult (writes : List (Write M w)) (memory : Memory M w)
    (outputs : List (LocalResult (Option (Write M w)))) : Result M w where
  memory := commit writes memory
  usage := Usage.ofLanes M outputs

/-- Evaluate lanes on one shared snapshot, check the arbitration rule, and commit.
The PRAM performs all submissions in the same logical batch. -/
def Stage.run (rule : WriteRule) (stage : Stage P) (memory : Memory M w) :
    Option (Result M w) := do
  let outputs ← (List.finRange P).mapM fun p => (stage.lane p).eval memory
  let writes := outputs.filterMap LocalResult.value
  if rule = .crew ∧ ¬ (writes.map Write.address).Nodup then none
  else some (stageResult writes memory outputs)

/-- Different submitting lanes have different destinations. -/
@[expose] def Stage.Exclusive (outputs : Fin P → LocalResult (Option (Write M w))) : Prop :=
  ∀ ⦃p q a b⦄, (outputs p).value = some a → (outputs q).value = some b →
    a.address = b.address → p = q

/-- The result of arbitrating the submissions, with a frame for every cell
with no submitting lane. -/
structure Stage.CommitSpec (outputs : Fin P → LocalResult (Option (Write M w)))
    (before after : Memory M w) : Prop where
  /-- Each submission witnesses an installed minimum from some submitting lane. -/
  minimum : ∀ ⦃p wr⦄, (outputs p).value = some wr →
    (∃ q winner, (outputs q).value = some winner ∧ winner.address = wr.address ∧
      after wr.address = winner.word) ∧
    (after wr.address).val ≤ wr.word.val
  /-- A cell with no submissions retains its previous value. -/
  untouched : ∀ a, (∀ ⦃p wr⦄, (outputs p).value = some wr → wr.address ≠ a) →
    after a = before a

/-- With a unique destination, the committed word is the submitted word. -/
theorem Stage.CommitSpec.written {outputs : Fin P → LocalResult (Option (Write M w))}
    {before after : Memory M w} (spec : Stage.CommitSpec outputs before after)
    (exclusive : Stage.Exclusive outputs) {p : Fin P} {wr : Write M w}
    (submitted : (outputs p).value = some wr) : after wr.address = wr.word := by
  obtain ⟨⟨q, winner, hq, address, word⟩, _⟩ := spec.minimum submitted
  have he : q = p := exclusive hq submitted address
  subst q
  rw [Option.some.inj (hq.symm.trans submitted)] at word
  exact word

/-- Successful local evaluations determine the stage's exact resource charge. -/
@[expose] def Stage.usageOf (M : ℕ) {α : Type} (outputs : Fin P → LocalResult α) : Usage :=
  Usage.ofLanes M ((List.finRange P).map outputs)

private theorem mem_candidates {a : Fin M} {word : Word w}
    {outputs : Fin P → LocalResult (Option (Write M w))} :
    word ∈ candidates ((List.finRange P).filterMap fun p => (outputs p).value) a ↔
      ∃ p wr, (outputs p).value = some wr ∧ wr.address = a ∧ wr.word = word := by
  simp only [candidates, List.mem_map, List.mem_filter, List.mem_filterMap,
    List.mem_finRange, true_and, decide_eq_true_eq]
  grind

private theorem commit_spec (memory : Memory M w)
    (outputs : Fin P → LocalResult (Option (Write M w))) :
    Stage.CommitSpec outputs memory
      (commit ((List.finRange P).filterMap fun p => (outputs p).value) memory) := by
  constructor
  · intro p wr hp
    have mem := (mem_candidates (outputs := outputs)).mpr ⟨p, wr, hp, rfl, rfl⟩
    have hmin := List.min?_eq_some_min (List.ne_nil_of_mem mem)
    obtain ⟨found, least⟩ := List.min?_eq_some_iff.mp hmin
    obtain ⟨q, winner, hq, addr, eq⟩ := mem_candidates.mp found
    rw [commit, hmin, Option.getD_some]
    exact ⟨⟨q, winner, hq, addr, eq.symm⟩, least _ mem⟩
  · intro a untouched
    unfold commit
    cases h : (candidates _ a).min? with
    | none => rfl
    | some word =>
      obtain ⟨_, _, submitted, eq, _⟩ := mem_candidates.mp (List.min?_mem h)
      exact (untouched submitted eq).elim

private theorem exclusive_iff_nodup (outputs : Fin P → LocalResult (Option (Write M w))) :
    Stage.Exclusive outputs ↔
      (((List.finRange P).filterMap fun p => (outputs p).value).map Write.address).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_filterMap]
  let R (p q : Fin P) := ∀ a, (outputs p).value = some a →
    ∀ b, (outputs q).value = some b → a.address ≠ b.address
  have : Std.Symm R := ⟨fun _ _ h _ ha _ hb => (h _ hb _ ha).symm⟩
  change Stage.Exclusive outputs ↔ (List.finRange P).Pairwise R
  exact ⟨fun h => (List.nodup_finRange P).imp
    (fun ne _ ha _ hb eq => ne (h ha hb eq)),
    fun h p q _ _ ha hb eq => by
      by_contra ne
      exact h.forall (List.mem_finRange p) (List.mem_finRange q) ne _ ha _ hb eq⟩

private theorem Stage.run_eq {stage : Stage P} {memory : Memory M w} (rule : WriteRule)
    (outputs : Fin P → LocalResult (Option (Write M w)))
    (evaluated : ∀ p, (stage.lane p).eval memory = some (outputs p)) :
    let writes := (List.finRange P).filterMap fun p => (outputs p).value
    stage.run rule memory =
      if rule = .crew ∧ ¬ (writes.map Write.address).Nodup then none
      else some ⟨commit writes memory, Stage.usageOf M outputs⟩ := by
  have evals : (fun p => (stage.lane p).eval memory) = fun p => some (outputs p) := funext evaluated
  have all : (List.finRange P).mapM (fun p => (stage.lane p).eval memory) =
      some ((List.finRange P).map outputs) := by
    rw [evals]
    exact List.mapM_pure (m := Option) (f := outputs)
  simp only [Stage.run, all, Option.bind_eq_bind, Option.bind_some, List.filterMap_map,
    Function.comp_apply, stageResult, Stage.usageOf]

/-- A collision invalidates an exclusive-write stage, even for equal payloads. -/
theorem Stage.run_none_of_conflict {stage : Stage P} {memory : Memory M w}
    (outputs : Fin P → LocalResult (Option (Write M w)))
    (evaluated : ∀ p, (stage.lane p).eval memory = some (outputs p))
    (conflict : ¬Stage.Exclusive outputs) : stage.run .crew memory = none := by
  rw [Stage.run_eq .crew outputs evaluated]
  exact ite_eq_left ⟨rfl, mt (exclusive_iff_nodup outputs).mpr conflict⟩

/-- Lift successful local evaluations to a checked stage, including arbitration,
the frame, and exact charges. CREW requires unique destinations. -/
theorem Stage.run_spec {rule : WriteRule} {stage : Stage P} {memory : Memory M w}
    (outputs : Fin P → LocalResult (Option (Write M w)))
    (evaluated : ∀ p, (stage.lane p).eval memory = some (outputs p))
    (exclusive : rule = .crew → Stage.Exclusive outputs) :
    ∃ out, stage.run rule memory = some out ∧
      Stage.CommitSpec outputs memory out.memory ∧ out.usage = Stage.usageOf M outputs := by
  rw [Stage.run_eq rule outputs evaluated]
  have ok := fun h => (exclusive_iff_nodup outputs).mp (exclusive h)
  rw [ite_eq_right (fun bad => bad.2 (ok bad.1))]
  exact ⟨_, rfl, commit_spec memory outputs, rfl⟩

/-- A successful exclusive-write stage gives the same result under minimum combining. -/
theorem Stage.run_minCrcw_of_crew {stage : Stage P} {memory : Memory M w}
    {out : Result M w} (h : stage.run .crew memory = some out) :
    stage.run .minCrcw memory = some out := by
  cases he : (List.finRange P).mapM (fun p => (stage.lane p).eval memory) with
  | none => simp [Stage.run, he] at h
  | some outputs =>
    by_cases hn : ((outputs.filterMap LocalResult.value).map Write.address).Nodup
    · simpa [Stage.run, he, hn] using h
    · simp [Stage.run, he, hn] at h

/-- Barrier and active work fit the processor-time budget. Even on a machine with
zero workers, the controller takes one step at the barrier. -/
theorem Stage.work_bounds {rule : WriteRule} {stage : Stage P} {memory : Memory M w}
    {out : Result M w} (run : stage.run rule memory = some out) :
    out.usage.time ≤ out.usage.work ∧ out.usage.work ≤ max 1 P * out.usage.time := by
  rw [Stage.run] at run
  obtain ⟨outputs, evals, h⟩ := Option.bind_eq_some_iff.mp run
  have len := (List.mapM_eq_some_iff_forall₂.mp evals).length_eq
  rw [List.length_finRange] at len
  dsimp only at h
  split at h
  · contradiction
  cases Option.some.inj h
  let xs := outputs.map LocalResult.steps
  let longest := (0 :: xs).max (by simp)
  change 1 + longest ≤ 1 + xs.sum ∧ 1 + xs.sum ≤ max 1 P * (1 + longest)
  constructor
  · apply Nat.add_le_add_left
    simpa [longest] using (List.le_sum_of_mem (List.max_mem (l := 0 :: xs) (by simp)))
  · have total : xs.sum ≤ P * longest := by
      have bound := xs.sum_le_length_nsmul longest
        (fun _ hx => List.le_max_of_mem (List.mem_cons_of_mem 0 hx))
      simpa only [Nat.nsmul_eq_mul, xs, List.length_map, ← len] using bound
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add (le_max_left _ _) (total.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))

/-- Bounds in terms of the active lanes. Inactive lanes use no instructions
or local registers. The barrier is charged even when all lanes are idle. -/
theorem Stage.usageOf_le {α : Type} (outputs : Fin P → LocalResult α)
    (active : Fin P → Bool) (steps registers : ℕ)
    (hsteps : ∀ p, (outputs p).steps ≤ if active p then steps else 0)
    (hregs : ∀ p, (outputs p).registers ≤ if active p then registers else 0) :
    let count := ((List.finRange P).filter active).length
    (Stage.usageOf M outputs).time ≤ 1 + steps ∧
    (Stage.usageOf M outputs).work ≤ 1 + count * steps ∧
    (Stage.usageOf M outputs).liveWords ≤ M + count * registers := by
  have sum_le (f : Fin P → ℕ) (b : ℕ) (h : ∀ p, f p ≤ if active p then b else 0) :
      ((List.finRange P).map f).sum ≤ ((List.finRange P).filter active).length * b := by
    refine (List.sum_le_sum (fun p _ => h p)).trans ?_
    rw [List.sum_map_ite]
    simp
  simp only [Stage.usageOf, Usage.ofLanes, List.map_map, Function.comp_def]
  refine ⟨Nat.add_le_add_left ?_ _, Nat.add_le_add_left (sum_le _ _ hsteps) _,
    Nat.add_le_add_left (sum_le _ _ hregs) _⟩
  apply (List.max_le_iff _).mpr
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Nat.zero_le _
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact (hsteps p).trans (by split <;> simp)

/-- The first `n` processors run the given lanes. Any remaining processors are idle.
A smaller pool runs only its own prefix of the lanes. -/
@[expose] def Stage.prefix {n : ℕ} (P : ℕ) (lanes : Fin n → Lane) : Stage P where
  lane p := if h : p.val < n then lanes ⟨p.val, h⟩ else .idle

@[simp] theorem Stage.prefix_self {P : ℕ} (lanes : Fin P → Lane) :
    Stage.prefix P lanes = Stage.mk lanes := by
  apply congrArg Stage.mk
  funext i
  exact dite_eq_left i.isLt

/-- A fitting prefix has exactly the run of its active lanes, including faults and costs. -/
theorem Stage.run_prefix {n P M w : ℕ} (fits : n ≤ P) (lanes : Fin n → Lane)
    (rule : WriteRule) (memory : Memory M w) :
    (Stage.prefix P lanes).run rule memory = (Stage.mk lanes).run rule memory := by
  induction P, fits using Nat.le_induction with
  | base => rw [Stage.prefix_self]
  | succ P fits ih =>
    rw [← ih, Stage.run, Stage.run, List.finRange_succ_last, List.mapM_append, List.mapM_map]
    have first : ((fun p => ((Stage.prefix (P + 1) lanes).lane p).eval memory) ∘
        Fin.castSucc) = fun p => ((Stage.prefix P lanes).lane p).eval memory := rfl
    rw [first]
    cases (List.finRange P).mapM (fun p => ((Stage.prefix P lanes).lane p).eval memory) with
    | none => rfl
    | some outputs =>
      simp [Stage.prefix, Nat.not_lt.mpr fits, Lane.eval_idle, stageResult,
        Usage.ofLanes, List.max, List.foldl_append]

end Cslib.PRAM
