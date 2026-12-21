/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Scheduling.Brent
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Set.Basic

/-!
# Ordered exclusive scan on array ranges

`prescanRange` computes exclusive prefix products on a range of fixed-size arrays (`Vector`).
An indexed upsweep caches subtree products. The downsweep passes the incoming product to the
left child and its product with the left subtree's total to the right child, writing each leaf
to its original array position. Nearly equal halves handle every length without padding.

This is an executable functional refinement of the tree prescan in [Blelloch1993], §1.2,
Theorem 1.1 and Figure 1.4 (pp. 41–43), with immutable input and a separate output array.
The input operation may be noncommutative. The range and frame specifications, including
commutation for disjoint ranges, are original extensions of that correctness argument.
The job generator uses the same balanced interval split as the serial evaluator.
For a nonempty range of length `m`, it generates `m` input reads, `m - 1` reductions, one
seed, `m - 1` prefix transfers, and `m` output writes. The dependency graph links each
temporary cell's writer to its readers. Stage numbers rank the graph and bound its span.
The reference execution starts with an empty store and reads an immutable input array.
Every schedule feasible for the dependency graph computes the serial scan. The cost
model counts unit jobs. Machine refinement and machine costs remain open in #11886.

## Main definitions

* `Cslib.Algorithms.Lean.prescanRange`: exclusive scan into a selected output range.
* `Cslib.Algorithms.Lean.prescan`: exclusive scan of a whole array.
* `Cslib.Algorithms.Lean.prescanRangeJobs`: unit jobs of the two sweeps.
* `Cslib.Algorithms.Lean.prescanRangeReads`: edges from writers to readers.
* `Cslib.Algorithms.Lean.prescanRangeRun`: synchronous reference execution of a schedule.

## Main results

* `Cslib.Algorithms.Lean.getElem_prescanRange`: ordered prefixes inside the range and unchanged
  output outside it.
* `Cslib.Algorithms.Lean.prescanRange_comm`: scans into disjoint output ranges commute.
* `Cslib.Algorithms.Lean.prescanRangeJobs_spec`: exact unit-job count and output cells.
* `Cslib.Algorithms.Lean.prescanRangeJobs_dataflow`: unique writers and earlier operand producers.
* `Cslib.Algorithms.Lean.prescanRangeJobs_span_le`: logarithmic span of the dependency graph.
* `Cslib.Algorithms.Lean.exists_prescanRangeJobs_schedule`: Brent's bound for that graph.
* `Cslib.Algorithms.Lean.prescanRangeRun_output`: exclusive products and unwritten cells.
* `Cslib.Algorithms.Lean.prescanRangeRun_total`: the total product of the nonempty range.
* `Cslib.Algorithms.Lean.prescanRangeRun_getD`: the scheduled output agrees with the serial scan.
-/

public section

namespace Cslib.Algorithms.Lean

variable {α : Type*} {n : Nat}

private inductive PrescanTree (α : Type*) (n : Nat) where
  | empty
  | leaf (index : Fin n) (value : α)
  | node (total : α) (left right : PrescanTree α n)

private def PrescanTree.total [One α] : PrescanTree α n → α
  | .empty => 1
  | .leaf _ value => value
  | .node total _ _ => total

private def PrescanTree.join [One α] [Mul α]
    (left right : PrescanTree α n) : PrescanTree α n :=
  .node (left.total * right.total) left right

private def PrescanTree.upsweep [One α] [Mul α] (xs : Vector α n) (start count : Nat)
    (valid : start + count ≤ n) : PrescanTree α n :=
  match count with
  | 0 => .empty
  | 1 => .leaf ⟨start, by lia⟩ xs[start]
  | count + 2 =>
    let half := (count + 2) / 2
    join (upsweep xs start half (by dsimp [half]; lia))
      (upsweep xs (start + half) (count + 2 - half) (by dsimp [half]; lia))
termination_by count
decreasing_by all_goals dsimp [half]; lia

private def PrescanTree.downsweep [One α] [Mul α] :
    PrescanTree α n → α → Vector α n → Vector α n
  | .empty, _, out => out
  | .leaf index _, acc, out => out.set index.val acc index.isLt
  | .node _ left right, acc, out =>
    right.downsweep (acc * left.total) (left.downsweep acc out)

private theorem extract_prod_split [Monoid α] (xs : Array α) {start mid stop : Nat}
    (left : start ≤ mid) (right : mid ≤ stop) :
    (xs.extract start stop).prod = (xs.extract start mid).prod * (xs.extract mid stop).prod := by
  rw [← Array.prod_append, Array.extract_append_extract,
    Nat.min_eq_left left, Nat.max_eq_right right]

private theorem extract_prod_singleton [Monoid α] (xs : Vector α n) (i : Fin n) :
    (xs.toArray.extract i.val (i.val + 1)).prod = xs[i.val] := by
  rw [Array.extract_succ_right (by omega) (by simp), Array.extract_empty_of_stop_le_start le_rfl]
  simp

private theorem PrescanTree.upsweep_spec [Monoid α] (xs : Vector α n) (start count : Nat)
    (valid : start + count ≤ n) :
    (upsweep xs start count valid).total = (xs.toArray.extract start (start + count)).prod ∧
      ∀ (acc : α) (out : Vector α n) (i : Nat) (hi : i < n),
        ((upsweep xs start count valid).downsweep acc out)[i] =
          if start ≤ i ∧ i < start + count then
            acc * (xs.toArray.extract start i).prod else out[i] := by
  fun_induction upsweep xs start count valid with
  | case1 => simp [total, downsweep, Array.extract_empty_of_stop_le_start le_rfl]
  | case2 start =>
    refine ⟨(extract_prod_singleton xs ⟨start, by omega⟩).symm, fun acc out i hi => ?_⟩
    simp only [downsweep, Vector.getElem_set]
    split_ifs <;> grind [Array.extract_empty_of_stop_le_start, mul_one]
  | case3 start count valid half _ ihl ihr =>
    have hend : start + half + (count + 2 - half) = start + (count + 2) := by omega
    refine ⟨by rw [join, total, ihl.1, ihr.1,
        ← extract_prod_split xs.toArray (by omega) (by omega), hend], fun acc out i hi => ?_⟩
    rw [join, downsweep, ihr.2, ihl.2, ihl.1, hend]
    split_ifs with h1 <;> try first | rfl | omega
    rw [mul_assoc, ← extract_prod_split xs.toArray (by omega) h1.1]

/-- Write exclusive products of `xs[start … start + count)` into the corresponding cells of
`out`, beginning with `init`. The input and output are fixed-size arrays, and every indexed
read and write is checked. The other output cells are preserved. -/
def prescanRange [Monoid α] (xs : Vector α n) (start count : Nat) (init : α)
    (out : Vector α n) (valid : start + count ≤ n) : Vector α n :=
  (PrescanTree.upsweep xs start count valid).downsweep init out

/-- Inside the selected range, the output is the incoming product followed by all preceding
inputs in their original order. Every other output cell retains its original value. -/
theorem getElem_prescanRange [Monoid α] (xs : Vector α n) (start count : Nat) (init : α)
    (out : Vector α n) (valid : start + count ≤ n) (i : Nat) (hi : i < n) :
    (prescanRange xs start count init out valid)[i] =
      if start ≤ i ∧ i < start + count then
        init * (xs.toArray.extract start i).prod else out[i] :=
  (PrescanTree.upsweep_spec xs start count valid).2 init out i hi

/-- Scans with fixed input arrays and disjoint output ranges commute. This is a functional
statement about their writes; it does not posit a concurrent runtime or memory model. -/
theorem prescanRange_comm [Monoid α] (xs ys : Vector α n) (a ac b bc : Nat) (x y : α)
    (out : Vector α n) (ha : a + ac ≤ n) (hb : b + bc ≤ n)
    (disjoint : Disjoint (Set.Ico a (a + ac)) (Set.Ico b (b + bc))) :
    prescanRange xs a ac x (prescanRange ys b bc y out hb) ha =
      prescanRange ys b bc y (prescanRange xs a ac x out ha) hb := by
  ext i hi
  simp only [getElem_prescanRange]
  split_ifs with h1 h2 <;> try rfl
  exact (Set.disjoint_left.mp disjoint h1 h2).elim

/-- Exclusive prefix products of a fixed-size array, computed by indexed upsweep and downsweep.
The first output is `1`; an empty input returns an empty array. -/
def prescan [Monoid α] (xs : Vector α n) : Vector α n :=
  prescanRange xs 0 n 1 xs (by lia)

/-- Each output is the ordered product of all inputs at strictly smaller indices. -/
theorem getElem_prescan [Monoid α] (xs : Vector α n) (i : Nat) (hi : i < n) :
    (prescan xs)[i] = (xs.toArray.extract 0 i).prod := by
  simp [prescan, getElem_prescanRange, hi]

/-! ## Staged unit jobs for the two sweeps -/

/-- Each scan operation reads immutable inputs or temporary cells. Subtree totals are
indexed by start and length. Prefixes are indexed by the start of the receiving subtree. -/
inductive PrescanOp (n : ℕ) where
  /-- Read one input into its length-one total cell. -/
  | read (index : Fin n)
  /-- Multiply adjacent subtree totals in left-to-right order. -/
  | reduce (start leftLength rightLength : ℕ)
  /-- Install the supplied initial prefix at the start of the range. -/
  | seed (start : ℕ)
  /-- Multiply the incoming prefix by the left total to supply the right subtree. -/
  | advance (start leftLength : ℕ)
  /-- Copy the prefix at this leaf into its output cell. -/
  | write (index : Fin n)

/-- Symbolic destinations in the staged scan. The input array is immutable and separate. -/
inductive PrescanCell where
  /-- Total of the subtree covering this interval. -/
  | total (start length : ℕ)
  /-- Incoming prefix at this index. -/
  | prefix (index : ℕ)
  /-- Output at this index. -/
  | output (index : ℕ)
  deriving DecidableEq

/-- The cell written by an operation. -/
@[expose] def PrescanOp.target : PrescanOp n → PrescanCell
  | .read i => .total i.val 1
  | .reduce start left right => .total start (left + right)
  | .seed start => .prefix start
  | .advance start left => .prefix (start + left)
  | .write i => .output i.val

/-- An indexed operation and its stage rank in the scan's dependency graph. -/
structure PrescanJob (n : ℕ) where
  /-- Greater than the stage rank of each producer this job reads. -/
  stage : ℕ
  /-- The operation executed by the job. -/
  op : PrescanOp n

private def prescanSweepJobs (start count : ℕ) (valid : start + count ≤ n)
    (up down : ℕ) : List (PrescanJob n) :=
  match count with
  | 0 => []
  | 1 => [⟨up, .read ⟨start, by omega⟩⟩, ⟨down, .write ⟨start, by omega⟩⟩]
  | count + 2 =>
    let half := (count + 2) / 2
    let rest := count + 2 - half
    ⟨up, .reduce start half rest⟩ :: ⟨down, .advance start half⟩ ::
      (prescanSweepJobs start half (by dsimp [half]; omega) (up - 1) (down + 1) ++
        prescanSweepJobs (start + half) rest (by dsimp [rest, half]; omega)
          (up - 1) (down + 1))
termination_by count
decreasing_by all_goals dsimp [rest, half]; omega

private theorem prescanSweepJobs_spec (start count : ℕ) (valid : start + count ≤ n)
    (up down : ℕ) (hcount : count ≤ 2 ^ up) :
    let jobs := prescanSweepJobs start count valid up down
    jobs.length = 2 * (2 * count - 1) ∧
      (∀ j ∈ jobs, j.stage < down + up + 1) ∧
      ∀ i, .output i ∈ jobs.map (fun j => j.op.target) ↔ start ≤ i ∧ i < start + count := by
  fun_induction prescanSweepJobs start count valid up down with
  | case1 => simp
  | case2 => grind [PrescanOp.target]
  | case3 start up down count valid half rest _ ihl ihr =>
    have hpow : count + 2 ≤ 2 ^ (up - 1) * 2 := by cases up <;> grind [pow_succ]
    grind [ihl (by omega), ihr (by omega), PrescanOp.target]

/-- Operands that require a producer job. The input of a leaf read is supplied by the
immutable input array, and the input of a seed is supplied by the caller. -/
@[expose] def PrescanOp.dependencies : PrescanOp n → List PrescanCell
  | .reduce start left right => [.total start left, .total (start + left) right]
  | .advance start left => [.prefix start, .total start left]
  | .write i => [.prefix i.val]
  | _ => []

private def PrescanCell.inSubtree (start count : ℕ) : PrescanCell → Prop
  | .total i len => start ≤ i ∧ 0 < len ∧ i + len ≤ start + count
  | .prefix i => start < i ∧ i < start + count
  | .output i => start ≤ i ∧ i < start + count

private theorem prescanSweepJobs_targets {n : ℕ} (start count : ℕ) (valid : start + count ≤ n)
    (up down : ℕ) :
    let cells := (prescanSweepJobs start count valid up down).map (fun j => j.op.target)
    cells.Nodup ∧ ∀ c ∈ cells, c.inSubtree start count := by
  fun_induction prescanSweepJobs start count valid up down <;>
    simp only [List.map_nil, List.map_cons, List.map_append, List.nodup_nil, List.nodup_cons,
      List.nodup_append, PrescanOp.target] at * <;>
    grind [PrescanCell.inSubtree]

private theorem prescanSweepJobs_total {n : ℕ} (start count : ℕ) (valid : start + count ≤ n)
    (up down : ℕ) (hp : 0 < count) :
    ∃ j ∈ prescanSweepJobs start count valid up down,
      j.op.target = .total start count ∧ j.stage = up := by
  fun_induction prescanSweepJobs start count valid up down with
  | case1 => omega
  | case2 | case3 => exact ⟨_, List.mem_cons_self, by grind [PrescanOp.target], rfl⟩

private theorem prescanSweepJobs_dependencies {n : ℕ} (start count : ℕ)
    (valid : start + count ≤ n) (up down : ℕ) (horder : up < down) (hcount : count ≤ 2 ^ up)
    (job : PrescanJob n) (hj : job ∈ prescanSweepJobs start count valid up down)
    (cell : PrescanCell) (hc : cell ∈ job.op.dependencies) :
    (cell = .prefix start ∧ down ≤ job.stage) ∨
      ∃ writer ∈ prescanSweepJobs start count valid up down,
        writer.op.target = cell ∧ writer.stage < job.stage := by
  fun_induction prescanSweepJobs start count valid up down with
  | case1 => simp at hj
  | case2 => grind [PrescanOp.dependencies]
  | case3 start up down count valid half rest _ ihl ihr =>
    have hpow : count + 2 ≤ 2 ^ (up - 1) * 2 := by cases up <;> grind [pow_succ]
    obtain ⟨_, hL, h1⟩ :=
      prescanSweepJobs_total (n := n) start half (by omega) (up - 1) (down + 1) (by omega)
    obtain ⟨_, hR, h2⟩ :=
      prescanSweepJobs_total (n := n) (start + half) rest (by omega) (up - 1) (down + 1) (by omega)
    rcases by simpa only [List.mem_cons, List.mem_append] using hj with rfl | rfl | hj | hj <;>
      try grind [PrescanOp.dependencies]
    exact (ihr (by omega) (by omega) hj).elim
      (fun ⟨e, h⟩ => .inr ⟨⟨down, .advance start half⟩, by simp, e.symm, by grind⟩) (by grind)

/-- Unit jobs in a balanced exclusive scan. List indices identify the jobs. Execution
order is governed by `prescanRangeReads`. -/
def prescanRangeJobs (start count : ℕ) (valid : start + count ≤ n) : List (PrescanJob n) :=
  let height := Nat.clog 2 count
  if count = 0 then []
  else ⟨height + 1, .seed start⟩ :: prescanSweepJobs start count valid height (height + 2)

/-- A dependency edge from a writer to a job that reads its target cell. -/
@[expose] def prescanRangeReads {start count : ℕ} {valid : start + count ≤ n}
    (writer reader : Fin (prescanRangeJobs start count valid).length) : Prop :=
  (prescanRangeJobs start count valid)[writer.val].op.target ∈
    (prescanRangeJobs start count valid)[reader.val].op.dependencies

/-- Each cell written by the staged scan has a single producer, and every temporary operand
is produced by a prerequisite of the job that reads it. -/
theorem prescanRangeJobs_dataflow (start count : ℕ) (valid : start + count ≤ n) :
    let jobs := prescanRangeJobs start count valid
    (jobs.map (fun j => j.op.target)).Nodup ∧
      ∀ (reader : Fin jobs.length) (cell : PrescanCell),
        cell ∈ jobs[reader.val].op.dependencies →
          ∃ writer : Fin jobs.length, jobs[writer.val].op.target = cell ∧
            jobs[writer.val].stage < jobs[reader.val].stage := by
  have htar := prescanSweepJobs_targets start count valid (Nat.clog 2 count) (Nat.clog 2 count + 2)
  have hdeps := prescanSweepJobs_dependencies start count valid (Nat.clog 2 count)
    (Nat.clog 2 count + 2) (by omega) (Nat.le_pow_clog (by decide) count)
  refine ⟨by grind [prescanRangeJobs, List.nodup_cons, PrescanOp.target, PrescanCell.inSubtree],
    fun reader cell hc => ?_⟩
  have hmem := List.getElem_mem reader.isLt
  simp only [Fin.exists_iff]
  grind [prescanRangeJobs, PrescanOp.dependencies, List.mem_iff_getElem, PrescanOp.target]

/-- The staged scan's total job count, and the output cells it writes.
For the empty range, natural-number subtraction makes the count zero. -/
theorem prescanRangeJobs_spec (start count : ℕ) (valid : start + count ≤ n) :
    let jobs := prescanRangeJobs start count valid
    jobs.length = 4 * count - 1 ∧
      ∀ i, .output i ∈ jobs.map (fun j => j.op.target) ↔ start ≤ i ∧ i < start + count := by
  have hspec := prescanSweepJobs_spec start count valid (Nat.clog 2 count) (Nat.clog 2 count + 2)
    (Nat.le_pow_clog (by decide) count)
  grind [prescanRangeJobs, PrescanOp.target]

private theorem prescanRangeJob_stage_lt {start count : ℕ} {valid : start + count ≤ n}
    (j : Fin (prescanRangeJobs start count valid).length) :
    (prescanRangeJobs start count valid)[j.val].stage < 2 * Nat.clog 2 count + 3 := by
  have hspec := prescanSweepJobs_spec start count valid (Nat.clog 2 count) (Nat.clog 2 count + 2)
    (Nat.le_pow_clog (by decide) count)
  grind [prescanRangeJobs, List.getElem_mem j.isLt]

private theorem prescanRangeReads.stage_lt {start count : ℕ} {valid : start + count ≤ n}
    {a b : Fin (prescanRangeJobs start count valid).length}
    (h : prescanRangeReads (valid := valid) a b) :
    (prescanRangeJobs start count valid)[a.val].stage <
      (prescanRangeJobs start count valid)[b.val].stage := by
  obtain ⟨hn, hready⟩ := prescanRangeJobs_dataflow start count valid
  obtain ⟨writer, hw, hp⟩ := hready b _ h
  exact (Fin.ext ((hn.getElem_inj (i := writer.val) (j := a.val) (hi := by simp)
    (hj := by simp)).mp (by simpa using hw))) ▸ hp

private def prescanRangeRank {start count : ℕ} {valid : start + count ≤ n}
    (j : Fin (prescanRangeJobs start count valid).length) : Fin (2 * Nat.clog 2 count + 3) :=
  ⟨(prescanRangeJobs start count valid)[j.val].stage, prescanRangeJob_stage_lt j⟩

open Scheduling.Precedence in
/-- The dependency graph of a balanced scan has logarithmic span. -/
theorem prescanRangeJobs_span_le (start count : ℕ) (valid : start + count ≤ n) :
    span (prescanRangeReads (valid := valid)) (fun _ => 1) ≤
      ((2 * Nat.clog 2 count + 3 : ℕ) : ℕ∞) :=
  span_unit_le_of_rank prescanRangeRank (fun _ _ h => h.stage_lt)

open Scheduling.Precedence in
/-- Brent's bound for the scan's unit jobs on a positive number of processors. -/
theorem exists_prescanRangeJobs_schedule (start count : ℕ) (valid : start + count ≤ n)
    (processors : ℕ) (hp : 0 < processors) :
    ∃ schedule,
      IsFeasible processors (prescanRangeReads (valid := valid)) (fun _ => 1) schedule ∧
      processors * makespan (fun _ => 1) schedule ≤
        4 * count - 1 + (processors - 1) * (2 * Nat.clog 2 count + 3) := by
  obtain ⟨s, hf, h⟩ := exists_isFeasible_mul_makespan_le_of_rank
    (prec := prescanRangeReads) processors hp prescanRangeRank (fun _ _ h => h.stage_lt)
  exact ⟨s, hf, by simpa [(prescanRangeJobs_spec start count valid).1] using h⟩

/-- Compute one operation's value from the immutable input, initial prefix and current store.
A read from an unwritten temporary cell returns `none`. -/
@[expose] def PrescanOp.eval [Mul α] (op : PrescanOp n) (xs : Vector α n) (init : α)
    (store : PrescanCell → Option α) : Option α :=
  match op with
  | .read i => some xs[i.val]
  | .reduce start left right => do
    let x ← store (.total start left)
    let y ← store (.total (start + left) right)
    pure (x * y)
  | .seed _ => some init
  | .advance start left => do
    let acc ← store (.prefix start)
    let x ← store (.total start left)
    pure (acc * x)
  | .write i => store (.prefix i.val)

private theorem PrescanOp.eval_congr [Mul α] (op : PrescanOp n) (xs : Vector α n)
    (init : α) {a b : PrescanCell → Option α} (h : ∀ c ∈ op.dependencies, a c = b c) :
    op.eval xs init a = op.eval xs init b := by
  cases op <;> simp_all [PrescanOp.eval, PrescanOp.dependencies]

private def prescanCellValue [Monoid α] (xs : Vector α n) (base : ℕ) (init : α) :
    PrescanCell → α
  | .total start count => (xs.toArray.extract start (start + count)).prod
  | .prefix i | .output i => init * (xs.toArray.extract base i).prod

private theorem prescanRangeJobs_eval [Monoid α] (xs : Vector α n) (start count : ℕ)
    (valid : start + count ≤ n) (init : α) (j : PrescanJob n)
    (hj : j ∈ prescanRangeJobs start count valid) :
    j.op.eval xs init (some ∘ prescanCellValue xs start init) =
      some (prescanCellValue xs start init j.op.target) := by
  have hwf : ∀ s c v u d (job : PrescanJob n), job ∈ prescanSweepJobs s c v u d →
      (∀ t, job.op ≠ .seed t) ∧ ∀ t l, job.op = .advance t l → s ≤ t := fun s c v u d => by
    fun_induction prescanSweepJobs s c v u d <;> grind
  cases hop : j.op <;> simp only [PrescanOp.eval, PrescanOp.target, prescanCellValue,
    Function.comp_apply, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  · exact congrArg some (extract_prod_singleton xs _).symm
  · rw [← Nat.add_assoc, ← extract_prod_split xs.toArray (by omega) (by omega)]
  · next s =>
    simp [show s = start by grind [prescanRangeJobs], Array.extract_empty_of_stop_le_start le_rfl]
  · rw [mul_assoc,
      ← extract_prod_split xs.toArray (by grind [prescanRangeJobs]) (Nat.le_add_right _ _)]

/-- Store after `time` unit slots of the given schedule. Jobs in a slot read the store from
the start of that slot. Cells start unwritten. The per-cell lookup describes the slot's
writes and serves as a reference semantics for the unit-job model. -/
def prescanRangeRun [Mul α] (xs : Vector α n) (start count : ℕ) (valid : start + count ≤ n)
    (init : α) (schedule : Fin (prescanRangeJobs start count valid).length → ℕ) :
    ℕ → PrescanCell → Option α
  | 0 => fun _ => none
  | time + 1 => fun cell =>
    let jobs := prescanRangeJobs start count valid
    let store := prescanRangeRun xs start count valid init schedule time
    match (List.finRange jobs.length).find? (fun j =>
        decide (schedule j = time ∧ jobs[j.val].op.target = cell)) with
    | some j => jobs[j.val].op.eval xs init store
    | none => store cell

open Scheduling.Precedence in
private theorem prescanRangeRun_spec [Monoid α] (xs : Vector α n) (start count : ℕ)
    (valid : start + count ≤ n) (init : α) {processors : ℕ}
    {schedule : Fin (prescanRangeJobs start count valid).length → ℕ}
    (hf : IsFeasible processors (prescanRangeReads (valid := valid)) (fun _ => 1) schedule)
    (time : ℕ) (cell : PrescanCell) :
    let jobs := prescanRangeJobs start count valid
    prescanRangeRun xs start count valid init schedule time cell =
      if ∃ j : Fin jobs.length, schedule j < time ∧ jobs[j.val].op.target = cell then
        some (prescanCellValue xs start init cell) else none := by
  induction time generalizing cell with
  | zero => simp [prescanRangeRun]
  | succ time ih =>
    dsimp only [prescanRangeRun] at ih ⊢
    cases hfind : List.find? _ _ with
    | some j =>
      obtain ⟨hj, ht⟩ : schedule j = time ∧ _ = cell := by simpa using List.find?_some hfind
      rw [ite_eq_left ⟨j, by omega, ht⟩, ← ht]
      refine (PrescanOp.eval_congr _ _ _ fun c hc => ?_).trans
        (prescanRangeJobs_eval xs start count valid init _ (List.getElem_mem j.isLt))
      obtain ⟨w, hw, _⟩ := (prescanRangeJobs_dataflow start count valid).2 j c hc
      exact (ih c).trans (ite_eq_left ⟨w, hj ▸ hf.prec_le w j (show _ ∈ _ from hw.symm ▸ hc), hw⟩)
    | none =>
      exact (ih cell).trans (if_congr (exists_congr fun j => by
        grind [List.find?_eq_none.mp hfind j (List.mem_finRange j)]) rfl rfl)

open Scheduling.Precedence in
/-- At the end of any feasible unit-job schedule, the partial output contains the exclusive
prefix product at each selected index. Every output outside the selected range is unwritten. -/
theorem prescanRangeRun_output [Monoid α] (xs : Vector α n) (start count : ℕ)
    (valid : start + count ≤ n) (init : α) {processors : ℕ}
    {schedule : Fin (prescanRangeJobs start count valid).length → ℕ}
    (hf : IsFeasible processors (prescanRangeReads (valid := valid)) (fun _ => 1) schedule)
    (i : Fin n) :
    prescanRangeRun xs start count valid init schedule (makespan (fun _ => 1) schedule)
        (.output i.val) =
      if start ≤ i.val ∧ i.val < start + count then
        some (init * (xs.toArray.extract start i.val).prod) else none := by
  rw [prescanRangeRun_spec xs start count valid init hf]
  have hlt : ∀ j, schedule j < makespan (fun _ => 1) schedule := le_makespan (fun _ => 1) schedule
  simp only [hlt, true_and, ← (prescanRangeJobs_spec start count valid).2 i.val,
    List.mem_iff_getElem, List.getElem_map, List.length_map, Fin.exists_iff, prescanCellValue]

open Scheduling.Precedence in
/-- The root total after any feasible schedule of a nonempty range is its ordered product. -/
theorem prescanRangeRun_total [Monoid α] (xs : Vector α n) (start count : ℕ)
    (valid : start + count ≤ n) (init : α) {processors : ℕ}
    {schedule : Fin (prescanRangeJobs start count valid).length → ℕ}
    (hf : IsFeasible processors (prescanRangeReads (valid := valid)) (fun _ => 1) schedule)
    (hcount : 0 < count) :
    prescanRangeRun xs start count valid init schedule (makespan (fun _ => 1) schedule)
      (.total start count) = some (xs.toArray.extract start (start + count)).prod := by
  obtain ⟨job, hj, ht, _⟩ := prescanSweepJobs_total start count valid (Nat.clog 2 count)
    (Nat.clog 2 count + 2) hcount
  obtain ⟨j, hj', he⟩ := List.mem_iff_getElem.mp
    (show job ∈ prescanRangeJobs start count valid by simp [prescanRangeJobs, hcount.ne', hj])
  rw [prescanRangeRun_spec xs start count valid init hf]
  exact ite_eq_left ⟨⟨j, hj'⟩, le_makespan (fun _ => 1) schedule ⟨j, hj'⟩, he.symm ▸ ht⟩

open Scheduling.Precedence in
/-- Committing the scheduled jobs' partial output to the initial array recovers the serial
exclusive scan, for every feasible schedule of the same jobs. -/
theorem prescanRangeRun_getD [Monoid α] (xs out : Vector α n) (start count : ℕ)
    (valid : start + count ≤ n) (init : α) {processors : ℕ}
    {schedule : Fin (prescanRangeJobs start count valid).length → ℕ}
    (hf : IsFeasible processors (prescanRangeReads (valid := valid)) (fun _ => 1) schedule)
    (i : Fin n) :
    (prescanRangeRun xs start count valid init schedule (makespan (fun _ => 1) schedule)
        (.output i.val)).getD out[i.val] = (prescanRange xs start count init out valid)[i.val] := by
  rw [prescanRangeRun_output xs start count valid init hf, getElem_prescanRange]
  split <;> rfl

end Cslib.Algorithms.Lean
