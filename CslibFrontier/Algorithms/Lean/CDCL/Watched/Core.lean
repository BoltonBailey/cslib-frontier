/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.CDCL.Exec
public import CslibFrontier.Algorithms.Lean.CDCL.Watch
public import CslibFrontier.Algorithms.Lean.CDCL.VSIDS
public import CslibFrontier.Algorithms.Lean.CDCL.Phase
public import CslibFrontier.Algorithms.Lean.CDCL.Luby
import CslibFrontier.Foundations.Data.List.FoldMax

/-! # Core state, options, invariants, and measure for the watched CDCL solver

Options (`Options`), statistics (`Stats`), clause-reduction state (`Reduction`), watched-literal
solver state (`WExec`), propagation queue (`WExec.queue`), invariant (`WExec.Inv`), and
termination measure (`WExec.measure`, `restartBound`).
-/

public section

namespace Cslib.Algorithms.Lean.CDCL

open Cslib.Logic.PL Cslib.Logic.PL.CNF
open Cslib.Algorithms.WordRAM.ClauseCode (litCode)

variable {φ : CNF ℕ}

/-- **The minimization of the learned clauses**, MiniSat's `ccmin_mode`: none (`0`), basic (`1`),
or recursive (`2`). -/
inductive CcminMode where
  /-- No minimization (`ccmin_mode = 0`). -/
  | none
  /-- Basic minimization (`ccmin_mode = 1`): a literal goes if its negation's reason uses only
  clause literals or level-`0` literals. -/
  | basic
  /-- Recursive minimization (`ccmin_mode = 2`). -/
  | recursive
  deriving DecidableEq, Repr

/-- **Options** of the solver, after MiniSat's: VSIDS, phase saving, restarts (Luby or geometric),
learned-clause minimization, reduction, and root simplification. None affects correctness. -/
structure Options where
  /-- Choose decision variables by VSIDS. -/
  vsids : Bool := true
  /-- Choose polarities by phase saving. -/
  phaseSaving : Bool := true
  /-- Restart. -/
  restarts : Bool := true
  /-- Space restarts by the Luby sequence rather than geometrically. -/
  luby : Bool := true
  /-- Conflicts before the first restart (`restart_first`); `0` counts as `1`. -/
  restartFirst : ℕ := 100
  /-- Growth of conflicts between restarts (`restart_inc`); `0` and `1` count as `2`. -/
  restartInc : ℕ := 2
  /-- Minimization of learned clauses (`ccmin_mode`). -/
  ccminMode : CcminMode := .recursive
  /-- Forget learned clauses of low activity. -/
  reduce : Bool := true
  /-- Initial learned-clause limit divisor (`1 / learntsize_factor`). -/
  learntsDivisor : ℕ := 3
  /-- Simplification deletes input clauses satisfied at the root too (`remove_satisfied`). -/
  removeSatisfied : Bool := true
  deriving Repr

/-- The conflicts allowed before the restart numbered `i`. -/
@[expose] def Options.restartBudget (o : Options) (i : ℕ) : ℕ :=
  max 1 o.restartFirst *
    if o.luby then CDCL.luby (max 2 o.restartInc) i else max 2 o.restartInc ^ i

/-- **A restart whose budget exceeds `B`**: its index. -/
@[expose] def Options.restartRuns (o : Options) (B : ℕ) : ℕ :=
  if o.luby then 2 ^ (B.log2 + 2) - 2 else B.log2 + 1

theorem Options.lt_restartBudget (o : Options) (B : ℕ) : B < o.restartBudget (o.restartRuns B) := by
  have hlt := lt_of_lt_of_le (lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_left (Nat.le_max_left _ _) _))
    (Nat.le_mul_of_pos_left (max 2 o.restartInc ^ (B.log2 + 1)) (Nat.le_max_left 1 o.restartFirst))
  unfold restartBudget restartRuns
  cases o.luby <;> simpa [luby_pow] using hlt

/-- **Statistics** of a run, as MiniSat reports them. -/
structure Stats where
  /-- Conflicts, the last one included when the formula is unsatisfiable. -/
  conflicts : ℕ := 0
  /-- Decisions. -/
  decisions : ℕ := 0
  /-- Propagations: literals taken from the propagation queue, decisions and implied alike. -/
  propagations : ℕ := 0
  /-- Restarts. -/
  restarts : ℕ := 0
  /-- Different literals of learned clauses before minimization (`max_literals`). -/
  maxLiterals : ℕ := 0
  /-- Different literals of learned clauses (`tot_literals`). -/
  literals : ℕ := 0
  /-- Learned clauses forgotten. -/
  removed : ℕ := 0
  /-- Clauses satisfied at the root, deleted by simplification. -/
  simplified : ℕ := 0
  deriving Repr

/-- One more literal taken from the propagation queue. -/
@[expose] def Stats.propagation (s : Stats) : Stats := { s with propagations := s.propagations + 1 }

/-- One more decision. -/
@[expose] def Stats.decision (s : Stats) : Stats := { s with decisions := s.decisions + 1 }

/-- One more conflict. -/
@[expose] def Stats.conflict (s : Stats) : Stats := { s with conflicts := s.conflicts + 1 }

/-- One more conflict, learning a clause of `k` different literals, `k₀` before minimization. -/
@[expose] def Stats.learn (s : Stats) (k₀ k : ℕ) : Stats :=
  { s with
    conflicts := s.conflicts + 1, maxLiterals := s.maxLiterals + k₀, literals := s.literals + k }

/-- Whether clause `id` is a learned clause of an `n`-clause formula (`1..n` are input clauses). -/
@[expose] def isLearntId (n id : ℕ) : Bool := n < id

/-- **The reduction of the learned clauses**, after MiniSat: clause activities, learned count in the
watch store, limit in thousandths (`max_learnts`), and adjustment schedule. -/
structure Reduction where
  /-- The clause activities, by number. -/
  act : Activity
  /-- The learned clauses in the watch store. -/
  learnts : ℕ
  /-- The limit on learned clauses beyond assigned variables, in thousandths. -/
  max : ℕ
  /-- The conflicts between increases of the limit. -/
  adjust : ℕ
  /-- The conflicts left before the next increase. -/
  countdown : ℕ

/-- The reduction for a formula of `m` clauses, limit starting at `m / d` clauses in thousandths. -/
@[expose] def Reduction.init (m d : ℕ) : Reduction :=
  ⟨Activity.init 0, 0, m * 1000 / d, 100, 100⟩

/-- Update clause activities, learned count, and limit schedule after learning clause `id`. -/
@[expose]
def Reduction.learn (R : Reduction) (used : List ℕ) (id next : ℕ) (stored : Bool) : Reduction :=
  let act := (R.act.grow next).bumpEach (id :: used) 999
  let learnts := if stored then R.learnts + 1 else R.learnts
  if R.countdown ≤ 1 then
    let adjust := R.adjust + R.adjust / 2
    ⟨act, learnts, R.max + R.max / 10, adjust, adjust⟩
  else ⟨act, learnts, R.max, R.adjust, R.countdown - 1⟩

/-- Update `R` after a conflict when `o.reduce` is enabled. -/
@[expose]
def reducedWith (o : Options) (R : Reduction) (used : List ℕ) (id next : ℕ) (stored : Bool) :
    Reduction :=
  if o.reduce then R.learn used id next stored else R

/-- The state of the solver with watched literals. -/
structure WExec (φ : CNF ℕ) where
  /-- The trail, database and log. -/
  exec : Exec φ
  /-- The value of each variable on the trail. -/
  assign : Assign
  /-- The variables occurring in the database, marked. -/
  occurs : Assign
  /-- The watch store. -/
  store : WatchStore
  /-- Position on the trail of the next literal to process (`qhead`). -/
  qhead : ℕ
  /-- Clauses with fewer than two distinct literals. -/
  short : List (ℕ × Clause ℕ)
  /-- Variable activities of VSIDS. -/
  act : Activity
  /-- Variable order heap of VSIDS. -/
  order : VarOrder
  /-- Saved phases for decision polarities. -/
  phase : Phases
  /-- Learned-clause reduction state. -/
  red : Reduction
  /-- Number of decisions on the trail (`decisionLevel`). -/
  level : ℕ
  /-- Trail length at the last simplification (`simpDB_assigns`). -/
  simpAssigns : ℕ
  /-- Solver options. -/
  opts : Options
  /-- Statistics so far. -/
  stats : Stats
  /-- Candidate position on `exec.tr` of each variable (`ATrail.reasonAt` self-certifies). -/
  vpos : Array ℕ
  /-- Ping-pong scratch array reused across watch-list visits. -/
  wbuf : Array ℕ
  /-- Cleared scratch array reused across conflicts for current-level and backjump marks. -/
  marks : {A : Assign // ∀ v, A.value v = none}
  /-- Cleared scratch array reused across conflicts for `seen` and minimization clause marks. -/
  seenMarks : {A : Assign // ∀ v, A.value v = none}
  /-- Cleared scratch array reused across conflicts for the memo of clause minimization. -/
  memoMarks : {A : Assign // ∀ v, A.value v = none}

/-- The abstract trail. -/
abbrev WExec.M (S : WExec φ) : Trail := XTrail.trail S.exec.trail

/-- The literals of the trail from position `h` up, oldest first. -/
@[expose] def ATrail.queueFrom (T : ATrail) (h : ℕ) : List (Literal ℕ) :=
  (T.seg h (T.size - h)).reverse.map XEntry.lit

/-- **The literals still to be processed**, oldest first: those of the trail from `S.qhead` up. -/
@[expose] def WExec.queue (S : WExec φ) : List (Literal ℕ) := S.exec.tr.queueFrom S.qhead

theorem ATrail.queueFrom_of_le {T : ATrail} {h : ℕ} (hh : T.size ≤ h) : T.queueFrom h = [] := by
  simp [ATrail.queueFrom, Nat.sub_eq_zero_of_le hh]

theorem WExec.queue_of_le {S : WExec φ} (h : S.exec.tr.size ≤ S.qhead) : S.queue = [] :=
  ATrail.queueFrom_of_le h

/-- The queue starts with the literal at `S.qhead`. -/
theorem WExec.queue_of_lt {S : WExec φ} (h : S.qhead < S.exec.tr.size) :
    S.queue = S.exec.tr.lit S.qhead :: S.exec.tr.queueFrom (S.qhead + 1) := by
  rw [WExec.queue, ATrail.queueFrom, ATrail.queueFrom,
    show S.exec.tr.size - S.qhead = (S.exec.tr.size - (S.qhead + 1)) + 1 by omega,
    ATrail.seg_succ_bottom]
  simp [ATrail.entry_lit]

theorem WExec.lt_of_mem_queue {S : WExec φ} {x : Literal ℕ} (h : x ∈ S.queue) :
    S.qhead < S.exec.tr.size :=
  Nat.lt_of_not_ge fun hc => List.not_mem_nil (WExec.queue_of_le hc ▸ h)

/-- Pushing an entry on the trail queues its literal last. -/
theorem ATrail.queueFrom_push (T : ATrail) {h : ℕ} (hh : h ≤ T.size) (e : XEntry) :
    (T.push (litCode e.lit) e.rsnCode).queueFrom h = T.queueFrom h ++ [e.lit] := by
  rw [ATrail.queueFrom, ATrail.queueFrom, ATrail.size_push,
    show T.size + 1 - h = (T.size - h) + 1 by omega, ATrail.seg_succ,
    show h + (T.size - h) = T.size by omega, ATrail.entry_push_size,
    ATrail.seg_congr (T := T) fun i _ hi => T.entry_push_lt (by omega)]
  simp

/-- With the head at the end of the trail, pushing an entry makes it the whole queue. -/
theorem ATrail.queueFrom_push_end (T : ATrail) (e : XEntry) :
    (T.push (litCode e.lit) e.rsnCode).queueFrom T.size = [e.lit] := by
  rw [ATrail.queueFrom, ATrail.size_push, Nat.add_sub_cancel_left, ATrail.seg_succ,
    Nat.add_zero, ATrail.entry_push_size]
  rfl

theorem WExec.queue_push {S S' : WExec φ} (h : S.qhead ≤ S.exec.tr.size) (e : XEntry)
    (htr : S'.exec.tr = S.exec.tr.push (litCode e.lit) e.rsnCode) (hq : S'.qhead = S.qhead) :
    S'.queue = S.queue ++ [e.lit] := by
  rw [WExec.queue, WExec.queue, htr, hq, ATrail.queueFrom_push _ h]

theorem WExec.queue_push_end {S S' : WExec φ} (e : XEntry)
    (htr : S'.exec.tr = S.exec.tr.push (litCode e.lit) e.rsnCode)
    (hq : S'.qhead = S.exec.tr.size) : S'.queue = [e.lit] := by
  rw [WExec.queue, htr, hq, ATrail.queueFrom_push_end]

/-- **The invariant of the variable order** over the variables of `φ`. -/
abbrev WExec.OrderInv (S : WExec φ) : Prop :=
  S.order.Inv S.act φ.vars S.M S.occurs.assigned

/-- The invariant of the variable order survives assigning more variables. -/
theorem WExec.OrderInv.extend {S S' : WExec φ} (h : S.OrderInv) (horder : S'.order = S.order)
    (hact : S'.act = S.act) (hocc : S'.occurs = S.occurs)
    (hM : ∀ v ∈ Trail.vars S.M, v ∈ Trail.vars S'.M) : S'.OrderInv :=
  ⟨horder ▸ hact ▸ h.wf, horder ▸ h.pos, horder ▸ h.room, fun v hv hvM hvo =>
    horder ▸ h.covers v hv (fun h' => hvM (hM v h')) (hocc ▸ hvo)⟩

/-- The invariant of the variable order survives admitting fewer variables. -/
theorem WExec.OrderInv.restrict {S S' : WExec φ} (h : S.OrderInv) (horder : S'.order = S.order)
    (hact : S'.act = S.act) (hM : S'.M = S.M)
    (hocc : ∀ v, S'.occurs.assigned v = true → S.occurs.assigned v = true) : S'.OrderInv :=
  ⟨horder ▸ hact ▸ h.wf, horder ▸ h.pos, horder ▸ h.room, fun v hv hvM hvo =>
    horder ▸ h.covers v hv (hM ▸ hvM) (hocc v hvo)⟩

/-- **The invariant of the solver with watched literals**. -/
structure WExec.Inv (S : WExec φ) : Prop where
  exec : S.exec.Inv
  store : S.store.Inv S.exec.db S.M S.queue
  short_mem : ∀ e ∈ S.short, e ∈ S.exec.db
  short_covers : ∀ e ∈ S.exec.db, e.2.dedup.length < 2 → e ∈ S.short
  queue_nodup : S.queue.Nodup
  queue_trail : ∀ x ∈ S.queue, x ∈ Trail.lits S.M
  queue_above : ∀ x ∈ S.queue, ∀ N d M₀, S.M = N ++ ⟨d, true⟩ :: M₀ → x ∉ Trail.lits M₀
  order : S.opts.vsids = true → S.OrderInv
  assign : S.assign.Agrees S.M
  occurs : ∀ v, S.occurs.assigned v = true ↔ v ∈ S.exec.clauses.vars

/-- The invariant does not read the bookkeeping of reduction and simplification, nor statistics. -/
theorem WExec.Inv.withBookkeeping {S : WExec φ} (h : S.Inv) (red : Reduction) (simpAssigns : ℕ)
    (stats : Stats) : ({ S with red, simpAssigns, stats } : WExec φ).Inv :=
  ⟨h.exec, h.store, h.short_mem, h.short_covers, h.queue_nodup, h.queue_trail, h.queue_above,
    h.order, h.assign, h.occurs⟩

/-- Slots for variable-indexed arrays: one more than the largest variable of `φ`, or `0`. -/
@[expose] def varSlots (φ : CNF ℕ) : ℕ := φ.vars.foldl (fun m v => max m (v + 1)) 0

/-- Every variable of `φ` has a slot. -/
theorem lt_varSlots {φ : CNF ℕ} {v : ℕ} (hv : v ∈ φ.vars) : v < varSlots φ := by
  rw [varSlots, ← List.foldl_map (f := Nat.succ) (g := max)]
  exact List.mem_le_foldl_max (List.mem_map_of_mem (f := Nat.succ) hv)

/-- The initial variable order: with VSIDS, every variable of `φ`, inserted with room for all. -/
@[expose] def WExec.initOrder (φ : CNF ℕ) (o : Options) : VarOrder :=
  if o.vsids then
    (VarOrder.empty (varSlots φ)).addAll (Activity.init (varSlots φ)) φ.vars
  else VarOrder.empty 0

/-- Empty cleared scratch assignment, placed in the state while scratch arrays update in place. -/
@[expose] def WExec.cleanEmpty : {A : Assign // ∀ v, A.value v = none} :=
  ⟨⟨#[]⟩, fun v => by simp [Assign.value]⟩

/-- The initial state, with the options `o`. -/
@[expose] def WExec.init (φ : CNF ℕ) (o : Options) : WExec φ :=
  let slots := varSlots φ
  ⟨Exec.init φ, ⟨Array.replicate slots 0⟩, Assign.marks φ.vars,
    WatchStore.build #[] Assign.empty φ.lratDB, 0,
    φ.lratDB.filter fun e => e.2.dedup.length < 2, Activity.init slots, WExec.initOrder φ o,
    Phases.init slots, Reduction.init φ.length o.learntsDivisor, 0, 0, o, {},
    Array.replicate slots 0, Array.emptyWithCapacity 64,
    ⟨⟨Array.replicate slots 0⟩, Assign.value_replicate slots⟩,
    ⟨⟨Array.replicate slots 0⟩, Assign.value_replicate slots⟩,
    ⟨⟨Array.replicate slots 0⟩, Assign.value_replicate slots⟩⟩

theorem WExec.init_inv (φ : CNF ℕ) (o : Options) : (WExec.init φ o).Inv where
  exec := Exec.init_inv φ
  store := WatchStore.build_inv #[] Assign.agrees_nil φ.lratDB fun e _ hlen hf => by
    obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos (by omega : 0 < e.2.dedup.length)
    simpa [Trail.lits] using hf l (List.mem_dedup.1 hl)
  short_mem _ he := (List.mem_filter.1 he).1
  short_covers _ he hlen := List.mem_filter.2 ⟨he, by simpa using hlen⟩
  queue_nodup := List.nodup_nil
  queue_trail _ h := absurd h List.not_mem_nil
  queue_above _ h := absurd h List.not_mem_nil
  assign := Assign.agrees_replicate (varSlots φ)
  occurs v := by simpa only [WExec.init, Exec.clauses_init] using Assign.assigned_marks φ.vars v
  order hv := by
    simpa only [WExec.OrderInv, WExec.init, WExec.initOrder, show o.vsids = true from hv,
      ↓reduceIte] using VarOrder.inv_addAll_empty _ _ _ _ fun _ => lt_varSlots

/-- The number of variables of `φ`, bounding the length of the trail. -/
abbrev nvars (φ : CNF ℕ) : ℕ := φ.vars.dedup.length

/-- The measure of a state: the abstract rank weighted above the length of the queue. -/
@[expose]
def WExec.measure (S : WExec φ) : ℕ := rank φ.vars S.exec.state * (nvars φ + 2) + S.queue.length

theorem WExec.Inv.queue_length_le {S : WExec φ} (h : S.Inv) : S.queue.length ≤ nvars φ := by
  have h₁ := List.Nodup.length_le_of_subset h.queue_nodup h.queue_trail
  have h₂ := h.exec.run.length_le
  simp only [Exec.toL_trail, Trail.lits, List.length_map, WExec.M, nvars] at h₁ h₂ ⊢
  omega

/-- **A bound on the measure** of every state, plus one; so on the conflicts of a run of the loop.
-/
@[expose] def restartBound (φ : CNF ℕ) : ℕ :=
  (nvars φ * (nvars φ + 1) ^ nvars φ + 1) * (nvars φ + 2) + nvars φ + 1

theorem WExec.Inv.measure_lt_restartBound {S : WExec φ} (hS : S.Inv) :
    S.measure < restartBound φ := by
  have hq := hS.queue_length_le
  have := Nat.mul_le_mul_right (nvars φ + 2)
    (show rank φ.vars S.exec.state ≤ nvars φ * (nvars φ + 1) ^ nvars φ + 1 by
      simp only [Exec.state, ExecL.state, rank, nvars]
      omega)
  simp only [WExec.measure, restartBound]
  omega

/-- With the queue empty, no clause of the database is false if no short clause is. -/
theorem WExec.Inv.noConflict {S : WExec φ} (hS : S.Inv) (hq : S.queue = [])
    (hshort : ∀ e ∈ S.short, ¬ Trail.Falsifies S.M e.2) :
    ∀ c ∈ S.exec.clauses, ¬ Trail.Falsifies S.M c := fun _ hc =>
  let ⟨e, he, h⟩ := List.mem_map.1 hc
  h ▸ if hlen : 2 ≤ e.2.dedup.length then (hq ▸ hS.store).not_falsifies hS.exec.run.nodup he hlen
    else hshort e (hS.short_covers e he (Nat.lt_of_not_ge hlen))

/-- A variable of the trail has a literal on it. -/
theorem Trail.mem_lits_of_mem_vars {M : Trail} {v : ℕ} (h : v ∈ Trail.vars M) :
    (v, true) ∈ Trail.lits M ∨ (v, false) ∈ Trail.lits M := by
  obtain ⟨⟨⟨w, b⟩, d⟩, he, rfl⟩ := List.mem_map.1 h
  have hmem : (w, b) ∈ Trail.lits M := List.mem_map.2 ⟨_, he, rfl⟩
  cases b <;> simp [hmem]

/-- A literal that is neither true nor false is over an unassigned variable. -/
theorem not_mem_vars_of_undef {M : Trail} {l : Literal ℕ} (h₁ : l ∉ Trail.lits M)
    (h₂ : l.negate ∉ Trail.lits M) : l.1 ∉ Trail.vars M := fun hv => by
  obtain ⟨v, b⟩ := l
  rcases Trail.mem_lits_of_mem_vars hv with h | h <;> cases b <;>
    simp_all [Std.Internal.Sat.Literal.negate]

/-- The literals below a decision of a trail are on the trail. -/
theorem lits_below {N M₀ : Trail} {d x : Literal ℕ} (hx : x ∈ Trail.lits M₀) :
    x ∈ Trail.lits (N ++ ⟨d, true⟩ :: M₀) :=
  (lits_append ..).symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)

end Cslib.Algorithms.Lean.CDCL
