/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ExactDistinct
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.FinRange
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Moser's resampling algorithm for `k`-SAT

Moser's algorithm [Moser, Algorithms 2.1 and 2.2][Moser2009] searches for a satisfying assignment
of a CNF formula `φ` by local corrections. `Solve` starts from a random assignment and scans the
clauses. On a violated clause `C` it calls `Fix C`, which resamples the variables of `C` with fresh
random bits and then, as long as some clause sharing a variable with `C` (`C` included) is
violated, calls `Fix D` on the first such clause `D`.

The randomness is an explicit tape `x : ℕ → Bool`. The initial assignment is `x 0, …, x (n - 1)`,
and the `j`-th resampling gives the `i`-th variable of its clause the bit `x (n + j k + i)`. The
recursion of `Fix` is unrolled into a machine whose state records the stack of active `Fix` calls,
the position of the scan of `Solve`, the resampled clauses and the current assignment. A run is
given a *budget* of `t` resamplings: when the next move would resample for the `t + 1`-st time,
the machine stops instead.

Every run stops within `m + 2 t` steps, where `m` is the number of clauses
(`move_final_eq_stop`). A run that does not use up its budget ends with a satisfying assignment
(`eval_final_of_not_exhausts`), and a run with budget `t` reads only the first `n + t k` tape bits
(`exhausts_congr`). The
entropy-compression argument bounding the number of tapes that use up the budget is in
`CslibFrontier.Logics.Propositional.CNF.Moser.Compression`, and its probabilistic consequences are
in
`CslibFrontier.Logics.Propositional.CNF.Moser.Probability`.

`Fix` takes the first violated clause in index order, as Moser takes the lexicographically first
one. In Fortnow's exposition [Fortnow2009], `Solve` calls `Fix` on a violated clause as long as
there is one. Here `Solve` is a variant making a single pass over the clauses, which is equivalent
by the invariant `Sound`: every violated clause lies at or after the scan position or shares a
variable with an active `Fix` call. So when the last `Fix` call returns, the clauses before the
scan position are satisfied, and the scan reaches the first violated clause
(`eval_of_lt_of_move_eq_root`). The restarts of Moser's Algorithm 2.2, which serve his
running-time analysis, are omitted.

## Main definitions

* `Cslib.Logic.PL.Moser.Shares`, `Cslib.Logic.PL.Moser.neighbors`, `Cslib.Logic.PL.Moser.degree`:
  clauses sharing a variable.
* `Cslib.Logic.PL.Moser.resample`: resampling a clause from the tape.
* `Cslib.Logic.PL.Moser.State`, `Cslib.Logic.PL.Moser.move`, `Cslib.Logic.PL.Moser.step`,
  `Cslib.Logic.PL.Moser.run`, `Cslib.Logic.PL.Moser.final`: the machine.
* `Cslib.Logic.PL.Moser.Exhausts`: the run uses up its budget of resamplings.

## Main results

* `Cslib.Logic.PL.Moser.move_final_eq_stop`: every run stops within `m + 2 t` steps.
* `Cslib.Logic.PL.Moser.eval_final_of_not_exhausts`: **correctness**.
* `Cslib.Logic.PL.Moser.eval_of_lt_of_move_eq_root`: `Solve` fixes the first violated clause.
* `Cslib.Logic.PL.Moser.Exhausts.mono`, `Cslib.Logic.PL.Moser.final_eq_of_not_exhausts`: runs with
  larger budgets.
* `Cslib.Logic.PL.Moser.exhausts_congr`: a run with budget `t` reads `n + t k` tape bits.

## References

* [R. A. Moser, *A constructive proof of the Lovász Local Lemma*][Moser2009]
* [L. Fortnow, *A Kolmogorov Complexity Proof of the Lovász Local Lemma*][Fortnow2009]
-/

public section

namespace Cslib.Logic.PL

open Finset

namespace Moser

variable {n : ℕ}

/-! ### Clauses and resampling -/

/-- The variables of a clause, in order of occurrence. -/
abbrev vbl (c : Clause (Fin n)) : List (Fin n) := c.map Prod.fst

/-- Two clauses share a variable. -/
@[expose] def Shares (c d : Clause (Fin n)) : Prop := ∃ v ∈ vbl c, v ∈ vbl d

instance (c d : Clause (Fin n)) : Decidable (Shares c d) :=
  inferInstanceAs (Decidable (∃ v ∈ vbl c, v ∈ vbl d))

theorem shares_self {c : Clause (Fin n)} (hc : c ≠ []) : Shares c c := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c hc
  exact ⟨l.1, List.mem_map.2 ⟨l, hl, rfl⟩, List.mem_map.2 ⟨l, hl, rfl⟩⟩

/-- Replace the values of the variables of `c` by tape bits: the `i`-th variable of `c` receives
`x (o + i)`, and every other variable keeps its value. -/
@[expose] def resample (c : Clause (Fin n)) (x : ℕ → Bool) (o : ℕ) (σ : Fin n → Bool) :
    Fin n → Bool :=
  fun v => if v ∈ vbl c then x (o + (vbl c).idxOf v) else σ v

/-- Undo the resampling of a clause that was violated before it: its variables get the values that
falsify their literals. -/
@[expose] def unresample (c : Clause (Fin n)) (σ : Fin n → Bool) : Fin n → Bool :=
  fun v => match c.find? (fun l => l.1 == v) with
    | some l => !l.2
    | none => σ v

theorem resample_of_not_mem {c : Clause (Fin n)} {x : ℕ → Bool} {o : ℕ} {σ : Fin n → Bool}
    {v : Fin n} (h : v ∉ vbl c) : resample c x o σ v = σ v := ite_eq_right h

theorem resample_getElem {c : Clause (Fin n)} (hc : (vbl c).Nodup) (x : ℕ → Bool) (o : ℕ)
    (σ : Fin n → Bool) (i : ℕ) (hi : i < (vbl c).length) :
    resample c x o σ (vbl c)[i] = x (o + i) := by
  rw [resample, ite_eq_left (List.getElem_mem hi), hc.idxOf_getElem]

/-- A violated clause is recovered from its resampling. -/
theorem unresample_resample {c : Clause (Fin n)} {σ : Fin n → Bool} (hc : c.eval σ = false)
    (x : ℕ → Bool) (o : ℕ) : unresample c (resample c x o σ) = σ := by
  funext v
  simp only [unresample]
  cases h : c.find? (fun l => l.1 == v) with
  | some l => grind [Clause.eval_eq_false_iff, List.mem_of_find?_eq_some]
  | none => exact resample_of_not_mem (by grind [List.find?_eq_none])

theorem eval_resample_of_not_shares {c d : Clause (Fin n)} (h : ¬Shares c d) (x : ℕ → Bool)
    (o : ℕ) (σ : Fin n → Bool) : d.eval (resample c x o σ) = d.eval σ :=
  Clause.eval_congr fun l hl =>
    resample_of_not_mem fun hv => h ⟨l.1, hv, List.mem_map_of_mem hl⟩

/-- Resampling only reads the tape bits `x o, …, x (o + |c| - 1)`. -/
theorem resample_congr {c : Clause (Fin n)} {x y : ℕ → Bool} {o : ℕ}
    (h : ∀ i < (vbl c).length, x (o + i) = y (o + i)) (σ : Fin n → Bool) :
    resample c x o σ = resample c y o σ := by
  funext v
  grind [resample, List.idxOf_lt_length_of_mem]

/-! ### The machine -/

/-- The control state of `Fix`/`Solve`: the stack of active `Fix` calls (innermost first), the
position of the scan of `Solve`, and the resampled clauses (latest first). -/
structure Control (m : ℕ) where
  /-- The active `Fix` calls, innermost first. -/
  stack : List (Fin m)
  /-- The position of the scan of `Solve`. -/
  ptr : ℕ
  /-- The resampled clauses, latest first. -/
  trace : List (Fin m)

/-- A state of `Fix`/`Solve`: the control state and the current assignment. -/
structure State (n m : ℕ) extends Control m where
  /-- The current assignment. -/
  assignment : Fin n → Bool

/-- The moves of the machine. -/
inductive Move (m : ℕ) where
  /-- `Solve` passes over a satisfied clause. -/
  | skip
  /-- `Solve` calls `Fix c` on the violated clause `c` at its scan position. -/
  | root (c : Fin m)
  /-- `Fix` calls `Fix d` on the first violated clause `d`, at position `pos` among the clauses
  sharing a variable with the innermost call. -/
  | child (pos : ℕ) (d : Fin m)
  /-- The innermost `Fix` call returns. -/
  | pop
  /-- The run is over: `Solve` has finished its scan, or the budget of resamplings is used up. -/
  | stop

variable (φ : CNF (Fin n))

/-- The clauses sharing a variable with clause `c` (including `c`, if it is nonempty), in index
order. -/
@[expose] def neighbors (c : Fin φ.length) : List (Fin φ.length) :=
  (List.finRange φ.length).filter fun d => decide (Shares φ[c] φ[d])

/-- The number of other clauses sharing a variable with clause `i`. -/
@[expose] def degree (i : Fin φ.length) : ℕ := #{j : Fin φ.length | j ≠ i ∧ Shares φ[i] φ[j]}

/-- The next move with a budget of `t` resamplings. -/
@[expose] def move (t : ℕ) (s : State n φ.length) : Move φ.length :=
  match s.stack with
  | [] =>
    if h : s.ptr < φ.length then
      if φ[s.ptr].eval s.assignment then .skip
      else if s.trace.length < t then .root ⟨s.ptr, h⟩ else .stop
    else .stop
  | c :: _ =>
    match (neighbors φ c).find? (fun d => !φ[d].eval s.assignment) with
    | some d => if s.trace.length < t then .child ((neighbors φ c).idxOf d) d else .stop
    | none => .pop

/-- Perform a move. The `j`-th resampling reads the tape bits `x (n + j k), …,
x (n + j k + k - 1)`. -/
@[expose] def apply (k : ℕ) (x : ℕ → Bool) (s : State n φ.length) : Move φ.length → State n φ.length
  | .skip => { s with ptr := s.ptr + 1 }
  | .root c =>
    { assignment := resample φ[c] x (n + s.trace.length * k) s.assignment
      stack := [c]
      ptr := s.ptr + 1
      trace := c :: s.trace }
  | .child _ d =>
    { assignment := resample φ[d] x (n + s.trace.length * k) s.assignment
      stack := d :: s.stack
      ptr := s.ptr
      trace := d :: s.trace }
  | .pop => { s with stack := s.stack.tail }
  | .stop => s

/-- One step of the machine with a budget of `t` resamplings. -/
@[expose] def step (k t : ℕ) (x : ℕ → Bool) (s : State n φ.length) : State n φ.length :=
  apply φ k x s (move φ t s)

/-- The initial state: the first `n` tape bits are the assignment. -/
@[expose] def init (x : ℕ → Bool) : State n φ.length :=
  { assignment := fun v => x v, stack := [], ptr := 0, trace := [] }

/-- The state after `N` steps. -/
@[expose] def run (k t : ℕ) (x : ℕ → Bool) : ℕ → State n φ.length
  | 0 => init φ x
  | N + 1 => step φ k t x (run k t x N)

/-- Enough steps for every run with a budget of `t` resamplings to stop. -/
@[expose] def fuel (t : ℕ) : ℕ := φ.length + 2 * t

/-- The final state of the run with a budget of `t` resamplings. -/
@[expose] def final (k t : ℕ) (x : ℕ → Bool) : State n φ.length := run φ k t x (fuel φ t)

/-- The run on the tape `x` uses up its budget of `t` resamplings. -/
@[expose] def Exhausts (k t : ℕ) (x : ℕ → Bool) : Prop := t ≤ (final φ k t x).trace.length

instance (k t : ℕ) (x : ℕ → Bool) : Decidable (Exhausts φ k t x) :=
  inferInstanceAs (Decidable (t ≤ _))

variable {φ}

theorem mem_neighbors {c d : Fin φ.length} : d ∈ neighbors φ c ↔ Shares φ[c] φ[d] := by
  simp [neighbors, List.mem_filter, List.mem_finRange]

/-- The clauses sharing a variable with a clause are at most one more than its degree. -/
theorem length_neighbors_le (c : Fin φ.length) : (neighbors φ c).length ≤ degree φ c + 1 := by
  rw [← List.toFinset_card_of_nodup (l := neighbors φ c) ((List.nodup_finRange _).filter _)]
  refine (card_le_card (t := insert c ({j | j ≠ c ∧ Shares φ[c] φ[j]} : Finset _))
    fun j hj => ?_).trans (card_insert_le _ _)
  grind [List.mem_toFinset, mem_neighbors]

theorem getElem_mem_fin (c : Fin φ.length) : φ[c] ∈ φ := List.getElem_mem c.isLt

theorem run_succ (k t : ℕ) (x : ℕ → Bool) (N : ℕ) :
    run φ k t x (N + 1) = step φ k t x (run φ k t x N) := rfl

/-- The five kinds of moves, with the facts that determine them. -/
theorem move_cases (t : ℕ) (s : State n φ.length) :
    (move φ t s = .skip ∧ s.stack = [] ∧
      ∃ h : s.ptr < φ.length, φ[(⟨s.ptr, h⟩ : Fin φ.length)].eval s.assignment = true) ∨
    (∃ c : Fin φ.length, move φ t s = .root c ∧ s.stack = [] ∧ c.val = s.ptr ∧
      φ[c].eval s.assignment = false ∧ s.trace.length < t) ∨
    (∃ e st d, move φ t s = .child ((neighbors φ e).idxOf d) d ∧ s.stack = e :: st ∧
      d ∈ neighbors φ e ∧ φ[d].eval s.assignment = false ∧ s.trace.length < t) ∨
    (∃ e st, move φ t s = .pop ∧ s.stack = e :: st ∧
      ∀ d ∈ neighbors φ e, φ[d].eval s.assignment = true) ∨
    (move φ t s = .stop ∧ (t ≤ s.trace.length ∨ (s.stack = [] ∧ φ.length ≤ s.ptr))) := by
  rcases s with ⟨⟨_ | ⟨e, st⟩, ptr, trace⟩, σ⟩
  · simp only [move]
    split_ifs with hp hc ht <;> first | exact .inr (.inl ⟨⟨ptr, hp⟩, by grind⟩) | grind
  · simp only [move]
    cases hf : (neighbors φ e).find? (fun d => !φ[d].eval σ) with
    | some d =>
      split_ifs with ht <;> first
        | exact .inr (.inr (.inl ⟨e, st, d, by grind [List.mem_of_find?_eq_some]⟩))
        | grind
    | none => exact .inr (.inr (.inr (.inl ⟨e, st, by grind [List.find?_eq_none]⟩)))

/-! ### Correctness -/

variable (φ) in
/-- The invariant of `Fix`/`Solve`: a violated clause lies at or after the scan position, or shares
a variable with an active `Fix` call. -/
def Sound (s : State n φ.length) : Prop :=
  ∀ j : Fin φ.length, φ[j].eval s.assignment = false →
    s.ptr ≤ j.val ∨ ∃ e ∈ s.stack, Shares φ[e] φ[j]

theorem sound_init (x : ℕ → Bool) : Sound φ (init φ x) := fun _ _ => Or.inl (Nat.zero_le _)

theorem sound_step (hne : ∀ c ∈ φ, c ≠ []) (k t : ℕ) (x : ℕ → Bool) {s : State n φ.length}
    (hs : Sound φ s) : Sound φ (step φ k t x s) := by
  intro j hj
  have := hs j
  have := shares_self (hne _ (getElem_mem_fin j))
  rcases move_cases t s with ⟨hm, hst, hp, hev⟩ | ⟨c, hm, hst, hc, -, -⟩ |
    ⟨e, st, d, hm, -, -, -, -⟩ | ⟨e, st, hm, hst, hall⟩ | ⟨hm, -⟩ <;>
    simp only [step, hm, apply] at hj ⊢ <;>
    grind [eval_resample_of_not_shares, List.tail_cons, mem_neighbors]

/-- When `Solve` has finished its scan with no active `Fix` call, the assignment satisfies `φ`. -/
theorem eval_of_sound {s : State n φ.length} (hs : Sound φ s) (hst : s.stack = [])
    (hp : φ.length ≤ s.ptr) : φ.eval s.assignment = true := by
  refine (CNF.eval_eq_true_iff _ _).2 fun _ hc => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  have := hs ⟨i, hi⟩
  grind

theorem sound_run (hne : ∀ c ∈ φ, c ≠ []) (k t : ℕ) (x : ℕ → Bool) (N : ℕ) :
    Sound φ (run φ k t x N) :=
  Nat.rec (sound_init x) (fun _ => sound_step hne k t x) N

/-- `Solve` calls `Fix` on the first violated clause: in a sound state, every clause before the one
it fixes is satisfied. -/
theorem eval_of_lt_of_move_eq_root {t : ℕ} {s : State n φ.length} (hs : Sound φ s)
    {c : Fin φ.length} (hm : move φ t s = .root c) {j : Fin φ.length} (hj : j < c) :
    φ[j].eval s.assignment = true := by
  have := move_cases t s
  have := hs j
  grind

/-! ### Termination -/

variable (φ) in
/-- The termination measure: each move other than `stop` decreases it. -/
def potential (t : ℕ) (s : State n φ.length) : ℕ :=
  (φ.length - s.ptr) + 2 * (t - s.trace.length) + s.stack.length

theorem potential_step_lt (k t : ℕ) (x : ℕ → Bool) {s : State n φ.length}
    (hm : move φ t s ≠ .stop) : potential φ t (step φ k t x s) < potential φ t s := by
  have := move_cases t s
  grind [potential, step, apply]

theorem move_eq_stop_of_potential_eq_zero {t : ℕ} {s : State n φ.length}
    (h : potential φ t s = 0) : move φ t s = .stop := by
  have := move_cases t s
  grind [potential]

theorem step_eq_self {k t : ℕ} {x : ℕ → Bool} {s : State n φ.length} (h : move φ t s = .stop) :
    step φ k t x s = s := by
  simp only [step, h, apply]

theorem potential_run_add_le (k t : ℕ) (x : ℕ → Bool) (N : ℕ) :
    move φ t (run φ k t x N) = .stop ∨ potential φ t (run φ k t x N) + N ≤ fuel φ t := by
  induction N with
  | zero => exact .inr (by simp [potential, run, init, fuel])
  | succ N ih =>
    by_cases hm : move φ t (run φ k t x N) = .stop
    · exact .inl (by rwa [run_succ, step_eq_self hm])
    · have := potential_step_lt k t x hm
      grind [run_succ]

/-- **Termination.** Every run with a budget of `t` resamplings stops within `m + 2 t` steps. -/
theorem move_final_eq_stop (k t : ℕ) (x : ℕ → Bool) : move φ t (final φ k t x) = .stop :=
  (potential_run_add_le k t x (fuel φ t)).elim id fun h =>
    move_eq_stop_of_potential_eq_zero (show potential φ t (run φ k t x (fuel φ t)) = 0 by omega)

theorem run_eq_final {k t : ℕ} {x : ℕ → Bool} {N : ℕ} (hN : fuel φ t ≤ N) :
    run φ k t x N = final φ k t x :=
  Nat.le_induction rfl
    (fun _ _ ih => by rw [run_succ, ih, step_eq_self (move_final_eq_stop k t x)]) N hN

/-- A run that does not use up its budget ends with `Solve` done: no active `Fix` call and a
finished scan. -/
theorem final_halted {k t : ℕ} {x : ℕ → Bool} (h : ¬Exhausts φ k t x) :
    (final φ k t x).stack = [] ∧ φ.length ≤ (final φ k t x).ptr := by
  have := move_cases t (final φ k t x)
  grind [move_final_eq_stop, Exhausts]

/-- **Correctness.** A run that does not use up its budget of `t` resamplings ends with a
satisfying assignment. -/
theorem eval_final_of_not_exhausts (hne : ∀ c ∈ φ, c ≠ []) {k t : ℕ} {x : ℕ → Bool}
    (h : ¬Exhausts φ k t x) : φ.eval (final φ k t x).assignment = true :=
  eval_of_sound (sound_run hne k t x _) (final_halted h).1 (final_halted h).2

/-! ### Budgets -/

/-- A step records at most one resampling, and only while the budget `t` is not used up. -/
theorem length_trace_step (k t : ℕ) (x : ℕ → Bool) (s : State n φ.length) :
    (step φ k t x s).trace.length = s.trace.length ∨
      ((step φ k t x s).trace.length = s.trace.length + 1 ∧ s.trace.length < t) := by
  have := move_cases t s
  grind [step, apply]

theorem length_trace_le_step (k t : ℕ) (x : ℕ → Bool) (s : State n φ.length) :
    s.trace.length ≤ (step φ k t x s).trace.length := by
  rcases length_trace_step k t x s with h | ⟨h, -⟩ <;> omega

theorem length_trace_run_le (k t : ℕ) (x : ℕ → Bool) (N : ℕ) :
    (run φ k t x N).trace.length ≤ t := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ N ih => grind [run_succ, length_trace_step]

theorem length_trace_final_eq {k t : ℕ} {x : ℕ → Bool} (h : Exhausts φ k t x) :
    (final φ k t x).trace.length = t :=
  le_antisymm (length_trace_run_le k t x _) h

theorem move_eq_move_of_lt {t t' : ℕ} {s : State n φ.length} (h : s.trace.length < t)
    (h' : s.trace.length < t') : move φ t s = move φ t' s := by
  simp only [move, h, h', ite_true]

theorem run_budget {k t t' : ℕ} (ht : t ≤ t') (x : ℕ → Bool) (N : ℕ) :
    t ≤ (run φ k t x N).trace.length ∨ run φ k t x N = run φ k t' x N := by
  induction N with
  | zero => exact .inr rfl
  | succ N ih => grind [run_succ, step, length_trace_le_step, move_eq_move_of_lt]

/-- **Budget dichotomy.** For budgets `t ≤ t'`, either the run uses up the budget `t`, or the larger
budget does not change the final state. -/
theorem exhausts_or_final_eq {k t t' : ℕ} (ht : t ≤ t') (x : ℕ → Bool) :
    Exhausts φ k t x ∨ final φ k t' x = final φ k t x := by
  have := run_budget (φ := φ) (k := k) ht x (fuel φ t')
  grind [Exhausts, final, fuel, run_eq_final]

/-- A run that uses up a budget of `t'` resamplings uses up any budget `t ≤ t'`. -/
theorem Exhausts.mono {k t t' : ℕ} {x : ℕ → Bool} (ht : t ≤ t') (h : Exhausts φ k t' x) :
    Exhausts φ k t x :=
  (exhausts_or_final_eq ht x).elim id fun h' => ht.trans (h' ▸ h)

/-- A run that stops within its budget is not affected by a larger budget. -/
theorem final_eq_of_not_exhausts {k t t' : ℕ} {x : ℕ → Bool} (ht : t ≤ t')
    (h : ¬Exhausts φ k t x) : final φ k t' x = final φ k t x :=
  (exhausts_or_final_eq ht x).resolve_left h

/-! ### Prefix dependence -/

theorem resample_congr_block {k t : ℕ} (hφ : φ.IsExactDistinct k) {x y : ℕ → Bool}
    (hxy : ∀ i < n + t * k, x i = y i) (c : Fin φ.length) {j : ℕ} (hj : j < t)
    (σ : Fin n → Bool) : resample φ[c] x (n + j * k) σ = resample φ[c] y (n + j * k) σ :=
  resample_congr (fun i hi => hxy _ (by
    have := (hφ _ (getElem_mem_fin c)).1
    have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hj)
    grind [Nat.succ_mul])) σ

/-- A run with a budget of `t` resamplings reads only the first `n + t k` tape bits. -/
theorem run_congr {k : ℕ} (hφ : φ.IsExactDistinct k) {t : ℕ} {x y : ℕ → Bool}
    (hxy : ∀ i < n + t * k, x i = y i) (N : ℕ) : run φ k t x N = run φ k t y N := by
  induction N with
  | zero => simp [run, init, funext fun v : Fin n => hxy v.val (by omega)]
  | succ N ih =>
    have := move_cases t (run φ k t x N)
    grind [run_succ, step, apply, resample_congr_block]

/-- Whether a run uses up its budget of `t` resamplings depends only on the first `n + t k` tape
bits. -/
theorem exhausts_congr {k : ℕ} (hφ : φ.IsExactDistinct k) {t : ℕ} {x y : ℕ → Bool}
    (hxy : ∀ i < n + t * k, x i = y i) : Exhausts φ k t x ↔ Exhausts φ k t y := by
  simp only [Exhausts, final, run_congr hφ hxy]

end Moser

end Cslib.Logic.PL
