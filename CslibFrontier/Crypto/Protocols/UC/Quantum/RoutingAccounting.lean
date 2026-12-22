/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedSetup

/-!
# Query and storage bounds for global routing

`ports` lists the oracle stages of a request in execution order. The next
request may depend on earlier replies and measurements. The bounds hold on
each transcript separately.

Storage counts assignments in the two logs, including overwritten entries. The
counts exclude the initial tables, wire widths and gate cost of local computation.

## Main results

* `calls` counts one call to each port per evaluation, including bypasses.
* `calls_le` adds a separate budget for a reduction's private queries.
* `storage` bounds the combined log sizes by the initial sizes and input lengths.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing

open Cslib.Crypto.Protocols.UC.GlobalPort
open UC.ProgrammableRO (Position)

variable {domains : ℕ} {Sid X : Type} {n : ℕ} {V : X → Type}

/-- The public origin is classical and the address remains on the lent wires. -/
abbrev Event (Sid : Type) (n : ℕ) (V : X → Type) := Caller (Position Sid n) × Request V

/-- Oracle stages of the public gate, listed in the order they act. -/
@[expose]
def ports : Request V → List (Port domains)
  | .eval => schedule.reverse
  | .program _ => []

/-- Number of evaluations in a transcript of stamped setup requests. -/
@[expose]
def reads (xs : List (Event Sid n V)) : ℕ :=
  xs.countP fun e => match e.2 with
    | .eval => true
    | .program _ => false

/-- Each target domain incurs exactly one call per public evaluation.
The same identity holds for the aggregate foreign domain. -/
theorem calls (xs : List (Event Sid n V)) (j : Port domains) :
    (xs.flatMap fun e : Event Sid n V => ports e.2).count j = reads xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [List.flatMap_cons, List.count_append, ih]
    rcases e with ⟨c, _ | w⟩ <;> simp [ports, count_schedule, reads, Nat.add_comm]

/-- Private evaluations in a reduction are charged in addition to public calls. -/
theorem calls_le (xs : List (Event Sid n V)) (j : Port domains) (internal : List (Port domains))
    {Q I : ℕ} (hQ : reads xs ≤ Q) (hI : internal.count j ≤ I) :
    ((xs.flatMap fun e : Event Sid n V => ports e.2) ++ internal).count j ≤ Q + I := by
  rw [List.count_append, calls]
  exact Nat.add_le_add hQ hI

/-- Number of transmitted assignments, including repeats and rejected requests. -/
@[expose]
def entries : Request V → ℕ
  | .eval => 0
  | .program w => w.length

variable [DecidableEq Sid] {t : Sid} {tag : X → Fin domains}

/-- Storage evolves on writes only, including writes before any evaluation. -/
@[expose]
def advance (m : Memory t tag V) (e : Event Sid n V) : Memory t tag V :=
  match e.2 with
  | .eval => m
  | .program w => (m.program e.1 w).2

/-- Assignment count under arbitrary insertion, overwriting and rejection. -/
theorem storage (xs : List (Event Sid n V)) (m : Memory t tag V) :
    let y := xs.foldl advance m
    y.localWrites.size + y.foreignWrites.size ≤
      m.localWrites.size + m.foreignWrites.size + (xs.map fun e => entries e.2).sum := by
  induction xs generalizing m with
  | nil => simp
  | cons e xs ih =>
    have one : (advance m e).localWrites.size + (advance m e).foreignWrites.size ≤
        m.localWrites.size + m.foreignWrites.size + entries e.2 := by
      rcases e with ⟨c, _ | w⟩
      · exact Nat.le_add_right ..
      · exact m.entries_le c w
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    exact (ih _).trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right one _)

end Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing
