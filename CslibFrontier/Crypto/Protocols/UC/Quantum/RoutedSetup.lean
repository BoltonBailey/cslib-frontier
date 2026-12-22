/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.SessionTables
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.RunEq
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ProgrammingWrapper
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds

/-!
# Global execution with immutable tables and adaptive overwrites

The initial draw consists of independent tables. Two logs store accepted batches,
one for the target session and one for the other sessions. At a given address,
only the relevant log contributes. Direct outside calls cannot change the target log.

Both resources use the same logical XOR gate on each read. The circuit
implementation is a separate result.

## Main results

* `Memory.outside_local` protects the target history from direct outside calls.
* `Memory.project_program` shows that projection preserves the reply and the updated
  state, including for rejected writes.
* `routed_runEq` proves equality from the initial draw through any adaptive program.
* `exec_eq` lifts this equality through the authenticated global execution.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing

open Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.GlobalPort
open UC.ProgrammableRO (Position Writes)

variable {domains : ℕ} {Sid X : Type} [DecidableEq Sid] {t : Sid} {tag : X → Fin domains}
  {V : X → Type} {n a b : ℕ}

/-- Batches of typed assignments, newest first. Committing a batch only conses
onto this list. An empty batch leaves the list unchanged. -/
structure WriteLog (Sid : Type) (V : X → Type) where
  /-- The controller's session identifier accompanies each nonempty batch. -/
  batches : List (Sid × Writes V)

namespace WriteLog

variable (d : WriteLog Sid V)

/-- Start with no programmed answers. -/
def empty : WriteLog Sid V := ⟨[]⟩

/-- Add a batch after its caller has been authenticated. -/
def record (i : Sid) (w : Writes V) : WriteLog Sid V :=
  match w with
  | [] => d
  | _ :: _ => ⟨(i, w) :: d.batches⟩

/-- Count all stored assignments, including shadowed entries. -/
def size : ℕ := (d.batches.map fun p => p.2.length).sum

omit [DecidableEq Sid] in
/-- The log grows by precisely the number of assignments in the batch. -/
theorem size_record (i : Sid) (w : Writes V) : (d.record i w).size = w.length + d.size := by
  cases w <;> simp [record, size]

variable [DecidableEq X]

/-- Use the first match in the newest batch containing this key. -/
def lookup (j : Sid) (x : X) : Option (V x) :=
  d.batches.findSome? fun p => if j = p.1 then p.2.dlookup x else none

/-- Recording a batch has the same first-occurrence rule as the shared oracle. -/
theorem lookup_record (i : Sid) (w : Writes V) (j : Sid) (x : X) :
    (d.record i w).lookup j x =
      if j = i then (w.dlookup x).or (d.lookup j x) else d.lookup j x := by
  cases w with
  | nil => simp [record]
  | cons e rest =>
    by_cases h : j = i
    · simp only [record, lookup, List.findSome?_cons, h, ↓reduceIte]
      cases (e :: rest).dlookup x <;> rfl
    · simp [record, lookup, h]

end WriteLog

/-- Immutable, independently sampled slices and separate logs for each side of
the session boundary. Only one foreign log is needed. -/
structure Memory (t : Sid) (tag : X → Fin domains) (V : X → Type) where
  /-- The initial table, partitioned by port. -/
  tables : ∀ j, Slice t tag V j
  /-- Accepted batches from the target controller. -/
  localWrites : WriteLog Sid V
  /-- Accepted batches from all other controllers. -/
  foreignWrites : WriteLog Sid V

namespace Memory

section Write

variable (m : Memory t tag V)

/-- Only the controller's authenticated session selects the log to change. -/
def program (c : Caller (Position Sid n)) (w : Writes V) : Bool × Memory t tag V :=
  match c with
  | .component ⟨i, none⟩ =>
    if i = t then (true, { m with localWrites := m.localWrites.record i w })
    else (true, { m with foreignWrites := m.foreignWrites.record i w })
  | _ => (false, m)

/-- No direct outside call can modify the target's history. -/
theorem outside_local (C : Finset (Fin n)) (c : Caller (Position Sid n))
    (h : c ∈ outside (held t n) Position.party C) (w : Writes V) :
    (m.program c w).2.localWrites = m.localWrites := by
  rcases c with _ | _ | ⟨i, _ | p⟩
  · rfl
  · rfl
  · have hi : i ≠ t := by
      intro he
      subst i
      exact (controller_private t C).2 h
    simp [program, hi]
  · rfl

/-- The number of stored assignments grows by at most the length of the input batch.
This counts entries, including shadowed ones, without charging for the bit length of a key. -/
theorem entries_le (c : Caller (Position Sid n)) (w : Writes V) :
    (m.program c w).2.localWrites.size + (m.program c w).2.foreignWrites.size ≤
      m.localWrites.size + m.foreignWrites.size + w.length := by
  rcases c with _ | _ | ⟨i, _ | p⟩
  · exact Nat.le_add_right ..
  · exact Nat.le_add_right ..
  · by_cases hi : i = t <;>
      simp [program, hi, WriteLog.size_record, add_assoc, add_comm, add_left_comm]
  · exact Nat.le_add_right ..

end Write

variable [DecidableEq X] (m : Memory t tag V)

/-- A single address lookup scans only the relevant history. -/
def cache (i : Sid) (x : X) : Option (V x) :=
  if i = t then m.localWrites.lookup i x else m.foreignWrites.lookup i x

/-- Proof projection to the native state. -/
def project : State Sid V := ⟨(split t tag V).symm m.tables, ⟨m.cache⟩⟩

/-- Projection commutes with every authorized or rejected write. -/
theorem project_program (c : Caller (Position Sid n)) (w : Writes V) :
    Prod.map id project (m.program c w) = m.project.program c w := by
  rcases c with _ | _ | ⟨i, _ | p⟩
  · rfl
  · rfl
  · by_cases hi : i = t <;>
      simp only [program, hi, ↓reduceIte, Prod.map_apply, id_eq, State.program,
        UC.ProgrammableRO.program_component_none, UC.ProgrammableRO.commit, project,
        Prod.mk.injEq, true_and]
    all_goals
      congr 2
      funext j x
      by_cases h : j = i
      · subst j
        simp [cache, hi, WriteLog.lookup_record, UC.ProgrammableRO.patch_apply]
      · simp_all [cache, WriteLog.lookup_record]
  · rfl

end Memory

variable [DecidableEq X] [Fintype Sid] [Fintype X] [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]
  (t : Sid) (tag : X → Fin domains) (n : ℕ) (enc : ∀ x, V x ↪ (Fin b → Bool))
  (addr : (Fin a → Bool) → Option (Sid × X))

/-- Sample the component tables once and initialize both logs to empty. Each read uses
the fixed schedule of masked answers. -/
abbrev routed : QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
    (Stamped (Position Sid n) (Lend (V := V) a b)) (Stamped (Position Sid n) (Reply V)) where
  State := Memory t tag V
  init := (fun tables => ⟨tables, .empty, .empty⟩) <$> ProbComp.uniform _
  handle
    | (_, .eval) => fun m => (fun _ => ((), m)) <$>
        ProbOracleComp.query (spec := QPorts (Empty ⊕ Fin (a + b)) (fun _ : Empty => Empty)
          OracleSpec.empty)
          (.inl ⟨a + b, Function.Embedding.inr,
            .unitary (xorGate (answer t tag enc addr m.tables m.cache))⟩)
    | (c, .program w) => fun m => pure (m.program c w)

/-- The comparison starts before the first activation, with independently sampled
component tables. It holds for adaptive programs and arbitrary reference systems. -/
theorem routed_runEq :
    QMachine.RunEq (routed t tag n enc addr) (resource n enc addr) := by
  intro W Ref α _ _ _ Z ρ
  refine QMachine.run_eq_of_map _ _ Memory.project ?_ ?_ Z ρ
  · simp only [routed, resource, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
    rw [← Probability.PMF.pi_uniformOfFintype (α := Slice t tag V),
      ← split_uniform, PMF.map_comp]
    congr 1
    funext H
    suffices (fun (_ : Sid) x => (none : Option (V x))) =
        (Memory.mk ((split t tag V) H) .empty .empty).cache by
      simpa only [Function.comp_apply, Memory.project, UC.ProgrammableRO.empty,
        Equiv.symm_apply_apply] using congrArg (fun f => State.mk H ⟨f⟩) this
    funext i x
    unfold Memory.cache
    split <;> rfl
  · rintro ⟨c, _ | w⟩ m
    · rw [handle_eval]
      simp only [routed, StateT.run, Functor.map_map]
      erw [answer_eq t tag enc addr m.tables (Memory.cache m)]
      rfl
    · rw [handle_program]
      change Prod.map id Memory.project <$> pure (m.program c w) = _
      rw [map_pure, Memory.project_program]

/-- Exact authenticated execution, including the initial draw, arbitrary adaptive
outside controllers and all subsequent observations by the same environment.
No restriction on the number or order of calls enters this equality. -/
theorem exec_eq {In Out NQ NR AQ AR : Type} {O : ℕ → Type}
    [∀ k, Wires (O k)] {LP : ℕ → Fin n × In → Type}
    {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}
    (π : QGlobalProtocol n In Out NQ NR
      (fun _ => Inside (held t n) (Lend a b)) (Inside (held t n) (Reply V)) O LP LN)
    (A : Quantum.GlobalPort.ScopedAdv n (held t n) Position.party In Out NQ NR AQ AR
      (fun _ => Lend a b) (Reply V) LP LN LA) (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR
      (fun _ => Inside (outside (held t n) Position.party C) (Lend a b))
      (Inside (outside (held t n) Position.party C) (Reply V)) LP LA)
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (LG := fun _ => Lend a b) (B := Reply V)
        (fun _ => routed t tag n enc addr) π A C Z k z =
      Quantum.GlobalPort.exec (LG := fun _ => Lend a b) (B := Reply V)
        (fun _ => resource n enc addr) π A C Z k z :=
  Quantum.GlobalPort.exec_eq_of_setup_runEq (LG := fun _ => Lend a b) (B := Reply V)
    (G := fun _ => routed t tag n enc addr) (G' := fun _ => resource n enc addr)
    (κ := k) (routed_runEq t tag n enc addr) π A C Z z

end Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing
