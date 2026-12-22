/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ProgrammableRO

/-!
# Separating a target session from the other sessions

A target session partitions its keys into `k` domains. The other sessions share
one more domain. A query can be in superposition across all of them.

## Main definitions

* `owner` assigns each cell to a port. `split` groups the cells by that assignment.
* `portAddr` restricts the shared decoder to one port.
* `select` computes the contributing port and the local correction for one address.

## Main results

* `split_uniform` identifies a uniform table with independent uniform tables
  on the fibers of `owner`, including any empty fibers.
* `answer_eq` recovers the shared oracle's answer for every basis address and
  every write cache. The schedule lists each port once. The address and cache
  determine which contribution survives the XOR.

These are table and answer identities. Implementing the schedule by a circuit
on borrowed wires requires a separate argument.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing

open Cslib.Probability
open Cslib.Quantum.CompressedOracle (typedTableAnswer)

/-- A target port or the single port for the rest of the address space. -/
abbrev Port (k : ℕ) := Option (Fin k)

variable {k : ℕ}

/-- List all target ports and the foreign port independently of the address. -/
@[expose]
def schedule : List (Port k) := (List.finRange k).map some ++ [none]

/-- Every port occurs exactly once. This includes the foreign port when `k` is zero. -/
theorem count_schedule (j : Port k) : schedule.count j = 1 := by
  apply List.count_eq_one_of_mem
  · unfold schedule
    rw [List.nodup_append_comm, List.singleton_append, List.nodup_cons]
    exact ⟨by simp, (List.nodup_finRange k).map (Option.some_injective _)⟩
  · cases j <;> simp [schedule]

variable {Sid X : Type} [DecidableEq Sid] (t : Sid) (tag : X → Fin k) (V : X → Type)

/-- Session ownership and the partition of the target's typed keys. -/
@[expose]
def owner (p : Sid × X) : Port k := if p.1 = t then some (tag p.2) else none

/-- Each component contains exactly the cells of that domain. -/
abbrev Slice (j : Port k) :=
  (p : { p : Sid × X // owner t tag p = j }) → V p.val.2

/-- The table reindexing does not duplicate any cell. -/
def split : ((p : Sid × X) → V p.2) ≃ ((j : Port k) → Slice t tag V j) :=
  (Equiv.piCongrSigmaFiber (f := owner t tag) (fun p => Equiv.refl (V p.2))).symm.trans
    (Equiv.piCurry fun j (p : { p : Sid × X // owner t tag p = j }) => V p.val.2)

/-- Grouping a table by port preserves the value at each cell. -/
theorem split_apply (T : (p : Sid × X) → V p.2) (j : Port k)
    (p : { p : Sid × X // owner t tag p = j }) : split t tag V T j p = T p.val := by
  unfold split
  rfl

/-- Reconstruct each cell by looking it up in its unique slice. -/
theorem split_symm_apply (H : ∀ j, Slice t tag V j) (p : Sid × X) :
    (split t tag V).symm H p = H (owner t tag p) ⟨p, rfl⟩ := by
  unfold split
  rfl

/-- The target tables and the foreign table are independent, with their own
typed uniform laws. Empty domains require no default typed input. -/
theorem split_uniform [Fintype Sid] [Fintype X] [DecidableEq X]
    [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] :
    (PMF.uniformOfFintype ((p : Sid × X) → V p.2)).map (split t tag V) =
      Probability.PMF.pi (fun j => PMF.uniformOfFintype (Slice t tag V j)) := by
  rw [Probability.PMF.pi_uniformOfFintype]
  exact PMF.uniformOfFintype_map_equiv _

variable {V} {a b : ℕ} (enc : ∀ x, V x ↪ (Fin b → Bool))
  (addr : (Fin a → Bool) → Option (Sid × X))

/-- Decode only addresses whose cells belong to port `j`. -/
@[expose]
def portAddr (j : Port k) (u : Fin a → Bool) : Option { p : Sid × X // owner t tag p = j } :=
  (addr u).bind fun p => if h : owner t tag p = j then some ⟨p, h⟩ else none

/-- The ordinary typed answer on one slice. Invalid and out-of-domain addresses
both decode to `none` and give the zero answer. -/
@[expose]
def raw (j : Port k) (H : Slice t tag V j) : (Fin a → Bool) → Fin b → Bool :=
  typedTableAnswer (V := fun p : { p : Sid × X // owner t tag p = j } => V p.val.2)
    (fun p => enc p.val.2) (portAddr t tag addr j) H

/-- The two inputs to a controlled sequence of XORs at one address. -/
structure Plan (k b : ℕ) where
  /-- Which table contributes, if any. The foreign port is `some none`. -/
  port : Option (Port k)
  /-- The local value XORed into the answer, zero on a cache miss. -/
  correction : Fin b → Bool

/-- The local part of a query. On a hit no port contributes.
An invalid input also has a zero correction. -/
@[expose]
def select (cache : Sid → (x : X) → Option (V x)) (u : Fin a → Bool) :
    Plan k b :=
  match addr u with
  | none => ⟨none, 0⟩
  | some p =>
    match cache p.1 p.2 with
    | some v => ⟨none, enc p.2 v⟩
    | none => ⟨some (owner t tag p), 0⟩

/-- Logical response of a sequence of controlled XORs and the local correction. -/
@[expose]
def combine (plan : (Fin a → Bool) → Plan k b)
    (f : Port k → (Fin a → Bool) → Fin b → Bool) (js : List (Port k))
    (u : Fin a → Bool) : Fin b → Bool :=
  js.foldr (fun j y => (if (plan u).port = some j then f j u else 0) + y)
    (plan u).correction

/-- At most one port contributes to the answer on any basis address. -/
theorem combine_schedule (plan : (Fin a → Bool) → Plan k b)
    (f : Port k → (Fin a → Bool) → Fin b → Bool) (u : Fin a → Bool) :
    combine plan f schedule u =
      (plan u).port.elim 0 (fun j => f j u) + (plan u).correction := by
  have h (js : List (Port k)) (j : Option (Port k)) :
      js.foldr (fun i y => (if j = some i then f i u else 0) + y) (plan u).correction =
        j.elim 0 (fun i => js.count i • f i u) + (plan u).correction := by
    induction js with
    | nil => cases j <;> simp
    | cons p js ih =>
      rw [List.foldr_cons, ih]
      cases j with
      | none => simp
      | some i =>
        by_cases e : p = i
        · subst p
          simp [List.count_cons, add_mul, add_comm, add_left_comm]
        · simp [List.count_cons, e, Ne.symm e]
  unfold combine
  rw [h]
  cases (plan u).port <;> simp [count_schedule]

/-- The routed evaluation, expressed only in terms of disjoint tables and the
local record of assignments. -/
@[expose]
def answer (H : ∀ j, Slice t tag V j) (cache : Sid → (x : X) → Option (V x)) :
    (Fin a → Bool) → Fin b → Bool :=
  combine (select t tag enc addr cache) (fun j => raw t tag enc addr j (H j)) schedule

/-- Agreement at every address for any initial sample and any history of writes. -/
theorem answer_eq (H : ∀ j, Slice t tag V j) (cache : Sid → (x : X) → Option (V x)) :
    answer t tag enc addr H cache =
      (State.mk ((split t tag V).symm H) ⟨cache⟩).answer enc addr := by
  funext u
  rw [answer, combine_schedule]
  cases h : addr u with
  | none =>
    rw [State.answer_none _ _ h]
    simp [select, h]
  | some p =>
    rw [State.answer_some _ _ h]
    cases e : cache p.1 p.2 <;>
      simp [select, h, e, raw, typedTableAnswer, portAddr, State.lookup, split_symm_apply]

end Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing
