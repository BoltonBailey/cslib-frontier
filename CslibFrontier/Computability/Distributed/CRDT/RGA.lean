/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.CRDT.CmRDT
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Foundations.Data.List.FilterPos
import CslibFrontier.Foundations.Data.List.FlatMapPositions

/-!
# Replicated Growable Array (`RGA`) Sequence CRDT

This module formalizes the Replicated Growable Array (`RGA`) collaborative sequence CRDT as a step
toward #18800 / #7502 (after Roh, Jeon, Kim, and Lee [RohJeonKimLee2011], Shapiro, Preguiça,
Baquero, and Zawirski [ShapiroPreguicaBaqueroZawirski2011R], §3.5.1, Specification 19, pp. 34–35,
and Attiya, Burckhardt, Gotsman, Morrison, Yang, and Zawirski
[AttiyaBurckhardtGotsmanMorrisonYangZawirski2016]):

* **Totally ordered vertex IDs (`RGAId P`):** `(ts : ℕ, replica : P)` with lexicographic
  `LinearOrder`.
* **Causal-tree representation (`RGAState P α`):** stores inserted vertex IDs `ids`, parent/value
  metadata `cell : RGAId P → Option (RGACell P α)`, and permanent tombstones `tombstones`, with
  deterministic pre-order DFS linearization `toList` sorting concurrent siblings under the same
  parent in descending `RGAId` order and skipping tombstoned vertices.
* **Concurrent commutativity & op-based Strong Convergence (`rga_concurrentCommute`,
  `rga_cmrdt_strong_convergence`):** distinct-ID concurrent inserts and deletes commute to the
  exact same `RGAState` and `toList`, yielding op-based `SEC` directly via
  `CmRDT.causalLinearization_eq`.
* **Causal insert order & sibling tie-breaking (`rga_preserves_causal_insert_order`,
  `rga_concurrent_siblings_order`):** whenever vertex `b` is inserted after `a` in a well-formed
  causal tree and neither is tombstoned, `a` strictly precedes `b` in `toVisibleIds` and `toList`;
  among concurrent siblings under the same parent, the higher `RGAId` strictly precedes the lower.
* **Delete idempotence & tombstone persistence (`RGAState.delete_idem`,
  `RGAState.tombstone_persistent`):** repeated deletions are idempotent and tombstoned vertices
  remain permanently absent from `toVisibleIds`.

## Model scope relative to primary sources

* This module formalizes the causal-tree / ordered-sibling semantics of `RGA` (`RGAState`, matching
  the timestamp-ordered tree / TI-tree representation in
  [AttiyaBurckhardtGotsmanMorrisonYangZawirski2016], §§4.1–4.2, Definition 12). Equivalence between
  this causal-tree DFS and [ShapiroPreguicaBaqueroZawirski2011R], Specification 19's linked-list
  splice loop is **not formalized here** (proved in the full version of
  [AttiyaBurckhardtGotsmanMorrisonYangZawirski2016], Appendix A.1, Proposition 17).
* Likewise, the Strong List Specification (Definition 7), full RGA specification correctness
  (Theorem 1), TI-tree stability (Lemma 3), and space/time optimality lower bounds of
  [AttiyaBurckhardtGotsmanMorrisonYangZawirski2016] are not formalized here; this module proves
  op-based convergence (`rga_cmrdt_strong_convergence`), direct parent-before-child order
  (`rga_preserves_causal_insert_order`), same-parent descending-ID sibling tie-breaking
  (`rga_concurrent_siblings_order`), and tombstone idempotence/persistence on a `WellFormed` tree.

## Main definitions

* `Cslib.Distributed.CRDT.RGAId`: totally ordered `(ts, replica)` vertex identifier.
* `Cslib.Distributed.CRDT.RGAOp`: `insertAfter` and `delete` sequence operations.
* `Cslib.Distributed.CRDT.RGACell`, `Cslib.Distributed.CRDT.RGAState`,
  `Cslib.Distributed.CRDT.RGAState.WellFormed`: causal-tree RGA state and acyclicity invariant.
* `Cslib.Distributed.CRDT.RGAState.toVertexList`, `Cslib.Distributed.CRDT.RGAState.toVisibleIds`,
  `Cslib.Distributed.CRDT.RGAState.toList`: deterministic pre-order DFS linearization.
* `Cslib.Distributed.CRDT.rgaCmRDT`: op-based `CmRDT` instance for `RGA`.

## Main results

* `Cslib.Distributed.CRDT.rga_concurrentCommute`,
  `Cslib.Distributed.CRDT.rga_cmrdt_strong_convergence`: concurrent commutativity and op-based
  strong convergence reusing `CmRDT.causalLinearization_eq`.
* `Cslib.Distributed.CRDT.rga_preserves_causal_insert_order`,
  `Cslib.Distributed.CRDT.rga_concurrent_siblings_order`: causal insertion order preservation and
  descending-`RGAId` sibling tie-breaking in `toVisibleIds` and `toList`.
* `Cslib.Distributed.CRDT.RGAState.delete_idem`,
  `Cslib.Distributed.CRDT.RGAState.tombstone_persistent`: delete idempotence and permanent
  tombstone persistence.

## References

* [H.-G. Roh, M. Jeon, J.-S. Kim, J. Lee, *Replicated abstract data types: Building blocks for
  collaborative applications*][RohJeonKimLee2011]
* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *A comprehensive study of Convergent and
  Commutative Replicated Data Types*][ShapiroPreguicaBaqueroZawirski2011R]
* [H. Attiya, S. Burckhardt, A. Gotsman, A. Morrison, H. Yang, M. Zawirski, *Specification and
  Complexity of Collaborative Text Editing*][AttiyaBurckhardtGotsmanMorrisonYangZawirski2016]
-/

public section

namespace Cslib.Distributed.CRDT

/-! ### `RGAId`, `RGAOp`, and Causal-Tree `RGAState` -/

/-- Unique totally ordered vertex identifier `(ts, replica)` for `RGA` nodes
([ShapiroPreguicaBaqueroZawirski2011R], §3.5.1, Specification 19, pp. 34–35). -/
@[ext]
structure RGAId (P : Type*) where
  /-- Monotonic Lamport timestamp. -/
  ts : ℕ
  /-- Originating replica identifier for deterministic tie-breaking. -/
  replica : P
  deriving @[expose] DecidableEq

/-- Lexicographic `LinearOrder` on `RGAId P`: compares `ts` first, then `replica`. -/
instance {P : Type*} [LinearOrder P] : LinearOrder (RGAId P) :=
  LinearOrder.lift' (fun id : RGAId P => toLex (id.ts, id.replica)) fun a b h => by
    have hpair := Prod.ext_iff.mp (Equiv.apply_eq_iff_eq toLex |>.mp h)
    exact RGAId.ext hpair.1 hpair.2

namespace RGAId

variable {P : Type*} [LinearOrder P]

/-- Higher Lamport timestamp produces a strictly larger `RGAId`. -/
theorem lt_of_ts_lt {a b : RGAId P} (h : a.ts < b.ts) : a < b :=
  Prod.Lex.left _ _ h

/-- Equal timestamps are broken lexicographically by `replica`. -/
theorem lt_of_ts_eq_of_replica_lt {a b : RGAId P}
    (ht : a.ts = b.ts) (hp : a.replica < b.replica) : a < b := by
  change toLex (a.ts, a.replica) < toLex (b.ts, b.replica)
  rw [ht]
  exact Prod.Lex.right _ hp

end RGAId

/-- Sequence mutation operations for `RGA`: inserting a uniquely identified element after an
optional parent anchor (`none` = start of sequence) and deleting a vertex by ID. -/
inductive RGAOp (P α : Type*) where
  /-- Insert `val` with unique identifier `id` immediately after `parent`. -/
  | insertAfter (parent : Option (RGAId P)) (id : RGAId P) (val : α)
  /-- Mark vertex `id` as tombstoned (deleted). -/
  | delete (id : RGAId P)
  deriving @[expose] DecidableEq

/-- Metadata stored for an inserted `RGA` vertex: its parent anchor and payload atom. -/
@[ext]
structure RGACell (P α : Type*) where
  /-- Parent vertex after which this vertex was inserted (`none` = start of sequence). -/
  parent : Option (RGAId P)
  /-- Element value stored at this vertex. -/
  val : α
  deriving @[expose] DecidableEq

/-- Causal-tree state of a Replicated Growable Array (`RGA`). -/
@[ext]
structure RGAState (P α : Type*) where
  /-- Finite set of all inserted vertex identifiers (`VA`). -/
  ids : Finset (RGAId P)
  /-- Lookup map assigning `(parent, val)` to each inserted vertex identifier. -/
  cell : RGAId P → Option (RGACell P α)
  /-- Permanent tombstone set of deleted vertex identifiers (`VR`). -/
  tombstones : Finset (RGAId P)

namespace RGAState

/-- Initial empty `RGAState`. -/
@[expose]
def empty {P α : Type*} : RGAState P α where
  ids := ∅
  cell := fun _ => none
  tombstones := ∅

/-- Insert `val` with vertex ID `id` after `parent`. -/
@[expose]
def insertAfter {P α : Type*} [DecidableEq P] (parent : Option (RGAId P)) (id : RGAId P)
    (val : α) (s : RGAState P α) : RGAState P α where
  ids := insert id s.ids
  cell := Function.update s.cell id (some ⟨parent, val⟩)
  tombstones := s.tombstones

/-- Tombstone (delete) vertex `id`. -/
@[expose]
def delete {P α : Type*} [DecidableEq P] (id : RGAId P) (s : RGAState P α) : RGAState P α where
  ids := s.ids
  cell := s.cell
  tombstones := insert id s.tombstones

/-- Apply an `RGAOp` to `s`. -/
@[expose]
def applyOp {P α : Type*} [DecidableEq P] : RGAOp P α → RGAState P α → RGAState P α
  | .insertAfter parent id val, s => s.insertAfter parent id val
  | .delete id, s => s.delete id

/-- Deletion is idempotent: tombstoning `id` twice leaves the `RGAState` unchanged. -/
@[simp, scoped grind =]
theorem delete_idem {P α : Type*} [DecidableEq P] (s : RGAState P α) (id : RGAId P) :
    (s.delete id).delete id = s.delete id :=
  RGAState.ext rfl rfl (Finset.insert_idem id s.tombstones)

/-- Children of `parent` in `s`, sorted in **descending** `RGAId` order (higher `RGAId` sorts
earlier among concurrent siblings under the same parent). -/
@[expose]
def childrenIds {P α : Type*} [LinearOrder P] (s : RGAState P α)
    (parent : Option (RGAId P)) : List (RGAId P) :=
  ((s.ids.filter (fun id => (s.cell id).map RGACell.parent = some parent)).sort (· ≤ ·)).reverse

/-- Fuel-bounded pre-order DFS traversal of the causal subtree rooted at `parent`. -/
@[expose]
def subtreeIds {P α : Type*} [LinearOrder P] (s : RGAState P α) :
    ℕ → Option (RGAId P) → List (RGAId P)
  | 0, _ => []
  | fuel + 1, parent =>
      (s.childrenIds parent).flatMap fun id => id :: s.subtreeIds fuel (some id)

/-- Full pre-order DFS vertex linearization (including tombstoned vertices) starting from the
sequence root `none`. -/
@[expose]
def toVertexList {P α : Type*} [LinearOrder P] (s : RGAState P α) : List (RGAId P) :=
  s.subtreeIds s.ids.card none

/-- Visible (non-tombstoned) vertex identifiers in linearized sequence order. -/
@[expose]
def toVisibleIds {P α : Type*} [LinearOrder P] (s : RGAState P α) : List (RGAId P) :=
  s.toVertexList.filter (fun id => decide (id ∉ s.tombstones))

/-- Deterministic sequence linearization skipping tombstoned vertices. -/
@[expose]
def toList {P α : Type*} [LinearOrder P] (s : RGAState P α) : List α :=
  s.toVisibleIds.filterMap (fun id => (s.cell id).map RGACell.val)

@[simp, scoped grind =]
theorem toVertexList_empty {P α : Type*} [LinearOrder P] :
    (empty : RGAState P α).toVertexList = [] := rfl

@[simp, scoped grind =]
theorem toVisibleIds_empty {P α : Type*} [LinearOrder P] :
    (empty : RGAState P α).toVisibleIds = [] := rfl

@[simp, scoped grind =]
theorem toList_empty {P α : Type*} [LinearOrder P] :
    (empty : RGAState P α).toList = [] := rfl

/-- Tombstone persistence: once `id ∈ s.tombstones`, `id` remains in `tombstones` and absent from
`toVisibleIds` after applying any finite sequence of `RGAOp`s. -/
theorem tombstone_persistent {P α : Type*} [LinearOrder P] (s : RGAState P α)
    (ops : List (RGAOp P α)) {id : RGAId P} (htomb : id ∈ s.tombstones) :
    let s' := ops.foldl (fun st op => st.applyOp op) s
    id ∈ s'.tombstones ∧ id ∉ s'.toVisibleIds := by
  have hmem : ∀ (l : List (RGAOp P α)) (st : RGAState P α),
      id ∈ st.tombstones → id ∈ (l.foldl (fun acc op => acc.applyOp op) st).tombstones := by
    intro l
    induction l with
    | nil => intro _ h; exact h
    | cons op tl ih =>
      intro st hst
      apply ih
      cases op with
      | insertAfter _ _ _ => exact hst
      | delete id' => exact Finset.mem_insert_of_mem hst
  have ht' := hmem ops s htomb
  refine ⟨ht', fun hvis => ?_⟩
  have hdec := (List.mem_filter.mp hvis).2
  simp [ht'] at hdec

/-! ### Concurrent Commutativity & Op-Based `CmRDT` Strong Convergence -/

private theorem applyOp_comm {P α : Type*} [DecidableEq P]
    {op₁ op₂ : RGAOp P α}
    (huniq : ∀ p₁ id₁ v₁ p₂ id₂ v₂,
      op₁ = .insertAfter p₁ id₁ v₁ → op₂ = .insertAfter p₂ id₂ v₂ → id₁ ≠ id₂)
    (s : RGAState P α) :
    (s.applyOp op₂).applyOp op₁ = (s.applyOp op₁).applyOp op₂ := by
  cases op₁ with
  | insertAfter p₁ id₁ v₁ =>
    cases op₂ with
    | insertAfter p₂ id₂ v₂ =>
      have hne : id₁ ≠ id₂ := huniq p₁ id₁ v₁ p₂ id₂ v₂ rfl rfl
      exact RGAState.ext (Finset.insert_comm id₁ id₂ s.ids)
        (Function.update_comm hne.symm _ _ s.cell) rfl
    | delete id₂ => rfl
  | delete id₁ =>
    cases op₂ with
    | insertAfter p₂ id₂ v₂ => rfl
    | delete id₂ => exact RGAState.ext rfl rfl (Finset.insert_comm id₁ id₂ s.tombstones)

end RGAState

/-- Operation-based `CmRDT` instance for the Replicated Growable Array (`RGA`). -/
@[expose]
def rgaCmRDT (P α : Type*) [LinearOrder P] :
    CmRDT (RGAState P α) (RGAOp P α) (RGAOp P α) (List α) where
  init := RGAState.empty
  query := RGAState.toList
  prepare op _ := op
  effect := RGAState.applyOp

/-- Concurrent commutativity of `RGA` operations ([RohJeonKimLee2011];
[ShapiroPreguicaBaqueroZawirski2011R], §3.5.1): over any event set `H` in which distinct
`insertAfter` events allocate distinct `RGAId`s, all concurrent `RGA` operations (including
concurrent insertions at the same parent and concurrent insert/delete pairs) commute to the exact
same `RGAState`. -/
theorem rga_concurrentCommute {P α Ev : Type*} [LinearOrder P]
    (prec : Ev → Ev → Prop) (opOf : Ev → RGAOp P α) (H : Set Ev)
    (huniq : ∀ e₁ ∈ H, ∀ e₂ ∈ H, ∀ p₁ id₁ v₁ p₂ id₂ v₂,
      opOf e₁ = .insertAfter p₁ id₁ v₁ → opOf e₂ = .insertAfter p₂ id₂ v₂ →
      id₁ = id₂ → e₁ = e₂) :
    ConcurrentCommute (rgaCmRDT P α).effect prec opOf H := by
  intro e₁ he₁ e₂ he₂ hne _ _ s
  exact RGAState.applyOp_comm (fun p₁ id₁ v₁ p₂ id₂ v₂ h₁ h₂ hid =>
    hne (huniq e₁ he₁ e₂ he₂ p₁ id₁ v₁ p₂ id₂ v₂ h₁ h₂ hid)) s

/-- Op-based Strong Eventual Consistency (`SEC`) of `RGA` reusing `CmRDT.causalLinearization_eq`:
for any finite event set `H` with unique insert IDs, any two causal linearizations `l₁` and `l₂` of
`H` evaluate to the exact same `RGAState` and identical linearized sequence `toList`. -/
theorem rga_cmrdt_strong_convergence {P α Ev : Type*} [LinearOrder P] [DecidableEq Ev]
    {prec : Ev → Ev → Prop} {opOf : Ev → RGAOp P α} {H : Finset Ev} {l₁ l₂ : List Ev}
    (huniq : ∀ e₁ ∈ H, ∀ e₂ ∈ H, ∀ p₁ id₁ v₁ p₂ id₂ v₂,
      opOf e₁ = .insertAfter p₁ id₁ v₁ → opOf e₂ = .insertAfter p₂ id₂ v₂ →
      id₁ = id₂ → e₁ = e₂)
    (hl₁ : IsCausalLinearization prec H l₁)
    (hl₂ : IsCausalLinearization prec H l₂) :
    let s₁ := l₁.foldl (fun s e => (rgaCmRDT P α).effect (opOf e) s) (rgaCmRDT P α).init
    let s₂ := l₂.foldl (fun s e => (rgaCmRDT P α).effect (opOf e) s) (rgaCmRDT P α).init
    s₁ = s₂ ∧ s₁.toList = s₂.toList := by
  have hcomm := rga_concurrentCommute prec opOf (H : Set Ev) huniq
  have heq := (rgaCmRDT P α).causalLinearization_eq hcomm hl₁ hl₂
  exact ⟨heq, congrArg RGAState.toList heq⟩

/-! ### Well-Formed Causal Trees, Order Preservation, and Sibling Tie-Breaking -/

namespace RGAState

variable {P α : Type*} [LinearOrder P]

/-- Causal-tree well-formedness invariant on `RGAState P α`: every vertex ID in `s.ids` has a
stored `(parent, val)` cell, and every non-root parent `some p` already lies in `s.ids` with
strictly smaller identifier `p < id` (enforced by Lamport clocks along causal chains). -/
structure WellFormed (s : RGAState P α) : Prop where
  /-- Every ID in `s.ids` has an associated `RGACell`. -/
  cell_some : ∀ id ∈ s.ids, ∃ c, s.cell id = some c
  /-- Every non-root parent lies in `s.ids` and strictly precedes its child in `RGAId`. -/
  parent_valid : ∀ id ∈ s.ids, ∀ c, s.cell id = some c →
    ∀ p, c.parent = some p → p ∈ s.ids ∧ p < id

/-- The empty `RGAState` is trivially well-formed. -/
theorem wellFormed_empty : (empty : RGAState P α).WellFormed where
  cell_some _ h := absurd h (Finset.notMem_empty _)
  parent_valid _ h := absurd h (Finset.notMem_empty _)

/-- Deleting a vertex preserves `WellFormed`. -/
theorem WellFormed.delete {s : RGAState P α} (hwf : s.WellFormed) (id : RGAId P) :
    (s.delete id).WellFormed where
  cell_some := hwf.cell_some
  parent_valid := hwf.parent_valid

/-- Inserting a fresh vertex `id ∉ s.ids` whose parent (if `some p`) lies in `s.ids` with
`p < id` preserves `WellFormed`. -/
theorem WellFormed.insertAfter {s : RGAState P α} (hwf : s.WellFormed)
    {parent : Option (RGAId P)} {id : RGAId P} (hfresh : id ∉ s.ids)
    (hp : ∀ p, parent = some p → p ∈ s.ids ∧ p < id) (val : α) :
    (s.insertAfter parent id val).WellFormed where
  cell_some x hx := by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨⟨parent, val⟩, by simp [RGAState.insertAfter]⟩
    · have hne : x ≠ id := fun h => hfresh (h ▸ hx')
      simpa [RGAState.insertAfter, Function.update_of_ne hne] using hwf.cell_some x hx'
  parent_valid x hx c hc p hcp := by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp only [RGAState.insertAfter, Function.update_self, Option.some.injEq] at hc
      subst hc
      obtain ⟨hp_mem, hp_lt⟩ := hp p hcp
      exact ⟨Finset.mem_insert_of_mem hp_mem, hp_lt⟩
    · have hne : x ≠ id := fun h => hfresh (h ▸ hx')
      simp only [RGAState.insertAfter, Function.update_of_ne hne] at hc
      obtain ⟨hp_mem, hp_lt⟩ := hwf.parent_valid x hx' c hc p hcp
      exact ⟨Finset.mem_insert_of_mem hp_mem, hp_lt⟩

/-- Direct parent-to-child edge in the causal tree of `s`. -/
private def ParentEdge (s : RGAState P α) (p c : RGAId P) : Prop :=
  c ∈ s.ids ∧ (s.cell c).map RGACell.parent = some (some p)

/-- Upper-bound candidate set of vertices reachable below `parent`: all of `s.ids` for `none`,
and `{x ∈ s.ids | p < x}` for `some p`. -/
private def aboveIds (s : RGAState P α) : Option (RGAId P) → Finset (RGAId P)
  | none => s.ids
  | some p => s.ids.filter (fun x => p < x)

private theorem mem_childrenIds_iff (s : RGAState P α) (parent : Option (RGAId P))
    (id : RGAId P) :
    id ∈ s.childrenIds parent ↔
      id ∈ s.ids ∧ (s.cell id).map RGACell.parent = some parent := by
  simp [childrenIds]

private theorem nodup_childrenIds (s : RGAState P α) (parent : Option (RGAId P)) :
    (s.childrenIds parent).Nodup :=
  List.nodup_reverse.mpr (Finset.sort_nodup _ _)

private theorem pairwise_gt_childrenIds (s : RGAState P α) (parent : Option (RGAId P)) :
    (s.childrenIds parent).Pairwise (fun a b => b < a) := by
  have hle : ((s.ids.filter (fun id => (s.cell id).map RGACell.parent = some parent)).sort
      (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : ((s.ids.filter (fun id => (s.cell id).map RGACell.parent = some parent)).sort
      (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hlt : ((s.ids.filter (fun id => (s.cell id).map RGACell.parent = some parent)).sort
      (· ≤ ·)).Pairwise (· < ·) :=
    (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  exact List.pairwise_reverse.mpr hlt

/-- Exact specification of `childrenIds`: `s.childrenIds parent = l` whenever `l` is strictly
descending (`l.Pairwise (fun a b => b < a)`) and `l.toFinset` equals the filtered children set of
`parent` in `s.ids`. -/
theorem childrenIds_eq_of_pairwise (s : RGAState P α) (parent : Option (RGAId P))
    {l : List (RGAId P)} (hpw : l.Pairwise (fun a b => b < a))
    (hset : l.toFinset = s.ids.filter (fun id => (s.cell id).map RGACell.parent = some parent)) :
    s.childrenIds parent = l := by
  have hnd_l : l.Nodup := hpw.imp fun h => h.ne'
  have hperm : (s.childrenIds parent).Perm l :=
    (List.perm_ext_iff_of_nodup (nodup_childrenIds s parent) hnd_l).mpr fun id => by
      rw [mem_childrenIds_iff, ← List.mem_toFinset, hset, Finset.mem_filter]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _))
    (pairwise_gt_childrenIds s parent) hpw

private theorem mem_aboveIds_of_mem_childrenIds {s : RGAState P α} (hwf : s.WellFormed)
    {parent : Option (RGAId P)} {c : RGAId P} (hc : c ∈ s.childrenIds parent) :
    c ∈ s.aboveIds parent := by
  obtain ⟨hc_ids, hc_par⟩ := (mem_childrenIds_iff s parent c).mp hc
  cases parent with
  | none => exact hc_ids
  | some p =>
    obtain ⟨cell, hcell⟩ := hwf.cell_some c hc_ids
    simp only [hcell, Option.map_some, Option.some.injEq] at hc_par
    exact Finset.mem_filter.mpr ⟨hc_ids, (hwf.parent_valid c hc_ids cell hcell p hc_par).2⟩

private theorem aboveIds_card_lt_of_mem_childrenIds {s : RGAState P α} (hwf : s.WellFormed)
    {parent : Option (RGAId P)} {c : RGAId P} (hc : c ∈ s.childrenIds parent) :
    (s.aboveIds (some c)).card < (s.aboveIds parent).card := by
  have hc_ab : c ∈ s.aboveIds parent := mem_aboveIds_of_mem_childrenIds hwf hc
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨c, hc_ab, ?_⟩)
  · intro x hx
    obtain ⟨hx_ids, hcx⟩ := Finset.mem_filter.mp hx
    cases parent with
    | none => exact hx_ids
    | some p =>
      exact Finset.mem_filter.mpr ⟨hx_ids, (Finset.mem_filter.mp hc_ab).2.trans hcx⟩
  · simp [aboveIds]

private theorem parentEdge_lt {s : RGAState P α} (hwf : s.WellFormed)
    {p c : RGAId P} (h : ParentEdge s p c) : p < c := by
  obtain ⟨hc_ids, hc_par⟩ := h
  obtain ⟨cell, hcell⟩ := hwf.cell_some c hc_ids
  simp only [hcell, Option.map_some, Option.some.injEq] at hc_par
  exact (hwf.parent_valid c hc_ids cell hcell p hc_par).2

private theorem transGen_parentEdge_lt {s : RGAState P α} (hwf : s.WellFormed)
    {p x : RGAId P} (h : Relation.TransGen (ParentEdge s) p x) : p < x := by
  induction h with
  | single hpc => exact parentEdge_lt hwf hpc
  | tail _ hbc ih => exact ih.trans (parentEdge_lt hwf hbc)

omit [LinearOrder P] in
private theorem parentEdge_unique_parent {s : RGAState P α} {p₁ p₂ c : RGAId P}
    (h₁ : ParentEdge s p₁ c) (h₂ : ParentEdge s p₂ c) : p₁ = p₂ := by
  have heq : (some (some p₁) : Option (Option (RGAId P))) = some (some p₂) := h₁.2.symm.trans h₂.2
  exact Option.some.inj (Option.some.inj heq)

omit [LinearOrder P] in
private theorem transGen_tail {r : RGAId P → RGAId P → Prop} {x z : RGAId P}
    (h : Relation.TransGen r x z) : ∃ u, Relation.ReflTransGen r x u ∧ r u z := by
  cases h with
  | single hxz => exact ⟨x, .refl, hxz⟩
  | tail hxu huz => exact ⟨_, hxu.to_reflTransGen, huz⟩

omit [LinearOrder P] in
private theorem transGen_head {r : RGAId P → RGAId P → Prop} {x z : RGAId P}
    (h : Relation.TransGen r x z) : ∃ c, r x c ∧ (c = z ∨ Relation.TransGen r c z) := by
  induction h using Relation.TransGen.head_induction_on with
  | single hxz => exact ⟨z, hxz, Or.inl rfl⟩
  | head hxc hcz _ => exact ⟨_, hxc, Or.inr hcz⟩

private theorem not_transGen_of_children {s : RGAState P α} (hwf : s.WellFormed)
    {parent : Option (RGAId P)} {c₁ c₂ : RGAId P}
    (hc₁ : c₁ ∈ s.childrenIds parent) (hc₂ : c₂ ∈ s.childrenIds parent)
    (htg : Relation.TransGen (ParentEdge s) c₂ c₁) : False := by
  obtain ⟨u, hc₂u, huc₁⟩ := transGen_tail htg
  have hpar₁ := ((mem_childrenIds_iff s parent c₁).mp hc₁).2
  have heq := hpar₁.symm.trans huc₁.2
  cases parent with
  | none => cases heq
  | some p =>
    have hpu : p = u := Option.some.inj (Option.some.inj heq)
    have hpc₂ : p < c₂ := (Finset.mem_filter.mp (mem_aboveIds_of_mem_childrenIds hwf hc₂)).2
    have hc₂u_le : c₂ ≤ u := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hc₂u with rfl | ht
      · exact le_rfl
      · exact (transGen_parentEdge_lt hwf ht).le
    exact lt_irrefl u ((hpu ▸ hpc₂).trans_le hc₂u_le)

private theorem reflTransGen_parentEdge_eq_of_children {s : RGAState P α} (hwf : s.WellFormed)
    {parent : Option (RGAId P)} {c₁ c₂ x : RGAId P}
    (hc₁ : c₁ ∈ s.childrenIds parent) (hc₂ : c₂ ∈ s.childrenIds parent)
    (h₁ : Relation.ReflTransGen (ParentEdge s) c₁ x)
    (h₂ : Relation.ReflTransGen (ParentEdge s) c₂ x) :
    c₁ = c₂ := by
  induction h₁ with
  | refl =>
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h₂ with rfl | htg
    · rfl
    · exact absurd htg (not_transGen_of_children hwf hc₁ hc₂)
  | tail h₁y hyz ih =>
    cases h₂ with
    | refl =>
      exact absurd (Relation.TransGen.tail' h₁y hyz) (not_transGen_of_children hwf hc₂ hc₁)
    | tail hw hzw =>
      exact ih (parentEdge_unique_parent hyz hzw ▸ hw)

private theorem mem_subtreeIds_imp_transGen {s : RGAState P α} (hwf : s.WellFormed) :
    ∀ (fuel : ℕ) (p x : RGAId P), x ∈ s.subtreeIds fuel (some p) →
      Relation.TransGen (ParentEdge s) p x
  | 0, _, _, hx => by simp [subtreeIds] at hx
  | fuel + 1, p, x, hx => by
    simp only [subtreeIds, List.mem_flatMap, List.mem_cons] at hx
    obtain ⟨c, hc, rfl | hx_sub⟩ := hx
    · exact Relation.TransGen.single ((mem_childrenIds_iff s (some p) x).mp hc)
    · exact Relation.TransGen.head ((mem_childrenIds_iff s (some p) c).mp hc)
        (mem_subtreeIds_imp_transGen hwf fuel c x hx_sub)

private theorem transGen_imp_mem_subtreeIds {s : RGAState P α} (hwf : s.WellFormed) :
    ∀ (n : ℕ) (fuel : ℕ) (p x : RGAId P),
      (s.aboveIds (some p)).card = n →
      n ≤ fuel →
      Relation.TransGen (ParentEdge s) p x →
      x ∈ s.subtreeIds fuel (some p) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro fuel p x hcard hfuel htg
    obtain ⟨c, hpc, hcx⟩ := transGen_head htg
    have hc : c ∈ s.childrenIds (some p) := (mem_childrenIds_iff s (some p) c).mpr hpc
    have hlt := aboveIds_card_lt_of_mem_childrenIds hwf hc
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [subtreeIds, List.mem_flatMap, List.mem_cons]
      refine ⟨c, hc, ?_⟩
      rcases hcx with rfl | htg'
      · exact Or.inl rfl
      · exact Or.inr (ih (s.aboveIds (some c)).card (hcard ▸ hlt) f c x rfl (by omega) htg')

private theorem nodup_subtreeIds {s : RGAState P α} (hwf : s.WellFormed) :
    ∀ (fuel : ℕ) (parent : Option (RGAId P)), (s.subtreeIds fuel parent).Nodup
  | 0, _ => List.nodup_nil
  | fuel + 1, parent => by
    simp only [subtreeIds, List.nodup_flatMap]
    refine ⟨fun c _ => List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_subtreeIds hwf fuel (some c)⟩,
      ?_⟩
    · exact lt_irrefl c (transGen_parentEdge_lt hwf (mem_subtreeIds_imp_transGen hwf fuel c c hmem))
    · refine (nodup_childrenIds s parent).imp_of_mem fun {c₁ c₂} hc₁ hc₂ hne x hx₁ hx₂ => ?_
      have hrt₁ : Relation.ReflTransGen (ParentEdge s) c₁ x := by
        rcases List.mem_cons.mp hx₁ with rfl | h
        · exact .refl
        · exact (mem_subtreeIds_imp_transGen hwf fuel c₁ x h).to_reflTransGen
      have hrt₂ : Relation.ReflTransGen (ParentEdge s) c₂ x := by
        rcases List.mem_cons.mp hx₂ with rfl | h
        · exact .refl
        · exact (mem_subtreeIds_imp_transGen hwf fuel c₂ x h).to_reflTransGen
      exact hne (reflTransGen_parentEdge_eq_of_children hwf hc₁ hc₂ hrt₁ hrt₂)

private theorem mem_subtreeIds_none_of_mem_ids {s : RGAState P α} (hwf : s.WellFormed)
    {x : RGAId P} (hx : x ∈ s.ids) :
    ∃ r ∈ s.childrenIds none, Relation.ReflTransGen (ParentEdge s) r x := by
  induction hn : (s.ids.filter (fun y => y < x)).card using Nat.strongRecOn generalizing x with
  | ind n ih =>
    obtain ⟨c, hc⟩ := hwf.cell_some x hx
    cases hp : c.parent with
    | none =>
      exact ⟨x, (mem_childrenIds_iff s none x).mpr ⟨hx, by simp [hc, hp]⟩, .refl⟩
    | some p =>
      obtain ⟨hp_ids, hp_lt⟩ := hwf.parent_valid x hx c hc p hp
      have hcard_lt : (s.ids.filter (fun y => y < p)).card <
          (s.ids.filter (fun y => y < x)).card := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr
          ⟨p, Finset.mem_filter.mpr ⟨hp_ids, hp_lt⟩, by simp⟩)
        intro y hy
        obtain ⟨hy_ids, hyp⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hy_ids, hyp.trans hp_lt⟩
      obtain ⟨r, hr, hrp⟩ := ih _ (hn ▸ hcard_lt) hp_ids rfl
      exact ⟨r, hr, hrp.tail ⟨hx, by simp [hc, hp]⟩⟩

/-- Every vertex in a well-formed `RGAState` appears in `toVertexList`. -/
theorem mem_toVertexList_iff {s : RGAState P α} (hwf : s.WellFormed) (x : RGAId P) :
    x ∈ s.toVertexList ↔ x ∈ s.ids := by
  constructor
  · intro hx
    cases hcard : s.ids.card with
    | zero => simp [toVertexList, hcard, subtreeIds] at hx
    | succ f =>
      simp only [toVertexList, hcard, subtreeIds, List.mem_flatMap, List.mem_cons] at hx
      obtain ⟨r, hr, rfl | hx_sub⟩ := hx
      · exact ((mem_childrenIds_iff s none x).mp hr).1
      · have htg := mem_subtreeIds_imp_transGen hwf f r x hx_sub
        obtain ⟨u, _, hux⟩ := transGen_tail htg
        exact hux.1
  · intro hx
    obtain ⟨r, hr, hrx⟩ := mem_subtreeIds_none_of_mem_ids hwf hx
    have hlt := aboveIds_card_lt_of_mem_childrenIds hwf hr
    cases hcard : s.ids.card with
    | zero => simp [aboveIds, hcard] at hlt
    | succ f =>
      have hle_f : (s.aboveIds (some r)).card ≤ f := by
        have hlt' : (s.aboveIds (some r)).card < f + 1 := by
          simpa only [aboveIds.eq_1, hcard] using hlt
        omega
      simp only [toVertexList, hcard, subtreeIds, List.mem_flatMap, List.mem_cons]
      refine ⟨r, hr, ?_⟩
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hrx with rfl | htg
      · exact Or.inl rfl
      · exact Or.inr (transGen_imp_mem_subtreeIds hwf _ f r x rfl hle_f htg)

/-- `toVertexList` has no duplicate vertex identifiers on any well-formed `RGAState`. -/
theorem nodup_toVertexList {s : RGAState P α} (hwf : s.WellFormed) :
    s.toVertexList.Nodup :=
  nodup_subtreeIds hwf s.ids.card none

private theorem idxOf_flatMap_eq {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {xs : List β} {f : β → List γ} (hnd : (xs.flatMap f).Nodup)
    {c : β} (hc : c ∈ xs) {a : γ} (ha : a ∈ f c) :
    (xs.flatMap f).idxOf a = ((xs.take (xs.idxOf c)).flatMap f).length + (f c).idxOf a := by
  have hi : xs.idxOf c < xs.length := List.idxOf_lt_length_of_mem hc
  have hci : xs[xs.idxOf c] = c := List.getElem_idxOf hi
  have hj : (f c).idxOf a < (f xs[xs.idxOf c]).length := by
    rw [hci]
    exact List.idxOf_lt_length_of_mem ha
  have hget : (xs.flatMap f)[((xs.take (xs.idxOf c)).flatMap f).length + (f c).idxOf a]'(
      List.flatMap_prefix_add_lt xs f hi hj) = a := by
    rw [List.getElem_flatMap_prefix_add xs f hi hj]
    simpa only [hci] using List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  exact (congrArg (xs.flatMap f).idxOf hget.symm).trans (hnd.idxOf_getElem _ _)

private theorem idxOf_subtreeIds_lt_of_transGen {s : RGAState P α} (hwf : s.WellFormed) :
    ∀ (fuel : ℕ) (parent : Option (RGAId P)) (a b : RGAId P),
      (s.aboveIds parent).card ≤ fuel →
      a ∈ s.subtreeIds fuel parent →
      Relation.TransGen (ParentEdge s) a b →
      (s.subtreeIds fuel parent).idxOf a < (s.subtreeIds fuel parent).idxOf b
  | 0, _, _, _, _, ha, _ => by simp [subtreeIds] at ha
  | fuel + 1, parent, a, b, hfuel, ha, hab => by
    have hnd := nodup_subtreeIds hwf (fuel + 1) parent
    simp only [subtreeIds] at ha hnd ⊢
    obtain ⟨c, hc, ha_blk⟩ := List.mem_flatMap.mp ha
    have hlt_c := aboveIds_card_lt_of_mem_childrenIds hwf hc
    have hf_c : (s.aboveIds (some c)).card ≤ fuel := by omega
    rcases List.mem_cons.mp ha_blk with rfl | ha_sub
    · have hb_sub : b ∈ s.subtreeIds fuel (some a) :=
        transGen_imp_mem_subtreeIds hwf _ fuel a b rfl hf_c hab
      have hne : a ≠ b := (transGen_parentEdge_lt hwf hab).ne
      rw [idxOf_flatMap_eq hnd hc (List.mem_cons_self),
        idxOf_flatMap_eq hnd hc (List.mem_cons_of_mem a hb_sub)]
      exact Nat.add_lt_add_left (by simp [List.idxOf_cons_ne _ hne]) _
    · have htg_cb : Relation.TransGen (ParentEdge s) c b :=
        (mem_subtreeIds_imp_transGen hwf fuel c a ha_sub).trans hab
      have hb_sub : b ∈ s.subtreeIds fuel (some c) :=
        transGen_imp_mem_subtreeIds hwf _ fuel c b rfl hf_c htg_cb
      have hne_ca : c ≠ a :=
        (transGen_parentEdge_lt hwf (mem_subtreeIds_imp_transGen hwf fuel c a ha_sub)).ne
      have hne_cb : c ≠ b := (transGen_parentEdge_lt hwf htg_cb).ne
      have hrec := idxOf_subtreeIds_lt_of_transGen hwf fuel (some c) a b hf_c ha_sub hab
      rw [idxOf_flatMap_eq hnd hc (List.mem_cons_of_mem c ha_sub),
        idxOf_flatMap_eq hnd hc (List.mem_cons_of_mem c hb_sub)]
      exact Nat.add_lt_add_left
        (by simp [List.idxOf_cons_ne _ hne_ca, List.idxOf_cons_ne _ hne_cb, hrec]) _

private theorem idxOf_childrenIds_lt_of_gt (s : RGAState P α) (par : Option (RGAId P))
    {c₁ c₂ : RGAId P} (hc₁ : c₁ ∈ s.childrenIds par) (hc₂ : c₂ ∈ s.childrenIds par)
    (hba : c₂ < c₁) :
    (s.childrenIds par).idxOf c₁ < (s.childrenIds par).idxOf c₂ := by
  have hpw := pairwise_gt_childrenIds s par
  have h1 := List.idxOf_lt_length_of_mem hc₁
  have h2 := List.idxOf_lt_length_of_mem hc₂
  rcases lt_trichotomy ((s.childrenIds par).idxOf c₁) ((s.childrenIds par).idxOf c₂) with
    hlt | heq | hgt
  · exact hlt
  · exact absurd ((List.idxOf_inj hc₁).mp heq) hba.ne'
  · have hlt' := hpw.rel_getElem_of_lt h2 h1 hgt
    simp only [List.getElem_idxOf h1, List.getElem_idxOf h2] at hlt'
    exact absurd (hba.trans hlt') (lt_irrefl _)

private theorem idxOf_subtreeIds_lt_of_sibling {s : RGAState P α} (hwf : s.WellFormed) :
    ∀ (fuel : ℕ) (parent : Option (RGAId P)) (par : Option (RGAId P)) (a b : RGAId P),
      (s.aboveIds parent).card ≤ fuel →
      a ∈ s.subtreeIds fuel parent →
      b ∈ s.subtreeIds fuel parent →
      a ∈ s.childrenIds par →
      b ∈ s.childrenIds par →
      b < a →
      (s.subtreeIds fuel parent).idxOf a < (s.subtreeIds fuel parent).idxOf b
  | 0, _, _, _, _, _, ha, _, _, _, _ => by simp [subtreeIds] at ha
  | fuel + 1, parent, par, a, b, hfuel, ha, hb, hap, hbp, hba => by
    have hnd := nodup_subtreeIds hwf (fuel + 1) parent
    simp only [subtreeIds] at ha hb hnd ⊢
    obtain ⟨c₁, hc₁, ha_blk⟩ := List.mem_flatMap.mp ha
    obtain ⟨c₂, hc₂, hb_blk⟩ := List.mem_flatMap.mp hb
    by_cases hpar_eq : par = parent
    · subst hpar_eq
      have hrt₁ : Relation.ReflTransGen (ParentEdge s) c₁ a :=
        (List.mem_cons.mp ha_blk).elim (fun h => h ▸ .refl)
          (fun h => (mem_subtreeIds_imp_transGen hwf fuel c₁ a h).to_reflTransGen)
      have hrt₂ : Relation.ReflTransGen (ParentEdge s) c₂ b :=
        (List.mem_cons.mp hb_blk).elim (fun h => h ▸ .refl)
          (fun h => (mem_subtreeIds_imp_transGen hwf fuel c₂ b h).to_reflTransGen)
      have heq₁ : c₁ = a := reflTransGen_parentEdge_eq_of_children hwf hc₁ hap hrt₁ .refl
      have heq₂ : c₂ = b := reflTransGen_parentEdge_eq_of_children hwf hc₂ hbp hrt₂ .refl
      subst heq₁
      subst heq₂
      rw [idxOf_flatMap_eq hnd hc₁ ha_blk, idxOf_flatMap_eq hnd hc₂ hb_blk]
      have h1 := List.idxOf_lt_length_of_mem hc₁
      exact List.flatMap_prefix_add_lt_of_lt _ _ h1 (by simp [List.getElem_idxOf h1])
        (idxOf_childrenIds_lt_of_gt s par hc₁ hc₂ hba)
    · have ha_ne : a ≠ c₁ := fun h =>
        hpar_eq (Option.some.inj (((mem_childrenIds_iff s par a).mp hap).2.symm.trans
          (h ▸ ((mem_childrenIds_iff s parent c₁).mp hc₁).2)))
      have hb_ne : b ≠ c₂ := fun h =>
        hpar_eq (Option.some.inj (((mem_childrenIds_iff s par b).mp hbp).2.symm.trans
          (h ▸ ((mem_childrenIds_iff s parent c₂).mp hc₂).2)))
      have ha_sub : a ∈ s.subtreeIds fuel (some c₁) := (List.mem_cons.mp ha_blk).resolve_left ha_ne
      have hb_sub : b ∈ s.subtreeIds fuel (some c₂) := (List.mem_cons.mp hb_blk).resolve_left hb_ne
      cases par with
      | none =>
        obtain ⟨u, _, hua⟩ := transGen_tail (mem_subtreeIds_imp_transGen hwf fuel c₁ a ha_sub)
        have hnone : (none : Option (RGAId P)) = some u :=
          Option.some.inj (((mem_childrenIds_iff s none a).mp hap).2.symm.trans hua.2)
        cases hnone
      | some p =>
        obtain ⟨u₁, hcu₁, hua⟩ := transGen_tail (mem_subtreeIds_imp_transGen hwf fuel c₁ a ha_sub)
        obtain ⟨u₂, hcu₂, hub⟩ := transGen_tail (mem_subtreeIds_imp_transGen hwf fuel c₂ b hb_sub)
        have hrt₁ : Relation.ReflTransGen (ParentEdge s) c₁ p :=
          parentEdge_unique_parent hua ((mem_childrenIds_iff s (some p) a).mp hap) ▸ hcu₁
        have hrt₂ : Relation.ReflTransGen (ParentEdge s) c₂ p :=
          parentEdge_unique_parent hub ((mem_childrenIds_iff s (some p) b).mp hbp) ▸ hcu₂
        have hc_eq : c₁ = c₂ := reflTransGen_parentEdge_eq_of_children hwf hc₁ hc₂ hrt₁ hrt₂
        subst hc_eq
        have hlt_c := aboveIds_card_lt_of_mem_childrenIds hwf hc₁
        have hrec := idxOf_subtreeIds_lt_of_sibling hwf fuel (some c₁) (some p) a b
          (by omega) ha_sub hb_sub hap hbp hba
        rw [idxOf_flatMap_eq hnd hc₁ ha_blk, idxOf_flatMap_eq hnd hc₁ hb_blk]
        exact Nat.add_lt_add_left
          (by simp [List.idxOf_cons_ne _ ha_ne.symm, List.idxOf_cons_ne _ hb_ne.symm, hrec]) _

private theorem idxOf_filter_lt_of_lt {γ : Type*} [DecidableEq γ]
    {l : List γ} {p : γ → Bool} (hnd : l.Nodup) {a b : γ}
    (ha : a ∈ l) (hb : b ∈ l) (hpa : p a = true) (hpb : p b = true)
    (hlt : l.idxOf a < l.idxOf b) :
    (l.filter p).idxOf a < (l.filter p).idxOf b := by
  obtain ⟨idx, hval, hmono⟩ := Cslib.ForMathlib.List.filter_strictMono_indices l p
  have hfa : (l.filter p).idxOf a < (l.filter p).length :=
    List.idxOf_lt_length_of_mem (List.mem_filter.mpr ⟨ha, hpa⟩)
  have hfb : (l.filter p).idxOf b < (l.filter p).length :=
    List.idxOf_lt_length_of_mem (List.mem_filter.mpr ⟨hb, hpb⟩)
  have hia : l.idxOf a = (idx ⟨(l.filter p).idxOf a, hfa⟩).val :=
    (congrArg l.idxOf ((List.getElem_idxOf hfa).symm.trans (hval ⟨_, hfa⟩))).trans
      (hnd.idxOf_getElem _ _)
  have hib : l.idxOf b = (idx ⟨(l.filter p).idxOf b, hfb⟩).val :=
    (congrArg l.idxOf ((List.getElem_idxOf hfb).symm.trans (hval ⟨_, hfb⟩))).trans
      (hnd.idxOf_getElem _ _)
  rw [hia, hib] at hlt
  rcases lt_trichotomy ((l.filter p).idxOf a) ((l.filter p).idxOf b) with h | heq | hgt
  · exact h
  · have hfin : (⟨(l.filter p).idxOf a, hfa⟩ : Fin _) = ⟨(l.filter p).idxOf b, hfb⟩ := Fin.ext heq
    exact absurd (hfin ▸ hlt) (lt_irrefl _)
  · exact absurd (hlt.trans (hmono ⟨_, hfb⟩ ⟨_, hfa⟩ hgt)) (lt_irrefl _)

private theorem toList_getElem?_idxOf {s : RGAState P α} (hwf : s.WellFormed)
    {id : RGAId P} {c : RGACell P α} (hvis : id ∈ s.toVisibleIds) (hcell : s.cell id = some c) :
    s.toList[s.toVisibleIds.idxOf id]? = some c.val := by
  have hall : ∀ x ∈ s.toVisibleIds, ((s.cell x).map RGACell.val).isSome := by
    intro x hx
    obtain ⟨cx, hcx⟩ := hwf.cell_some x ((mem_toVertexList_iff hwf x).mp (List.mem_filter.mp hx).1)
    simp [hcx]
  rw [toList, Cslib.ForMathlib.List.getElem?_filterMap_of_forall_isSome hall,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hvis), List.getElem_idxOf]
  simp [hcell]

end RGAState

/-- Causal insert order preservation in `RGA` ([RohJeonKimLee2011];
[AttiyaBurckhardtGotsmanMorrisonYangZawirski2016]): in any well-formed `RGAState`, if vertex `b`
was inserted after vertex `a` (`s.cell b = some ⟨some a, vb⟩`) and neither vertex is tombstoned,
then `a` strictly precedes `b` in both `toVisibleIds` and `toList`. -/
theorem rga_preserves_causal_insert_order {P α : Type*} [LinearOrder P]
    {s : RGAState P α} (hwf : s.WellFormed) {a b : RGAId P} {pa : Option (RGAId P)} {va vb : α}
    (hb_ids : b ∈ s.ids)
    (ha_cell : s.cell a = some ⟨pa, va⟩) (hb_cell : s.cell b = some ⟨some a, vb⟩)
    (ha_live : a ∉ s.tombstones) (hb_live : b ∉ s.tombstones) :
    s.toVisibleIds.idxOf a < s.toVisibleIds.idxOf b ∧
      s.toList[s.toVisibleIds.idxOf a]? = some va ∧
      s.toList[s.toVisibleIds.idxOf b]? = some vb := by
  have ha_ids : a ∈ s.ids := (hwf.parent_valid b hb_ids _ hb_cell a rfl).1
  have ha_vl : a ∈ s.toVertexList := (RGAState.mem_toVertexList_iff hwf a).mpr ha_ids
  have hb_vl : b ∈ s.toVertexList := (RGAState.mem_toVertexList_iff hwf b).mpr hb_ids
  have hlt_vl : s.toVertexList.idxOf a < s.toVertexList.idxOf b :=
    RGAState.idxOf_subtreeIds_lt_of_transGen hwf s.ids.card none a b le_rfl ha_vl
      (Relation.TransGen.single ⟨hb_ids, by simp [hb_cell]⟩)
  have hlt_vis : s.toVisibleIds.idxOf a < s.toVisibleIds.idxOf b :=
    RGAState.idxOf_filter_lt_of_lt (RGAState.nodup_toVertexList hwf) ha_vl hb_vl
      (by simp [ha_live]) (by simp [hb_live]) hlt_vl
  have ha_vis : a ∈ s.toVisibleIds := List.mem_filter.mpr ⟨ha_vl, by simp [ha_live]⟩
  have hb_vis : b ∈ s.toVisibleIds := List.mem_filter.mpr ⟨hb_vl, by simp [hb_live]⟩
  exact ⟨hlt_vis,
    RGAState.toList_getElem?_idxOf hwf ha_vis ha_cell,
    RGAState.toList_getElem?_idxOf hwf hb_vis hb_cell⟩

/-- Concurrent sibling tie-breaking in `RGA` ([ShapiroPreguicaBaqueroZawirski2011R], §3.5.1,
Specification 19): among two live vertices `a` and `b` inserted under the same parent `par`, the
higher identifier (`b < a`) strictly precedes the lower in `toVisibleIds` and `toList`. -/
theorem rga_concurrent_siblings_order {P α : Type*} [LinearOrder P]
    {s : RGAState P α} (hwf : s.WellFormed) {a b : RGAId P} {par : Option (RGAId P)} {va vb : α}
    (ha_ids : a ∈ s.ids) (hb_ids : b ∈ s.ids)
    (ha_cell : s.cell a = some ⟨par, va⟩) (hb_cell : s.cell b = some ⟨par, vb⟩)
    (hba : b < a) (ha_live : a ∉ s.tombstones) (hb_live : b ∉ s.tombstones) :
    s.toVisibleIds.idxOf a < s.toVisibleIds.idxOf b ∧
      s.toList[s.toVisibleIds.idxOf a]? = some va ∧
      s.toList[s.toVisibleIds.idxOf b]? = some vb := by
  have ha_vl : a ∈ s.toVertexList := (RGAState.mem_toVertexList_iff hwf a).mpr ha_ids
  have hb_vl : b ∈ s.toVertexList := (RGAState.mem_toVertexList_iff hwf b).mpr hb_ids
  have hap : a ∈ s.childrenIds par :=
    (RGAState.mem_childrenIds_iff s par a).mpr ⟨ha_ids, by simp [ha_cell]⟩
  have hbp : b ∈ s.childrenIds par :=
    (RGAState.mem_childrenIds_iff s par b).mpr ⟨hb_ids, by simp [hb_cell]⟩
  have hlt_vl : s.toVertexList.idxOf a < s.toVertexList.idxOf b :=
    RGAState.idxOf_subtreeIds_lt_of_sibling hwf s.ids.card none par a b le_rfl ha_vl hb_vl
      hap hbp hba
  have hlt_vis : s.toVisibleIds.idxOf a < s.toVisibleIds.idxOf b :=
    RGAState.idxOf_filter_lt_of_lt (RGAState.nodup_toVertexList hwf) ha_vl hb_vl
      (by simp [ha_live]) (by simp [hb_live]) hlt_vl
  have ha_vis : a ∈ s.toVisibleIds := List.mem_filter.mpr ⟨ha_vl, by simp [ha_live]⟩
  have hb_vis : b ∈ s.toVisibleIds := List.mem_filter.mpr ⟨hb_vl, by simp [hb_live]⟩
  exact ⟨hlt_vis,
    RGAState.toList_getElem?_idxOf hwf ha_vis ha_cell,
    RGAState.toList_getElem?_idxOf hwf hb_vis hb_cell⟩

end Cslib.Distributed.CRDT
