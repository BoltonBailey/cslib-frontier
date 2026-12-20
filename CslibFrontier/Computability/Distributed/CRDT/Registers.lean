/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.CRDT.CvRDT
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot

/-!
# Replicated Registers (`LWWRegister`, `MVRegister`) and `LWWElementSet`

This module formalizes state-based register CRDTs and the Last-Writer-Wins Element Set as steps
toward #18800 / #7502 (after Shapiro, Preguiça, Baquero, and Zawirski
[ShapiroPreguicaBaqueroZawirski2011R], §§3.2.1–3.2.2 & §3.3.3, Specifications 8 & 10, Figure 12,
and Almeida, Shoker, and Baquero [AlmeidaShokerBaquero2018], §7.4, Figure 14):

* **`LWWStamp` & `LWWRegister` (Specification 8):** state-based Last-Writer-Wins register with
  lexicographic `(timestamp, replica)` ordering and an explicit `[LinearOrder V]` fallback tie-break
  on equal `(timestamp, replica)` pairs so that `SemilatticeSup` / `LinearOrder` holds
  unconditionally; in executions with unique `(timestamp, replica)` stamps, the value tie-breaker is
  never invoked (`LWWRegister.sup_wins_of_timestamp_lt`, `LWWRegister.sup_wins_of_replica_lt`).
* **`LWWElementSet` (§3.3.3, Figure 12):** maps each element to its highest add-timestamp and
  highest remove-timestamp (`WithBot (LWWStamp T P)`), proving both add-bias (`mem_addBias_iff`) and
  remove-bias (`mem_remBias_iff`) semantics, `CvRDT` instances, and concurrent equal-timestamp
  separation (`addBias_wins_equal_ts`, `remBias_wins_equal_ts`).
* **`MVRegister` (Specification 10 / Figure 14):** Multi-Value Register storing `(dot, val)` entries
  paired with a causal version vector `vv : P → ℕ` and positive dot validity (`0 < e.seq ≤ vv p`),
  proving all `SemilatticeSup` and `OrderBot` axioms unconditionally, concurrent write preservation
  (`mvRegister_preserves_concurrent_writes`), and causal overwrite even under stale ancestor merges
  (`mvRegister_overwrites_causal_ancestor`).

## Model scope relative to primary sources

* `LWWRegister` assumes `[LinearOrder V]` purely to make `SemilatticeSup` total when two malformed
  writes share an identical `(timestamp, replica)` pair; Shapiro et al. Specification 8 assumes
  timestamps are globally unique across writes.
* `LWWElementSet` compacts [ShapiroPreguicaBaqueroZawirski2011R], §3.3.3, Figure 12's pair-sets
  `(A, R)` of `(element, timestamp)` entries into pointwise maximum add/remove timestamps
  `α → WithBot (LWWStamp T P)`, and provides remove-biased membership (`memRemBias`, cf.
  [AlmeidaShokerBaquero2018], §7.2, p. 16) alongside RR-7506 §3.3.3's add-biased lookup
  (`memAddBias`).
* `MVRegister` uses the dot-store plus version-vector representation (equivalent to
  [AlmeidaShokerBaquero2018], Figure 14, with causal context compressed to a per-replica version
  vector `P → ℕ`) rather than tagging each value with a full version vector as in Specification 10.

## Main definitions

* `Cslib.Distributed.CRDT.LWWStamp`, `Cslib.Distributed.CRDT.LWWEntry`,
  `Cslib.Distributed.CRDT.LWWRegister`, `Cslib.Distributed.CRDT.LWWRegister.cvrdt`: state-based
  Last-Writer-Wins register.
* `Cslib.Distributed.CRDT.LWWElementSetOp`, `Cslib.Distributed.CRDT.LWWElementSet`,
  `Cslib.Distributed.CRDT.LWWElementSet.memAddBias`,
  `Cslib.Distributed.CRDT.LWWElementSet.memRemBias`,
  `Cslib.Distributed.CRDT.LWWElementSet.cvrdtAddBias`,
  `Cslib.Distributed.CRDT.LWWElementSet.cvrdtRemBias`: add-biased and remove-biased LWW-Element-Set.
* `Cslib.Distributed.CRDT.MVEntry`, `Cslib.Distributed.CRDT.MVRegisterOp`,
  `Cslib.Distributed.CRDT.MVRegister`, `Cslib.Distributed.CRDT.MVRegister.cvrdt`: state-based
  Multi-Value Register with version-vector causal context.

## Main results

* `Cslib.Distributed.CRDT.LWWRegister.sup_wins_of_timestamp_lt`,
  `Cslib.Distributed.CRDT.LWWRegister.sup_wins_of_replica_lt`,
  `Cslib.Distributed.CRDT.LWWRegister.assign_wins_of_lt`: LWW timestamp precedence and replica
  tie-breaking.
* `Cslib.Distributed.CRDT.LWWElementSet.mem_addBias_iff`,
  `Cslib.Distributed.CRDT.LWWElementSet.mem_remBias_iff`,
  `Cslib.Distributed.CRDT.LWWElementSet.addBias_wins_equal_ts`,
  `Cslib.Distributed.CRDT.LWWElementSet.remBias_wins_equal_ts`: add-bias vs. remove-bias
  characterizations and concurrent tie-breaking separation.
* `Cslib.Distributed.CRDT.mvRegister_preserves_concurrent_writes`,
  `Cslib.Distributed.CRDT.mvRegister_overwrites_causal_ancestor`: multi-value register concurrent
  sibling retention and causal ancestor overwriting.

## References

* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *A comprehensive study of Convergent and
  Commutative Replicated Data Types*][ShapiroPreguicaBaqueroZawirski2011R]
* [P. S. Almeida, A. Shoker, C. Baquero, *Delta state replicated data
  types*][AlmeidaShokerBaquero2018]
-/

public section

namespace Cslib.Distributed.CRDT

/-! ### `LWWStamp` and `LWWRegister`: Last-Writer-Wins Register -/

/-- Totally ordered logical timestamp `(timestamp, replica)` with lexicographic replica-ID
tie-breaking ([ShapiroPreguicaBaqueroZawirski2011R], §§3.2.1 & 3.3.3). -/
@[ext]
structure LWWStamp (T P : Type*) where
  /-- Logical or wall-clock write timestamp. -/
  timestamp : T
  /-- Originating replica identifier for deterministic tie-breaking. -/
  replica : P
  deriving @[expose] DecidableEq

/-- Lexicographic `LinearOrder` on `LWWStamp T P`: compares `timestamp` first, then `replica`. -/
instance {T P : Type*} [LinearOrder T] [LinearOrder P] : LinearOrder (LWWStamp T P) :=
  LinearOrder.lift' (fun s : LWWStamp T P => toLex (s.timestamp, s.replica)) fun a b h => by
    have hpair := Prod.ext_iff.mp (Equiv.apply_eq_iff_eq toLex |>.mp h)
    exact LWWStamp.ext hpair.1 hpair.2

namespace LWWStamp

variable {T P : Type*} [LinearOrder T] [LinearOrder P]

/-- Strict timestamp order implies strict `LWWStamp` order regardless of replica ID. -/
theorem lt_of_timestamp_lt {a b : LWWStamp T P} (h : a.timestamp < b.timestamp) : a < b :=
  Prod.Lex.left _ _ h

/-- Equal timestamps are broken lexicographically by `replica`. -/
theorem lt_of_timestamp_eq_of_replica_lt {a b : LWWStamp T P}
    (ht : a.timestamp = b.timestamp) (hp : a.replica < b.replica) : a < b := by
  change toLex (a.timestamp, a.replica) < toLex (b.timestamp, b.replica)
  rw [ht]
  exact Prod.Lex.right _ hp

end LWWStamp

/-- Timestamped write entry `(stamp, value)` for `LWWRegister`. -/
@[ext]
structure LWWEntry (T P V : Type*) where
  /-- Lexicographic `(timestamp, replica)` write stamp. -/
  stamp : LWWStamp T P
  /-- Written register value. -/
  value : V
  deriving @[expose] DecidableEq

/-- Lexicographic `LinearOrder` on `LWWEntry T P V`: compares `stamp` first, falling back to
`value` only on identical `(timestamp, replica)` pairs so `SemilatticeSup` is total. -/
instance {T P V : Type*} [LinearOrder T] [LinearOrder P] [LinearOrder V] :
    LinearOrder (LWWEntry T P V) :=
  LinearOrder.lift' (fun e : LWWEntry T P V => toLex (e.stamp, e.value)) fun a b h => by
    have hpair := Prod.ext_iff.mp (Equiv.apply_eq_iff_eq toLex |>.mp h)
    exact LWWEntry.ext hpair.1 hpair.2

namespace LWWEntry

variable {T P V : Type*} [LinearOrder T] [LinearOrder P] [LinearOrder V]

/-- Strictly greater `stamp` always wins regardless of `value`. -/
theorem lt_of_stamp_lt {a b : LWWEntry T P V} (h : a.stamp < b.stamp) : a < b :=
  Prod.Lex.left _ _ h

end LWWEntry

/-- State-based Last-Writer-Wins Register (`LWW-Register`, [ShapiroPreguicaBaqueroZawirski2011R],
§3.2.1, Specification 8, p. 17) storing `WithBot (LWWEntry T P V)`, where `⊥` represents the
unassigned initial register. -/
@[ext]
structure LWWRegister (T P V : Type*) where
  /-- Current winning timestamped write entry, or `⊥` if unassigned. -/
  state : WithBot (LWWEntry T P V)
  deriving @[expose] DecidableEq

/-- `LinearOrder` (and hence `SemilatticeSup`) on `LWWRegister T P V` lifted from `WithBot`. -/
instance {T P V : Type*} [LinearOrder T] [LinearOrder P] [LinearOrder V] :
    LinearOrder (LWWRegister T P V) :=
  LinearOrder.lift' LWWRegister.state fun _ _ h => LWWRegister.ext h

instance {T P V : Type*} [LinearOrder T] [LinearOrder P] [LinearOrder V] :
    OrderBot (LWWRegister T P V) where
  bot := ⟨⊥⟩
  bot_le x := by
    change (⊥ : WithBot (LWWEntry T P V)) ≤ x.state
    exact bot_le

namespace LWWRegister

/-- Construct an `LWWRegister` holding a single write entry `e`. -/
@[expose]
def ofEntry {T P V : Type*} (e : LWWEntry T P V) : LWWRegister T P V :=
  ⟨(e : WithBot (LWWEntry T P V))⟩

/-- Read the current register value (`none` if unassigned, `some e.value` otherwise). -/
@[expose]
def value {T P V : Type*} (r : LWWRegister T P V) : Option V :=
  Option.map LWWEntry.value r.state

@[simp, scoped grind =]
theorem value_ofEntry {T P V : Type*} (e : LWWEntry T P V) :
    (ofEntry e).value = some e.value := rfl

variable {T P V : Type*} [LinearOrder T] [LinearOrder P] [LinearOrder V]

/-- Initial unassigned `LWWRegister`. -/
@[expose]
def empty : LWWRegister T P V := ⊥

/-- Update the register with write entry `e` via semilattice join (`r ⊔ ofEntry e`). -/
@[expose]
def assign (e : LWWEntry T P V) (r : LWWRegister T P V) : LWWRegister T P V :=
  r ⊔ ofEntry e

@[simp, scoped grind =]
theorem value_empty : (empty : LWWRegister T P V).value = none := rfl

/-- Merging two `LWWRegister` entries chooses the strictly higher `timestamp`. -/
theorem sup_wins_of_timestamp_lt {e₁ e₂ : LWWEntry T P V}
    (h : e₁.stamp.timestamp < e₂.stamp.timestamp) :
    ofEntry e₁ ⊔ ofEntry e₂ = ofEntry e₂ := by
  have hle : ofEntry e₁ ≤ ofEntry e₂ :=
    WithBot.coe_le_coe.mpr (LWWEntry.lt_of_stamp_lt (LWWStamp.lt_of_timestamp_lt h)).le
  exact sup_eq_right.mpr hle

/-- Merging two `LWWRegister` entries with equal `timestamp` breaks ties by higher `replica`. -/
theorem sup_wins_of_replica_lt {e₁ e₂ : LWWEntry T P V}
    (ht : e₁.stamp.timestamp = e₂.stamp.timestamp) (hp : e₁.stamp.replica < e₂.stamp.replica) :
    ofEntry e₁ ⊔ ofEntry e₂ = ofEntry e₂ := by
  have hle : ofEntry e₁ ≤ ofEntry e₂ :=
    WithBot.coe_le_coe.mpr
      (LWWEntry.lt_of_stamp_lt (LWWStamp.lt_of_timestamp_eq_of_replica_lt ht hp)).le
  exact sup_eq_right.mpr hle

/-- Assigning an entry with a strictly greater stamp overwrites the current register value. -/
theorem assign_wins_of_lt {e₁ e₂ : LWWEntry T P V} (h : e₁.stamp < e₂.stamp) :
    ((ofEntry e₁).assign e₂).value = some e₂.value := by
  have hle : ofEntry e₁ ≤ ofEntry e₂ := WithBot.coe_le_coe.mpr (LWWEntry.lt_of_stamp_lt h).le
  simp only [assign, sup_eq_right.mpr hle, value_ofEntry]

/-- State-based `CvRDT` instance for `LWWRegister T P V` (guaranteeing `SEC` via
`CvRDT.strong_convergence`). -/
@[expose]
def cvrdt : CvRDT (LWWRegister T P V) (LWWEntry T P V) (Option V) where
  init := empty
  query := value
  update := assign
  update_infl _ _ := le_sup_left

end LWWRegister

/-! ### `LWWElementSet`: Last-Writer-Wins Element Set (Add-Bias & Remove-Bias) -/

/-- Operations on an `LWWElementSet T P α`: timestamped element additions and removals. -/
inductive LWWElementSetOp (T P α : Type*) where
  /-- Add `elem` at timestamp `stamp`. -/
  | add (elem : α) (stamp : LWWStamp T P)
  /-- Remove `elem` at timestamp `stamp`. -/
  | remove (elem : α) (stamp : LWWStamp T P)
  deriving @[expose] DecidableEq

/-- State-based Last-Writer-Wins Element Set (`LWW-Element-Set`,
[ShapiroPreguicaBaqueroZawirski2011R], §3.3.3, Figure 12, p. 24): maps each element `x : α`
to its highest observed add-timestamp `addTs x` and highest observed remove-timestamp `remTs x`
in `WithBot (LWWStamp T P)`. -/
@[ext]
structure LWWElementSet (T P α : Type*) where
  /-- Highest observed add-timestamp per element (`⊥` if never added). -/
  addTs : α → WithBot (LWWStamp T P)
  /-- Highest observed remove-timestamp per element (`⊥` if never removed). -/
  remTs : α → WithBot (LWWStamp T P)

instance {T P α : Type*} [Fintype α] [DecidableEq T] [DecidableEq P] :
    DecidableEq (LWWElementSet T P α) :=
  fun a b => decidable_of_iff (a.addTs = b.addTs ∧ a.remTs = b.remTs)
    ⟨fun ⟨h1, h2⟩ => LWWElementSet.ext h1 h2,
     fun h => ⟨congrArg LWWElementSet.addTs h, congrArg LWWElementSet.remTs h⟩⟩

instance {T P α : Type*} [LinearOrder T] [LinearOrder P] :
    SemilatticeSup (LWWElementSet T P α) where
  le a b := a.addTs ≤ b.addTs ∧ a.remTs ≤ b.remTs
  sup a b := ⟨a.addTs ⊔ b.addTs, a.remTs ⊔ b.remTs⟩
  le_refl a := ⟨le_refl a.addTs, le_refl a.remTs⟩
  le_trans _ _ _ h₁ h₂ := ⟨le_trans h₁.1 h₂.1, le_trans h₁.2 h₂.2⟩
  le_antisymm _ _ h₁ h₂ := LWWElementSet.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨sup_le h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩

instance {T P α : Type*} [LinearOrder T] [LinearOrder P] :
    OrderBot (LWWElementSet T P α) where
  bot := ⟨fun _ => ⊥, fun _ => ⊥⟩
  bot_le _ := ⟨fun _ => bot_le, fun _ => bot_le⟩

namespace LWWElementSet

variable {T P α : Type*} [LinearOrder T] [LinearOrder P]

/-- Initial empty `LWWElementSet`. -/
@[expose]
def empty : LWWElementSet T P α := ⊥

@[simp, scoped grind =]
theorem addTs_empty (x : α) : (empty : LWWElementSet T P α).addTs x = ⊥ := rfl

@[simp, scoped grind =]
theorem remTs_empty (x : α) : (empty : LWWElementSet T P α).remTs x = ⊥ := rfl

@[simp, scoped grind =]
theorem addTs_sup (a b : LWWElementSet T P α) (x : α) :
    (a ⊔ b).addTs x = a.addTs x ⊔ b.addTs x := rfl

@[simp, scoped grind =]
theorem remTs_sup (a b : LWWElementSet T P α) (x : α) :
    (a ⊔ b).remTs x = a.remTs x ⊔ b.remTs x := rfl

/-- Record an addition of `x` at timestamp `ts` (retaining `max` with any existing add stamp). -/
@[expose]
def add [DecidableEq α] (x : α) (ts : LWWStamp T P) (s : LWWElementSet T P α) :
    LWWElementSet T P α where
  addTs := Function.update s.addTs x (s.addTs x ⊔ (ts : WithBot (LWWStamp T P)))
  remTs := s.remTs

/-- Record a removal of `x` at timestamp `ts` (retaining `max` with any existing remove stamp). -/
@[expose]
def remove [DecidableEq α] (x : α) (ts : LWWStamp T P) (s : LWWElementSet T P α) :
    LWWElementSet T P α where
  addTs := s.addTs
  remTs := Function.update s.remTs x (s.remTs x ⊔ (ts : WithBot (LWWStamp T P)))

/-- Apply an `LWWElementSetOp` to `s`. -/
@[expose]
def applyOp [DecidableEq α] :
    LWWElementSetOp T P α → LWWElementSet T P α → LWWElementSet T P α
  | .add x ts, s => s.add x ts
  | .remove x ts, s => s.remove x ts

/-- Monotonicity (inflationarity) of `LWWElementSet.applyOp`. -/
theorem le_applyOp [DecidableEq α] (op : LWWElementSetOp T P α) (s : LWWElementSet T P α) :
    s ≤ s.applyOp op := by
  cases op with
  | add x ts =>
    refine ⟨fun y => ?_, le_refl s.remTs⟩
    rcases eq_or_ne y x with rfl | hyx
    · simp only [applyOp, add, Function.update_self]
      exact le_sup_left
    · simp only [applyOp, add, Function.update_of_ne hyx]
      exact le_rfl
  | remove x ts =>
    refine ⟨le_refl s.addTs, fun y => ?_⟩
    rcases eq_or_ne y x with rfl | hyx
    · simp only [applyOp, remove, Function.update_self]
      exact le_sup_left
    · simp only [applyOp, remove, Function.update_of_ne hyx]
      exact le_rfl

/-- Add-biased membership: `x` has been added (`addTs x ≠ ⊥`) and `remTs x ≤ addTs x`
(equal timestamps favor `add`). -/
@[expose]
def memAddBias (s : LWWElementSet T P α) (x : α) : Prop :=
  s.addTs x ≠ ⊥ ∧ s.remTs x ≤ s.addTs x

/-- Remove-biased membership: `remTs x < addTs x` (strictly higher add timestamp required; equal
timestamps favor `remove`). -/
@[expose]
def memRemBias (s : LWWElementSet T P α) (x : α) : Prop :=
  s.remTs x < s.addTs x

instance (s : LWWElementSet T P α) (x : α) : Decidable (s.memAddBias x) :=
  inferInstanceAs (Decidable (s.addTs x ≠ ⊥ ∧ s.remTs x ≤ s.addTs x))

instance (s : LWWElementSet T P α) (x : α) : Decidable (s.memRemBias x) :=
  inferInstanceAs (Decidable (s.remTs x < s.addTs x))

/-- Explicit existential characterization of add-bias membership (`addTs ≥ remTs`). -/
theorem mem_addBias_iff (s : LWWElementSet T P α) (x : α) :
    s.memAddBias x ↔ ∃ ta : LWWStamp T P, s.addTs x = ↑ta ∧ s.remTs x ≤ ↑ta := by
  cases ha : s.addTs x with
  | bot => simp [memAddBias, ha]
  | coe ta => simp [memAddBias, ha]

/-- Explicit existential characterization of remove-bias membership (`addTs > remTs`). -/
theorem mem_remBias_iff (s : LWWElementSet T P α) (x : α) :
    s.memRemBias x ↔ ∃ ta : LWWStamp T P, s.addTs x = ↑ta ∧ s.remTs x < ↑ta := by
  cases ha : s.addTs x with
  | bot => simp [memRemBias, ha]
  | coe ta => simp [memRemBias, ha]

/-- Remove-bias membership is strictly stronger than add-bias membership. -/
theorem memAddBias_of_memRemBias {s : LWWElementSet T P α} {x : α} (h : s.memRemBias x) :
    s.memAddBias x := by
  obtain ⟨ta, ha, hlt⟩ := (s.mem_remBias_iff x).mp h
  exact (s.mem_addBias_iff x).mpr ⟨ta, ha, hlt.le⟩

/-- Concurrent equal-timestamp tie-breaking (add-bias): merging concurrent `add x ts` and
`remove x ts` at the same stamp `ts` (above any prior remove) retains `x` under `memAddBias`. -/
theorem addBias_wins_equal_ts [DecidableEq α] (s : LWWElementSet T P α) (x : α)
    (ts : LWWStamp T P) (hrem : s.remTs x ≤ ↑ts) :
    ((s.add x ts) ⊔ (s.remove x ts)).memAddBias x := by
  refine ⟨?_, ?_⟩
  · simp only [addTs_sup, add, remove, Function.update_self]
    intro hbot
    have hts : (ts : WithBot (LWWStamp T P)) ≤ ⊥ := le_sup_right.trans (le_sup_left.trans_eq hbot)
    exact WithBot.coe_ne_bot (le_bot_iff.mp hts)
  · simp only [addTs_sup, remTs_sup, add, remove, Function.update_self]
    exact sup_le (hrem.trans (le_sup_right.trans le_sup_left))
      (sup_le (hrem.trans (le_sup_right.trans le_sup_left)) (le_sup_right.trans le_sup_left))

/-- Concurrent equal-timestamp tie-breaking (remove-bias): merging concurrent `add x ts` and
`remove x ts` at the same stamp `ts` (above any prior add) excludes `x` under `memRemBias`. -/
theorem remBias_wins_equal_ts [DecidableEq α] (s : LWWElementSet T P α) (x : α)
    (ts : LWWStamp T P) (hadd : s.addTs x ≤ ↑ts) :
    ¬ ((s.add x ts) ⊔ (s.remove x ts)).memRemBias x := by
  simp only [memRemBias, not_lt, addTs_sup, remTs_sup, add, remove, Function.update_self]
  exact sup_le (sup_le (hadd.trans (le_sup_right.trans le_sup_right))
    (le_sup_right.trans le_sup_right)) (hadd.trans (le_sup_right.trans le_sup_right))

/-- State-based `CvRDT` instance for add-biased `LWWElementSet T P α` (guaranteeing `SEC` via
`CvRDT.strong_convergence`). -/
@[expose]
def cvrdtAddBias [DecidableEq α] :
    CvRDT (LWWElementSet T P α) (LWWElementSetOp T P α) (α → Bool) where
  init := empty
  query s x := decide (s.memAddBias x)
  update := applyOp
  update_infl := le_applyOp

/-- State-based `CvRDT` instance for remove-biased `LWWElementSet T P α` (guaranteeing `SEC` via
`CvRDT.strong_convergence`). -/
@[expose]
def cvrdtRemBias [DecidableEq α] :
    CvRDT (LWWElementSet T P α) (LWWElementSetOp T P α) (α → Bool) where
  init := empty
  query s x := decide (s.memRemBias x)
  update := applyOp
  update_infl := le_applyOp

end LWWElementSet

/-! ### `MVRegister`: Multi-Value Register with Causal Version Vector -/

/-- A single versioned entry `(replica, seq, val)` stored inside an `MVRegister`, tagged with its
unique positive causal dot `(replica, seq)`. -/
@[ext]
structure MVEntry (P V : Type*) where
  /-- Originating replica identifier of this write dot. -/
  replica : P
  /-- Positive per-replica sequence number (`1 ≤ seq`) of this write dot. -/
  seq : ℕ
  /-- Value written by this operation. -/
  val : V
  deriving @[expose] DecidableEq

/-- Write operation on an `MVRegister P V`: replica `replica` assigns `val`. -/
@[ext]
structure MVRegisterOp (P V : Type*) where
  /-- Replica performing the write. -/
  replica : P
  /-- New value written to the register. -/
  val : V
  deriving @[expose] DecidableEq

/-- State-based Multi-Value Register (`MV-Register`, [ShapiroPreguicaBaqueroZawirski2011R], §3.2.2,
Specification 10, p. 20; dot-store formulation after [AlmeidaShokerBaquero2018], §7.4, Figure 14):
maintains a finite set of active `(dot, val)` entries alongside a causal version vector `vv : P → ℕ`
such that every active entry has a positive dot covered by `vv` (`0 < e.seq ≤ vv e.replica`). -/
@[ext]
structure MVRegister (P V : Type*) where
  /-- Active concurrently-written `(dot, val)` entries not causally overwritten. -/
  entries : Finset (MVEntry P V)
  /-- Causal context / version vector recording the highest observed sequence number per replica. -/
  vv : P → ℕ
  /-- Every active entry carries a positive dot subsumed by `vv`. -/
  valid : ∀ e ∈ entries, 0 < e.seq ∧ e.seq ≤ vv e.replica

instance {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] :
    DecidableEq (MVRegister P V) :=
  fun a b => decidable_of_iff (a.entries = b.entries ∧ a.vv = b.vv)
    ⟨fun ⟨h1, h2⟩ => MVRegister.ext h1 h2,
     fun h => ⟨congrArg MVRegister.entries h, congrArg MVRegister.vv h⟩⟩

namespace MVRegister

/-- Predicate indicating that version vector `vv` causally covers entry `e`'s dot
(`e.seq ≤ vv e.replica`). -/
@[expose]
def dominated {P V : Type*} (vv : P → ℕ) (e : MVEntry P V) : Prop :=
  e.seq ≤ vv e.replica

instance {P V : Type*} (vv : P → ℕ) (e : MVEntry P V) : Decidable (dominated vv e) :=
  inferInstanceAs (Decidable (e.seq ≤ vv e.replica))

/-- Merge two `MVRegister` states: retain entries present in both or not dominated by the peer's
version vector, and take the pointwise `max` of version vectors. -/
@[expose]
def merge {P V : Type*} [DecidableEq P] [DecidableEq V] (a b : MVRegister P V) :
    MVRegister P V where
  entries :=
    (a.entries ∩ b.entries) ∪
      a.entries.filter (fun e => ¬ dominated b.vv e) ∪
      b.entries.filter (fun e => ¬ dominated a.vv e)
  vv := a.vv ⊔ b.vv
  valid e he := by
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at he
    rcases he with (⟨ha, _⟩ | ⟨ha, _⟩) | ⟨hb, _⟩
    · exact ⟨(a.valid e ha).1, (a.valid e ha).2.trans (le_max_left _ _)⟩
    · exact ⟨(a.valid e ha).1, (a.valid e ha).2.trans (le_max_left _ _)⟩
    · exact ⟨(b.valid e hb).1, (b.valid e hb).2.trans (le_max_right _ _)⟩

/-- Genuine join-semilattice instance on `MVRegister P V`, where `a ≤ b` iff `a.vv ≤ b.vv` and
every entry in `b` whose dot is covered by `a.vv` is still present in `a` (so overwritten dots
never reappear). -/
instance {P V : Type*} [DecidableEq P] [DecidableEq V] : SemilatticeSup (MVRegister P V) where
  le a b := a.vv ≤ b.vv ∧ ∀ e ∈ b.entries, dominated a.vv e → e ∈ a.entries
  sup := merge
  le_refl a := ⟨le_refl a.vv, fun _ he _ => he⟩
  le_trans _ b _ hab hbc :=
    ⟨le_trans hab.1 hbc.1, fun e he hdom =>
      hab.2 e (hbc.2 e he (hdom.trans (hab.1 e.replica))) hdom⟩
  le_antisymm a b hab hba := by
    have hvv : a.vv = b.vv := le_antisymm hab.1 hba.1
    refine MVRegister.ext (Finset.ext fun e => ⟨fun ha => ?_, fun hb => ?_⟩) hvv
    · exact hba.2 e ha (hvv ▸ (a.valid e ha).2)
    · exact hab.2 e hb (hvv.symm ▸ (b.valid e hb).2)
  le_sup_left a b := by
    refine ⟨le_sup_left, fun e he hdom => ?_⟩
    simp only [merge, Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at he
    rcases he with (⟨ha, _⟩ | ⟨ha, _⟩) | ⟨_, hnd⟩
    · exact ha
    · exact ha
    · exact absurd hdom hnd
  le_sup_right a b := by
    refine ⟨le_sup_right, fun e he hdom => ?_⟩
    simp only [merge, Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at he
    rcases he with (⟨_, hb⟩ | ⟨_, hnd⟩) | ⟨hb, _⟩
    · exact hb
    · exact absurd hdom hnd
    · exact hb
  sup_le a b c hac hbc := by
    refine ⟨sup_le hac.1 hbc.1, fun e he hdom => ?_⟩
    simp only [merge, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
    have hdom' : dominated a.vv e ∨ dominated b.vv e := le_max_iff.mp hdom
    by_cases ha : dominated a.vv e
    · by_cases hb : dominated b.vv e
      · exact Or.inl (Or.inl ⟨hac.2 e he ha, hbc.2 e he hb⟩)
      · exact Or.inl (Or.inr ⟨hac.2 e he ha, hb⟩)
    · have hb : dominated b.vv e := hdom'.resolve_left ha
      exact Or.inr ⟨hbc.2 e he hb, ha⟩

instance {P V : Type*} [DecidableEq P] [DecidableEq V] : OrderBot (MVRegister P V) where
  bot := ⟨∅, 0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  bot_le b := ⟨fun _ => Nat.zero_le _, fun e he hdom => by
    have hpos := (b.valid e he).1
    have hle : e.seq ≤ 0 := hdom
    omega⟩

variable {P V : Type*} [DecidableEq P] [DecidableEq V]

/-- Initial empty `MVRegister`. -/
@[expose]
def empty : MVRegister P V := ⊥

/-- Query all concurrently-active values stored in the `MVRegister`. -/
@[expose]
def values (r : MVRegister P V) : Finset V :=
  r.entries.image MVEntry.val

/-- Assign `v` at replica `p`: advances `vv p` to `r.vv p + 1` and replaces all causally observed
entries with the single fresh entry `⟨p, r.vv p + 1, v⟩`. -/
@[expose]
def assign (p : P) (v : V) (r : MVRegister P V) : MVRegister P V where
  entries := {⟨p, r.vv p + 1, v⟩}
  vv := Function.update r.vv p (r.vv p + 1)
  valid e he := by
    obtain rfl := Finset.mem_singleton.mp he
    simp only [Function.update_self]
    exact ⟨Nat.succ_pos _, le_rfl⟩

@[simp, scoped grind =]
theorem values_empty : (empty : MVRegister P V).values = ∅ := rfl

@[simp, scoped grind =]
theorem values_assign (p : P) (v : V) (r : MVRegister P V) :
    (r.assign p v).values = {v} := by
  simp [values, assign]

/-- Inflationarity of `MVRegister.assign`: every local write advances the register in the
semilattice order (`r ≤ r.assign p v`). -/
theorem le_assign (p : P) (v : V) (r : MVRegister P V) : r ≤ r.assign p v := by
  refine ⟨fun q => ?_, fun e he hdom => ?_⟩
  · rcases eq_or_ne q p with rfl | hqp
    · simp only [assign, Function.update_self]
      exact Nat.le_succ _
    · simp only [assign, Function.update_of_ne hqp]
      exact le_rfl
  · obtain rfl := Finset.mem_singleton.mp he
    have hle : r.vv p + 1 ≤ r.vv p := hdom
    omega

/-- State-based `CvRDT` instance for `MVRegister P V` (guaranteeing `SEC` via
`CvRDT.strong_convergence`). -/
@[expose]
def cvrdt : CvRDT (MVRegister P V) (MVRegisterOp P V) (Finset V) where
  init := empty
  query := values
  update op r := r.assign op.replica op.val
  update_infl op r := r.le_assign op.replica op.val

end MVRegister

/-- Concurrent write preservation in `MVRegister` ([ShapiroPreguicaBaqueroZawirski2011R], §3.2.2,
Figure 9): two concurrent writes `v₁` and `v₂` issued by distinct replicas `p₁ ≠ p₂` from any
shared causal state `r₀` are both retained upon merge (`values = {v₁, v₂}`). -/
theorem mvRegister_preserves_concurrent_writes {P V : Type*} [DecidableEq P] [DecidableEq V]
    (r₀ : MVRegister P V) {p₁ p₂ : P} (hne : p₁ ≠ p₂) (v₁ v₂ : V) :
    ((r₀.assign p₁ v₁) ⊔ (r₀.assign p₂ v₂)).values = {v₁, v₂} := by
  have hnd₁ : ¬ MVRegister.dominated (r₀.assign p₂ v₂).vv ⟨p₁, r₀.vv p₁ + 1, v₁⟩ := by
    simp only [MVRegister.dominated, MVRegister.assign, Function.update_of_ne hne]
    omega
  have hnd₂ : ¬ MVRegister.dominated (r₀.assign p₁ v₁).vv ⟨p₂, r₀.vv p₂ + 1, v₂⟩ := by
    simp only [MVRegister.dominated, MVRegister.assign, Function.update_of_ne hne.symm]
    omega
  have hent : ((r₀.assign p₁ v₁) ⊔ (r₀.assign p₂ v₂)).entries =
      {⟨p₁, r₀.vv p₁ + 1, v₁⟩, ⟨p₂, r₀.vv p₂ + 1, v₂⟩} := by
    ext e
    change e ∈ (MVRegister.merge (r₀.assign p₁ v₁) (r₀.assign p₂ v₂)).entries ↔ _
    rw [MVRegister.merge]
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
    simp only [MVRegister.assign, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h2, _⟩)
      · exact Or.inl h1
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (rfl | rfl)
      · exact Or.inl (Or.inr ⟨rfl, hnd₁⟩)
      · exact Or.inr ⟨rfl, hnd₂⟩
  simp [MVRegister.values, hent]

/-- Causal ancestor overwrite in `MVRegister` ([ShapiroPreguicaBaqueroZawirski2011R], §3.2.2,
Figure 9): if `r₁ = r₀.assign p₁ v₁` and a causally later state `r ≥ r₁` performs a new write
`r' = r.assign p₂ v₂`, then `r'` holds solely `{v₂}` and even merging `r'` with the stale ancestor
`r₁` keeps `{v₂}` without resurrecting `v₁`. -/
theorem mvRegister_overwrites_causal_ancestor {P V : Type*} [DecidableEq P] [DecidableEq V]
    {r₀ r : MVRegister P V} {p₁ : P} {v₁ : V} (hcausal : r₀.assign p₁ v₁ ≤ r)
    (p₂ : P) (v₂ : V) :
    (r.assign p₂ v₂).values = {v₂} ∧ ((r.assign p₂ v₂) ⊔ (r₀.assign p₁ v₁)).values = {v₂} := by
  have hle : r₀.assign p₁ v₁ ≤ r.assign p₂ v₂ := hcausal.trans (r.le_assign p₂ v₂)
  rw [sup_eq_left.mpr hle]
  exact ⟨MVRegister.values_assign p₂ v₂ r, MVRegister.values_assign p₂ v₂ r⟩

end Cslib.Distributed.CRDT
