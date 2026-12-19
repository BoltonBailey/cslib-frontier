/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.WLOG

/-!
# Replicated State Machine Specification and Safety Spine

Foundational specification of State Machine Replication (SMR) ([Lamport1978]; [CastroLiskov1999],
§3) shared by multi-slot consensus protocols (such as Multi-Paxos, Tendermint, and HotStuff).
This module contains original unifying library infrastructure; concrete consensus protocols
implementing these predicates live in protocol modules importing this spine.

## Main definitions

* `Cslib.Distributed.Consensus.SMRSpec`: deterministic state machine `(init, step)` mapping
  `(state, cmd)` to `(nextState, output)`.
* `Cslib.Distributed.Consensus.SMRSpec.execLogFrom`,
  `Cslib.Distributed.Consensus.SMRSpec.execLog`,
  `Cslib.Distributed.Consensus.SMRSpec.execOutputsFrom`,
  `Cslib.Distributed.Consensus.SMRSpec.execOutputs`: deterministic log execution returning final
  state and output trajectory.
* `Cslib.Distributed.Consensus.LogPrefixCompat`: pairwise prefix compatibility
  `l₁ <+: l₂ ∨ l₂ <+: l₁`.
* `Cslib.Distributed.Consensus.SMRLogAgreement`,
  `Cslib.Distributed.Consensus.SMRSlotAgreement`,
  `Cslib.Distributed.Consensus.SMRLogMonotone`,
  `Cslib.Distributed.Consensus.SMRValidity`,
  `Cslib.Distributed.Consensus.SMRLiveness`: SMR safety and liveness properties over an arbitrary
  time index `Time` and fault set `F`.
* `Cslib.Distributed.Consensus.CommittedLogOfSlots`,
  `Cslib.Distributed.Consensus.contiguousPrefix`,
  `Cslib.Distributed.Consensus.slotDecision`: bridges between per-slot consensus decisions and
  contiguous committed command logs.

## Main results

* `Cslib.Distributed.Consensus.logPrefixCompat_iff_getElem`,
  `Cslib.Distributed.Consensus.smrLogAgreement_iff_slotAgreement`: equivalence between pairwise
  prefix-compatible committed logs and per-slot agreement at all commonly committed indices.
* `Cslib.Distributed.Consensus.stateMachineSafety_of_logPrefixCompat`,
  `Cslib.Distributed.Consensus.smr_stateMachineSafety`: prefix-compatible committed logs yield
  identical state trajectories and output lists at every shared prefix index.
* `Cslib.Distributed.Consensus.smrLogAgreement_of_singleSlotConsensus`,
  `Cslib.Distributed.Consensus.smrValidity_of_singleSlotConsensus`: lift single-slot consensus
  agreement and validity separately to multi-slot `SMRLogAgreement` and `SMRValidity` (composing
  directly with `smr_stateMachineSafety`).
* `Cslib.Distributed.Consensus.slotDecision_agreement_of_smrLogAgreement`,
  `Cslib.Distributed.Consensus.slotDecision_validity_of_smrValidity`: extracts single-slot
  agreement and validity at every slot from an SMR log.

## References

* [L. Lamport, *Time, Clocks, and the Ordering of Events in a Distributed System*][Lamport1978]
* [M. Castro, B. Liskov, *Practical Byzantine Fault Tolerance*][CastroLiskov1999]
-/

public section

namespace Cslib.Distributed.Consensus

/-! ### Deterministic state-machine specification and log execution -/

/-- Deterministic state machine specification for State Machine Replication: an initial state
`init` and a deterministic transition `step` mapping `(state, cmd)` to `(nextState, output)`. -/
structure SMRSpec (State Cmd Output : Type*) where
  /-- Initial replica state before any command has been executed. -/
  init : State
  /-- Deterministic transition yielding the next state and client output for a command. -/
  step : State → Cmd → State × Output

section SMRSpecExec

variable {State Cmd Output : Type*}

/-- Execute a command log starting from state `s`, returning the resulting state. -/
@[expose] def SMRSpec.execLogFrom (spec : SMRSpec State Cmd Output) (s : State) :
    List Cmd → State
  | [] => s
  | c :: cs => SMRSpec.execLogFrom spec (spec.step s c).1 cs

/-- Execute a command log starting from `spec.init`, returning the resulting state. -/
@[expose] def SMRSpec.execLog (spec : SMRSpec State Cmd Output) (log : List Cmd) : State :=
  spec.execLogFrom spec.init log

/-- Execute a command log starting from state `s`, returning the client outputs in log order. -/
@[expose] def SMRSpec.execOutputsFrom (spec : SMRSpec State Cmd Output) (s : State) :
    List Cmd → List Output
  | [] => []
  | c :: cs =>
    let res := spec.step s c
    res.2 :: SMRSpec.execOutputsFrom spec res.1 cs

/-- Execute a command log starting from `spec.init`, returning the client outputs in log order. -/
@[expose] def SMRSpec.execOutputs (spec : SMRSpec State Cmd Output) (log : List Cmd) :
    List Output :=
  spec.execOutputsFrom spec.init log

variable (spec : SMRSpec State Cmd Output)

/-- Executing the empty log from state `s` leaves `s` unchanged. -/
@[simp, scoped grind =]
theorem SMRSpec.execLogFrom_nil (s : State) : spec.execLogFrom s [] = s := rfl

/-- Executing `c :: cs` from state `s` steps once with `c` and then executes `cs`. -/
@[simp, scoped grind =]
theorem SMRSpec.execLogFrom_cons (s : State) (c : Cmd) (cs : List Cmd) :
    spec.execLogFrom s (c :: cs) = spec.execLogFrom (spec.step s c).1 cs := rfl

/-- Executing an appended log `l₁ ++ l₂` from `s` executes `l₁` then continues with `l₂`. -/
@[simp, scoped grind =]
theorem SMRSpec.execLogFrom_append (s : State) (l₁ l₂ : List Cmd) :
    spec.execLogFrom s (l₁ ++ l₂) = spec.execLogFrom (spec.execLogFrom s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons c cs ih => exact ih (spec.step s c).1

/-- Executing the empty log from `spec.init` yields `spec.init`. -/
@[simp, scoped grind =]
theorem SMRSpec.execLog_nil : spec.execLog [] = spec.init := rfl

/-- Executing an appended log `l₁ ++ l₂` from `spec.init` executes `l₁` then `l₂`. -/
@[simp, scoped grind =]
theorem SMRSpec.execLog_append (l₁ l₂ : List Cmd) :
    spec.execLog (l₁ ++ l₂) = spec.execLogFrom (spec.execLog l₁) l₂ :=
  spec.execLogFrom_append spec.init l₁ l₂

/-- Executing the empty log from `s` emits no outputs. -/
@[simp, scoped grind =]
theorem SMRSpec.execOutputsFrom_nil (s : State) : spec.execOutputsFrom s [] = [] := rfl

/-- Executing `c :: cs` from `s` emits `(spec.step s c).2` followed by outputs for `cs`. -/
@[simp, scoped grind =]
theorem SMRSpec.execOutputsFrom_cons (s : State) (c : Cmd) (cs : List Cmd) :
    spec.execOutputsFrom s (c :: cs) =
      (spec.step s c).2 :: spec.execOutputsFrom (spec.step s c).1 cs := rfl

/-- Outputs of `l₁ ++ l₂` from `s` concatenate outputs of `l₁` and outputs of `l₂` from the
intermediate state. -/
@[simp, scoped grind =]
theorem SMRSpec.execOutputsFrom_append (s : State) (l₁ l₂ : List Cmd) :
    spec.execOutputsFrom s (l₁ ++ l₂) =
      spec.execOutputsFrom s l₁ ++ spec.execOutputsFrom (spec.execLogFrom s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, SMRSpec.execOutputsFrom_cons, SMRSpec.execLogFrom_cons, ih]

/-- `execOutputsFrom` produces one output per command in the log. -/
@[simp, scoped grind =]
theorem SMRSpec.execOutputsFrom_length (s : State) (log : List Cmd) :
    (spec.execOutputsFrom s log).length = log.length := by
  induction log generalizing s with
  | nil => rfl
  | cons c cs ih => simp only [SMRSpec.execOutputsFrom_cons, List.length_cons, ih]

/-- Executing the empty log from `spec.init` emits no outputs. -/
@[simp, scoped grind =]
theorem SMRSpec.execOutputs_nil : spec.execOutputs [] = [] := rfl

/-- Outputs of `l₁ ++ l₂` from `spec.init` concatenate outputs of `l₁` and `l₂`. -/
@[simp, scoped grind =]
theorem SMRSpec.execOutputs_append (l₁ l₂ : List Cmd) :
    spec.execOutputs (l₁ ++ l₂) =
      spec.execOutputs l₁ ++ spec.execOutputsFrom (spec.execLog l₁) l₂ :=
  spec.execOutputsFrom_append spec.init l₁ l₂

/-- `execOutputs` produces one output per command in the log. -/
@[simp, scoped grind =]
theorem SMRSpec.execOutputs_length (log : List Cmd) :
    (spec.execOutputs log).length = log.length :=
  spec.execOutputsFrom_length spec.init log

/-- Taking the first `k` outputs commutes with taking the first `k` commands of the log. -/
@[simp, scoped grind =]
theorem SMRSpec.execOutputsFrom_take (s : State) (log : List Cmd) (k : ℕ) :
    (spec.execOutputsFrom s log).take k = spec.execOutputsFrom s (log.take k) := by
  induction log generalizing s k with
  | nil => simp only [SMRSpec.execOutputsFrom_nil, List.take_nil]
  | cons c cs ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [SMRSpec.execOutputsFrom_cons, List.take_succ_cons, ih]

/-- Taking the first `k` outputs from `spec.init` equals executing the `k`-prefix of the log. -/
@[simp, scoped grind =]
theorem SMRSpec.execOutputs_take (log : List Cmd) (k : ℕ) :
    (spec.execOutputs log).take k = spec.execOutputs (log.take k) :=
  spec.execOutputsFrom_take spec.init log k

/-- Indexing into `execOutputsFrom` yields the output produced at step `i` from the `i`-prefix
state. -/
@[scoped grind =]
theorem SMRSpec.execOutputsFrom_getElem (s : State) (log : List Cmd) (i : ℕ)
    (hi : i < (spec.execOutputsFrom s log).length) :
    (spec.execOutputsFrom s log)[i] =
      (spec.step (spec.execLogFrom s (log.take i))
        (log[i]'(spec.execOutputsFrom_length s log ▸ hi))).2 := by
  induction log generalizing s i with
  | nil => simp only [SMRSpec.execOutputsFrom_nil, List.length_nil, Nat.not_lt_zero] at hi
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < (spec.execOutputsFrom (spec.step s c).1 cs).length := by
        simpa only [SMRSpec.execOutputsFrom_cons, List.length_cons,
          Nat.add_lt_add_iff_right] using hi
      simpa only [SMRSpec.execOutputsFrom_cons, List.getElem_cons_succ, List.take_succ_cons,
        SMRSpec.execLogFrom_cons] using ih (spec.step s c).1 i hi'

/-- Indexing into `execOutputs` yields the output produced at step `i` from `execLog (log.take i)`.
-/
@[scoped grind =]
theorem SMRSpec.execOutputs_getElem (log : List Cmd) (i : ℕ)
    (hi : i < (spec.execOutputs log).length) :
    (spec.execOutputs log)[i] =
      (spec.step (spec.execLog (log.take i)) (log[i]'(spec.execOutputs_length log ▸ hi))).2 :=
  spec.execOutputsFrom_getElem spec.init log i hi

end SMRSpecExec

/-! ### Prefix compatibility and SMR correctness predicates -/

/-- Two command logs are prefix-compatible when one is a prefix of the other. -/
@[expose] def LogPrefixCompat {Cmd : Type*} (l₁ l₂ : List Cmd) : Prop :=
  l₁ <+: l₂ ∨ l₂ <+: l₁

/-- Every log is prefix-compatible with itself. -/
@[simp]
theorem logPrefixCompat_refl {Cmd : Type*} (l : List Cmd) : LogPrefixCompat l l :=
  Or.inl List.prefix_rfl

/-- Prefix compatibility is symmetric. -/
theorem LogPrefixCompat.symm {Cmd : Type*} {l₁ l₂ : List Cmd} (h : LogPrefixCompat l₁ l₂) :
    LogPrefixCompat l₂ l₁ :=
  Or.symm h

/-- The empty log is prefix-compatible with every log on the left. -/
@[simp]
theorem logPrefixCompat_nil_left {Cmd : Type*} (l : List Cmd) : LogPrefixCompat [] l :=
  Or.inl (List.nil_prefix)

/-- The empty log is prefix-compatible with every log on the right. -/
@[simp]
theorem logPrefixCompat_nil_right {Cmd : Type*} (l : List Cmd) : LogPrefixCompat l [] :=
  Or.inr (List.nil_prefix)

/-- If `l₁` and `l₂` are prefix-compatible and `l₁.length ≤ l₂.length`, then `l₁ <+: l₂`. -/
theorem LogPrefixCompat.prefix_of_length_le {Cmd : Type*} {l₁ l₂ : List Cmd}
    (h : LogPrefixCompat l₁ l₂) (hlen : l₁.length ≤ l₂.length) : l₁ <+: l₂ :=
  h.elim id fun h₂₁ =>
    h₂₁.eq_of_length (Nat.le_antisymm h₂₁.length_le hlen) ▸ List.prefix_rfl

/-- If `l₁` and `l₂` are prefix-compatible and `l₁.length ≤ l₂.length`, then
`l₂.take l₁.length = l₁`. -/
@[scoped grind =]
theorem LogPrefixCompat.take_eq_of_length_le {Cmd : Type*} {l₁ l₂ : List Cmd}
    (h : LogPrefixCompat l₁ l₂) (hlen : l₁.length ≤ l₂.length) :
    l₂.take l₁.length = l₁ := by
  obtain ⟨t, rfl⟩ := h.prefix_of_length_le hlen
  simp only [List.take_left]

/-- Two logs are prefix-compatible if and only if they agree at every commonly committed index. -/
theorem logPrefixCompat_iff_getElem {Cmd : Type*} {l₁ l₂ : List Cmd} :
    LogPrefixCompat l₁ l₂ ↔
      ∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i] = l₂[i] := by
  constructor
  · intro h i h₁ h₂
    rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · simp only [List.getElem_append_left h₁]
    · simp only [List.getElem_append_left h₂]
  · intro h
    wlog hle : l₁.length ≤ l₂.length generalizing l₁ l₂
    · exact (this (fun i h₂ h₁ => (h i h₁ h₂).symm) (Nat.le_of_not_le hle)).symm
    refine Or.inl ⟨l₂.drop l₁.length, ?_⟩
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_append, List.length_drop]
      omega
    · intro i hi₁ hi₂
      by_cases hlt : i < l₁.length
      · rw [List.getElem_append_left hlt]
        exact h i hlt hi₂
      · rw [List.getElem_append_right (Nat.not_lt.mp hlt), List.getElem_drop]
        congr 1
        omega

/-- **SMR log agreement:** at any times `t₁, t₂`, the committed logs of any two honest replicas
`p₁, p₂ ∉ F` are prefix-compatible. -/
@[expose] def SMRLogAgreement {P Time Cmd : Type*}
    (F : Finset P) (log : Time → P → List Cmd) : Prop :=
  ∀ t₁ t₂, ∀ p₁ ∉ F, ∀ p₂ ∉ F, LogPrefixCompat (log t₁ p₁) (log t₂ p₂)

/-- **SMR slot agreement:** at any times `t₁, t₂`, any two honest replicas `p₁, p₂ ∉ F` agree on
the command at every commonly committed slot index `i`. -/
@[expose] def SMRSlotAgreement {P Time Cmd : Type*}
    (F : Finset P) (log : Time → P → List Cmd) : Prop :=
  ∀ t₁ t₂, ∀ p₁ ∉ F, ∀ p₂ ∉ F, ∀ (i : ℕ)
    (h₁ : i < (log t₁ p₁).length) (h₂ : i < (log t₂ p₂).length),
    (log t₁ p₁)[i] = (log t₂ p₂)[i]

/-- **SMR log monotonicity:** over an ordered time domain, every honest replica's committed log is
append-only. -/
@[expose] def SMRLogMonotone {P Time Cmd : Type*} [Preorder Time]
    (F : Finset P) (log : Time → P → List Cmd) : Prop :=
  ∀ t₁ t₂, t₁ ≤ t₂ → ∀ p ∉ F, log t₁ p <+: log t₂ p

/-- **SMR validity:** every command committed by an honest replica belongs to the set `proposed` of
client-proposed commands. -/
@[expose] def SMRValidity {P Time Cmd : Type*}
    (F : Finset P) (proposed : Set Cmd) (log : Time → P → List Cmd) : Prop :=
  ∀ t, ∀ p ∉ F, ∀ c ∈ log t p, c ∈ proposed

/-- **SMR liveness:** every client-proposed command `c ∈ proposed` is eventually committed in every
honest replica's log. -/
@[expose] def SMRLiveness {P Time Cmd : Type*}
    (F : Finset P) (proposed : Set Cmd) (log : Time → P → List Cmd) : Prop :=
  ∀ c ∈ proposed, ∀ p ∉ F, ∃ t, c ∈ log t p

/-! ### Equivalence and state-machine safety -/

/-- **Log agreement ↔ slot agreement (`smrLogAgreement_iff_slotAgreement`):** pairwise prefix
compatibility across all honest replicas and times is equivalent to identical command entries at
every commonly committed index. -/
theorem smrLogAgreement_iff_slotAgreement {P Time Cmd : Type*}
    {F : Finset P} {log : Time → P → List Cmd} :
    SMRLogAgreement F log ↔ SMRSlotAgreement F log := by
  constructor
  · intro h t₁ t₂ p₁ hp₁ p₂ hp₂ i h₁ h₂
    exact logPrefixCompat_iff_getElem.mp (h t₁ t₂ p₁ hp₁ p₂ hp₂) i h₁ h₂
  · intro h t₁ t₂ p₁ hp₁ p₂ hp₂
    exact logPrefixCompat_iff_getElem.mpr (h t₁ t₂ p₁ hp₁ p₂ hp₂)

/-- **State machine safety from prefix-compatible logs (`stateMachineSafety_of_logPrefixCompat`):**
if `LogPrefixCompat l₁ l₂` and `l₁.length ≤ l₂.length`, then `l₁` and `l₂.take l₁.length` produce
identical states and identical client output trajectories under any `SMRSpec`. -/
theorem stateMachineSafety_of_logPrefixCompat {State Cmd Output : Type*}
    (spec : SMRSpec State Cmd Output) {l₁ l₂ : List Cmd}
    (hcompat : LogPrefixCompat l₁ l₂) (hlen : l₁.length ≤ l₂.length) :
    spec.execLog l₁ = spec.execLog (l₂.take l₁.length) ∧
      spec.execOutputs l₁ = spec.execOutputs (l₂.take l₁.length) := by
  have htake := hcompat.take_eq_of_length_le hlen
  exact ⟨congrArg spec.execLog htake.symm, congrArg spec.execOutputs htake.symm⟩

/-- Prefix-compatible logs agree on state and output trajectories at every shared prefix length
`k ≤ min l₁.length l₂.length`. -/
theorem stateMachineSafety_prefix_eq {State Cmd Output : Type*}
    (spec : SMRSpec State Cmd Output) {l₁ l₂ : List Cmd}
    (hcompat : LogPrefixCompat l₁ l₂) {k : ℕ} (hk₁ : k ≤ l₁.length) (hk₂ : k ≤ l₂.length) :
    spec.execLog (l₁.take k) = spec.execLog (l₂.take k) ∧
      spec.execOutputs (l₁.take k) = spec.execOutputs (l₂.take k) := by
  have htake : l₁.take k = l₂.take k := by
    rcases le_total l₁.length l₂.length with hle | hle
    · rw [← hcompat.take_eq_of_length_le hle, List.take_take, Nat.min_eq_left hk₁]
    · rw [← hcompat.symm.take_eq_of_length_le hle, List.take_take, Nat.min_eq_left hk₂]
  exact ⟨congrArg spec.execLog htake, congrArg spec.execOutputs htake⟩

/-- **SMR state-machine safety (`smr_stateMachineSafety`):** under `SMRLogAgreement`, any two
honest replicas with `(log t₁ p₁).length ≤ (log t₂ p₂).length` execute identical state transitions
and emit identical output prefixes for all slots in `log t₁ p₁`. -/
theorem smr_stateMachineSafety {P Time State Cmd Output : Type*}
    (spec : SMRSpec State Cmd Output) {F : Finset P} {log : Time → P → List Cmd}
    (hag : SMRLogAgreement F log) {t₁ t₂ : Time} {p₁ p₂ : P}
    (hp₁ : p₁ ∉ F) (hp₂ : p₂ ∉ F) (hlen : (log t₁ p₁).length ≤ (log t₂ p₂).length) :
    spec.execLog (log t₁ p₁) = spec.execLog ((log t₂ p₂).take (log t₁ p₁).length) ∧
      spec.execOutputs (log t₁ p₁) = spec.execOutputs ((log t₂ p₂).take (log t₁ p₁).length) :=
  stateMachineSafety_of_logPrefixCompat spec (hag t₁ t₂ p₁ hp₁ p₂ hp₂) hlen

/-! ### Single-slot consensus ↔ multi-slot SMR bridge -/

/-- `log` faithfully materializes per-slot decisions `decided`: every slot `i < (log t p).length`
decided `(log t p)[i]`. -/
@[expose] def CommittedLogOfSlots {P Time Cmd : Type*}
    (decided : Time → P → ℕ → Option Cmd) (log : Time → P → List Cmd) : Prop :=
  ∀ t p (i : ℕ) (hi : i < (log t p).length), decided t p i = some (log t p)[i]

/-- Materializes the contiguous decided prefix of length `k` from a per-slot decision map
`decided : ℕ → Option Cmd`, returning `none` if any slot `i < k` is undecided. -/
@[expose] def contiguousPrefix {Cmd : Type*} (decided : ℕ → Option Cmd) : ℕ → Option (List Cmd)
  | 0 => some []
  | k + 1 =>
    match contiguousPrefix decided k, decided k with
    | some l, some c => some (l ++ [c])
    | _, _ => none

/-- Zero-length contiguous prefix is always `some []`. -/
@[simp, scoped grind =]
theorem contiguousPrefix_zero {Cmd : Type*} (decided : ℕ → Option Cmd) :
    contiguousPrefix decided 0 = some [] := rfl

/-- Any materialized `k`-prefix has length `k` and matches `decided` at every slot `i < k`. -/
theorem contiguousPrefix_spec {Cmd : Type*} {decided : ℕ → Option Cmd} {k : ℕ} {l : List Cmd}
    (h : contiguousPrefix decided k = some l) :
    l.length = k ∧ ∀ (i : ℕ) (hi : i < l.length), decided i = some l[i] := by
  induction k generalizing l with
  | zero =>
    cases h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    simp only [contiguousPrefix] at h
    cases hprev : contiguousPrefix decided k with
    | none => simp only [hprev, reduceCtorEq] at h
    | some l₀ =>
      cases hck : decided k with
      | none => simp only [hprev, hck, reduceCtorEq] at h
      | some c =>
        simp only [hprev, hck, Option.some.injEq] at h
        subst h
        obtain ⟨hlen₀, hget₀⟩ := ih hprev
        refine ⟨by simp only [List.length_append, List.length_singleton, hlen₀], fun i hi => ?_⟩
        by_cases hlt : i < l₀.length
        · rw [List.getElem_append_left hlt]
          exact hget₀ i hlt
        · have hik : i = k := by
            simp only [List.length_append, List.length_singleton] at hi
            omega
          subst hik
          simp only [List.getElem_append_right (Nat.not_lt.mp hlt), hlen₀, Nat.sub_self,
            List.getElem_singleton, hck]

/-- `contiguousPrefix decided k` succeeds if and only if every slot `i < k` is decided. -/
theorem isSome_contiguousPrefix_iff {Cmd : Type*} {decided : ℕ → Option Cmd} {k : ℕ} :
    (contiguousPrefix decided k).isSome = true ↔ ∀ i < k, (decided i).isSome = true := by
  induction k with
  | zero => simp [contiguousPrefix]
  | succ k ih =>
    constructor
    · intro h i hi
      simp only [contiguousPrefix] at h
      cases hprev : contiguousPrefix decided k with
      | none => simp only [hprev, Option.isSome_none, Bool.false_eq_true] at h
      | some l₀ =>
        cases hck : decided k with
        | none => simp only [hprev, hck, Option.isSome_none, Bool.false_eq_true] at h
        | some c =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact ih.mp (hprev ▸ rfl) i hlt
          · exact hck ▸ rfl
    · intro h
      obtain ⟨l₀, hl₀⟩ := Option.isSome_iff_exists.mp
        (ih.mpr fun i hi => h i (Nat.lt_succ_of_lt hi))
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h k (Nat.lt_succ_self k))
      simp only [contiguousPrefix, hl₀, hc, Option.isSome_some]

/-- **Single-slot consensus → multi-slot SMR log agreement
(`smrLogAgreement_of_singleSlotConsensus`):** if per-slot consensus achieves agreement across all
slots and `log` materializes decided slots, then `log` satisfies `SMRLogAgreement` (and hence
state-machine safety via `smr_stateMachineSafety`). -/
theorem smrLogAgreement_of_singleSlotConsensus {P Time Cmd : Type*}
    {F : Finset P} {decided : Time → P → ℕ → Option Cmd} {log : Time → P → List Cmd}
    (hmat : CommittedLogOfSlots decided log)
    (hag : ∀ s t₁ t₂, ∀ p₁ ∉ F, ∀ p₂ ∉ F, ∀ c₁ c₂,
      decided t₁ p₁ s = some c₁ → decided t₂ p₂ s = some c₂ → c₁ = c₂) :
    SMRLogAgreement F log := by
  rw [smrLogAgreement_iff_slotAgreement]
  intro t₁ t₂ p₁ hp₁ p₂ hp₂ i h₁ h₂
  exact hag i t₁ t₂ p₁ hp₁ p₂ hp₂ _ _ (hmat t₁ p₁ i h₁) (hmat t₂ p₂ i h₂)

/-- **Single-slot consensus → multi-slot SMR validity (`smrValidity_of_singleSlotConsensus`):** if
every per-slot decision belongs to `proposed` and `log` materializes decided slots, then `log`
satisfies `SMRValidity`. -/
theorem smrValidity_of_singleSlotConsensus {P Time Cmd : Type*}
    {F : Finset P} {proposed : Set Cmd}
    {decided : Time → P → ℕ → Option Cmd} {log : Time → P → List Cmd}
    (hmat : CommittedLogOfSlots decided log)
    (hval : ∀ s t, ∀ p ∉ F, ∀ c, decided t p s = some c → c ∈ proposed) :
    SMRValidity F proposed log := by
  intro t p hp c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  exact hval i t p hp _ (hmat t p i hi)

/-- Extract the optional command committed at slot `s` from a replica's committed log. -/
@[expose] def slotDecision {P Time Cmd : Type*}
    (log : Time → P → List Cmd) (t : Time) (p : P) (s : ℕ) : Option Cmd :=
  (log t p)[s]?

/-- `slotDecision` returns `some c` iff `s` is in bounds and equals `c`. -/
@[simp, scoped grind =]
theorem slotDecision_eq_some_iff {P Time Cmd : Type*}
    {log : Time → P → List Cmd} {t : Time} {p : P} {s : ℕ} {c : Cmd} :
    slotDecision log t p s = some c ↔ ∃ h : s < (log t p).length, (log t p)[s] = c :=
  List.getElem?_eq_some_iff

/-- **SMR → single-slot agreement extraction:** `SMRLogAgreement` yields single-slot consensus
agreement for `slotDecision log` at every slot `s`. -/
theorem slotDecision_agreement_of_smrLogAgreement {P Time Cmd : Type*}
    {F : Finset P} {log : Time → P → List Cmd} (hag : SMRLogAgreement F log)
    {s : ℕ} {t₁ t₂ : Time} {p₁ p₂ : P} (hp₁ : p₁ ∉ F) (hp₂ : p₂ ∉ F) {c₁ c₂ : Cmd}
    (h₁ : slotDecision log t₁ p₁ s = some c₁) (h₂ : slotDecision log t₂ p₂ s = some c₂) :
    c₁ = c₂ := by
  obtain ⟨hi₁, rfl⟩ := slotDecision_eq_some_iff.mp h₁
  obtain ⟨hi₂, rfl⟩ := slotDecision_eq_some_iff.mp h₂
  exact (smrLogAgreement_iff_slotAgreement.mp hag) t₁ t₂ p₁ hp₁ p₂ hp₂ s hi₁ hi₂

/-- **SMR → single-slot validity extraction:** `SMRValidity` yields single-slot consensus validity
for `slotDecision log` at every slot `s`. -/
theorem slotDecision_validity_of_smrValidity {P Time Cmd : Type*}
    {F : Finset P} {proposed : Set Cmd} {log : Time → P → List Cmd}
    (hval : SMRValidity F proposed log) {s : ℕ} {t : Time} {p : P} (hp : p ∉ F) {c : Cmd}
    (h : slotDecision log t p s = some c) : c ∈ proposed := by
  obtain ⟨hi, rfl⟩ := slotDecision_eq_some_iff.mp h
  exact hval t p hp _ (List.getElem_mem hi)

/-- **SMR → single-slot irrevocability:** `SMRLogMonotone` guarantees that slot decisions are
write-once across time. -/
theorem slotDecision_irrevocable_of_smrLogMonotone {P Time Cmd : Type*} [Preorder Time]
    {F : Finset P} {log : Time → P → List Cmd} (hmono : SMRLogMonotone F log)
    {t₁ t₂ : Time} (ht : t₁ ≤ t₂) {p : P} (hp : p ∉ F) {s : ℕ} {c : Cmd}
    (h : slotDecision log t₁ p s = some c) : slotDecision log t₂ p s = some c := by
  obtain ⟨hi, rfl⟩ := slotDecision_eq_some_iff.mp h
  obtain ⟨rest, hrest⟩ := hmono t₁ t₂ ht p hp
  rw [slotDecision_eq_some_iff]
  refine ⟨?_, ?_⟩
  · rw [← hrest, List.length_append]
    omega
  · simp only [← hrest, List.getElem_append_left hi]

end Cslib.Distributed.Consensus
