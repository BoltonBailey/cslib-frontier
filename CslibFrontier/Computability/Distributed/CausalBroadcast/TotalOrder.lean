/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.CausalBroadcast.Causal
public import CslibFrontier.Computability.Distributed.CausalBroadcast.TotalOrder.FLPReduction
public import CslibFrontier.Computability.Distributed.CausalBroadcast.TotalOrder.Sequencer
public import CslibFrontier.Foundations.Data.List.Sort

/-!
# One-Shot and Slot-Trace Total-Order Broadcast Steps and `Cslib.FLP` Reduction

This module re-exports the one-shot asynchronous Total-Order Broadcast model
(`TotalOrder.Model`), its reduction to `Cslib.FLP` Consensus and `f ≥ 1` impossibility
(`TotalOrder.FLPReduction`), and the `0`-fault deterministic sequencer (`TotalOrder.Sequencer`),
and establishes:

1. **Exact `t = 0` Solvability Characterization (`exists_oneShotTotalOrderBroadcast_iff_eq_zero`)**
   combining `not_exists_oneShotTotalOrderBroadcast_ge_one` and `zeroFaultTotalOrderAlg_solves`.
2. **Abstract Slot-Trace Reduction Step from Consensus + Reliable Broadcast
   (`ConsensusSlotExec`, `totalOrderBroadcast_of_consensusSlotExec`):**
   Models the batch-delivery reduction of [ChandraToueg1996], §7.1 (Figure 7, Lemmas 7.1.2–7.1.5 &
   Theorem 7.1.6, pp. 249–252) and [HadzilacosToueg1994], §7.2.2 (Figure 14 & Theorem 14,
   pp. 60–63) over `[LinearOrder Msg]` (`canonicalBatch`, `runConsensusSlots`), proving duplicate
   freedom, uniform integrity (`ConsensusSlotExec.integrity`), uniform total order
   (`ConsensusSlotExec.uniformTotalOrder`), agreement (`ConsensusSlotExec.agreement`), and validity
   (`ConsensusSlotExec.validity`).
3. **Single-Group Causal vs. One-Shot Total-Order Fault-Tolerance Dichotomy Step
   (`causal_vs_oneShotTotalOrder_dichotomy`):**
   Contrasts `∀ t < Fintype.card P` solvability of `BSSSolvesAtomicMulticastCausalBroadcast` against
   `t = 0`-only solvability of one-shot `TotalOrderBroadcastAlg` for `2 ≤ Fintype.card P` and
   `[Nontrivial V]`.

## Main definitions

* `Cslib.Distributed.CausalBroadcast.BcastMsg`, `Cslib.Distributed.CausalBroadcast.NetEnvelope`,
  `Cslib.Distributed.CausalBroadcast.BcastEvent`,
  `Cslib.Distributed.CausalBroadcast.BcastProcState`,
  `Cslib.Distributed.CausalBroadcast.BcastState`,
  `Cslib.Distributed.CausalBroadcast.TotalOrderBroadcastAlg`,
  `Cslib.Distributed.CausalBroadcast.consensusOfTotalOrderBroadcast`,
  `Cslib.Distributed.CausalBroadcast.zeroFaultTotalOrderAlg`: re-exported from `TotalOrder.Model`,
  `TotalOrder.FLPReduction`, and `TotalOrder.Sequencer`.
* `Cslib.Distributed.CausalBroadcast.canonicalBatch`,
  `Cslib.Distributed.CausalBroadcast.runConsensusSlots`: executable canonical `[LinearOrder Msg]`
  batch-delivery engine for sequential consensus slots.
* `Cslib.Distributed.CausalBroadcast.ConsensusSlotExec`: abstract discrete-time (`t : ℕ`) execution
  specification of sequential Consensus slots over Reliable Broadcast.

## Main results

* `Cslib.Distributed.CausalBroadcast.consensusOfTotalOrderBroadcast_consensus`,
  `Cslib.Distributed.CausalBroadcast.uniformTotalOrder_of_solvesTotalOrderBroadcast`,
  `Cslib.Distributed.CausalBroadcast.not_exists_oneShotTotalOrderBroadcast_ge_one`,
  `Cslib.Distributed.CausalBroadcast.zeroFaultTotalOrderAlg_solves`: re-exported from
  `TotalOrder.FLPReduction` and `TotalOrder.Sequencer`.
* `Cslib.Distributed.CausalBroadcast.exists_oneShotTotalOrderBroadcast_iff_eq_zero`: exact `t = 0`
  solvability characterization for `2 ≤ Fintype.card P`.
* `Cslib.Distributed.CausalBroadcast.canonicalBatch_ext`,
  `Cslib.Distributed.CausalBroadcast.runConsensusSlots_nodup`,
  `Cslib.Distributed.CausalBroadcast.ConsensusSlotExec.integrity`,
  `Cslib.Distributed.CausalBroadcast.ConsensusSlotExec.uniformTotalOrder`,
  `Cslib.Distributed.CausalBroadcast.ConsensusSlotExec.agreement`,
  `Cslib.Distributed.CausalBroadcast.ConsensusSlotExec.validity`,
  `Cslib.Distributed.CausalBroadcast.totalOrderBroadcast_of_consensusSlotExec`: slot-trace
  reduction from Consensus + Reliable Broadcast to Total-Order Broadcast.
* `Cslib.Distributed.CausalBroadcast.causal_vs_oneShotTotalOrder_dichotomy`: fault-tolerance
  dichotomy step contrasting `∀ t < Fintype.card P` single-group atomic-multicast causal broadcast
  against `t = 0`-only one-shot total-order broadcast.

## References

* [K. Birman, A. Schiper, P. Stephenson, *Lightweight causal and atomic group
  multicast*][BirmanSchiperStephenson1991]
* [T. D. Chandra, S. Toueg, *Unreliable failure detectors for reliable distributed
  systems*][ChandraToueg1996]
* [V. Hadzilacos, S. Toueg, *A modular approach to fault-tolerant broadcasts and related
  problems*][HadzilacosToueg1994]
* [H. Völzer, *A constructive proof for FLP*][Volzer2004]
-/

public section

namespace Cslib.Distributed.CausalBroadcast

open Cslib

universe u v

/-! ### Exact `t = 0` One-Shot Solvability Characterization -/

/-- Exact `t = 0` crash-fault solvability characterization step for one-shot
`TotalOrderBroadcastAlg` (toward #7297): on any finite process set `P` with `2 ≤ Fintype.card P` and
any nontrivial payload type `V`, a deterministic asynchronous `t`-resilient one-shot
`TotalOrderBroadcastAlg` exists if and only if `t = 0`. -/
theorem exists_oneShotTotalOrderBroadcast_iff_eq_zero {P : Type u} {V : Type v}
    [Fintype P] [DecidableEq P] [DecidableEq V] [Nontrivial V]
    (hc : 2 ≤ Fintype.card P) (t : ℕ) :
    (∃ (M S : Type (max u v)) (_ : DecidableEq M) (π : TotalOrderBroadcastAlg P M S V),
      π.SolvesTotalOrderBroadcast t) ↔ t = 0 := by
  constructor
  · rintro ⟨M, S, hdecM, π, hπ⟩
    by_contra ht0
    exact not_exists_oneShotTotalOrderBroadcast_ge_one (M := M) (S := S) hc
      (Nat.pos_of_ne_zero ht0) ⟨π, hπ⟩
  · rintro rfl
    have hne : Nonempty P := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨leader⟩ := hne
    exact ⟨SeqMsg P V, SeqState P V, inferInstance, zeroFaultTotalOrderAlg leader,
      zeroFaultTotalOrderAlg_solves leader⟩

/-! ### Part 4: Reduction 2 — Sequential Consensus Slots → Total-Order Broadcast -/

section ConsensusToTotalOrder

/-- Given the list `alreadyDelivered` of previously A-delivered messages and a raw Consensus-decided
batch `rawBatch`, filter out already-delivered messages, deduplicate, and sort into canonical
strictly increasing `[LinearOrder Msg]` order ([ChandraToueg1996], §7.1, Figure 7, Task 3, p. 249;
[HadzilacosToueg1994], §7.2.2, Figure 14, p. 60). -/
@[expose]
def canonicalBatch {Msg : Type*} [LinearOrder Msg]
    (alreadyDelivered : List Msg) : List Msg → List Msg
  | [] => []
  | m :: ms =>
    let rest := canonicalBatch alreadyDelivered ms
    if m ∈ alreadyDelivered then rest else List.insertSortedUnique m rest

/-- Fold a finite list of Consensus-decided batches into the resulting chronological A-delivery log,
appending `canonicalBatch acc batch` at each sequential slot. -/
@[expose]
def runConsensusSlots {Msg : Type*} [LinearOrder Msg] (batches : List (List Msg)) : List Msg :=
  batches.foldl (fun acc batch => acc ++ canonicalBatch acc batch) []

private theorem mem_canonicalBatch {Msg : Type*} [LinearOrder Msg]
    (deliv raw : List Msg) (m : Msg) :
    m ∈ canonicalBatch deliv raw ↔ m ∈ raw ∧ m ∉ deliv := by
  induction raw with
  | nil => simp [canonicalBatch]
  | cons hd tl ih =>
    simp only [canonicalBatch]
    split_ifs with hmem
    · simp only [ih, List.mem_cons]
      exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun heq => h2 (heq ▸ hmem)), h2⟩⟩
    · rw [List.mem_insertSortedUnique, ih]
      simp only [List.mem_cons]
      exact ⟨fun h =>
          h.elim (fun heq => ⟨Or.inl heq, heq ▸ hmem⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩),
        fun ⟨h1, h2⟩ => h1.elim Or.inl (fun htl => Or.inr ⟨htl, h2⟩)⟩

private theorem canonicalBatch_pairwise_lt {Msg : Type*} [LinearOrder Msg]
    (deliv raw : List Msg) :
    (canonicalBatch deliv raw).Pairwise (· < ·) := by
  induction raw with
  | nil => simp [canonicalBatch]
  | cons hd tl ih =>
    simp only [canonicalBatch]
    split_ifs
    · exact ih
    · exact ih.insertSortedUnique hd

/-- Extensionality of `canonicalBatch` on undelivered elements: two raw Consensus-decided batches
with the same undelivered elements produce the identical canonical sequence
`canonicalBatch deliv raw₁ = canonicalBatch deliv raw₂`, regardless of duplicates or internal list
ordering. -/
theorem canonicalBatch_ext {Msg : Type*} [LinearOrder Msg] {deliv raw₁ raw₂ : List Msg}
    (hext : ∀ m, (m ∈ raw₁ ∧ m ∉ deliv) ↔ (m ∈ raw₂ ∧ m ∉ deliv)) :
    canonicalBatch deliv raw₁ = canonicalBatch deliv raw₂ := by
  have h₁ := canonicalBatch_pairwise_lt deliv raw₁
  have h₂ := canonicalBatch_pairwise_lt deliv raw₂
  have hperm : (canonicalBatch deliv raw₁).Perm (canonicalBatch deliv raw₂) :=
    (List.perm_ext_iff_of_nodup (h₁.imp ne_of_lt) (h₂.imp ne_of_lt)).mpr fun m => by
      rw [mem_canonicalBatch, mem_canonicalBatch]
      exact hext m
  exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba => absurd (lt_trans hab hba) (lt_irrefl _)) h₁ h₂

private theorem runConsensusSlots_append {Msg : Type*} [LinearOrder Msg]
    (b₁ b₂ : List (List Msg)) :
    runConsensusSlots (b₁ ++ b₂) =
      b₂.foldl (fun acc batch => acc ++ canonicalBatch acc batch) (runConsensusSlots b₁) :=
  List.foldl_append

/-- `runConsensusSlots batches` never delivers duplicate messages (`Nodup`). -/
theorem runConsensusSlots_nodup {Msg : Type*} [LinearOrder Msg] (batches : List (List Msg)) :
    (runConsensusSlots batches).Nodup := by
  induction batches using List.reverseRecOn with
  | nil => simp [runConsensusSlots]
  | append_singleton bs batch ih =>
    rw [runConsensusSlots_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [List.nodup_append]
    refine ⟨ih, (canonicalBatch_pairwise_lt _ batch).imp ne_of_lt, fun x hx y hy hxy => ?_⟩
    rw [← hxy] at hy
    exact ((mem_canonicalBatch _ batch x).mp hy).2 hx

private theorem mem_runConsensusSlots {Msg : Type*} [LinearOrder Msg]
    (batches : List (List Msg)) (m : Msg) :
    m ∈ runConsensusSlots batches ↔ ∃ batch ∈ batches, m ∈ batch := by
  induction batches using List.reverseRecOn with
  | nil => simp [runConsensusSlots]
  | append_singleton bs batch ih =>
    rw [runConsensusSlots_append]
    simp only [List.foldl_cons, List.foldl_nil, List.mem_append, mem_canonicalBatch,
      List.mem_singleton]
    constructor
    · rintro (hin_bs | ⟨hm, _⟩)
      · obtain ⟨b, hb, hm⟩ := ih.mp hin_bs
        exact ⟨b, Or.inl hb, hm⟩
      · exact ⟨batch, Or.inr rfl, hm⟩
    · rintro ⟨b, hb | rfl, hm⟩
      · exact Or.inl (ih.mpr ⟨b, hb, hm⟩)
      · by_cases hin : m ∈ runConsensusSlots bs
        · exact Or.inl hin
        · exact Or.inr ⟨hm, hin⟩

private theorem runConsensusSlots_prefix_of_prefix {Msg : Type*} [LinearOrder Msg]
    {b₁ b₂ : List (List Msg)} (hpref : b₁ <+: b₂) :
    runConsensusSlots b₁ <+: runConsensusSlots b₂ := by
  obtain ⟨tail, rfl⟩ := hpref
  rw [runConsensusSlots_append]
  generalize runConsensusSlots b₁ = acc
  induction tail generalizing acc with
  | nil => exact List.prefix_refl acc
  | cons batch rest ih =>
    simp only [List.foldl_cons]
    exact (List.prefix_append acc _).trans (ih _)

/-- Abstract discrete-time (`t : ℕ`) slot-execution specification step toward #7297 (after
[ChandraToueg1996], §7.1, Figure 7, pp. 249–252; [HadzilacosToueg1994], §7.2.2, Figure 14,
pp. 60–63) over finite process set `P`, static crash-fault set `F : Set P`, and message type `Msg`
equipped with `[LinearOrder Msg]`, axiomatizing the execution traces of an underlying Reliable
Broadcast and sequential per-slot Consensus instances (`k = 0, 1, …`).

Each process `p` maintains:
* `rDelivered p t : Finset Msg` — messages R-delivered by the underlying Reliable Broadcast up to
  time `t`;
* `decidedBatches p t : List (List Msg)` — raw Consensus batches sequentially decided by `p` in
  slots `0, 1, …, (decidedBatches p t).length - 1` up to time `t`, from which `p`'s chronological
  A-delivery log is computed by `aDelivered p t := runConsensusSlots (decidedBatches p t)`. -/
structure ConsensusSlotExec (P Msg : Type*) [LinearOrder Msg] (F : Set P) where
  /-- All messages submitted to Atomic Broadcast during the execution. -/
  bcast : Set Msg
  /-- Subset of `bcast` initiated by non-faulty (`∉ F`) broadcasters. -/
  correctBcast : Set Msg
  /-- Every message in `correctBcast` was submitted to `bcast`. -/
  correctBcast_sub : correctBcast ⊆ bcast
  /-- Local set `R_delivered_p` of Reliable-Broadcast-delivered messages at `p` at time `t`. -/
  rDelivered : P → ℕ → Finset Msg
  /-- Sequential Consensus batches `msgSet^0, …, msgSet^{k-1}` decided at `p` by time `t`. -/
  decidedBatches : P → ℕ → List (List Msg)
  /-- `Proposed p k t batch` holds when `p` executes `propose(k, batch)` at time `t`. -/
  Proposed : P → ℕ → ℕ → List Msg → Prop
  /-- `R_delivered_p` grows monotonically with time. -/
  rDelivered_mono : ∀ p {t₁ t₂}, t₁ ≤ t₂ → rDelivered p t₁ ⊆ rDelivered p t₂
  /-- Reliable Broadcast **Uniform Integrity**: every R-delivered message was broadcast. -/
  rb_integrity : ∀ p t m, m ∈ rDelivered p t → m ∈ bcast
  /-- Reliable Broadcast **Validity**: every message broadcast by a correct process is eventually
  R-delivered by every correct process `q ∉ F`. -/
  rb_validity : ∀ m ∈ correctBcast, ∀ q ∉ F, ∃ t, m ∈ rDelivered q t
  /-- Reliable Broadcast **Agreement**: every message R-delivered by a correct process `p ∉ F` is
  eventually R-delivered by every correct process `q ∉ F`. -/
  rb_agreement : ∀ p ∉ F, ∀ q ∉ F, ∀ m t, m ∈ rDelivered p t → ∃ t', m ∈ rDelivered q t'
  /-- Sequential slot decisions at each process only extend by appending new slots. -/
  decidedBatches_prefix : ∀ p {t₁ t₂}, t₁ ≤ t₂ → decidedBatches p t₁ <+: decidedBatches p t₂
  /-- Task 3 proposal rule ([ChandraToueg1996], Figure 7, p. 249): when `p` proposes `batch` in
  slot `k` at time `t`, `p` has completed slots `< k`, `batch` is nonempty, and `batch` consists of
  `R_delivered_p \ A_delivered_p`. -/
  propose_spec : ∀ p k t batch, Proposed p k t batch →
    (decidedBatches p t).length = k ∧ batch ≠ [] ∧
      ∀ m, m ∈ batch ↔ m ∈ rDelivered p t ∧ m ∉ runConsensusSlots (decidedBatches p t)
  /-- A process enters `decide(k, -)` only after executing `propose(k, -)` in Task 3. -/
  decide_requires_propose : ∀ p t k, k < (decidedBatches p t).length →
    ∃ t₀ ≤ t, ∃ batch, Proposed p k t₀ batch
  /-- Task 3 fairness at correct processes `p ∉ F`: whenever `p` is at slot `k` with an undelivered
  R-delivered message, it has already proposed in that slot or eventually will. A process
  awaiting a decision need not repeat its proposal. -/
  task3_fair : ∀ p ∉ F, ∀ t k,
    (decidedBatches p t).length = k →
    (∃ m ∈ rDelivered p t, m ∉ runConsensusSlots (decidedBatches p t)) →
    ∃ t' batch, Proposed p k t' batch
  /-- Slot bound used in [ChandraToueg1996], Lemma 7.1.4, p. 251. Each faulty process proposes in
  only finitely many slots. This bound on slot indices permits retries in the same slot. -/
  faulty_bounded_slots : ∀ r ∈ F, ∃ K_r, ∀ k, K_r ≤ k → ∀ t batch, ¬ Proposed r k t batch
  /-- Consensus **Uniform Agreement** per slot `k`: any two processes that decide slot `k` decide
  extensionally equal message sets `msgSet^k`. -/
  cons_agreement : ∀ p q t₁ t₂ k (hk₁ : k < (decidedBatches p t₁).length)
    (hk₂ : k < (decidedBatches q t₂).length) m,
    m ∈ (decidedBatches p t₁)[k] ↔ m ∈ (decidedBatches q t₂)[k]
  /-- Consensus **Uniform Validity** per slot `k`: any decided batch in slot `k` was proposed by
  some process `r` in slot `k` no later than the decision. -/
  cons_validity : ∀ p t k (hk : k < (decidedBatches p t).length),
    ∃ r t_r batch, t_r ≤ t ∧ Proposed r k t_r batch ∧
      ∀ m, m ∈ (decidedBatches p t)[k] ↔ m ∈ batch
  /-- Consensus **Termination** per slot `k`: if all correct processes `q ∉ F` propose in slot `k`,
  then all correct processes eventually decide slot `k`. -/
  cons_termination : ∀ k, (∀ q ∉ F, ∃ t batch, Proposed q k t batch) →
    ∀ q ∉ F, ∃ t, k < (decidedBatches q t).length

namespace ConsensusSlotExec

variable {P Msg : Type*} [LinearOrder Msg] {F : Set P}

/-- Chronological A-delivery log of process `p` at time `t` in `E`, obtained by running
`runConsensusSlots` on `E.decidedBatches p t`. -/
@[expose]
def aDelivered (E : ConsensusSlotExec P Msg F) (p : P) (t : ℕ) : List Msg :=
  runConsensusSlots (E.decidedBatches p t)

private theorem runConsensusSlots_eq_of_equiv {b₁ b₂ : List (List Msg)}
    (hlen : b₁.length = b₂.length)
    (hequiv : ∀ (k : ℕ) (hk₁ : k < b₁.length) (hk₂ : k < b₂.length),
      ∀ m, m ∈ b₁[k] ↔ m ∈ b₂[k]) :
    runConsensusSlots b₁ = runConsensusSlots b₂ := by
  suffices htake : ∀ n ≤ b₁.length,
      runConsensusSlots (b₁.take n) = runConsensusSlots (b₂.take n) by
    simpa [List.take_of_length_le (le_refl _), List.take_of_length_le (hlen.symm.le)]
      using htake b₁.length (le_refl _)
  intro n hn
  induction n with
  | zero => simp [runConsensusSlots]
  | succ n ih =>
    have hn_lt₁ : n < b₁.length := hn
    have hn_lt₂ : n < b₂.length := hlen ▸ hn
    have htake₁ : b₁.take (n + 1) = b₁.take n ++ [b₁[n]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hn_lt₁, Option.toList_some]
    have htake₂ : b₂.take (n + 1) = b₂.take n ++ [b₂[n]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hn_lt₂, Option.toList_some]
    rw [htake₁, htake₂, runConsensusSlots_append, runConsensusSlots_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hprev := ih (Nat.le_of_lt hn)
    rw [hprev]
    congr 1
    exact canonicalBatch_ext (fun m => and_congr_left (fun _ => hequiv n hn_lt₁ hn_lt₂ m))

private theorem aDelivered_prefix_of_length_le (E : ConsensusSlotExec P Msg F)
    {p q : P} {t₁ t₂ : ℕ}
    (hle : (E.decidedBatches p t₁).length ≤ (E.decidedBatches q t₂).length) :
    E.aDelivered p t₁ <+: E.aDelivered q t₂ := by
  let n := (E.decidedBatches p t₁).length
  have heq : E.aDelivered p t₁ = runConsensusSlots ((E.decidedBatches q t₂).take n) := by
    apply runConsensusSlots_eq_of_equiv
    · simp [n, Nat.min_eq_left hle]
    · intro k hk₁ hk₂ m
      rw [List.getElem_take]
      exact E.cons_agreement p q t₁ t₂ k hk₁ (Nat.lt_of_lt_of_le hk₁ hle) m
  rw [heq]
  exact runConsensusSlots_prefix_of_prefix (List.take_prefix n (E.decidedBatches q t₂))

/-- **Lemma 7.1.2 of [ChandraToueg1996]** (pp. 250–251; Lemma 3 of [HadzilacosToueg1994],
pp. 61–62): if any correct process `p ∉ F` proposes in slot `k`, then every correct process `q ∉ F`
eventually proposes in slot `k` and eventually decides slot `k`. -/
private theorem ct_lemma_7_1_2 (E : ConsensusSlotExec P Msg F) :
    ∀ k, (∃ p ∉ F, ∃ t_p batch_p, E.Proposed p k t_p batch_p) →
      (∀ q ∉ F, ∃ t_q batch_q, E.Proposed q k t_q batch_q) ∧
      (∀ q ∉ F, ∃ t_d, k < (E.decidedBatches q t_d).length) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro ⟨p, hp, t_p, batch_p, hprop_p⟩
    have hall_prop : ∀ q ∉ F, ∃ t_q batch_q, E.Proposed q k t_q batch_q := by
      intro q hq
      obtain ⟨hlen_p, hne_p, hmem_p⟩ := E.propose_spec p k t_p batch_p hprop_p
      have hex_t₁ : ∃ t₁, k ≤ (E.decidedBatches q t₁).length := by
        cases k with
        | zero => exact ⟨0, Nat.zero_le _⟩
        | succ k' =>
          have hk'_lt : k' < (E.decidedBatches p t_p).length := by omega
          obtain ⟨t₀, _, b₀, hp₀⟩ := E.decide_requires_propose p t_p k' hk'_lt
          obtain ⟨_, hdec_k'⟩ := ih k' (Nat.lt_succ_self k') ⟨p, hp, t₀, b₀, hp₀⟩
          obtain ⟨t₁, ht₁⟩ := hdec_k' q hq
          exact ⟨t₁, Nat.succ_le_of_lt ht₁⟩
      obtain ⟨t₁, ht₁⟩ := hex_t₁
      obtain ⟨m₀, hm₀_in⟩ := List.exists_mem_of_ne_nil batch_p hne_p
      obtain ⟨hm₀_r, hm₀_not_a⟩ := (hmem_p m₀).mp hm₀_in
      obtain ⟨t₂, hm₀_rq⟩ := E.rb_agreement p hp q hq m₀ t_p hm₀_r
      let T := max t₁ t₂
      have hlen_T : k ≤ (E.decidedBatches q T).length :=
        le_trans ht₁ (E.decidedBatches_prefix q (Nat.le_max_left t₁ t₂)).length_le
      by_cases hgt : k < (E.decidedBatches q T).length
      · obtain ⟨t₀, _, b₀, hp₀⟩ := E.decide_requires_propose q T k hgt
        exact ⟨t₀, b₀, hp₀⟩
      · have heq_k : (E.decidedBatches q T).length = k := by omega
        have ha_eq : runConsensusSlots (E.decidedBatches q T) =
            runConsensusSlots (E.decidedBatches p t_p) := by
          have h1 := E.aDelivered_prefix_of_length_le (p := q) (q := p) (t₁ := T) (t₂ := t_p)
            (by omega)
          have h2 := E.aDelivered_prefix_of_length_le (p := p) (q := q) (t₁ := t_p) (t₂ := T)
            (by omega)
          exact List.IsPrefix.eq_of_length h1 (le_antisymm h1.length_le h2.length_le)
        have hm₀_rT : m₀ ∈ E.rDelivered q T :=
          E.rDelivered_mono q (Nat.le_max_right t₁ t₂) hm₀_rq
        have hm₀_undeliv : m₀ ∉ runConsensusSlots (E.decidedBatches q T) :=
          ha_eq.symm ▸ hm₀_not_a
        exact E.task3_fair q hq T k heq_k ⟨m₀, hm₀_rT, hm₀_undeliv⟩
    exact ⟨hall_prop, E.cons_termination k hall_prop⟩

/-- **Uniform Integrity** for `ConsensusSlotExec`: every A-delivered message was broadcast. -/
theorem integrity (E : ConsensusSlotExec P Msg F) (p : P) (t : ℕ) (m : Msg)
    (hm : m ∈ E.aDelivered p t) : m ∈ E.bcast := by
  obtain ⟨batch, hbatch_mem, hm_in⟩ := (mem_runConsensusSlots _ m).mp hm
  obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hbatch_mem
  obtain ⟨r, t_r, propBatch, _, hprop, hiff⟩ := E.cons_validity p t k hk_lt
  have hm_prop : m ∈ propBatch := (hiff m).mp hm_in
  have hm_rdeliv : m ∈ E.rDelivered r t_r :=
    (((E.propose_spec r k t_r propBatch hprop).2.2 m).mp hm_prop).1
  exact E.rb_integrity r t_r m hm_rdeliv

/-- **Uniform Total Order** for `ConsensusSlotExec`: any two processes (faulty or correct) that
both A-deliver `m₁` and `m₂` deliver them in the exact same order. -/
theorem uniformTotalOrder (E : ConsensusSlotExec P Msg F) (p q : P) (t₁ t₂ : ℕ) (m₁ m₂ : Msg)
    (hm₁p : m₁ ∈ E.aDelivered p t₁) (hm₂p : m₂ ∈ E.aDelivered p t₁)
    (hm₁q : m₁ ∈ E.aDelivered q t₂) (hm₂q : m₂ ∈ E.aDelivered q t₂) :
    (E.aDelivered p t₁).idxOf m₁ < (E.aDelivered p t₁).idxOf m₂ ↔
      (E.aDelivered q t₂).idxOf m₁ < (E.aDelivered q t₂).idxOf m₂ := by
  rcases le_total (E.decidedBatches p t₁).length (E.decidedBatches q t₂).length with hle | hge
  · have hpref := E.aDelivered_prefix_of_length_le hle
    rw [hpref.idxOf_eq_of_mem hm₁p, hpref.idxOf_eq_of_mem hm₂p]
  · have hpref := E.aDelivered_prefix_of_length_le hge
    rw [hpref.idxOf_eq_of_mem hm₁q, hpref.idxOf_eq_of_mem hm₂q]

/-- **Agreement** for `ConsensusSlotExec`: if a correct process `p ∉ F` A-delivers `m`, then every
correct process `q ∉ F` eventually A-delivers `m`. -/
theorem agreement (E : ConsensusSlotExec P Msg F) {p q : P} (hp : p ∉ F) (hq : q ∉ F)
    {m : Msg} {t₁ : ℕ} (hm : m ∈ E.aDelivered p t₁) :
    ∃ t₂, m ∈ E.aDelivered q t₂ := by
  obtain ⟨batch, hbatch_mem, hm_in⟩ := (mem_runConsensusSlots _ m).mp hm
  obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hbatch_mem
  obtain ⟨t₀, _, b₀, hp₀⟩ := E.decide_requires_propose p t₁ k hk_lt
  obtain ⟨_, hdec_k⟩ := E.ct_lemma_7_1_2 k ⟨p, hp, t₀, b₀, hp₀⟩
  obtain ⟨t₂, ht₂_lt⟩ := hdec_k q hq
  refine ⟨t₂, (mem_runConsensusSlots _ m).mpr
    ⟨(E.decidedBatches q t₂)[k], List.getElem_mem _,
      (E.cons_agreement p q t₁ t₂ k hk_lt ht₂_lt m).mp hm_in⟩⟩

/-- **Validity** for `ConsensusSlotExec` ([ChandraToueg1996], Lemma 7.1.4–7.1.5, pp. 251–252):
every message broadcast by a correct process (`m ∈ E.correctBcast`) is eventually A-delivered by
every correct process `p ∉ F`. -/
theorem validity [Finite P] (E : ConsensusSlotExec P Msg F) {m : Msg} (hm_cb : m ∈ E.correctBcast)
    {p : P} (hp : p ∉ F) : ∃ t, m ∈ E.aDelivered p t := by
  classical
  cases nonempty_fintype P
  by_contra hnever_p
  push Not at hnever_p
  have hnever_all : ∀ q ∉ F, ∀ t, m ∉ E.aDelivered q t := fun q hq t hm_q =>
    let ⟨t_p, hm_p⟩ := E.agreement hq hp hm_q
    hnever_p t_p hm_p
  choose tauFn htauFn using fun q : P =>
    if hq : q ∉ F then (E.rb_validity m hm_cb q hq).imp fun _ hτ _ => hτ
    else ⟨0, fun hc => absurd hc hq⟩
  choose kFaultyFn hkFaultyFn using fun r : P =>
    if hr : r ∈ F then (E.faulty_bounded_slots r hr).imp fun _ hK _ => hK
    else ⟨0, fun hc => absurd hc hr⟩
  let K_F : ℕ := Finset.univ.sup kFaultyFn
  let K_C : ℕ := Finset.univ.sup (fun q => (E.decidedBatches q (tauFn q)).length) + 1
  let K_star : ℕ := max K_F K_C
  have hp_reaches : ∀ n : ℕ, ∃ t, n ≤ (E.decidedBatches p t).length := fun n => by
    induction n with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ihk =>
      obtain ⟨t_k, ht_k⟩ := ihk
      let T := max t_k (tauFn p)
      have hlen_T : k ≤ (E.decidedBatches p T).length :=
        le_trans ht_k (E.decidedBatches_prefix p (Nat.le_max_left _ _)).length_le
      by_cases hgt : k < (E.decidedBatches p T).length
      · exact ⟨T, Nat.succ_le_of_lt hgt⟩
      · obtain ⟨t_prop, b_prop, hprop_k⟩ :=
          E.task3_fair p hp T k (by omega)
            ⟨m, E.rDelivered_mono p (Nat.le_max_right _ _) (htauFn p hp), hnever_p T⟩
        obtain ⟨t_next, ht_next⟩ := (E.ct_lemma_7_1_2 k ⟨p, hp, t_prop, b_prop, hprop_k⟩).2 p hp
        exact ⟨t_next, Nat.succ_le_of_lt ht_next⟩
  obtain ⟨t_star, ht_star⟩ := hp_reaches (K_star + 1)
  obtain ⟨r, t_r, batch_r, _, hprop_r, hiff_r⟩ :=
    E.cons_validity p t_star K_star (Nat.lt_of_succ_le ht_star)
  have hr_not_F : r ∉ F := fun hrF =>
    hkFaultyFn r hrF K_star
      (le_trans (Finset.le_sup (f := kFaultyFn) (Finset.mem_univ r)) (Nat.le_max_left K_F K_C))
      t_r batch_r hprop_r
  obtain ⟨hlen_r, _, hmem_r⟩ := E.propose_spec r K_star t_r batch_r hprop_r
  have hgt_tau_len : (E.decidedBatches r (tauFn r)).length < K_star :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup
      (f := fun q => (E.decidedBatches q (tauFn q)).length) (Finset.mem_univ r)))
      (Nat.le_max_right K_F K_C)
  have htau_le_tr : tauFn r ≤ t_r := by
    by_contra hlt
    have := (E.decidedBatches_prefix r (Nat.le_of_not_ge hlt)).length_le
    omega
  exact hnever_p t_star ((mem_runConsensusSlots _ m).mpr
    ⟨(E.decidedBatches p t_star)[K_star], List.getElem_mem _,
      (hiff_r m).mpr ((hmem_r m).mpr
        ⟨E.rDelivered_mono r htau_le_tr (htauFn r hr_not_F), hnever_all r hr_not_F t_r⟩)⟩)

end ConsensusSlotExec

/-- Abstract discrete-time (`t : ℕ`) slot-trace reduction step from Reliable Broadcast and
sequential Consensus slot specifications (`ConsensusSlotExec`) to Total-Order Broadcast properties
(toward #7297, after [ChandraToueg1996], §7.1, Figure 7 & Theorem 7.1.6, pp. 249–252 and
[HadzilacosToueg1994], §7.2.2, Figure 14 & Theorem 14, pp. 60–63):

For any finite process set `P`, any crash-fault set `F : Set P`, and any `[LinearOrder Msg]`, every
abstract slot execution `E : ConsensusSlotExec P Msg F` satisfies:
1. **Uniform No Duplicates:** `(E.aDelivered p t).Nodup` for all `p : P` (faulty or correct);
2. **Uniform Integrity:** `m ∈ E.aDelivered p t → m ∈ E.bcast` for all `p : P`;
3. **Uniform Total Order:** for all `p, q : P` (faulty or correct) and `t₁, t₂ : ℕ`, if `m₁, m₂`
   have been A-delivered at both `(p, t₁)` and `(q, t₂)`, then `p` delivered `m₁` before `m₂` iff
   `q` delivered `m₁` before `m₂`;
4. **Agreement:** if `p ∉ F` A-delivers `m` at `t₁`, then every `q ∉ F` eventually A-delivers `m`;
5. **Validity:** for every `m ∈ E.correctBcast` and every `p ∉ F`, `p` eventually A-delivers `m`. -/
theorem totalOrderBroadcast_of_consensusSlotExec {P Msg : Type*} [Finite P] [LinearOrder Msg]
    {F : Set P} (E : ConsensusSlotExec P Msg F) :
    (∀ p t, (E.aDelivered p t).Nodup) ∧
    (∀ p t m, m ∈ E.aDelivered p t → m ∈ E.bcast) ∧
    (∀ p q t₁ t₂ m₁ m₂,
      m₁ ∈ E.aDelivered p t₁ → m₂ ∈ E.aDelivered p t₁ →
      m₁ ∈ E.aDelivered q t₂ → m₂ ∈ E.aDelivered q t₂ →
      ((E.aDelivered p t₁).idxOf m₁ < (E.aDelivered p t₁).idxOf m₂ ↔
        (E.aDelivered q t₂).idxOf m₁ < (E.aDelivered q t₂).idxOf m₂)) ∧
    (∀ p ∉ F, ∀ q ∉ F, ∀ m t₁, m ∈ E.aDelivered p t₁ → ∃ t₂, m ∈ E.aDelivered q t₂) ∧
    (∀ m ∈ E.correctBcast, ∀ p ∉ F, ∃ t, m ∈ E.aDelivered p t) :=
  ⟨fun _ _ => runConsensusSlots_nodup _, E.integrity, E.uniformTotalOrder,
    fun _ hp _ hq _ _ hm => E.agreement hp hq hm, fun _ hm _ hp => E.validity hm hp⟩

end ConsensusToTotalOrder

/-! ### Part 5: Single-Group Causal vs. One-Shot Total-Order Fault-Tolerance Dichotomy Step -/

/-- Fault-tolerance dichotomy step between single-group atomic-multicast `CBCAST` and one-shot
`TotalOrderBroadcastAlg` (toward #7297, after [BirmanSchiperStephenson1991], §5.1;
[HadzilacosToueg1994], §3.3, §3.4 & Corollary 2; [ChandraToueg1996], §7):

Over any finite process set `P` with `2 ≤ Fintype.card P` and any nontrivial payload type `V`, for
every crash-fault threshold `t < Fintype.card P`:
1. Single-group atomic-multicast causal broadcast (`bssLTS`) is deterministically solvable for all
   `t < Fintype.card P`: for every fault set `F : Set P` with `F.ncard ≤ t`, non-faulty processes
   exist (`∃ q, q ∉ F`) and `bssLTS F` satisfies `BSSSolvesAtomicMulticastCausalBroadcast P V F`;
2. One-shot total-order broadcast (`TotalOrderBroadcastAlg`) is deterministically solvable iff
   `t = 0` (impossible for `t ≥ 1` by reduction to `Cslib.FLP`). -/
theorem causal_vs_oneShotTotalOrder_dichotomy {P : Type u} {V : Type v}
    [Fintype P] [DecidableEq P] [DecidableEq V] [Nontrivial V]
    (hc : 2 ≤ Fintype.card P) {t : ℕ} (ht : t < Fintype.card P) :
    (∀ F : Set P, F.ncard ≤ t →
      (∃ q : P, q ∉ F) ∧ BSSSolvesAtomicMulticastCausalBroadcast P V F) ∧
    ((∃ (M S : Type (max u v)) (_ : DecidableEq M) (π : TotalOrderBroadcastAlg P M S V),
        π.SolvesTotalOrderBroadcast t) ↔ t = 0) := by
  refine ⟨fun F hF => ⟨?_, bss_solves_atomicMulticast_causalBroadcast F⟩,
    exists_oneShotTotalOrderBroadcast_iff_eq_zero hc t⟩
  by_contra hall_in
  push Not at hall_in
  have hF_univ : F = Set.univ := Set.eq_univ_of_forall hall_in
  rw [hF_univ, Set.ncard_univ, Nat.card_eq_fintype_card] at hF
  omega

end Cslib.Distributed.CausalBroadcast
