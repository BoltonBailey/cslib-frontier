/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.CRDT.DeltaCRDT
import CslibFrontier.Computability.Distributed.CRDT.Monotonicity
import CslibFrontier.Computability.Distributed.CRDT.RGA
import CslibFrontier.Computability.Distributed.CRDT.Registers
import Mathlib.Tactic.FinCases

/-! Conflict-free replicated data types (`CvRDT`, `CmRDT`, `OR-Set`, `δ`-CRDTs, registers, `RGA`)
and semilattice coordination-free monotonicity steps (checked as a `module` client with ordinary
imports):
1. `decide`-checked `Fin 3` directed-ring `CvRDT.gossipLTS` trace with packet duplication, loss, and
   out-of-order merge on `GCounter`, instantiating `CvRDT.gossipLTS_mTr_iff`,
   `CvRDT.replica_eq_evalHistory`, `CvRDT.strong_convergence`, and
   `CvRDT.converge_of_allPairsReachable`;
2. `decide`-checked `Fin 3` `CausalBroadcast.bssLTS` trace running `PNCounter.cmrdt (Fin 3)` with
   opposite concurrent delivery orders and out-of-order causal holdback, instantiating
   `CmRDT.bss_strong_convergence`, together with `CvRDT.toCmRDT` and `CmRDT.toCvRDT` emulation and
   `deliverableEvents` out-of-order causal holdback tests;
3. Concrete `TwoPhaseSet` vs `ORSetCv` vs op-based `ORSetCausalHistory` (Shapiro et al. Figure 14
   concurrent add/remove diamond under both causal linearizations `[0, 1, 2]` and `[0, 2, 1]`),
   plus `not_exists_untagged_finset_merge` and non-vacuity checks on `(· ∪ ·)` and `(· ∩ ·)`;
4. Positive and negative `Monotonicity.lean` instantiations (`gcounterThresholdEmit`,
   `gcounterThresholdBool`, `gsetMemEmit`, `gsetFilterImage`, `emitted_eq_global_of_monotone`,
   1-node `Fin 1` `Subsingleton` necessity, and split-brain retraction runs for `gsetIsEmptyEmit`,
   `TwoPhaseSet.elements`, and `gcounterExactCountEmit`);
5. `DeltaCRDT.lean`: `decide`-checked `GCounter (Fin 3)` and `ORSetCv (Fin 2)` compact
   `δ`-mutators and a `Fin 2` prefix delta-interval gossip convergence trace instantiating
   `DeltaMutator.strong_convergence` and `DeltaMutator.deltaInterval_causal_consistency`;
6. `Registers.lean`: executable `module`-client checks on `LWWElementSet` (empty exclusion,
   higher-timestamp removal, and equal-timestamp add-bias vs. remove-bias separation) and
   `MVRegister.merge` (concurrent write preservation `{10, 20}` and causal overwrite `{30}`
   resisting stale-ancestor merge);
7. `RGA.lean`: `Fin 2` collaborative text editing over `List Char` converging to `['H', 'I', '!']`
   under opposite causal linearizations via `rga_cmrdt_strong_convergence`, intermediate
   `toList = ['H', 'X', 'I']`, `rga_preserves_causal_insert_order`,
   `rga_concurrent_siblings_order`, `RGAState.delete_idem`, and `RGAState.tombstone_persistent`. -/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.CRDT

open Cslib Cslib.Distributed.CausalBroadcast Cslib.Distributed.CRDT

/-! ### 1. `Fin 3` Directed-Ring State-Based `CvRDT` Gossip Trace with Duplication, Drop, & Order -/

/-- Oriented 3-node ring `0 → 1 → 2 → 0` on `Fin 3`. -/
def ringGraph3 : Digraph (Fin 3) where
  Adj u v := v = u + 1

instance : DecidableRel ringGraph3.Adj := fun u v => inferInstanceAs (Decidable (v = u + 1))

theorem ringGraph3_allPairsReachable :
    ∀ p q : Fin 3, Relation.ReflTransGen ringGraph3.Adj p q := by
  intro p q
  fin_cases p <;> fin_cases q
  · exact .refl
  · exact .single rfl
  · exact .tail (.single rfl) rfl
  · exact .tail (.single rfl) rfl
  · exact .refl
  · exact .single rfl
  · exact .single rfl
  · exact .tail (.single rfl) rfl
  · exact .refl

/-- Concrete `GCounter (Fin 3)` gossip trace where:
* replica `0` increments (`uid = 10`), sends twice (`0 → 1`): one packet is dropped, the other is
  merged **twice** via `mergeDuplicate` + `mergeConsume`;
* replica `1` increments (`uid = 20`) and forwards `1 → 2`;
* replica `2` merges `{10, 20}` and forwards `2 → 0`, where `0` merges `{10, 20}` so `0`, `1`, and
  `2` share history `{10, 20}` despite opposite arrival orders, drops, and duplicates. -/
def gc3 : CvRDT (GCounter (Fin 3)) (Fin 3) ℕ := GCounter.cvrdt (Fin 3)

def pkt0To1 : GossipPacket (Fin 3) ℕ (GCounter (Fin 3)) :=
  ⟨1, (GCounter.zero (Fin 3)).inc 0, {10}⟩

def pkt1To2 : GossipPacket (Fin 3) ℕ (GCounter (Fin 3)) :=
  ⟨2, ((GCounter.zero (Fin 3)).inc 0).inc 1, {10, 20}⟩

def pkt2To0 : GossipPacket (Fin 3) ℕ (GCounter (Fin 3)) :=
  ⟨0, ((GCounter.zero (Fin 3)).inc 0).inc 1, {10, 20}⟩

def gossipRingTrace : List (GossipAction (Fin 3) ℕ (Fin 3) (GCounter (Fin 3))) :=
  [.update 0 10 0,
   .send 0 1,
   .send 0 1,
   .drop pkt0To1,
   .mergeDuplicate pkt0To1,
   .mergeConsume pkt0To1,
   .update 1 20 1,
   .send 1 2,
   .mergeConsume pkt1To2,
   .send 2 0,
   .mergeConsume pkt2To0]

theorem gossipRingTrace_valid_and_converged :
    let sEnd := gc3.gossipRun gc3.gossipInit gossipRingTrace
    gc3.gossipValidTrace ringGraph3 gc3.gossipInit gossipRingTrace ∧
    sEnd.history 0 = {10, 20} ∧
    sEnd.history 1 = {10, 20} ∧
    sEnd.history 2 = {10, 20} ∧
    (sEnd.replica 0).value = 2 ∧
    (sEnd.replica 1).value = 2 ∧
    (sEnd.replica 2).value = 2 ∧
    sEnd.inFlight = 0 := by
  simp only [gc3, gossipRingTrace, pkt0To1, pkt1To2, pkt2To0, ringGraph3,
    CvRDT.gossipRun, CvRDT.gossipValidTrace, CvRDT.gossipStep, CvRDT.gossipInit,
    CvRDT.GossipEnabled, GCounter.cvrdt, GCounter.inc, GCounter.zero, GCounter.value,
    List.foldl_cons, List.foldl_nil, Function.update_self, Function.update_of_ne, ne_eq,
    Fin.isValue, Fin.reduceEq, not_false_eq_true, Finset.empty_union, Finset.pair_comm 20 10,
    bot_sup_eq, sup_idem, Multiset.mem_cons, Multiset.erase_cons_head, true_or, and_true, true_and]
  decide

/-- Instantiate `CvRDT.gossipLTS_mTr_iff`, `CvRDT.replica_eq_evalHistory`,
`CvRDT.strong_convergence`, and `CvRDT.converge_of_allPairsReachable` on `ringGraph3`. -/
theorem gossipRing_theorems_instantiated :
    let sEnd := gc3.gossipRun gc3.gossipInit gossipRingTrace
    (gc3.gossipLTS ringGraph3).MTr gc3.gossipInit gossipRingTrace sEnd ∧
    sEnd.replica 0 = evalHistory gc3.init sEnd.postState (sEnd.history 0) ∧
    (sEnd.replica 0 = sEnd.replica 2 ∧ gc3.query (sEnd.replica 0) = gc3.query (sEnd.replica 2)) ∧
    (∃ xl' s', (gc3.gossipLTS ringGraph3).MTr sEnd xl' s' ∧
      s'.generated = sEnd.generated ∧
      (∀ p : Fin 3, s'.replica p = Finset.univ.sup' Finset.univ_nonempty sEnd.replica) ∧
      ∀ p : Fin 3, s'.history p = Finset.univ.biUnion sEnd.history) := by
  intro sEnd
  have hv : gc3.gossipValidTrace ringGraph3 gc3.gossipInit gossipRingTrace :=
    gossipRingTrace_valid_and_converged.1
  have hmtr : (gc3.gossipLTS ringGraph3).MTr gc3.gossipInit gossipRingTrace sEnd :=
    (gc3.gossipLTS_mTr_iff ringGraph3 gc3.gossipInit gossipRingTrace sEnd).mpr ⟨hv, rfl⟩
  have hhist : sEnd.history 0 = sEnd.history 2 := by
    rw [gossipRingTrace_valid_and_converged.2.1, gossipRingTrace_valid_and_converged.2.2.2.1]
  exact ⟨hmtr,
    gc3.replica_eq_evalHistory hmtr 0,
    gc3.strong_convergence hmtr hhist,
    gc3.converge_of_allPairsReachable ringGraph3_allPairsReachable sEnd⟩

/-! ### 2. `CmRDT` Over `CausalBroadcast.bssLTS` & `CvRDT ↔ CmRDT` Mutual Emulation -/

def pnCm3 : CmRDT (PNCounter (Fin 3)) (PNCounterOp (Fin 3)) (PNCounterOp (Fin 3)) ℤ :=
  PNCounter.cmrdt (Fin 3)

def bssInc0Pkt : Packet (Fin 3) (PNCounterOp (Fin 3)) :=
  bssBroadcastPacket (bssInit (Fin 3) (PNCounterOp (Fin 3))) 0 (.inc 0)

def bssDec1Pkt : Packet (Fin 3) (PNCounterOp (Fin 3)) :=
  bssBroadcastPacket
    (bssRun (bssInit (Fin 3) (PNCounterOp (Fin 3))) [.broadcast 0 (.inc 0)]) 1 (.dec 1)

/-- Concurrent `PNCounter` broadcast trace on `Fin 3` under fault set `{2}`:
* `0` broadcasts `.inc 0` and `1` concurrently broadcasts `.dec 1`;
* `0` delivers `[.inc 0, .dec 1]` whereas `1` delivers `[.dec 1, .inc 0]` in opposite order;
* `1` then broadcasts `.inc 1` (causally after `.inc 0` and `.dec 1`), whose copy arrives at `2`
  early before `.inc 0` or `.dec 1` and is held back in `(proc 2).pending` (`¬ Deliverable`). -/
def bssConcurrentPNTrace : List (BSSAction (Fin 3) (PNCounterOp (Fin 3))) :=
  let sAfterConcurrent :=
    bssRun (bssInit (Fin 3) (PNCounterOp (Fin 3)))
      [.broadcast 0 (.inc 0),
       .broadcast 1 (.dec 1),
       .recv ⟨0, bssDec1Pkt⟩,
       .deliver 0 bssDec1Pkt,
       .recv ⟨1, bssInc0Pkt⟩,
       .deliver 1 bssInc0Pkt]
  let pktAfter := bssBroadcastPacket sAfterConcurrent 1 (.inc 1)
  [.broadcast 0 (.inc 0),
   .broadcast 1 (.dec 1),
   .recv ⟨0, bssDec1Pkt⟩,
   .deliver 0 bssDec1Pkt,
   .recv ⟨1, bssInc0Pkt⟩,
   .deliver 1 bssInc0Pkt,
   .broadcast 1 (.inc 1),
   .recv ⟨2, pktAfter⟩]

theorem bss_pncounter_opposite_orders_and_holdback :
    let sEnd := bssRun (bssInit (Fin 3) (PNCounterOp (Fin 3))) bssConcurrentPNTrace
    bssValidTrace ({2} : Set (Fin 3)) (bssInit (Fin 3) (PNCounterOp (Fin 3)))
      bssConcurrentPNTrace ∧
    (sEnd.proc 0).delivered = [bssInc0Pkt, bssDec1Pkt] ∧
    (sEnd.proc 1).delivered.take 2 = [bssDec1Pkt, bssInc0Pkt] ∧
    (sEnd.proc 2).delivered = [] ∧
    (sEnd.proc 2).pending ≠ 0 ∧
    (pnCm3.bssReplicaState sEnd 0).value = 0 ∧
    (pnCm3.bssReplicaState sEnd 1).value = 1 := by
  decide

/-- Instantiate the `CmRDT.bss_strong_convergence` bridge theorem directly on `bssLTS {2}` when `0`
and `1` have delivered the same two concurrent packets in opposite orders (`[inc 0, dec 1]` vs
`[dec 1, inc 0]`). -/
theorem bss_pncounter_bridge_instantiated :
    let xl : List (BSSAction (Fin 3) (PNCounterOp (Fin 3))) :=
      [.broadcast 0 (.inc 0),
       .broadcast 1 (.dec 1),
       .recv ⟨0, bssDec1Pkt⟩,
       .deliver 0 bssDec1Pkt,
       .recv ⟨1, bssInc0Pkt⟩,
       .deliver 1 bssInc0Pkt]
    let s := bssRun (bssInit (Fin 3) (PNCounterOp (Fin 3))) xl
    pnCm3.bssReplicaState s 0 = pnCm3.bssReplicaState s 1 ∧
      pnCm3.query (pnCm3.bssReplicaState s 0) = pnCm3.query (pnCm3.bssReplicaState s 1) := by
  intro xl s
  have hv : bssValidTrace ({2} : Set (Fin 3)) (bssInit (Fin 3) (PNCounterOp (Fin 3))) xl := by
    decide
  have hmtr : (bssLTS ({2} : Set (Fin 3))).MTr (bssInit (Fin 3) (PNCounterOp (Fin 3))) xl s :=
    (bssLTS_mTr_iff ({2} : Set (Fin 3)) _ xl s).mpr ⟨hv, rfl⟩
  have hcomm : ConcurrentCommute pnCm3.effect (CausalPrec xl) Packet.payload (BroadcastIn xl) :=
    PNCounter.cmrdt_effectsCommute.concurrentCommute _ _ _
  have hsame : ∀ pkt, pkt ∈ (s.proc 0).delivered ↔ pkt ∈ (s.proc 1).delivered := by
    have hd0 : (s.proc 0).delivered = [bssInc0Pkt, bssDec1Pkt] := by decide
    have hd1 : (s.proc 1).delivered = [bssDec1Pkt, bssInc0Pkt] := by decide
    intro pkt
    rw [hd0, hd1]
    simp [or_comm]
  exact pnCm3.bss_strong_convergence hmtr hcomm hsame

/-- Out-of-order causal holdback in `deliverableEvents`: when event `2` depends on `1` and `1`
depends on `0`, receiving `{1, 2}` without `0` yields `∅`, receiving `{0, 2}` yields `{0}`, and
receiving `{0, 1, 2}` unlocks `{0, 1, 2}`. -/
def chainDeps : Fin 3 → Finset (Fin 3)
  | 0 => ∅
  | 1 => {0}
  | 2 => {1}

example :
    deliverableEvents id chainDeps ({1, 2} : Finset (Fin 3)) = ∅ ∧
    deliverableEvents id chainDeps ({0, 2} : Finset (Fin 3)) = {0} ∧
    deliverableEvents id chainDeps ({0, 1, 2} : Finset (Fin 3)) = {0, 1, 2} := by
  decide

/-- Positive & negative checks for `CvRDT.toCmRDT`, `deliverableEvents_isCausallyClosed` (vs.
incomplete `deps := fun _ => ∅`), out-of-order `deliverablePrepared` holdback on `orsetCmRDT`,
and `C.prepare`-sensitivity under `CmRDT.toCvRDT.update`. -/
theorem cvrdt_cmrdt_emulations_checked :
    EffectsCommute gc3.toCmRDT.effect ∧
    gc3.toCmRDT.effect (gc3.toCmRDT.prepare 0 gc3.init) gc3.init = gc3.update 0 gc3.init ∧
    IsCausallyClosed (· < ·) (deliverableEvents id chainDeps ({0, 2} : Finset (Fin 3))) ∧
    ¬ IsCausallyClosed (· < ·)
        (deliverableEvents id (fun _ : Fin 2 => (∅ : Finset (Fin 2))) ({1} : Finset (Fin 2))) ∧
    (let C := orsetCmRDT (Fin 2) ℕ
     let E := C.toCvRDT (UId := ℕ)
     let e0 : PreparedEvent ℕ (ORSetEff (Fin 2) ℕ) := ⟨0, ∅, .addTag ⟨7, 0, 0⟩⟩
     let e2 : PreparedEvent ℕ (ORSetEff (Fin 2) ℕ) := ⟨2, {0, 1}, .removeTags {⟨7, 0, 0⟩}⟩
     deliverablePrepared ({e0, e2} : Finset _) = {e0} ∧ E.query {e0, e2} = {7}) ∧
    (let C : CmRDT (List ℕ) ℕ ℕ (List ℕ) :=
       { init := [], query := id, prepare := fun _ _ => 999, effect := List.cons }
     (C.toCvRDT (UId := ℕ)).query ((C.toCvRDT (UId := ℕ)).update (1, 0) ∅) = [999]) := by
  refine ⟨gc3.toCmRDT_effectsCommute, gc3.toCmRDT_source_step 0 gc3.init, ?_, ?_, ?_, ?_⟩
  · refine deliverableEvents_isCausallyClosed (· < ·) chainDeps ?_ {0, 2}
    intro x e hlt
    fin_cases x <;> fin_cases e <;> simp at hlt
    · exact .single (by decide)
    · exact .tail (b := (1 : Fin 3)) (.single (by decide)) (by decide)
    · exact .single (by decide)
  · intro hcl
    have h0 : (0 : Fin 2) ∈ deliverableEvents id (fun _ : Fin 2 => (∅ : Finset (Fin 2))) {1} :=
      hcl 1 (by decide) 0 (by decide)
    revert h0; decide
  · intro C E e0 e2
    have hD : deliverablePrepared ({e0, e2} : Finset _) = {e0} := by decide
    refine ⟨hD, (C.toCvRDT_query_eq (l := [e0]) ?_ ?_).trans (by decide)⟩
    · intro a ha b hb hne
      simp only [Finset.mem_coe, hD, Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hne
    · refine ⟨List.nodup_singleton _, fun _ => by simp [hD], fun a ha b hb h => ?_⟩
      simp only [List.mem_singleton] at ha hb
      exact absurd (ha ▸ hb ▸ h) (irrefl _)
  · intro C
    rw [C.toCvRDT_source_step (by simp) (fun a ha b hb hne => by
      have hD : deliverablePrepared ((C.toCvRDT (UId := ℕ)).update (1, 0) ∅) =
          {⟨1, ∅, 999⟩} := by
        simp only [CmRDT.toCvRDT, deliverablePrepared, deliverableEvents, deliverableIter,
          Finset.card_empty, Finset.image_empty, C]
        decide
      simp only [Finset.mem_coe, hD, Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hne)]
    simp [C, deliverablePrepared, deliverableEvents, deliverableIter]

/-- Positive `prepare`-sensitive `OR-Set` emulation witness: `update (1, .remove 7)` observes the
tag `⟨7, 0, 0⟩` inserted by `update (0, .add 0 0 7)` via `C.prepare`, clearing `7` locally, while
merging a concurrent `update (2, .add 1 0 7)` restores `7` (add-wins). -/
theorem orset_toCvRDT_prepare_and_merge_checked :
    let C := orsetCmRDT (Fin 2) ℕ
    let E := C.toCvRDT (UId := ℕ)
    let m1 := E.update (0, .add 0 0 7) E.init
    let m2 := E.update (1, .remove 7) m1
    let m3 := E.update (2, .add 1 0 7) E.init
    E.query m1 = {7} ∧ E.query m2 = ∅ ∧ E.query (m2 ∪ m3) = {7} := by
  intro C E m1 m2 m3
  let e0 : PreparedEvent ℕ (ORSetEff (Fin 2) ℕ) := ⟨0, ∅, .addTag ⟨7, 0, 0⟩⟩
  let e1 : PreparedEvent ℕ (ORSetEff (Fin 2) ℕ) := ⟨1, {0}, .removeTags {⟨7, 0, 0⟩}⟩
  let e2 : PreparedEvent ℕ (ORSetEff (Fin 2) ℕ) := ⟨2, ∅, .addTag ⟨7, 1, 0⟩⟩
  have hm1 : m1 = {e0} := by
    simp [m1, E, C, CmRDT.toCvRDT, deliverablePrepared, deliverableEvents, deliverableIter,
      orsetCmRDT, e0]
  have hs1 : C.evalCausalSet PreparedEvent.prec PreparedEvent.eff (deliverablePrepared {e0}) =
      {⟨7, 0, 0⟩} := by
    have hD1 : deliverablePrepared ({e0} : Finset _) = {e0} := by decide
    rw [hD1, C.evalCausalSet_eq_foldl PreparedEvent.prec PreparedEvent.eff
      (fun a ha b hb hne => by
        simp only [Finset.mem_coe, Finset.mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hne)
      ⟨List.nodup_singleton e0, fun _ => by simp, fun _ h₁ _ h₂ h =>
        absurd (List.mem_singleton.mp h₁ ▸ List.mem_singleton.mp h₂ ▸ h) (irrefl _)⟩]
    decide
  have hm2 : m2 = {e1, e0} := by
    change insert ⟨1, (deliverablePrepared m1).image PreparedEvent.uid,
      C.prepare (.remove 7) (C.evalCausalSet PreparedEvent.prec PreparedEvent.eff
        (deliverablePrepared m1))⟩ m1 = _
    rw [hm1, hs1]
    decide
  have hm3 : m3 = {e2} := by
    simp [m3, E, C, CmRDT.toCvRDT, deliverablePrepared, deliverableEvents, deliverableIter,
      orsetCmRDT, e2]
  rw [hm1, hm2, hm3]
  refine ⟨?_, ?_, ?_⟩
  · change C.query _ = _
    rw [hs1]
    decide
  · have hD2 : deliverablePrepared ({e1, e0} : Finset _) = {e1, e0} := by decide
    refine (C.toCvRDT_query_eq (l := [e0, e1]) ?_ ?_).trans (by decide)
    · intro a ha b hb hne hnab hnba
      simp only [Finset.mem_coe, hD2, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hne
      · exact absurd ⟨by decide, by decide⟩ hnba
      · exact absurd ⟨by decide, by decide⟩ hnab
      · exact absurd rfl hne
    · refine ⟨by decide, fun x => by simp [hD2, or_comm], fun a ha b hb hprec => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd hprec (irrefl _) | exact absurd hprec.1 (by decide) | decide
  · have hun : ({e1, e0} : Finset _) ∪ {e2} = {e1, e0, e2} := by decide
    have hD23 : deliverablePrepared ({e1, e0, e2} : Finset _) = {e1, e0, e2} := by decide
    rw [hun]
    refine (C.toCvRDT_query_eq (l := [e0, e1, e2]) ?_ ?_).trans (by decide)
    · intro a ha b hb hne hnab hnba st
      simp only [Finset.mem_coe, hD23, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | exact absurd ⟨by decide, by decide⟩ hnab
              | exact absurd ⟨by decide, by decide⟩ hnba
              | solve | simp [C, orsetCmRDT, orsetEffect, e0, e2, Finset.insert_comm]
              | (dsimp only [C, orsetCmRDT, e1, e2, orsetEffect]
                 ext t
                 simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                 grind)
    · refine ⟨by decide, fun x => by simp [hD23, or_left_comm, or_comm], fun a ha b hb hprec => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact absurd hprec (irrefl _) | exact absurd hprec.1 (by decide) | decide

/-- Direct `CvRDT.gossipLTS` client instantiation of `CmRDT.toCvRDT_gossip_simulation` on
`pnCm3` along `[.update 0 10 (10, .inc 0), .send 0 1]`. -/
theorem toCvRDT_gossip_simulation_checked :
    let E := pnCm3.toCvRDT (UId := ℕ)
    let xl : List (GossipAction (Fin 3) ℕ (ℕ × PNCounterOp (Fin 3))
        (Finset (PreparedEvent ℕ (PNCounterOp (Fin 3))))) :=
      [.update 0 10 (10, .inc 0), .send 0 1]
    let sEnd := E.gossipRun E.gossipInit xl
    ∃ pool : Finset (PreparedEvent ℕ (PNCounterOp (Fin 3))),
      (∀ p : Fin 3, sEnd.replica p ⊆ pool) ∧
      (∀ p : Fin 3, deliverablePrepared (sEnd.replica p) = sEnd.replica p) ∧
      (∀ p : Fin 3, (sEnd.replica p).image PreparedEvent.uid = sEnd.history p) ∧
      (∀ e₁ ∈ pool, ∀ e₂ ∈ pool, PreparedEvent.prec e₁ e₂ ↔ e₁.uid ∈ e₂.deps) ∧
      (∀ e ∈ pool, ∃ p op, GossipAction.update p e.uid (e.uid, op) ∈ xl) ∧
      ∀ p l, IsCausalLinearization PreparedEvent.prec (deliverablePrepared (sEnd.replica p)) l →
        E.query (sEnd.replica p) =
          pnCm3.query (l.foldl (fun st e => pnCm3.effect e.eff st) pnCm3.init) := by
  intro E xl sEnd
  have htr1 : (E.gossipLTS ringGraph3).Tr E.gossipInit (.update 0 10 (10, .inc 0))
      (E.gossipStep E.gossipInit (.update 0 10 (10, .inc 0))) :=
    ⟨by simp [CvRDT.GossipEnabled, CvRDT.gossipInit], rfl⟩
  have htr2 : (E.gossipLTS ringGraph3).Tr (E.gossipStep E.gossipInit (.update 0 10 (10, .inc 0)))
      (.send 0 1) sEnd :=
    ⟨by simp [CvRDT.GossipEnabled, ringGraph3], rfl⟩
  have hmtr : (E.gossipLTS ringGraph3).MTr E.gossipInit xl sEnd :=
    LTS.MTr.stepL htr1 (LTS.MTr.stepL htr2 .refl)
  have hmatch : ∀ p uid u' op, GossipAction.update p uid (u', op) ∈ xl → u' = uid := by
    intro p uid u' op hmem
    simp only [xl, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨_, rfl, rfl, _⟩ | h
    · rfl
    · nomatch h
  obtain ⟨pool, hrep, hdel, hhist, _, hprec, horig, _, hq⟩ :=
    pnCm3.toCvRDT_gossip_simulation hmtr hmatch
  exact ⟨pool, hrep, hdel, hhist, hprec,
    fun e he => let ⟨p, op, _, hmem, _⟩ := horig e he; ⟨p, op, hmem⟩,
    hq (PNCounter.cmrdt_effectsCommute.concurrentCommute _ _ _)⟩

/-! ### 3. `GCounter`, `PNCounter`, `TwoPhaseSet`, `ORSet` (Add-Wins), & Untagged Impossibility -/

/-- Check `GCounter.value_sup_of_local_counts` on a 2-replica `Fin 2` configuration. -/
example :
    let rep : Fin 2 → GCounter (Fin 2) := fun i =>
      if i = 0 then ((GCounter.zero (Fin 2)).inc 0).inc 0
      else (GCounter.zero (Fin 2)).inc 1
    (Finset.univ.sup' Finset.univ_nonempty rep).value = 3 := by
  let rep : Fin 2 → GCounter (Fin 2) := fun i =>
    if i = 0 then ((GCounter.zero (Fin 2)).inc 0).inc 0 else (GCounter.zero (Fin 2)).inc 1
  let k : Fin 2 → ℕ := fun i => if i = 0 then 2 else 1
  have hval := GCounter.value_sup_of_local_counts rep k
    (by decide) (by decide)
  exact hval.trans (by decide)

/-- Contrast `TwoPhaseSet` (concurrent remove-wins + permanent tombstone blocking re-add) against
state-based `ORSetCv` (concurrent add-wins + sequential re-add succeeds with a fresh tag). -/
theorem twoPhaseSet_vs_orSetCv_contrast :
    let tp₁ := (TwoPhaseSet.empty : TwoPhaseSet ℕ).add 7
    let tp₂ := tp₁.remove 7
    (7 ∉ (tp₂.add 7).elements ∧ 7 ∉ (tp₁.add 7 ⊔ tp₁.remove 7).elements) ∧
    (let or₀ := (ORSetCv.empty : ORSetCv (Fin 2) ℕ).add 0 0 7
     7 ∈ ((or₀.removeObserved 7) ⊔ (or₀.add 1 0 7)).elements ∧
     7 ∈ ((or₀.removeObserved 7).add 0 1 7).elements) := by
  refine ⟨⟨TwoPhaseSet.not_mem_readd_after_remove _ 7,
    TwoPhaseSet.remove_wins_concurrent _ _ 7⟩, ?_⟩
  exact ⟨ORSetCv.mem_sup_removeObserved_add (by decide) (by decide) (by decide),
    ORSetCv.mem_add_after_removeObserved (by decide) (by decide)⟩

/-- Shapiro et al. Figure 14 op-based `OR-Set` causal history over `Fin 3` events:
* `0`: replica `0` adds `7` with tag `(0, 0)`;
* `1` (`0 ≺ 1`): replica `0` removes `7` (observing only `{⟨7, 0, 0⟩}`);
* `2` (concurrent with `0` and `1`): replica `1` concurrently adds `7` with tag `(1, 0)`. -/
def fig14Prec (a b : Fin 3) : Prop := a = 0 ∧ b = 1

instance : DecidableRel fig14Prec := fun a b => inferInstanceAs (Decidable (a = 0 ∧ b = 1))

instance : IsStrictOrder (Fin 3) fig14Prec where
  irrefl _ h := by rcases h with ⟨rfl, h⟩; cases h
  trans _ _ _ hab hbc := by rcases hab with ⟨_, rfl⟩; rcases hbc with ⟨h, _⟩; cases h

def fig14Op : Fin 3 → ORSetOp (Fin 2) ℕ
  | 0 => .add 0 0 7
  | 1 => .remove 7
  | 2 => .add 1 0 7

def fig14Eff : Fin 3 → ORSetEff (Fin 2) ℕ
  | 0 => .addTag ⟨7, 0, 0⟩
  | 1 => .removeTags {⟨7, 0, 0⟩}
  | 2 => .addTag ⟨7, 1, 0⟩

def fig14History : ORSetCausalHistory (Fin 2) ℕ (Fin 3) fig14Prec {0, 1, 2} where
  closed := by
    intro a b _ hprec
    rcases hprec with ⟨rfl, rfl⟩
    decide
  opOf := fig14Op
  effOf := fig14Eff
  unique_add_tag := by
    intro e₁ _ e₂ _ p₁ n₁ x₁ p₂ n₂ x₂ h₁ h₂ hp _
    fin_cases e₁ <;> fin_cases e₂
    · rfl
    · nomatch h₂
    · cases h₁; cases h₂; cases hp
    · nomatch h₁
    · nomatch h₁
    · nomatch h₁
    · cases h₁; cases h₂; cases hp
    · nomatch h₂
    · rfl
  eff_add := by
    intro e _ p n x hop
    fin_cases e
    · cases hop; rfl
    · nomatch hop
    · cases hop; rfl
  eff_remove := by
    intro e _ x hop
    fin_cases e
    · simp [fig14Op] at hop
    · simp only [fig14Op, ORSetOp.remove.injEq] at hop
      subst hop
      refine ⟨[0], ⟨List.nodup_singleton 0, by decide, ?_⟩, by decide⟩
      intro u₁ hu₁ u₂ hu₂ hprec
      rcases hprec with ⟨rfl, rfl⟩
      simp at hu₂
    · simp [fig14Op] at hop

/-- Instantiate `ORSetCausalHistory.concurrentCommute`, `ORSetCausalHistory.foldl_eq_survivingTags`,
and `ORSetCausalHistory.mem_elements_iff_causal_add_wins` across both causal linearizations
`[0, 1, 2]` and `[0, 2, 1]` of Figure 14: concurrent `add 7` (`2`) survives `remove 7` (`1`)! -/
theorem fig14_causal_add_wins_verified :
    let l₁ : List (Fin 3) := [0, 1, 2]
    let l₂ : List (Fin 3) := [0, 2, 1]
    ConcurrentCommute orsetEffect fig14Prec fig14History.effOf
      (({0, 1, 2} : Finset (Fin 3)) : Set (Fin 3)) ∧
    l₁.foldl (fun s e => orsetEffect (fig14History.effOf e) s) ∅ = {⟨7, 1, 0⟩} ∧
    l₂.foldl (fun s e => orsetEffect (fig14History.effOf e) s) ∅ = {⟨7, 1, 0⟩} ∧
    7 ∈ orsetElements (l₁.foldl (fun s e => orsetEffect (fig14History.effOf e) s) ∅) ∧
    7 ∈ orsetElements (l₂.foldl (fun s e => orsetEffect (fig14History.effOf e) s) ∅) ∧
    8 ∉ orsetElements (l₂.foldl (fun s e => orsetEffect (fig14History.effOf e) s) ∅) := by
  intro l₁ l₂
  have hl₁ : IsCausalLinearization fig14Prec {0, 1, 2} l₁ := by
    refine ⟨by decide, by decide, ?_⟩
    intro e₁ _ e₂ _ hprec
    rcases hprec with ⟨rfl, rfl⟩
    decide
  have hl₂ : IsCausalLinearization fig14Prec {0, 1, 2} l₂ := by
    refine ⟨by decide, by decide, ?_⟩
    intro e₁ _ e₂ _ hprec
    rcases hprec with ⟨rfl, rfl⟩
    decide
  have hmem7 :
      7 ∈ orsetElements (l₂.foldl (fun s e => orsetEffect (fig14History.effOf e) s) ∅) :=
    (fig14History.mem_elements_iff_causal_add_wins hl₂ 7).mpr
      ⟨2, by decide, ⟨1, 0, rfl⟩, by decide⟩
  have hnot8 :
      8 ∉ orsetElements (l₂.foldl (fun s e => orsetEffect (fig14History.effOf e) s) ∅) := by
    rw [fig14History.mem_elements_iff_causal_add_wins hl₂ 8]
    rintro ⟨e, _, ⟨p, n, hop⟩, _⟩
    fin_cases e <;> simp [fig14History, fig14Op] at hop
  exact ⟨fig14History.concurrentCommute,
    (fig14History.foldl_eq_survivingTags hl₁).trans (by decide),
    (fig14History.foldl_eq_survivingTags hl₂).trans (by decide),
    by decide, hmem7, hnot8⟩

/-- Untagged `Finset` merge impossibility (`not_exists_untagged_finset_merge` &
`untagged_insert_erase_ne_erase_insert`), paired with non-vacuity checks showing `(· ∪ ·)` and
`(· ∩ ·)` are commutative merges that each satisfy one requirement while violating the other. -/
theorem untagged_set_impossibility_and_nonvacuity :
    (¬ ∃ (merge : Finset ℕ → Finset ℕ → Finset ℕ),
        Std.Commutative merge ∧
        (∀ x : ℕ, x ∈ merge ∅ (insert x ∅)) ∧
        (∀ x : ℕ, x ∉ merge {x} (({x} : Finset ℕ).erase x))) ∧
    ((insert 0 (∅ : Finset ℕ)).erase 0 ≠ insert 0 ((∅ : Finset ℕ).erase 0)) ∧
    (∀ x : ℕ, x ∈ (∅ : Finset ℕ) ∪ insert x ∅) ∧
    (∀ x : ℕ, x ∉ ({x} : Finset ℕ) ∩ (({x} : Finset ℕ).erase x)) := by
  refine ⟨not_exists_untagged_finset_merge, untagged_insert_erase_ne_erase_insert 0, ?_, ?_⟩
  · intro x
    exact Finset.mem_union_right _ (Finset.mem_insert_self x _)
  · intro x h
    exact (Finset.mem_erase.mp (Finset.mem_inter.mp h).2).1 rfl

/-! ### 4. Semilattice Irrevocable-Emission Coordination-Free Consistency ↔ Monotonicity -/

/-- Positive monotone CRDT query instantiations (`GCounter` threshold, Boolean threshold on both
`Fin 3` and `Fin 1`, `GSet` membership, and `GSet` selection-projection). -/
theorem positive_monotone_queries_instantiated :
    SemilatticeCoordinationFreeConsistent (Fin 3) (gcounterThresholdEmit (Q := Fin 3) 2) ∧
    SemilatticeObservableConsistent (Fin 3) (gcounterThresholdBool (Q := Fin 3) 2) ∧
    SemilatticeObservableConsistent (Fin 1) (gcounterThresholdBool (Q := Fin 3) 2) ∧
    SemilatticeCoordinationFreeConsistent (Fin 3) (gsetMemEmit (α := ℕ) 5) ∧
    SemilatticeCoordinationFreeConsistent (Fin 3)
      (gsetFilterImage (α := ℕ) (β := ℕ) (fun n => decide (n % 2 = 0)) (· / 2)) :=
  ⟨semilatticeCoordinationFreeConsistent_gcounterThreshold (Fin 3) 2,
   semilatticeObservableConsistent_gcounterThresholdBool (Fin 3) 2,
   semilatticeObservableConsistent_gcounterThresholdBool (Fin 1) 2,
   semilatticeCoordinationFreeConsistent_gsetMem (Fin 3) 5,
   semilatticeCoordinationFreeConsistent_gsetFilterImage (Fin 3) _ _⟩

/-- Concrete `Fin 2` full-gossip execution verifying `emitted_eq_global_of_monotone` for
`gcounterThresholdEmit 2`: neither partitioned replica initially reaches threshold `2` (`1 < 2`),
and after full gossip `[(0, 1), (1, 0), (0, 0), (1, 1)]` both replicas emit `{()}`. -/
example :
    let cfg : Fin 2 → GCounter (Fin 2) := fun i =>
      if i = 0 then (GCounter.zero (Fin 2)).inc 0 else (GCounter.zero (Fin 2)).inc 1
    let hops : List (Fin 2 × Fin 2) := [(0, 1), (1, 0), (0, 0), (1, 1)]
    (initIrrevocableState (gcounterThresholdEmit 2) cfg).emitted 0 = ∅ ∧
    (initIrrevocableState (gcounterThresholdEmit 2) cfg).emitted 1 = ∅ ∧
    (runGossipEmit (gcounterThresholdEmit 2) cfg hops).emitted 0 = {()} ∧
    (runGossipEmit (gcounterThresholdEmit 2) cfg hops).emitted 1 = {()} := by
  intro cfg hops
  have hcovers : ∀ src dst : Fin 2, (src, dst) ∈ hops := by decide
  have h0 := emitted_eq_global_of_monotone (monotone_gcounterThresholdEmit 2) cfg hcovers 0
  have h1 := emitted_eq_global_of_monotone (monotone_gcounterThresholdEmit 2) cfg hcovers 1
  refine ⟨by decide, by decide, h0.2.trans (by decide), h1.2.trans (by decide)⟩

/-- On a 1-node network (`Fin 1`), even non-monotone `gsetIsEmptyEmit` is coordination-free
consistent (`semilatticeCoordinationFreeConsistent_of_subsingleton`), confirming that
`[Nontrivial P]` in `semilatticeCoordinationFreeConsistent_iff_monotone` is non-vacuous and
necessary. -/
example : SemilatticeCoordinationFreeConsistent (Fin 1) (gsetIsEmptyEmit (α := ℕ)) :=
  semilatticeCoordinationFreeConsistent_of_subsingleton _

/-- Negative non-monotone CRDT query refutations over `Fin 2`, together with a `decide`-checked
2-replica split-brain execution where replica `0` (`∅`) irrevocably emits `() ∈ gsetIsEmptyEmit ∅`
while replica `1` holds `{9}`, retracting `() ∉ gsetIsEmptyEmit (globalMergedState cfg)`. -/
theorem negative_nonmonotone_queries_and_split_brain :
    ¬ SemilatticeCoordinationFreeConsistent (Fin 2) (gsetIsEmptyEmit (α := ℕ)) ∧
    ¬ SemilatticeCoordinationFreeConsistent (Fin 2) (TwoPhaseSet.elements (α := ℕ)) ∧
    ¬ SemilatticeCoordinationFreeConsistent (Fin 2) (gcounterExactCountEmit (Q := Fin 2) 0) ∧
    (let cfg : Fin 2 → Finset ℕ := fun i => if i = 0 then ∅ else {9}
     () ∈ (runGossipEmit gsetIsEmptyEmit cfg []).emitted 0 ∧
     () ∉ gsetIsEmptyEmit (globalMergedState cfg)) := by
  exact ⟨not_semilatticeCoordinationFreeConsistent_gsetIsEmpty (Fin 2),
    not_semilatticeCoordinationFreeConsistent_twoPhaseSetElements (Fin 2),
    not_semilatticeCoordinationFreeConsistent_gcounterExactCount (Fin 2) 0,
    by decide⟩

/-! ### 5. `DeltaCRDT`: `GCounter` & `ORSetCv` `δ`-Mutators and Prefix Delta-Interval Convergence -/

/-- Complete 2-replica communication graph on `Fin 2`. -/
def fullGraph2 : Digraph (Fin 2) where
  Adj _ _ := True

instance : DecidableRel fullGraph2.Adj := fun _ _ => isTrue trivial

/-- Compact `GCounter (Fin 3)` and `ORSetCv (Fin 2) ℕ` delta-mutator decomposition checks:
`GCounter.deltaMutator` zeroes all peer slots while reproducing `GCounter.inc`, and
`ORSetCv.deltaMutator` emits single-tag add deltas and tombstone-only remove deltas. -/
theorem concrete_deltaMutators_verified :
    let gcD := GCounter.deltaMutator (Fin 3)
    let c0 : GCounter (Fin 3) := (GCounter.zero (Fin 3)).inc 1
    let d0 := gcD.delta 0 c0
    d0.counts 0 = 1 ∧ d0.counts 1 = 0 ∧ d0.counts 2 = 0 ∧
    (c0 ⊔ d0).value = 2 ∧
    (let orD := ORSetCv.deltaMutator (Fin 2) ℕ
     let s1 : ORSetCv (Fin 2) ℕ := (ORSetCv.empty).add 0 0 7
     let dAdd := orD.delta (.add 1 0 9) s1
     let dRem := orD.delta (.remove 7) s1
     dAdd.tombstones = ∅ ∧ dRem.entries = ∅ ∧
     (s1 ⊔ dAdd).elements = {7, 9} ∧ (s1 ⊔ dRem).elements = ∅) := by
  decide

/-- Prefix delta-interval gossip trace on `GCounter (Fin 2)`:
replica `0` increments twice (`uid = 10, 11`), ships contiguous prefix delta-interval `[0, 2)`
to replica `1`, replica `1` merges it, increments (`uid = 20`), and ships contiguous prefix
`[0, 2)` back to replica `0`. -/
def gcDelta2 : DeltaMutator (GCounter.cvrdt (Fin 2)) := GCounter.deltaMutator (Fin 2)

def gcPkt0To1 : DeltaGossipPacket (Fin 2) ℕ (GCounter (Fin 2)) :=
  let s1 := gcDelta2.deltaGossipRun gcDelta2.deltaGossipInit [.update 0 10 0, .update 0 11 0]
  ⟨0, 1, deltaInterval ((s1.deltaBuf 0).map DeltaEntry.delta) 0 2,
    deltaIntervalHist (s1.deltaBuf 0) 0 2⟩

def gcPkt1To0 : DeltaGossipPacket (Fin 2) ℕ (GCounter (Fin 2)) :=
  let s2 := gcDelta2.deltaGossipRun gcDelta2.deltaGossipInit
    [.update 0 10 0, .update 0 11 0, .sendInterval 0 1 0 2, .mergeConsume gcPkt0To1,
     .update 1 20 1]
  ⟨1, 0, deltaInterval ((s2.deltaBuf 1).map DeltaEntry.delta) 0 2,
    deltaIntervalHist (s2.deltaBuf 1) 0 2⟩

def gcDeltaTrace : List (DeltaGossipAction (Fin 2) ℕ (Fin 2) (GCounter (Fin 2))) :=
  [.update 0 10 0,
   .update 0 11 0,
   .sendInterval 0 1 0 2,
   .mergeConsume gcPkt0To1,
   .update 1 20 1,
   .sendInterval 1 0 0 2,
   .mergeConsume gcPkt1To0]

theorem gcDeltaTrace_valid_and_converged :
    let sEnd := gcDelta2.deltaGossipRun gcDelta2.deltaGossipInit gcDeltaTrace
    gcDelta2.deltaGossipValidTrace fullGraph2 gcDelta2.deltaGossipInit gcDeltaTrace ∧
    sEnd.history 0 = {10, 11, 20} ∧
    sEnd.history 1 = {10, 11, 20} ∧
    (sEnd.replica 0).value = 3 ∧
    (sEnd.replica 1).value = 3 := by
  intro sEnd
  have hval : gcDelta2.deltaGossipValidTrace fullGraph2 gcDelta2.deltaGossipInit gcDeltaTrace := by
    simp only [gcDelta2, gcDeltaTrace, gcPkt0To1, gcPkt1To0, fullGraph2,
      DeltaMutator.deltaGossipValidTrace, DeltaMutator.deltaGossipRun, DeltaMutator.deltaGossipStep,
      DeltaMutator.deltaGossipInit, DeltaMutator.DeltaGossipEnabled, List.foldl_cons,
      List.foldl_nil, Function.update_self, List.nil_append, List.cons_append, List.length_cons,
      List.length_nil, Multiset.mem_cons_self, true_and, and_true]
    decide
  have hhist0 : sEnd.history 0 = {10, 11, 20} := by
    simp only [sEnd, gcDelta2, gcDeltaTrace, gcPkt0To1, gcPkt1To0, DeltaMutator.deltaGossipRun,
      DeltaMutator.deltaGossipStep, DeltaMutator.deltaGossipInit, deltaIntervalHist, deltaInterval,
      deltaGroupJoin, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
      Function.update_self, Function.update_of_ne, ne_eq, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, List.nil_append, List.cons_append, List.drop_zero, List.take_succ_cons,
      List.take_zero, bot_sup_eq]
    decide
  have hhist1 : sEnd.history 1 = {10, 11, 20} := by
    simp only [sEnd, gcDelta2, gcDeltaTrace, gcPkt0To1, gcPkt1To0, DeltaMutator.deltaGossipRun,
      DeltaMutator.deltaGossipStep, DeltaMutator.deltaGossipInit, deltaIntervalHist, deltaInterval,
      deltaGroupJoin, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
      Function.update_self, Function.update_of_ne, ne_eq, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, List.nil_append, List.cons_append, List.drop_zero, List.take_succ_cons,
      List.take_zero, bot_sup_eq]
    decide
  have hrep0 : (sEnd.replica 0).value = 3 := by
    simp only [sEnd, gcDelta2, gcDeltaTrace, gcPkt0To1, gcPkt1To0, DeltaMutator.deltaGossipRun,
      DeltaMutator.deltaGossipStep, DeltaMutator.deltaGossipInit, GCounter.deltaMutator,
      GCounter.cvrdt, GCounter.zero, GCounter.value, deltaInterval, deltaGroupJoin,
      List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append,
      Function.update_self, Function.update_of_ne, ne_eq, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, GCounter.counts_sup, bot_sup_eq, Pi.zero_apply]
    decide
  have hrep1 : (sEnd.replica 1).value = 3 := by
    simp only [sEnd, gcDelta2, gcDeltaTrace, gcPkt0To1, gcPkt1To0, DeltaMutator.deltaGossipRun,
      DeltaMutator.deltaGossipStep, DeltaMutator.deltaGossipInit, GCounter.deltaMutator,
      GCounter.cvrdt, GCounter.zero, GCounter.value, deltaInterval, deltaGroupJoin,
      List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append,
      Function.update_self, Function.update_of_ne, ne_eq, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, GCounter.counts_sup, bot_sup_eq, Pi.zero_apply]
    decide
  exact ⟨hval, hhist0, hhist1, hrep0, hrep1⟩

/-- Instantiate `DeltaMutator.strong_convergence` and
`DeltaMutator.deltaInterval_causal_consistency` on `gcDeltaTrace`. -/
theorem gcDeltaTrace_theorems_instantiated :
    let sEnd := gcDelta2.deltaGossipRun gcDelta2.deltaGossipInit gcDeltaTrace
    (sEnd.replica 0 = sEnd.replica 1 ∧
      (GCounter.cvrdt (Fin 2)).query (sEnd.replica 0) =
        (GCounter.cvrdt (Fin 2)).query (sEnd.replica 1)) ∧
    IsCausallyClosed (fun u v => u ∈ sEnd.deps v) (sEnd.history 0) ∧
    sEnd.replica 0 = evalHistory (GCounter.cvrdt (Fin 2)).init sEnd.postState (sEnd.history 0) := by
  intro sEnd
  have hv := gcDeltaTrace_valid_and_converged.1
  have hmtr : (gcDelta2.deltaGossipLTS fullGraph2).MTr gcDelta2.deltaGossipInit gcDeltaTrace sEnd :=
    (gcDelta2.deltaGossipLTS_mTr_iff fullGraph2 gcDelta2.deltaGossipInit gcDeltaTrace sEnd).mpr
      ⟨hv, rfl⟩
  have hhist : sEnd.history 0 = sEnd.history 1 := by
    obtain ⟨_, h0, h1, _, _⟩ := gcDeltaTrace_valid_and_converged
    rw [h0, h1]
  have hpre : ∀ act ∈ gcDeltaTrace, IsPrefixDeltaAction act := by
    intro act hact
    simp only [gcDeltaTrace, List.mem_cons, List.not_mem_nil, or_false] at hact
    rcases hact with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have hcc := gcDelta2.deltaInterval_causal_consistency hmtr hpre 0
  exact ⟨gcDelta2.strong_convergence hmtr hhist, hcc.1, hcc.2⟩

/-! ### 6. `Registers`: Executable `LWWElementSet` & `MVRegister` Module-Client Checks -/

/-- Executable `module`-client checks on `LWWElementSet` (empty exclusion, higher-timestamp removal
under add-bias, and equal-timestamp add-bias vs. remove-bias separation) and `MVRegister.merge`
(concurrent writes `{10, 20}` and causal overwrite `{30}` resisting a stale-ancestor merge). -/
theorem registers_executable_witness :
    (let s0 : LWWElementSet ℕ (Fin 2) ℕ := LWWElementSet.empty
     let ts : LWWStamp ℕ (Fin 2) := ⟨4, 1⟩
     let sRem := (s0.add 7 ⟨4, 0⟩).remove 7 ts
     let sTie := (s0.add 7 ts) ⊔ (s0.remove 7 ts)
     ¬ s0.memAddBias 7 ∧ ¬ sRem.memAddBias 7 ∧ sTie.memAddBias 7 ∧ ¬ sTie.memRemBias 7) ∧
    (let r0 : MVRegister (Fin 2) ℕ := MVRegister.empty
     let r1 := r0.assign 0 10
     let r2 := r0.assign 1 20
     let rMerged := MVRegister.merge r1 r2
     let rFinal := rMerged.assign 0 30
     rMerged.values = {10, 20} ∧
     rFinal.values = {30} ∧
     (MVRegister.merge rFinal r1).values = {30}) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    exact h.1 rfl
  · simp only [LWWElementSet.memAddBias, LWWElementSet.add, LWWElementSet.remove,
      LWWElementSet.addTs_empty, LWWElementSet.remTs_empty, Function.update_self, bot_sup_eq,
      not_and, not_le]
    intro _
    exact WithBot.coe_lt_coe.mpr (LWWStamp.lt_of_timestamp_eq_of_replica_lt rfl (by decide))
  · exact LWWElementSet.addBias_wins_equal_ts _ 7 ⟨4, 1⟩ bot_le
  · exact LWWElementSet.remBias_wins_equal_ts _ 7 ⟨4, 1⟩ bot_le
  · simp only [MVRegister.empty, MVRegister.assign, MVRegister.merge, MVRegister.values,
      MVRegister.dominated]
    decide

/-! ### 7. `RGA`: Concurrent Collaborative Text Editing Convergence & Order Preservation -/

/-- Five collaborative editing events on `Fin 2` replicas producing the word `"HI!"` with a
deleted typo `'X'`:
* `0`: replica `0` inserts `'H'` at head (`id = ⟨1, 0⟩`);
* `1` (`0 ≺ 1`): replica `0` inserts `'I'` after `'H'` (`id = ⟨2, 0⟩`);
* `2` (`0 ≺ 2`, concurrent with `1`): replica `1` concurrently inserts `'X'` after `'H'`
  (`id = ⟨2, 1⟩`, higher ID than `⟨2, 0⟩` so `'X'` orders before `'I'` until deleted);
* `3` (`2 ≺ 3`): replica `1` deletes `'X'` (`id = ⟨2, 1⟩`);
* `4` (`1 ≺ 4`): replica `0` inserts `'!'` after `'I'` (`id = ⟨3, 0⟩`). -/
def rgaEditPrec (a b : Fin 5) : Prop :=
  (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4)) ∨
  (a = 1 ∧ b = 4) ∨
  (a = 2 ∧ b = 3)

instance : DecidableRel rgaEditPrec := fun a b =>
  inferInstanceAs (Decidable ((a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4)) ∨
    (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3)))

def rgaEditOp : Fin 5 → RGAOp (Fin 2) Char
  | 0 => .insertAfter none ⟨1, 0⟩ 'H'
  | 1 => .insertAfter (some ⟨1, 0⟩) ⟨2, 0⟩ 'I'
  | 2 => .insertAfter (some ⟨1, 0⟩) ⟨2, 1⟩ 'X'
  | 3 => .delete ⟨2, 1⟩
  | 4 => .insertAfter (some ⟨2, 0⟩) ⟨3, 0⟩ '!'

def rgaStateFinal : RGAState (Fin 2) Char :=
  ([0, 1, 4, 2, 3] : List (Fin 5)).foldl (fun s e => (rgaCmRDT (Fin 2) Char).effect (rgaEditOp e) s)
    (rgaCmRDT (Fin 2) Char).init

def rgaStateMid : RGAState (Fin 2) Char :=
  ([0, 1, 2] : List (Fin 5)).foldl (fun s e => (rgaCmRDT (Fin 2) Char).effect (rgaEditOp e) s)
    (rgaCmRDT (Fin 2) Char).init

theorem rgaStateFinal_toList : rgaStateFinal.toList = ['H', 'I', '!'] := by
  have hc_none : rgaStateFinal.childrenIds none = [⟨1, 0⟩] :=
    rgaStateFinal.childrenIds_eq_of_pairwise none (by decide) (by decide)
  have hc_H : rgaStateFinal.childrenIds (some ⟨1, 0⟩) = [⟨2, 1⟩, ⟨2, 0⟩] :=
    rgaStateFinal.childrenIds_eq_of_pairwise (some ⟨1, 0⟩) (by decide) (by decide)
  have hc_X : rgaStateFinal.childrenIds (some ⟨2, 1⟩) = [] :=
    rgaStateFinal.childrenIds_eq_of_pairwise (some ⟨2, 1⟩) List.Pairwise.nil (by decide)
  have hc_I : rgaStateFinal.childrenIds (some ⟨2, 0⟩) = [⟨3, 0⟩] :=
    rgaStateFinal.childrenIds_eq_of_pairwise (some ⟨2, 0⟩) (by decide) (by decide)
  have hc_bang : rgaStateFinal.childrenIds (some ⟨3, 0⟩) = [] :=
    rgaStateFinal.childrenIds_eq_of_pairwise (some ⟨3, 0⟩) List.Pairwise.nil (by decide)
  have hcard : rgaStateFinal.ids.card = 4 := by decide
  simp only [RGAState.toList, RGAState.toVisibleIds, RGAState.toVertexList, hcard,
    RGAState.subtreeIds, hc_none, hc_H, hc_X, hc_I, hc_bang, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append]
  decide

theorem rgaStateMid_toList : rgaStateMid.toList = ['H', 'X', 'I'] := by
  have hc_none : rgaStateMid.childrenIds none = [⟨1, 0⟩] :=
    rgaStateMid.childrenIds_eq_of_pairwise none (by decide) (by decide)
  have hc_H : rgaStateMid.childrenIds (some ⟨1, 0⟩) = [⟨2, 1⟩, ⟨2, 0⟩] :=
    rgaStateMid.childrenIds_eq_of_pairwise (some ⟨1, 0⟩) (by decide) (by decide)
  have hc_X : rgaStateMid.childrenIds (some ⟨2, 1⟩) = [] :=
    rgaStateMid.childrenIds_eq_of_pairwise (some ⟨2, 1⟩) List.Pairwise.nil (by decide)
  have hc_I : rgaStateMid.childrenIds (some ⟨2, 0⟩) = [] :=
    rgaStateMid.childrenIds_eq_of_pairwise (some ⟨2, 0⟩) List.Pairwise.nil (by decide)
  have hcard : rgaStateMid.ids.card = 3 := by decide
  simp only [RGAState.toList, RGAState.toVisibleIds, RGAState.toVertexList, hcard,
    RGAState.subtreeIds, hc_none, hc_H, hc_X, hc_I, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append]
  decide

/-- Opposite causal linearizations `[0, 1, 4, 2, 3]` and `[0, 2, 1, 3, 4]` converge via
`rga_cmrdt_strong_convergence` to the exact same `RGAState` and `toList = ['H', 'I', '!']`, while
before deleting `'X'`, `'H'` precedes `'I'` and concurrent sibling `'X'` (`⟨2, 1⟩`) precedes `'I'`
(`⟨2, 0⟩`). -/
theorem rga_collaborative_editing_verified :
    let C := rgaCmRDT (Fin 2) Char
    let s2 := ([0, 2, 1, 3, 4] : List (Fin 5)).foldl (fun s e => C.effect (rgaEditOp e) s) C.init
    rgaStateFinal = s2 ∧
    rgaStateFinal.toList = ['H', 'I', '!'] ∧
    s2.toList = ['H', 'I', '!'] ∧
    (rgaStateMid.toList = ['H', 'X', 'I'] ∧
     rgaStateMid.toVisibleIds.idxOf ⟨1, 0⟩ < rgaStateMid.toVisibleIds.idxOf ⟨2, 0⟩ ∧
     rgaStateMid.toVisibleIds.idxOf ⟨2, 1⟩ < rgaStateMid.toVisibleIds.idxOf ⟨2, 0⟩) ∧
    (rgaStateFinal.delete ⟨2, 1⟩ = rgaStateFinal) ∧
    (⟨2, 1⟩ ∉ (([.insertAfter (some ⟨3, 0⟩) ⟨4, 1⟩ '?'] : List (RGAOp (Fin 2) Char)).foldl
      (fun st op => st.applyOp op) rgaStateFinal).toVisibleIds) := by
  intro C s2
  have huniq : ∀ e₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)),
      ∀ e₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)),
      ∀ p₁ id₁ v₁ p₂ id₂ v₂,
        rgaEditOp e₁ = .insertAfter p₁ id₁ v₁ → rgaEditOp e₂ = .insertAfter p₂ id₂ v₂ →
        id₁ = id₂ → e₁ = e₂ := by
    intro e₁ _ e₂ _ p₁ id₁ v₁ p₂ id₂ v₂ h1 h2 hid
    subst hid
    have hne : ∀ a b : Fin 5, a ≠ b →
        (match rgaEditOp a, rgaEditOp b with
         | .insertAfter _ i₁ _, .insertAfter _ i₂ _ => decide (i₁ ≠ i₂)
         | _, _ => true) = true := by decide
    by_contra hab
    have h := hne e₁ e₂ hab
    rw [h1, h2] at h
    exact of_decide_eq_true h rfl
  have hl1 : IsCausalLinearization rgaEditPrec {0, 1, 2, 3, 4} [0, 1, 4, 2, 3] := by
    refine ⟨by decide, by decide, ?_⟩
    intro e₁ _ e₂ _ hprec
    fin_cases e₁ <;> fin_cases e₂ <;> revert hprec <;> decide
  have hl2 : IsCausalLinearization rgaEditPrec {0, 1, 2, 3, 4} [0, 2, 1, 3, 4] := by
    refine ⟨by decide, by decide, ?_⟩
    intro e₁ _ e₂ _ hprec
    fin_cases e₁ <;> fin_cases e₂ <;> revert hprec <;> decide
  have hconv := rga_cmrdt_strong_convergence huniq hl1 hl2
  have hwf0 : (RGAState.empty : RGAState (Fin 2) Char).WellFormed := RGAState.wellFormed_empty
  have hwf1 : ((RGAState.empty : RGAState (Fin 2) Char).insertAfter none ⟨1, 0⟩ 'H').WellFormed :=
    hwf0.insertAfter (parent := none) (id := ⟨1, 0⟩) (by decide) (fun _ h => nomatch h) 'H'
  have hwf2 : (((RGAState.empty : RGAState (Fin 2) Char).insertAfter none ⟨1, 0⟩ 'H').insertAfter
      (some ⟨1, 0⟩) ⟨2, 0⟩ 'I').WellFormed :=
    hwf1.insertAfter (parent := some ⟨1, 0⟩) (id := ⟨2, 0⟩) (by decide)
      (fun _ h => Option.some.inj h ▸ ⟨by decide, by decide⟩) 'I'
  have hwfMid : rgaStateMid.WellFormed :=
    hwf2.insertAfter (parent := some ⟨1, 0⟩) (id := ⟨2, 1⟩) (by decide)
      (fun _ h => Option.some.inj h ▸ ⟨by decide, by decide⟩) 'X'
  have hord := rga_preserves_causal_insert_order hwfMid
    (a := ⟨1, 0⟩) (b := ⟨2, 0⟩) (pa := none) (va := 'H') (vb := 'I')
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsib := rga_concurrent_siblings_order hwfMid
    (a := ⟨2, 1⟩) (b := ⟨2, 0⟩) (par := some ⟨1, 0⟩) (va := 'X') (vb := 'I')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have htomb_mem : (⟨2, 1⟩ : RGAId (Fin 2)) ∈ rgaStateFinal.tombstones := by decide
  have hpers := rgaStateFinal.tombstone_persistent [.insertAfter (some ⟨3, 0⟩) ⟨4, 1⟩ '?'] htomb_mem
  have hdel_idem : rgaStateFinal.delete ⟨2, 1⟩ = rgaStateFinal := by
    let sPre := (((C.init.insertAfter none ⟨1, 0⟩ 'H').insertAfter (some ⟨1, 0⟩) ⟨2, 0⟩ 'I')
        |>.insertAfter (some ⟨2, 0⟩) ⟨3, 0⟩ '!') |>.insertAfter (some ⟨1, 0⟩) ⟨2, 1⟩ 'X'
    change (sPre.delete ⟨2, 1⟩).delete ⟨2, 1⟩ = sPre.delete ⟨2, 1⟩
    exact sPre.delete_idem ⟨2, 1⟩
  exact ⟨hconv.1, rgaStateFinal_toList, hconv.2.symm.trans rgaStateFinal_toList,
    ⟨rgaStateMid_toList, hord.1, hsib.1⟩, hdel_idem, hpers.2⟩

end CslibFrontierTests.Distributed.CRDT
