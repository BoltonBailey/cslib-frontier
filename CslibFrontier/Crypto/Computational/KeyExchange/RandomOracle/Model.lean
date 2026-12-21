/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.OracleLog

import CslibFrontier.Probability.PMF.Event

/-!
# Interactive Random-Oracle Key-Agreement Model and Disjoint-Run Factorization

This module defines interactive two-party key-agreement protocols in the random oracle model
(`ROMKeyAgreement`), bridges them to `Cslib.Crypto.KeyExchange`, and establishes the intermediate
disjoint-run factorization and key-recovery inequality (Layer 1 of the Impagliazzo–Rudich /
Barak–Mahmoody roadmap tracked at https://github.com/cslib-community/cslib-frontier/issues/13735):

* `posterior_eq_prod_on_disjoint` and `eve_key_recovery_ge` are **intermediate** technical
  lemmas conditioned on an arbitrary eavesdropper cache interface `eveCache` / `eveValid`; a full
  security impossibility theorem constructing a query-bounded adaptive Eve with small intersection
  probability belongs to subsequent layers under issue #13735.

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.PartyRun`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.partyTurnBound`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.partyBudget`: interactive two-party ROM
  protocols, per-turn query bounds, and unified bounded local traces (`false` for Alice, `true`
  for Bob).
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.execPrefix`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.fullPrefixLaw`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.jointFullLaw`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.agreementProb`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.toKeyExchange`: prefix and full
  execution distributions and bridge to `Cslib.Crypto.KeyExchange`.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.partyIndepWeight`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.alicePosteriorKeyProb`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.indepIntersectionCondProb`:
  independent oracle-consistent weights and posterior key recovery weights.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.partyBudget_add`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.PartyRun.card_queries_le`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.card_union_queries_le`: per-party and
  combined query-budget bounds.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.execPrefix_apply`: pointwise
  decomposition of prefix execution into oracle-log indicators and intrinsic weights.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.toKeyExchange_correct_iff`:
  equivalence between `KeyExchange.Correct` and `agreementProb = 1`.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.posterior_eq_prod_on_disjoint`:
  exact posterior product factorization when `Q_A ∩ Q_B ⊆ dom(E)` (intermediate step; issue #13735).
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eve_key_recovery_ge`: lower bound on
  posterior key recovery by `agreementProb` minus real and independent intersection probabilities
  (intermediate step; issue #13735).

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering or terminology beyond the bibliographic titles is claimed:

* [R. Impagliazzo, S. Rudich, *Limits on the Provable Consequences of One-Way
  Permutations*][ImpagliazzoRudich1989], STOC 1989, 44–61.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

open Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Interactive ROM Key-Agreement Protocol -/

/-- An interactive two-party key-agreement protocol in the random oracle model.
Alice speaks on turns `r` with `speaker r = false` and Bob speaks on turns `r` with
`speaker r = true`. Every turn is a `ProbOracleComp` certified by `IsQueryBounded`. -/
structure ROMKeyAgreement (Query Digest Msg Key : Type) where
  /-- Number of interactive turns. -/
  rounds : ℕ
  /-- Speaker schedule: `false` denotes Alice, `true` denotes Bob. -/
  speaker : Fin rounds → Bool
  /-- Alice's local state type. -/
  StateA : Type
  /-- Bob's local state type. -/
  StateB : Type
  /-- Alice's initial state. -/
  initA : StateA
  /-- Bob's initial state. -/
  initB : StateB
  /-- Alice's oracle step in turn `r` given her state and transcript prefix. -/
  aliceStep : Fin rounds → StateA → List Msg →
    ProbOracleComp (ROSpec Query Digest) (Msg × StateA)
  /-- Bob's oracle step in turn `r` given his state and transcript prefix. -/
  bobStep : Fin rounds → StateB → List Msg →
    ProbOracleComp (ROSpec Query Digest) (Msg × StateB)
  /-- Alice's final key computation from her terminal state and full transcript. -/
  aliceKey : StateA → List Msg → Key
  /-- Bob's final key computation from his terminal state and full transcript. -/
  bobKey : StateB → List Msg → Key
  /-- Query budget for turn `r`. -/
  stepBound : Fin rounds → ℕ
  /-- Alice's turns respect `stepBound`. -/
  aliceStep_bounded : ∀ r sA pref, speaker r = false →
    (aliceStep r sA pref).IsQueryBounded (stepBound r)
  /-- Bob's turns respect `stepBound`. -/
  bobStep_bounded : ∀ r sB pref, speaker r = true →
    (bobStep r sB pref).IsQueryBounded (stepBound r)

namespace ROMKeyAgreement

variable {Query Digest Msg Key : Type}

/-- Local state type of `party` (`false` for Alice, `true` for Bob). -/
abbrev partyState (P : ROMKeyAgreement Query Digest Msg Key) (party : Bool) : Type :=
  Bool.casesOn (motive := fun _ => Type) party P.StateA P.StateB

/-- Initial local state of `party` (`false` for Alice, `true` for Bob). -/
abbrev partyInit (P : ROMKeyAgreement Query Digest Msg Key) (party : Bool) :
    P.partyState party :=
  Bool.casesOn (motive := P.partyState) party P.initA P.initB

/-- Oracle transition function of `party` (`false` for Alice, `true` for Bob). -/
abbrev partyStep (P : ROMKeyAgreement Query Digest Msg Key) (party : Bool) :
    Fin P.rounds → P.partyState party → List Msg →
      ProbOracleComp (ROSpec Query Digest) (Msg × P.partyState party) :=
  Bool.casesOn
    (motive := fun b => Fin P.rounds → P.partyState b → List Msg →
      ProbOracleComp (ROSpec Query Digest) (Msg × P.partyState b))
    party P.aliceStep P.bobStep

theorem partyStep_bounded (P : ROMKeyAgreement Query Digest Msg Key)
    (party : Bool) (r : Fin P.rounds) (s : P.partyState party) (pref : List Msg)
    (hsp : P.speaker r = party) :
    (P.partyStep party r s pref).IsQueryBounded (P.stepBound r) := by
  cases party with
  | false => exact P.aliceStep_bounded r s pref hsp
  | true => exact P.bobStep_bounded r s pref hsp

/-- Query budget for `party` (`false` for Alice, `true` for Bob) in turn `r`
(`0` on the other party's turns). -/
@[expose] def partyTurnBound (P : ROMKeyAgreement Query Digest Msg Key)
    (party : Bool) (r : Fin P.rounds) : ℕ :=
  if P.speaker r = party then P.stepBound r else 0

/-- Total query budget of `party` across all turns. -/
@[expose] def partyBudget (P : ROMKeyAgreement Query Digest Msg Key) (party : Bool) : ℕ :=
  ∑ r : Fin P.rounds, P.partyTurnBound party r

/-- Combined total query budget across both parties. -/
@[expose] def totalBudget (P : ROMKeyAgreement Query Digest Msg Key) : ℕ :=
  ∑ r : Fin P.rounds, P.stepBound r

/-- Alice's and Bob's query budgets sum to the total budget. -/
theorem partyBudget_add (P : ROMKeyAgreement Query Digest Msg Key) :
    P.partyBudget false + P.partyBudget true = P.totalBudget := by
  rw [partyBudget, partyBudget, totalBudget, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases h : P.speaker r <;> simp [partyTurnBound, h]

/-- Local trace of `party` (`false` for Alice, `true` for Bob) through the first `k` turns of
protocol `P`. -/
structure PartyRun (P : ROMKeyAgreement Query Digest Msg Key)
    (party : Bool) (k : ℕ) (hk : k ≤ P.rounds) where
  /-- Party's state before each turn `0, ..., k`. -/
  state : Fin (k + 1) → P.partyState party
  /-- Party's bounded query log on each turn `0, ..., k - 1`. -/
  log : (r : Fin k) →
    BoundedLog Query Digest (P.partyTurnBound party ⟨r.val, lt_of_lt_of_le r.isLt hk⟩)

instance instDecidableEqPartyRun (P : ROMKeyAgreement Query Digest Msg Key)
    (party : Bool) (k : ℕ) (hk : k ≤ P.rounds)
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq (P.partyState party)] :
    DecidableEq (PartyRun P party k hk) := fun a b =>
  decidable_of_iff (a.state = b.state ∧ a.log = b.log)
    ⟨fun ⟨h1, h2⟩ => by cases a; cases b; simp_all, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

instance instFintypePartyRun (P : ROMKeyAgreement Query Digest Msg Key)
    (party : Bool) (k : ℕ) (hk : k ≤ P.rounds)
    [Fintype Query] [Fintype Digest] [Fintype (P.partyState party)] :
    Fintype (PartyRun P party k hk) :=
  Fintype.ofEquiv
    ((Fin (k + 1) → P.partyState party) ×
      ((r : Fin k) →
        BoundedLog Query Digest (P.partyTurnBound party ⟨r.val, lt_of_lt_of_le r.isLt hk⟩)))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun v => (v.state, v.log)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Concatenated query-answer log of `party` through turn `k`. -/
@[expose] def PartyRun.allLog {P : ROMKeyAgreement Query Digest Msg Key}
    {party : Bool} {k : ℕ} {hk : k ≤ P.rounds} (v : PartyRun P party k hk) :
    List (Query × Digest) :=
  (List.finRange k).flatMap fun r => (v.log r).entries

/-- Set of distinct queries made by `party` through turn `k`. -/
@[expose] def PartyRun.queries {P : ROMKeyAgreement Query Digest Msg Key}
    {party : Bool} {k : ℕ} {hk : k ≤ P.rounds} [DecidableEq Query]
    (v : PartyRun P party k hk) : Finset Query :=
  roLogQueries v.allLog

/-- Terminal state of `party` at the end of a `k`-turn prefix. -/
@[expose] def PartyRun.lastState {P : ROMKeyAgreement Query Digest Msg Key}
    {party : Bool} {k : ℕ} {hk : k ≤ P.rounds} (v : PartyRun P party k hk) :
    P.partyState party :=
  v.state (Fin.last k)

/-- Any party makes at most `P.partyBudget party` distinct queries through any prefix `k`. -/
theorem PartyRun.card_queries_le {P : ROMKeyAgreement Query Digest Msg Key}
    {party : Bool} {k : ℕ} {hk : k ≤ P.rounds} [DecidableEq Query]
    (v : PartyRun P party k hk) : v.queries.card ≤ P.partyBudget party := by
  let emb : Fin k ↪ Fin P.rounds :=
    ⟨fun r => ⟨r.val, lt_of_lt_of_le r.isLt hk⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
  calc v.queries.card
      ≤ (v.allLog.map Prod.fst).length := List.toFinset_card_le _
    _ = v.allLog.length := List.length_map Prod.fst
    _ = ∑ r : Fin k, (v.log r).entries.length := by
        simp only [PartyRun.allLog, List.length_flatMap, ← Fin.sum_univ_def]
    _ ≤ ∑ r : Fin k, P.partyTurnBound party (emb r) :=
        Finset.sum_le_sum fun r _ => (v.log r).length_le
    _ = ∑ r ∈ Finset.univ.map emb, P.partyTurnBound party r := (Finset.sum_map _ _ _).symm
    _ ≤ P.partyBudget party := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Combined queries of Alice and Bob never exceed `P.totalBudget`. -/
theorem card_union_queries_le {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k ≤ P.rounds} [DecidableEq Query]
    (vA : PartyRun P false k hk) (vB : PartyRun P true k hk) :
    (vA.queries ∪ vB.queries).card ≤ P.totalBudget := by
  calc (vA.queries ∪ vB.queries).card
      ≤ vA.queries.card + vB.queries.card := Finset.card_union_le _ _
    _ ≤ P.partyBudget false + P.partyBudget true :=
        Nat.add_le_add vA.card_queries_le vB.card_queries_le
    _ = P.totalBudget := P.partyBudget_add

/-- Extend a `PartyRun` of length `k` by one turn with next state `s'` and log `L`. -/
@[expose] def PartyRun.snoc {P : ROMKeyAgreement Query Digest Msg Key}
    {party : Bool} {k : ℕ} {hk : k + 1 ≤ P.rounds}
    (v : PartyRun P party k (Nat.le_of_succ_le hk)) (s' : P.partyState party)
    (L : BoundedLog Query Digest (P.partyTurnBound party ⟨k, hk⟩)) :
    PartyRun P party (k + 1) hk where
  state := Fin.snoc v.state s'
  log := Fin.snoc (α := fun r : Fin (k + 1) =>
    BoundedLog Query Digest (P.partyTurnBound party ⟨r.val, lt_of_lt_of_le r.isLt hk⟩)) v.log L

/-- Truncate a `PartyRun` of length `k + 1` to its length-`k` prefix. -/
private def PartyRun.init {P : ROMKeyAgreement Query Digest Msg Key}
    {party : Bool} {k : ℕ} {hk : k + 1 ≤ P.rounds} (v : PartyRun P party (k + 1) hk) :
    PartyRun P party k (Nat.le_of_succ_le hk) where
  state := Fin.init v.state
  log r := v.log r.castSucc

private theorem PartyRun.init_snoc {P : ROMKeyAgreement Query Digest Msg Key}
    {party : Bool} {k : ℕ} {hk : k + 1 ≤ P.rounds}
    (v : PartyRun P party k (Nat.le_of_succ_le hk)) (s' : P.partyState party)
    (L : BoundedLog Query Digest (P.partyTurnBound party ⟨k, hk⟩)) :
    (v.snoc s' L).init = v := by
  cases v with
  | mk st lg =>
    simp only [PartyRun.snoc, PartyRun.init, PartyRun.mk.injEq]
    exact ⟨by simp [Fin.init_snoc], funext fun r => by simp [Fin.snoc_castSucc]⟩

private theorem PartyRun.snoc_init {P : ROMKeyAgreement Query Digest Msg Key}
    {party : Bool} {k : ℕ} {hk : k + 1 ≤ P.rounds} (v : PartyRun P party (k + 1) hk) :
    v.init.snoc v.lastState (v.log (Fin.last k)) = v := by
  cases v with
  | mk st lg =>
    simp only [PartyRun.snoc, PartyRun.init, PartyRun.lastState, PartyRun.mk.injEq]
    exact ⟨Fin.snoc_init_self st, Fin.snoc_init_self lg⟩

private theorem PartyRun.roAgreesLog_snoc_init {P : ROMKeyAgreement Query Digest Msg Key}
    {party : Bool} {k : ℕ} {hk : k + 1 ≤ P.rounds} (H : Query → Digest)
    (v : PartyRun P party (k + 1) hk) :
    roAgreesLog H v.allLog ↔
      roAgreesLog H v.init.allLog ∧ roAgreesLog H (v.log (Fin.last k)).entries := by
  simp only [PartyRun.allLog, PartyRun.init, List.finRange_succ_last, List.flatMap_append,
    List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil, roAgreesLog,
    List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩,
    fun ⟨h1, h2⟩ e he => he.elim (h1 e) (h2 e)⟩

/-- Last state of whichever party is selected by `party : Bool`. -/
@[expose] def activeState {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k ≤ P.rounds}
    (vA : PartyRun P false k hk) (vB : PartyRun P true k hk) (party : Bool) :
    P.partyState party :=
  Bool.casesOn (motive := P.partyState) party vA.lastState vB.lastState

private def activeLastLog {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds}
    (vA : PartyRun P false (k + 1) hk) (vB : PartyRun P true (k + 1) hk) (party : Bool) :
    BoundedLog Query Digest (P.partyTurnBound party ⟨k, hk⟩) :=
  Bool.casesOn
    (motive := fun b => BoundedLog Query Digest (P.partyTurnBound b ⟨k, hk⟩))
    party (vA.log (Fin.last k)) (vB.log (Fin.last k))

/-- Extend `(vA, vB)` by one turn where `party` updates its state and log while the passive party
keeps its previous state and logs nothing. -/
@[expose] def extendRuns {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds}
    (vA : PartyRun P false k (Nat.le_of_succ_le hk))
    (vB : PartyRun P true k (Nat.le_of_succ_le hk)) (party : Bool) :
    P.partyState party →
      BoundedLog Query Digest (P.partyTurnBound party ⟨k, hk⟩) →
      PartyRun P false (k + 1) hk × PartyRun P true (k + 1) hk :=
  Bool.casesOn
    (motive := fun b => P.partyState b →
      BoundedLog Query Digest (P.partyTurnBound b ⟨k, hk⟩) →
      PartyRun P false (k + 1) hk × PartyRun P true (k + 1) hk)
    party
    (fun s' L => (vA.snoc s' L, vB.snoc vB.lastState BoundedLog.nil))
    (fun s' L => (vA.snoc vA.lastState BoundedLog.nil, vB.snoc s' L))

/-- List of messages before turn `r` in a length-`k` transcript `T`. -/
@[expose] def transcriptPrefix {k : ℕ} (T : Fin k → Msg) (r : Fin k) : List Msg :=
  (List.finRange r.val).map fun j => T ⟨j.val, lt_trans j.isLt r.isLt⟩

/-- Execute the first `k` turns of protocol `P` against fixed oracle `H`. -/
@[expose] noncomputable def execPrefix (P : ROMKeyAgreement Query Digest Msg Key) :
    (k : ℕ) → (hk : k ≤ P.rounds) → (H : Query → Digest) →
      PMF ((Fin k → Msg) × PartyRun P false k hk × PartyRun P true k hk)
  | 0, _, _ =>
      PMF.pure (Fin.elim0, ⟨fun _ => P.partyInit false, fun r => r.elim0⟩,
        ⟨fun _ => P.partyInit true, fun r => r.elim0⟩)
  | k + 1, hk, H =>
      (execPrefix P k (Nat.le_of_succ_le hk) H).bind fun (T, vA, vB) =>
        let r : Fin P.rounds := ⟨k, hk⟩
        let sp := P.speaker r
        (ProbComp.eval ((P.partyStep sp r (activeState vA vB sp) (List.ofFn T)).runLog
            fun q => pure (H q))).map
          fun ((m, s'), raw) =>
            let L : BoundedLog Query Digest (P.partyTurnBound sp r) :=
              if hlen : raw.length ≤ P.partyTurnBound sp r then ⟨raw, hlen⟩ else BoundedLog.nil
            (Fin.snoc T m, extendRuns vA vB sp s' L)

/-- Oracle-free intrinsic weight for `party`'s local run `v` on transcript `T`. -/
@[expose] noncomputable def partyRunWeight (P : ROMKeyAgreement Query Digest Msg Key)
    (party : Bool) [DecidableEq Query] [DecidableEq Digest] [DecidableEq Msg]
    [DecidableEq (P.partyState party)]
    (k : ℕ) (hk : k ≤ P.rounds) (T : Fin k → Msg) (v : PartyRun P party k hk) : ℝ≥0∞ :=
  (if v.state 0 = P.partyInit party then 1 else 0) *
    ∏ r : Fin k,
      let r' : Fin P.rounds := ⟨r.val, lt_of_lt_of_le r.isLt hk⟩
      if P.speaker r' = party then
        roIntrinsicWeight (P.partyStep party r' (v.state r.castSucc) (transcriptPrefix T r))
          (T r, v.state r.succ) (v.log r).entries
      else
        if v.state r.succ = v.state r.castSucc then 1 else 0

private theorem partyRunWeight_succ (P : ROMKeyAgreement Query Digest Msg Key)
    (party : Bool) [DecidableEq Query] [DecidableEq Digest] [DecidableEq Msg]
    [DecidableEq (P.partyState party)]
    {k : ℕ} {hk : k + 1 ≤ P.rounds} (T : Fin (k + 1) → Msg) (v : PartyRun P party (k + 1) hk) :
    partyRunWeight P party (k + 1) hk T v =
      partyRunWeight P party k (Nat.le_of_succ_le hk) (Fin.init T) v.init *
        (if P.speaker ⟨k, hk⟩ = party then
          roIntrinsicWeight
            (P.partyStep party ⟨k, hk⟩ v.init.lastState (List.ofFn (Fin.init T)))
            (T (Fin.last k), v.lastState) (v.log (Fin.last k)).entries
        else
          if v.lastState = v.init.lastState then 1 else 0) := by
  simp only [partyRunWeight, Fin.prod_univ_castSucc, mul_assoc]
  refine congr_arg₂ (· * ·) rfl (congr_arg₂ (· * ·) (Finset.prod_congr rfl fun r _ => ?_) ?_)
  · have hpref : transcriptPrefix T r.castSucc = transcriptPrefix (Fin.init T) r := by
      simp [transcriptPrefix, Fin.init]
    have hst : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
    simp only [PartyRun.init, Fin.init, hpref, hst]; rfl
  · have hlast : transcriptPrefix T (Fin.last k) = List.ofFn (Fin.init T) := by
      simp only [transcriptPrefix, List.ofFn_eq_map]; rfl
    simp only [hlast, PartyRun.lastState]; rfl

private theorem boundedLog_eq_nil_of_zero {n : ℕ} (h0 : n = 0) (L : BoundedLog Query Digest n) :
    L = BoundedLog.nil := by
  cases L with
  | mk entries hlen =>
    rw [h0] at hlen
    simp [BoundedLog.nil, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)]

private theorem PartyRun.snoc_init_eq_iff {P : ROMKeyAgreement Query Digest Msg Key}
    {party : Bool} {k : ℕ} {hk : k + 1 ≤ P.rounds} (v : PartyRun P party (k + 1) hk)
    (s' : P.partyState party) (L : BoundedLog Query Digest (P.partyTurnBound party ⟨k, hk⟩)) :
    v.init.snoc s' L = v ↔ s' = v.lastState ∧ L = v.log (Fin.last k) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [PartyRun.lastState, PartyRun.snoc, Fin.snoc_last] using
        congrArg PartyRun.lastState h
    · simpa [PartyRun.snoc, Fin.snoc_last] using congrArg (fun x => x.log (Fin.last k)) h
  · rintro ⟨rfl, rfl⟩
    exact v.snoc_init

private theorem PartyRun.snoc_init_passive_iff {P : ROMKeyAgreement Query Digest Msg Key}
    {party : Bool} {k : ℕ} {hk : k + 1 ≤ P.rounds} (v : PartyRun P party (k + 1) hk)
    (h0 : P.partyTurnBound party ⟨k, hk⟩ = 0) :
    v.init.snoc v.init.lastState BoundedLog.nil = v ↔ v.lastState = v.init.lastState := by
  rw [v.snoc_init_eq_iff, boundedLog_eq_nil_of_zero h0 (v.log (Fin.last k))]
  simp [eq_comm]

private theorem extendRuns_eq_iff {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds} (sp : Bool) (hsp : P.speaker ⟨k, hk⟩ = sp)
    (vA : PartyRun P false (k + 1) hk) (vB : PartyRun P true (k + 1) hk)
    (s' : P.partyState sp) (L : BoundedLog Query Digest (P.partyTurnBound sp ⟨k, hk⟩)) :
    extendRuns vA.init vB.init sp s' L = (vA, vB) ↔
      s' = activeState vA vB sp ∧ L = activeLastLog vA vB sp ∧
        activeState vA vB (!sp) = activeState vA.init vB.init (!sp) := by
  cases sp with
  | false =>
    rw [extendRuns, Prod.mk.injEq,
      PartyRun.snoc_init_passive_iff vB
        (by simp only [partyTurnBound, hsp, Bool.false_eq_true, ↓reduceIte]),
      PartyRun.snoc_init_eq_iff]
    exact and_assoc
  | true =>
    rw [extendRuns, Prod.mk.injEq,
      PartyRun.snoc_init_passive_iff vA
        (by simp only [partyTurnBound, hsp, Bool.true_eq_false, ↓reduceIte]),
      PartyRun.snoc_init_eq_iff]
    exact and_comm.trans and_assoc

private theorem execPrefix_step_init_ne_zero {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds} (H : Query → Digest) (sp : Bool)
    (T0 : Fin k → Msg) (vA0 : PartyRun P false k (Nat.le_of_succ_le hk))
    (vB0 : PartyRun P true k (Nat.le_of_succ_le hk))
    (T : Fin (k + 1) → Msg) (vA : PartyRun P false (k + 1) hk) (vB : PartyRun P true (k + 1) hk)
    (hne : (T0, vA0, vB0) ≠ (Fin.init T, vA.init, vB.init)) :
    ((ProbComp.eval ((P.partyStep sp ⟨k, hk⟩ (activeState vA0 vB0 sp) (List.ofFn T0)).runLog
        fun q => pure (H q))).map fun ((m, s'), raw) =>
      let L : BoundedLog Query Digest (P.partyTurnBound sp ⟨k, hk⟩) :=
        if hlen : raw.length ≤ P.partyTurnBound sp ⟨k, hk⟩ then ⟨raw, hlen⟩ else BoundedLog.nil
      (Fin.snoc T0 m, extendRuns vA0 vB0 sp s' L)) (T, vA, vB) = 0 := by
  rw [PMF.map_apply, tsum_eq_zero_iff]
  rintro ⟨⟨m, s'⟩, raw⟩
  simp only [ite_eq_right_iff]; intro heq
  rcases Prod.mk.inj heq with ⟨hT, hv⟩
  have hv0 : (vA0, vB0) = (vA.init, vB.init) := by
    have h1 := congrArg (fun p : PartyRun P false (k + 1) hk × PartyRun P true (k + 1) hk =>
      (p.1.init, p.2.init)) hv
    cases sp <;> simpa [extendRuns, PartyRun.init_snoc] using h1.symm
  exact absurd (Prod.ext (by simpa [Fin.init_snoc] using (congrArg Fin.init hT).symm) hv0) hne

private theorem execPrefix_step_same_apply {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds} (H : Query → Digest) (sp : Bool) (hsp : P.speaker ⟨k, hk⟩ = sp)
    (T : Fin (k + 1) → Msg) (vA : PartyRun P false (k + 1) hk) (vB : PartyRun P true (k + 1) hk) :
    open scoped Classical in
    ((ProbComp.eval ((P.partyStep sp ⟨k, hk⟩ (activeState vA.init vB.init sp)
        (List.ofFn (Fin.init T))).runLog fun q => pure (H q))).map fun ((m, s'), raw) =>
      let L : BoundedLog Query Digest (P.partyTurnBound sp ⟨k, hk⟩) :=
        if hlen : raw.length ≤ P.partyTurnBound sp ⟨k, hk⟩ then ⟨raw, hlen⟩ else BoundedLog.nil
      (Fin.snoc (Fin.init T) m, extendRuns vA.init vB.init sp s' L)) (T, vA, vB) =
      ProbComp.eval
        ((P.partyStep sp ⟨k, hk⟩ (activeState vA.init vB.init sp) (List.ofFn (Fin.init T))).runLog
          fun q => pure (H q))
        ((T (Fin.last k), activeState vA vB sp), (activeLastLog vA vB sp).entries) *
        (if activeState vA vB (!sp) = activeState vA.init vB.init (!sp) then 1 else 0) := by
  classical
  by_cases hps : activeState vA vB (!sp) = activeState vA.init vB.init (!sp)
  · simp only [hps, ↓reduceIte, mul_one, PMF.map_apply]
    refine (tsum_eq_single ((T (Fin.last k), activeState vA vB sp),
        (activeLastLog vA vB sp).entries) ?_).trans ?_
    · rintro ⟨⟨m, s'⟩, raw⟩ hne
      simp only [ite_eq_right_iff]; intro heq
      by_cases hmem : ((m, s'), raw) ∈ (ProbComp.eval
          ((P.partyStep sp ⟨k, hk⟩ (activeState vA.init vB.init sp) (List.ofFn (Fin.init T))).runLog
            fun q => pure (H q))).support
      · have hlen' : raw.length ≤ P.partyTurnBound sp ⟨k, hk⟩ := by
          simpa [partyTurnBound, hsp] using (P.partyStep_bounded sp ⟨k, hk⟩
            (activeState vA.init vB.init sp) (List.ofFn (Fin.init T)) hsp).length_runLog_le
            (fun q => pure (H q)) _ hmem
        simp only [hlen', ↓reduceDIte, Prod.mk.injEq] at heq
        rcases (extendRuns_eq_iff sp hsp vA vB s' ⟨raw, hlen'⟩).mp heq.2.symm with ⟨rfl, hL, _⟩
        obtain rfl : m = T (Fin.last k) := by
          simpa [Fin.snoc_last] using congrFun heq.1.symm (Fin.last k)
        exact absurd (congrArg BoundedLog.entries hL) (fun h => hne (congrArg _ h))
      · exact (PMF.apply_eq_zero_iff _ _).mpr hmem
    · have heq : (T, vA, vB) = (Fin.snoc (Fin.init T) (T (Fin.last k)),
          extendRuns vA.init vB.init sp (activeState vA vB sp) (activeLastLog vA vB sp)) :=
        (Prod.ext (Fin.snoc_init_self T)
          ((extendRuns_eq_iff sp hsp vA vB _ _).mpr ⟨rfl, rfl, hps⟩)).symm
      simp only [(activeLastLog vA vB sp).length_le, ↓reduceDIte, heq, ↓reduceIte]
  · simp only [hps, ↓reduceIte, mul_zero, PMF.map_apply, tsum_eq_zero_iff, ite_eq_right_iff]
    exact fun ⟨⟨_, s'⟩, _⟩ heq =>
      absurd ((extendRuns_eq_iff sp hsp vA vB s' _).mp (Prod.mk.inj heq).2.symm).2.2 hps

private theorem execPrefix_step (P : ROMKeyAgreement Query Digest Msg Key)
    {k : ℕ} {hk : k + 1 ≤ P.rounds} (H : Query → Digest)
    (T : Fin (k + 1) → Msg) (vA : PartyRun P false (k + 1) hk) (vB : PartyRun P true (k + 1) hk) :
    open scoped Classical in
    let sp := P.speaker ⟨k, hk⟩
    execPrefix P (k + 1) hk H (T, vA, vB) =
      execPrefix P k (Nat.le_of_succ_le hk) H (Fin.init T, vA.init, vB.init) *
        ProbComp.eval
          ((P.partyStep sp ⟨k, hk⟩ (activeState vA.init vB.init sp) (List.ofFn (Fin.init T))).runLog
            fun q => pure (H q))
          ((T (Fin.last k), activeState vA vB sp), (activeLastLog vA vB sp).entries) *
        (if activeState vA vB (!sp) = activeState vA.init vB.init (!sp) then 1 else 0) := by
  intro sp
  rw [execPrefix, PMF.bind_apply, tsum_eq_single (Fin.init T, vA.init, vB.init)
    fun ⟨T0, vA0, vB0⟩ hne => mul_eq_zero_of_right _
      (execPrefix_step_init_ne_zero H sp T0 vA0 vB0 T vA vB hne),
    mul_assoc, execPrefix_step_same_apply H sp rfl T vA vB]

private theorem prefix_apply_combine {A₀ B₀ L S₀ S₁ A B : Prop}
    {dAB₀ : Decidable (A₀ ∧ B₀)} {dL : Decidable L} {dS₀ : Decidable S₀}
    {dAB : Decidable (A ∧ B)} {dS₁ : Decidable S₁}
    (hS : S₀ ↔ S₁) (hAg : (A ∧ B) ↔ (A₀ ∧ B₀ ∧ L)) (u v x₀ x₁ : ℝ≥0∞) (hx : x₀ = x₁) :
    @ite ℝ≥0∞ (A₀ ∧ B₀) dAB₀ 1 0 * u * v * @ite ℝ≥0∞ L dL x₀ 0 * @ite ℝ≥0∞ S₀ dS₀ 1 0 =
      @ite ℝ≥0∞ (A ∧ B) dAB 1 0 * (u * x₁) * (v * @ite ℝ≥0∞ S₁ dS₁ 1 0) := by
  subst hx
  by_cases hAB : A₀ ∧ B₀
  · by_cases hL : L
    · have hAB' : A ∧ B := hAg.mpr ⟨hAB.1, hAB.2, hL⟩
      by_cases hS1 : S₁
      · simp only [hAB, hL, hAB', hS1, hS.mpr hS1, and_self, ↓reduceIte, one_mul, mul_one]
        exact mul_right_comm u v x₀
      · simp only [hAB, hL, hAB', hS1, hS.not.mpr hS1, ↓reduceIte, mul_zero]
    · have hAB' : ¬ (A ∧ B) := fun h => hL (hAg.mp h).2.2
      simp only [hAB, hL, hAB', ↓reduceIte, zero_mul, mul_zero]
  · have hAB' : ¬ (A ∧ B) := fun h => hAB ⟨(hAg.mp h).1, (hAg.mp h).2.1⟩
    simp only [hAB, hAB', ↓reduceIte, zero_mul]

/-- Exact pointwise formula for `execPrefix`: the oracle enters only through agreement indicators
with Alice's and Bob's logs, multiplying their independent intrinsic weights. -/
theorem execPrefix_apply (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq Msg]
    [DecidableEq P.StateA] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (H : Query → Digest)
    (T : Fin k → Msg) (vA : PartyRun P false k hk) (vB : PartyRun P true k hk) :
    open scoped Classical in
    execPrefix P k hk H (T, vA, vB) =
      (if roAgreesLog H vA.allLog ∧ roAgreesLog H vB.allLog then 1 else 0) *
        partyRunWeight P false k hk T vA * partyRunWeight P true k hk T vB := by
  induction k with
  | zero =>
    have hT : T = Fin.elim0 := funext fun i => i.elim0
    have hrun : ∀ (party : Bool) (v : PartyRun P party 0 hk),
        (v = ⟨fun _ => P.partyInit party, fun r => r.elim0⟩) ↔ v.state 0 = P.partyInit party :=
      fun party ⟨st, lg⟩ => ⟨fun h => by cases h; rfl, fun h => by
        simpa [PartyRun.mk.injEq] using
          ⟨funext fun i => by fin_cases i; exact h, funext fun i => i.elim0⟩⟩
    simp only [execPrefix, PMF.pure_apply, Prod.mk.injEq, hT, true_and, hrun,
      partyRunWeight, PartyRun.allLog, List.finRange_zero, List.flatMap_nil, roAgreesLog,
      List.not_mem_nil, false_implies, implies_true, and_self, ↓reduceIte, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, one_mul]
    by_cases ha : vA.state 0 = P.partyInit false <;>
      by_cases hb : vB.state 0 = P.partyInit true <;>
      simp only [ha, hb, and_self, and_false, false_and, ↓reduceIte, one_mul, zero_mul, mul_zero]
  | succ k ih =>
    have hAgA := vA.roAgreesLog_snoc_init H
    have hAgB := vB.roAgreesLog_snoc_init H
    rw [execPrefix_step P H T vA vB, ih (Nat.le_of_succ_le hk),
      partyRunWeight_succ, partyRunWeight_succ]
    cases hsp : P.speaker ⟨k, hk⟩ with
    | false =>
      rw [eval_runLog_apply_eq_intrinsicWeight]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hBnil := boundedLog_eq_nil_of_zero
        (by simp only [partyTurnBound, Fin.val_last, hsp, Bool.false_eq_true, ↓reduceIte])
        (vB.log (Fin.last k))
      refine prefix_apply_combine Iff.rfl ?_ _ _ _ _
        (congr_arg (fun d => @roIntrinsicWeight Query Digest _ _ _ d _ _ _) (Subsingleton.elim _ _))
      rw [hAgA, hAgB, hBnil]
      simp only [roAgreesLog, BoundedLog.nil, activeLastLog, List.not_mem_nil, false_implies,
        implies_true, and_true]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    | true =>
      rw [eval_runLog_apply_eq_intrinsicWeight]
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hAnil := boundedLog_eq_nil_of_zero
        (by simp only [partyTurnBound, Fin.val_last, hsp, Bool.true_eq_false, ↓reduceIte])
        (vA.log (Fin.last k))
      rw [mul_right_comm _ (partyRunWeight P false k (Nat.le_of_succ_le hk) (Fin.init T) vA.init)
        (partyRunWeight P true k (Nat.le_of_succ_le hk) (Fin.init T) vB.init)]
      refine (prefix_apply_combine Iff.rfl ?_ _ _ _ _
        (congr_arg (fun d => @roIntrinsicWeight Query Digest _ _ _ d _ _ _) (Subsingleton.elim _ _))
        ).trans (mul_right_comm _ _ _)
      rw [hAgA, hAgB, hAnil]
      simp only [roAgreesLog, BoundedLog.nil, activeLastLog, List.not_mem_nil, false_implies,
        implies_true, and_true]

/-! ### Full execution, KeyExchange bridge, and Disjoint-Run Factorization -/

/-- Joint distribution of `(H, T, vA, vB)` over a uniform random oracle for the first `k` turns. -/
@[expose] noncomputable def fullPrefixLaw (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (k : ℕ) (hk : k ≤ P.rounds) :
    PMF ((Query → Digest) × (Fin k → Msg) × PartyRun P false k hk × PartyRun P true k hk) :=
  (PMF.uniformOfFintype (Query → Digest)).bind fun H => (execPrefix P k hk H).map (H, ·)

/-- Real joint distribution of `(T, vA, vB)` under a uniform random oracle for a full run. -/
@[expose] noncomputable def jointFullLaw (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] :
    PMF ((Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl) :=
  (PMF.uniformOfFintype (Query → Digest)).bind fun H => execPrefix P P.rounds le_rfl H

/-- Real probability that Alice and Bob agree on the same key in a full ROM execution. -/
@[expose] noncomputable def agreementProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] : ℝ :=
  ((jointFullLaw P).toOuterMeasure
    {x | let (T, vA, vB) := x
      P.aliceKey vA.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T)}).toReal

/-- Bridge an interactive ROM key-agreement protocol to `Cslib.Crypto.KeyExchange`. -/
@[expose] noncomputable def toKeyExchange (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] :
    _root_.Cslib.Crypto.KeyExchange (List Msg) (fun _ => Key) where
  execute _ := (jointFullLaw P).map fun (T, vA, vB) =>
    { transcript := List.ofFn T
      aliceKey := P.aliceKey vA.lastState (List.ofFn T)
      bobKey := P.bobKey vB.lastState (List.ofFn T) }

/-- `toKeyExchange` is `KeyExchange.Correct` iff `agreementProb P = 1`. -/
theorem toKeyExchange_correct_iff (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] :
    P.toKeyExchange.Correct ↔ P.agreementProb = 1 := by
  let S : Set ((Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl) :=
    {x | let (T, vA, vB) := x
      P.aliceKey vA.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T)}
  have hiff : P.toKeyExchange.Correct ↔ (jointFullLaw P).toOuterMeasure Sᶜ = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    simp only [_root_.Cslib.Crypto.KeyExchange.Correct, toKeyExchange, PMF.mem_support_map_iff,
      Set.mem_compl_iff, Set.mem_ofPred_eq, S]
    constructor
    · intro h ⟨T, vA, vB⟩ hmem hx; exact hx (h 0 _ ⟨(T, vA, vB), hmem, rfl⟩)
    · rintro h _ _ ⟨⟨T, vA, vB⟩, hmem, rfl⟩; by_contra hne; exact h hmem hne
  rw [hiff, agreementProb]
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (jointFullLaw P) S
  constructor
  · intro h0; rw [h0, ENNReal.toReal_zero, add_zero] at hadd; exact hadd
  · intro h1
    rw [h1] at hadd
    exact ((ENNReal.toReal_eq_zero_iff _).mp
      (add_left_cancel (hadd.trans (add_zero 1).symm))).resolve_right
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)

/-- Independent consistent weight `P_party(v | E_tab)` on transcript `T` under `complete E`. -/
@[expose] noncomputable def partyIndepWeight (P : ROMKeyAgreement Query Digest Msg Key)
    (party : Bool) [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [DecidableEq Digest] [DecidableEq Msg] [DecidableEq (P.partyState party)]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest)
    (T : Fin k → Msg) (v : PartyRun P party k hk) : ℝ :=
  (partyRunWeight P party k hk T v).toReal *
    ((Cslib.RandomOracle.complete (Function.const Query (PMF.uniformOfFintype Digest))
        E).toOuterMeasure
      {H | roAgreesLog H v.allLog}).toReal

/-- Real joint probability of `(T, vA, vB)` together with `roAgreesCache H E`. -/
@[expose] noncomputable def realRunWithCacheProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest)
    (T : Fin k → Msg) (vA : PartyRun P false k hk) (vB : PartyRun P true k hk) : ℝ :=
  ((fullPrefixLaw P k hk).toOuterMeasure
    {x | let (H, y) := x; roAgreesCache H E ∧ y = (T, vA, vB)}).toReal

/-- Expand `realRunWithCacheProb` at prefix length `k` into a finite sum over agreeing
oracles `H`. -/
theorem realRunWithCacheProb_eq_sum_H (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Finite Msg] [Finite P.StateA] [Finite P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg) (E : ROCache Query Digest)
    (vA : PartyRun P false k hk) (vB : PartyRun P true k hk) :
    realRunWithCacheProb P k hk E T_k vA vB =
      ∑ H : Query → Digest,
        open Classical in
        if roAgreesCache H E then (fullPrefixLaw P k hk (H, T_k, vA, vB)).toReal
          else 0 := by
  classical
  have := Fintype.ofFinite Msg
  have := Fintype.ofFinite P.StateA
  have := Fintype.ofFinite P.StateB
  unfold realRunWithCacheProb
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_eq_single (T_k, vA, vB)
    (fun _ _ hy => by simp only [Set.mem_ofPred_eq, hy, and_false, ↓reduceIte])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Set.mem_ofPred_eq, and_true]

private theorem realRunWithCacheProb_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [DecidableEq P.StateA] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest)
    (T : Fin k → Msg) (vA : PartyRun P false k hk) (vB : PartyRun P true k hk) :
    realRunWithCacheProb P k hk E T vA vB =
      (partyRunWeight P false k hk T vA).toReal * (partyRunWeight P true k hk T vB).toReal *
        ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure
          {H | roAgreesLog H vA.allLog ∧ roAgreesLog H vB.allLog ∧ roAgreesCache H E}).toReal := by
  classical
  unfold realRunWithCacheProb fullPrefixLaw
  have hmeas : ((PMF.uniformOfFintype (Query → Digest)).bind fun H =>
        (execPrefix P k hk H).map (H, ·)).toOuterMeasure
        {x | let (H, y) := x; roAgreesCache H E ∧ y = (T, vA, vB)} =
      (∑ H : Query → Digest,
        if roAgreesLog H vA.allLog ∧ roAgreesLog H vB.allLog ∧ roAgreesCache H E then
          PMF.uniformOfFintype (Query → Digest) H else 0) *
        (partyRunWeight P false k hk T vA * partyRunWeight P true k hk T vB) := by
    rw [PMF.toOuterMeasure_apply, tsum_prod', tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [tsum_eq_single (T, vA, vB)
      (fun x hx => by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx, and_false, ↓reduceIte])]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, and_true,
      Cslib.Probability.PMF.bind_map_prodMk_apply, execPrefix_apply]
    by_cases h : roAgreesLog H vA.allLog ∧ roAgreesLog H vB.allLog ∧ roAgreesCache H E
    · simp only [h, and_self, ↓reduceIte, one_mul]
    · by_cases hE : roAgreesCache H E
      · have hAB : ¬ (roAgreesLog H vA.allLog ∧ roAgreesLog H vB.allLog) := fun hab =>
          h ⟨hab.1, hab.2, hE⟩
        simp only [hE, and_true, hAB, ↓reduceIte, zero_mul, mul_zero]
      · simp only [hE, and_false, ↓reduceIte, zero_mul]
  rw [hmeas, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sum fun _ _ => by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top],
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal, mul_comm]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun H _ => by
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> simp only [ENNReal.toReal_zero])

/-- **Disjoint-Run Factorization Lemma** (intermediate step toward issue #13735;
[ImpagliazzoRudich1989], [BarakMahmoody2009]): for every pair of runs `(vA, vB)` whose query
intersection is covered by Eve's cache (`vA.queries ∩ vB.queries ⊆ roCacheDom E`), the joint
probability factors as `Pr[E_tab] * P_A(vA | E_tab) * P_B(vB | E_tab)`. -/
theorem posterior_eq_prod_on_disjoint (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [DecidableEq P.StateA] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest)
    (T : Fin k → Msg) (vA : PartyRun P false k hk) (vB : PartyRun P true k hk)
    (hdisj : ¬ HasIntersection vA.queries vB.queries (roCacheDom E)) :
    realRunWithCacheProb P k hk E T vA vB =
      ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure {H | roAgreesCache H E}).toReal *
        partyIndepWeight P false k hk E T vA * partyIndepWeight P true k hk E T vB := by
  have hsub : roLogQueries vA.allLog ∩ roLogQueries vB.allLog ⊆ roCacheDom E :=
    (not_hasIntersection_iff_inter_subset _ _ _).mp hdisj
  rw [realRunWithCacheProb_eq, roAgreesLog_prod_factorization E vA.allLog vB.allLog hsub,
    partyIndepWeight, partyIndepWeight,
    mul_mul_mul_comm (partyRunWeight P false k hk T vA).toReal,
    mul_left_comm (partyRunWeight P false k hk T vA).toReal]

/-! ### Key-Recovery Inequality from Disjoint-Run Factorization -/

private theorem key_recovery_step_b {α K : Type*} [Fintype α] [DecidableEq K]
    (w : α → ℝ) (u : ℝ) (p : α → ℝ) (D : α → Prop) [∀ a, Decidable (D a)]
    (kA : α → K) (kB : K)
    (hw : ∀ a, 0 ≤ w a) (hu : 0 ≤ u) (hp : ∀ a, 0 ≤ p a)
    (hprod : ∀ a, D a → p a = w a * u) :
    let aTot := ∑ a, w a
    let pB := ∑ a, p a
    (∑ a, if kA a = kB then p a else 0) ≤
      (if aTot = 0 then 0 else (∑ a', if kA a' = kB then w a' else 0) / aTot) * pB +
      (∑ a, if ¬ D a then p a else 0) +
      (if aTot = 0 then 0 else (∑ a', if ¬ D a' then w a' else 0) / aTot) * pB := by
  intro aTot pB
  have hsplit : (∑ a, if kA a = kB then p a else 0) ≤
      (∑ a, if D a ∧ kA a = kB then w a else 0) * u + (∑ a, if ¬ D a then p a else 0) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => by
      by_cases hD : D a <;> by_cases hk : kA a = kB <;>
        simp only [hD, hk, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
          ↓reduceIte, add_zero, zero_add, zero_mul, hprod, hp, le_rfl]
  by_cases ha0 : aTot = 0
  · have hw0 : ∀ a, w a = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hw x).mp ha0 a (Finset.mem_univ a)
    simp only [ha0, ↓reduceIte, zero_mul, zero_add, add_zero]
    exact hsplit.trans_eq (by simp only [hw0, ite_self, Finset.sum_const_zero, zero_mul, zero_add])
  · have haPos : 0 < aTot := lt_of_le_of_ne (Finset.sum_nonneg fun a _ => hw a) (Ne.symm ha0)
    let WD := ∑ a, if D a then w a else 0
    let WI := ∑ a, if ¬ D a then w a else 0
    let Wmatch := ∑ a, if kA a = kB then w a else 0
    let WmatchD := ∑ a, if D a ∧ kA a = kB then w a else 0
    have hnn : ∀ (Q : α → Prop) [DecidablePred Q], 0 ≤ ∑ a, if Q a then w a else 0 := fun _ =>
      Finset.sum_nonneg fun a _ => by split_ifs <;> [exact hw a; exact le_rfl]
    have hle : ∀ (P₁ P₂ : α → Prop) [DecidablePred P₁] [DecidablePred P₂], (∀ a, P₁ a → P₂ a) →
        (∑ a, if P₁ a then w a else 0) ≤ ∑ a, if P₂ a then w a else 0 := fun P₁ _ _ _ h =>
      Finset.sum_le_sum fun a _ => by
        by_cases h1 : P₁ a
        · simp only [h1, h a h1, ↓reduceIte, le_rfl]
        · split_ifs <;> [exact hw a; exact le_rfl]
    have hsumD : aTot = WD + WI := (Finset.sum_add_distrib.symm.trans
      (Finset.sum_congr rfl fun a _ => by
        by_cases hD : D a <;>
          simp only [hD, not_true_eq_false, not_false_eq_true, ↓reduceIte,
            add_zero, zero_add])).symm
    have hmain : WmatchD * u ≤ (Wmatch / aTot) * pB + (WI / aTot) * pB := by
      rw [← add_mul, ← add_div, div_mul_eq_mul_div, le_div_iff₀ haPos, mul_comm]
      calc aTot * (WmatchD * u) = WD * (WmatchD * u) + WI * (WmatchD * u) := by rw [hsumD, add_mul]
        _ ≤ WD * (Wmatch * u) + WI * (WD * u) := add_le_add
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (hle _ _ fun _ h => h.2) hu) (hnn D))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (hle _ _ fun _ h => h.1) hu) (hnn fun a => ¬ D a))
        _ = (Wmatch + WI) * (WD * u) := by rw [add_mul, mul_left_comm WD Wmatch u]
        _ ≤ (Wmatch + WI) * pB := mul_le_mul_of_nonneg_left (by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun a _ => by
              by_cases hD : D a <;> simp only [hD, ↓reduceIte, zero_mul, hprod, hp, le_rfl])
            (add_nonneg (hnn _) (hnn _))
    simp only [ha0, ↓reduceIte]
    exact hsplit.trans ((add_le_add hmain le_rfl).trans_eq (add_right_comm _ _ _))

/-- Total independent Alice weight `a_tot(T, E)` for a full execution consistent with `(T, E)`. -/
@[expose] noncomputable def aliceIndepTotal (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    (E : ROCache Query Digest) (T : Fin P.rounds → Msg) : ℝ :=
  ∑ vA : PartyRun P false P.rounds le_rfl, partyIndepWeight P false P.rounds le_rfl E T vA

/-- Alice's independent consistent posterior weight `a(T, E, k) / a_tot(T, E)` on key `k`. -/
@[expose] noncomputable def alicePosteriorKeyProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [DecidableEq Key]
    (E : ROCache Query Digest) (T : Fin P.rounds → Msg) (k : Key) : ℝ :=
  let aTot := aliceIndepTotal P E T
  if aTot = 0 then 0 else
    (∑ vA : PartyRun P false P.rounds le_rfl,
      if P.aliceKey vA.lastState (List.ofFn T) = k then
        partyIndepWeight P false P.rounds le_rfl E T vA
      else 0) / aTot

/-- Conditional independent-intersection probability given `(T, E)` and Bob's run `vB`. -/
@[expose] noncomputable def indepIntersectionCondProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    (E : ROCache Query Digest) (T : Fin P.rounds → Msg) (vB : PartyRun P true P.rounds le_rfl) :
    ℝ :=
  let aTot := aliceIndepTotal P E T
  if aTot = 0 then 0 else
    (∑ vA' : PartyRun P false P.rounds le_rfl,
      if HasIntersection vA'.queries vB.queries (roCacheDom E) then
        partyIndepWeight P false P.rounds le_rfl E T vA'
      else 0) / aTot

private theorem eve_fiber_decomp (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (eveCache : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest)
    (eveValid : (Fin P.rounds → Msg) → ROCache Query Digest → Prop)
    (heve : ∀ H T E, eveCache H T = E ↔ eveValid T E ∧ roAgreesCache H E)
    (f : (Fin P.rounds → Msg) → ROCache Query Digest →
      PartyRun P false P.rounds le_rfl → PartyRun P true P.rounds le_rfl → ℝ) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, let (H, T, vA, vB) := x; (μ (H, T, vA, vB)).toReal * f T (eveCache H T) vA vB) =
      ∑ T : Fin P.rounds → Msg, ∑ E : ROCache Query Digest,
        if eveValid T E then
          ∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB * f T E vA vB
        else 0 := by
  classical
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  refine (Finset.sum_congr rfl fun H _ =>
    (ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ (eveCache H T)) h).symm.trans
      (Finset.sum_ite_eq Finset.univ (eveCache H T) fun E =>
        ∑ vA, ∑ vB, (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal *
          f T E vA vB).symm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => ?_
  by_cases hv : eveValid T E
  · simp only [hv, ↓reduceIte]
    simp_rw [realRunWithCacheProb_eq_sum_H P P.rounds le_rfl T E, Finset.sum_mul]
    conv_rhs =>
      enter [2, vA]
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases h : eveCache H T = E
    · simp only [h, ((heve H T E).mp h).2, ↓reduceIte]
    · simp only [h, show ¬ roAgreesCache H E from fun ha => h ((heve H T E).mpr ⟨hv, ha⟩),
        ↓reduceIte, zero_mul, Finset.sum_const_zero]
  · simp only [hv, ↓reduceIte]
    exact Finset.sum_eq_zero fun H _ => ite_eq_right fun h => absurd ((heve H T E).mp h).1 hv

/-- Per-fiber key-recovery inequality on `(T, E)`: Alice-Bob agreement on `(T, E)` is bounded by
Eve's posterior recovery plus the real and independent intersection probabilities. -/
theorem eve_fiber_recovery_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB] [DecidableEq Key]
    (T : Fin P.rounds → Msg) (E : ROCache Query Digest) :
    (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
      if P.aliceKey vA.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T)
      then 1 else 0) ≤
    (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
      alicePosteriorKeyProb P E T (P.bobKey vB.lastState (List.ofFn T))) +
    (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
      if HasIntersection vA.queries vB.queries (roCacheDom E) then 1 else 0) +
    (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
      indepIntersectionCondProb P E T vB) := by
  classical
  let cE := ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure {H | roAgreesCache H E}).toReal
  let w := fun vA => partyIndepWeight P false P.rounds le_rfl E T vA
  let p := fun vA vB => realRunWithCacheProb P P.rounds le_rfl E T vA vB
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    fun (vB : PartyRun P true P.rounds le_rfl) _ =>
    key_recovery_step_b w (cE * partyIndepWeight P true P.rounds le_rfl E T vB) (fun vA => p vA vB)
      (fun vA => ¬ HasIntersection vA.queries vB.queries (roCacheDom E))
      (fun vA => P.aliceKey vA.lastState (List.ofFn T)) (P.bobKey vB.lastState (List.ofFn T))
      (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      (fun _ => ENNReal.toReal_nonneg) (fun vA hD => by
        dsimp only [p, w, cE]
        exact (posterior_eq_prod_on_disjoint P P.rounds le_rfl E T vA vB hD).trans
          (by rw [mul_comm cE, mul_assoc]))
  simp only [Finset.sum_add_distrib, not_not, mul_ite, mul_one, mul_zero] at hsum ⊢
  rw [Finset.sum_comm (f := fun vA vB => if _ = _ then p vA vB else 0),
    Finset.sum_comm (f := fun vA vB => if HasIntersection _ _ _ then p vA vB else 0),
    Finset.sum_comm (f := fun vA vB => p vA vB * alicePosteriorKeyProb P E T _),
    Finset.sum_comm (f := fun vA vB => p vA vB * indepIntersectionCondProb P E T vB)]
  refine hsum.trans_eq (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ rfl) ?_) <;>
    exact Finset.sum_congr rfl fun vB _ => (mul_comm _ _).trans (Finset.sum_mul _ _ _)

/-- Rewrites `P.agreementProb` as a full-space sum over `fullPrefixLaw P P.rounds le_rfl`. -/
theorem agreementProb_eq_fullPrefixLaw_sum (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB] [DecidableEq Key] :
    let μ := fullPrefixLaw P P.rounds le_rfl
    P.agreementProb = ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      (μ (H, T, vA, vB)).toReal *
        if P.aliceKey vA.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T)
        then 1 else 0 := by
  classical
  intro μ
  have hmap : μ.map Prod.snd = jointFullLaw P := by
    simp only [μ, fullPrefixLaw, jointFullLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact congr_arg _ (funext fun H => PMF.map_id _)
  rw [agreementProb, ← hmap, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  exact Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    split_ifs <;> simp only [mul_one, mul_zero]

/-- **Key-Recovery Inequality** (intermediate step toward issue #13735;
[ImpagliazzoRudich1989], [BarakMahmoody2009]): for any eavesdropper producing a deterministic cache
`eveCache H T` determined by `(T, H)` via `eveCache H T = E ↔ eveValid T E ∧ roAgreesCache H E`,
sampling `k_E` from Alice's independent consistent posterior `a(T, E, k) / a_tot(T, E)` satisfies
`Pr[k_E = k_B] ≥ P.agreementProb - Pr_real[HasIntersection] - Pr_indep[HasIntersection]`. -/
theorem eve_key_recovery_ge (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (eveCache : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest)
    (eveValid : (Fin P.rounds → Msg) → ROCache Query Digest → Prop)
    (heve : ∀ H T E, eveCache H T = E ↔ eveValid T E ∧ roAgreesCache H E) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    let prEve := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      (μ (H, T, vA, vB)).toReal *
        alicePosteriorKeyProb P (eveCache H T) T (P.bobKey vB.lastState (List.ofFn T))
    let prIntReal := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      (μ (H, T, vA, vB)).toReal *
        (if HasIntersection vA.queries vB.queries (roCacheDom (eveCache H T)) then 1 else 0)
    let prIntIndep := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      (μ (H, T, vA, vB)).toReal * indepIntersectionCondProb P (eveCache H T) T vB
    prEve ≥ P.agreementProb - prIntReal - prIntIndep := by
  classical
  intro μ prEve prIntReal prIntIndep
  refine sub_le_iff_le_add.mpr (sub_le_iff_le_add.mpr ((?_ : P.agreementProb ≤ _).trans_eq
    (add_right_comm _ _ _)))
  rw [agreementProb_eq_fullPrefixLaw_sum P]
  dsimp only [prEve, prIntReal, prIntIndep, μ]
  rw [eve_fiber_decomp P eveCache eveValid heve (fun T _ vA vB =>
      if P.aliceKey vA.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T) then 1 else 0),
    eve_fiber_decomp P eveCache eveValid heve
      (fun T E _ vB => alicePosteriorKeyProb P E T (P.bobKey vB.lastState (List.ofFn T))),
    eve_fiber_decomp P eveCache eveValid heve (fun _ E vA vB =>
      if HasIntersection vA.queries vB.queries (roCacheDom E) then 1 else 0),
    eve_fiber_decomp P eveCache eveValid heve
      (fun T E _ vB => indepIntersectionCondProb P E T vB),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun E _ => ?_
  by_cases hv : eveValid T E
  · simp only [hv, ↓reduceIte]
    exact eve_fiber_recovery_le P T E
  · simp only [hv, ↓reduceIte, add_zero, le_rfl]

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
