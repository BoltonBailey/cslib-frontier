/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.Model

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Generic Adaptive Eavesdropper Framework and Potential Bound

This module provides Layer 2 adaptive-eavesdropper infrastructure in the random-oracle
key-agreement model (`ROMKeyAgreement`), stepping toward the Impagliazzo–Rudich / Barak–Mahmoody
key-exchange separation attacks tracked at
https://github.com/cslib-community/cslib-frontier/issues/13735. Citations to
`[ImpagliazzoRudich1989]` and `[BarakMahmoody2009]` reflect bibliographic metadata only
(`references.bib`); the full texts were not locally inspected, and all bounds here are intermediate
Layer 2 tools rather than the full general-protocol endpoint.

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.truncateTranscript`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.PartyRun.truncate`: prefix truncation for
  interactive transcripts and local party traces.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.evePhaseLoop`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.evePhaseValid`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.evePrefixCache`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.evePrefixValid`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eveMultiRoundCache`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eveMultiRoundValid`: finite-fuel
  deterministic adaptive query loops, multi-round oracle caches, and reachability predicates.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.evePhaseOracleComp`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.evePrefixOracleComp`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eveTruncatedOracleComp`: budget-capped
  `ProbOracleComp` realization of adaptive multi-round eavesdropping.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.realPrefixCacheProb`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.realPrefixQueryProb`: prefix-fiber
  probabilities conditioned on `(T_k, E)`.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.PartyRun.truncate_queries_subset`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.map_truncate_execPrefix`: prefix
  query containment and marginalization of `execPrefix` under prefix truncation.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.evePhaseLoop_dom_subset`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.evePhaseLoop_halted`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.evePrefixCache_eq_iff`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eveMultiRoundCache_eq_iff`: exact
  oracle-consistency characterization and halting properties of multi-round adaptive Eve outputs.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eveTruncatedOracleComp_isQueryBounded`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eveTruncatedOracleComp_eq_of_card_le`:
  strict `IsQueryBounded` certification and exact agreement below the query budget.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.evePhaseLoop_stopping_and_le`:
  single-phase stopping-time bound `lam * Pr[S E'] ≤ Pr[Bad ∧ S E']` on a prefix fiber for the
  final cache `E'` of `evePhaseLoop`, given a per-extension conditional lower bound on `Bad`.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.evePrefix_expectation_le_of_fiber`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.adaptiveEve_expected_queries_le`:
  potential-function expected-query upper bound `P.totalBudget / δ`.

## References

* [R. Impagliazzo, S. Rudich, *Limits on the Provable Consequences of One-Way
  Permutations*][ImpagliazzoRudich1989], STOC 1989, 44–61.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

namespace ROMKeyAgreement

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal

variable {Query Digest Msg Key : Type}

/-! ### Prefix Truncation and Marginalization -/

/-- Truncate a length-`n` transcript to its length-`k` prefix. -/
@[expose] def truncateTranscript {k n : ℕ} (hk : k ≤ n) (T : Fin n → Msg) : Fin k → Msg :=
  fun r => T ⟨r.val, lt_of_lt_of_le r.isLt hk⟩

/-- Truncate an `m`-round `PartyRun` to its length-`k` prefix. -/
@[expose] def PartyRun.truncate {P : ROMKeyAgreement Query Digest Msg Key} {party : Bool}
    {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ P.rounds) (v : PartyRun P party m hm) :
    PartyRun P party k (hkm.trans hm) where
  state i := v.state ⟨i.val, by omega⟩
  log r := v.log ⟨r.val, lt_of_lt_of_le r.isLt hkm⟩

/-- Truncating `v.snoc s' L` back by one turn recovers `v`. -/
theorem PartyRun.truncate_snoc {P : ROMKeyAgreement Query Digest Msg Key} {party : Bool}
    {k : ℕ} {hk : k + 1 ≤ P.rounds}
    (v : PartyRun P party k (Nat.le_of_succ_le hk)) (s' : P.partyState party)
    (L : BoundedLog Query Digest (P.partyTurnBound party ⟨k, hk⟩)) :
    (v.snoc s' L).truncate (Nat.le_succ k) hk = v := by
  cases v
  simp only [PartyRun.truncate, PartyRun.snoc]
  refine congrArg₂ PartyRun.mk (funext fun i => ?_) (funext fun r => ?_)
  · exact Fin.snoc_castSucc (α := fun _ : Fin (k + 1 + 1) => P.partyState party) s' _ i
  · exact Fin.snoc_castSucc
      (α := fun r : Fin (k + 1) =>
        BoundedLog Query Digest (P.partyTurnBound party ⟨r.val, lt_of_lt_of_le r.isLt hk⟩))
      L _ r

/-- One-step projection of `execPrefix (k + 1)` recovers `execPrefix k`. -/
private theorem map_init_execPrefix (P : ROMKeyAgreement Query Digest Msg Key)
    {k : ℕ} (hk : k + 1 ≤ P.rounds) (H : Query → Digest) :
    (execPrefix P (k + 1) hk H).map
        (fun (T, vA, vB) =>
          (Fin.init T, vA.truncate (Nat.le_succ k) hk, vB.truncate (Nat.le_succ k) hk)) =
      execPrefix P k (Nat.le_of_succ_le hk) H := by
  rw [execPrefix, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (execPrefix P k (Nat.le_of_succ_le hk) H)]
  refine congrArg (PMF.bind _) (funext fun ⟨T, vA, vB⟩ => ?_)
  dsimp only
  rw [PMF.map_comp]
  have htr : ∀ (sp : Bool) (s' : P.partyState sp)
      (L : BoundedLog Query Digest (P.partyTurnBound sp ⟨k, hk⟩)),
      (extendRuns vA vB sp s' L).1.truncate (Nat.le_succ k) hk = vA ∧
      (extendRuns vA vB sp s' L).2.truncate (Nat.le_succ k) hk = vB := fun sp _ _ => by
    cases sp <;> simp only [extendRuns, PartyRun.truncate_snoc, and_self]
  exact (congrArg (PMF.map · _) (funext fun ⟨⟨m, s'⟩, raw⟩ =>
    Prod.ext (Fin.init_snoc (α := fun _ : Fin (k + 1) => Msg) m T)
      (Prod.ext (htr _ s' _).1 (htr _ s' _).2))).trans (PMF.map_const _ _)

/-- Truncating `execPrefix m` down to length `k ≤ m` equals `execPrefix k`. -/
theorem map_truncate_execPrefix (P : ROMKeyAgreement Query Digest Msg Key)
    {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ P.rounds) (H : Query → Digest) :
    (execPrefix P m hm H).map
      (fun (T, vA, vB) =>
        (truncateTranscript hkm T, vA.truncate hkm hm, vB.truncate hkm hm)) =
      execPrefix P k (hkm.trans hm) H := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkm
    exact (congrArg (PMF.map · _) (funext fun ⟨_, _, _⟩ => rfl)).trans (PMF.map_id _)
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact (congrArg (PMF.map · _) (funext fun ⟨_, _, _⟩ => rfl)).trans (PMF.map_id _)
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      exact (congrArg (PMF.map · _) (funext fun ⟨_, _, _⟩ => rfl)).trans
        ((PMF.map_comp ..).symm.trans (by
          rw [map_init_execPrefix, ih hkm' (Nat.le_of_succ_le hm)]))

/-- Prefix queries of `party` are a subset of its full-execution queries. -/
theorem PartyRun.truncate_queries_subset {P : ROMKeyAgreement Query Digest Msg Key} {party : Bool}
    [DecidableEq Query] {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ P.rounds)
    (v : PartyRun P party m hm) :
    (v.truncate hkm hm).queries ⊆ v.queries := by
  intro x hx
  simp only [PartyRun.queries, roLogQueries, PartyRun.allLog, PartyRun.truncate,
    List.mem_toFinset, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hx ⊢
  rcases hx with ⟨e, ⟨r, he⟩, rfl⟩
  exact ⟨e, ⟨⟨r.val, lt_of_lt_of_le r.isLt hkm⟩, he⟩, rfl⟩

/-! ### Logged-Execution Helpers for `Cslib.ProbOracleComp.runLog` -/

/-- `runLog` on `pure` against a deterministic oracle `H` produces an empty query log. -/
theorem eval_runLog_pure {α : Type} (H : Query → Digest) (a : α) :
    ProbComp.eval ((pure a : ProbOracleComp (ROSpec Query Digest) α).runLog
      fun q => pure (H q)) = PMF.pure (a, []) := by
  simp [ProbOracleComp.runLog]

/-- `runLog` on a single query against deterministic `H` logs `(q, H q)`. -/
private theorem eval_runLog_query (H : Query → Digest) (q : Query) :
    ProbComp.eval
        ((ProbOracleComp.query q : ProbOracleComp (ROSpec Query Digest) Digest).runLog
          fun q => pure (H q)) =
      PMF.pure (H q, [(q, H q)]) := by
  simp [ProbOracleComp.runLog, StateT.run]

/-- `runLog` on a bind mapped to `Prod.fst` forgets the query log cleanly. -/
theorem eval_runLog_bind_map_fst {α β : Type} (H : Query → Digest)
    (p : ProbOracleComp (ROSpec Query Digest) α)
    (f : α → ProbOracleComp (ROSpec Query Digest) β) :
    (ProbComp.eval ((p >>= f).runLog fun q => pure (H q))).map Prod.fst =
      (ProbComp.eval (p.runLog fun q => pure (H q))).bind fun (a, _) =>
        (ProbComp.eval ((f a).runLog fun q => pure (H q))).map Prod.fst := by
  simp only [ProbOracleComp.runLog, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
    PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨a, l1⟩ => ?_)
  have h := congrArg (PMF.map Prod.fst) <| ProbOracleComp.runWith_map_state
    (fun q s => ProbComp.eval ((fun r => (r, s ++ [(q, r)])) <$> pure (H q)))
    (fun q s => ProbComp.eval ((fun r => (r, s ++ [(q, r)])) <$> pure (H q)))
    (l1 ++ ·) (fun q s => by simp [List.append_assoc]) (f a) []
  simpa only [PMF.map_comp, Function.comp_def, List.append_nil] using h.symm

/-! ### Generic Deterministic Adaptive Eavesdropper Framework -/

/-- Run a deterministic query-picker `pick` for at most `fuel` oracle queries against `H`. -/
@[expose] def evePhaseLoop [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) (H : Query → Digest) :
    ℕ → ROCache Query Digest → ROCache Query Digest
  | 0, E => E
  | fuel + 1, E =>
      match pick E with
      | none => E
      | some x =>
          if E x = none then
            evePhaseLoop pick H fuel (Function.update E x (some (H x)))
          else E

/-- Predicate certifying that `E` is a reachable terminal cache of
`evePhaseLoop pick _ fuel E0`. -/
@[expose] def evePhaseValid [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) :
    ℕ → ROCache Query Digest → ROCache Query Digest → Prop
  | 0, E0, E => E = E0
  | fuel + 1, E0, E =>
      match pick E0 with
      | none => E = E0
      | some x =>
          if E0 x = none then
            ∃ d : Digest, E x = some d ∧
              evePhaseValid pick fuel (Function.update E0 x (some d)) E
          else E = E0

/-- Updating a cache at `x` with `some d` inserts `x` into `roCacheDom`. -/
private theorem roCacheDom_update_some [Fintype Query] [DecidableEq Query]
    (E : ROCache Query Digest) (x : Query) (d : Digest) :
    roCacheDom (Function.update E x (some d)) = insert x (roCacheDom E) := by
  ext z
  simp only [roCacheDom, mem_filter, mem_univ, true_and, mem_insert]
  rcases eq_or_ne z x with rfl | hne
  · simp
  · simp [hne]

/-- Updating an `H`-consistent cache with `H x` preserves oracle agreement. -/
private theorem roAgreesCache_update [DecidableEq Query]
    (H : Query → Digest) (E : ROCache Query Digest) (x : Query) (hE : roAgreesCache H E) :
    roAgreesCache H (Function.update E x (some (H x))) := by
  intro y d hy
  rcases eq_or_ne y x with rfl | hne
  · simp only [Function.update_self, Option.some.injEq] at hy; exact hy
  · rw [Function.update_of_ne hne] at hy; exact hE y d hy

/-- `evePhaseLoop` only grows the domain of the cache. -/
theorem evePhaseLoop_dom_subset [Fintype Query] [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) (H : Query → Digest)
    (fuel : ℕ) (E0 : ROCache Query Digest) :
    roCacheDom E0 ⊆ roCacheDom (evePhaseLoop pick H fuel E0) := by
  induction fuel generalizing E0 with
  | zero => exact Subset.rfl
  | succ fuel ih =>
    simp only [evePhaseLoop]
    cases pick E0 with
    | none => exact Subset.rfl
    | some x =>
      by_cases hx : E0 x = none
      · simp only [hx, ↓reduceIte]
        exact (Finset.subset_insert x _).trans
          (by rw [← roCacheDom_update_some]; exact ih _)
      · simp only [hx, ↓reduceIte]; exact Subset.rfl

/-- `evePhaseValid` preserves every entry already fixed in `E0`. -/
theorem evePhaseValid_preserves [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) (fuel : ℕ) (E0 E : ROCache Query Digest)
    (hv : evePhaseValid pick fuel E0 E) :
    ∀ x d, E0 x = some d → E x = some d := by
  induction fuel generalizing E0 with
  | zero => intro x d h; rw [hv]; exact h
  | succ fuel ih =>
    simp only [evePhaseValid] at hv
    cases hp : pick E0 with
    | none => rw [hp] at hv; intro x d h; rw [hv]; exact h
    | some y =>
      rw [hp] at hv
      by_cases hy : E0 y = none
      · simp only [hy, ↓reduceIte] at hv
        rcases hv with ⟨_, _, hv'⟩
        intro x d hx
        have hne : x ≠ y := fun hxy => by rw [hxy] at hx; simp [hy] at hx
        exact ih _ hv' x d (by simpa [Function.update_of_ne hne] using hx)
      · simp only [hy, ↓reduceIte] at hv
        intro x d h; rw [hv]; exact h

/-- Exact characterization of `evePhaseLoop` outputs via `evePhaseValid` and oracle agreement. -/
theorem evePhaseLoop_eq_iff [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) (H : Query → Digest)
    (fuel : ℕ) (E0 E : ROCache Query Digest) (h0 : roAgreesCache H E0) :
    evePhaseLoop pick H fuel E0 = E ↔ evePhaseValid pick fuel E0 E ∧ roAgreesCache H E := by
  induction fuel generalizing E0 with
  | zero =>
    simp only [evePhaseLoop, evePhaseValid]
    exact ⟨fun h => ⟨h.symm, h ▸ h0⟩, fun ⟨h, _⟩ => h.symm⟩
  | succ fuel ih =>
    simp only [evePhaseLoop, evePhaseValid]
    cases pick E0 with
    | none => exact ⟨fun h => ⟨h.symm, h ▸ h0⟩, fun ⟨h, _⟩ => h.symm⟩
    | some x =>
      by_cases hx : E0 x = none
      · simp only [hx, ↓reduceIte]
        have hupd := roAgreesCache_update H E0 x h0
        constructor
        · intro heq
          have ⟨hv, hag⟩ := (ih _ hupd).mp heq
          exact ⟨⟨H x, evePhaseValid_preserves pick fuel _ E hv x (H x) (by simp), hv⟩, hag⟩
        · rintro ⟨⟨d, hEx, hv⟩, hag⟩
          have hd : H x = d := hag x d hEx
          subst hd
          exact (ih _ hupd).mpr ⟨hv, hag⟩
      · simp only [hx, ↓reduceIte]
        exact ⟨fun h => ⟨h.symm, h ▸ h0⟩, fun ⟨h, _⟩ => h.symm⟩

/-- With `fuel ≥ Fintype.card Query - (roCacheDom E0).card`, `evePhaseLoop` halts only at a
fixed point where `pick` returns `none` or an already-cached query. -/
theorem evePhaseLoop_halted [Fintype Query] [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) (H : Query → Digest)
    (fuel : ℕ) (E0 : ROCache Query Digest)
    (hfuel : Fintype.card Query - (roCacheDom E0).card ≤ fuel) :
    let E := evePhaseLoop pick H fuel E0
    ∀ x, pick E = some x → E x ≠ none := by
  induction fuel generalizing E0 with
  | zero =>
    intro E x _
    have hcard : (roCacheDom E0).card = Fintype.card Query :=
      le_antisymm (Finset.card_le_univ _) (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hfuel))
    have hx : x ∈ roCacheDom E0 := (Finset.eq_univ_of_card _ hcard) ▸ Finset.mem_univ x
    simpa [E, evePhaseLoop, roCacheDom, Option.isSome_iff_ne_none] using hx
  | succ fuel ih =>
    simp only [evePhaseLoop]
    cases hp : pick E0 with
    | none => intro x hx; simp [hp] at hx
    | some y =>
      by_cases hy : E0 y = none
      · simp only [hy, ↓reduceIte]
        have hnotmem : y ∉ roCacheDom E0 := by simp [roCacheDom, hy]
        have hcard' : (roCacheDom (Function.update E0 y (some (H y)))).card =
            (roCacheDom E0).card + 1 := by
          rw [roCacheDom_update_some, Finset.card_insert_of_notMem hnotmem]
        exact ih _ (by omega)
      · simp only [hy, ↓reduceIte]
        intro x hx; rw [hp] at hx; injection hx with hxy; subst hxy; exact hy

/-- Multi-round adaptive Eve cache after the first `k` turns, running `pick` after each turn. -/
@[expose] def evePrefixCache (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (H : Query → Digest) (T : Fin P.rounds → Msg) :
    (k : ℕ) → k ≤ P.rounds → ROCache Query Digest
  | 0, _ => fun _ => none
  | k + 1, hk =>
      let E_prev := evePrefixCache P pick H T k (Nat.le_of_succ_le hk)
      evePhaseLoop (pick ⟨k, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query) E_prev

/-- Validity predicate for `evePrefixCache`. -/
@[expose] def evePrefixValid (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (T : Fin P.rounds → Msg) :
    (k : ℕ) → k ≤ P.rounds → ROCache Query Digest → Prop
  | 0, _, E => E = fun _ => none
  | k + 1, hk, E =>
      ∃ E_prev, evePrefixValid P pick T k (Nat.le_of_succ_le hk) E_prev ∧
        evePhaseValid (pick ⟨k, hk⟩ (truncateTranscript hk T)) (Fintype.card Query) E_prev E

/-- Exact characterization of `evePrefixCache` outputs. -/
theorem evePrefixCache_eq_iff (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (H : Query → Digest) (T : Fin P.rounds → Msg) (k : ℕ) (hk : k ≤ P.rounds)
    (E : ROCache Query Digest) :
    evePrefixCache P pick H T k hk = E ↔
      evePrefixValid P pick T k hk E ∧ roAgreesCache H E := by
  induction k generalizing E with
  | zero =>
    simp only [evePrefixCache, evePrefixValid]
    exact ⟨fun h => ⟨h.symm, h ▸ fun _ _ hc => by simp at hc⟩, fun ⟨h, _⟩ => h.symm⟩
  | succ k ih =>
    simp only [evePrefixCache, evePrefixValid]
    have hprev := (ih (Nat.le_of_succ_le hk)
      (evePrefixCache P pick H T k (Nat.le_of_succ_le hk))).mp rfl
    constructor
    · intro heq
      have ⟨hv, hag⟩ := (evePhaseLoop_eq_iff _ H _ _ _ hprev.2).mp heq
      exact ⟨⟨_, hprev.1, hv⟩, hag⟩
    · rintro ⟨⟨E_prev, hv_prev, hv⟩, hag⟩
      have hag_prev : roAgreesCache H E_prev := fun x d hx =>
        hag x d (evePhaseValid_preserves _ _ E_prev E hv x d hx)
      rw [(ih (Nat.le_of_succ_le hk) E_prev).mpr ⟨hv_prev, hag_prev⟩]
      exact (evePhaseLoop_eq_iff _ H _ _ _ hag_prev).mpr ⟨hv, hag⟩

/-- Full multi-round adaptive Eve cache after all `P.rounds` turns. -/
@[expose] def eveMultiRoundCache (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (H : Query → Digest) (T : Fin P.rounds → Msg) : ROCache Query Digest :=
  evePrefixCache P pick H T P.rounds le_rfl

/-- Validity predicate for `eveMultiRoundCache`. -/
@[expose] def eveMultiRoundValid (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (T : Fin P.rounds → Msg) (E : ROCache Query Digest) : Prop :=
  evePrefixValid P pick T P.rounds le_rfl E

/-- Exact characterization of `eveMultiRoundCache` outputs. -/
theorem eveMultiRoundCache_eq_iff (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (H : Query → Digest) (T : Fin P.rounds → Msg) (E : ROCache Query Digest) :
    eveMultiRoundCache P pick H T = E ↔ eveMultiRoundValid P pick T E ∧ roAgreesCache H E :=
  evePrefixCache_eq_iff P pick H T P.rounds le_rfl E

/-- `evePrefixValid` depends only on the length-`k` prefix of `T`. -/
private theorem evePrefixValid_depends_on_prefix (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (T₁ T₂ : Fin P.rounds → Msg) (k : ℕ) (hk : k ≤ P.rounds)
    (heq : truncateTranscript hk T₁ = truncateTranscript hk T₂) (E : ROCache Query Digest) :
    evePrefixValid P pick T₁ k hk E ↔ evePrefixValid P pick T₂ k hk E := by
  induction k generalizing E with
  | zero => rfl
  | succ k ih =>
    simp only [evePrefixValid, heq]
    have hprev : truncateTranscript (Nat.le_of_succ_le hk) T₁ =
        truncateTranscript (Nat.le_of_succ_le hk) T₂ :=
      funext fun r => congrFun heq ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
    constructor
    · rintro ⟨Ep, h1, h2⟩; exact ⟨Ep, (ih (Nat.le_of_succ_le hk) hprev Ep).mp h1, h2⟩
    · rintro ⟨Ep, h1, h2⟩; exact ⟨Ep, (ih (Nat.le_of_succ_le hk) hprev Ep).mpr h1, h2⟩

/-! ### Budget-Capped `ProbOracleComp` Execution of Adaptive Eve -/

/-- Execute one phase of `pick` as a `ProbOracleComp` making at most `budget` oracle queries. -/
@[expose] def evePhaseOracleComp [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) :
    ℕ → ROCache Query Digest → ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest × ℕ)
  | 0, E => pure (E, 0)
  | budget + 1, E =>
      match pick E with
      | none => pure (E, budget + 1)
      | some x =>
          if E x = none then
            ProbOracleComp.query x >>= fun d =>
              evePhaseOracleComp pick budget (Function.update E x (some d))
          else pure (E, budget + 1)

/-- Helper executing rounds `0, ..., k - 1` of `pick` with remaining query budget. -/
@[expose] def evePrefixOracleComp (P : ROMKeyAgreement Query Digest Msg Key) [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (T : Fin P.rounds → Msg) :
    (k : ℕ) → k ≤ P.rounds → ℕ → ROCache Query Digest →
      ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest × ℕ)
  | 0, _, budget, E => pure (E, budget)
  | k + 1, hk, budget, E =>
      evePrefixOracleComp P pick T k (Nat.le_of_succ_le hk) budget E >>= fun (E', rem) =>
        evePhaseOracleComp (pick ⟨k, hk⟩ (truncateTranscript hk T)) rem E'

/-- Budget-capped multi-round Eve as an explicit `ProbOracleComp` making at most `Q_max`
queries. -/
@[expose] def eveTruncatedOracleComp (P : ROMKeyAgreement Query Digest Msg Key) [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (T : Fin P.rounds → Msg) (Q_max : ℕ) :
    ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest) :=
  evePrefixOracleComp P pick T P.rounds le_rfl Q_max (fun _ => none) >>=
    fun (E, _) => pure E

/-- `evePhaseOracleComp` composed with a remaining-budget-bounded continuation is
`budget`-bounded. -/
theorem evePhaseOracleComp_bind_bounded [DecidableEq Query]
    {α : Type} (pick : ROCache Query Digest → Option Query) (budget : ℕ)
    (E : ROCache Query Digest)
    (cont : ROCache Query Digest × ℕ → ProbOracleComp (ROSpec Query Digest) α)
    (hcont : ∀ E' rem, (cont (E', rem)).IsQueryBounded rem) :
    (evePhaseOracleComp pick budget E >>= cont).IsQueryBounded budget := by
  induction budget generalizing E with
  | zero => simpa [evePhaseOracleComp] using hcont E 0
  | succ budget ih =>
    simp only [evePhaseOracleComp]
    cases pick E with
    | none => simpa using hcont E (budget + 1)
    | some x =>
      by_cases hx : E x = none
      · simp only [hx, ↓reduceIte, bind_assoc]
        have hq := (ProbOracleComp.IsQueryBounded.query (spec := ROSpec Query Digest) x).bind
          fun d => ih (Function.update E x (some d))
        simpa [Nat.add_comm] using hq
      · simp only [hx, ↓reduceIte, pure_bind]; exact hcont E (budget + 1)

/-- `evePrefixOracleComp` composed with a remaining-budget-bounded continuation is
`budget`-bounded. -/
private theorem evePrefixOracleComp_bind_bounded (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query] {α : Type}
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (T : Fin P.rounds → Msg) (k : ℕ) (hk : k ≤ P.rounds) (budget : ℕ)
    (E : ROCache Query Digest)
    (cont : ROCache Query Digest × ℕ → ProbOracleComp (ROSpec Query Digest) α)
    (hcont : ∀ E' rem, (cont (E', rem)).IsQueryBounded rem) :
    (evePrefixOracleComp P pick T k hk budget E >>= cont).IsQueryBounded budget := by
  induction k generalizing budget E cont with
  | zero => simpa [evePrefixOracleComp] using hcont E budget
  | succ k ih =>
    simp only [evePrefixOracleComp, bind_assoc]
    exact ih (Nat.le_of_succ_le hk) budget E _ fun E' rem =>
      evePhaseOracleComp_bind_bounded _ rem E' cont hcont

/-- Strict `ProbOracleComp.IsQueryBounded` certification for `eveTruncatedOracleComp`. -/
theorem eveTruncatedOracleComp_isQueryBounded (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (T : Fin P.rounds → Msg) (Q_max : ℕ) :
    (eveTruncatedOracleComp P pick T Q_max).IsQueryBounded Q_max :=
  evePrefixOracleComp_bind_bounded P pick T P.rounds le_rfl Q_max
    (fun _ => none) _ fun _ _ => OracleComp.IsCostBounded.pure _ _

/-- Zero-budget case of `evePhaseOracleComp_eval_eq`. -/
private theorem evePhaseLoop_eq_self_of_card_le [Fintype Query] [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) (H : Query → Digest)
    (fuel : ℕ) (E0 : ROCache Query Digest)
    (hle : (roCacheDom (evePhaseLoop pick H fuel E0)).card ≤ (roCacheDom E0).card) :
    evePhaseLoop pick H fuel E0 = E0 := by
  have hdom_eq := Finset.eq_of_subset_of_card_le (evePhaseLoop_dom_subset pick H fuel E0) hle
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only [evePhaseLoop] at hdom_eq ⊢
    cases hp : pick E0 with
    | none => rfl
    | some x =>
      by_cases hx : E0 x = none
      · exfalso
        simp only [hp, hx, ↓reduceIte] at hdom_eq
        have hmem : x ∈ roCacheDom E0 := by
          rw [hdom_eq]
          exact evePhaseLoop_dom_subset pick H fuel _ (by simp [roCacheDom])
        exact absurd hmem (by simp [roCacheDom, hx])
      · simp [hx]

/-- Running `evePhaseOracleComp` against `H` matches `evePhaseLoop` when the budget suffices. -/
theorem evePhaseOracleComp_eval_eq [Fintype Query] [DecidableEq Query]
    (pick : ROCache Query Digest → Option Query) (H : Query → Digest)
    (fuel budget : ℕ) (E0 : ROCache Query Digest)
    (hfit : (roCacheDom (evePhaseLoop pick H fuel E0)).card - (roCacheDom E0).card ≤ budget)
    (hfuel : Fintype.card Query - (roCacheDom E0).card ≤ fuel) :
    (ProbComp.eval ((evePhaseOracleComp pick budget E0).runLog fun q => pure (H q))).map
        Prod.fst =
      PMF.pure (evePhaseLoop pick H fuel E0,
        budget - ((roCacheDom (evePhaseLoop pick H fuel E0)).card - (roCacheDom E0).card)) := by
  induction budget generalizing fuel E0 with
  | zero =>
    simp [evePhaseOracleComp, eval_runLog_pure, evePhaseLoop_eq_self_of_card_le pick H fuel E0
      (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hfit))]
  | succ budget ih =>
    cases fuel with
    | zero =>
      have hall : ∀ x, E0 x ≠ none := fun x => by
        have hcard : (roCacheDom E0).card = Fintype.card Query :=
          le_antisymm (Finset.card_le_univ _) (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hfuel))
        have hx : x ∈ roCacheDom E0 := (Finset.eq_univ_of_card _ hcard).symm ▸ Finset.mem_univ x
        simpa [roCacheDom, Option.isSome_iff_ne_none] using hx
      cases hp : pick E0 <;> simp [evePhaseOracleComp, evePhaseLoop, hp, hall, eval_runLog_pure]
    | succ fuel =>
      simp only [evePhaseOracleComp, evePhaseLoop]
      cases hp : pick E0 with
      | none => simp [eval_runLog_pure]
      | some x =>
        by_cases hx : E0 x = none
        · simp only [hx, ↓reduceIte]
          let E1 := Function.update E0 x (some (H x))
          rw [show evePhaseLoop pick H (fuel + 1) E0 = evePhaseLoop pick H fuel E1 from by
            simp [evePhaseLoop, hp, hx, E1]] at hfit
          have hcard1 : (roCacheDom E1).card = (roCacheDom E0).card + 1 := by
            rw [roCacheDom_update_some, Finset.card_insert_of_notMem (by simp [roCacheDom, hx])]
          have hsub := Finset.card_le_card (evePhaseLoop_dom_subset pick H fuel E1)
          rw [eval_runLog_bind_map_fst, eval_runLog_query, PMF.pure_bind]
          dsimp only
          rw [ih fuel E1 (by omega) (by omega)]
          exact congrArg PMF.pure (Prod.ext rfl (by dsimp only [E1] at hcard1 hsub ⊢; omega))
        · simp [hx, eval_runLog_pure]

/-- Prefix induction step for `eveTruncatedOracleComp_eq_of_card_le`. -/
private theorem evePrefixOracleComp_eval_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (H : Query → Digest) (T : Fin P.rounds → Msg) (Q_max : ℕ) (k : ℕ) (hk : k ≤ P.rounds)
    (hfit : (roCacheDom (evePrefixCache P pick H T k hk)).card ≤ Q_max) :
    (ProbComp.eval ((evePrefixOracleComp P pick T k hk Q_max
        (fun _ => none)).runLog fun q => pure (H q))).map Prod.fst =
      PMF.pure (evePrefixCache P pick H T k hk,
        Q_max - (roCacheDom (evePrefixCache P pick H T k hk)).card) := by
  induction k with
  | zero => simp [evePrefixOracleComp, evePrefixCache, eval_runLog_pure, roCacheDom]
  | succ k ih =>
    have hcard_prev := Finset.card_le_card
      (evePhaseLoop_dom_subset (pick ⟨k, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query)
        (evePrefixCache P pick H T k (Nat.le_of_succ_le hk)))
    rw [evePrefixOracleComp, eval_runLog_bind_map_fst]
    refine (PMF.bind_map _ Prod.fst fun (E', rem) =>
      (ProbComp.eval ((evePhaseOracleComp (pick ⟨k, hk⟩ (truncateTranscript hk T))
        rem E').runLog fun q => pure (H q))).map Prod.fst).symm.trans ?_
    rw [ih (Nat.le_of_succ_le hk) (hcard_prev.trans hfit), PMF.pure_bind]
    dsimp only [evePrefixCache] at hfit ⊢
    rw [evePhaseOracleComp_eval_eq _ H (Fintype.card Query) _ _ (by omega) (Nat.sub_le _ _)]
    exact congrArg PMF.pure (Prod.ext rfl (by omega))

/-- When the total cache size fits within `Q_max`, `eveTruncatedOracleComp` outputs the exact
untruncated cache `eveMultiRoundCache` with probability `1`. -/
theorem eveTruncatedOracleComp_eq_of_card_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (H : Query → Digest) (T : Fin P.rounds → Msg) (Q_max : ℕ)
    (hfit : (roCacheDom (eveMultiRoundCache P pick H T)).card ≤ Q_max) :
    (ProbComp.eval ((eveTruncatedOracleComp P pick T Q_max).runLog fun q => pure (H q))).map
        Prod.fst =
      PMF.pure (eveMultiRoundCache P pick H T) := by
  unfold eveTruncatedOracleComp
  unfold eveMultiRoundCache at hfit ⊢
  rw [eval_runLog_bind_map_fst]
  simp only [eval_runLog_pure, PMF.pure_map]
  change (ProbComp.eval ((evePrefixOracleComp P pick T P.rounds le_rfl Q_max
    (fun _ => none)).runLog fun q => pure (H q))).map (Prod.fst ∘ Prod.fst) = _
  rw [← PMF.map_comp, evePrefixOracleComp_eval_eq P pick H T Q_max P.rounds le_rfl hfit,
    PMF.pure_map]

/-! ### Prefix-Fiber Probabilities and Potential Submartingale -/

/-- Full-execution fiber probability that `H` agrees with `E` and `T` extends `T_k`. -/
@[expose] noncomputable def realPrefixCacheProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) : ℝ :=
  ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
    let (H, T, _, _) := x
    open Classical in
    if roAgreesCache H E ∧ truncateTranscript hk T = T_k then
      (fullPrefixLaw P P.rounds le_rfl x).toReal else 0

/-- Full-execution fiber probability that `H` agrees with `E`, `T` extends `T_k`, and
`q ∈ Q_A ∪ Q_B`. -/
@[expose] noncomputable def realPrefixQueryProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) (q : Query) : ℝ :=
  ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
    let (H, T, vA, vB) := x
    open Classical in
    if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧ q ∈ vA.queries ∪ vB.queries then
      (fullPrefixLaw P P.rounds le_rfl x).toReal else 0

/-- Partitioning a fiber sum over `(H, a)` agreeing with `E` by the value `H q = d`. -/
private theorem fiber_sum_split_query {α : Type*} [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Fintype α]
    (E : ROCache Query Digest) (q : Query) (hq : E q = none)
    (f : (Query → Digest) → α → ℝ) :
    open scoped Classical in
    (∑ H : Query → Digest, ∑ a : α, if roAgreesCache H E then f H a else 0) =
      ∑ d : Digest, ∑ H : Query → Digest, ∑ a : α,
        if roAgreesCache H (Function.update E q (some d)) then f H a else 0 := by
  classical
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hE : roAgreesCache H E
  · simp only [hE, ↓reduceIte]
    rw [Finset.sum_eq_single (H q)]
    · simp only [roAgreesCache_update H E q hE, ↓reduceIte]
    · intro d _ hne
      have hnot : ¬ roAgreesCache H (Function.update E q (some d)) := fun h =>
        hne (h q d (Function.update_self q (some d) E)).symm
      simp only [hnot, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hE, ↓reduceIte]
    symm
    exact Finset.sum_eq_zero fun d _ => by
      have hnot : ¬ roAgreesCache H (Function.update E q (some d)) := fun h => by
        apply hE
        intro y dy hy
        have hne : y ≠ q := fun hq' => by cases (hq' ▸ hy).symm.trans hq
        exact h y dy ((Function.update_of_ne hne (some d) E).trans hy)
      simp only [hnot, ↓reduceIte]

/-- Split a full-execution prefix-fiber sum on `E0` by the answer `H q = d`. -/
private theorem fullPrefix_fiber_split_query (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Fintype Msg]
    [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (E0 : ROCache Query Digest) (q : Query) (hq : E0 q = none)
    (f : ROCache Query Digest → (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → ℝ) :
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, _) := x
      open Classical in
      if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k then
        f (Function.update E0 q (some (H q))) x else 0) =
    ∑ d : Digest,
      ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H (Function.update E0 q (some d)) ∧
          truncateTranscript hk T = T_k then f (Function.update E0 q (some d)) x else 0 := by
  classical
  simp only [Fintype.sum_prod_type]
  have hL : (∑ H, ∑ T, ∑ vA, ∑ vB,
      if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k then
        f (Function.update E0 q (some (H q))) (H, T, vA, vB) else 0) =
      ∑ H, ∑ p : (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (T, _, _) := p
        if roAgreesCache H E0 then
          (if truncateTranscript hk T = T_k then
            f (Function.update E0 q (some (H q))) (H, p) else 0) else 0 := by
    refine Finset.sum_congr rfl fun H _ => ?_
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by
        by_cases h1 : roAgreesCache H E0 <;> simp only [h1, true_and, false_and, ↓reduceIte]
  rw [hL, fiber_sum_split_query E0 q hq]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun H _ => ?_
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  by_cases h1 : roAgreesCache H (Function.update E0 q (some d))
  · simp only [h1, h1 q d (Function.update_self q (some d) E0), true_and, ↓reduceIte]
  · simp only [h1, false_and, ↓reduceIte]

/-! ### Single-Phase Stopping-Time Bound -/

/-- Split a conjunctive prefix-fiber sum on `E0` by the answer `H q = d`. -/
private theorem fullPrefix_fiber_split_query_and (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Fintype Msg]
    [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (E0 : ROCache Query Digest) (q : Query) (hq : E0 q = none)
    (Q : ROCache Query Digest → (Query → Digest) → (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → Prop)
    (w : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → ℝ) :
    open scoped Classical in
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, _) := x
      open Classical in
      if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
        Q (Function.update E0 q (some (H q))) H x then w x else 0) =
    ∑ d : Digest, ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, _) := x
      open Classical in
      if roAgreesCache H (Function.update E0 q (some d)) ∧
        truncateTranscript hk T = T_k ∧ Q (Function.update E0 q (some d)) H x
        then w x else 0 := by
  classical
  have h1 := fullPrefix_fiber_split_query P k hk T_k E0 q hq
    (fun E x => if Q E x.1 x then w x else 0)
  refine (Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => by
    dsimp only
    simp only [← and_assoc, ite_and]).trans (h1.trans
    (Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => by
      dsimp only
      simp only [← and_assoc, ite_and]))

/-- `evePhaseLoop_stopping_and_le` when the loop leaves `E0` unchanged for every oracle. -/
private theorem evePhaseLoop_stopping_and_le_const (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (Bad : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → Prop)
    (S : ROCache Query Digest → Prop) (pick : ROCache Query Digest → Option Query) (lam : ℝ)
    (fuel : ℕ) (E0 : ROCache Query Digest)
    (hS : ∀ E, (∀ q d, E0 q = some d → E q = some d) → S E →
      lam * realPrefixCacheProb P k hk E T_k ≤
        ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
            PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
          let (H, T, _, _) := x
          open Classical in
          if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧ Bad x then
            (fullPrefixLaw P P.rounds le_rfl x).toReal else 0)
    (hconst : ∀ H, evePhaseLoop pick H fuel E0 = E0) :
    open scoped Classical in
    lam * (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
          S (evePhaseLoop pick H fuel E0) then (fullPrefixLaw P P.rounds le_rfl x).toReal
        else 0) ≤
      ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
          (Bad x ∧ S (evePhaseLoop pick H fuel E0)) then
          (fullPrefixLaw P P.rounds le_rfl x).toReal else 0 := by
  classical
  by_cases hS0 : S E0
  · have h1 := hS E0 (fun _ _ h => h) hS0
    rw [realPrefixCacheProb] at h1
    refine le_trans (le_of_eq (congrArg (lam * ·) ?_)) (h1.trans_eq ?_)
    · refine Finset.sum_congr rfl fun ⟨H, _, _, _⟩ _ => ?_
      simp only [hconst H, hS0, and_true]
    · refine Finset.sum_congr rfl fun ⟨H, _, _, _⟩ _ => ?_
      simp only [hconst H, hS0, and_true]
  · have h0 (H) : ¬ S (evePhaseLoop pick H fuel E0) := by
      rw [hconst H]
      exact hS0
    simp only [h0, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero, le_rfl]

/-- Single-phase stopping-time bound for `evePhaseLoop`: if every extension `E` of `E0`
satisfying `S` has conditional probability at least `lam` of `Bad` on its `(E, T_k)` fiber, then
on the `(E0, T_k)` fiber `lam * Pr[S E'] ≤ Pr[Bad ∧ S E']` for the final cache
`E' := evePhaseLoop pick H fuel E0`. -/
theorem evePhaseLoop_stopping_and_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (Bad : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → Prop)
    (S : ROCache Query Digest → Prop) (pick : ROCache Query Digest → Option Query) (lam : ℝ)
    (fuel : ℕ) (E0 : ROCache Query Digest)
    (hS : ∀ E, (∀ q d, E0 q = some d → E q = some d) → S E →
      lam * realPrefixCacheProb P k hk E T_k ≤
        ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
            PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
          let (H, T, _, _) := x
          open Classical in
          if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧ Bad x then
            (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) :
    open scoped Classical in
    lam * (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
          S (evePhaseLoop pick H fuel E0) then (fullPrefixLaw P P.rounds le_rfl x).toReal
        else 0) ≤
      ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
          (Bad x ∧ S (evePhaseLoop pick H fuel E0)) then
          (fullPrefixLaw P P.rounds le_rfl x).toReal else 0 := by
  classical
  induction fuel generalizing E0 with
  | zero =>
    exact evePhaseLoop_stopping_and_le_const P k hk T_k Bad S pick lam 0 E0 hS fun _ => rfl
  | succ fuel ih =>
    cases hp : pick E0 with
    | none =>
      exact evePhaseLoop_stopping_and_le_const P k hk T_k Bad S pick lam (fuel + 1) E0 hS
        fun _ => by simp only [evePhaseLoop, hp]
    | some q =>
      by_cases hq : E0 q = none
      · have hstep (H : Query → Digest) : evePhaseLoop pick H (fuel + 1) E0 =
            evePhaseLoop pick H fuel (Function.update E0 q (some (H q))) := by
          simp only [evePhaseLoop, hp, hq, ↓reduceIte]
        have hih (d : Digest) := ih (Function.update E0 q (some d)) fun E hE hSE =>
          hS E (fun y d' hy => by
            have hne : y ≠ q := fun heq => by
              rw [heq, hq] at hy
              cases hy
            exact hE y d' (by simp [Function.update_of_ne hne, hy])) hSE
        have hsum := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => hih d
        rw [← Finset.mul_sum] at hsum
        refine (le_of_eq (congrArg (lam * ·) ?_)).trans (hsum.trans (le_of_eq ?_))
        · refine Eq.trans ?_ ((fullPrefix_fiber_split_query_and P k hk T_k E0 q hq
            (fun E H _ => S (evePhaseLoop pick H fuel E))
            (fun x => (fullPrefixLaw P P.rounds le_rfl x).toReal)).trans ?_)
          · refine Finset.sum_congr rfl fun ⟨H, _, _, _⟩ _ => ?_
            dsimp only
            rw [hstep H]
          · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => ?_
            dsimp only
        · symm
          refine Eq.trans ?_ ((fullPrefix_fiber_split_query_and P k hk T_k E0 q hq
            (fun E H x => Bad x ∧ S (evePhaseLoop pick H fuel E))
            (fun x => (fullPrefixLaw P P.rounds le_rfl x).toReal)).trans ?_)
          · refine Finset.sum_congr rfl fun ⟨H, _, _, _⟩ _ => ?_
            dsimp only
            rw [hstep H]
            split_ifs <;> rfl
          · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => ?_
            dsimp only
            split_ifs <;> rfl
      · exact evePhaseLoop_stopping_and_le_const P k hk T_k Bad S pick lam (fuel + 1) E0 hS
          fun _ => by simp only [evePhaseLoop, hp, hq, ↓reduceIte]

/-- One-step change in the potential `|(Q_A ∪ Q_B) ∩ E| - δ * |E|` when querying uncached `q`. -/
private theorem potential_step_diff [Fintype Query] [DecidableEq Query]
    (E0 : ROCache Query Digest) (q : Query) (hq : E0 q = none) (d : Digest)
    (Q : Finset Query) (δ : ℝ) :
    (((Q ∩ roCacheDom (Function.update E0 q (some d))).card : ℝ) -
        δ * ((roCacheDom (Function.update E0 q (some d))).card : ℝ)) -
      (((Q ∩ roCacheDom E0).card : ℝ) - δ * ((roCacheDom E0).card : ℝ)) =
      (if q ∈ Q then (1 : ℝ) else 0) - δ := by
  have hnm : q ∉ roCacheDom E0 := by
    simp only [roCacheDom, mem_filter, mem_univ, true_and, hq, Option.isSome_none,
      Bool.false_eq_true, not_false_eq_true]
  have hc1 : (roCacheDom (Function.update E0 q (some d))).card = (roCacheDom E0).card + 1 := by
    rw [roCacheDom_update_some, Finset.card_insert_of_notMem hnm]
  have hc2 : ((Q ∩ roCacheDom (Function.update E0 q (some d))).card : ℝ) =
      ((Q ∩ roCacheDom E0).card : ℝ) + if q ∈ Q then 1 else 0 := by
    rw [roCacheDom_update_some]
    by_cases hmem : q ∈ Q
    · rw [Finset.inter_insert_of_mem hmem,
        Finset.card_insert_of_notMem (fun h => hnm (mem_inter.mp h).2)]
      simp only [hmem, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    · simp only [Finset.inter_insert_of_notMem hmem, hmem, ↓reduceIte, add_zero]
  rw [hc1, hc2, Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← sub_sub,
    add_sub_right_comm ((Q ∩ roCacheDom E0).card : ℝ), add_sub_assoc, add_sub_cancel_left]

/-- Potential `|(Q_A ∪ Q_B) ∩ dom(E)| - δ * |dom(E)|` for a cache and run pair. -/
@[expose] noncomputable def prefixPot (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (δ : ℝ) (E : ROCache Query Digest)
    (vA : PartyRun P false P.rounds le_rfl) (vB : PartyRun P true P.rounds le_rfl) : ℝ :=
  (((vA.queries ∪ vB.queries) ∩ roCacheDom E).card : ℝ) - δ * ((roCacheDom E).card : ℝ)

/-- Single-phase potential submartingale: if every query made by `pick` has conditional probability
at least `δ` of lying in `Q_A ∪ Q_B`, then `E[|(Q_A ∪ Q_B) ∩ E| - δ * |E|]` never decreases. -/
theorem evePhaseLoop_potential_submartingale (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (pick : ROCache Query Digest → Option Query) (δ : ℝ)
    (hheavy : ∀ E q, pick E = some q → E q = none →
      δ * realPrefixCacheProb P k hk E T_k ≤ realPrefixQueryProb P k hk E T_k q)
    (fuel : ℕ) (E0 : ROCache Query Digest) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      open Classical in
      if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k then
        (μ x).toReal * prefixPot P δ E0 vA vB else 0) ≤
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      open Classical in
      if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k then
        (μ x).toReal * prefixPot P δ (evePhaseLoop pick H fuel E0) vA vB else 0) := by
  classical
  intro μ
  induction fuel generalizing E0 with
  | zero => exact le_rfl
  | succ fuel ih =>
    simp only [evePhaseLoop]
    cases hp : pick E0 with
    | none => exact le_rfl
    | some q =>
      by_cases hq : E0 q = none
      · simp only [hq, ↓reduceIte]
        have hdiff : (∑ x, let (H, T, vA, vB) := x
              if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k then
                (μ x).toReal * prefixPot P δ (Function.update E0 q (some (H q))) vA vB else 0) -
            (∑ x, let (H, T, vA, vB) := x
              if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k then
                (μ x).toReal * prefixPot P δ E0 vA vB else 0) =
            realPrefixQueryProb P k hk E0 T_k q - δ * realPrefixCacheProb P k hk E0 T_k := by
          rw [realPrefixQueryProb, realPrefixCacheProb, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
          by_cases hc : roAgreesCache H E0 ∧ truncateTranscript hk T = T_k
          · simp only [hc, ↓reduceIte, true_and, prefixPot]
            rw [← mul_sub, potential_step_diff E0 q hq (H q) (vA.queries ∪ vB.queries) δ]
            by_cases hmem : q ∈ vA.queries ∪ vB.queries <;>
              simp only [hmem, ↓reduceIte, mul_sub, mul_one, mul_zero, mul_comm _ δ, μ]
          · simp only [hc, ↓reduceIte, mul_zero, sub_zero]
            exact (ite_eq_right fun (h : roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
              q ∈ vA.queries ∪ vB.queries) => absurd ⟨h.1, h.2.1⟩ hc).symm
        refine (sub_nonneg.mp (hdiff.symm ▸ sub_nonneg.mpr (hheavy E0 q hp hq))).trans ?_
        rw [fullPrefix_fiber_split_query P k hk T_k E0 q hq (fun E ⟨H, T, vA, vB⟩ =>
              (μ (H, T, vA, vB)).toReal * prefixPot P δ E vA vB),
          fullPrefix_fiber_split_query P k hk T_k E0 q hq (fun E ⟨H, T, vA, vB⟩ =>
            (μ (H, T, vA, vB)).toReal * prefixPot P δ (evePhaseLoop pick H fuel E) vA vB)]
        exact Finset.sum_le_sum fun d _ => ih (Function.update E0 q (some d))
      · simp only [hq, ↓reduceIte, le_rfl]

/-- Partition a full-execution expectation by the `(T_k, E_k)` fiber of `evePrefixCache`. -/
private theorem evePrefix_fiber_partition (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (k : ℕ) (hk : k ≤ P.rounds)
    (g : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest →
      PartyRun P false P.rounds le_rfl → PartyRun P true P.rounds le_rfl → ℝ) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      (μ x).toReal * g H T (evePrefixCache P pick H T k hk) vA vB) =
      ∑ T_k : Fin k → Msg, ∑ E : ROCache Query Digest,
        open Classical in
        if ∃ T, truncateTranscript hk T = T_k ∧ evePrefixValid P pick T k hk E then
          ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
              PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
            let (H, T, vA, vB) := x
            open Classical in
            if roAgreesCache H E ∧ truncateTranscript hk T = T_k then
              (μ x).toReal * g H T E vA vB else 0
        else 0 := by
  classical
  intro μ
  have h1 (T_k : Fin k → Msg) : (∑ E : ROCache Query Digest,
      if ∃ T, truncateTranscript hk T = T_k ∧ evePrefixValid P pick T k hk E then
        ∑ x, let (H, T, vA, vB) := x
          if roAgreesCache H E ∧ truncateTranscript hk T = T_k then
            (μ x).toReal * g H T E vA vB else 0 else 0) =
      ∑ x, ∑ E : ROCache Query Digest, let (H, T, vA, vB) := x
        if (∃ T', truncateTranscript hk T' = T_k ∧ evePrefixValid P pick T' k hk E) ∧
            roAgreesCache H E ∧ truncateTranscript hk T = T_k then
          (μ x).toReal * g H T E vA vB else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E _ => ?_
    by_cases hv : ∃ T, truncateTranscript hk T = T_k ∧ evePrefixValid P pick T k hk E
    · simp only [hv, true_and, ↓reduceIte]
    · simp only [hv, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
  rw [Finset.sum_eq_single (truncateTranscript hk T)]
  · rw [Finset.sum_eq_single (evePrefixCache P pick H T k hk)]
    · have ⟨hv, hag⟩ := (evePrefixCache_eq_iff P pick H T k hk _).mp rfl
      have hex : ∃ T', truncateTranscript hk T' = truncateTranscript hk T ∧
          evePrefixValid P pick T' k hk (evePrefixCache P pick H T k hk) := ⟨T, rfl, hv⟩
      simp only [hex, hag, and_self, ↓reduceIte]
    · intro E _ hne
      have hnot : ¬ ((∃ T', truncateTranscript hk T' = truncateTranscript hk T ∧
          evePrefixValid P pick T' k hk E) ∧ roAgreesCache H E) := by
        rintro ⟨⟨T', hT', hvT⟩, hag⟩
        have hvx := (evePrefixValid_depends_on_prefix P pick T' T k hk hT' E).mp hvT
        exact hne ((evePrefixCache_eq_iff P pick H T k hk E).mpr ⟨hvx, hag⟩).symm
      simp only [and_true, hnot, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro T_k _ hne
    exact Finset.sum_eq_zero fun E _ => by simp only [Ne.symm hne, and_false, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Integrate a valid `(T_k, E)`-fiber upper bound `≤ B * realPrefixCacheProb P k hk E T_k` into
a global full-execution expectation bound `≤ B`. -/
theorem evePrefix_expectation_le_of_fiber (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (k : ℕ) (hk : k ≤ P.rounds)
    (g : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest →
      PartyRun P false P.rounds le_rfl → PartyRun P true P.rounds le_rfl → ℝ)
    (B : ℝ)
    (hfiber : ∀ T_k E, (∃ T, truncateTranscript hk T = T_k ∧ evePrefixValid P pick T k hk E) →
      (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, vA, vB) := x
        open Classical in
        if roAgreesCache H E ∧ truncateTranscript hk T = T_k then
          (fullPrefixLaw P P.rounds le_rfl x).toReal * g H T E vA vB else 0) ≤
        B * realPrefixCacheProb P k hk E T_k) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      (μ x).toReal * g H T (evePrefixCache P pick H T k hk) vA vB) ≤ B := by
  classical
  intro μ
  have hpart := evePrefix_fiber_partition P pick k hk g
  have hZpart := evePrefix_fiber_partition P pick k hk (fun _ _ _ _ _ => (1 : ℝ))
  dsimp only at hpart hZpart
  have hsum1 : (∑ x, (μ x).toReal * (1 : ℝ)) = 1 := by
    simp only [mul_one, Cslib.Probability.PMF.sum_toReal]
  rw [hsum1] at hZpart
  rw [hpart]
  calc _ ≤ ∑ T_k : Fin k → Msg, ∑ E : ROCache Query Digest,
          if ∃ T, truncateTranscript hk T = T_k ∧ evePrefixValid P pick T k hk E then
            B * ∑ x, let (H, T, _, _) := x
              if roAgreesCache H E ∧ truncateTranscript hk T = T_k then
                (μ x).toReal * (1 : ℝ) else 0 else 0 := by
        refine Finset.sum_le_sum fun T_k _ => Finset.sum_le_sum fun E _ => ?_
        split_ifs with hex
        · simpa only [realPrefixCacheProb, mul_one] using hfiber T_k E hex
        · exact le_rfl
    _ = B := by
        have hmul : ∀ (p : Prop) [Decidable p] (x : ℝ),
            (if p then B * x else 0) = B * if p then x else 0 := fun _ _ _ => by
          split_ifs <;> simp only [mul_zero]
        simp_rw [hmul, ← Finset.mul_sum]
        rw [← hZpart, mul_one]

/-- Split a length-`k` transcript-prefix fiber sum by the next message `T k = m`. -/
theorem fullPrefix_fiber_split_msg (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Fintype Msg]
    [Fintype P.StateA] [Fintype P.StateB]
    {k : ℕ} (hk : k + 1 ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg)
    (f : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → ℝ) :
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, _) := x
      open Classical in
      if roAgreesCache H E ∧ truncateTranscript (Nat.le_of_succ_le hk) T = T_k then
        f x else 0) =
    ∑ m : Msg,
      ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E ∧ truncateTranscript hk T = Fin.snoc T_k m then f x else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
  by_cases h1 : roAgreesCache H E ∧ truncateTranscript (Nat.le_of_succ_le hk) T = T_k
  · simp only [h1]
    rw [Finset.sum_eq_single (T ⟨k, hk⟩)]
    · have hsnoc : truncateTranscript hk T = Fin.snoc T_k (T ⟨k, hk⟩) := by
        funext r
        refine Fin.lastCases (by simp only [truncateTranscript, Fin.val_last, Fin.snoc_last])
          (fun j => ?_) r
        simpa only [truncateTranscript, Fin.val_castSucc, Fin.snoc_castSucc] using congrFun h1.2 j
      simp only [hsnoc, and_self, ↓reduceIte]
    · intro m _ hne
      have hnot : truncateTranscript hk T ≠ Fin.snoc T_k m := fun h => hne (by
        simpa only [truncateTranscript, Fin.val_last, Fin.snoc_last] using
          (congrFun h (Fin.last k)).symm)
      simp only [hnot, and_false, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [h1, ↓reduceIte]
    symm
    exact Finset.sum_eq_zero fun m _ => by
      have hnot : ¬ (roAgreesCache H E ∧ truncateTranscript hk T = Fin.snoc T_k m) := by
        rintro ⟨hE, hT⟩
        apply h1
        refine ⟨hE, funext fun j => ?_⟩
        simpa only [truncateTranscript, Fin.val_castSucc, Fin.snoc_castSucc] using
          congrFun hT j.castSucc
      simp only [hnot, ↓reduceIte]

/-- Inductive round-by-round potential nonnegativity for `adaptiveEve_expected_queries_le`. -/
private theorem adaptiveEve_potential_nonneg (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (δ : ℝ)
    (hheavy : ∀ (r : Fin P.rounds) (T_r : Fin (r.val + 1) → Msg) (E : ROCache Query Digest)
      (q : Query), pick r T_r E = some q → E q = none →
      δ * realPrefixCacheProb P (r.val + 1) r.isLt E T_r ≤
        realPrefixQueryProb P (r.val + 1) r.isLt E T_r q)
    (k : ℕ) (hk : k ≤ P.rounds) :
    0 ≤ ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      (fullPrefixLaw P P.rounds le_rfl x).toReal *
        prefixPot P δ (evePrefixCache P pick H T k hk) vA vB := by
  classical
  induction k with
  | zero =>
    simp only [prefixPot, evePrefixCache, roCacheDom, Option.isSome_none, Bool.false_eq_true,
      filter_false, inter_empty, card_empty, Nat.cast_zero, mul_zero, sub_self,
      Finset.sum_const_zero, le_rfl]
  | succ k ih =>
    refine (ih (Nat.le_of_succ_le hk)).trans ?_
    rw [evePrefix_fiber_partition P pick k (Nat.le_of_succ_le hk)
        (fun _ _ E vA vB => prefixPot P δ E vA vB)]
    conv_rhs =>
      arg 2
      ext x
      dsimp only
      rw [evePrefixCache]
    rw [evePrefix_fiber_partition P pick k (Nat.le_of_succ_le hk) (fun H T E vA vB =>
        prefixPot P δ (evePhaseLoop (pick ⟨k, hk⟩ (truncateTranscript hk T)) H
          (Fintype.card Query) E) vA vB)]
    refine Finset.sum_le_sum fun T_k _ => Finset.sum_le_sum fun E _ => ?_
    split_ifs
    · rw [fullPrefix_fiber_split_msg P hk E T_k, fullPrefix_fiber_split_msg P hk E T_k]
      refine Finset.sum_le_sum fun m _ => ?_
      exact (evePhaseLoop_potential_submartingale P (k + 1) hk (Fin.snoc T_k m)
        (pick ⟨k, hk⟩ (Fin.snoc T_k m)) δ (hheavy ⟨k, hk⟩ (Fin.snoc T_k m))
        (Fintype.card Query) E).trans_eq (Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by
          dsimp only
          split_ifs with h
          · simp only [prefixPot, h.2]
          · rfl)
    · exact le_rfl

/-- **Generic Potential-Function Expected Query Bound**: if every query made by `pick` at round
`r` has conditional probability at least `δ > 0` of appearing in `Q_A ∪ Q_B`, then the expected
number of queries made by `eveMultiRoundCache P pick` is at most `P.totalBudget / δ`. -/
theorem adaptiveEve_expected_queries_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (pick : (r : Fin P.rounds) → (Fin (r.val + 1) → Msg) → ROCache Query Digest → Option Query)
    (δ : ℝ) (hδ : 0 < δ)
    (hheavy : ∀ (r : Fin P.rounds) (T_r : Fin (r.val + 1) → Msg) (E : ROCache Query Digest)
      (q : Query), pick r T_r E = some q → E q = none →
      δ * realPrefixCacheProb P (r.val + 1) r.isLt E T_r ≤
        realPrefixQueryProb P (r.val + 1) r.isLt E T_r q) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, _) := x
      (μ x).toReal * ((roCacheDom (eveMultiRoundCache P pick H T)).card : ℝ)) ≤
      (P.totalBudget : ℝ) / δ := by
  classical
  intro μ
  have hfinal := adaptiveEve_potential_nonneg P pick δ hheavy P.rounds le_rfl
  unfold eveMultiRoundCache
  simp only [prefixPot, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ δ,
    ← Finset.mul_sum] at hfinal
  have hle : δ * ∑ x, (μ x).toReal *
      ((roCacheDom (evePrefixCache P pick x.1 x.2.1 P.rounds le_rfl)).card : ℝ) ≤
      (P.totalBudget : ℝ) :=
    (sub_nonneg.mp hfinal).trans <|
      (Finset.sum_le_sum fun ⟨_, _, vA, vB⟩ _ => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_left).trans
          (card_union_queries_le vA vB))) ENNReal.toReal_nonneg).trans_eq
        (by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal μ, one_mul])
  exact (le_div_iff₀ hδ).mpr ((mul_comm _ _).trans_le hle)

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
