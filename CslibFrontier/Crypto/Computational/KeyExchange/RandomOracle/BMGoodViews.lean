/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.AdaptiveEve

import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BipartiteGraph
import CslibFrontier.Probability.PMF.Expect

/-!
# Barak–Mahmoody Good-Views Graph Factorization and Independent-Intersection Bound

This module develops prefix marginalization, good-views bipartite graph factorization, and the
independent-intersection bound on non-heavy positive good-views fibers as unregistered intermediate
steps toward the Barak–Mahmoody '09 multi-round random-oracle attack roadmap tracked at
https://github.com/cslib-community/cslib-frontier/issues/13735.

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.bmPrefixGoodProb`: total probability of
  intersection-free runs outside `dom(E)` on prefix fiber `(E, T_k)`.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.bmPrefixGoodQueryProb`: total probability
  of good runs on prefix fiber `(E, T_k)` in which `q` is queried by Alice or Bob through turn `k`.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.execPrefix_marginal_sum`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.prefix_fiber_eq_realRun_sum`:
  fixed-oracle and prefix-fiber marginalization of `execPrefix P P.rounds` onto `(T_k, vA, vB)`.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.bmPrefixGoodProb_bounds`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.bmPrefixGoodQueryProb_le_real`:
  nonnegativity and real-fiber upper bounds for `bmPrefixGoodProb` and `bmPrefixGoodQueryProb`.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.bmPrefixGoodProb_eq_graph`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.bmGood_side_query_sums_le`:
  exact bipartite-graph factorization of `bmPrefixGoodProb` and Alice/Bob side query bounds.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.bmGood_indepIntersection_le`:
  on any positive-good-mass non-heavy fiber `(E, T)`, every `vB` satisfies
  `indepIntersectionCondProb P E T vB ≤ 2 * (P.totalBudget * δ)`.

## Scope

All theorems here are unregistered intermediate steps toward `#13735`; no cited key-exchange
endpoint is claimed.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

namespace ROMKeyAgreement

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal

variable {Query Digest Msg Key : Type}

/-! ### Prefix Marginalization and Good-Views Graph Weights -/

/-- Fixed-oracle marginalization of `execPrefix P P.rounds` onto `(T_k, vA, vB)`. -/
theorem execPrefix_marginal_sum (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [Fintype Digest] [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (H : Query → Digest) (T_k : Fin k → Msg)
    (g : PartyRun P false k hk → PartyRun P true k hk → ℝ) :
    open scoped Classical in
    (∑ T : Fin P.rounds → Msg, ∑ vA : PartyRun P false P.rounds le_rfl,
      ∑ vB : PartyRun P true P.rounds le_rfl,
        if truncateTranscript hk T = T_k then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal *
            g (vA.truncate hk le_rfl) (vB.truncate hk le_rfl)
        else 0) =
    ∑ vA : PartyRun P false k hk, ∑ vB : PartyRun P true k hk,
      (execPrefix P k hk H (T_k, vA, vB)).toReal * g vA vB := by
  classical
  have hR : (∑ vA : PartyRun P false k hk, ∑ vB : PartyRun P true k hk,
        (execPrefix P k hk H (T_k, vA, vB)).toReal * g vA vB) =
      ∑ y : (Fin k → Msg) × PartyRun P false k hk × PartyRun P true k hk,
        (execPrefix P k hk H y).toReal *
          (let (T', vA', vB') := y
           if T' = T_k then g vA' vB' else 0) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single T_k
      (fun T' _ hT' => by simp only [hT', ↓reduceIte, mul_zero, Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ T_k) h)]
    simp only [↓reduceIte]
  rw [hR, ← map_truncate_execPrefix P hk le_rfl H, Cslib.Probability.PMF.sum_map_mul]
  simp only [Fintype.sum_prod_type, mul_ite, mul_zero]

/-- Prefix fiber marginalization: any prefix-level observable `g` on `(E, T_k)` averages against
`realRunWithCacheProb P k hk E T_k vA vB`. -/
theorem prefix_fiber_eq_realRun_sum (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg) (E : ROCache Query Digest)
    (g : PartyRun P false k hk → PartyRun P true k hk → ℝ) :
    open scoped Classical in
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      if roAgreesCache H E ∧ truncateTranscript hk T = T_k then
        (fullPrefixLaw P P.rounds le_rfl x).toReal *
          g (vA.truncate hk le_rfl) (vB.truncate hk le_rfl) else 0) =
    ∑ vA : PartyRun P false k hk, ∑ vB : PartyRun P true k hk,
      realRunWithCacheProb P k hk E T_k vA vB * g vA vB := by
  classical
  simp only [Fintype.sum_prod_type]
  have hH (H : Query → Digest) :
      (∑ T, ∑ vA', ∑ vB', if roAgreesCache H E ∧ truncateTranscript hk T = T_k then
        (fullPrefixLaw P P.rounds le_rfl (H, T, vA', vB')).toReal *
          g (vA'.truncate hk le_rfl) (vB'.truncate hk le_rfl) else 0) =
      ∑ vA : PartyRun P false k hk, ∑ vB : PartyRun P true k hk,
        if roAgreesCache H E then (PMF.uniformOfFintype (Query → Digest) H).toReal *
          (execPrefix P k hk H (T_k, vA, vB)).toReal * g vA vB else 0 := by
    by_cases hE : roAgreesCache H E
    · simp only [hE, true_and, ↓reduceIte, fullPrefixLaw,
        Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
      have hpull : (∑ T, ∑ vA', ∑ vB', if truncateTranscript hk T = T_k then
            (PMF.uniformOfFintype (Query → Digest) H).toReal *
              (execPrefix P P.rounds le_rfl H (T, vA', vB')).toReal *
              g (vA'.truncate hk le_rfl) (vB'.truncate hk le_rfl) else 0) =
          (PMF.uniformOfFintype (Query → Digest) H).toReal *
            ∑ T, ∑ vA', ∑ vB', if truncateTranscript hk T = T_k then
              (execPrefix P P.rounds le_rfl H (T, vA', vB')).toReal *
                g (vA'.truncate hk le_rfl) (vB'.truncate hk le_rfl) else 0 := by
        simp_rw [Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
      rw [hpull, execPrefix_marginal_sum P k hk H T_k g]
      simp_rw [Finset.mul_sum, mul_assoc]
    · simp only [hE, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [hH]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun vA _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun vB _ => ?_
  rw [realRunWithCacheProb_eq_sum_H, Finset.sum_mul]
  refine Finset.sum_congr rfl fun H _ => ?_
  simp only [fullPrefixLaw, Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
  by_cases hE : roAgreesCache H E
  · simp only [hE, ↓reduceIte]
  · simp only [hE, ↓reduceIte, zero_mul]

/-- Total probability of good (intersection-free outside `E`) runs on prefix fiber `(E, T_k)`. -/
@[expose] noncomputable def bmPrefixGoodProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) : ℝ :=
  ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
    let (H, T, vA, vB) := x
    open Classical in
    if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧
        ¬ HasIntersection (vA.truncate hk le_rfl).queries
            (vB.truncate hk le_rfl).queries (roCacheDom E) then
      (fullPrefixLaw P P.rounds le_rfl x).toReal else 0

/-- Total probability of good runs on prefix fiber `(E, T_k)` in which `q` was queried by Alice or
Bob through turn `k`. -/
@[expose] noncomputable def bmPrefixGoodQueryProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) (q : Query) : ℝ :=
  ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
    let (H, T, vA, vB) := x
    open Classical in
    if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧
        ¬ HasIntersection (vA.truncate hk le_rfl).queries
            (vB.truncate hk le_rfl).queries (roCacheDom E) ∧
        q ∈ (vA.truncate hk le_rfl).queries ∪ (vB.truncate hk le_rfl).queries then
      (fullPrefixLaw P P.rounds le_rfl x).toReal else 0

/-- `bmPrefixGoodProb` is nonnegative and bounded by `realPrefixCacheProb`. -/
theorem bmPrefixGoodProb_bounds (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) :
    0 ≤ bmPrefixGoodProb P k hk E T_k ∧
      bmPrefixGoodProb P k hk E T_k ≤ realPrefixCacheProb P k hk E T_k := by
  classical
  refine ⟨Finset.sum_nonneg fun ⟨_, _, _, _⟩ _ => ?_,
    Finset.sum_le_sum fun ⟨H, T, vA, vB⟩ _ => ?_⟩
  · dsimp only
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · obtain ⟨hE, hT, _⟩ := h1
      exact absurd ⟨hE, hT⟩ h2
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

/-- `bmPrefixGoodQueryProb` is bounded by `realPrefixQueryProb`. -/
theorem bmPrefixGoodQueryProb_le_real (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) (q : Query) :
    bmPrefixGoodQueryProb P k hk E T_k q ≤ realPrefixQueryProb P k hk E T_k q := by
  classical
  refine Finset.sum_le_sum fun ⟨H, T, vA, vB⟩ _ => ?_
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    obtain ⟨hE, hT, _, hq⟩ := h1
    apply h2
    refine ⟨hE, hT, ?_⟩
    rcases mem_union.mp hq with hA | hB
    · exact mem_union_left _ (PartyRun.truncate_queries_subset hk le_rfl vA hA)
    · exact mem_union_right _ (PartyRun.truncate_queries_subset hk le_rfl vB hB)
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem partyIndepWeight_nonneg (P : ROMKeyAgreement Query Digest Msg Key)
    (party : Bool) [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [DecidableEq Digest] [DecidableEq Msg] [DecidableEq (P.partyState party)]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest)
    (T_k : Fin k → Msg) (v : PartyRun P party k hk) :
    0 ≤ partyIndepWeight P party k hk E T_k v :=
  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Generic bipartite-graph factorization of good-run fiber sums weighted by any prefix predicate
`R vA vB`. -/
private theorem bmPrefixGood_indicator_eq_graph (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg)
    (R : PartyRun P false k hk → PartyRun P true k hk → Prop) :
    open scoped Classical in
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧
          ¬ HasIntersection (vA.truncate hk le_rfl).queries
              (vB.truncate hk le_rfl).queries (roCacheDom E) ∧
          R (vA.truncate hk le_rfl) (vB.truncate hk le_rfl) then
        (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) =
    ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure {H | roAgreesCache H E}).toReal *
      ∑ vA : PartyRun P false k hk, ∑ vB : PartyRun P true k hk,
        if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) ∧ R vA vB then
          partyIndepWeight P false k hk E T_k vA * partyIndepWeight P true k hk E T_k vB
        else 0 := by
  classical
  rw [(Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => by
      dsimp only
      by_cases hET : roAgreesCache H E ∧ truncateTranscript hk T = T_k
      · by_cases hGR : ¬ HasIntersection (vA.truncate hk le_rfl).queries
            (vB.truncate hk le_rfl).queries (roCacheDom E) ∧
            R (vA.truncate hk le_rfl) (vB.truncate hk le_rfl)
        · rw [ite_eq_left ⟨hET.1, hET.2, hGR.1, hGR.2⟩, ite_eq_left hET, ite_eq_left hGR, mul_one]
        · rw [ite_eq_right fun h => hGR ⟨h.2.2.1, h.2.2.2⟩, ite_eq_left hET, ite_eq_right hGR,
            mul_zero]
      · rw [ite_eq_right fun h => hET ⟨h.1, h.2.1⟩, ite_eq_right hET]).trans
    (prefix_fiber_eq_realRun_sum P k hk T_k E
      (fun vA vB => if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) ∧ R vA vB
        then 1 else 0)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun vA _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun vB _ => ?_
  by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E)
  · simp only [hG, not_true_eq_false, false_and, ↓reduceIte, mul_zero]
  · by_cases hR : R vA vB
    · simp only [hG, not_false_eq_true, hR, and_self, ↓reduceIte, mul_one,
        posterior_eq_prod_on_disjoint P k hk E T_k vA vB hG, mul_assoc]
    · simp only [hR, and_false, ↓reduceIte, mul_zero]

/-- Exact bipartite-graph factorization of `bmPrefixGoodProb` using
`posterior_eq_prod_on_disjoint`. -/
theorem bmPrefixGoodProb_eq_graph (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) :
    open scoped Classical in
    bmPrefixGoodProb P k hk E T_k =
      ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure {H | roAgreesCache H E}).toReal *
        ∑ vA : PartyRun P false k hk, ∑ vB : PartyRun P true k hk,
          if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
            partyIndepWeight P false k hk E T_k vA * partyIndepWeight P true k hk E T_k vB
          else 0 := by
  classical
  unfold bmPrefixGoodProb
  have h := bmPrefixGood_indicator_eq_graph P k hk E T_k (fun _ _ => True)
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
    dsimp only
    simp only [and_true]
    split_ifs <;> rfl
  · exact congrArg (_ * ·) <| Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      ite_congr (and_true _) (fun _ => rfl) (fun _ => rfl)

/-- Relating Alice-side and Bob-side bipartite query weights to `bmPrefixGoodQueryProb`. -/
theorem bmGood_side_query_sums_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg) (q : Query) :
    open scoped Classical in
    let pE := ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure
      {H | roAgreesCache H E}).toReal
    let w := partyIndepWeight P false k hk E T_k
    let u := partyIndepWeight P true k hk E T_k
    let Eadj := fun (vA : PartyRun P false k hk) (vB : PartyRun P true k hk) =>
      ¬ HasIntersection vA.queries vB.queries (roCacheDom E)
    (pE * ∑ vA, if q ∈ vA.queries then w vA * (∑ vB, if Eadj vA vB then u vB else 0) else 0) ≤
      bmPrefixGoodQueryProb P k hk E T_k q ∧
    (pE * ∑ vB, if q ∈ vB.queries then u vB * (∑ vA, if Eadj vA vB then w vA else 0) else 0) ≤
      bmPrefixGoodQueryProb P k hk E T_k q := by
  classical
  intro pE w u Eadj
  have hgraph : bmPrefixGoodQueryProb P k hk E T_k q =
      pE * ∑ vA, ∑ vB, if Eadj vA vB ∧ q ∈ vA.queries ∪ vB.queries then w vA * u vB else 0 := by
    unfold bmPrefixGoodQueryProb
    have h := bmPrefixGood_indicator_eq_graph P k hk E T_k
      (fun vA vB => q ∈ vA.queries ∪ vB.queries)
    refine Eq.trans ?_ (h.trans ?_)
    · refine Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => ?_
      dsimp only
      split_ifs <;> rfl
    · exact congrArg (pE * ·) <| Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [hgraph]
  have hpE_nn : 0 ≤ pE := (roAgreesCache_prob_toReal_pos E).le
  have hwu (vA) (vB) : 0 ≤ w vA * u vB :=
    mul_nonneg (partyIndepWeight_nonneg P false _ _ _ _ vA)
      (partyIndepWeight_nonneg P true _ _ _ _ vB)
  constructor
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun vA _ => ?_) hpE_nn
    split_ifs with hq
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun vB _ => ?_
      by_cases hG : Eadj vA vB
      · simp only [hG, mem_union_left vB.queries hq, and_self, ↓reduceIte, le_rfl]
      · simp only [hG, false_and, ↓reduceIte, mul_zero, le_rfl]
    · exact Finset.sum_nonneg fun vB _ => by
        split_ifs
        · exact hwu vA vB
        · exact le_rfl
  · refine mul_le_mul_of_nonneg_left ?_ hpE_nn
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun vB _ => ?_
    split_ifs with hq
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun vA _ => ?_
      by_cases hG : Eadj vA vB
      · simp only [hG, mem_union_right vA.queries hq, and_self, ↓reduceIte, mul_comm, le_rfl]
      · simp only [hG, false_and, ↓reduceIte, mul_zero, le_rfl]
    · exact Finset.sum_nonneg fun vA _ => by
        split_ifs
        · exact hwu vA vB
        · exact le_rfl

/-- Generic non-adjacency bound for `bmGraph_minDegree_ge` on a weighted bipartite graph whose
missing edges carry a witness query outside `Q`. -/
theorem bmGood_nonAdj_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq Query]
    (w : α → ℝ) (u : β → ℝ) (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b)
    (qA : α → Finset Query) (qB : β → Finset Query) (Q : Finset Query)
    (Eadj : α → β → Prop) [∀ a b, Decidable (Eadj a b)]
    (hinter : ∀ a b, ¬ Eadj a b → ∃ q ∈ qA a \ Q, q ∈ qB b)
    (bound : ℕ) (hcard : ∀ a, (qA a).card ≤ bound)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hside : ∀ q ∉ Q,
      (∑ b : β, if q ∈ qB b then u b * (∑ a' : α, if Eadj a' b then w a' else 0) else 0) ≤
      δ * ∑ a' : α, ∑ b : β, if Eadj a' b then w a' * u b else 0)
    (a : α) :
    (∑ b : β, if ¬ Eadj a b then u b * (∑ a' : α, if Eadj a' b then w a' else 0) else 0) ≤
      ((bound : ℝ) * δ) * ∑ a' : α, ∑ b : β, if Eadj a' b then w a' * u b else 0 := by
  let WE := ∑ a' : α, ∑ b : β, if Eadj a' b then w a' * u b else 0
  have hWE_nn : 0 ≤ WE := Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b _ => by
    split_ifs
    · exact mul_nonneg (hw a') (hu b)
    · exact le_rfl
  have hun (b : β) :
      (if ¬ Eadj a b then u b * (∑ a' : α, if Eadj a' b then w a' else 0) else 0) ≤
      ∑ q ∈ qA a \ Q,
        if q ∈ qB b then u b * (∑ a' : α, if Eadj a' b then w a' else 0) else 0 := by
    have hnn : 0 ≤ u b * (∑ a' : α, if Eadj a' b then w a' else 0) :=
      mul_nonneg (hu b) (Finset.sum_nonneg fun a' _ => by
        split_ifs
        · exact hw a'
        · exact le_rfl)
    have hterm : ∀ q ∈ qA a \ Q,
        0 ≤ (if q ∈ qB b then u b * (∑ a' : α, if Eadj a' b then w a' else 0) else 0) :=
      fun _ _ => by
        split_ifs
        · exact hnn
        · exact le_rfl
    by_cases hG : Eadj a b
    · simp only [hG, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg hterm
    · simp only [hG, not_false_eq_true, ↓reduceIte]
      obtain ⟨q, hqA, hqB⟩ := hinter a b hG
      simpa only [hqB, ↓reduceIte] using Finset.single_le_sum hterm hqA
  calc _ ≤ ∑ b : β, ∑ q ∈ qA a \ Q,
            if q ∈ qB b then u b * (∑ a' : α, if Eadj a' b then w a' else 0) else 0 :=
          Finset.sum_le_sum fun b _ => hun b
    _ = ∑ q ∈ qA a \ Q,
            ∑ b : β, if q ∈ qB b then u b * (∑ a' : α, if Eadj a' b then w a' else 0) else 0 :=
          Finset.sum_comm
    _ ≤ ∑ q ∈ qA a \ Q, δ * WE :=
          Finset.sum_le_sum fun q hq => hside q (mem_sdiff.mp hq).2
    _ = ((qA a \ Q).card : ℝ) * (δ * WE) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((bound : ℝ) * δ) * WE := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hδ hWE_nn)
          exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (hcard a)

/-- Pointwise independent-intersection bound on any positive-good-mass non-heavy fiber `(E, T)`:
`indepIntersectionCondProb P E T vB ≤ 2 * P.totalBudget * δ`. -/
theorem bmGood_indepIntersection_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB]
    (E : ROCache Query Digest) (T : Fin P.rounds → Msg)
    (δ : ℝ) (hδ : 0 ≤ δ) (hpos : 0 < bmPrefixGoodProb P P.rounds le_rfl E T)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P P.rounds le_rfl E T q ≤ δ * bmPrefixGoodProb P P.rounds le_rfl E T)
    (vB : PartyRun P true P.rounds le_rfl) :
    indepIntersectionCondProb P E T vB ≤ 2 * ((P.totalBudget : ℝ) * δ) := by
  classical
  let w := partyIndepWeight P false P.rounds le_rfl E T
  let u := partyIndepWeight P true P.rounds le_rfl E T
  let Eadj := fun (vA : PartyRun P false P.rounds le_rfl) (vB' : PartyRun P true P.rounds le_rfl) =>
    ¬ HasIntersection vA.queries vB'.queries (roCacheDom E)
  have hpE := roAgreesCache_prob_toReal_pos E
  have hG := bmPrefixGoodProb_eq_graph P P.rounds le_rfl E T
  have hWE_pos : 0 < ∑ vA, ∑ vB', if Eadj vA vB' then w vA * u vB' else 0 :=
    pos_of_mul_pos_right (hG ▸ hpos) hpE.le
  have hcardA (vA : PartyRun P false P.rounds le_rfl) : vA.queries.card ≤ P.totalBudget :=
    vA.card_queries_le.trans (P.partyBudget_add ▸ Nat.le_add_right _ _)
  have hcardB (vB' : PartyRun P true P.rounds le_rfl) : vB'.queries.card ≤ P.totalBudget :=
    vB'.card_queries_le.trans (P.partyBudget_add ▸ Nat.le_add_left _ _)
  have hswapWE : (∑ vB', ∑ vA, if Eadj vA vB' then u vB' * w vA else 0) =
      ∑ vA, ∑ vB', if Eadj vA vB' then w vA * u vB' else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      ite_congr rfl (fun _ => mul_comm _ _) (fun _ => rfl)
  have hA := bmGood_nonAdj_le w u (partyIndepWeight_nonneg P false _ _ _ _)
    (partyIndepWeight_nonneg P true _ _ _ _) PartyRun.queries PartyRun.queries (roCacheDom E) Eadj
    (fun _ _ h => (not_not.mp h).imp fun q ⟨h1, h2, h3⟩ => ⟨mem_sdiff.mpr ⟨h1, h3⟩, h2⟩)
    P.totalBudget hcardA δ hδ fun q hq => by
      have h := (bmGood_side_query_sums_le P P.rounds le_rfl E T q).2.trans
        ((hnoHeavy q hq).trans_eq (congrArg (δ * ·) hG))
      rw [mul_left_comm δ] at h
      exact le_of_mul_le_mul_left h hpE
  have hB : ∀ vB', (∑ vA, if ¬ Eadj vA vB' then w vA * (∑ vB'', if Eadj vA vB'' then u vB'' else 0)
        else 0) ≤ ((P.totalBudget : ℝ) * δ) * ∑ vA, ∑ vB'', if Eadj vA vB'' then w vA * u vB''
        else 0 := fun vB' => by
    rw [← hswapWE]
    exact bmGood_nonAdj_le u w (partyIndepWeight_nonneg P true _ _ _ _)
      (partyIndepWeight_nonneg P false _ _ _ _) PartyRun.queries PartyRun.queries (roCacheDom E)
      (fun vB' vA => Eadj vA vB')
      (fun _ _ h => (not_not.mp h).imp fun q ⟨h1, h2, h3⟩ => ⟨mem_sdiff.mpr ⟨h2, h3⟩, h1⟩)
      P.totalBudget hcardB δ hδ (fun q hq => by
        rw [hswapWE]
        have h := (bmGood_side_query_sums_le P P.rounds le_rfl E T q).1.trans
          ((hnoHeavy q hq).trans_eq (congrArg (δ * ·) hG))
        rw [mul_left_comm δ] at h
        exact le_of_mul_le_mul_left h hpE) vB'
  have ⟨_, hdB⟩ := bmGraph_minDegree_ge w u Eadj (partyIndepWeight_nonneg P false _ _ _ _)
    (partyIndepWeight_nonneg P true _ _ _ _) ((P.totalBudget : ℝ) * δ) hWE_pos hA hB
  unfold indepIntersectionCondProb aliceIndepTotal
  dsimp only
  split_ifs with ha0
  · exact mul_nonneg two_pos.le (mul_nonneg (Nat.cast_nonneg _) hδ)
  · have haPos : 0 < ∑ vA, w vA := lt_of_le_of_ne (Finset.sum_nonneg fun vA _ =>
      partyIndepWeight_nonneg P false _ _ _ _ vA) (Ne.symm ha0)
    have hsplit : (∑ vA, if HasIntersection vA.queries vB.queries (roCacheDom E) then w vA else 0) +
        (∑ vA, if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then w vA else 0) =
        ∑ vA, w vA := by
      simp_rw [← Finset.sum_filter]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    rw [div_le_iff₀ haPos, eq_sub_of_add_eq hsplit]
    exact (sub_le_sub_left (hdB vB) _).trans_eq (by rw [sub_mul, one_mul, sub_sub_cancel])

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
