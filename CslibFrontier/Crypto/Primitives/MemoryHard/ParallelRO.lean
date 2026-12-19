/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.MemoryHard.ParallelRO.Model
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alwen–Serbinenko parallel random oracle lower bounds

This module proves the Alwen–Serbinenko incompressibility reduction from parallel random oracle
model (`pROM`) cumulative state complexity to parallel black pebbling cumulative memory complexity
([AlwenSerbinenko2015], background provenance; internal theorem/page locators not verified).

Using the `pROM` adversary (with fixed round count and fixed per-round state schedule), DAG
labeling, and ex-post-facto pebbling definitions from
`CslibFrontier.Crypto.Primitives.MemoryHard.ParallelRO.Model`, we prove a unified oracle-patching
incompressibility injection (`card_subset_exPostFacto_le`) bounding both lucky guesses and
per-round pebble counts, yielding explicit `ℝ`-valued upper bounds on `Pr[evalGame G T w A]` and
`Pr[randomizedEvalGame G T w A]`.

## Main definitions

* `Cslib.Crypto.MemoryHard.RandomizedParallelROAdversary`,
  `Cslib.Crypto.MemoryHard.randomizedEvalGame`

## Main results

* `Cslib.Crypto.MemoryHard.card_subset_exPostFacto_le`
* `Cslib.Crypto.MemoryHard.prom_cumulativeState_tradeoff`,
  `Cslib.Crypto.MemoryHard.prom_evalGame_prob_le`,
  `Cslib.Crypto.MemoryHard.prom_evalGame_prob_le_of_depthRobust`,
  `Cslib.Crypto.MemoryHard.randomizedEvalGame_prob_eq`,
  `Cslib.Crypto.MemoryHard.randomized_prom_evalGame_prob_le`

## References

* [J. Alwen and V. Serbinenko, *High Parallel Complexity Graphs and Memory-Hard
  Functions*][AlwenSerbinenko2015] (background provenance; internal locators not verified).
* [J. Alwen and J. Blocki, *Efficiently Computing Data-Independent Memory-Hard
  Functions*][AlwenBlocki2016] (background provenance; internal locators not verified).
-/

public section

namespace Cslib.Crypto.MemoryHard

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ## Unified incompressibility injection for ex-post-facto pebbles -/

section Compression

variable {V : Type*} [DecidableEq V] {G : OrderedDAG V} {T : Finset V} {w : ℕ}

/-- Hint encoding, for each vertex `v ∈ S`, its first post-`r₀` usage query index (or `none` if
read from the final output) and its first post-`r₀` requery index (or `none` if never requeried). -/
@[ext]
private structure ExtractHint (S : Finset V) (q : ℕ) where
  firstUse : S → Option (Fin q)
  firstRequery : S → Option (Fin q)

private def extractHintEquiv (S : Finset V) (q : ℕ) :
    ExtractHint S q ≃ (S → Option (Fin q)) × (S → Option (Fin q)) where
  toFun h := (h.firstUse, h.firstRequery)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance (S : Finset V) (q : ℕ) : Fintype (ExtractHint S q) :=
  Fintype.ofEquiv _ (extractHintEquiv S q).symm

private theorem card_extractHint (S : Finset V) (q : ℕ) :
    Fintype.card (ExtractHint S q) = ((q + 1) ^ 2) ^ S.card := by
  rw [Fintype.card_congr (extractHintEquiv S q), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_option, Fintype.card_fin, Fintype.card_coe, sq, mul_pow]

/-- Extract the predecessor label for `v` from a query `q_u` if `v ∈ G.preds q_u.vertex`. -/
private def extractFromQuery (G : OrderedDAG V) (v : V) (q_u : NodeQuery G w) :
    Option (Cslib.BitString w) :=
  ((G.preds q_u.vertex).finIdxOf? v).map q_u.predLabels

private theorem extractFromQuery_correctQuery (H : Oracle G w) {u v : V} (hv : v ∈ G.preds u) :
    extractFromQuery G v (correctQuery G H u) = some (graphLabel G H v) := by
  cases h : (G.preds u).finIdxOf? v with
  | none => exact absurd hv (List.finIdxOf?_eq_none_iff.mp h)
  | some k =>
    have hk := (List.finIdxOf?_eq_some_iff.mp h).1
    simp [extractFromQuery, correctQuery, h, ← Fin.getElem_fin, hk]

/-- Extract `v`'s label from the transcript `seen` of simulated queries using `hint.firstUse v`. -/
private def extLabel {S : Finset V} {q : ℕ} (hint : ExtractHint S q)
    (seen : List (NodeQuery G w)) (v : S) : Option (Cslib.BitString w) :=
  (hint.firstUse v).bind fun idx => seen[idx.val]?.bind (extractFromQuery G v.val)

/-- Answer a query `qry` in `seen` using `extLabel` if `qry` matches the recorded `firstRequery`
query of some `v ∈ S`, and falling back to `F qry` otherwise. -/
private noncomputable def simAnswer {S : Finset V} {q : ℕ} (F : Oracle G w)
    (hint : ExtractHint S q) (seen : List (NodeQuery G w)) (qry : NodeQuery G w) :
    Cslib.BitString w :=
  match S.attach.toList.find? fun v =>
      decide (((hint.firstRequery v).bind fun idx => seen[idx.val]?) = some qry) with
  | some v => (extLabel hint seen v).getD (fun _ => false)
  | none => F qry

/-- Named state of the forward simulator at step `r`: adversary state and simulated query log. -/
@[ext]
private structure SimState (A : ParallelROAdversary G T w) (r : Fin (A.rounds + 1)) where
  state : Cslib.BitString (A.stateLen r)
  seen : List (NodeQuery G w)

/-- Simulate `A` forward for `k` rounds starting from round `r₀`, accumulating all submitted
queries into `seen` and answering each round's batch via `simAnswer`. -/
private noncomputable def simSteps (A : ParallelROAdversary G T w) {S : Finset V} {q : ℕ}
    (r₀ : Fin (A.rounds + 1)) (hint : ExtractHint S q) (F : Oracle G w)
    (s₀ : Cslib.BitString (A.stateLen r₀)) :
    (k : ℕ) → (hk : r₀.val + k ≤ A.rounds) → SimState A ⟨r₀.val + k, by omega⟩
  | 0, _ => ⟨s₀, []⟩
  | k + 1, hk =>
    let j : Fin A.rounds := ⟨r₀.val + k, by omega⟩
    let prev := simSteps A r₀ hint F s₀ k (by omega)
    let batch := A.queries j prev.state
    let seen' := prev.seen ++ batch
    ⟨A.next j prev.state (batch.map (simAnswer F hint seen')), seen'⟩

/-- Extract the labels of all vertices in `S` by simulating `A` forward from `r₀` to `Fin.last`
and reading any remaining target labels from `A.output`. -/
private noncomputable def extractLabels (A : ParallelROAdversary G T w) {q : ℕ}
    (r₀ : Fin (A.rounds + 1)) (S : Finset V) (hint : ExtractHint S q) (F : Oracle G w)
    (s₀ : Cslib.BitString (A.stateLen r₀)) : S → Cslib.BitString w :=
  let final := simSteps A r₀ hint F s₀ (A.rounds - r₀.val) (by omega)
  have hlast : (⟨r₀.val + (A.rounds - r₀.val), by omega⟩ : Fin (A.rounds + 1)) =
      Fin.last A.rounds := Fin.ext (by simp; omega)
  let out := A.output (hlast ▸ final.state)
  fun v =>
    match extLabel hint final.seen v with
    | some lbl => lbl
    | none => if hvT : v.val ∈ T then out ⟨v.val, hvT⟩ else fun _ => false

/-- Reconstruct all vertex labels of `G` from oracle `F` outside `S` and extracted labels `val` on
`S`, by well-founded recursion on `G.wf`. -/
private noncomputable def reconstructLabel (G : OrderedDAG V) (F : Oracle G w) (S : Finset V)
    (val : S → Cslib.BitString w) : V → Cslib.BitString w :=
  G.wf.fix fun v rec =>
    if hv : v ∈ S then val ⟨v, hv⟩
    else F ⟨v, fun i => rec (G.preds v)[i.val] (List.getElem_mem i.isLt)⟩

private theorem reconstructLabel_eq (F : Oracle G w) (S : Finset V) (val : S → Cslib.BitString w)
    (v : V) :
    reconstructLabel G F S val v =
      if hv : v ∈ S then val ⟨v, hv⟩
      else F ⟨v, fun i => reconstructLabel G F S val (G.preds v)[i.val]⟩ := by
  conv_lhs => rw [reconstructLabel, WellFounded.fix_eq]
  rfl

/-- Reconstruct the correct queries for all `v ∈ S` from `F` and `val`. -/
private noncomputable def reconstructKeys (G : OrderedDAG V) (F : Oracle G w) (S : Finset V)
    (val : S → Cslib.BitString w) : S → NodeQuery G w :=
  fun v => ⟨v.val, fun i => reconstructLabel G F S val (G.preds v.val)[i.val]⟩

/-- Patch oracle `H` at the exact keys `{ correctQuery G H v | v ∈ S }` with values `y`. -/
private noncomputable def patchOracle (G : OrderedDAG V) (S : Finset V) (H : Oracle G w)
    (y : S → Cslib.BitString w) : Oracle G w :=
  fun q =>
    if hv : q.vertex ∈ S then
      if q = correctQuery G H q.vertex then y ⟨q.vertex, hv⟩ else H q
    else H q

private theorem patchOracle_apply_correctQuery (S : Finset V) (H : Oracle G w)
    (y : S → Cslib.BitString w) (v : S) :
    patchOracle G S H y (correctQuery G H v.val) = y v := by
  simp [patchOracle, v.property]

private theorem patchOracle_apply_of_ne (S : Finset V) (H : Oracle G w)
    (y : S → Cslib.BitString w) {q : NodeQuery G w}
    (hne : ∀ v ∈ S, q ≠ correctQuery G H v) :
    patchOracle G S H y q = H q := by
  unfold patchOracle
  split_ifs with hv hq
  · exact absurd hq (hne q.vertex hv)
  · rfl
  · rfl

/-- Queries submitted by `A` on `H` in rounds `[r₀, r)`. -/
private def windowQueries (A : ParallelROAdversary G T w) (H : Oracle G w) (r₀ r : ℕ) :
    List (NodeQuery G w) :=
  (((List.finRange A.rounds).drop r₀).take (r - r₀)).flatMap (A.queryBatch H)

omit [DecidableEq V] in
private theorem windowQueries_succ (A : ParallelROAdversary G T w) (H : Oracle G w)
    {r₀ : ℕ} {j : Fin A.rounds} (hj : r₀ ≤ j.val) :
    windowQueries A H r₀ (j.val + 1) = windowQueries A H r₀ j.val ++ A.queryBatch H j := by
  rw [windowQueries, windowQueries, show j.val + 1 - r₀ = (j.val - r₀) + 1 by omega,
    List.take_succ_eq_append_getElem (by simp; omega), List.flatMap_append, List.flatMap_singleton]
  simp [show r₀ + (j.val - r₀) = j.val by omega]

omit [DecidableEq V] in
private theorem windowQueries_prefix (A : ParallelROAdversary G T w) (H : Oracle G w)
    (r₀ r : ℕ) :
    ∃ rest, windowQueries A H r₀ A.rounds = windowQueries A H r₀ r ++ rest :=
  ⟨(((List.finRange A.rounds).drop r₀).drop (r - r₀)).flatMap (A.queryBatch H), by
    rw [windowQueries, windowQueries, ← List.flatMap_append, List.take_append_drop,
      List.take_of_length_le (by simp)]⟩

omit [DecidableEq V] in
private theorem length_windowQueries_le_totalQueries (A : ParallelROAdversary G T w)
    (H : Oracle G w) (r₀ : ℕ) :
    (windowQueries A H r₀ A.rounds).length ≤ A.totalQueries H := by
  have htot : ((List.finRange A.rounds).flatMap (A.queryBatch H)).length = A.totalQueries H := by
    rw [List.length_flatMap, ParallelROAdversary.totalQueries, Fin.sum_univ_def]
  rw [← htot, windowQueries, List.take_of_length_le (by simp)]
  conv_rhs => rw [← List.take_append_drop r₀ (List.finRange A.rounds)]
  rw [List.flatMap_append, List.length_append]
  omega

omit [DecidableEq V] in
private theorem mem_windowQueries_iff (A : ParallelROAdversary G T w) (H : Oracle G w)
    {r₀ r : ℕ} (qry : NodeQuery G w) :
    qry ∈ windowQueries A H r₀ r ↔
      ∃ j : Fin A.rounds, r₀ ≤ j.val ∧ j.val < r ∧ qry ∈ A.queryBatch H j := by
  rw [windowQueries, List.mem_flatMap]
  simp only [List.mem_iff_getElem, List.length_take, List.length_drop, List.length_finRange,
    List.getElem_take, List.getElem_drop, List.getElem_finRange]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, hq⟩
    exact ⟨⟨r₀ + k, by omega⟩, by dsimp only; omega, by dsimp only; omega, hq⟩
  · rintro ⟨j, h1, h2, hq⟩
    exact ⟨j, ⟨j.val - r₀, by omega, by simp [Fin.ext_iff]; omega⟩, hq⟩

private theorem findIdx?_map_val {α : Type*} (p : α → Bool) (l : List α) {q : ℕ}
    (hl : l.length ≤ q) :
    ((l.findIdx? p).bind fun i => if h : i < q then some ⟨i, h⟩ else none).map Fin.val =
      l.findIdx? p := by
  cases h : l.findIdx? p with
  | none => rfl
  | some i =>
    have hi : i < q := lt_of_lt_of_le (List.findIdx?_eq_some_iff_getElem.mp h).1 hl
    simp [hi]

private theorem exists_toFin_findIdx?_le {α : Type*} (p : α → Bool) (l : List α) {q m : ℕ}
    (hl : l.length ≤ q) (hm : m < l.length) (hp : p l[m] = true) :
    ∃ idx : Fin q,
      ((l.findIdx? p).bind fun i => if h : i < q then some ⟨i, h⟩ else none) = some idx ∧
        idx.val ≤ m := by
  cases h : l.findIdx? p with
  | none =>
    have hf := List.findIdx?_eq_none_iff.mp h l[m] (List.getElem_mem hm)
    rw [hp] at hf
    cases hf
  | some i =>
    have hs := List.findIdx?_eq_some_iff_getElem.mp h
    exact ⟨⟨i, lt_of_lt_of_le hs.1 hl⟩, by simp [lt_of_lt_of_le hs.1 hl],
      by_contra fun hgt => absurd hp (by simpa using hs.2.2 m (by dsimp only at hgt; omega))⟩

/-- Construct the canonical `ExtractHint S q` from a `q`-query-bounded execution of `A` on `H`
starting at round `r₀`. -/
private noncomputable def mkHint (A : ParallelROAdversary G T w) {q : ℕ}
    (r₀ : Fin (A.rounds + 1)) (S : Finset V) (H : Oracle G w) : ExtractHint S q :=
  let suf := windowQueries A H r₀.val A.rounds
  let toFin (o : Option ℕ) : Option (Fin q) :=
    o.bind fun i => if h : i < q then some ⟨i, h⟩ else none
  { firstUse := fun v => toFin (suf.findIdx? fun qry =>
      decide (v.val ∈ G.preds qry.vertex ∧ qry = correctQuery G H qry.vertex))
    firstRequery := fun v => toFin (suf.findIdx? fun qry =>
      decide (qry = correctQuery G H v.val)) }

private theorem mkHint_firstUse_map {A : ParallelROAdversary G T w} {q : ℕ}
    (hq : A.IsQueryBounded q) (r₀ : Fin (A.rounds + 1)) (S : Finset V) (H : Oracle G w) (v : S) :
    ((mkHint A (q := q) r₀ S H).firstUse v).map Fin.val =
      (windowQueries A H r₀.val A.rounds).findIdx? fun qry =>
        decide (v.val ∈ G.preds qry.vertex ∧ qry = correctQuery G H qry.vertex) :=
  findIdx?_map_val _ _ ((length_windowQueries_le_totalQueries A H _).trans (hq H))

private theorem mkHint_firstRequery_map {A : ParallelROAdversary G T w} {q : ℕ}
    (hq : A.IsQueryBounded q) (r₀ : Fin (A.rounds + 1)) (S : Finset V) (H : Oracle G w) (v : S) :
    ((mkHint A (q := q) r₀ S H).firstRequery v).map Fin.val =
      (windowQueries A H r₀.val A.rounds).findIdx? fun qry =>
        decide (qry = correctQuery G H v.val) :=
  findIdx?_map_val _ _ ((length_windowQueries_le_totalQueries A H _).trans (hq H))

/-- Whenever `firstUse v` falls inside `windowQueries A H r₀ r`, `extLabel` recovers
`graphLabel G H v`. -/
private theorem extLabel_windowQueries (A : ParallelROAdversary G T w) {q : ℕ}
    (hq : A.IsQueryBounded q) (r₀ : Fin (A.rounds + 1)) (S : Finset V) (H : Oracle G w)
    {r : ℕ} {v : S} {uIdx : Fin q}
    (hfu : (mkHint A (q := q) r₀ S H).firstUse v = some uIdx)
    (hlt : uIdx.val < (windowQueries A H r₀.val r).length) :
    extLabel (mkHint A (q := q) r₀ S H) (windowQueries A H r₀.val r) v =
      some (graphLabel G H v.val) := by
  obtain ⟨rest, hrest⟩ := windowQueries_prefix A H r₀.val r
  have hfu' := (mkHint_firstUse_map hq r₀ S H v).symm.trans (congrArg (Option.map Fin.val) hfu)
  obtain ⟨hv_pred, hq_corr⟩ := of_decide_eq_true (List.findIdx?_eq_some_iff_getElem.mp hfu').2.1
  have hget : (windowQueries A H r₀.val r)[uIdx.val] =
      (windowQueries A H r₀.val A.rounds)[uIdx.val]'(by rw [hrest, List.length_append]; omega) := by
    simp [hrest, List.getElem_append_left hlt]
  simp only [extLabel, hfu, Option.bind_some, List.getElem?_eq_getElem hlt, hget]
  conv_lhs => rw [hq_corr]
  exact extractFromQuery_correctQuery H hv_pred

/-- Every query in `windowQueries A H r₀ r` is answered identically to `H` by `simAnswer` on any
oracle `F` agreeing with `H` outside `{correctQuery G H v | v ∈ S}`. -/
private theorem simAnswer_correct [Fintype V] (A : ParallelROAdversary G T w) {q : ℕ}
    (hq : A.IsQueryBounded q) (r₀ : Fin (A.rounds + 1)) (S : Finset V)
    (H F : Oracle G w) (hS : S ⊆ exPostFactoConfig A H r₀.val)
    (hF : ∀ qry, (∀ v ∈ S, qry ≠ correctQuery G H v) → F qry = H qry)
    {r : ℕ} {qry : NodeQuery G w} (hqry : qry ∈ windowQueries A H r₀.val r) :
    simAnswer F (mkHint A (q := q) r₀ S H) (windowQueries A H r₀.val r) qry = H qry := by
  let suf := windowQueries A H r₀.val A.rounds
  obtain ⟨rest, hrest⟩ := windowQueries_prefix A H r₀.val r
  have hlen : suf.length ≤ q := (length_windowQueries_le_totalQueries A H _).trans (hq H)
  have hlt_suf : ∀ {m}, m < (windowQueries A H r₀.val r).length → m < suf.length :=
    fun hm => by rw [show suf = _ from hrest, List.length_append]; omega
  have hreq_get : ∀ (v : S) (idx : Fin q), (mkHint A (q := q) r₀ S H).firstRequery v = some idx →
      ∀ hlt : idx.val < (windowQueries A H r₀.val r).length,
        (windowQueries A H r₀.val r)[idx.val] = correctQuery G H v.val := fun v idx hrv hlt => by
    have hrv' := (mkHint_firstRequery_map hq r₀ S H v).symm.trans
      (congrArg (Option.map Fin.val) hrv)
    simpa [hrest, List.getElem_append_left hlt] using
      of_decide_eq_true (List.findIdx?_eq_some_iff_getElem.mp hrv').2.1
  unfold simAnswer
  cases hfind : S.attach.toList.find? _ with
  | some v =>
    have hok := List.find?_some hfind
    obtain ⟨idx, hrv, hget⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true hok)
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hget
    have hq_v : qry = correctQuery G H v.val := hget.symm.trans (hreq_get v idx hrv hlt)
    obtain ⟨j_req, hj_req1, hj_req2, hq_req⟩ := (mem_windowQueries_iff A H _).mp (hq_v ▸ hqry)
    rcases (mem_exPostFactoConfig A H r₀.val v.val).mp (hS v.property) with
      ⟨j_use, hj_use1, ⟨u, hvu, hqu⟩, hnoq⟩ | ⟨-, -, hnoq⟩
    · have hj_le : j_use.val ≤ j_req.val :=
        by_contra fun h => hnoq j_req hj_req1 (by omega) hq_req
      obtain ⟨m, hm_lt, hm_eq⟩ := List.getElem_of_mem
        ((mem_windowQueries_iff A H (r := r) _).mpr ⟨j_use, hj_use1, by omega, hqu⟩)
      obtain ⟨uIdx, hfu, huLe⟩ := exists_toFin_findIdx?_le
        (fun q => decide (v.val ∈ G.preds q.vertex ∧ q = correctQuery G H q.vertex))
        suf hlen (hlt_suf hm_lt) (by simp [suf, hrest, List.getElem_append_left hm_lt, hm_eq, hvu])
      dsimp only
      rw [extLabel_windowQueries A hq r₀ S H hfu (by omega), Option.getD_some, hq_v,
        apply_correctQuery G H v.val]
    · exact absurd hq_req (hnoq j_req hj_req1)
  | none =>
    refine hF qry fun v hv hqv => ?_
    obtain ⟨m, hm_lt, hm_eq⟩ := List.getElem_of_mem hqry
    obtain ⟨idx, hrv, hle⟩ := exists_toFin_findIdx?_le (fun q => decide (q = correctQuery G H v))
      suf hlen (hlt_suf hm_lt) (by simp [suf, hrest, List.getElem_append_left hm_lt, hm_eq, hqv])
    have hlt : idx.val < (windowQueries A H r₀.val r).length := by omega
    have hnone := List.find?_eq_none.mp hfind ⟨v, hv⟩
      (Finset.mem_toList.mpr (Finset.mem_attach S ⟨v, hv⟩))
    simp [mkHint, ← show suf = windowQueries A H r₀.val A.rounds from rfl, hrv,
      List.getElem?_eq_getElem hlt, (hreq_get ⟨v, hv⟩ idx hrv hlt).trans hqv.symm] at hnone

/-- Forward simulation invariant: on any oracle `F` agreeing with `H` outside
`{correctQuery G H v | v ∈ S}`, simulating `A` forward `k` steps from `r₀` reproduces the exact
adversary state and query log of `A` on `H`. -/
private theorem simSteps_correct [Fintype V] (A : ParallelROAdversary G T w) {q : ℕ}
    (hq : A.IsQueryBounded q) (r₀ : Fin (A.rounds + 1)) (S : Finset V)
    (H F : Oracle G w) (hS : S ⊆ exPostFactoConfig A H r₀.val)
    (hF : ∀ qry, (∀ v ∈ S, qry ≠ correctQuery G H v) → F qry = H qry) (k : ℕ) :
    ∀ (hk : r₀.val + k ≤ A.rounds),
      simSteps A r₀ (mkHint A (q := q) r₀ S H) F (A.stateAt H r₀) k hk =
        ⟨A.stateAt H ⟨r₀.val + k, by omega⟩, windowQueries A H r₀.val (r₀.val + k)⟩ := by
  induction k with
  | zero => intro _; simp [simSteps, windowQueries]
  | succ k ih =>
    intro hk
    let j : Fin A.rounds := ⟨r₀.val + k, by omega⟩
    have hwin := (windowQueries_succ A H (r₀ := r₀.val) (j := j) (by simp [j])).symm
    have hih := ih (by omega)
    ext1
    · change A.next j (simSteps A r₀ (mkHint A (q := q) r₀ S H) F (A.stateAt H r₀) k _).state _ =
        A.stateAt H j.succ
      rw [hih, ParallelROAdversary.stateAt_succ]
      change A.next j (A.stateAt H j.castSucc) ((A.queryBatch H j).map
        (simAnswer F _ (windowQueries A H r₀.val (r₀.val + k) ++ A.queryBatch H j))) = _
      rw [hwin, List.map_congr_left fun _ h =>
        simAnswer_correct A hq r₀ S H F hS hF (hwin ▸ List.mem_append_right _ h)]
      rfl
    · change (simSteps A r₀ (mkHint A (q := q) r₀ S H) F (A.stateAt H r₀) k _).seen ++ _ = _
      rw [hih]
      exact hwin

/-- Extracting labels from `patchOracle G S H y` recovers the exact true labels of `S` under `H`,
completely independent of `y`. -/
private theorem extractLabels_patchOracle [Fintype V] (A : ParallelROAdversary G T w) {q : ℕ}
    (hq : A.IsQueryBounded q) (r₀ : Fin (A.rounds + 1)) (S : Finset V) (H : Oracle G w)
    (hsuc : A.succeeds H) (hS : S ⊆ exPostFactoConfig A H r₀.val) (y : S → Cslib.BitString w) :
    extractLabels A r₀ S (mkHint A (q := q) r₀ S H) (patchOracle G S H y) (A.stateAt H r₀) =
      fun v => graphLabel G H v.val := by
  have hsim := simSteps_correct A hq r₀ S H (patchOracle G S H y) hS
    (fun _ hne => patchOracle_apply_of_ne S H y hne) (A.rounds - r₀.val) (by omega)
  funext v
  simp only [extractLabels, hsim]
  rw [congrArg (windowQueries A H r₀.val) (by omega : r₀.val + (A.rounds - r₀.val) = A.rounds)]
  cases hfu : (mkHint A (q := q) r₀ S H).firstUse v with
  | none =>
    have hvT : v.val ∈ T := by
      rcases (mem_exPostFactoConfig A H r₀.val v.val).mp (hS v.property) with
        ⟨j, hj, ⟨u, hvu, hqu⟩, -⟩ | ⟨-, hvT, -⟩
      · have hnone := List.findIdx?_eq_none_iff.mp
          ((mkHint_firstUse_map hq r₀ S H v).symm.trans (congrArg (Option.map Fin.val) hfu))
          (correctQuery G H u) ((mem_windowQueries_iff A H _).mpr ⟨j, hj, j.isLt, hqu⟩)
        simp [hvu] at hnone
      · exact hvT
    simp only [extLabel, hfu, Option.bind_none, hvT, ↓reduceDIte]
    have hst : ∀ (r₁ : Fin (A.rounds + 1)) (he : r₁ = Fin.last A.rounds),
        he ▸ A.stateAt H r₁ = A.stateAt H (Fin.last A.rounds) := fun _ he => by subst he; rfl
    rw [hst _ _]
    exact congrFun hsuc ⟨v.val, hvT⟩
  | some uIdx =>
    have hfu' := (mkHint_firstUse_map hq r₀ S H v).symm.trans (congrArg (Option.map Fin.val) hfu)
    rw [extLabel_windowQueries A hq r₀ S H hfu (List.findIdx?_eq_some_iff_getElem.mp hfu').1]

/-- Topological reconstruction on `patchOracle G S H y` using the true labels on `S` recovers
`graphLabel G H` on every vertex of `G`. -/
private theorem reconstructLabel_patchOracle (S : Finset V) (H : Oracle G w)
    (y : S → Cslib.BitString w) (v : V) :
    reconstructLabel G (patchOracle G S H y) S (fun u => graphLabel G H u.val) v =
      graphLabel G H v := by
  induction v using G.wf.induction with
  | _ v ih =>
    rw [reconstructLabel_eq]
    split_ifs with hv
    · rfl
    · have hq :
          (⟨v, fun i => reconstructLabel G (patchOracle G S H y) S
              (fun u => graphLabel G H u.val) (G.preds v)[i.val]⟩ : NodeQuery G w) =
            correctQuery G H v := by
        ext
        · rfl
        · refine heq_of_eq (funext fun i => ?_)
          exact ih (G.preds v)[i.val] (List.getElem_mem i.isLt)
      have hne : ∀ u ∈ S, correctQuery G H v ≠ correctQuery G H u := fun u hu hvu =>
        hv ((correctQuery_injective G H hvu).symm ▸ hu)
      rw [hq, patchOracle_apply_of_ne S H y hne, apply_correctQuery G H v]

private theorem reconstructKeys_patchOracle (S : Finset V) (H : Oracle G w)
    (y : S → Cslib.BitString w) :
    reconstructKeys G (patchOracle G S H y) S (fun u => graphLabel G H u.val) =
      fun v => correctQuery G H v.val := by
  funext v
  ext
  · rfl
  · refine heq_of_eq (funext fun i => ?_)
    exact reconstructLabel_patchOracle S H y (G.preds v.val)[i.val]

/-- Fiber incompressibility bound: for fixed round `r₀`, pebble subset `S`, state `s₀`, and hint
`hint`, the set of matching oracles `Good` satisfies `Good.card * (2^w)^|S| ≤ |Oracle G w|`. -/
private theorem card_fiber_le [Fintype V] (A : ParallelROAdversary G T w) {q : ℕ}
    (hq : A.IsQueryBounded q) (r₀ : Fin (A.rounds + 1)) (S : Finset V)
    (s₀ : Cslib.BitString (A.stateLen r₀)) (hint : ExtractHint S q) :
    open Classical in
    (Finset.univ.filter fun H : Oracle G w =>
        A.succeeds H ∧ S ⊆ exPostFactoConfig A H r₀.val ∧
          A.stateAt H r₀ = s₀ ∧ mkHint A (q := q) r₀ S H = hint).card * (2 ^ w) ^ S.card ≤
      Fintype.card (Oracle G w) := by
  classical
  let Good := Finset.univ.filter fun H : Oracle G w =>
    A.succeeds H ∧ S ⊆ exPostFactoConfig A H r₀.val ∧
      A.stateAt H r₀ = s₀ ∧ mkHint A (q := q) r₀ S H = hint
  let Φ : Good × (S → Cslib.BitString w) → Oracle G w :=
    fun p => patchOracle G S p.1.val p.2
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨H₁, hH₁⟩, y₁⟩ ⟨⟨H₂, hH₂⟩, y₂⟩ heq
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hH₁ hH₂
    obtain ⟨hsuc₁, hS₁, hst₁, hhint₁⟩ := hH₁
    obtain ⟨hsuc₂, hS₂, hst₂, hhint₂⟩ := hH₂
    let H' : Oracle G w := patchOracle G S H₁ y₁
    have hH'₂ : H' = patchOracle G S H₂ y₂ := heq
    have hval₁ : extractLabels A r₀ S hint H' s₀ = fun v => graphLabel G H₁ v.val := by
      rw [← hst₁, ← hhint₁]
      exact extractLabels_patchOracle A hq r₀ S H₁ hsuc₁ hS₁ y₁
    have hval₂ : extractLabels A r₀ S hint H' s₀ = fun v => graphLabel G H₂ v.val := by
      rw [hH'₂, ← hst₂, ← hhint₂]
      exact extractLabels_patchOracle A hq r₀ S H₂ hsuc₂ hS₂ y₂
    have hval_eq : ∀ v : S, graphLabel G H₁ v.val = graphLabel G H₂ v.val :=
      fun v => congrFun (hval₁.symm.trans hval₂) v
    have hkeys₁ : reconstructKeys G H' S (extractLabels A r₀ S hint H' s₀) =
        fun v => correctQuery G H₁ v.val := hval₁ ▸ reconstructKeys_patchOracle S H₁ y₁
    have hkeys₂ : reconstructKeys G H' S (extractLabels A r₀ S hint H' s₀) =
        fun v => correctQuery G H₂ v.val := by
      rw [hval₂, hH'₂]
      exact reconstructKeys_patchOracle S H₂ y₂
    have hkey_eq : ∀ v : S, correctQuery G H₁ v.val = correctQuery G H₂ v.val :=
      fun v => congrFun (hkeys₁.symm.trans hkeys₂) v
    have hHeq : H₁ = H₂ := by
      funext qry
      by_cases hq₁ : ∃ v ∈ S, qry = correctQuery G H₁ v
      · obtain ⟨v, hv, hqv⟩ := hq₁
        have hq₂ : qry = correctQuery G H₂ v := hqv.trans (hkey_eq ⟨v, hv⟩)
        calc H₁ qry = H₁ (correctQuery G H₁ v) := by rw [hqv]
          _ = graphLabel G H₁ v := apply_correctQuery G H₁ v
          _ = graphLabel G H₂ v := hval_eq ⟨v, hv⟩
          _ = H₂ (correctQuery G H₂ v) := (apply_correctQuery G H₂ v).symm
          _ = H₂ qry := by rw [hq₂]
      · have hne₁ : ∀ v ∈ S, qry ≠ correctQuery G H₁ v := fun v hv hqv => hq₁ ⟨v, hv, hqv⟩
        have hne₂ : ∀ v ∈ S, qry ≠ correctQuery G H₂ v :=
          fun v hv hqv => hq₁ ⟨v, hv, hqv.trans (hkey_eq ⟨v, hv⟩).symm⟩
        exact (patchOracle_apply_of_ne S H₁ y₁ hne₁).symm.trans
          ((congrFun heq qry).trans (patchOracle_apply_of_ne S H₂ y₂ hne₂))
    have hyeq : y₁ = y₂ := by
      funext v
      calc y₁ v = patchOracle G S H₁ y₁ (correctQuery G H₁ v.val) :=
            (patchOracle_apply_correctQuery S H₁ y₁ v).symm
        _ = patchOracle G S H₂ y₂ (correctQuery G H₂ v.val) :=
            (hkey_eq v) ▸ congrFun heq (correctQuery G H₁ v.val)
        _ = y₂ v := patchOracle_apply_correctQuery S H₂ y₂ v
    exact Prod.ext (Subtype.ext hHeq) hyeq
  have hcard := Fintype.card_le_of_injective Φ hΦ_inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_coe,
    Cslib.BitString.card] at hcard
  exact hcard

/-- **Unified incompressibility bound for ex-post-facto pebbles**: for any `q`-query-bounded
`pROM` adversary `A` (with fixed round count and fixed per-round state schedule), any step
`r₀ : Fin (A.rounds + 1)`, and any subset `S : Finset V`, the number of oracles `H` on which `A`
succeeds and `S ⊆ exPostFactoConfig A H r₀` satisfies
`card * (2^w)^|S| ≤ 2^(A.stateLen r₀) * ((q + 1)^2)^|S| * |Oracle G w|`. -/
theorem card_subset_exPostFacto_le [Fintype V] (A : ParallelROAdversary G T w) {q : ℕ}
    (hq : A.IsQueryBounded q) (r₀ : Fin (A.rounds + 1)) (S : Finset V) :
    open Classical in
    (Finset.univ.filter fun H : Oracle G w =>
        A.succeeds H ∧ S ⊆ exPostFactoConfig A H r₀.val).card * (2 ^ w) ^ S.card ≤
      2 ^ (A.stateLen r₀) * ((q + 1) ^ 2) ^ S.card * Fintype.card (Oracle G w) := by
  classical
  let All := Finset.univ.filter fun H : Oracle G w =>
    A.succeeds H ∧ S ⊆ exPostFactoConfig A H r₀.val
  let Fiber : Cslib.BitString (A.stateLen r₀) × ExtractHint S q → Finset (Oracle G w) :=
    fun p => Finset.univ.filter fun H : Oracle G w =>
      A.succeeds H ∧ S ⊆ exPostFactoConfig A H r₀.val ∧
        A.stateAt H r₀ = p.1 ∧ mkHint A (q := q) r₀ S H = p.2
  have hsub : All ⊆ Finset.univ.biUnion Fiber := by
    intro H hH
    simp only [All, Finset.mem_filter, Finset.mem_univ, true_and] at hH
    refine Finset.mem_biUnion.mpr
      ⟨(A.stateAt H r₀, mkHint A (q := q) r₀ S H), Finset.mem_univ _, ?_⟩
    simp [Fiber, hH.1, hH.2]
  have hcard_all : All.card ≤ ∑ p : Cslib.BitString (A.stateLen r₀) × ExtractHint S q,
      (Fiber p).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc All.card * (2 ^ w) ^ S.card
      ≤ (∑ p : Cslib.BitString (A.stateLen r₀) × ExtractHint S q, (Fiber p).card) *
          (2 ^ w) ^ S.card := Nat.mul_le_mul_right _ hcard_all
    _ = ∑ p : Cslib.BitString (A.stateLen r₀) × ExtractHint S q,
          (Fiber p).card * (2 ^ w) ^ S.card := Finset.sum_mul _ _ _
    _ ≤ ∑ _ : Cslib.BitString (A.stateLen r₀) × ExtractHint S q,
          Fintype.card (Oracle G w) :=
        Finset.sum_le_sum fun p _ => card_fiber_le A hq r₀ S p.1 p.2
    _ = Fintype.card (Cslib.BitString (A.stateLen r₀) × ExtractHint S q) *
          Fintype.card (Oracle G w) := by simp
    _ = 2 ^ (A.stateLen r₀) * ((q + 1) ^ 2) ^ S.card * Fintype.card (Oracle G w) := by
        rw [Fintype.card_prod, Cslib.BitString.card, card_extractHint]

end Compression

/-! ## Alwen–Serbinenko cumulative state complexity lower bounds -/

section LowerBound

variable {V : Type} [Fintype V] [DecidableEq V] {G : OrderedDAG V} {T : Finset V} {w : ℕ}

/-- Elementary finite geometric-tail bound: for `r ≥ 2` and any `n : ℕ`,
`∑ p ∈ Finset.range n, (p : ℝ) / ((2 : ℝ) ^ r) ^ p ≤ 2 / (2 : ℝ) ^ r`. -/
private theorem sum_range_mul_div_pow_le {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    ∑ p ∈ Finset.range n, (p : ℝ) / ((2 : ℝ) ^ r) ^ p ≤ 2 / (2 : ℝ) ^ r := by
  cases n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ m =>
    have hc : (4 : ℝ) ≤ (2 : ℝ) ^ r := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_div, add_zero]
    calc _ ≤ ∑ j ∈ Finset.range m, (1 / (2 : ℝ) ^ r) * ((2 : ℝ) / 4) ^ j :=
          Finset.sum_le_sum fun j _ => by
            rw [div_pow, ← mul_div_mul_comm, one_mul, pow_succ']
            gcongr
            exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
      _ ≤ 2 / (2 : ℝ) ^ r := by
          rw [← Finset.mul_sum, geom_sum_eq (by norm_num),
            show 2 / (2 : ℝ) ^ r = (1 / (2 : ℝ) ^ r) * 2 by ring]
          gcongr
          rw [div_le_iff_of_neg (by norm_num)]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 4) m]

/-- Shared union bound over all `p`-element pebble subsets at round `r₀`. -/
private theorem card_exPostFacto_powerset_le (A : ParallelROAdversary G T w) {q : ℕ}
    (hq : A.IsQueryBounded q) (r₀ : Fin (A.rounds + 1)) (p : ℕ) (E : Finset (Oracle G w))
    (hE : ∀ H ∈ E, A.succeeds H ∧ ∃ S : Finset V, S.card = p ∧ S ⊆ exPostFactoConfig A H r₀.val) :
    E.card * (2 ^ w) ^ p ≤
      2 ^ A.stateLen r₀ * (Fintype.card V * (q + 1) ^ 2) ^ p * Fintype.card (Oracle G w) := by
  classical
  let BySet (S : Finset V) :=
    Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ S ⊆ exPostFactoConfig A H r₀.val
  have hsub : E.card ≤ ∑ S ∈ (Finset.univ : Finset V).powersetCard p, (BySet S).card :=
    (Finset.card_le_card fun H hH =>
      let ⟨hsuc, S, hSp, hS⟩ := hE H hH
      Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSp⟩,
        by simp [BySet, hsuc, hS]⟩).trans Finset.card_biUnion_le
  calc E.card * (2 ^ w) ^ p
      ≤ (∑ S ∈ (Finset.univ : Finset V).powersetCard p, (BySet S).card) * (2 ^ w) ^ p :=
        Nat.mul_le_mul_right _ hsub
    _ = ∑ S ∈ (Finset.univ : Finset V).powersetCard p, (BySet S).card * (2 ^ w) ^ p :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _ ∈ (Finset.univ : Finset V).powersetCard p,
          2 ^ A.stateLen r₀ * ((q + 1) ^ 2) ^ p * Fintype.card (Oracle G w) :=
        Finset.sum_le_sum fun S hS => by
          simpa only [BySet, (Finset.mem_powersetCard.mp hS).2] using
            card_subset_exPostFacto_le A hq r₀ S
    _ ≤ Fintype.card V ^ p *
          (2 ^ A.stateLen r₀ * ((q + 1) ^ 2) ^ p * Fintype.card (Oracle G w)) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ p)
    _ = 2 ^ A.stateLen r₀ * (Fintype.card V * (q + 1) ^ 2) ^ p * Fintype.card (Oracle G w) := by
        rw [mul_pow]; ring

/-- Lucky-guess bound: the probability that `A` succeeds while making a lucky guess
(`¬ noLuckyGuess A H`) is at most `|V| * (q + 1)^2 / 2^w`. -/
private theorem card_luckyGuess_le (A : ParallelROAdversary G T w) {q : ℕ}
    (hq : A.IsQueryBounded q) :
    open Classical in
    ((Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ ¬ noLuckyGuess A H).card : ℝ) /
        (Fintype.card (Oracle G w) : ℝ) ≤
      ((Fintype.card V * (q + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ w := by
  classical
  have hnat := card_exPostFacto_powerset_le A hq 0 1
    (Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ ¬ noLuckyGuess A H) fun H hH => by
      have ⟨hsuc, hne⟩ := (Finset.mem_filter.mp hH).2
      obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hne
      exact ⟨hsuc, {v}, Finset.card_singleton v, Finset.singleton_subset_iff.mpr hv⟩
  simp only [ParallelROAdversary.stateLen, Fin.cases_zero, pow_zero, one_mul, pow_one] at hnat
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)]
  exact_mod_cast hnat

/-- Per-round unnormalized cardinality tail bound for any event `E` of succeeding oracles having
exact ex-post-facto pebble count `p` after round `i`. -/
private theorem card_round_pebbleCount_le (A : ParallelROAdversary G T w) {q b r : ℕ}
    (hq : A.IsQueryBounded q) (hb : Fintype.card V * (q + 1) ^ 2 ≤ 2 ^ b)
    (i : Fin A.rounds) (p : ℕ) (E : Finset (Oracle G w))
    (hE : ∀ H ∈ E, A.succeeds H ∧ (exPostFactoConfig A H (i.val + 1)).card = p)
    (hexp : A.stateBits i + b * p + r * p ≤ w * p) :
    E.card * (2 ^ r) ^ p ≤ Fintype.card (Oracle G w) := by
  refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < (2 ^ w) ^ p)
  have h1 := card_exPostFacto_powerset_le A hq i.succ p E fun H hH =>
    ⟨(hE H hH).1, exPostFactoConfig A H (i.val + 1), (hE H hH).2, Finset.Subset.rfl⟩
  have h2 : 2 ^ A.stateBits i * (Fintype.card V * (q + 1) ^ 2) ^ p * (2 ^ r) ^ p ≤ (2 ^ w) ^ p :=
    (by gcongr : _ ≤ 2 ^ A.stateBits i * (2 ^ b) ^ p * (2 ^ r) ^ p).trans (by
      simpa only [← pow_mul, ← pow_add] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp)
  simp only [ParallelROAdversary.stateLen, Fin.cases_succ] at h1
  linarith [Nat.mul_le_mul_right ((2 ^ r) ^ p) h1,
    Nat.mul_le_mul_left (Fintype.card (Oracle G w)) h2]

/-- Unnormalized per-round pebble-sum bound on any event `E` of succeeding oracles. -/
private theorem round_expected_pebbles_le (A : ParallelROAdversary G T w) {q b h r : ℕ}
    (hq : A.IsQueryBounded q) (hb : Fintype.card V * (q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r + b ≤ w) (hr : 2 ≤ r) (i : Fin A.rounds) (E : Finset (Oracle G w))
    (hE : ∀ H ∈ E, A.succeeds H) :
    (h : ℝ) * ∑ H ∈ E, ((exPostFactoConfig A H (i.val + 1)).card : ℝ) ≤
      (A.stateBits i : ℝ) * (E.card : ℝ) +
        (h : ℝ) * ((2 / (2 : ℝ) ^ r) * (Fintype.card (Oracle G w) : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp only [Nat.cast_zero, zero_mul, add_zero]
    positivity
  let R := Finset.range (Fintype.card V + 1)
  let f (H : Oracle G w) := (exPostFactoConfig A H (i.val + 1)).card
  have hmaps : Set.MapsTo f (E : Set (Oracle G w)) (R : Set ℕ) :=
    fun _ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _))
  have hfiber : ∑ H ∈ E, (f H : ℝ) = ∑ p ∈ R, (p : ℝ) * ((E.filter (f · = p)).card : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm.trans (Finset.sum_congr rfl fun p _ => by
      rw [Finset.sum_congr rfl fun H hH => by rw [(Finset.mem_filter.mp hH).2],
        Finset.sum_const, nsmul_eq_mul, mul_comm])
  let k := A.stateBits i / h
  rw [show ∑ H ∈ E, ((exPostFactoConfig A H (i.val + 1)).card : ℝ) = _ from hfiber,
    ← Finset.sum_filter_add_sum_filter_not R (· ≤ k), mul_add]
  refine add_le_add ?_ ?_
  · calc _ ≤ (h : ℝ) * (k : ℝ) *
          ∑ p ∈ R.filter (· ≤ k), ((E.filter (f · = p)).card : ℝ) := by
          rw [mul_assoc, Finset.mul_sum (a := (k : ℝ))]
          gcongr with p hp
          exact_mod_cast (Finset.mem_filter.mp hp).2
      _ ≤ (A.stateBits i : ℝ) * (E.card : ℝ) := by
          gcongr
          · exact_mod_cast Nat.mul_div_le (A.stateBits i) h
          · exact_mod_cast (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_eq
              (Finset.card_eq_sum_card_fiberwise hmaps).symm
  · gcongr
    calc _ ≤ (∑ p ∈ R.filter (fun p => ¬ p ≤ k), (p : ℝ) / ((2 : ℝ) ^ r) ^ p) *
            (Fintype.card (Oracle G w) : ℝ) := by
          rw [Finset.sum_mul]
          simp_rw [div_mul_eq_mul_div, mul_div_assoc]
          gcongr with p hp
          refine (le_div_iff₀ (by positivity)).mpr ?_
          exact_mod_cast card_round_pebbleCount_le A hq hb i p (E.filter (f · = p))
            (fun H hH => ⟨hE H (Finset.mem_filter.mp hH).1, (Finset.mem_filter.mp hH).2⟩) (by
              nlinarith [Nat.lt_mul_div_succ (A.stateBits i) hh,
                Nat.mul_le_mul_left h (show A.stateBits i / h < p from
                  Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2),
                Nat.mul_le_mul_right p hw])
      _ ≤ (2 / (2 : ℝ) ^ r) * (Fintype.card (Oracle G w) : ℝ) := by
          gcongr
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            by positivity).trans (sum_range_mul_div_pow_le hr _)

/-- Core no-lucky-guess tradeoff: summing `round_expected_pebbles_le` over all rounds `i` and
dividing once by `Fintype.card (Oracle G w)`. -/
private theorem goodSet_tradeoff (A : ParallelROAdversary G T w) {c q b h r : ℕ}
    (hcmc : (c : ℕ∞) ≤ graphCMC G.toDigraph T)
    (hq : A.IsQueryBounded q) (hb : Fintype.card V * (q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r + b ≤ w) (hr : 2 ≤ r) :
    open Classical in
    ((h * c : ℕ) : ℝ) *
        (((Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ noLuckyGuess A H).card : ℝ) /
          (Fintype.card (Oracle G w) : ℝ)) ≤
      (A.cumulativeState : ℝ) *
        (((Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ noLuckyGuess A H).card : ℝ) /
          (Fintype.card (Oracle G w) : ℝ)) +
        (2 * A.rounds * h : ℝ) / (2 : ℝ) ^ r := by
  classical
  let GoodSet := Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ noLuckyGuess A H
  have hO : (0 : ℝ) < (Fintype.card (Oracle G w) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ((h * c : ℕ) : ℝ) * (GoodSet.card : ℝ) ≤
      (A.cumulativeState : ℝ) * (GoodSet.card : ℝ) +
        (2 * A.rounds * h : ℝ) / (2 : ℝ) ^ r * (Fintype.card (Oracle G w) : ℝ) := by
    calc ((h * c : ℕ) : ℝ) * (GoodSet.card : ℝ)
        = (h : ℝ) * ∑ _ ∈ GoodSet, (c : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
            ring
      _ ≤ ∑ i : Fin A.rounds, (h : ℝ) *
            ∑ H ∈ GoodSet, ((exPostFactoConfig A H (i.val + 1)).card : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            gcongr with H hH
            simpa [pebblingCMC, exPostFactoPebbling, Function.comp_def, Fin.sum_univ_def] using
              (Nat.cast_le (α := ℝ)).mpr (ENat.natCast_le_natCast.mp (hcmc.trans (graphCMC_le
                (exPostFactoPebbling_valid A H (Finset.mem_filter.mp hH).2.2))))
      _ ≤ _ := (Finset.sum_le_sum fun i _ => round_expected_pebbles_le A hq hb hw hr i GoodSet
            fun _ hH => (Finset.mem_filter.mp hH).2.1).trans_eq (by
              simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
                Finset.card_fin, nsmul_eq_mul, ParallelROAdversary.cumulativeState, Nat.cast_sum]
              ring)
  simpa [mul_div_assoc, add_div, mul_div_cancel_right₀ _ hO.ne'] using
    div_le_div_of_nonneg_right hsum hO.le

/-- Partitioning `Pr[evalGame G T w A]` into the no-lucky-guess and lucky-guess events. -/
private theorem evalGame_prob_eq_good_add_lucky (A : ParallelROAdversary G T w) :
    open Classical in
    Pr[evalGame G T w A] =
      ((Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ noLuckyGuess A H).card : ℝ) /
        (Fintype.card (Oracle G w) : ℝ) +
      ((Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ ¬ noLuckyGuess A H).card : ℝ) /
        (Fintype.card (Oracle G w) : ℝ) := by
  classical
  rw [evalGame_prob_eq, ← add_div, ← Nat.cast_add]
  congr 2
  have hdisj : Disjoint
      (Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ noLuckyGuess A H)
      (Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ ¬ noLuckyGuess A H) := by
    rw [Finset.disjoint_left]
    intro H h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext H
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  tauto

/-- **Alwen–Serbinenko cumulative-state tradeoff (multiplicative form)**: holds unconditionally
for every `q`-query-bounded `pROM` adversary `A` (with fixed round count and fixed per-round state
schedule) whenever `(c : ℕ∞) ≤ graphCMC G.toDigraph T`, `|V| * (q + 1)^2 ≤ 2^b`, `h + r + b ≤ w`,
and `2 ≤ r`. -/
theorem prom_cumulativeState_tradeoff (A : ParallelROAdversary G T w) {c q b h r : ℕ}
    (hcmc : (c : ℕ∞) ≤ graphCMC G.toDigraph T)
    (hq : A.IsQueryBounded q) (hb : Fintype.card V * (q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r + b ≤ w) (hr : 2 ≤ r) :
    ((h * c : ℕ) : ℝ) * Pr[evalGame G T w A] ≤
      (A.cumulativeState : ℝ) * Pr[evalGame G T w A] +
        (2 * A.rounds * h : ℝ) / (2 : ℝ) ^ r +
        ((h * c : ℕ) : ℝ) *
          ((Fintype.card V * (q + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ w := by
  classical
  have hprob := evalGame_prob_eq_good_add_lucky A
  have hgood := goodSet_tradeoff A hcmc hq hb hw hr
  have hlucky := card_luckyGuess_le A hq
  have hst_nonneg : (0 : ℝ) ≤ (A.cumulativeState : ℝ) *
      (((Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ ¬ noLuckyGuess A H).card : ℝ) /
        (Fintype.card (Oracle G w) : ℝ)) := by positivity
  have hcmc_lucky :
      ((h * c : ℕ) : ℝ) *
        (((Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ ¬ noLuckyGuess A H).card : ℝ) /
          (Fintype.card (Oracle G w) : ℝ)) ≤
        ((h * c : ℕ) : ℝ) *
          ((Fintype.card V * (q + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ w := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hlucky (Nat.cast_nonneg _)
  rw [hprob, mul_add, mul_add]
  linarith

/-- **Alwen–Serbinenko `pROM` Lower Bound**: any `q`-query-bounded `pROM` adversary `A` (with
fixed round count and fixed per-round state schedule) whose cumulative state is strictly below
`h * c` (where `(c : ℕ∞) ≤ graphCMC G.toDigraph T`, `|V| * (q + 1)^2 ≤ 2^b`, `h + r + b ≤ w`, and
`2 ≤ r`) evaluates `graphFunction G T H` with probability at most
`(2 * A.rounds * h) / ((h * c - A.cumulativeState) * 2^r) + |V| * (q + 1)^2 / 2^w`. -/
theorem prom_evalGame_prob_le (A : ParallelROAdversary G T w) {c q b h r : ℕ}
    (hcmc : (c : ℕ∞) ≤ graphCMC G.toDigraph T)
    (hq : A.IsQueryBounded q) (hb : Fintype.card V * (q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r + b ≤ w) (hr : 2 ≤ r)
    (hst : A.cumulativeState < h * c) :
    Pr[evalGame G T w A] ≤
      (2 * A.rounds * h : ℝ) /
        (((h * c - A.cumulativeState : ℕ) : ℝ) * (2 : ℝ) ^ r) +
      ((Fintype.card V * (q + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ w := by
  classical
  have hgood := goodSet_tradeoff A hcmc hq hb hw hr
  have hdiff_pos : (0 : ℝ) < ((h * c - A.cumulativeState : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hst)
  let pGood : ℝ :=
    ((Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ noLuckyGuess A H).card : ℝ) /
      (Fintype.card (Oracle G w) : ℝ)
  have hgood_bound : pGood ≤ (2 * A.rounds * h : ℝ) /
      (((h * c - A.cumulativeState : ℕ) : ℝ) * (2 : ℝ) ^ r) := by
    have hmul : ((h * c - A.cumulativeState : ℕ) : ℝ) * pGood ≤
        (2 * A.rounds * h : ℝ) / (2 : ℝ) ^ r := by
      rw [Nat.cast_sub hst.le, sub_mul]
      linarith
    rw [le_div_iff₀ (by positivity)]
    calc pGood * (((h * c - A.cumulativeState : ℕ) : ℝ) * (2 : ℝ) ^ r)
        = (((h * c - A.cumulativeState : ℕ) : ℝ) * pGood) * (2 : ℝ) ^ r := by ring
      _ ≤ ((2 * A.rounds * h : ℝ) / (2 : ℝ) ^ r) * (2 : ℝ) ^ r := by gcongr
      _ = (2 * A.rounds * h : ℝ) := div_mul_cancel₀ _ (by positivity)
  rw [evalGame_prob_eq_good_add_lucky]
  exact add_le_add hgood_bound (card_luckyGuess_le A hq)

/-- **End-to-end Depth-Robustness → `pROM` MHF Lower Bound**: combining
`graphCMC_ge_of_depthRobust` with `prom_evalGame_prob_le`, any `(e, d)`-depth-robust DAG `G`
(with every vertex reaching `T`) enforces cumulative state `Ω(e * d * w)` against any
`q`-query-bounded `pROM` adversary `A` (with fixed round count and fixed per-round state
schedule). -/
theorem prom_evalGame_prob_le_of_depthRobust (A : ParallelROAdversary G T w) {e d q b h r : ℕ}
    (hdr : IsDepthRobust G.toDigraph e d) (hreach : ReachesTarget G.toDigraph T)
    (hq : A.IsQueryBounded q) (hb : Fintype.card V * (q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r + b ≤ w) (hr : 2 ≤ r)
    (hst : A.cumulativeState < h * ((e + 1) * d)) :
    Pr[evalGame G T w A] ≤
      (2 * A.rounds * h : ℝ) /
        (((h * ((e + 1) * d) - A.cumulativeState : ℕ) : ℝ) * (2 : ℝ) ^ r) +
      ((Fintype.card V * (q + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ w :=
  prom_evalGame_prob_le A (graphCMC_ge_of_depthRobust hdr hreach) hq hb hw hr hst

/-! ## Extension to randomized `pROM` adversaries -/

/-- A randomized `pROM` adversary with finite coin space `Coins`, represented by the deterministic
`pROM` adversary `fix u` (each with a coin-dependent fixed round count and fixed per-round state
schedule) obtained on each coin outcome `u : Coins`. -/
structure RandomizedParallelROAdversary {V : Type*} (G : OrderedDAG V) (T : Finset V) (w : ℕ)
    (Coins : Type*) where
  /-- Deterministic `pROM` adversary obtained upon fixing private coins `u`. -/
  fix : Coins → ParallelROAdversary G T w

/-- Evaluation game for a randomized `pROM` adversary: sample private coins uniformly from
`Coins` and run `evalGame` on the coin-fixed adversary. -/
noncomputable def randomizedEvalGame {Coins : Type} [Fintype Coins] [Nonempty Coins]
    (G : OrderedDAG V) (T : Finset V) (w : ℕ)
    (A : RandomizedParallelROAdversary G T w Coins) : Game := do
  let u ← PMF.uniformOfFintype Coins
  evalGame G T w (A.fix u)

/-- Real-valued success probability of `randomizedEvalGame` as the average over private coins. -/
theorem randomizedEvalGame_prob_eq {Coins : Type} [Fintype Coins] [Nonempty Coins]
    (G : OrderedDAG V) (T : Finset V) (w : ℕ)
    (A : RandomizedParallelROAdversary G T w Coins) :
    Pr[randomizedEvalGame G T w A] =
      (∑ u : Coins, Pr[evalGame G T w (A.fix u)]) / (Fintype.card Coins : ℝ) :=
  Cslib.Probability.PMF.uniformOfFintype_bind_apply_toReal (fun u => evalGame G T w (A.fix u)) true

/-- **Randomized Alwen–Serbinenko `pROM` Lower Bound**: if every coin-fixed execution of `A` (each
with fixed round count and fixed per-round state schedule) runs at most `R` rounds, makes at most
`q` queries, and uses cumulative state at most `Smax < h * c` (where
`(c : ℕ∞) ≤ graphCMC G.toDigraph T`), then `Pr[randomizedEvalGame G T w A]` obeys the same upper
bound. -/
theorem randomized_prom_evalGame_prob_le {Coins : Type} [Fintype Coins] [Nonempty Coins]
    (A : RandomizedParallelROAdversary G T w Coins) {c R Smax q b h r : ℕ}
    (hcmc : (c : ℕ∞) ≤ graphCMC G.toDigraph T)
    (hR : ∀ u, (A.fix u).rounds ≤ R)
    (hS : ∀ u, (A.fix u).cumulativeState ≤ Smax)
    (hq : ∀ u, (A.fix u).IsQueryBounded q)
    (hb : Fintype.card V * (q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r + b ≤ w) (hr : 2 ≤ r)
    (hst : Smax < h * c) :
    Pr[randomizedEvalGame G T w A] ≤
      (2 * R * h : ℝ) / (((h * c - Smax : ℕ) : ℝ) * (2 : ℝ) ^ r) +
      ((Fintype.card V * (q + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ w := by
  let B : ℝ :=
    (2 * R * h : ℝ) / (((h * c - Smax : ℕ) : ℝ) * (2 : ℝ) ^ r) +
    ((Fintype.card V * (q + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ w
  have hpoint : ∀ u : Coins, Pr[evalGame G T w (A.fix u)] ≤ B := by
    intro u
    have hstc : (A.fix u).cumulativeState < h * c := lt_of_le_of_lt (hS u) hst
    refine (prom_evalGame_prob_le (A.fix u) hcmc (hq u) hb hw hr hstc).trans (add_le_add ?_ le_rfl)
    have hdiff_pos : (0 : ℝ) < ((h * c - Smax : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt hst)
    have hnum_le : (2 * (A.fix u).rounds * h : ℝ) ≤ (2 * R * h : ℝ) := by
      gcongr
      exact hR u
    have hden_le :
        ((h * c - Smax : ℕ) : ℝ) * (2 : ℝ) ^ r ≤
          ((h * c - (A.fix u).cumulativeState : ℕ) : ℝ) * (2 : ℝ) ^ r := by
      gcongr
      exact hS u
    exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
  rw [randomizedEvalGame_prob_eq, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc ∑ u : Coins, Pr[evalGame G T w (A.fix u)]
      ≤ ∑ _ : Coins, B := Finset.sum_le_sum fun u _ => hpoint u
    _ = B * (Fintype.card Coins : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end LowerBound

end Cslib.Crypto.MemoryHard
