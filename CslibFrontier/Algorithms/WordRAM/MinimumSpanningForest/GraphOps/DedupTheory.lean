/-
Copyright (c) 2026 vvauted, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.IndexedEdges
public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Contraction.Robust
import CslibFrontier.Foundations.Data.List.Subperm

/-!
# Pure Canonical-Pair Order and Edge Deduplication Theory

Pure combinatorial theory underlying Word-RAM linear-time edge deduplication
(`GraphOps.Dedup`): canonical ordered vertex pairs (`edgePairNat`, `pairOrderLT`, `pairIdxLT`),
filtered non-loop edge rows (`prepRows`), per-pair tie-broken minima (`IsPairMin`, `minFoldPair`),
equivalence with `dedupSimpleEdges`, and the pure scan-prefix invariant (`DedupScanPrefix`)
maintaining minimum-weight representatives across a lexicographically sorted edge-row list.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.edgePairNat`: canonical ordered endpoint pair
  `(min u v, max u v)` for an `IndexedEdge`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pairOrderLT`, `pairIdxLT`: co-lexicographic pair
  order matching `allPairs` and its index-tie-broken extension on `(u, v, idx)` triples.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.prepRows`: non-loop edge triples `(a, b, i)` from
  the first `k` edges of `es`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.IsPairMin`: first minimum-weight edge for a
  canonical unordered vertex pair.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DedupScanPrefix`: pure scan-prefix invariant over
  a `pairIdxLT`-sorted permutation of `prepRows`.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DedupScanPrefix.init`,
  `DedupScanPrefix.step_samePair`, `DedupScanPrefix.step_newPair`, `DedupScanPrefix.finish`:
  initialization, same-pair / new-pair transitions, and finalization of the deduplication scan.
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.Algorithms.Lean.Kruskal (WeightedEdge)
open Cslib.Query.MinimumSpanningForest
open Cslib.ForMathlib.List (subperm_map)

/-- Canonical ordered `(min u v, max u v)` endpoint pair of an `IndexedEdge`. -/
@[expose] def edgePairNat {n : ℕ} (e : IndexedEdge n) : ℕ × ℕ :=
  if e.u.val < e.v.val then (e.u.val, e.v.val) else (e.v.val, e.u.val)

@[local grind =] private theorem edgePairNat_fst {n : ℕ} (e : IndexedEdge n) :
    (edgePairNat e).1 = min e.u.val e.v.val := by
  dsimp only [edgePairNat]; split_ifs <;> omega

@[local grind =] private theorem edgePairNat_snd {n : ℕ} (e : IndexedEdge n) :
    (edgePairNat e).2 = max e.u.val e.v.val := by
  dsimp only [edgePairNat]; split_ifs <;> omega

private def weightedPairNat {n : ℕ} (e : WeightedEdge n ℕ) : ℕ × ℕ :=
  if e.u.val < e.v.val then (e.u.val, e.v.val) else (e.v.val, e.u.val)

private theorem sym2_eq_iff_edgePairNat_eq {n : ℕ} {e₁ e₂ : IndexedEdge n} :
    s(e₁.u, e₁.v) = s(e₂.u, e₂.v) ↔ edgePairNat e₁ = edgePairNat e₂ := by
  simp only [Sym2.eq_iff, Prod.ext_iff, Fin.ext_iff]; grind

/-- Strict co-lexicographic order on endpoint pairs, matching `allPairs n`. -/
@[expose, local grind] def pairOrderLT (p₁ p₂ : ℕ × ℕ) : Prop :=
  p₁.2 < p₂.2 ∨ (p₁.2 = p₂.2 ∧ p₁.1 < p₂.1)

/-- Endpoint pair `(r 0, r 1)` stored in a 3-word normalized edge row. -/
abbrev rowPair (r : Fin 3 → ℕ) : ℕ × ℕ := (r 0, r 1)

/-- Strict order on 3-word normalized edge rows: `pairOrderLT` on `(r 0, r 1)`, breaking ties by
original edge index `r 2`. -/
@[expose, local grind] def pairIdxLT (r₁ r₂ : Fin 3 → ℕ) : Prop :=
  pairOrderLT (r₁ 0, r₁ 1) (r₂ 0, r₂ 1) ∨ ((r₁ 0, r₁ 1) = (r₂ 0, r₂ 1) ∧ r₁ 2 < r₂ 2)

/-- 3-word normalized row `![min u v, max u v, i]` for edge `e` at index `i`. -/
@[expose] def edgeRow {n : ℕ} (e : IndexedEdge n) (i : ℕ) : Fin 3 → ℕ :=
  ![(edgePairNat e).1, (edgePairNat e).2, i]

/-- Non-loop normalized edge rows from the first `k` entries of `es`. -/
@[expose] def prepRows {n : ℕ} (es : List (IndexedEdge n)) (k : ℕ) : List (Fin 3 → ℕ) :=
  ((List.finRange es.length).take k).filterMap fun i =>
    if es[i.val].u = es[i.val].v then none else some (edgeRow es[i.val] i.val)

/-- One-step recurrence for `prepRows`. -/
theorem prepRows_succ {n : ℕ} (es : List (IndexedEdge n)) {k : ℕ} (hk : k < es.length) :
    prepRows es (k + 1) = prepRows es k ++
      (if es[k].u = es[k].v then [] else [edgeRow es[k] k]) := by
  dsimp only [prepRows]
  have htake : (List.finRange es.length).take (k + 1) =
      (List.finRange es.length).take k ++ [⟨k, hk⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk]), Option.toList_some]
    simp
  rw [htake, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> simp

/-- `prepRows es k` has at most `k` entries. -/
theorem prepRows_length_le {n : ℕ} (es : List (IndexedEdge n)) (k : ℕ) :
    (prepRows es k).length ≤ k :=
  (List.length_filterMap_le _ _).trans (by simp)

/-- Full `prepRows es es.length` is strictly increasing in edge index column `2`. -/
theorem prepRows_pairwise_idx {n : ℕ} (es : List (IndexedEdge n)) :
    (prepRows es es.length).Pairwise (fun r₁ r₂ => r₁ 2 < r₂ 2) := by
  rw [prepRows, List.take_of_length_le (by simp)]
  refine (show (List.finRange es.length).Pairwise (fun a b : Fin es.length => a.val < b.val) from
    List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simpa using h).filterMap _
      fun _ _ hij _ hr₁ _ hr₂ => by split_ifs at hr₁ hr₂; cases hr₁; cases hr₂; exact hij

/-- Every row in `prepRows es es.length` comes from a valid non-loop edge with `r 0 < r 1 < n`. -/
theorem prepRows_mem {n : ℕ} {es : List (IndexedEdge n)} {r : Fin 3 → ℕ}
    (hr : r ∈ prepRows es es.length) :
    ∃ hlt : r 2 < es.length, es[r 2].u ≠ es[r 2].v ∧
      edgePairNat es[r 2] = (r 0, r 1) ∧ r 0 < r 1 ∧ r 0 < n ∧ r 1 < n := by
  rw [prepRows, List.take_of_length_le (by simp), List.mem_filterMap] at hr
  obtain ⟨i, _, hfi⟩ := hr
  split_ifs at hfi with heq; cases hfi
  refine ⟨i.isLt, heq, rfl, ?_⟩
  change (edgePairNat es[i.val]).1 < (edgePairNat es[i.val]).2 ∧
    (edgePairNat es[i.val]).1 < n ∧ (edgePairNat es[i.val]).2 < n
  grind [Fin.val_ne_of_ne heq]

/-- Every non-loop edge `i` appears as `edgeRow es[i] i` in `prepRows es es.length`. -/
theorem mem_prepRows_of_ne {n : ℕ} {es : List (IndexedEdge n)}
    (i : Fin es.length) (hne : es[i.val].u ≠ es[i.val].v) :
    edgeRow es[i.val] i.val ∈ prepRows es es.length := by
  rw [prepRows, List.take_of_length_le (by simp), List.mem_filterMap]
  exact ⟨i, List.mem_finRange i, by simp [hne]⟩

/-- `q` is the first minimum-weight non-loop edge in `es` with canonical pair `p`. -/
@[expose] def IsPairMin {n : ℕ} (es : List (IndexedEdge n)) (p : ℕ × ℕ)
    (q : Fin es.length) : Prop :=
  es[q.val].u ≠ es[q.val].v ∧ edgePairNat es[q.val] = p ∧
  ∀ i : Fin es.length, es[i.val].u ≠ es[i.val].v → edgePairNat es[i.val] = p →
    es[q.val].weight < es[i.val].weight ∨ (es[q.val].weight = es[i.val].weight ∧ q.val ≤ i.val)

private theorem isPairMin_unique {n : ℕ} {es : List (IndexedEdge n)} {p : ℕ × ℕ}
    {q₁ q₂ : Fin es.length} (h₁ : IsPairMin es p q₁) (h₂ : IsPairMin es p q₂) : q₁ = q₂ := by
  grind [h₁.2.2 q₂ h₂.1 h₂.2.1, h₂.2.2 q₁ h₁.1 h₁.2.1]

private def minFoldPair {n : ℕ} (p : Fin n × Fin n) (es : List (WeightedEdge n ℕ)) :
    Option (WeightedEdge n ℕ) :=
  es.foldr (fun e tail =>
    if (if e.u.val < e.v.val then (e.u, e.v) else (e.v, e.u)) = p then
      match tail with
      | none => some e
      | some best => some (if e.weight ≤ best.weight then e else best)
    else tail) none

private theorem weighted_match_iff {n : ℕ} {p : Fin n × Fin n} (hp : p.1.val < p.2.val)
    (e : IndexedEdge n) :
    ((if e.toWeighted.u.val < e.toWeighted.v.val then (e.toWeighted.u, e.toWeighted.v)
      else (e.toWeighted.v, e.toWeighted.u)) = p) ↔
      (e.u ≠ e.v ∧ edgePairNat e = (p.1.val, p.2.val)) := by
  split_ifs <;> simp only [Prod.ext_iff, Fin.ext_iff, ne_eq] <;> grind

private theorem isPairMin_cons_zero {n : ℕ} {e : IndexedEdge n} {rest : List (IndexedEdge n)}
    {p : ℕ × ℕ} (he : e.u ≠ e.v ∧ edgePairNat e = p)
    (hle : ∀ j' : Fin rest.length, rest[j'.val].u ≠ rest[j'.val].v →
      edgePairNat rest[j'.val] = p → e.weight ≤ rest[j'.val].weight) :
    IsPairMin (e :: rest) p ⟨0, Nat.succ_pos _⟩ :=
  ⟨he.1, he.2, fun j hj1 hj2 => by
    cases j using Fin.cases with
    | zero => exact .inr ⟨rfl, le_rfl⟩
    | succ j' => exact (Nat.lt_or_eq_of_le (hle j' hj1 hj2)).imp id fun h => ⟨h, Nat.zero_le _⟩⟩

private theorem isPairMin_cons_succ {n : ℕ} {e : IndexedEdge n} {rest : List (IndexedEdge n)}
    {p : ℕ × ℕ} {q' : Fin rest.length} (hq' : IsPairMin rest p q')
    (hhead : ¬(e.u ≠ e.v ∧ edgePairNat e = p) ∨ rest[q'.val].weight < e.weight) :
    IsPairMin (e :: rest) p q'.succ :=
  ⟨hq'.1, hq'.2.1, fun j hj1 hj2 => by
    cases j using Fin.cases with
    | zero => exact hhead.elim (fun h => absurd ⟨hj1, hj2⟩ h) .inl
    | succ j' => exact (hq'.2.2 j' hj1 hj2).imp id fun ⟨h1, h2⟩ => ⟨h1, Nat.succ_le_succ h2⟩⟩

private theorem minFoldPair_eq_none_iff {n : ℕ} {p : Fin n × Fin n} (hp : p.1.val < p.2.val) :
    ∀ es : List (IndexedEdge n),
      minFoldPair p (es.map IndexedEdge.toWeighted) = none ↔
        ∀ i : Fin es.length, ¬(es[i.val].u ≠ es[i.val].v ∧
          edgePairNat es[i.val] = (p.1.val, p.2.val))
  | [] => by simp [minFoldPair]
  | e :: rest => by
    have hrest := minFoldPair_eq_none_iff hp rest
    rw [minFoldPair, List.map_cons, List.foldr_cons, ← minFoldPair]
    by_cases he : e.u ≠ e.v ∧ edgePairNat e = (p.1.val, p.2.val)
    · simp only [(weighted_match_iff hp e).mpr he, ↓reduceIte]
      cases minFoldPair p (rest.map IndexedEdge.toWeighted) <;>
        exact ⟨fun h => (by cases h), fun hall => absurd he (hall ⟨0, Nat.succ_pos _⟩)⟩
    · simp only [mt (weighted_match_iff hp e).mp he, ↓reduceIte, hrest]
      exact ⟨fun hall i => Fin.cases he hall i, fun hall j => hall j.succ⟩

private theorem minFoldPair_eq_some_iff {n : ℕ} {p : Fin n × Fin n} (hp : p.1.val < p.2.val) :
    ∀ (es : List (IndexedEdge n)) (ew : WeightedEdge n ℕ),
      minFoldPair p (es.map IndexedEdge.toWeighted) = some ew ↔
        ∃ q : Fin es.length, IsPairMin es (p.1.val, p.2.val) q ∧ ew = es[q.val].toWeighted
  | [], ew => by simp [minFoldPair]
  | e :: rest, ew => by
    have hrest := minFoldPair_eq_some_iff hp rest
    have hnone_iff := minFoldPair_eq_none_iff hp rest
    rw [minFoldPair, List.map_cons, List.foldr_cons, ← minFoldPair]
    by_cases he : e.u ≠ e.v ∧ edgePairNat e = (p.1.val, p.2.val)
    · simp only [(weighted_match_iff hp e).mpr he, ↓reduceIte]
      have huniq {q₀ : Fin (e :: rest).length}
          (hmin : IsPairMin (e :: rest) (p.1.val, p.2.val) q₀) :
          some (e :: rest)[q₀.val].toWeighted = some ew ↔
            ∃ q : Fin (e :: rest).length, IsPairMin (e :: rest) (p.1.val, p.2.val) q ∧
              ew = (e :: rest)[q.val].toWeighted :=
        ⟨fun h => ⟨q₀, hmin, (Option.some.inj h).symm⟩,
          fun ⟨q, hq, hew⟩ => by rw [hew, isPairMin_unique hq hmin]⟩
      cases htail : minFoldPair p (rest.map IndexedEdge.toWeighted) with
      | none =>
        exact huniq (isPairMin_cons_zero he fun j' hj1 hj2 =>
          absurd ⟨hj1, hj2⟩ (hnone_iff.mp htail j'))
      | some best =>
        obtain ⟨q', hq', rfl⟩ := (hrest best).mp htail
        simp only [IndexedEdge.toWeighted_weight]
        by_cases hw : e.weight ≤ rest[q'.val].weight
        · simp only [hw, ↓reduceIte]
          exact huniq (isPairMin_cons_zero he fun j' hj1 hj2 => by
            have := hq'.2.2 j' hj1 hj2; grind)
        · simp only [hw, ↓reduceIte]
          exact huniq (isPairMin_cons_succ hq' (.inr (Nat.lt_of_not_le hw)))
    · simp only [mt (weighted_match_iff hp e).mp he, ↓reduceIte, hrest]
      refine ⟨fun ⟨q', hq', h⟩ => ⟨q'.succ, isPairMin_cons_succ hq' (.inl he), h⟩,
        fun ⟨q, hq, h⟩ => ?_⟩
      cases q using Fin.cases with
      | zero => exact absurd ⟨hq.1, hq.2.1⟩ he
      | succ q' =>
        refine ⟨q', ⟨hq.1, hq.2.1, fun j' hj1 hj2 => ?_⟩, h⟩
        have := hq.2.2 j'.succ (by simpa using hj1) (by simpa using hj2); grind

private theorem allPairs_pairwise_pairOrderLT (n : ℕ) :
    (allPairs n).Pairwise (fun p₁ p₂ =>
      p₁.1.val < p₁.2.val ∧ p₂.1.val < p₂.2.val ∧
        pairOrderLT (p₁.1.val, p₁.2.val) (p₂.1.val, p₂.2.val)) := by
  rw [allPairs, List.pairwise_flatMap]
  refine ⟨fun b _ => List.pairwise_map.mpr
      (((List.pairwise_iff_getElem (R := fun a₁ a₂ : Fin b.val => a₁.val < a₂.val)).mpr
        fun _ _ _ _ hij => by simpa using hij).imp
        fun {a₁ a₂} ha => ⟨a₁.isLt, a₂.isLt, .inr ⟨rfl, ha⟩⟩),
    ((List.pairwise_iff_getElem (R := fun b₁ b₂ : Fin n => b₁.val < b₂.val)).mpr
      fun _ _ _ _ hij => by simpa using hij).imp
      fun {b₁ b₂} hb_lt p₁ hp₁ p₂ hp₂ => ?_⟩
  obtain ⟨a₁, _, rfl⟩ := List.mem_map.mp hp₁
  obtain ⟨a₂, _, rfl⟩ := List.mem_map.mp hp₂
  exact ⟨a₁.isLt, a₂.isLt, .inl hb_lt⟩

private theorem eq_dedupSimpleEdges_of_pairMin {n : ℕ} {es : List (IndexedEdge n)}
    {idList : List (Fin es.length)}
    (hpw : idList.Pairwise fun q₁ q₂ =>
      pairOrderLT (edgePairNat es[q₁.val]) (edgePairNat es[q₂.val]))
    (hmin : ∀ q ∈ idList, IsPairMin es (edgePairNat es[q.val]) q)
    (hcov : ∀ i : Fin es.length, es[i.val].u ≠ es[i.val].v →
      ∃ q ∈ idList, edgePairNat es[q.val] = edgePairNat es[i.val]) :
    idList.map (fun q => es[q.val].toWeighted) =
      dedupSimpleEdges (es.map IndexedEdge.toWeighted) := by
  let L₁ := idList.map fun q => es[q.val].toWeighted
  let L₂ := dedupSimpleEdges (es.map IndexedEdge.toWeighted)
  have hL2_eq : L₂ = (allPairs n).filterMap (minFoldPair · (es.map IndexedEdge.toWeighted)) := rfl
  let wLT (ew₁ ew₂ : WeightedEdge n ℕ) : Prop :=
    pairOrderLT (weightedPairNat ew₁) (weightedPairNat ew₂)
  have hpw₁ : L₁.Pairwise wLT := List.pairwise_map.mpr (hpw.imp fun h => h)
  have hpw₂ : L₂.Pairwise wLT := hL2_eq ▸ (allPairs_pairwise_pairOrderLT n).filterMap _
    fun p₁ p₂ ⟨hp₁, hp₂, hlt⟩ ew₁ hew₁ ew₂ hew₂ => by
      obtain ⟨q₁, hq₁, rfl⟩ := (minFoldPair_eq_some_iff hp₁ es ew₁).mp hew₁
      obtain ⟨q₂, hq₂, rfl⟩ := (minFoldPair_eq_some_iff hp₂ es ew₂).mp hew₂
      change pairOrderLT (edgePairNat es[q₁.val]) (edgePairNat es[q₂.val])
      rwa [hq₁.2.1, hq₂.2.1]
  have hnd₁ : L₁.Nodup := hpw₁.imp fun h he => by grind only [pairOrderLT]
  have hnd₂ : L₂.Nodup := hpw₂.imp fun h he => by grind only [pairOrderLT]
  have hmem : ∀ ew, ew ∈ L₁ ↔ ew ∈ L₂ := fun ew => ⟨fun h => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      have hmin_q := hmin q hq
      let a : Fin n := ⟨(edgePairNat es[q.val]).1,
        edgePairNat_fst es[q.val] ▸ lt_of_le_of_lt (Nat.min_le_left _ _) (Fin.isLt _)⟩
      let b : Fin n := ⟨(edgePairNat es[q.val]).2,
        edgePairNat_snd es[q.val] ▸ max_lt (Fin.isLt _) (Fin.isLt _)⟩
      have hab : a.val < b.val := by
        have hne := Fin.val_ne_of_ne hmin_q.1
        dsimp only [a, b]
        rw [edgePairNat_fst, edgePairNat_snd]
        omega
      rw [hL2_eq, List.mem_filterMap]
      exact ⟨(a, b), mem_allPairs_iff.mpr hab,
        (minFoldPair_eq_some_iff hab es _).mpr ⟨q, hmin_q, rfl⟩⟩,
    fun h => by
      rw [hL2_eq, List.mem_filterMap] at h
      obtain ⟨p, hp_all, hp_some⟩ := h
      obtain ⟨q, hq_min, rfl⟩ := (minFoldPair_eq_some_iff (allPairs_lt hp_all) es ew).mp hp_some
      obtain ⟨q', hq', heq⟩ := hcov q hq_min.1
      have hq'_min := hmin q' hq'
      rw [heq, hq_min.2.1] at hq'_min
      exact isPairMin_unique hq_min hq'_min ▸ List.mem_map.mpr ⟨q', hq', rfl⟩⟩
  exact ((List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr hmem).eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ => by grind only [pairOrderLT]) hpw₁ hpw₂

/-- When `prepRows es es.length` is empty, `dedupSimpleEdges` is the empty list. -/
theorem dedupSimpleEdges_nil_of_prepRows_empty {n : ℕ} {es : List (IndexedEdge n)}
    (hempty : (prepRows es es.length).length = 0) :
    ([] : List (IndexedEdge n)).map IndexedEdge.toWeighted =
      dedupSimpleEdges (es.map IndexedEdge.toWeighted) :=
  eq_dedupSimpleEdges_of_pairMin List.Pairwise.nil (fun _ h => by cases h) fun i hi => by
    have := List.length_pos_of_mem (mem_prepRows_of_ne i hi); omega

/-! ## Scan-Prefix Invariant over `pairIdxLT`-Sorted Rows -/

private theorem pairIdxLT_pair_lt_of_step {rows : List (Fin 3 → ℕ)} {r : ℕ}
    (hsorted : rows.Pairwise pairIdxLT) (hr1 : r + 1 < rows.length)
    (hne : rowPair (rows[r + 1]'hr1) ≠ rowPair (rows[r]'(Nat.lt_of_succ_lt hr1))) :
    pairOrderLT (rowPair (rows[r]'(Nat.lt_of_succ_lt hr1))) (rowPair (rows[r + 1]'hr1)) ∧
    ∀ j, r < j → (hjl : j < rows.length) →
      pairOrderLT (rowPair (rows[r]'(Nat.lt_of_succ_lt hr1))) (rowPair (rows[j]'hjl)) := by
  have hr_lt := Nat.lt_of_succ_lt hr1
  have hlex : pairOrderLT (rowPair (rows[r]'hr_lt)) (rowPair (rows[r + 1]'hr1)) := by
    have := List.pairwise_iff_getElem.mp hsorted r (r + 1) hr_lt hr1 (Nat.lt_succ_self r)
    grind only [pairIdxLT, pairOrderLT]
  refine ⟨hlex, fun j hj hjl => ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hjgt
  · exact hlex
  · have := List.pairwise_iff_getElem.mp hsorted (r + 1) j hr1 hjl hjgt
    grind only [pairIdxLT, pairOrderLT]

private theorem idList_step_aux {n : ℕ} {es : List (IndexedEdge n)}
    {idPref : List (Fin es.length)} {bestIdx : Fin es.length} {p : ℕ × ℕ}
    (hpw : idPref.Pairwise fun q₁ q₂ => pairOrderLT (edgePairNat es[q₁.val])
      (edgePairNat es[q₂.val]))
    (hall : ∀ q ∈ idPref, pairOrderLT (edgePairNat es[q.val]) p)
    (hpref_min : ∀ q ∈ idPref, IsPairMin es (edgePairNat es[q.val]) q)
    (hbi_cp : edgePairNat es[bestIdx.val] = p)
    (hbi_min : IsPairMin es (edgePairNat es[bestIdx.val]) bestIdx) :
    (idPref ++ [bestIdx]).Pairwise (fun q₁ q₂ =>
      pairOrderLT (edgePairNat es[q₁.val]) (edgePairNat es[q₂.val])) ∧
    (∀ q ∈ idPref ++ [bestIdx], IsPairMin es (edgePairNat es[q.val]) q) :=
  ⟨List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun q hq _ hb =>
      List.mem_singleton.mp hb ▸ hbi_cp.symm ▸ hall q hq⟩,
    fun q hq => (List.mem_append.mp hq).elim (hpref_min q)
      (fun h => List.mem_singleton.mp h ▸ hbi_min)⟩

private theorem isPairMin_of_prefix {n r : ℕ} {es : List (IndexedEdge n)} {rows : List (Fin 3 → ℕ)}
    (hr_lt : r < rows.length) (hperm : rows.Perm (prepRows es es.length)) (bestIdx : Fin es.length)
    (hbest_ne : es[bestIdx.val].u ≠ es[bestIdx.val].v)
    (hbest_pair : edgePairNat es[bestIdx.val] = rowPair (rows[r]'hr_lt))
    (hprefix_min : ∀ idx (hidx : idx ≤ r) (q : Fin es.length),
      (rows[idx]'(Nat.lt_of_le_of_lt hidx hr_lt)) 2 = q.val →
      rowPair (rows[idx]'(Nat.lt_of_le_of_lt hidx hr_lt)) = rowPair (rows[r]'hr_lt) →
        es[bestIdx.val].weight < es[q.val].weight ∨
        (es[bestIdx.val].weight = es[q.val].weight ∧ bestIdx.val ≤ q.val))
    (hlast : ∀ j (_hj : r < j) (hjl : j < rows.length),
      rowPair (rows[j]'hjl) ≠ rowPair (rows[r]'hr_lt)) :
    IsPairMin es (edgePairNat es[bestIdx.val]) bestIdx := by
  refine ⟨hbest_ne, rfl, fun i hi_ne hi_cp => ?_⟩
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp
    (hperm.symm.subset (mem_prepRows_of_ne i hi_ne))
  have hpair_idx : rowPair (rows[idx]'hidx_lt) = rowPair (rows[r]'hr_lt) := by
    rw [← hbest_pair, ← hi_cp, hidx_eq]; rfl
  exact hprefix_min idx (by_contra fun hgt => hlast idx (Nat.lt_of_not_le hgt) hidx_lt hpair_idx)
    i (by rw [hidx_eq]; rfl) hpair_idx

/-- Pure scan-prefix invariant at position `r < rows.length` of a `pairIdxLT`-sorted permutation of
`prepRows es es.length`. -/
structure DedupScanPrefix {n : ℕ} (es : List (IndexedEdge n)) (rows : List (Fin 3 → ℕ))
    (r : ℕ) (hr : r < rows.length) (idPref : List (Fin es.length))
    (bestIdx : Fin es.length) (bestPos : ℕ) : Prop where
  /-- Position of the current group's best edge is at most `r`. -/
  bp_le : bestPos ≤ r
  /-- Row `bestPos` carries edge index `bestIdx`. -/
  bp_idx : (rows[bestPos]'(Nat.lt_of_le_of_lt bp_le hr)) 2 = bestIdx.val
  /-- At most `r` groups have already been flushed before index `r`. -/
  len_le : idPref.length ≤ r
  /-- Current `bestIdx` belongs to the pair of row `r`. -/
  best_pair : edgePairNat es[bestIdx.val] = rowPair (rows[r]'hr)
  /-- Flushed edge representatives are strictly ordered under `pairOrderLT`. -/
  pref_pairwise : idPref.Pairwise fun q₁ q₂ =>
    pairOrderLT (edgePairNat es[q₁.val]) (edgePairNat es[q₂.val])
  /-- Every flushed representative strictly precedes the current pair. -/
  pref_lt : ∀ q ∈ idPref, pairOrderLT (edgePairNat es[q.val]) (rowPair (rows[r]'hr))
  /-- Every flushed representative is the global `IsPairMin` for its pair. -/
  pref_min : ∀ q ∈ idPref, IsPairMin es (edgePairNat es[q.val]) q
  /-- `bestIdx` is the minimum-weight (tie-broken by index) edge for the current pair in `0..r`. -/
  cur_min : ∀ idx (hidx : idx ≤ r) (q : Fin es.length),
    (rows[idx]'(Nat.lt_of_le_of_lt hidx hr)) 2 = q.val →
    rowPair (rows[idx]'(Nat.lt_of_le_of_lt hidx hr)) = rowPair (rows[r]'hr) →
      es[bestIdx.val].weight < es[q.val].weight ∨
      (es[bestIdx.val].weight = es[q.val].weight ∧ bestIdx.val ≤ q.val)
  /-- Every earlier pair distinct from `rowPair rows[r]` has been flushed into `idPref`. -/
  prev_cov : ∀ idx (hidx : idx ≤ r),
    rowPair (rows[idx]'(Nat.lt_of_le_of_lt hidx hr)) ≠ rowPair (rows[r]'hr) →
      ∃ q ∈ idPref, edgePairNat es[q.val] = rowPair (rows[idx]'(Nat.lt_of_le_of_lt hidx hr))

/-- Initializes `DedupScanPrefix` at row `0`. -/
theorem DedupScanPrefix.init {n : ℕ} {es : List (IndexedEdge n)} {rows : List (Fin 3 → ℕ)}
    (hk_pos : 0 < rows.length)
    (h0_lt : (rows[0]'hk_pos) 2 < es.length)
    (h0_pair : edgePairNat es[(rows[0]'hk_pos) 2] = rowPair (rows[0]'hk_pos)) :
    DedupScanPrefix es rows 0 hk_pos [] ⟨(rows[0]'hk_pos) 2, h0_lt⟩ 0 :=
  ⟨le_rfl, rfl, Nat.zero_le 0, h0_pair, .nil, fun _ h => (by cases h), fun _ h => (by cases h),
    fun idx hidx q hqv _ => by
      obtain rfl := Nat.eq_zero_of_le_zero hidx
      exact (Fin.ext hqv : (⟨(rows[0]'hk_pos) 2, h0_lt⟩ : Fin _) = q) ▸ .inr ⟨rfl, le_rfl⟩,
    fun idx hidx hpne => by obtain rfl := Nat.eq_zero_of_le_zero hidx; exact absurd rfl hpne⟩

/-- Advances `DedupScanPrefix` by one row when `rows[r + 1]` has the same endpoint pair as
`rows[r]`, selecting `nextIdx` iff its weight is strictly smaller than `bestIdx`'s weight. -/
theorem DedupScanPrefix.step_samePair {n r : ℕ} {es : List (IndexedEdge n)}
    {rows : List (Fin 3 → ℕ)} {idPref : List (Fin es.length)} {bestIdx : Fin es.length}
    {bestPos : ℕ} {hr1 : r + 1 < rows.length}
    (hpre : DedupScanPrefix es rows r (Nat.lt_of_succ_lt hr1) idPref bestIdx bestPos)
    (hsorted : rows.Pairwise pairIdxLT)
    (hbp_pair_row :
      rowPair (rows[bestPos]'(Nat.lt_of_le_of_lt hpre.bp_le (Nat.lt_of_succ_lt hr1))) =
      edgePairNat es[bestIdx.val])
    {nextIdx : Fin es.length} (hnext_idx : (rows[r + 1]'hr1) 2 = nextIdx.val)
    (hnext_pair : edgePairNat es[nextIdx.val] = rowPair (rows[r + 1]'hr1))
    (heq_pair : rowPair (rows[r + 1]'hr1) = rowPair (rows[r]'(Nat.lt_of_succ_lt hr1))) :
    let keep := ¬ es[nextIdx.val].weight < es[bestIdx.val].weight
    DedupScanPrefix es rows (r + 1) hr1 idPref
      (if keep then bestIdx else nextIdx) (if keep then bestPos else r + 1) := by
  have hr_lt := Nat.lt_of_succ_lt hr1
  have hbp_lt := Nat.lt_of_le_of_lt hpre.bp_le hr_lt
  have hidx_lt : bestIdx.val < nextIdx.val := by
    have := hbp_pair_row.trans (hpre.best_pair.trans heq_pair.symm)
    have := List.pairwise_iff_getElem.mp hsorted bestPos (r + 1) hbp_lt hr1
      (Nat.lt_succ_of_le hpre.bp_le)
    grind only [pairIdxLT, pairOrderLT, hpre.bp_idx]
  have hmk {nb : Fin es.length} {np : ℕ} (hle : np ≤ r + 1)
      (hnp : (rows[np]'(Nat.lt_of_le_of_lt hle hr1)) 2 = nb.val)
      (hcp : edgePairNat es[nb.val] = rowPair (rows[r]'hr_lt))
      (hpref_c : ∀ idx (hidx : idx ≤ r) (q : Fin es.length),
        (rows[idx]'(Nat.lt_of_le_of_lt hidx hr_lt)) 2 = q.val →
        rowPair (rows[idx]'(Nat.lt_of_le_of_lt hidx hr_lt)) = rowPair (rows[r]'hr_lt) →
        es[nb.val].weight < es[q.val].weight ∨
          (es[nb.val].weight = es[q.val].weight ∧ nb.val ≤ q.val))
      (hlast_c : es[nb.val].weight < es[nextIdx.val].weight ∨
        (es[nb.val].weight = es[nextIdx.val].weight ∧ nb.val ≤ nextIdx.val)) :
      DedupScanPrefix es rows (r + 1) hr1 idPref nb np :=
    ⟨hle, hnp, Nat.le_succ_of_le hpre.len_le, hcp.trans heq_pair.symm, hpre.pref_pairwise,
      fun q hq => heq_pair ▸ hpre.pref_lt q hq, hpre.pref_min,
      fun idx hidx q hqv hpid => (Nat.lt_or_eq_of_le hidx).elim
        (fun h => hpref_c idx (Nat.lt_succ_iff.mp h) q hqv (hpid.trans heq_pair))
        (fun h => by subst h; exact (Fin.ext (hnext_idx.symm.trans hqv) : nextIdx = q) ▸ hlast_c),
      fun idx hidx hpne => hpre.prev_cov idx (Nat.lt_succ_iff.mp
        (Nat.lt_of_le_of_ne hidx fun h => hpne (by subst h; rfl)))
        (fun h => hpne (h.trans heq_pair.symm))⟩
  dsimp only
  by_cases hw_lt : es[nextIdx.val].weight < es[bestIdx.val].weight
  · simp only [hw_lt, not_true_eq_false, ↓reduceIte]
    exact hmk le_rfl hnext_idx (hnext_pair.trans heq_pair)
      (fun idx hqr q hqv hpid => by have := hpre.cur_min idx hqr q hqv hpid; omega)
      (.inr ⟨rfl, le_rfl⟩)
  · simp only [hw_lt, not_false_eq_true, ↓reduceIte]
    exact hmk (Nat.le_succ_of_le hpre.bp_le) hpre.bp_idx hpre.best_pair hpre.cur_min (by omega)

/-- Advances `DedupScanPrefix` by one row when `rows[r + 1]` begins a new endpoint pair, flushing
`bestIdx` onto `idPref`. -/
theorem DedupScanPrefix.step_newPair {n r : ℕ} {es : List (IndexedEdge n)}
    {rows : List (Fin 3 → ℕ)} {idPref : List (Fin es.length)} {bestIdx : Fin es.length}
    {bestPos : ℕ} {hr1 : r + 1 < rows.length}
    (hpre : DedupScanPrefix es rows r (Nat.lt_of_succ_lt hr1) idPref bestIdx bestPos)
    (hperm : rows.Perm (prepRows es es.length))
    (hsorted : rows.Pairwise pairIdxLT)
    {nextIdx : Fin es.length} (hnext_idx : (rows[r + 1]'hr1) 2 = nextIdx.val)
    (hne_pair : rowPair (rows[r + 1]'hr1) ≠ rowPair (rows[r]'(Nat.lt_of_succ_lt hr1))) :
    DedupScanPrefix es rows (r + 1) hr1 (idPref ++ [bestIdx]) nextIdx (r + 1) := by
  have hr_lt := Nat.lt_of_succ_lt hr1
  have hbp_lt := Nat.lt_of_le_of_lt hpre.bp_le hr_lt
  have hbp_ne : es[bestIdx.val].u ≠ es[bestIdx.val].v := by
    obtain ⟨_, hne, _⟩ := prepRows_mem (hperm.subset (List.getElem_mem hbp_lt))
    simpa only [hpre.bp_idx] using hne
  have hnext_pair : edgePairNat es[nextIdx.val] = rowPair (rows[r + 1]'hr1) := by
    obtain ⟨_, _, hp, _⟩ := prepRows_mem (hperm.subset (List.getElem_mem hr1))
    simpa only [hnext_idx] using hp
  obtain ⟨hlex, hlt_after⟩ := pairIdxLT_pair_lt_of_step hsorted hr1 hne_pair
  have hbi_min := isPairMin_of_prefix hr_lt hperm bestIdx hbp_ne hpre.best_pair hpre.cur_min
    fun j hj hjl heqj => by grind only [pairOrderLT, hlt_after j hj hjl]
  obtain ⟨hpw_new, hmin_new⟩ := idList_step_aux hpre.pref_pairwise hpre.pref_lt hpre.pref_min
    hpre.best_pair hbi_min
  refine ⟨le_rfl, hnext_idx, by simp; have := hpre.len_le; omega, hnext_pair, hpw_new,
    fun q hq => (List.mem_append.mp hq).elim
      (fun h => by grind only [pairOrderLT, hpre.pref_lt q h])
      (fun h => by rcases List.mem_singleton.mp h; exact hpre.best_pair ▸ hlex),
    hmin_new, fun idx hidx q hqv hpid => ?_, fun idx hidx hpne => ?_⟩
  · rcases Nat.lt_or_eq_of_le hidx with hlt | rfl
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hir | rfl
      · have := List.pairwise_iff_getElem.mp hsorted idx r (hir.trans hr_lt) hr_lt hir
        grind only [pairIdxLT, pairOrderLT]
      · exact absurd hpid.symm hne_pair
    · exact (Fin.ext (hnext_idx.symm.trans hqv) : nextIdx = q) ▸ .inr ⟨rfl, le_rfl⟩
  · rcases Nat.lt_or_eq_of_le hidx with hlt | rfl
    · have hqr := Nat.lt_succ_iff.mp hlt
      by_cases hid_r : rowPair (rows[idx]'(Nat.lt_of_le_of_lt hqr hr_lt)) = rowPair (rows[r]'hr_lt)
      · exact ⟨bestIdx, List.mem_append_right _ (List.mem_singleton_self _),
          hpre.best_pair.trans hid_r.symm⟩
      · obtain ⟨q, hq, hqeq⟩ := hpre.prev_cov idx hqr hid_r
        exact ⟨q, List.mem_append_left _ hq, hqeq⟩
    · exact absurd rfl hpne

/-- Finalizes `DedupScanPrefix` at the last row `rows.length - 1`, certifying `IsPairMin` for the
trailing `bestIdx` and coverage of every non-loop edge in `es`. -/
theorem DedupScanPrefix.finish {n : ℕ} {es : List (IndexedEdge n)} {rows : List (Fin 3 → ℕ)}
    {idPref : List (Fin es.length)} {bestIdx : Fin es.length} {bestPos : ℕ}
    (hk_pos : 0 < rows.length)
    (hpre : DedupScanPrefix es rows (rows.length - 1) (Nat.sub_lt hk_pos Nat.one_pos)
      idPref bestIdx bestPos)
    (hperm : rows.Perm (prepRows es es.length)) :
    IsPairMin es (edgePairNat es[bestIdx.val]) bestIdx ∧
    ∀ i : Fin es.length, es[i.val].u ≠ es[i.val].v →
      ∃ q ∈ idPref ++ [bestIdx], edgePairNat es[q.val] = edgePairNat es[i.val] := by
  have hbp_lt := Nat.lt_of_le_of_lt hpre.bp_le (Nat.sub_lt hk_pos Nat.one_pos)
  have hbp_ne : es[bestIdx.val].u ≠ es[bestIdx.val].v := by
    obtain ⟨_, hne, _⟩ := prepRows_mem (hperm.subset (List.getElem_mem hbp_lt))
    simpa only [hpre.bp_idx] using hne
  refine ⟨isPairMin_of_prefix (Nat.sub_lt hk_pos Nat.one_pos) hperm bestIdx hbp_ne hpre.best_pair
      hpre.cur_min (fun _ hj _ => absurd hj (by omega)), fun i hi_ne => ?_⟩
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp
    (hperm.symm.subset (mem_prepRows_of_ne i hi_ne))
  have hpair_eq : rowPair rows[idx] = edgePairNat es[i.val] := by rw [hidx_eq]; rfl
  rw [← hpair_eq]
  by_cases hid_last : rowPair rows[idx] = rowPair rows[rows.length - 1]
  · exact ⟨bestIdx, List.mem_append_right _ (List.mem_singleton_self _),
      hpre.best_pair.trans hid_last.symm⟩
  · obtain ⟨q, hq, hqeq⟩ := hpre.prev_cov idx (Nat.le_pred_of_lt hidx_lt) hid_last
    exact ⟨q, List.mem_append_left _ hq, hqeq⟩

/-- Converts a finished scan result into the full `Subperm`, `dedupSimpleEdges` equality, and
minimum-weight witness postcondition. -/
theorem dedup_out_spec_of_scan {n : ℕ} {es : List (IndexedEdge n)}
    {idPref : List (Fin es.length)} {bestIdx : Fin es.length} {p : ℕ × ℕ}
    (hpw_lt : idPref.Pairwise fun q₁ q₂ => pairOrderLT (edgePairNat es[q₁.val])
      (edgePairNat es[q₂.val]))
    (hall_lt : ∀ q ∈ idPref, pairOrderLT (edgePairNat es[q.val]) p)
    (hpref_min : ∀ q ∈ idPref, IsPairMin es (edgePairNat es[q.val]) q)
    (hbi_min : IsPairMin es (edgePairNat es[bestIdx.val]) bestIdx)
    (hbi_cp : edgePairNat es[bestIdx.val] = p)
    (hcov : ∀ i : Fin es.length, es[i.val].u ≠ es[i.val].v →
      ∃ q ∈ idPref ++ [bestIdx], edgePairNat es[q.val] = edgePairNat es[i.val]) :
    let esOut := (idPref ++ [bestIdx]).map fun q => es[q.val]
    esOut.Subperm es ∧
    esOut.map IndexedEdge.toWeighted = dedupSimpleEdges (es.map IndexedEdge.toWeighted) ∧
    ∀ e ∈ es, e.u ≠ e.v →
      ∃ e' ∈ esOut, s(e'.u, e'.v) = s(e.u, e.v) ∧ e'.weight ≤ e.weight := by
  obtain ⟨hpw_full, hmin_full⟩ := idList_step_aux hpw_lt hall_lt hpref_min hbi_cp hbi_min
  have hnd : (idPref ++ [bestIdx]).Nodup := hpw_full.imp fun h heq => by grind only [pairOrderLT]
  refine ⟨by simpa [List.map_getElem_finRange] using
      (subperm_map (fun q : Fin es.length => es[q])
        (List.subperm_of_subset hnd fun q _ => List.mem_finRange q)),
    by simpa only [List.map_map, Function.comp_def] using
      eq_dedupSimpleEdges_of_pairMin hpw_full hmin_full hcov,
    fun e he hne => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨q, hq, hqeq⟩ := hcov ⟨i, hi⟩ hne
  exact ⟨es[q.val], List.mem_map.mpr ⟨q, hq, rfl⟩, sym2_eq_iff_edgePairNat_eq.mpr hqeq,
    ((hmin_full q hq).2.2 ⟨i, hi⟩ hne hqeq.symm).elim Nat.le_of_lt (fun h => h.1.le)⟩

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
