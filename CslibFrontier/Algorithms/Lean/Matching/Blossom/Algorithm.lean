/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matching.Blossom.Expand
public import CslibFrontier.Algorithms.Lean.Matching.Blossom.Contract
public import CslibFrontier.Algorithms.Lean.Matching.Blossom.Augment
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.List.SumBounds

/-!
# Edmonds' Weighted Blossom Algorithm for Minimum-Weight Perfect Matching

This module assembles the complete primal-dual weighted blossom algorithm of Edmonds on complete
graphs `Fin n` with symmetric `ℕ` edge weights `δ` ([Edmonds1965]; [KorteVygen2018], Chapter 11),
together with its induced-sublist wrapper `edmondsMinPerfectMatchingOn` for arbitrary vertex lists.

Each phase runs at most `4 * n + 2` elementary primal-dual steps (`expandStep`, `contractStep`,
`augmentStep`, `growStep`, or `dualStep`) from `PhaseState.initState n`, decreasing the number of
exposed blossoms by `2` per phase. After `n / 2` phases (for even `n`), every vertex is matched
and the primal-dual invariant `PhaseState.Valid δ` certifies via weak duality and complementary
slackness (`PhaseState.Valid.sum_fullMatching_le`) that the resulting perfect matching has minimum
total `δ`-weight over all perfect matchings.

Machine-level polynomial-time certification (`computableInPolyTime_edmondsMatching` and
`computableInPolyTime_edmondsMatchingOn_unary`) is proved in
`CslibFrontier/Computability/Complexity/Problems/Matching/Blossom.lean`, and Christofides'
polynomial-time `3/2`-approximation for metric TSP uses `edmondsMinPerfectMatchingOn` in
`CslibFrontier/Algorithms/Lean/TSP/Christofides.lean`.

## Main definitions

* `Cslib.Algorithms.Lean.Matching.PhaseState.rawEdgeDual`: computable edge-dual evaluation.
* `Cslib.Algorithms.Lean.Matching.PhaseState.OuterOuterCandidate`,
  `Cslib.Algorithms.Lean.Matching.PhaseState.OuterFreeCandidate`: typed candidate edge records for
  primal actions and dual step-size computation.
* `Cslib.Algorithms.Lean.Matching.PhaseState.computeDualDelta`: maximum valid integer dual step.
* `Cslib.Algorithms.Lean.Matching.PhaseState.phaseStep`: one primal-dual transition step.
* `Cslib.Algorithms.Lean.Matching.PhaseState.runPhase`: fuel-bounded augmenting-path search phase.
* `Cslib.Algorithms.Lean.Matching.edmondsMinPerfectMatching`: minimum-weight perfect matching on
  `Fin n`.
* `Cslib.Algorithms.Lean.Matching.edmondsMinPerfectMatchingOn`: minimum-weight perfect matching on
  an arbitrary vertex list `O : List α`.

## Main results

* `Cslib.Algorithms.Lean.Matching.endpoints_edmondsMinPerfectMatching_perm`: for even `n`,
  `edmondsMinPerfectMatching δ` is a perfect matching on `Fin n`.
* `Cslib.Algorithms.Lean.Matching.sum_edmondsMinPerfectMatching_le`: for symmetric `δ`,
  `edmondsMinPerfectMatching δ` minimizes total `δ`-weight over all perfect matchings on `Fin n`.
* `Cslib.Algorithms.Lean.Matching.endpoints_edmondsMinPerfectMatchingOn_perm`: for even `O.length`,
  `edmondsMinPerfectMatchingOn δ O` is a perfect matching on `O`.
* `Cslib.Algorithms.Lean.Matching.sum_edmondsMinPerfectMatchingOn_le`: for symmetric `δ`,
  `edmondsMinPerfectMatchingOn δ O` minimizes total `δ`-weight over all perfect matchings on `O`.

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Chapter 11.
-/

public section

namespace Cslib.Algorithms.Lean.Matching

open Cslib.Algorithms.Lean.VertexCover

variable {n : ℕ}

namespace PhaseState

/-! ### Computable edge-dual evaluation -/

/-- Computable edge-dual value `y_u + y_v + ∑_{B crossing (u,v)} z_B`, matching
`(st.toDualState.toOddSetDual hp).edgeDual e` without requiring a partition proof. -/
@[expose] def rawEdgeDual (st : PhaseState n) (e : Fin n × Fin n) : ℤ :=
  st.vertexPot e.1 + st.vertexPot e.2 +
    (((st.entries.flatMap fun fe => fe.blossom.oddSetEntries).filter fun p =>
        SimpleGraph.crossesCut p.1 s(e.1, e.2)).map fun p => (p.2 : ℤ)).sum

theorem rawEdgeDual_eq_edgeDual (st : PhaseState n) (hp : st.toDualState.IsPartition)
    (e : Fin n × Fin n) :
    st.rawEdgeDual e = (st.toDualState.toOddSetDual hp).edgeDual e := by
  rw [rawEdgeDual, OddSetDual.edgeDual]
  change st.vertexPot e.1 + st.vertexPot e.2 + _ = st.vertexPot e.1 + st.vertexPot e.2 + _
  have hflat : (st.entries.flatMap fun fe => fe.blossom.oddSetEntries) =
      (st.entries.map ForestEntry.blossom).flatMap Blossom.oddSetEntries := by
    rw [List.flatMap_map]
  rw [hflat, ← map_oddSets_verts_weight st hp, List.filter_map, List.map_map]
  rfl

/-! ### Action search and dual step size computation -/

/-- Candidate edge `(u, v)` between two distinct `outer` forest entries at indices `i₁, i₂`. -/
structure OuterOuterCandidate (n : ℕ) where
  /-- Index of the first `outer` forest entry. -/
  i₁ : ℕ
  /-- Index of the second `outer` forest entry. -/
  i₂ : ℕ
  /-- Endpoint vertex in `entries[i₁]`. -/
  u : Fin n
  /-- Endpoint vertex in `entries[i₂]`. -/
  v : Fin n

/-- Candidate edge `(u, v)` from an `outer` forest entry to a `free` entry `y` matched in
`extMatch` to a `free` entry `z`. -/
structure OuterFreeCandidate (n : ℕ) where
  /-- Endpoint vertex in the `outer` forest entry. -/
  u : Fin n
  /-- Endpoint vertex in the `free` entry `y`. -/
  v : Fin n
  /-- The `free` forest entry containing `v`. -/
  y : ForestEntry n
  /-- The `free` forest entry matched to `y` in `extMatch`. -/
  z : ForestEntry n

/-- Whether a forest entry is a zero-weight non-trivial `inner` blossom ready to be expanded. -/
@[expose] def isZeroInnerBlossom (fe : ForestEntry n) : Bool :=
  match fe.label, fe.blossom with
  | .inner, .node 0 _ _ => true
  | _, _ => false

/-- Find the index of a zero-weight non-trivial `inner` blossom to expand, if any. -/
@[expose] def findExpandIdx (st : PhaseState n) : Option ℕ :=
  st.entries.findIdx? isZeroInnerBlossom

/-- All cross-blossom candidate edges between distinct `outer` forest entries. -/
@[expose] def outerOuterCandidates (st : PhaseState n) : List (OuterOuterCandidate n) :=
  st.entries.zipIdx.flatMap fun p₁ =>
    if p₁.1.label == .outer then
      st.entries.zipIdx.flatMap fun p₂ =>
        if p₂.1.label == .outer && p₁.2 != p₂.2 then
          ((List.finRange n).filter fun u => decide (u ∈ p₁.1.blossom.verts)).flatMap fun u =>
            ((List.finRange n).filter fun v => decide (v ∈ p₂.1.blossom.verts)).map fun v =>
              ⟨p₁.2, p₂.2, u, v⟩
        else []
    else []

/-- Find a tight edge between two distinct `outer` blossoms. -/
@[expose] def findTightOuterOuter (st : PhaseState n) (δ : Fin n → Fin n → ℕ) :
    Option (OuterOuterCandidate n) :=
  st.outerOuterCandidates.find? fun c =>
    decide (st.rawEdgeDual (c.u, c.v) = 2 * (δ c.u c.v : ℤ))

/-- All cross-blossom candidate edges from an `outer` blossom to a `free` blossom `y` matched in
`st.extMatch` to a `free` blossom `z`. -/
@[expose] def outerFreeCandidates (st : PhaseState n) : List (OuterFreeCandidate n) :=
  st.entries.flatMap fun x =>
    if x.label == .outer then
      st.entries.flatMap fun y =>
        if y.label == .free then
          match findMatchedPartner st.extMatch y.blossom.base with
          | none => []
          | some zb =>
            match st.entries.find? fun z => z.blossom.base == zb with
            | none => []
            | some z =>
              ((List.finRange n).filter fun u => decide (u ∈ x.blossom.verts)).flatMap fun u =>
                ((List.finRange n).filter fun v => decide (v ∈ y.blossom.verts)).map fun v =>
                  ⟨u, v, y, z⟩
        else []
    else []

/-- Find a tight edge from an `outer` blossom to a `free` blossom `y` (with matched partner `z`)
along which the alternating forest can grow. -/
@[expose] def findTightOuterFree (st : PhaseState n) (δ : Fin n → Fin n → ℕ) :
    Option (OuterFreeCandidate n) :=
  st.outerFreeCandidates.find? fun c =>
    decide (st.rawEdgeDual (c.u, c.v) = 2 * (δ c.u c.v : ℤ))

/-- Candidate step sizes for a primal-dual update: inner blossom weights, outer–free slacks, and
outer–outer half-slacks. -/
@[expose] def dualDeltaCandidates (st : PhaseState n) (δ : Fin n → Fin n → ℕ) : List ℕ :=
  let innerW := st.entries.filterMap fun fe =>
    match fe.label, fe.blossom with
    | .inner, .node w _ _ => some w
    | _, _ => none
  let ofSlack := st.outerFreeCandidates.map fun c =>
    (2 * (δ c.u c.v : ℤ) - st.rawEdgeDual (c.u, c.v)).toNat
  let ooHalf := st.outerOuterCandidates.map fun c =>
    ((2 * (δ c.u c.v : ℤ) - st.rawEdgeDual (c.u, c.v)) / 2).toNat
  innerW ++ ofSlack ++ ooHalf

/-- Maximum valid integer dual step size `Δ` for `st` under cost function `δ`. -/
@[expose] def computeDualDelta (st : PhaseState n) (δ : Fin n → Fin n → ℕ) : ℕ :=
  (st.dualDeltaCandidates δ).min?.getD 0

/-- Whether an immediate primal action (expand, contract/augment, or grow) is available in `st`. -/
@[expose] def hasAction (st : PhaseState n) (δ : Fin n → Fin n → ℕ) : Bool :=
  st.findExpandIdx.isSome || (st.findTightOuterOuter δ).isSome || (st.findTightOuterFree δ).isSome

/-- One primal-dual step within a phase; the returned `Bool` is `true` iff an augmentation
completed the phase. -/
@[expose] def phaseStep (st : PhaseState n) (δ : Fin n → Fin n → ℕ) : PhaseState n × Bool :=
  match st.findExpandIdx with
  | some idx => (st.expandStep idx, false)
  | none =>
    match st.findTightOuterOuter δ with
    | some c =>
      if (rootPath st.entries c.i₁).head? == (rootPath st.entries c.i₂).head? then
        (st.contractStep c.i₁ c.i₂ c.u c.v, false)
      else
        (st.augmentStep c.i₁ c.i₂ c.u c.v, true)
    | none =>
      match st.findTightOuterFree δ with
      | some c => (st.growStep c.u c.v c.y c.z, false)
      | none => (st.dualStep (st.computeDualDelta δ), false)

/-- Run one augmenting-path phase for at most `fuel` elementary steps, halting as soon as an
augmentation succeeds. -/
@[expose] def runPhase : ℕ → PhaseState n → (Fin n → Fin n → ℕ) → PhaseState n
  | 0, st, _ => st
  | fuel + 1, st, δ =>
    let res := st.phaseStep δ
    if res.2 then res.1 else runPhase fuel res.1 δ

/-- Run `phases` augmenting-path phases sequentially, each bounded by `4 * n + 2` steps. -/
@[expose] def edmondsLoop : ℕ → PhaseState n → (Fin n → Fin n → ℕ) → PhaseState n
  | 0, st, _ => st
  | phases + 1, st, δ =>
    edmondsLoop phases (runPhase (4 * n + 2) st δ) δ

/-! ### Candidate list specifications -/

/-- If `st.findExpandIdx = some idx`, then `st.entries[idx]` is a zero-weight non-trivial `inner`
blossom. -/
theorem findExpandIdx_eq_some {st : PhaseState n} {idx : ℕ}
    (h : st.findExpandIdx = some idx) :
    ∃ (hidx : idx < st.entries.length) (head : BlossomSlot (Blossom n) n)
      (tail : List (BlossomSlot (Blossom n) n)),
      st.entries[idx].label = .inner ∧ st.entries[idx].blossom = .node 0 head tail := by
  obtain ⟨hidx, hpred, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simp only [isZeroInnerBlossom] at hpred
  cases hb : st.entries[idx].blossom with
  | leaf _ => simp [hb] at hpred
  | node w head tail =>
    cases hl : st.entries[idx].label <;> cases w <;> simp [hl, hb] at hpred
    exact ⟨hidx, head, tail, hl, hb⟩

/-- Characterization of membership in `outerOuterCandidates`. -/
theorem mem_outerOuterCandidates_iff (st : PhaseState n) (c : OuterOuterCandidate n) :
    c ∈ st.outerOuterCandidates ↔
      ∃ (h₁ : c.i₁ < st.entries.length) (h₂ : c.i₂ < st.entries.length),
        st.entries[c.i₁].label = .outer ∧ st.entries[c.i₂].label = .outer ∧
        c.i₁ ≠ c.i₂ ∧ c.u ∈ st.entries[c.i₁].blossom.verts ∧
        c.v ∈ st.entries[c.i₂].blossom.verts := by
  rcases c with ⟨i₁, i₂, u, v⟩
  simp only [outerOuterCandidates, List.mem_flatMap]
  constructor
  · rintro ⟨⟨fe₁, k₁⟩, hmem₁, hrest₁⟩
    by_cases ho₁ : fe₁.label = .outer
    · simp only [ho₁, beq_self_eq_true, ↓reduceIte, List.mem_flatMap] at hrest₁
      obtain ⟨⟨fe₂, k₂⟩, hmem₂, hrest₂⟩ := hrest₁
      by_cases hcond : fe₂.label = .outer ∧ k₁ ≠ k₂
      · simp only [hcond.1, beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq, hcond.2,
          not_false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_filter, List.mem_finRange,
          true_and, decide_eq_true_eq, List.mem_map] at hrest₂
        obtain ⟨u', hu', v', hv', heq⟩ := hrest₂
        cases heq
        obtain ⟨hk₁, hget₁⟩ := List.getElem?_eq_some_iff.mp (by
          simpa using (List.mem_zipIdx_iff_getElem? (l := st.entries)).mp hmem₁)
        obtain ⟨hk₂, hget₂⟩ := List.getElem?_eq_some_iff.mp (by
          simpa using (List.mem_zipIdx_iff_getElem? (l := st.entries)).mp hmem₂)
        exact ⟨hk₁, hk₂, hget₁.symm ▸ ho₁, hget₂.symm ▸ hcond.1, hcond.2,
          hget₁.symm ▸ hu', hget₂.symm ▸ hv'⟩
      · have hcf : (fe₂.label == .outer && k₁ != k₂) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
          tauto
        simp [hcf] at hrest₂
    · simp [ho₁] at hrest₁
  · rintro ⟨h₁, h₂, ho₁, ho₂, hne, hu, hv⟩
    have hm : ∀ {i : ℕ} (hi : i < st.entries.length), (st.entries[i], i) ∈ st.entries.zipIdx :=
      fun {i} hi => List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp [List.getElem_zipIdx]⟩
    refine ⟨(st.entries[i₁], i₁), hm h₁, ?_⟩
    simp only [ho₁, beq_self_eq_true, ↓reduceIte, List.mem_flatMap]
    refine ⟨(st.entries[i₂], i₂), hm h₂, ?_⟩
    simp only [ho₂, beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq, hne, not_false_eq_true,
      ↓reduceIte, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, List.mem_map]
    exact ⟨u, hu, v, hv, rfl⟩

private theorem mem_outerFreeCandidates_of_matched {st : PhaseState n}
    (hnd : (endpoints st.extMatch).Nodup)
    (hinj : ∀ a ∈ st.entries, ∀ b ∈ st.entries, a.blossom.base = b.blossom.base → a = b)
    {x y z : ForestEntry n} (hx : x ∈ st.entries) (hy : y ∈ st.entries) (hz : z ∈ st.entries)
    (hxo : x.label = .outer) (hyf : y.label = .free)
    {u v : Fin n} (hu : u ∈ x.blossom.verts) (hv_y : v ∈ y.blossom.verts)
    (hpm : PairMatched st.extMatch y.blossom.base z.blossom.base) :
    ⟨u, v, y, z⟩ ∈ st.outerFreeCandidates := by
  have hfind_p : findMatchedPartner st.extMatch y.blossom.base = some z.blossom.base :=
    (findMatchedPartner_eq_some_iff hnd).mpr hpm
  have hfind_z : (st.entries.find? fun w => w.blossom.base == z.blossom.base) = some z := by
    obtain ⟨w, hwm, hfw, hwb⟩ := List.find?_of_mem_map
      (f := fun w : ForestEntry n => w.blossom.base) (List.mem_map_of_mem hz)
    exact (hinj w hwm z hz hwb) ▸ hfw
  simp only [outerFreeCandidates, List.mem_flatMap]
  refine ⟨x, hx, ?_⟩
  simp only [hxo, beq_self_eq_true, ↓reduceIte, List.mem_flatMap]
  refine ⟨y, hy, ?_⟩
  simp only [hyf, beq_self_eq_true, ↓reduceIte, hfind_p, hfind_z, List.mem_flatMap,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
  exact ⟨u, hu, v, hv_y, rfl⟩

/-- Every candidate `c ∈ st.outerFreeCandidates` comes from an `outer` entry containing `c.u` and
a matched `free` pair `(c.y, c.z)` with `c.v ∈ c.y.blossom.verts`. -/
theorem mem_outerFreeCandidates_spec {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {c : OuterFreeCandidate n}
    (hmem : c ∈ st.outerFreeCandidates) :
    ∃ x ∈ st.entries, x.label = .outer ∧ c.u ∈ x.blossom.verts ∧
      c.y ∈ st.entries ∧ c.y.label = .free ∧ c.v ∈ c.y.blossom.verts ∧
      c.z ∈ st.entries ∧ c.z.label = .free ∧
      PairMatched st.extMatch c.y.blossom.base c.z.blossom.base := by
  rcases c with ⟨u, v, y, z⟩
  simp only [outerFreeCandidates, List.mem_flatMap] at hmem
  obtain ⟨x, hx, hrest₁⟩ := hmem
  by_cases hxo : x.label = .outer
  · simp only [hxo, beq_self_eq_true, ↓reduceIte, List.mem_flatMap] at hrest₁
    obtain ⟨y', hy', hrest₂⟩ := hrest₁
    by_cases hyf : y'.label = .free
    · simp only [hyf, beq_self_eq_true, ↓reduceIte] at hrest₂
      cases hfp : findMatchedPartner st.extMatch y'.blossom.base with
      | none => simp [hfp] at hrest₂
      | some zb =>
        simp only [hfp] at hrest₂
        cases hfz : st.entries.find? fun w => w.blossom.base == zb with
        | none => simp [hfz] at hrest₂
        | some z' =>
          simp only [hfz, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq, List.mem_map] at hrest₂
          obtain ⟨u', hu', v', hv', heq⟩ := hrest₂
          cases heq
          have hzm := List.mem_of_find?_eq_some hfz
          have hzb_b := List.find?_some hfz
          have hzb : z.blossom.base = zb := beq_iff_eq.mp hzb_b
          have hpm : PairMatched st.extMatch y.blossom.base z.blossom.base := by
            rw [hzb]
            exact (findMatchedPartner_eq_some_iff hv.extNodup).mp hfp
          obtain ⟨_, partner, hpart, hpfree, hpm'⟩ := hv.freeSpec y hy' hyf
          have hzp : z = partner :=
            (hv.base_eq_iff hzm hpart).mp (hpm.unique_right hv.extNodup hpm')
          exact ⟨x, hx, hxo, hu', hy', hyf, hv', hzm, hzp ▸ hpfree, hpm⟩
    · simp [hyf] at hrest₂
  · simp [hxo] at hrest₁

/-! ### Dual step validity and progress -/

private theorem Valid.labeledBlossom_ne {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {fe₁ fe₂ : ForestEntry n}
    (h₁ : fe₁ ∈ st.entries) (h₂ : fe₂ ∈ st.entries) (hne : fe₁ ≠ fe₂) :
    (⟨fe₁.blossom, fe₁.label⟩ : LabeledBlossom n) ≠ ⟨fe₂.blossom, fe₂.label⟩ := fun heq => by
  have hbeq : fe₁.blossom = fe₂.blossom := congrArg LabeledBlossom.blossom heq
  exact hne (hv.unique_entry_of_mem h₁ h₂ (Blossom.base_mem_verts _)
    (hbeq ▸ Blossom.base_mem_verts _))

private theorem Valid.feasible_of_ne_entry {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {fe₁ fe₂ : ForestEntry n}
    (h₁ : fe₁ ∈ st.entries) (h₂ : fe₂ ∈ st.entries) (hne : fe₁ ≠ fe₂)
    {u v : Fin n} (hu : u ∈ fe₁.blossom.verts) (hv_m : v ∈ fe₂.blossom.verts) :
    (st.toDualState.toOddSetDual hv.isPart).edgeDual (u, v) ≤ 2 * (δ u v : ℤ) :=
  hv.feasible u v fun h => hne (hv.unique_entry_of_mem h₁ h₂ hu (h ▸ hv_m))

private theorem computeDualDelta_le_of_mem {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {x : ℕ} (hx : x ∈ st.dualDeltaCandidates δ) : st.computeDualDelta δ ≤ x := by
  rw [computeDualDelta, List.min?_eq_some_min (List.ne_nil_of_mem hx)]
  exact List.min_le_of_mem hx

private theorem mem_dualDeltaCandidates_of_oo {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {c : OuterOuterCandidate n} (hc : c ∈ st.outerOuterCandidates) :
    ((2 * (δ c.u c.v : ℤ) - st.rawEdgeDual (c.u, c.v)) / 2).toNat ∈ st.dualDeltaCandidates δ := by
  simp only [dualDeltaCandidates, List.mem_append, List.mem_map]
  exact Or.inr ⟨c, hc, rfl⟩

private theorem validInnerStep_computeDualDelta {st : PhaseState n} {δ : Fin n → Fin n → ℕ} :
    st.toDualState.ValidInnerStep (st.computeDualDelta δ) := by
  intro lb hlb hinner
  obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
  dsimp only at hinner
  cases hb : fe.blossom with
  | leaf _ => trivial
  | node w head tail =>
    apply computeDualDelta_le_of_mem
    simp only [dualDeltaCandidates, List.mem_append, List.mem_filterMap]
    exact Or.inl (Or.inl ⟨fe, hfe, by simp [hinner, hb]⟩)

/-- Updating `st` by `st.computeDualDelta δ` preserves `PhaseState.Valid δ`. -/
theorem dualStep_valid_of_computeDualDelta {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hsym : ∀ a b, δ a b = δ b a) :
    (st.dualStep (st.computeDualDelta δ)).Valid δ := by
  set Δ := st.computeDualDelta δ
  set d := st.toDualState.toOddSetDual hv.isPart
  have hraw : ∀ e, st.rawEdgeDual e = d.edgeDual e :=
    fun e => rawEdgeDual_eq_edgeDual st hv.isPart e
  have hOF : ∀ fe₁ ∈ st.entries, fe₁.label = .outer → ∀ fe₂ ∈ st.entries, fe₂.label = .free →
      ∀ u ∈ fe₁.blossom.verts, ∀ v ∈ fe₂.blossom.verts,
        (Δ : ℤ) ≤ 2 * (δ u v : ℤ) - d.edgeDual (u, v) := by
    intro fe₁ hfe₁ ho₁ fe₂ hfe₂ hf₂ u hu v hv_m
    obtain ⟨_, z, hz, _, hpm⟩ := hv.freeSpec fe₂ hfe₂ hf₂
    have hmem_of := mem_outerFreeCandidates_of_matched hv.extNodup
      (fun a ha b hb hbase => (hv.base_eq_iff ha hb).mp hbase) hfe₁ hfe₂ hz ho₁ hf₂ hu hv_m hpm
    have hle : Δ ≤ (2 * (δ u v : ℤ) - st.rawEdgeDual (u, v)).toNat :=
      computeDualDelta_le_of_mem (by
        simp only [dualDeltaCandidates, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨⟨u, v, fe₂, z⟩, hmem_of, rfl⟩))
    have hfeas : d.edgeDual (u, v) ≤ 2 * (δ u v : ℤ) :=
      hv.feasible_of_ne_entry hfe₁ hfe₂ (fun h => by rw [h, hf₂] at ho₁; cases ho₁) hu hv_m
    rw [hraw] at hle
    omega
  refine valid_dualStep hv validInnerStep_computeDualDelta hOF
    (fun fe₁ hfe₁ hf₁ fe₂ hfe₂ ho₂ u hu v hv_m => by
      rw [hsym u v, OddSetDual.edgeDual_swap]
      exact hOF fe₂ hfe₂ ho₂ fe₁ hfe₁ hf₁ v hv_m u hu)
    (fun fe₁ hfe₁ ho₁ fe₂ hfe₂ ho₂ hne u hu v hv_m => ?_)
  obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hfe₁
  obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hfe₂
  have hne_i : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
  have hle : Δ ≤ ((2 * (δ u v : ℤ) - st.rawEdgeDual (u, v)) / 2).toNat :=
    computeDualDelta_le_of_mem (mem_dualDeltaCandidates_of_oo
      ((mem_outerOuterCandidates_iff st ⟨i₁, i₂, u, v⟩).mpr
        ⟨hi₁, hi₂, ho₁, ho₂, hne_i, hu, hv_m⟩))
  have hfeas : d.edgeDual (u, v) ≤ 2 * (δ u v : ℤ) :=
    hv.feasible_of_ne_entry (List.getElem_mem hi₁) (List.getElem_mem hi₂) hne hu hv_m
  rw [hraw] at hle
  change 2 * (Δ : ℤ) ≤ 2 * (δ u v : ℤ) - d.edgeDual (u, v)
  omega

/-- Whenever `0 < st.exposedCount`, updating `st` by `st.computeDualDelta δ` activates at least one
immediate primal action (expand, outer–outer tight edge, or outer–free tight edge). -/
theorem dualStep_hasAction_of_computeDualDelta {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hexp : 0 < st.exposedCount) :
    (st.dualStep (st.computeDualDelta δ)).hasAction δ = true := by
  set Δ := st.computeDualDelta δ
  set d := st.toDualState.toOddSetDual hv.isPart
  have hraw : ∀ e, st.rawEdgeDual e = d.edgeDual e :=
    fun e => rawEdgeDual_eq_edgeDual st hv.isPart e
  have hp' : (st.dualStep Δ).toDualState.IsPartition := by
    rw [toDualState_dualStep]
    exact DualState.isPartition_update hv.isPart Δ
  have hcands_ne : st.dualDeltaCandidates δ ≠ [] := by
    obtain ⟨fe₁, hfe₁, fe₂, hfe₂, hne, ho₁, ho₂⟩ := hv.exists_two_outer_of_exposedCount_pos hexp
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hfe₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hfe₂
    have hne_i : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
    exact List.ne_nil_of_mem (mem_dualDeltaCandidates_of_oo
      ((mem_outerOuterCandidates_iff st
          ⟨i₁, i₂, st.entries[i₁].blossom.base, st.entries[i₂].blossom.base⟩).mpr
        ⟨hi₁, hi₂, ho₁, ho₂, hne_i, Blossom.base_mem_verts _, Blossom.base_mem_verts _⟩))
  have hΔ_mem : Δ ∈ st.dualDeltaCandidates δ := by
    rw [show Δ = (st.dualDeltaCandidates δ).min?.getD 0 from rfl, List.min?_eq_some_min hcands_ne]
    exact List.min_mem hcands_ne
  simp only [dualDeltaCandidates, List.mem_append, List.mem_filterMap, List.mem_map] at hΔ_mem
  have hdiff_upd : ∀ {fe₁ fe₂ : ForestEntry n}, fe₁ ∈ st.entries → fe₂ ∈ st.entries →
      fe₁ ≠ fe₂ → ∀ {u v : Fin n}, u ∈ fe₁.blossom.verts → v ∈ fe₂.blossom.verts →
      (st.dualStep Δ).rawEdgeDual (u, v) =
        d.edgeDual (u, v) + (fe₁.label.sign + fe₂.label.sign) * (Δ : ℤ) := by
    intro fe₁ fe₂ h₁ h₂ hne u v hu hv_m
    rw [rawEdgeDual_eq_edgeDual (st.dualStep Δ) hp']
    simpa only [toDualState_dualStep] using DualState.edgeDual_update_diff_blossom hv.isPart
      (validInnerStep_computeDualDelta (δ := δ)) (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
      (hv.labeledBlossom_ne h₁ h₂ hne) hu hv_m
  rcases hΔ_mem with (⟨fe, hfe, hinner_w⟩ | ⟨⟨u, v, y, z⟩, hmem_of, hΔ_of⟩) |
      ⟨⟨i₁, i₂, u, v⟩, hmem_oo, hΔ_oo⟩
  · cases hb : fe.blossom with
    | leaf _ => simp [hb] at hinner_w
    | node w head tail =>
      cases hl : fe.label with
      | inner =>
        simp only [hl, hb, Option.some.injEq] at hinner_w
        subst hinner_w
        have hsome : (st.dualStep Δ).findExpandIdx.isSome = true := by
          rw [findExpandIdx, List.findIdx?_isSome, List.any_eq_true]
          exact ⟨_, List.mem_map_of_mem hfe,
            by simp [isZeroInnerBlossom, hl, hb, Blossom.updateTopWeight]⟩
        simp [hasAction, hsome]
      | _ => simp [hl, hb] at hinner_w
  · obtain ⟨x, hx, hxo, hu, hy, hyf, hv_y, hz, _, hpm⟩ := mem_outerFreeCandidates_spec hv hmem_of
    dsimp only at hu hy hyf hv_y hz hpm hΔ_of
    have hne_xy : x ≠ y := fun h => by rw [h, hyf] at hxo; cases hxo
    have hfeas : d.edgeDual (u, v) ≤ 2 * (δ u v : ℤ) :=
      hv.feasible_of_ne_entry hx hy hne_xy hu hv_y
    rw [hraw] at hΔ_of
    have htight' : (st.dualStep Δ).rawEdgeDual (u, v) = 2 * (δ u v : ℤ) := by
      rw [hdiff_upd hx hy hne_xy hu hv_y, hxo, hyf]
      simp only [BlossomLabel.sign, add_zero, one_mul]
      omega
    have hmem_of' := mem_outerFreeCandidates_of_matched (st := st.dualStep Δ) hv.extNodup
      (fun a ha b hb hbase => by
        obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
        obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
        simp only [Blossom.base_updateTopWeight] at hbase
        rw [(hv.base_eq_iff ha₀ hb₀).mp hbase])
      (List.mem_map_of_mem hx) (List.mem_map_of_mem hy) (List.mem_map_of_mem hz) hxo hyf
      (by simpa [Blossom.verts_updateTopWeight] using hu)
      (by simpa [Blossom.verts_updateTopWeight] using hv_y)
      (by simpa [dualStep, Blossom.base_updateTopWeight] using hpm)
    have hsome : ((st.dualStep Δ).findTightOuterFree δ).isSome = true :=
      List.find?_isSome.mpr ⟨_, hmem_of', by simp [htight']⟩
    simp [hasAction, hsome]
  · obtain ⟨hi₁, hi₂, ho₁, ho₂, hne_i, hu, hv_m⟩ := (mem_outerOuterCandidates_iff st _).mp hmem_oo
    dsimp only at hi₁ hi₂ ho₁ ho₂ hne_i hu hv_m hΔ_oo
    have hne_fe : st.entries[i₁] ≠ st.entries[i₂] := fun h =>
      hne_i ((List.Nodup.getElem_inj_iff hv.nodup_entries).mp h)
    have hfeas : d.edgeDual (u, v) ≤ 2 * (δ u v : ℤ) :=
      hv.feasible_of_ne_entry (List.getElem_mem hi₁) (List.getElem_mem hi₂) hne_fe hu hv_m
    obtain ⟨p, hpar⟩ := hv.parity
    have hpar_uv : Even (d.effPot u) ↔ Even (d.effPot v) :=
      (hpar _ (List.getElem_mem hi₁) (by simp [ho₁]) u hu).trans
        (hpar _ (List.getElem_mem hi₂) (by simp [ho₂]) v hv_m).symm
    obtain ⟨k, hk⟩ := OddSetDual.even_slack_of_same_effPot_parity (d := d) δ hpar_uv
    rw [hraw] at hΔ_oo
    have htight' : (st.dualStep Δ).rawEdgeDual (u, v) = 2 * (δ u v : ℤ) := by
      rw [hdiff_upd (List.getElem_mem hi₁) (List.getElem_mem hi₂) hne_fe hu hv_m, ho₁, ho₂]
      simp only [BlossomLabel.sign]
      omega
    have hmem_oo' : ⟨i₁, i₂, u, v⟩ ∈ (st.dualStep Δ).outerOuterCandidates :=
      (mem_outerOuterCandidates_iff _ _).mpr
        ⟨by simpa [dualStep] using hi₁, by simpa [dualStep] using hi₂,
          by simp [dualStep, ho₁], by simp [dualStep, ho₂], hne_i,
          by simp [dualStep, Blossom.verts_updateTopWeight, hu],
          by simp [dualStep, Blossom.verts_updateTopWeight, hv_m]⟩
    have hsome : ((st.dualStep Δ).findTightOuterOuter δ).isSome = true :=
      List.find?_isSome.mpr ⟨_, hmem_oo', by simp [htight']⟩
    simp [hasAction, hsome]

/-! ### Phase termination and invariant preservation -/

/-- Lexicographic progress measure within a single phase: `2 * st.potential` plus `1` if no
immediate primal action is available (so a dual step is required first). -/
@[expose] def phaseMeasure (st : PhaseState n) (δ : Fin n → Fin n → ℕ) : ℕ :=
  2 * st.potential + if st.hasAction δ then 0 else 1

private theorem phaseMeasure_lt_of_potential_lt {st st' : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hact : st.hasAction δ = true) (hpot : st'.potential < st.potential) :
    st'.phaseMeasure δ < st.phaseMeasure δ := by
  simp only [phaseMeasure, hact, ↓reduceIte]
  split_ifs <;> omega

/-- Specification of one primal-dual step: preserves `PhaseState.Valid δ` and either completes an
augmentation (reducing `exposedCount` by `2`) or preserves `exposedCount` while strictly decreasing
`phaseMeasure`. -/
theorem phaseStep_spec {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hsym : ∀ a b, δ a b = δ b a) (hexp : 0 < st.exposedCount) :
    let res := st.phaseStep δ
    res.1.Valid δ ∧
    ((res.2 = true ∧ res.1.exposedCount + 2 = st.exposedCount) ∨
     (res.2 = false ∧ res.1.exposedCount = st.exposedCount ∧
      res.1.phaseMeasure δ < st.phaseMeasure δ)) := by
  dsimp only [phaseStep]
  cases hexp_idx : st.findExpandIdx with
  | some idx =>
    obtain ⟨hidx, _, _, hinner, hb⟩ := findExpandIdx_eq_some hexp_idx
    exact ⟨valid_expandStep hv hsym idx, Or.inr ⟨rfl, exposedCount_expandStep hv idx,
      phaseMeasure_lt_of_potential_lt (by simp [hasAction, hexp_idx])
        (potential_expandStep_lt hv hidx hb hinner)⟩⟩
  | none =>
    cases hoo : st.findTightOuterOuter δ with
    | some c =>
      obtain ⟨hi₁, hi₂, ho₁, ho₂, hne, hu, hv_m⟩ :=
        (mem_outerOuterCandidates_iff st c).mp (List.mem_of_find?_eq_some hoo)
      have htight : (st.toDualState.toOddSetDual hv.isPart).edgeDual (c.u, c.v) =
          2 * (δ c.u c.v : ℤ) := by
        have hb := List.find?_some hoo
        rw [← rawEdgeDual_eq_edgeDual st hv.isPart]
        exact of_decide_eq_true hb
      by_cases hsame : (rootPath st.entries c.i₁).head? = (rootPath st.entries c.i₂).head?
      · simp only [hsame, beq_self_eq_true, ↓reduceIte]
        exact ⟨valid_contractStep hv hsym hi₁ hi₂ ho₁ ho₂ hne hsame hu hv_m htight,
          Or.inr ⟨trivial, exposedCount_contractStep hv hi₁ hi₂ ho₁ ho₂ hne hsame c.u c.v,
            phaseMeasure_lt_of_potential_lt (by simp [hasAction, hoo])
              (potential_contractStep_lt hv hi₁ hi₂ ho₁ ho₂ hne hsame c.u c.v)⟩⟩
      · simp only [beq_eq_false_iff_ne.mpr hsame, Bool.false_eq_true, ↓reduceIte]
        exact ⟨valid_augmentStep hv hsym hi₁ hi₂ ho₁ ho₂ hsame hu hv_m htight,
          Or.inl ⟨trivial, exposedCount_augmentStep hv hi₁ hi₂ ho₁ ho₂ hsame hu hv_m⟩⟩
    | none =>
      cases hof : st.findTightOuterFree δ with
      | some c =>
        obtain ⟨x, hx, hxo, hu, hy, hyf, hv_y, hz, hzf, hpm⟩ :=
          mem_outerFreeCandidates_spec hv (List.mem_of_find?_eq_some hof)
        have htight : (st.toDualState.toOddSetDual hv.isPart).edgeDual (c.u, c.v) =
            2 * (δ c.u c.v : ℤ) := by
          have hb := List.find?_some hof
          rw [← rawEdgeDual_eq_edgeDual st hv.isPart]
          exact of_decide_eq_true hb
        have hyz : c.y ≠ c.z := fun h => hpm.ne hv.extNodup (h ▸ rfl)
        exact ⟨valid_growStep hv hx hy hz hxo hyf hu hv_y htight hpm,
          Or.inr ⟨rfl, exposedCount_growStep hv c.u c.v hy hz hyz,
            phaseMeasure_lt_of_potential_lt (by simp [hasAction, hof])
              (potential_growStep_lt hv c.u c.v hy hz hyz (by simp [hyf]) (by simp [hzf]))⟩⟩
      | none =>
        have hact_f : st.hasAction δ = false := by simp [hasAction, hexp_idx, hoo, hof]
        refine ⟨dualStep_valid_of_computeDualDelta hv hsym,
          Or.inr ⟨rfl, exposedCount_dualStep st _, ?_⟩⟩
        simp only [phaseMeasure, hact_f, dualStep_hasAction_of_computeDualDelta hv hexp,
          Bool.false_eq_true, ↓reduceIte, potential_dualStep]
        omega

/-- A valid phase state has at most `n` external matching edges. -/
theorem Valid.extMatch_length_le {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) : st.extMatch.length ≤ n := by
  have hcard : (endpoints st.extMatch).length ≤ Fintype.card (Fin n) := hv.extNodup.length_le_card
  rw [length_endpoints, Fintype.card_fin] at hcard
  omega

/-- A valid phase state has phase measure strictly below `4 * n + 2`. -/
theorem Valid.phaseMeasure_lt {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) : st.phaseMeasure δ < 4 * n + 2 := by
  have hple := hv.potential_le
  simp only [phaseMeasure]
  split_ifs <;> omega

/-- Two runs of `runPhase` with sufficient fuel return the same phase state. -/
theorem runPhase_eq_of_lt {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hsym : ∀ a b, δ a b = δ b a) (hexp : 0 < st.exposedCount)
    {f₁ f₂ : ℕ} (h₁ : st.phaseMeasure δ < f₁) (h₂ : st.phaseMeasure δ < f₂) :
    runPhase f₁ st δ = runPhase f₂ st δ := by
  induction f₁ generalizing f₂ st with
  | zero => omega
  | succ f₁ ih =>
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      simp only [runPhase]
      obtain ⟨hv', hcase⟩ := phaseStep_spec hv hsym hexp
      rcases hcase with ⟨hdone, _⟩ | ⟨hnot, hsame_exp, hlt⟩
      · simp only [hdone, ↓reduceIte]
      · simp only [hnot, Bool.false_eq_true, ↓reduceIte]
        exact ih hv' (hsame_exp ▸ hexp) (by omega) (by omega)

/-- Within `fuel > st.phaseMeasure δ` steps, `runPhase` finds an augmenting path and reduces
`exposedCount` by `2` while preserving `PhaseState.Valid δ`. -/
theorem runPhase_spec (fuel : ℕ) {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hsym : ∀ a b, δ a b = δ b a)
    (hexp : 0 < st.exposedCount) (hfuel : st.phaseMeasure δ < fuel) :
    (runPhase fuel st δ).Valid δ ∧ (runPhase fuel st δ).exposedCount + 2 = st.exposedCount := by
  induction fuel generalizing st with
  | zero => omega
  | succ fuel ih =>
    simp only [runPhase]
    obtain ⟨hv', hcase⟩ := phaseStep_spec hv hsym hexp
    rcases hcase with ⟨hdone, hdec⟩ | ⟨hnot, hsame_exp, hlt⟩
    · simp only [hdone, ↓reduceIte]
      exact ⟨hv', hdec⟩
    · simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      have ⟨hv_end, hdec_end⟩ := ih hv' (hsame_exp ▸ hexp) (by omega)
      exact ⟨hv_end, hsame_exp ▸ hdec_end⟩

/-- Running `phases` phases from a valid state with `2 * phases` exposed top-level blossoms
produces a valid state with `0` exposed top-level blossoms. -/
theorem edmondsLoop_spec (phases : ℕ) {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hsym : ∀ a b, δ a b = δ b a)
    (hexp : st.exposedCount = 2 * phases) :
    (edmondsLoop phases st δ).Valid δ ∧ (edmondsLoop phases st δ).exposedCount = 0 := by
  induction phases generalizing st with
  | zero =>
    simp only [edmondsLoop]
    exact ⟨hv, hexp⟩
  | succ phases ih =>
    simp only [edmondsLoop]
    obtain ⟨hv₁, hdec₁⟩ := runPhase_spec (4 * n + 2) hv hsym (by omega) hv.phaseMeasure_lt
    exact ih hv₁ (by omega)

/-! ### Dual magnitude bounds for polynomial-time bit-length certification -/

private theorem exists_allEdges_inside_of_mem_oddSetEntries :
    ∀ {b : Blossom n}, b.StructValid → ∀ p ∈ b.oddSetEntries,
      ∃ e ∈ b.allEdges, e.1 ∈ p.1 ∧ e.2 ∈ p.1
  | .leaf _, _, _, hp => by rw [Blossom.oddSetEntries_leaf] at hp; cases hp
  | .node w head tail, hb, p, hp => by
    rw [Blossom.oddSetEntries_node, List.mem_cons] at hp
    obtain ⟨hlen, hsub, _, halign, _⟩ := (Blossom.structValid_node_iff w head tail).mp hb
    rcases hp with rfl | hp
    · have h0 := halign 0 (by simp)
      have h1 : (head :: tail)[(0 + 1) % (head :: tail).length]'(Nat.mod_lt _ (by simp)) =
          tail[0]'(by omega) := by
        have hmod : 1 % (tail.length + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        simp [hmod]
      refine ⟨head.edge.toPair, ?_, ?_, ?_⟩
      · rw [Blossom.allEdges_node]
        exact List.mem_append_right _ List.mem_cons_self
      · dsimp only
        exact Blossom.mem_verts_node_iff.mpr ⟨head, List.mem_cons_self, h0.1⟩
      · dsimp only
        exact Blossom.mem_verts_node_iff.mpr
          ⟨tail[0]'(by omega), List.mem_cons_of_mem _ (List.getElem_mem (by omega)),
            h1 ▸ h0.2⟩
    · rw [List.mem_flatMap] at hp
      obtain ⟨s, hs, hsp⟩ := hp
      have hsz := Blossom.sizeOf_sub_lt_node_of_mem w head tail hs
      obtain ⟨e, he, h1, h2⟩ := exists_allEdges_inside_of_mem_oddSetEntries (hsub s hs) p hsp
      refine ⟨e, ?_, h1, h2⟩
      rw [Blossom.allEdges_node]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs, he⟩)
termination_by b => sizeOf b
decreasing_by exact hsz

private theorem length_oddSetEntries_eq_nonTrivialCount :
    ∀ (b : Blossom n), b.oddSetEntries.length = b.nonTrivialCount
  | .leaf _ => by simp [Blossom.oddSetEntries_leaf, Blossom.nonTrivialCount_leaf]
  | .node w head tail => by
    rw [Blossom.oddSetEntries_node, Blossom.nonTrivialCount_node, List.length_cons,
      List.length_flatMap]
    have hmap : ((head :: tail).map fun s => s.sub.oddSetEntries.length) =
        ((head :: tail).map fun s => s.sub.nonTrivialCount) :=
      List.map_congr_left fun s hs => by
        have hsz := Blossom.sizeOf_sub_lt_node_of_mem w head tail hs
        exact length_oddSetEntries_eq_nonTrivialCount s.sub
    rw [hmap]
    omega
termination_by b => sizeOf b
decreasing_by exact hsz

/-- **Dual upper bound**: while `0 < st.exposedCount`, every vertex has `effPot v ≤ 2 * W`
whenever all edge weights satisfy `δ ≤ W`. -/
theorem Valid.effPot_le_two_mul {st : PhaseState n} {δ : Fin n → Fin n → ℕ} {W : ℕ}
    (hv : st.Valid δ) (hexp : 0 < st.exposedCount) (hW : ∀ u v, δ u v ≤ W) (v : Fin n) :
    (st.toDualState.toOddSetDual hv.isPart).effPot v ≤ 2 * (W : ℤ) := by
  obtain ⟨fe₁, hfe₁, fe₂, hfe₂, hne_fe, hexp₁, hexp₂⟩ :=
    hv.exists_two_exposed_of_exposedCount_pos hexp
  exact DualState.effPot_le_two_mul_bound hv.isPart hW hv.feasible
    (List.mem_map_of_mem hfe₁) (List.mem_map_of_mem hfe₂) (hv.labeledBlossom_ne hfe₁ hfe₂ hne_fe)
    (Blossom.base_mem_verts _) (Blossom.base_mem_verts _)
    (hv.exposedNonneg fe₁ hfe₁ hexp₁) (hv.exposedNonneg fe₂ hfe₂ hexp₂) v

/-- **Dual lower bound**: while `0 < st.exposedCount`, every vertex has `-2 * W ≤ effPot v`
whenever all edge weights satisfy `δ ≤ W`. -/
theorem Valid.neg_two_mul_le_effPot {st : PhaseState n} {δ : Fin n → Fin n → ℕ} {W : ℕ}
    (hv : st.Valid δ) (hexp : 0 < st.exposedCount) (hW : ∀ u v, δ u v ≤ W) (v : Fin n) :
    -(2 * (W : ℤ)) ≤ (st.toDualState.toOddSetDual hv.isPart).effPot v := by
  set d := st.toDualState.toOddSetDual hv.isPart
  have htight_lb : ∀ e : Fin n × Fin n, d.edgeDual e = 2 * (δ e.1 e.2 : ℤ) →
      (e.1 = v ∨ e.2 = v) → -(2 * (W : ℤ)) ≤ d.effPot v := by
    rintro ⟨a, b⟩ ht hinc
    dsimp only at ht hinc
    have hsub := OddSetDual.edgeDual_eq_effPot_add_sub d a b
    have hnn : (0 : ℤ) ≤ ((d.oddSets.filter fun B => decide (s(a, b) ∈ B.verts.sym2)).map
        fun B => (B.weight : ℤ)).sum :=
      List.sum_map_nonneg fun _ _ => Nat.cast_nonneg _
    have hle1 : d.effPot a ≤ 2 * (W : ℤ) := hv.effPot_le_two_mul hexp hW a
    have hle2 : d.effPot b ≤ 2 * (W : ℤ) := hv.effPot_le_two_mul hexp hW b
    rcases hinc with rfl | rfl <;> omega
  obtain ⟨lb, hlb, hv_lb⟩ := hv.isPart.2.2 v
  obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
  by_cases hbase : v = fe.blossom.base
  · subst hbase
    by_cases hmem : fe.blossom.base ∈ endpoints st.extMatch
    · obtain ⟨e, he, hinc⟩ := mem_endpoints.mp hmem
      exact htight_lb e (hv.extTight e he) (hinc.imp Eq.symm Eq.symm)
    · have hnn : 0 ≤ d.effPot fe.blossom.base := hv.exposedNonneg fe hfe hmem
      omega
  · have hperm := Blossom.endpoints_internalMatching_perm (hv.entry_structValid hfe)
    have hmem_ep : v ∈ endpoints fe.blossom.internalMatching := by
      have h1 := hperm.symm.subset (Finset.mem_toList.mpr hv_lb)
      exact (List.mem_cons.mp h1).resolve_left hbase
    obtain ⟨e, he, hinc⟩ := mem_endpoints.mp hmem_ep
    exact htight_lb e (hv.blossomTight fe hfe e (Blossom.mem_allEdges_of_mem_internalMatching he))
      (hinc.imp Eq.symm Eq.symm)

/-- **Odd-set weight bound**: while `0 < st.exposedCount`, every nested odd-set weight `z_B` is at
most `2 * W` whenever `δ ≤ W`. -/
theorem Valid.oddSet_weight_le {st : PhaseState n} {δ : Fin n → Fin n → ℕ} {W : ℕ}
    (hv : st.Valid δ) (hexp : 0 < st.exposedCount) (hW : ∀ u v, δ u v ≤ W)
    {B : OddSet n} (hB : B ∈ (st.toDualState.toOddSetDual hv.isPart).oddSets) :
    B.weight ≤ 2 * W := by
  set d := st.toDualState.toOddSetDual hv.isPart
  simp only [d, DualState.toOddSetDual, toDualState, List.mem_flatMap, List.mem_attach, true_and,
    Subtype.exists, List.mem_map] at hB
  obtain ⟨lb, ⟨fe, hfe, rfl⟩, hBlb⟩ := hB
  have hp_mem : (B.verts, B.weight) ∈ fe.blossom.oddSetEntries := by
    rw [← Blossom.toOddSets_verts_weight fe.blossom (hv.entry_structValid hfe)]
    exact List.mem_map_of_mem hBlb
  obtain ⟨e, he, h1, h2⟩ := exists_allEdges_inside_of_mem_oddSetEntries
    (hv.entry_structValid hfe) (B.verts, B.weight) hp_mem
  have htight : d.edgeDual (e.1, e.2) = 2 * (δ e.1 e.2 : ℤ) := hv.blossomTight fe hfe e he
  have hsub := OddSetDual.edgeDual_eq_effPot_add_sub d e.1 e.2
  have hB_in : B ∈ d.oddSets.filter fun C => decide (s(e.1, e.2) ∈ C.verts.sym2) := by
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true (Finset.mk_mem_sym2_iff.mpr ⟨h1, h2⟩)⟩
    simp only [d, DualState.toOddSetDual, toDualState, List.mem_flatMap, List.mem_attach, true_and,
      Subtype.exists]
    exact ⟨⟨fe.blossom, fe.label⟩, List.mem_map_of_mem hfe, hBlb⟩
  have hBw_le : (B.weight : ℤ) ≤
      ((d.oddSets.filter fun C => decide (s(e.1, e.2) ∈ C.verts.sym2)).map
        fun C => (C.weight : ℤ)).sum :=
    List.single_le_sum_map (fun _ _ => Nat.cast_nonneg _) hB_in
  have hle1 : d.effPot e.1 ≤ 2 * (W : ℤ) := hv.effPot_le_two_mul hexp hW e.1
  have hle2 : d.effPot e.2 ≤ 2 * (W : ℤ) := hv.effPot_le_two_mul hexp hW e.2
  omega

/-- **Vertex-potential magnitude bound**: while `0 < st.exposedCount`, every vertex potential
satisfies `(st.vertexPot v).natAbs ≤ 2 * (n + 1) * W` whenever `δ ≤ W`. -/
theorem Valid.vertexPot_natAbs_le {st : PhaseState n} {δ : Fin n → Fin n → ℕ} {W : ℕ}
    (hv : st.Valid δ) (hexp : 0 < st.exposedCount) (hW : ∀ u v, δ u v ≤ W) (v : Fin n) :
    (st.vertexPot v).natAbs ≤ 2 * (n + 1) * W := by
  set d := st.toDualState.toOddSetDual hv.isPart
  have hlen_odd : d.oddSets.length ≤ n := by
    have h1 : d.oddSets.length = (st.entries.map fun fe => fe.blossom.nonTrivialCount).sum := by
      have hlen_m := congrArg List.length (map_oddSets_verts_weight st hv.isPart)
      simp only [List.length_map, List.length_flatMap] at hlen_m
      rw [hlen_m]
      congr 1
      simp only [List.map_map, Function.comp_def]
      exact List.map_congr_left fun fe _ => length_oddSetEntries_eq_nonTrivialCount fe.blossom
    exact h1 ▸ hv.sum_nonTrivialCount_le
  set filt := d.oddSets.filter fun B => decide (v ∈ B.verts)
  have hfilt_len : filt.length ≤ n := (List.length_filter_le _ _).trans hlen_odd
  have hsum_nn : (0 : ℤ) ≤ (filt.map fun B => (B.weight : ℤ)).sum :=
    List.sum_map_nonneg fun _ _ => Nat.cast_nonneg _
  have hsum_le : (filt.map fun B => (B.weight : ℤ)).sum ≤ (n : ℤ) * (2 * (W : ℤ)) := by
    have h1 : (filt.map fun B => (B.weight : ℤ)).sum ≤ (filt.length : ℤ) * (2 * (W : ℤ)) :=
      List.sum_map_le_length_mul fun B hB => by
        have := hv.oddSet_weight_le hexp hW (List.mem_filter.mp hB).1
        omega
    exact h1.trans (Int.mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfilt_len) (by omega))
  have heff_def : d.effPot v = st.vertexPot v + (filt.map fun B => (B.weight : ℤ)).sum := rfl
  have hhi : d.effPot v ≤ 2 * (W : ℤ) := hv.effPot_le_two_mul hexp hW v
  have hlo : -(2 * (W : ℤ)) ≤ d.effPot v := hv.neg_two_mul_le_effPot hexp hW v
  have hbound_z : ((2 * (n + 1) * W : ℕ) : ℤ) = (n : ℤ) * (2 * (W : ℤ)) + 2 * (W : ℤ) := by
    push_cast
    rw [mul_add, mul_one, add_mul, mul_comm 2 (n : ℤ), mul_assoc]
  omega

end PhaseState

/-! ### Top-level algorithm and optimality theorems -/

/-- Symmetrize an arbitrary cost function `δ` on `Fin n` by mirroring the upper triangle
`i.val ≤ j.val`. Equals `δ` whenever `δ` is symmetric. -/
@[expose] def symmCost (δ : Fin n → Fin n → ℕ) (i j : Fin n) : ℕ :=
  if i.val ≤ j.val then δ i j else δ j i

theorem symmCost_symm (δ : Fin n → Fin n → ℕ) (a b : Fin n) :
    symmCost δ a b = symmCost δ b a := by
  simp only [symmCost]
  rcases lt_trichotomy a.val b.val with h | h | h
  · simp [Nat.le_of_lt h, Nat.not_le.mpr h]
  · have : a = b := Fin.ext h
    subst this
    simp
  · simp [Nat.le_of_lt h, Nat.not_le.mpr h]

theorem symmCost_eq_of_symm {δ : Fin n → Fin n → ℕ} (hsym : ∀ a b, δ a b = δ b a) :
    symmCost δ = δ := by
  funext i j
  simp only [symmCost]
  split_ifs
  · rfl
  · exact hsym j i

theorem symmCost_le {δ : Fin n → Fin n → ℕ} {W : ℕ} (hW : ∀ a b, δ a b ≤ W) (a b : Fin n) :
    symmCost δ a b ≤ W := by
  simp only [symmCost]
  split_ifs <;> exact hW _ _

/-- **Edmonds' weighted blossom algorithm** on `Fin n`: computes a minimum-weight perfect matching
on the complete graph `Fin n` with symmetric `ℕ` edge weights `δ`. On odd `n`, returns `[]`; on
asymmetric inputs, symmetrizes via `symmCost` so all intermediate primal-dual states stay valid. -/
@[expose] def edmondsMinPerfectMatching (δ : Fin n → Fin n → ℕ) : List (Fin n × Fin n) :=
  if n % 2 = 0 then
    (PhaseState.edmondsLoop (n / 2) (PhaseState.initState n) (symmCost δ)).fullMatching
  else []

/-- For even `n`, `edmondsMinPerfectMatching δ` is a perfect matching on `Fin n`. -/
theorem endpoints_edmondsMinPerfectMatching_perm {δ : Fin n → Fin n → ℕ}
    (heven : Even n) :
    (endpoints (edmondsMinPerfectMatching δ)).Perm (List.finRange n) := by
  have hmod : n % 2 = 0 := Nat.even_iff.mp heven
  simp only [edmondsMinPerfectMatching, hmod, ↓reduceIte]
  have h2 : (PhaseState.initState n).exposedCount = 2 * (n / 2) := by
    rw [PhaseState.exposedCount_initState]
    obtain ⟨k, rfl⟩ := heven
    omega
  obtain ⟨hv, hexp⟩ := PhaseState.edmondsLoop_spec (n / 2)
    (PhaseState.valid_initState n (symmCost δ) heven) (symmCost_symm δ) h2
  exact hv.endpoints_fullMatching_perm hexp

/-- **Optimality of Edmonds' weighted blossom algorithm** ([Edmonds1965]; [KorteVygen2018],
Chapter 11): for symmetric `ℕ` edge weights `δ`, `edmondsMinPerfectMatching δ` has minimum total
`δ`-weight over all perfect matchings on `Fin n`. -/
theorem sum_edmondsMinPerfectMatching_le {δ : Fin n → Fin n → ℕ}
    (hsym : ∀ a b, δ a b = δ b a)
    {M' : List (Fin n × Fin n)} (hM' : (endpoints M').Perm (List.finRange n)) :
    ((edmondsMinPerfectMatching δ).map fun e => δ e.1 e.2).sum ≤
      (M'.map fun e => δ e.1 e.2).sum := by
  have heven : Even n := ⟨M'.length, by
    have hlen := hM'.length_eq
    rw [length_endpoints, List.length_finRange] at hlen
    omega⟩
  have hmod : n % 2 = 0 := Nat.even_iff.mp heven
  simp only [edmondsMinPerfectMatching, hmod, ↓reduceIte, symmCost_eq_of_symm hsym]
  have h2 : (PhaseState.initState n).exposedCount = 2 * (n / 2) := by
    rw [PhaseState.exposedCount_initState]
    obtain ⟨k, rfl⟩ := heven
    omega
  obtain ⟨hv, hexp⟩ :=
    PhaseState.edmondsLoop_spec (n / 2) (PhaseState.valid_initState n δ heven) hsym h2
  exact hv.sum_fullMatching_le hexp hM'

/-- **Edmonds' weighted blossom algorithm on an arbitrary vertex list `O`**: computes a
minimum-weight perfect matching on `O` under symmetric `ℕ` edge weights `δ`. -/
@[expose] def edmondsMinPerfectMatchingOn {α : Type*} (δ : α → α → ℕ) (O : List α) :
    List (α × α) :=
  liftEdges O (edmondsMinPerfectMatching (inducedCost O δ))

/-- For a vertex list `O` of even length, `edmondsMinPerfectMatchingOn δ O` is a perfect matching
on `O`. -/
theorem endpoints_edmondsMinPerfectMatchingOn_perm {α : Type*} {δ : α → α → ℕ} {O : List α}
    (heven : Even O.length) :
    (endpoints (edmondsMinPerfectMatchingOn δ O)).Perm O :=
  endpoints_liftEdges_perm (endpoints_edmondsMinPerfectMatching_perm heven)

/-- For symmetric `δ`, `edmondsMinPerfectMatchingOn δ O` has minimum total `δ`-weight over all
perfect matchings on `O`. -/
theorem sum_edmondsMinPerfectMatchingOn_le {α : Type*} {δ : α → α → ℕ} {O : List α}
    (hsym : ∀ a b, δ a b = δ b a)
    {M' : List (α × α)} (hM' : (endpoints M').Perm O) :
    ((edmondsMinPerfectMatchingOn δ O).map fun e => δ e.1 e.2).sum ≤
      (M'.map fun e => δ e.1 e.2).sum :=
  sum_liftEdges_le
    (fun _ hM₀ => sum_edmondsMinPerfectMatching_le (δ := inducedCost O δ)
      (fun i j => hsym O[i] O[j]) hM₀) hM'

/-- Cast congruence for `edmondsMinPerfectMatching` projected to natural-number endpoint pairs. -/
theorem edmondsMinPerfectMatching_congr {n m : ℕ} (h : n = m)
    {δ₁ : Fin n → Fin n → ℕ} {δ₂ : Fin m → Fin m → ℕ}
    (hδ : ∀ (i j : Fin n), δ₁ i j = δ₂ (i.cast h) (j.cast h)) :
    (edmondsMinPerfectMatching δ₁).map (fun e => (e.1.val, e.2.val)) =
      (edmondsMinPerfectMatching δ₂).map (fun e => (e.1.val, e.2.val)) := by
  subst h
  have hfeq : δ₁ = δ₂ := funext fun i => funext fun j => hδ i j
  rw [hfeq]

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

/-- Boundary witness (`K_0`): empty graph produces the empty matching. -/
private example : edmondsMinPerfectMatching (n := 0) (fun _ _ => 0) = [] := rfl

/-- Witness 1 (`K_4`): `edmondsMinPerfectMatching` produces a perfect matching on `Fin 4` of exact
optimal weight `2`. -/
private example :
    let δ : Fin 4 → Fin 4 → ℕ := fun i j =>
      if (i.val + j.val = 1) ∨ (i.val + j.val = 5) then 1 else 3
    let M := edmondsMinPerfectMatching δ
    (endpoints M).Perm (List.finRange 4) ∧ (M.map fun e => δ e.1 e.2).sum = 2 := by
  intro δ M
  have hsym : ∀ a b : Fin 4, δ a b = δ b a := by decide
  have hperm : (endpoints M).Perm (List.finRange 4) :=
    endpoints_edmondsMinPerfectMatching_perm (by decide)
  have hle : (M.map fun e => δ e.1 e.2).sum ≤ 2 := by
    have h := sum_edmondsMinPerfectMatching_le (δ := δ) hsym
      (M' := [(0, 1), (2, 3)]) (by decide)
    exact h.trans (by decide)
  have hge : 2 ≤ (M.map fun e => δ e.1 e.2).sum := by
    let d : OddSetDual 4 := ⟨fun _ => 1, []⟩
    have hfeas : d.IsFeasible fun u v => 2 * (δ u v : ℤ) := by
      change ∀ u v : Fin 4, u ≠ v → d.edgeDual (u, v) ≤ 2 * (δ u v : ℤ)
      decide
    have hopt := OddSetDual.sum_le_of_scaledDual (δ := δ) hfeas
      (M := [(0, 1), (2, 3)]) (by decide)
      (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)
      (by intro B hB; cases hB) hperm
    exact le_trans (by decide) hopt
  exact ⟨hperm, by omega⟩

/-- Witness 2 (`K_6` two-triangle blossom): vertices `{0, 1, 2}` and `{3, 4, 5}` form weight-1
triangles joined by a bridge `(2, 3)` of weight `2` (all other cross edges weight `4`). Any pure
vertex-potential dual falls short, while `edmondsMinPerfectMatching` produces a perfect matching of
exact optimal weight `4`. -/
private example :
    let δ : Fin 6 → Fin 6 → ℕ := fun i j =>
      if i = j then 0
      else if (i.val < 3 ∧ j.val < 3) ∨ (3 ≤ i.val ∧ 3 ≤ j.val) then 1
      else if (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then 2
      else 4
    let M := edmondsMinPerfectMatching δ
    (endpoints M).Perm (List.finRange 6) ∧ (M.map fun e => δ e.1 e.2).sum = 4 := by
  intro δ M
  have hsym : ∀ a b : Fin 6, δ a b = δ b a := by decide
  have hperm : (endpoints M).Perm (List.finRange 6) :=
    endpoints_edmondsMinPerfectMatching_perm (by decide)
  have hle : (M.map fun e => δ e.1 e.2).sum ≤ 4 := by
    have h := sum_edmondsMinPerfectMatching_le (δ := δ) hsym
      (M' := [(0, 1), (2, 3), (4, 5)]) (by decide)
    exact h.trans (by decide)
  have hge : 4 ≤ (M.map fun e => δ e.1 e.2).sum := by
    let B : OddSet 6 := ⟨{0, 1, 2}, 2, by decide⟩
    let d : OddSetDual 6 := ⟨fun _ => 1, [B]⟩
    have hfeas : d.IsFeasible fun u v => 2 * (δ u v : ℤ) := by
      change ∀ u v : Fin 6, u ≠ v → d.edgeDual (u, v) ≤ 2 * (δ u v : ℤ)
      decide
    have hopt := OddSetDual.sum_le_of_scaledDual (δ := δ) hfeas
      (M := [(0, 1), (2, 3), (4, 5)]) (by decide)
      (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> decide)
      (by
        intro C hC _
        simp only [d, List.mem_singleton] at hC
        subst hC
        decide) hperm
    exact le_trans (by decide) hopt
  exact ⟨hperm, by omega⟩

/-- Witness 3 (`edmondsMinPerfectMatchingOn` on a `List ℕ` subset): induced-sublist wrapper finds
a perfect matching on `[10, 11, 13, 15]` of weight at most `3` under absolute-difference cost. -/
private example :
    let δ : ℕ → ℕ → ℕ := fun a b => if a ≤ b then b - a else a - b
    let O : List ℕ := [10, 11, 13, 15]
    let M := edmondsMinPerfectMatchingOn δ O
    (endpoints M).Perm O ∧ (M.map fun e => δ e.1 e.2).sum ≤ 3 := by
  intro δ O M
  have hsym : ∀ a b : ℕ, δ a b = δ b a := fun a b => by dsimp only [δ]; split_ifs <;> omega
  refine ⟨endpoints_edmondsMinPerfectMatchingOn_perm (by decide), ?_⟩
  have h := sum_edmondsMinPerfectMatchingOn_le (δ := δ) (O := O) hsym
    (M' := [(10, 11), (13, 15)]) (by decide)
  exact h.trans (by decide)

end Witnesses

end Cslib.Algorithms.Lean.Matching
