/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matching.Blossom.DualUpdate
import CslibFrontier.Foundations.Data.List.Finset

/-!
# Alternating-Forest State, Optimality Extraction, Grow, and Dual Steps

This module defines the primal-dual alternating-forest state (`ForestEntry`, `PhaseState`) for
Edmonds' weighted blossom algorithm on complete graphs `Fin n` ([Edmonds1965]; [KorteVygen2018],
Chapter 11), proves the phase invariant (`PhaseState.Valid`), derives perfect-matching optimality
when no exposed blossom remains (`PhaseState.Valid.sum_fullMatching_le`), and implements the
initialization (`initState`), phase reset (`startPhase`), tree-growth (`growStep`), and integer
primal-dual (`dualStep`) transitions with potential bounds.

This is part of Milestone 3 (`#20970`) toward Edmonds' polynomial-time weighted blossom algorithm
and polynomial-time Christofides `3/2`-approximation for metric TSP.

## Main definitions

* `Cslib.Algorithms.Lean.Matching.ForestEntry`: top-level labeled blossom with optional tree parent
  edge.
* `Cslib.Algorithms.Lean.Matching.PhaseState`: primal-dual and alternating-forest state.
* `Cslib.Algorithms.Lean.Matching.PhaseState.Valid`: full primal-dual, alternating-forest,
  parent-before-child ordering, and parity invariant.
* `Cslib.Algorithms.Lean.Matching.PhaseState.potential`: phase termination potential `Φ ≤ 2 * n`.
* `Cslib.Algorithms.Lean.Matching.PhaseState.initState`, `PhaseState.startPhase`,
  `PhaseState.growStep`, `PhaseState.dualStep`: state transitions.

## Main results

* `PhaseState.Valid.endpoints_fullMatching_perm`, `PhaseState.Valid.sum_fullMatching_le`: when
  `st.exposedCount = 0`, `st.fullMatching` is a minimum-weight perfect matching on `Fin n`.
* `PhaseState.Valid.potential_le`: `st.potential ≤ 2 * n`.
* `PhaseState.valid_initState`, `PhaseState.valid_startPhase`: initialization and phase reset
  preserve `Valid`.
* `PhaseState.valid_growStep`, `PhaseState.potential_growStep_lt`: tree growth preserves `Valid`
  and strictly decreases `potential`.
* `PhaseState.valid_dualStep`: dual step preserves `Valid`.

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Chapter 11.
-/

public section

namespace Cslib.Algorithms.Lean.Matching

open Cslib.Algorithms.Lean.VertexCover

variable {n : ℕ}

/-! ### Undirected matching membership helpers -/

/-- Whether an unordered edge `{a, b}` appears in an edge list `M` (in either orientation). -/
@[expose] def PairMatched (M : List (Fin n × Fin n)) (a b : Fin n) : Prop :=
  (a, b) ∈ M ∨ (b, a) ∈ M

theorem PairMatched.symm {M : List (Fin n × Fin n)} {a b : Fin n} (h : PairMatched M a b) :
    PairMatched M b a :=
  Or.symm h

theorem PairMatched.mem_endpoints_left {M : List (Fin n × Fin n)} {a b : Fin n}
    (h : PairMatched M a b) : a ∈ endpoints M := by
  rcases h with h | h
  · exact mem_endpoints.mpr ⟨(a, b), h, Or.inl rfl⟩
  · exact mem_endpoints.mpr ⟨(b, a), h, Or.inr rfl⟩

theorem PairMatched.mem_endpoints_right {M : List (Fin n × Fin n)} {a b : Fin n}
    (h : PairMatched M a b) : b ∈ endpoints M :=
  h.symm.mem_endpoints_left

theorem PairMatched.unique_right {M : List (Fin n × Fin n)} (hnd : (endpoints M).Nodup)
    {a b c : Fin n} (hb : PairMatched M a b) (hc : PairMatched M a c) : b = c := by
  induction M with
  | nil => cases hb with | inl h => cases h | inr h => cases h
  | cons e M ih =>
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hne, h1M⟩, h2M, hndM⟩ := hnd
    have hnot : ∀ x, ¬ PairMatched M e.1 x ∧ ¬ PairMatched M e.2 x := fun x =>
      ⟨fun h => h1M h.mem_endpoints_left, fun h => h2M h.mem_endpoints_left⟩
    rcases hb with hb | hb <;> rcases List.mem_cons.mp hb with hbe | hbM <;>
      rcases hc with hc | hc <;> rcases List.mem_cons.mp hc with hce | hcM
    · exact (Prod.mk.inj (hbe.trans hce.symm)).2
    · exact absurd (Or.inl hcM) (hbe ▸ (hnot c).1)
    · subst hbe
      exact absurd (Prod.mk.inj hce).2 (by simpa using hne)
    · exact absurd (Or.inr hcM) (hbe ▸ (hnot c).1)
    · exact absurd (Or.inl hbM) (hce ▸ (hnot b).1)
    · exact ih hndM (Or.inl hbM) (Or.inl hcM)
    · exact absurd (Or.inl hbM) (hce ▸ (hnot b).2)
    · exact ih hndM (Or.inl hbM) (Or.inr hcM)
    · subst hbe
      exact absurd (Prod.mk.inj hce).1.symm (by simpa using hne)
    · exact absurd (Or.inl hcM) (hbe ▸ (hnot c).2)
    · exact (Prod.mk.inj (hbe.trans hce.symm)).1
    · exact absurd (Or.inr hcM) (hbe ▸ (hnot c).2)
    · exact absurd (Or.inr hbM) (hce ▸ (hnot b).1)
    · exact ih hndM (Or.inr hbM) (Or.inl hcM)
    · exact absurd (Or.inr hbM) (hce ▸ (hnot b).2)
    · exact ih hndM (Or.inr hbM) (Or.inr hcM)

theorem PairMatched.ne {M : List (Fin n × Fin n)} (hnd : (endpoints M).Nodup)
    {a b : Fin n} (h : PairMatched M a b) : a ≠ b := by
  induction M with
  | nil => cases h with | inl h => cases h | inr h => cases h
  | cons e M ih =>
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases h with h | h <;> rcases List.mem_cons.mp h with he | hM
    · subst he; exact hnd.1.1
    · exact ih hnd.2.2 (Or.inl hM)
    · subst he; exact Ne.symm hnd.1.1
    · exact ih hnd.2.2 (Or.inr hM)

/-- Find the vertex matched to `a` in `M`, if any. -/
@[expose] def findMatchedPartner (M : List (Fin n × Fin n)) (a : Fin n) : Option (Fin n) :=
  M.findSome? fun e => if e.1 = a then some e.2 else if e.2 = a then some e.1 else none

theorem findMatchedPartner_isSome_iff {M : List (Fin n × Fin n)} {a : Fin n} :
    (findMatchedPartner M a).isSome ↔ a ∈ endpoints M := by
  rw [findMatchedPartner, Option.isSome_iff_ne_none, ne_eq, List.findSome?_eq_none_iff,
    mem_endpoints]
  push Not
  constructor
  · rintro ⟨⟨u, v⟩, huv, hne⟩
    refine ⟨(u, v), huv, ?_⟩
    by_cases hu : u = a
    · exact Or.inl hu.symm
    · by_cases hv : v = a
      · exact Or.inr hv.symm
      · simp [hu, hv] at hne
  · rintro ⟨⟨u, v⟩, huv, rfl | rfl⟩
    · exact ⟨(a, v), huv, by simp⟩
    · exact ⟨(u, a), huv, by split_ifs <;> simp_all⟩

theorem findMatchedPartner_eq_some_iff {M : List (Fin n × Fin n)} (hnd : (endpoints M).Nodup)
    {a b : Fin n} : findMatchedPartner M a = some b ↔ PairMatched M a b := by
  have hsome_pair : ∀ c, findMatchedPartner M a = some c → PairMatched M a c := by
    intro c hc
    obtain ⟨l₁, ⟨u, v⟩, l₂, hM, hval, _⟩ := List.findSome?_eq_some_iff.mp hc
    have huv : (u, v) ∈ M := hM ▸ List.mem_append_right _ List.mem_cons_self
    dsimp only at hval
    split_ifs at hval with hu hv
    · subst hu
      cases hval
      exact Or.inl huv
    · subst hv
      cases hval
      exact Or.inr huv
  constructor
  · exact hsome_pair b
  · intro hab
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
      (findMatchedPartner_isSome_iff.mpr hab.mem_endpoints_left)
    exact (PairMatched.unique_right hnd (hsome_pair c hc) hab) ▸ hc

/-- Remove the first edge matching `{a, b}` (in either orientation) from `M`. -/
@[expose] def removeMatchingEdge (M : List (Fin n × Fin n)) (a b : Fin n) :
    List (Fin n × Fin n) :=
  M.eraseP fun e => decide ((e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a))

theorem removeMatchingEdge_sublist (M : List (Fin n × Fin n)) (a b : Fin n) :
    (removeMatchingEdge M a b).Sublist M :=
  List.eraseP_sublist

theorem removeMatchingEdge_subset (M : List (Fin n × Fin n)) (a b : Fin n) :
    removeMatchingEdge M a b ⊆ M :=
  (removeMatchingEdge_sublist M a b).subset

private theorem removeMatchingEdge_split {M : List (Fin n × Fin n)} {a b : Fin n}
    (h : PairMatched M a b) :
    ∃ l₁ e l₂, M = l₁ ++ e :: l₂ ∧ removeMatchingEdge M a b = l₁ ++ l₂ ∧
      (e = (a, b) ∨ e = (b, a)) := by
  let p : Fin n × Fin n → Bool := fun e => decide ((e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a))
  obtain ⟨e, he_mem, hp_e⟩ : ∃ e ∈ M, p e = true := by
    rcases h with h | h
    · exact ⟨(a, b), h, decide_eq_true (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨(b, a), h, decide_eq_true (Or.inr ⟨rfl, rfl⟩)⟩
  obtain ⟨e', l₁, l₂, _, hp, hM, he⟩ := List.exists_of_eraseP (p := p) he_mem hp_e
  rcases of_decide_eq_true hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨l₁, e', l₂, hM, he, Or.inl (Prod.ext h1 h2)⟩
  · exact ⟨l₁, e', l₂, hM, he, Or.inr (Prod.ext h1 h2)⟩

theorem endpoints_removeMatchingEdge_perm {M : List (Fin n × Fin n)} {a b : Fin n}
    (h : PairMatched M a b) :
    (a :: b :: endpoints (removeMatchingEdge M a b)).Perm (endpoints M) := by
  obtain ⟨l₁, e, l₂, hM, hrem, he⟩ := removeMatchingEdge_split h
  rw [hrem, hM, endpoints_append, endpoints_append, endpoints]
  have h1 : (e.1 :: e.2 :: (endpoints l₁ ++ endpoints l₂)).Perm
      (endpoints l₁ ++ e.1 :: e.2 :: endpoints l₂) :=
    (List.Perm.cons e.1 (List.perm_middle (l₁ := endpoints l₁) (l₂ := endpoints l₂)).symm).trans
      (List.perm_middle (l₁ := endpoints l₁)).symm
  rcases he with rfl | rfl
  · exact h1
  · exact (List.Perm.swap _ _ _).trans h1

theorem pairMatched_removeMatchingEdge_iff {M : List (Fin n × Fin n)} (hnd : (endpoints M).Nodup)
    {a b x y : Fin n} (hab : PairMatched M a b) :
    PairMatched (removeMatchingEdge M a b) x y ↔
      PairMatched M x y ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b := by
  constructor
  · intro hxy
    have hperm := endpoints_removeMatchingEdge_perm hab
    have hnd' : (a :: b :: endpoints (removeMatchingEdge M a b)).Nodup := hperm.nodup_iff.mpr hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
    obtain ⟨⟨_, ha_ep⟩, hb_ep, _⟩ := hnd'
    have hsub := removeMatchingEdge_subset M a b
    refine ⟨hxy.imp (fun h => hsub h) (fun h => hsub h), ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact ha_ep hxy.mem_endpoints_left
    · rintro rfl; exact hb_ep hxy.mem_endpoints_left
    · rintro rfl; exact ha_ep hxy.mem_endpoints_right
    · rintro rfl; exact hb_ep hxy.mem_endpoints_right
  · rintro ⟨hM_xy, hxa, hxb, hya, hyb⟩
    obtain ⟨l₁, e, l₂, hM, hrem, he⟩ := removeMatchingEdge_split hab
    rw [hM] at hM_xy
    rw [hrem]
    have hmem : ∀ {p : Fin n × Fin n}, p ∈ l₁ ++ e :: l₂ → p ≠ e → p ∈ l₁ ++ l₂ := by
      intro p hp hne
      rcases List.mem_append.mp hp with h1 | h2
      · exact List.mem_append_left _ h1
      · rcases List.mem_cons.mp h2 with rfl | h2
        · exact absurd rfl hne
        · exact List.mem_append_right _ h2
    rcases hM_xy with h1 | h1
    · refine Or.inl (hmem h1 fun hpe => ?_)
      rcases he with rfl | rfl
      · exact hxa (Prod.mk.inj hpe).1
      · exact hxb (Prod.mk.inj hpe).1
    · refine Or.inr (hmem h1 fun hpe => ?_)
      rcases he with rfl | rfl
      · exact hya (Prod.mk.inj hpe).1
      · exact hyb (Prod.mk.inj hpe).1

/-! ### Alternating-forest state and invariants -/

/-- A top-level blossom entry in the alternating forest. -/
structure ForestEntry (n : ℕ) where
  /-- The top-level blossom tree. -/
  blossom : Blossom n
  /-- Alternating-forest label (`outer`, `inner`, or `free`). -/
  label : BlossomLabel
  /-- Tree parent edge `(u, v)` with `u` in the parent blossom and `v` in `blossom`, or `none`
  for exposed roots and `free` blossoms. -/
  parentEdge : Option (Fin n × Fin n)

/-- Full primal-dual and alternating-forest state for Edmonds' weighted blossom algorithm. -/
structure PhaseState (n : ℕ) where
  /-- Integer vertex potentials `y : Fin n → ℤ`. -/
  vertexPot : Fin n → ℤ
  /-- Top-level forest entries in parent-before-child order. -/
  entries : List (ForestEntry n)
  /-- External matching edges between bases of distinct top-level blossoms. -/
  extMatch : List (Fin n × Fin n)

namespace PhaseState

/-- Extract the underlying `DualState n` (forgetting parent pointers and external matching). -/
@[expose] def toDualState (st : PhaseState n) : DualState n where
  vertexPot := st.vertexPot
  topLevel := st.entries.map fun fe => ⟨fe.blossom, fe.label⟩

/-- Full matching carried by `st`: external matching edges plus internal matching edges of all
top-level blossoms. -/
@[expose] def fullMatching (st : PhaseState n) : List (Fin n × Fin n) :=
  st.extMatch ++ st.entries.flatMap fun fe => fe.blossom.internalMatching

/-- Number of exposed (unmatched) top-level blossoms in `st`. -/
@[expose] def exposedCount (st : PhaseState n) : ℕ :=
  st.entries.countP fun fe => decide (fe.blossom.base ∉ endpoints st.extMatch)

/-- Number of vertices currently belonging to `outer` top-level blossoms. -/
@[expose] def outerVertsCount (st : PhaseState n) : ℕ :=
  (st.entries.filter fun fe => fe.label == .outer).map (fun fe => fe.blossom.verts.card) |>.sum

/-- Total count of non-trivial blossoms (nested or top-level) inside non-`outer` top-level
entries. -/
@[expose] def nonOuterNonTrivialCount (st : PhaseState n) : ℕ :=
  (st.entries.filter fun fe => fe.label != .outer).map
    (fun fe => fe.blossom.nonTrivialCount) |>.sum

/-- Phase termination potential: `(n - outerVertsCount) + nonOuterNonTrivialCount`.
Bounded by `2 * n` (`Valid.potential_le`), strictly decreased by `growStep` for distinct `free`
entries `y, z` (`potential_growStep_lt`), and preserved by `dualStep` (`potential_dualStep`). -/
@[expose] def potential (st : PhaseState n) : ℕ :=
  (n - st.outerVertsCount) + st.nonOuterNonTrivialCount

/-- Complete primal-dual and alternating-forest invariant of `PhaseState n` with respect to
cost function `δ : Fin n → Fin n → ℕ` (under `2 * δ` scaling). -/
structure Valid (st : PhaseState n) (δ : Fin n → Fin n → ℕ) : Prop where
  /-- Top-level blossoms are structurally valid and partition `Fin n`. -/
  isPart : st.toDualState.IsPartition
  /-- Dual feasibility for doubled costs `2 * δ`. -/
  feasible : (st.toDualState.toOddSetDual isPart).IsFeasible fun u v => 2 * (δ u v : ℤ)
  /-- External matching endpoints are duplicate-free. -/
  extNodup : (endpoints st.extMatch).Nodup
  /-- Every external matching endpoint is the base of some top-level blossom. -/
  extBases : ∀ v ∈ endpoints st.extMatch, ∃ fe ∈ st.entries, fe.blossom.base = v
  /-- Every external matching edge is dual-tight. -/
  extTight : ∀ e ∈ st.extMatch,
    (st.toDualState.toOddSetDual isPart).edgeDual e = 2 * (δ e.1 e.2 : ℤ)
  /-- Every cycle edge inside every top-level blossom is dual-tight. -/
  blossomTight : ∀ fe ∈ st.entries, ∀ e ∈ fe.blossom.allEdges,
    (st.toDualState.toOddSetDual isPart).edgeDual e = 2 * (δ e.1 e.2 : ℤ)
  /-- Every `free` entry has no parent edge and is matched to another `free` entry. -/
  freeSpec : ∀ fe ∈ st.entries, fe.label = .free →
    fe.parentEdge = none ∧
    ∃ partner ∈ st.entries, partner.label = .free ∧
      PairMatched st.extMatch fe.blossom.base partner.blossom.base
  /-- Every root `outer` entry (`parentEdge = none`) is exposed. -/
  outerRootSpec : ∀ fe ∈ st.entries, fe.label = .outer → fe.parentEdge = none →
    fe.blossom.base ∉ endpoints st.extMatch
  /-- Every non-root `outer` entry has an earlier `inner` parent matched to it by `extMatch`. -/
  outerChildSpec : ∀ (i : ℕ) (hi : i < st.entries.length),
    st.entries[i].label = .outer → ∀ p, st.entries[i].parentEdge = some p →
      ∃ (j : ℕ) (hj : j < i), st.entries[j].label = .inner ∧
        p = (st.entries[j].blossom.base, st.entries[i].blossom.base) ∧
        PairMatched st.extMatch p.1 p.2
  /-- Every `inner` entry has an earlier `outer` parent via a tight edge and a later `outer`
  child matched to it by `extMatch`. -/
  innerSpec : ∀ (i : ℕ) (hi : i < st.entries.length),
    st.entries[i].label = .inner →
      (∃ p, st.entries[i].parentEdge = some p ∧
        ∃ (j : ℕ) (hj : j < i), st.entries[j].label = .outer ∧
          p.1 ∈ st.entries[j].blossom.verts ∧ p.2 ∈ st.entries[i].blossom.verts ∧
          (st.toDualState.toOddSetDual isPart).edgeDual p = 2 * (δ p.1 p.2 : ℤ)) ∧
      (∃ (k : ℕ) (hk : k < st.entries.length), i < k ∧
        st.entries[k].label = .outer ∧
        st.entries[k].parentEdge =
          some (st.entries[i].blossom.base, st.entries[k].blossom.base) ∧
        PairMatched st.extMatch st.entries[i].blossom.base st.entries[k].blossom.base)
  /-- All `outer` and `inner` vertices share a common parity of `effPot`. -/
  parity : ∃ p : Prop, ∀ fe ∈ st.entries, fe.label ≠ .free →
    ∀ v ∈ fe.blossom.verts, Even ((st.toDualState.toOddSetDual isPart).effPot v) ↔ p
  /-- The number of exposed blossoms is even. -/
  evenExposed : Even st.exposedCount
  /-- Every exposed top-level blossom has nonnegative effective potential at its base. -/
  exposedNonneg : ∀ fe ∈ st.entries, fe.blossom.base ∉ endpoints st.extMatch →
    0 ≤ (st.toDualState.toOddSetDual isPart).effPot fe.blossom.base

/-! ### Shared odd-set permutation helper for `toOddSetDual` -/

private theorem toOddSets_flatMap_eq_blossom_list (l : List (ForestEntry n))
    (hl : ∀ fe ∈ l, fe.blossom.StructValid) :
    ((l.map fun fe => (⟨fe.blossom, fe.label⟩ : LabeledBlossom n)).attach.flatMap
      fun x => x.val.blossom.toOddSets (by
        obtain ⟨fe, hfe, hfe_eq⟩ := List.mem_map.mp x.property
        exact congrArg LabeledBlossom.blossom hfe_eq ▸ hl fe hfe)) =
    ((l.map ForestEntry.blossom).attach.flatMap fun x => x.val.toOddSets (by
      obtain ⟨fe, hfe, hfe_eq⟩ := List.mem_map.mp x.property
      exact hfe_eq ▸ hl fe hfe)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (((⟨a.blossom, a.label⟩ : LabeledBlossom n) ::
        l.map fun fe => (⟨fe.blossom, fe.label⟩ : LabeledBlossom n)).attach.flatMap _) =
      ((a.blossom :: l.map ForestEntry.blossom).attach.flatMap _)
    rw [List.attach_cons, List.attach_cons, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map, List.flatMap_map]
    exact congrArg (a.blossom.toOddSets _ ++ ·) (ih fun f hf => hl f (List.mem_cons_of_mem _ hf))

private theorem toOddSets_flatMap_perm :
    ∀ {bs₁ bs₂ : List (Blossom n)}, bs₁.Perm bs₂ →
      ∀ (h₁ : ∀ b ∈ bs₁, b.StructValid) (h₂ : ∀ b ∈ bs₂, b.StructValid),
      (bs₁.attach.flatMap fun x => x.val.toOddSets (h₁ x.val x.property)).Perm
        (bs₂.attach.flatMap fun x => x.val.toOddSets (h₂ x.val x.property))
  | _, _, .nil, _, _ => .nil
  | _, _, .cons b hperm, h₁, h₂ => by
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact (toOddSets_flatMap_perm hperm (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
      (fun x hx => h₂ x (List.mem_cons_of_mem _ hx))).append_left _
  | _, _, .swap b₁ b₂ l, h₁, h₂ => by
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | _, _, .trans hab hbc, h₁, h₂ =>
    have hmid : ∀ b ∈ _, Blossom.StructValid b := fun b hb => h₁ b (hab.symm.subset hb)
    (toOddSets_flatMap_perm hab h₁ hmid).trans (toOddSets_flatMap_perm hbc hmid h₂)

private theorem toOddSets_flatMap_eq_of_eq {bs₁ bs₂ : List (Blossom n)} (h : bs₁ = bs₂)
    (h₁ : ∀ b ∈ bs₁, b.StructValid) (h₂ : ∀ b ∈ bs₂, b.StructValid) :
    (bs₁.attach.flatMap fun x => x.val.toOddSets (h₁ x.val x.property)) =
      (bs₂.attach.flatMap fun x => x.val.toOddSets (h₂ x.val x.property)) := by
  subst h
  rfl

private theorem map_blossom_structValid {st : PhaseState n} (hp : st.toDualState.IsPartition) :
    ∀ b ∈ st.entries.map ForestEntry.blossom, b.StructValid := by
  intro b hb
  obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hb
  exact hp.1 ⟨fe.blossom, fe.label⟩ (List.mem_map_of_mem hfe)

private theorem oddSets_eq_blossom_flatMap {st : PhaseState n}
    (hp : st.toDualState.IsPartition) :
    (st.toDualState.toOddSetDual hp).oddSets =
      ((st.entries.map ForestEntry.blossom).attach.flatMap fun x =>
        x.val.toOddSets (map_blossom_structValid hp x.val x.property)) := by
  simp only [DualState.toOddSetDual, toDualState]
  exact toOddSets_flatMap_eq_blossom_list st.entries
    (fun fe hfe => hp.1 ⟨fe.blossom, fe.label⟩ (List.mem_map_of_mem hfe))

/-- If two `PhaseState`s have permuted lists of top-level blossoms, their extracted `oddSets`
lists are permutations of each other. -/
theorem oddSets_perm_of_map_blossom_perm {st₁ st₂ : PhaseState n}
    (hp₁ : st₁.toDualState.IsPartition) (hp₂ : st₂.toDualState.IsPartition)
    (hperm : (st₁.entries.map ForestEntry.blossom).Perm (st₂.entries.map ForestEntry.blossom)) :
    (st₁.toDualState.toOddSetDual hp₁).oddSets.Perm
      (st₂.toDualState.toOddSetDual hp₂).oddSets := by
  rw [oddSets_eq_blossom_flatMap hp₁, oddSets_eq_blossom_flatMap hp₂]
  exact toOddSets_flatMap_perm hperm (map_blossom_structValid hp₁) (map_blossom_structValid hp₂)

/-- If two `PhaseState`s have identical lists of top-level blossoms and identical vertex potentials,
their extracted `OddSetDual`s are equal. -/
theorem toOddSetDual_eq_of_map_blossom_eq {st₁ st₂ : PhaseState n}
    (hp₁ : st₁.toDualState.IsPartition) (hp₂ : st₂.toDualState.IsPartition)
    (hv : st₁.vertexPot = st₂.vertexPot)
    (hb : st₁.entries.map ForestEntry.blossom = st₂.entries.map ForestEntry.blossom) :
    st₁.toDualState.toOddSetDual hp₁ = st₂.toDualState.toOddSetDual hp₂ :=
  OddSetDual.ext hv <| by
    rw [oddSets_eq_blossom_flatMap hp₁, oddSets_eq_blossom_flatMap hp₂]
    exact toOddSets_flatMap_eq_of_eq hb (map_blossom_structValid hp₁) (map_blossom_structValid hp₂)

/-! ### Basic consequences of `Valid` and potential bound -/

theorem Valid.entry_structValid {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {fe : ForestEntry n} (hfe : fe ∈ st.entries) : fe.blossom.StructValid :=
  hv.isPart.1 ⟨fe.blossom, fe.label⟩ (List.mem_map_of_mem hfe)

theorem Valid.pairwise_disjoint {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) :
    st.entries.Pairwise fun fe₁ fe₂ => Disjoint fe₁.blossom.verts fe₂.blossom.verts := by
  have hp := hv.isPart.2.1
  simp only [toDualState, List.pairwise_map] at hp
  exact hp

theorem Valid.nodup_entries {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) : st.entries.Nodup := by
  refine hv.pairwise_disjoint.imp_of_mem fun {a b} _ _ hdisj heq => ?_
  subst heq
  exact Finset.disjoint_left.mp hdisj (Blossom.base_mem_verts a.blossom)
    (Blossom.base_mem_verts a.blossom)

theorem Valid.unique_entry_idx {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {i j : ℕ} (hi : i < st.entries.length) (hj : j < st.entries.length)
    {v : Fin n} (hv₁ : v ∈ st.entries[i].blossom.verts)
    (hv₂ : v ∈ st.entries[j].blossom.verts) : i = j := by
  by_contra hij
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact Finset.disjoint_left.mp
      (List.pairwise_iff_getElem.mp hv.pairwise_disjoint i j hi hj hlt) hv₁ hv₂
  · exact Finset.disjoint_left.mp
      (List.pairwise_iff_getElem.mp hv.pairwise_disjoint j i hj hi hgt) hv₂ hv₁

theorem Valid.unique_entry_of_mem {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {fe₁ fe₂ : ForestEntry n} (h₁ : fe₁ ∈ st.entries) (h₂ : fe₂ ∈ st.entries)
    {v : Fin n} (hv₁ : v ∈ fe₁.blossom.verts) (hv₂ : v ∈ fe₂.blossom.verts) : fe₁ = fe₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h₂
  have hij := hv.unique_entry_idx hi hj hv₁ hv₂
  subst hij
  rfl

theorem Valid.base_eq_iff {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {fe₁ fe₂ : ForestEntry n} (h₁ : fe₁ ∈ st.entries) (h₂ : fe₂ ∈ st.entries) :
    fe₁.blossom.base = fe₂.blossom.base ↔ fe₁ = fe₂ :=
  ⟨fun h => hv.unique_entry_of_mem h₁ h₂ (Blossom.base_mem_verts _) (h ▸ Blossom.base_mem_verts _),
   fun h => h ▸ rfl⟩

theorem Valid.exposed_iff {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {fe : ForestEntry n} (hfe : fe ∈ st.entries) :
    fe.blossom.base ∉ endpoints st.extMatch ↔ fe.label = .outer ∧ fe.parentEdge = none := by
  constructor
  · intro hexp
    cases hlbl : fe.label with
    | free =>
      obtain ⟨_, partner, _, _, hpm⟩ := hv.freeSpec fe hfe hlbl
      exact absurd hpm.mem_endpoints_left hexp
    | inner =>
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfe
      obtain ⟨_, k, hk, _, _, _, hpm⟩ := hv.innerSpec i hi hlbl
      exact absurd hpm.mem_endpoints_left hexp
    | outer =>
      cases hpar : fe.parentEdge with
      | none => exact ⟨rfl, rfl⟩
      | some p =>
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfe
        obtain ⟨j, hj, _, hp, hpm⟩ := hv.outerChildSpec i hi hlbl p hpar
        rw [hp] at hpm
        exact absurd hpm.mem_endpoints_right hexp
  · rintro ⟨hlbl, hpar⟩
    exact hv.outerRootSpec fe hfe hlbl hpar

theorem Valid.exists_two_outer_of_exposedCount_pos {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hpos : 0 < st.exposedCount) :
    ∃ fe₁ ∈ st.entries, ∃ fe₂ ∈ st.entries,
      fe₁ ≠ fe₂ ∧ fe₁.label = .outer ∧ fe₂.label = .outer := by
  have hge2 : 2 ≤ st.exposedCount := by
    obtain ⟨k, hk⟩ := hv.evenExposed
    omega
  rw [exposedCount, List.countP_eq_length_filter] at hge2
  set exps := st.entries.filter fun fe => decide (fe.blossom.base ∉ endpoints st.extMatch)
  match hexps : exps with
  | [] => simp at hge2
  | [_] => simp at hge2
  | a :: b :: rest =>
    have hnd : exps.Nodup := hv.nodup_entries.filter _
    rw [hexps, List.nodup_cons] at hnd
    have ha : a ∈ exps := hexps ▸ List.mem_cons_self
    have hb : b ∈ exps := hexps ▸ List.mem_cons_of_mem _ List.mem_cons_self
    rw [List.mem_filter] at ha hb
    refine ⟨a, ha.1, b, hb.1, fun h => hnd.1 (h ▸ List.mem_cons_self),
      ((hv.exposed_iff ha.1).mp (of_decide_eq_true ha.2)).1,
      ((hv.exposed_iff hb.1).mp (of_decide_eq_true hb.2)).1⟩

/-- The folded union of all top-level blossom vertex sets in a valid state is `Finset.univ`. -/
theorem Valid.foldr_union_verts_eq_univ {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) :
    (st.entries.map fun fe => fe.blossom.verts).foldr (· ∪ ·) ∅ = Finset.univ := by
  ext v
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨lb, hlb, hvlb⟩ := hv.isPart.2.2 v
  obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
  exact Cslib.ForMathlib.Finset.mem_foldr_union_of_mem hvlb (List.mem_map_of_mem hfe)

theorem Valid.sum_verts_card_eq {st : PhaseState n} {δ : Fin n → Fin n → ℕ} (hv : st.Valid δ) :
    (st.entries.map fun fe => fe.blossom.verts.card).sum = n := by
  have h := Cslib.ForMathlib.Finset.card_foldr_union_of_pairwise
    (List.pairwise_map.mpr hv.pairwise_disjoint)
  rw [hv.foldr_union_verts_eq_univ, Finset.card_univ, Fintype.card_fin] at h
  simpa only [List.map_map, Function.comp_def] using h.symm

theorem Valid.potential_le {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) : st.potential ≤ 2 * n := by
  have hcard_sum := hv.sum_verts_card_eq
  have h1 : st.nonOuterNonTrivialCount ≤
      (st.entries.map fun fe => fe.blossom.nonTrivialCount).sum :=
    ((List.filter_sublist).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  have h2 : (st.entries.map fun fe => fe.blossom.nonTrivialCount).sum ≤
      (st.entries.map fun fe => fe.blossom.verts.card).sum :=
    List.sum_le_sum fun fe hfe => by
      have := Blossom.two_mul_nonTrivialCount_le_card (hv.entry_structValid hfe)
      omega
  rw [potential]
  omega

/-! ### Optimality extraction when `exposedCount = 0` -/

/-- When no exposed top-level blossom remains, `st.fullMatching` is a perfect matching
on `Fin n`. -/
theorem Valid.endpoints_fullMatching_perm {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hexp : st.exposedCount = 0) :
    (endpoints st.fullMatching).Perm (List.finRange n) := by
  have hall_matched : ∀ fe ∈ st.entries, fe.blossom.base ∈ endpoints st.extMatch := by
    intro fe hfe
    rw [exposedCount, List.countP_eq_zero] at hexp
    by_contra hnot
    exact hexp fe hfe (decide_eq_true hnot)
  have hbases_nd : (st.entries.map fun fe => fe.blossom.base).Nodup := by
    rw [List.nodup_map_iff_inj_on hv.nodup_entries]
    intro fe₁ h₁ fe₂ h₂ heq
    exact (hv.base_eq_iff h₁ h₂).mp heq
  have hext_perm : (endpoints st.extMatch).Perm (st.entries.map fun fe => fe.blossom.base) := by
    rw [List.perm_ext_iff_of_nodup hv.extNodup hbases_nd]
    intro v
    constructor
    · intro hv_ep
      obtain ⟨fe, hfe, rfl⟩ := hv.extBases v hv_ep
      exact List.mem_map_of_mem hfe
    · intro hvm
      obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hvm
      exact hall_matched fe hfe
  have hflat_perm := Blossom.perm_bases_append_internalMatching ForestEntry.blossom
    fun fe hfe => Blossom.endpoints_internalMatching_perm (hv.entry_structValid hfe)
  have htoList : (st.entries.flatMap fun fe => fe.blossom.verts.toList).Perm
      (List.finRange n) := by
    have h1 := Cslib.ForMathlib.Finset.perm_foldr_union_toList
      (List.pairwise_map.mpr hv.pairwise_disjoint)
    rw [List.flatMap_map, hv.foldr_union_verts_eq_univ] at h1
    refine h1.trans ?_
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange n)]
    intro v
    simp
  rw [fullMatching, endpoints_append]
  exact ((hext_perm.append_right _).trans hflat_perm).trans htoList

/-- **Optimality certificate for `PhaseState`**: when `st.Valid δ` and `st.exposedCount = 0`,
`st.fullMatching` minimizes `δ`-weight over all perfect matchings on `Fin n`. -/
theorem Valid.sum_fullMatching_le {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hexp : st.exposedCount = 0)
    {M' : List (Fin n × Fin n)} (hM' : (endpoints M').Perm (List.finRange n)) :
    (st.fullMatching.map fun e => δ e.1 e.2).sum ≤ (M'.map fun e => δ e.1 e.2).sum := by
  have hM := hv.endpoints_fullMatching_perm hexp
  refine OddSetDual.sum_le_of_scaledDual hv.feasible hM ?_ ?_ hM'
  · intro e he
    rw [fullMatching, List.mem_append] at he
    rcases he with he | he
    · exact hv.extTight e he
    · obtain ⟨fe, hfe, hefe⟩ := List.mem_flatMap.mp he
      exact hv.blossomTight fe hfe e (Blossom.mem_allEdges_of_mem_internalMatching hefe)
  · intro B hB _
    simp only [DualState.toOddSetDual, toDualState, List.mem_flatMap, List.mem_attach, true_and,
      Subtype.exists] at hB
    obtain ⟨lb, hlb, hBlb⟩ := hB
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
    have hsub : fe.blossom.internalMatching.Subperm st.fullMatching := by
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hfe
      rw [fullMatching]
      have h1 : fe.blossom.internalMatching.Sublist
          (st.entries.flatMap fun f => f.blossom.internalMatching) := by
        rw [hl, List.flatMap_append, List.flatMap_cons]
        exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
      exact (h1.trans (List.sublist_append_right _ _)).subperm
    exact Blossom.countP_crossesCut_eq_one_of_extends (hv.entry_structValid hfe) hM hsub hBlb

/-! ### Initialization and phase reset -/

/-- Initial primal-dual state on `Fin n`: all `n` vertices are exposed `outer` leaf blossoms with
zero potentials and empty matching. -/
@[expose] def initState (n : ℕ) : PhaseState n where
  vertexPot := fun _ => 0
  entries := (List.finRange n).map fun v => ⟨Blossom.leaf v, .outer, none⟩
  extMatch := []

theorem exposedCount_initState (n : ℕ) : (initState n).exposedCount = n := by
  simp only [initState, exposedCount, endpoints, List.not_mem_nil, not_false_eq_true, decide_true,
    List.countP_map, Function.comp_def, List.countP_true, List.length_finRange]

theorem valid_initState (n : ℕ) (δ : Fin n → Fin n → ℕ) (heven : Even n) :
    (initState n).Valid δ := by
  have hp : (initState n).toDualState.IsPartition := by
    refine ⟨?_, ?_, ?_⟩
    · intro lb hlb
      simp only [toDualState, initState, List.map_map, Function.comp_def, List.mem_map] at hlb
      obtain ⟨v, _, rfl⟩ := hlb
      exact Blossom.structValid_leaf v
    · simp only [toDualState, initState, List.map_map, Function.comp_def, List.pairwise_map]
      exact (List.nodup_finRange n).imp fun hne => by
        simpa only [Blossom.verts_leaf, Finset.disjoint_singleton] using hne
    · intro v
      exact ⟨⟨Blossom.leaf v, .outer⟩,
        by simp only [toDualState, initState, List.map_map, Function.comp_def]
           exact List.mem_map_of_mem (List.mem_finRange v),
        by simp [Blossom.verts_leaf]⟩
  have hodd_nil : ((initState n).toDualState.toOddSetDual hp).oddSets = [] := by
    simp only [DualState.toOddSetDual, toDualState, initState, List.flatMap_eq_nil_iff,
      List.mem_attach, true_implies, Subtype.forall, List.map_map, Function.comp_def,
      List.mem_map]
    rintro lb ⟨v, _, rfl⟩
    simp [Blossom.toOddSets, Blossom.oddSetEntries_leaf]
  have heven' : Even (initState n).exposedCount := by
    rw [exposedCount_initState]
    exact heven
  refine ⟨hp, ?_, List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h), ?_, ?_, ?_,
    ?_, ?_, ?_, heven', ?_⟩
  · intro u v _
    rw [OddSetDual.edgeDual, hodd_nil]
    simp only [List.filter_nil, List.map_nil, List.sum_nil, DualState.toOddSetDual, toDualState,
      initState, add_zero]
    omega
  · intro fe hfe e he
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hfe
    rw [Blossom.allEdges_leaf] at he
    cases he
  · intro fe hfe hfree
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hfe
    cases hfree
  · intro fe hfe _ _
    simp [initState, endpoints]
  · intro i hi _ p hpar
    simp only [initState, List.getElem_map] at hpar
    cases hpar
  · intro i hi hinner
    simp only [initState, List.getElem_map] at hinner
    cases hinner
  · refine ⟨True, fun fe hfe _ v _ => ?_⟩
    rw [OddSetDual.effPot, hodd_nil]
    simp only [List.filter_nil, List.map_nil, List.sum_nil, DualState.toOddSetDual, toDualState,
      initState, add_zero, iff_true]
    exact ⟨0, rfl⟩
  · intro _ _ _
    rw [OddSetDual.effPot, hodd_nil]
    simp [DualState.toOddSetDual, toDualState, initState]

/-- Reset alternating-forest labels for a new phase: exposed top-level blossoms become `outer`
roots (`parentEdge = none`) and matched blossoms become `free` (`parentEdge = none`), preserving
all blossoms, potentials, and external matching edges. -/
@[expose] def startPhase (st : PhaseState n) : PhaseState n where
  vertexPot := st.vertexPot
  entries := st.entries.map fun fe =>
    ⟨fe.blossom, if fe.blossom.base ∈ endpoints st.extMatch then .free else .outer, none⟩
  extMatch := st.extMatch

theorem exposedCount_startPhase (st : PhaseState n) :
    (startPhase st).exposedCount = st.exposedCount := by
  simp only [startPhase, exposedCount, List.countP_map]
  rfl

/-- If two `PhaseState`s have permuted lists of top-level blossoms, `IsPartition` transfers from
a valid state to the other. -/
theorem isPartition_of_map_blossom_perm {st st' : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ)
    (hbm : (st'.entries.map ForestEntry.blossom).Perm (st.entries.map ForestEntry.blossom)) :
    st'.toDualState.IsPartition := by
  refine ⟨?_, ?_, ?_⟩
  · intro lb hlb
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
    obtain ⟨fe₀, hfe₀, hbeq⟩ := List.mem_map.mp (hbm.subset (List.mem_map_of_mem hfe))
    exact hbeq ▸ hv.entry_structValid hfe₀
  · simp only [toDualState, List.pairwise_map]
    have h1 : (st.entries.map ForestEntry.blossom).Pairwise
        fun b₁ b₂ => Disjoint b₁.verts b₂.verts := List.pairwise_map.mpr hv.pairwise_disjoint
    have h2 : (st'.entries.map ForestEntry.blossom).Pairwise
        fun b₁ b₂ => Disjoint b₁.verts b₂.verts :=
      (hbm.symm.pairwise_iff (fun h => Disjoint.symm h)).mp h1
    simpa only [List.pairwise_map] using h2
  · intro w
    obtain ⟨lb, hlb, hwlb⟩ := hv.isPart.2.2 w
    obtain ⟨fe₀, hfe₀, rfl⟩ := List.mem_map.mp hlb
    obtain ⟨fe, hfe, hbeq⟩ := List.mem_map.mp (hbm.symm.subset (List.mem_map_of_mem hfe₀))
    exact ⟨⟨fe.blossom, fe.label⟩, List.mem_map_of_mem hfe, hbeq.symm ▸ hwlb⟩

/-- Transport the partition, dual feasibility, matching-tightness, exposed-count, and exposed
nonnegativity invariants of `st.Valid δ` to any state `st'` with the same `vertexPot` and
`extMatch` whose top-level blossoms permute `st`'s, leaving only the forest and parity fields. -/
theorem Valid.of_map_blossom_perm {st st' : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hvp : st'.vertexPot = st.vertexPot) (hext : st'.extMatch = st.extMatch)
    (hbm : (st'.entries.map ForestEntry.blossom).Perm (st.entries.map ForestEntry.blossom))
    (hfree : ∀ fe ∈ st'.entries, fe.label = .free →
      fe.parentEdge = none ∧ ∃ partner ∈ st'.entries, partner.label = .free ∧
        PairMatched st'.extMatch fe.blossom.base partner.blossom.base)
    (hroot : ∀ fe ∈ st'.entries, fe.label = .outer → fe.parentEdge = none →
      fe.blossom.base ∉ endpoints st'.extMatch)
    (houter : ∀ (i : ℕ) (hi : i < st'.entries.length),
      st'.entries[i].label = .outer → ∀ p, st'.entries[i].parentEdge = some p →
        ∃ (j : ℕ) (hj : j < i), st'.entries[j].label = .inner ∧
          p = (st'.entries[j].blossom.base, st'.entries[i].blossom.base) ∧
          PairMatched st'.extMatch p.1 p.2)
    (hinner : ∀ (i : ℕ) (hi : i < st'.entries.length), st'.entries[i].label = .inner →
      (∃ p, st'.entries[i].parentEdge = some p ∧
        ∃ (j : ℕ) (hj : j < i), st'.entries[j].label = .outer ∧
          p.1 ∈ st'.entries[j].blossom.verts ∧ p.2 ∈ st'.entries[i].blossom.verts ∧
          (st.toDualState.toOddSetDual hv.isPart).edgeDual p = 2 * (δ p.1 p.2 : ℤ)) ∧
      (∃ (k : ℕ) (hk : k < st'.entries.length), i < k ∧ st'.entries[k].label = .outer ∧
        st'.entries[k].parentEdge =
          some (st'.entries[i].blossom.base, st'.entries[k].blossom.base) ∧
        PairMatched st'.extMatch st'.entries[i].blossom.base st'.entries[k].blossom.base))
    (hpar : ∃ p : Prop, ∀ fe ∈ st'.entries, fe.label ≠ .free →
      ∀ v ∈ fe.blossom.verts, Even ((st.toDualState.toOddSetDual hv.isPart).effPot v) ↔ p) :
    st'.Valid δ := by
  have hp := isPartition_of_map_blossom_perm hv hbm
  have hodd := oddSets_perm_of_map_blossom_perm hp hv.isPart hbm
  have hedge := OddSetDual.edgeDual_eq_of_filter_pos_perm
    (d₁ := st'.toDualState.toOddSetDual hp) (d₂ := st.toDualState.toOddSetDual hv.isPart)
    hvp (hodd.filter _)
  have heff := OddSetDual.effPot_eq_of_filter_pos_perm
    (d₁ := st'.toDualState.toOddSetDual hp) (d₂ := st.toDualState.toOddSetDual hv.isPart)
    hvp (hodd.filter _)
  have hexp_eq : st'.exposedCount = st.exposedCount := by
    simp only [exposedCount, hext]
    have h1 := (hbm.map Blossom.base).countP_eq fun v => decide (v ∉ endpoints st.extMatch)
    simpa only [List.map_map, List.countP_map, Function.comp_def] using h1
  refine ⟨hp, (OddSetDual.isFeasible_iff_of_filter_pos_perm
      (d₁ := st'.toDualState.toOddSetDual hp) (d₂ := st.toDualState.toOddSetDual hv.isPart)
      hvp (hodd.filter _) _).mpr hv.feasible,
    hext ▸ hv.extNodup, ?_, ?_, ?_, hfree, hroot, houter, ?_, ?_,
    hexp_eq ▸ hv.evenExposed, ?_⟩
  · intro w hw_ep
    obtain ⟨fe₀, hfe₀, rfl⟩ := hv.extBases w (hext ▸ hw_ep)
    obtain ⟨fe, hfe, hbeq⟩ := List.mem_map.mp (hbm.symm.subset (List.mem_map_of_mem hfe₀))
    exact ⟨fe, hfe, hbeq ▸ rfl⟩
  · intro e he
    rw [hedge]
    exact hv.extTight e (hext ▸ he)
  · intro fe hfe e he
    obtain ⟨fe₀, hfe₀, hbeq⟩ := List.mem_map.mp (hbm.subset (List.mem_map_of_mem hfe))
    rw [hedge]
    exact hv.blossomTight fe₀ hfe₀ e (hbeq ▸ he)
  · intro i hi hi_in
    obtain ⟨⟨p, hp_par, j, hj, hj_out, hp1, hp2, htp⟩, hchild⟩ := hinner i hi hi_in
    exact ⟨⟨p, hp_par, j, hj, hj_out, hp1, hp2, hedge p ▸ htp⟩, hchild⟩
  · obtain ⟨p, hp_par⟩ := hpar
    exact ⟨p, fun fe hfe hnf v hv_fe => heff v ▸ hp_par fe hfe hnf v hv_fe⟩
  · intro fe hfe hexp
    obtain ⟨fe₀, hfe₀, hbeq⟩ := List.mem_map.mp (hbm.subset (List.mem_map_of_mem hfe))
    rw [heff, ← hbeq]
    exact hv.exposedNonneg fe₀ hfe₀ (hbeq ▸ hext ▸ hexp)

theorem valid_startPhase {st : PhaseState n} {δ : Fin n → Fin n → ℕ} (hv : st.Valid δ) :
    (startPhase st).Valid δ := by
  refine hv.of_map_blossom_perm rfl rfl (by simp [startPhase, Function.comp_def])
    ?_ ?_ ?_ ?_ ?_
  · intro fe' hfe' hfree
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    dsimp only at hfree
    have hmem : fe.blossom.base ∈ endpoints st.extMatch := by
      by_contra hnot
      simp [hnot] at hfree
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (findMatchedPartner_isSome_iff.mpr hmem)
    have hpm := (findMatchedPartner_eq_some_iff hv.extNodup).mp hb
    obtain ⟨partner, hpart, hbase⟩ := hv.extBases b hpm.mem_endpoints_right
    have hpm' : PairMatched st.extMatch fe.blossom.base partner.blossom.base := hbase ▸ hpm
    refine ⟨rfl, _, List.mem_map_of_mem hpart, ?_, hpm'⟩
    simp [hpm'.mem_endpoints_right]
  · intro fe' hfe' houter _
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    dsimp only [startPhase] at houter ⊢
    by_contra hmem
    simp [hmem] at houter
  · intro i hi _ p hpar
    simp only [startPhase, List.getElem_map] at hpar
    cases hpar
  · intro i hi hinner
    simp only [startPhase, List.getElem_map] at hinner
    split_ifs at hinner
  · obtain ⟨p, hp_par⟩ := hv.parity
    refine ⟨p, fun fe' hfe' hnf v hv_fe => ?_⟩
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    dsimp only at hnf hv_fe
    have hexp : fe.blossom.base ∉ endpoints st.extMatch := by
      intro hmem
      simp [hmem] at hnf
    have houter : fe.label = .outer := ((hv.exposed_iff hfe).mp hexp).1
    exact hp_par fe hfe (by simp [houter]) v hv_fe

/-! ### Tree growth (`growStep`) -/

/-- Grow the alternating forest along a tight edge `(u, v)` from an `outer` entry to a `free`
entry `y` matched to a `free` entry `z`: `y` becomes `inner` (parent edge `(u, v)`) and `z`
becomes `outer` (parent edge `(y.base, z.base)`), both appended at the end of `entries` to maintain
parent-before-child order. -/
@[expose] def growStep (st : PhaseState n) (u v : Fin n) (y z : ForestEntry n) : PhaseState n where
  vertexPot := st.vertexPot
  entries := (st.entries.filter fun fe =>
      fe.blossom.base != y.blossom.base && fe.blossom.base != z.blossom.base) ++
    [⟨y.blossom, .inner, some (u, v)⟩,
     ⟨z.blossom, .outer, some (y.blossom.base, z.blossom.base)⟩]
  extMatch := st.extMatch

private theorem perm_entries_growStep {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {y z : ForestEntry n} (hy : y ∈ st.entries) (hz : z ∈ st.entries)
    (hyz : y ≠ z) :
    ((st.entries.filter fun fe =>
      fe.blossom.base != y.blossom.base && fe.blossom.base != z.blossom.base) ++ [y, z]).Perm
      st.entries := by
  have hnd1 : ((st.entries.filter fun fe =>
      fe.blossom.base != y.blossom.base && fe.blossom.base != z.blossom.base) ++ [y, z]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hv.nodup_entries.filter _, by simp [hyz], fun a ha b hb hab => ?_⟩
    subst hab
    rw [List.mem_filter] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp at ha
  rw [List.perm_ext_iff_of_nodup hnd1 hv.nodup_entries]
  intro fe
  simp only [List.mem_append, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨h, _, _⟩ | rfl | rfl) <;> assumption
  · intro hfe
    by_cases h1 : fe = y
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : fe = z
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨hfe, fun h => h1 ((hv.base_eq_iff hfe hy).mp h),
          fun h => h2 ((hv.base_eq_iff hfe hz).mp h)⟩

theorem exposedCount_growStep {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (u v : Fin n) {y z : ForestEntry n}
    (hy : y ∈ st.entries) (hz : z ∈ st.entries) (hyz : y ≠ z) :
    (st.growStep u v y z).exposedCount = st.exposedCount := by
  have hperm := perm_entries_growStep hv hy hz hyz
  simp only [growStep, exposedCount, List.countP_append, List.countP_cons, List.countP_nil]
  have h2 := hperm.countP_eq (fun fe => decide (fe.blossom.base ∉ endpoints st.extMatch))
  simp only [List.countP_append, List.countP_cons, List.countP_nil] at h2
  exact h2

theorem potential_growStep_lt {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (u v : Fin n) {y z : ForestEntry n}
    (hy : y ∈ st.entries) (hz : z ∈ st.entries) (hyz : y ≠ z)
    (hy_free : y.label = .free) (hz_free : z.label = .free) :
    (st.growStep u v y z).potential < st.potential := by
  have hperm := perm_entries_growStep hv hy hz hyz
  have hcard_le : st.outerVertsCount + z.blossom.verts.card ≤ n := by
    have htot := hv.sum_verts_card_eq
    have hsub : ((st.entries.filter fun fe => fe.label == .outer) ++ [z]).Perm
        (st.entries.filter fun fe => fe.label == .outer || fe.blossom.base == z.blossom.base) := by
      rw [List.perm_ext_iff_of_nodup]
      · intro fe
        simp only [List.mem_append, List.mem_filter, List.mem_singleton, Bool.or_eq_true,
          beq_iff_eq]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨h1, Or.inl h2⟩
          · exact ⟨hz, Or.inr rfl⟩
        · rintro ⟨h1, h2 | hbase⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ((hv.base_eq_iff h1 hz).mp hbase)
      · rw [List.nodup_append]
        refine ⟨hv.nodup_entries.filter _, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton.mp hb] at heq; subst heq
        rw [List.mem_filter] at ha
        simp [hz_free] at ha
      · exact hv.nodup_entries.filter _
    have hle := ((List.filter_sublist (l := st.entries)
      (p := fun fe => fe.label == .outer || fe.blossom.base == z.blossom.base)).map
        fun fe => fe.blossom.verts.card).sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [← (hsub.map fun fe => fe.blossom.verts.card).sum_eq] at hle
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hle
    rw [outerVertsCount]
    omega
  have houter_eq : (st.growStep u v y z).outerVertsCount =
      st.outerVertsCount + z.blossom.verts.card := by
    have h1 := ((hperm.filter fun fe => fe.label == .outer).map
      fun fe => fe.blossom.verts.card).sum_eq
    simp only [growStep, outerVertsCount, List.filter_append, List.filter_cons, List.filter_nil,
      List.map_append, List.sum_append] at h1 ⊢
    simp [hy_free, hz_free] at h1 ⊢
    omega
  have hnt_eq : (st.growStep u v y z).nonOuterNonTrivialCount + z.blossom.nonTrivialCount =
      st.nonOuterNonTrivialCount := by
    have h1 := ((hperm.filter fun fe => fe.label != .outer).map
      fun fe => fe.blossom.nonTrivialCount).sum_eq
    simp only [growStep, nonOuterNonTrivialCount, List.filter_append, List.filter_cons,
      List.filter_nil, List.map_append, List.sum_append] at h1 ⊢
    simp [hy_free, hz_free] at h1 ⊢
    omega
  have hz_pos : 0 < z.blossom.verts.card :=
    Finset.card_pos.mpr ⟨z.blossom.base, Blossom.base_mem_verts _⟩
  rw [potential, potential, houter_eq]
  omega

theorem valid_growStep {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {u v : Fin n} {x y z : ForestEntry n}
    (hx : x ∈ st.entries) (hy : y ∈ st.entries) (hz : z ∈ st.entries)
    (hx_out : x.label = .outer) (hy_free : y.label = .free)
    (hu : u ∈ x.blossom.verts) (hv_y : v ∈ y.blossom.verts)
    (htight : (st.toDualState.toOddSetDual hv.isPart).edgeDual (u, v) = 2 * (δ u v : ℤ))
    (hmatch : PairMatched st.extMatch y.blossom.base z.blossom.base) :
    (st.growStep u v y z).Valid δ := by
  have hyz : y ≠ z := fun h => hmatch.ne hv.extNodup (h ▸ rfl)
  have hz_free : z.label = .free := by
    obtain ⟨_, partner, hpart, hpf, hpm⟩ := hv.freeSpec y hy hy_free
    exact ((hv.base_eq_iff hpart hz).mp (hpm.unique_right hv.extNodup hmatch)) ▸ hpf
  set keepPred : ForestEntry n → Bool :=
    fun fe => fe.blossom.base != y.blossom.base && fe.blossom.base != z.blossom.base
  set kept := st.entries.filter keepPred
  set y' : ForestEntry n := ⟨y.blossom, .inner, some (u, v)⟩
  set z' : ForestEntry n := ⟨z.blossom, .outer, some (y.blossom.base, z.blossom.base)⟩
  have hmap_blossom : ((st.growStep u v y z).entries.map ForestEntry.blossom).Perm
      (st.entries.map ForestEntry.blossom) := by
    simpa [growStep, kept, keepPred] using
      (perm_entries_growStep hv hy hz hyz).map ForestEntry.blossom
  have hkept_ne : ∀ fe ∈ st.entries, fe ≠ y → fe ≠ z → fe ∈ kept := fun fe hfe h1 h2 =>
    List.mem_filter.mpr ⟨hfe, by
      simp only [keepPred, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨fun h => h1 ((hv.base_eq_iff hfe hy).mp h),
        fun h => h2 ((hv.base_eq_iff hfe hz).mp h)⟩⟩
  have hkept_nf : ∀ fe ∈ st.entries, fe.label ≠ .free → fe ∈ kept := fun fe hfe hnf =>
    hkept_ne fe hfe (fun h => hnf (h ▸ hy_free)) (fun h => hnf (h ▸ hz_free))
  obtain ⟨emb, hemb⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp
    (List.filter_sublist (l := st.entries) (p := keepPred))
  have hfind_kept : ∀ (m : ℕ) (hm : m < st.entries.length), st.entries[m].label ≠ .free →
      ∃ (q : ℕ) (hq : q < kept.length), emb ⟨q, hq⟩ = ⟨m, hm⟩ ∧ kept[q] = st.entries[m] := by
    intro m hm hnf
    obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp (hkept_nf _ (List.getElem_mem hm) hnf)
    exact ⟨q, hq, Fin.ext ((List.Nodup.getElem_inj_iff hv.nodup_entries).mp
      ((hemb ⟨q, hq⟩).symm.trans hqeq)), hqeq⟩
  refine hv.of_map_blossom_perm rfl rfl hmap_blossom ?_ ?_ ?_ ?_ ?_
  · intro fe hfe hfree
    rcases List.mem_append.mp hfe with hfe | hfe
    · obtain ⟨hfe_st, hkp⟩ := List.mem_filter.mp hfe
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hkp
      obtain ⟨hpar, partner, hpart, hpfree, hpm⟩ := hv.freeSpec fe hfe_st hfree
      have hpy : partner ≠ y := fun h =>
        hkp.2 ((hmatch.unique_right hv.extNodup (h ▸ hpm).symm).symm)
      have hpz : partner ≠ z := fun h =>
        hkp.1 ((hmatch.symm.unique_right hv.extNodup (h ▸ hpm).symm).symm)
      exact ⟨hpar, partner, List.mem_append_left _ (hkept_ne partner hpart hpy hpz), hpfree, hpm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfe
      rcases hfe with rfl | rfl <;> cases hfree
  · intro fe hfe houter hpar
    rcases List.mem_append.mp hfe with hfe | hfe
    · exact hv.outerRootSpec fe (List.mem_filter.mp hfe).1 houter hpar
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfe
      rcases hfe with rfl | rfl
      · cases houter
      · cases hpar
  · intro i hi houter p hpar
    have hent : (st.growStep u v y z).entries = kept ++ [y', z'] := rfl
    simp only [hent] at hi houter hpar ⊢
    by_cases hik : i < kept.length
    · have hi₀eq : st.entries[(emb ⟨i, hik⟩).val] = kept[i] := (hemb ⟨i, hik⟩).symm
      rw [List.getElem_append_left hik] at houter hpar
      obtain ⟨j₀, hj₀, hj₀_in, hp_eq, hpm⟩ :=
        hv.outerChildSpec _ (emb ⟨i, hik⟩).isLt (hi₀eq ▸ houter) p (hi₀eq ▸ hpar)
      obtain ⟨j₁, hj₁, hemb_j, heq₁⟩ := hfind_kept j₀ (by omega) (by simp [hj₀_in])
      have hjlt : j₁ < i := emb.lt_iff_lt (a := ⟨j₁, hj₁⟩) (b := ⟨i, hik⟩) |>.mp
        (by rw [hemb_j]; exact hj₀)
      exact ⟨j₁, hjlt, by simpa only [List.getElem_append_left hj₁, heq₁] using hj₀_in,
        by simpa only [List.getElem_append_left hj₁, List.getElem_append_left hik,
          heq₁, ← hi₀eq] using hp_eq, hpm⟩
    · rcases (show i = kept.length ∨ i = kept.length + 1 by simp at hi; omega) with rfl | rfl
      · simp [y'] at houter
      · simp only [List.getElem_append_right (by omega : kept.length ≤ kept.length + 1),
          Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero,
          z', Option.some.injEq] at hpar
        exact ⟨kept.length, by omega, by simp [y'], by simp [y', z', hpar], hpar ▸ hmatch⟩
  · intro i hi hinner
    have hent : (st.growStep u v y z).entries = kept ++ [y', z'] := rfl
    simp only [hent] at hi hinner ⊢
    by_cases hik : i < kept.length
    · have hi₀eq : st.entries[(emb ⟨i, hik⟩).val] = kept[i] := (hemb ⟨i, hik⟩).symm
      rw [List.getElem_append_left hik] at hinner
      obtain ⟨⟨p, hpar, j₀, hj₀, hj₀_out, hp1, hp2, htp⟩,
          k₀, hk₀, hik₀, hk₀_out, hk₀_par, hk₀_pm⟩ :=
        hv.innerSpec _ (emb ⟨i, hik⟩).isLt (hi₀eq ▸ hinner)
      obtain ⟨j₁, hj₁, hemb_j, heq₁⟩ := hfind_kept j₀ (by omega) (by simp [hj₀_out])
      obtain ⟨k₂, hk₂, hemb_k, hkeq₂⟩ := hfind_kept k₀ hk₀ (by simp [hk₀_out])
      have hjlt : j₁ < i := emb.lt_iff_lt (a := ⟨j₁, hj₁⟩) (b := ⟨i, hik⟩) |>.mp
        (by rw [hemb_j]; exact hj₀)
      have hklt : i < k₂ := emb.lt_iff_lt (a := ⟨i, hik⟩) (b := ⟨k₂, hk₂⟩) |>.mp
        (by rw [hemb_k]; exact hik₀)
      exact ⟨⟨p, by simpa only [List.getElem_append_left hik, ← hi₀eq] using hpar,
          j₁, hjlt, by simpa only [List.getElem_append_left hj₁, heq₁] using hj₀_out,
          by simpa only [List.getElem_append_left hj₁, heq₁] using hp1,
          by simpa only [List.getElem_append_left hik, ← hi₀eq] using hp2, htp⟩,
        k₂, by simp only [List.length_append]; omega, hklt,
        by simpa only [List.getElem_append_left hk₂, hkeq₂] using hk₀_out,
        by simpa only [List.getElem_append_left hk₂, List.getElem_append_left hik,
          hkeq₂, ← hi₀eq] using hk₀_par,
        by simpa only [growStep, List.getElem_append_left hk₂, List.getElem_append_left hik,
          hkeq₂, ← hi₀eq] using hk₀_pm⟩
    · rcases (show i = kept.length ∨ i = kept.length + 1 by simp at hi; omega) with rfl | rfl
      · obtain ⟨jx, hjx, hxeq⟩ := List.mem_iff_getElem.mp (hkept_nf x hx (by simp [hx_out]))
        exact ⟨⟨(u, v), by simp [y'], jx, hjx,
            by simpa only [List.getElem_append_left hjx, hxeq] using hx_out,
            by simpa only [List.getElem_append_left hjx, hxeq] using hu,
            by simp [y', hv_y], htight⟩,
          kept.length + 1, by simp, by omega, by simp [z'],
          by simp [y', z'], by simp [growStep, y', z', hmatch]⟩
      · simp [z'] at hinner
  · obtain ⟨p, hp_par⟩ := hv.parity
    refine ⟨p, fun fe hfe hnf w hw_fe => ?_⟩
    rcases List.mem_append.mp hfe with hfe | hfe
    · exact hp_par fe (List.mem_filter.mp hfe).1 hnf w hw_fe
    · have hv_par : Even ((st.toDualState.toOddSetDual hv.isPart).effPot v) ↔ p :=
        ((OddSetDual.even_edgeDual_iff_effPot_parity _ u v).mp
          ⟨(δ u v : ℤ), by rw [htight, two_mul]⟩).symm.trans (hp_par x hx (by simp [hx_out]) u hu)
      have hy_par : ∀ a ∈ y.blossom.verts,
          Even ((st.toDualState.toOddSetDual hv.isPart).effPot a) ↔ p := fun a ha =>
        (effPot_parity_inside_blossom (hv.entry_structValid hy) (hv.blossomTight y hy)
          a ha v hv_y).trans hv_par
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfe
      rcases hfe with rfl | rfl
      · exact hy_par w hw_fe
      · have hmatch_ev : Even ((st.toDualState.toOddSetDual hv.isPart).edgeDual
            (y.blossom.base, z.blossom.base)) := by
          rcases hmatch with h | h
          · exact ⟨(δ y.blossom.base z.blossom.base : ℤ), by rw [hv.extTight _ h, two_mul]⟩
          · rw [← OddSetDual.edgeDual_swap]
            exact ⟨(δ z.blossom.base y.blossom.base : ℤ), by rw [hv.extTight _ h, two_mul]⟩
        exact (effPot_parity_inside_blossom (hv.entry_structValid hz) (hv.blossomTight z hz) w hw_fe
          z.blossom.base (Blossom.base_mem_verts _)).trans
          (((OddSetDual.even_edgeDual_iff_effPot_parity _ _ _).mp hmatch_ev).symm.trans
            (hy_par y.blossom.base (Blossom.base_mem_verts _)))

/-! ### Dual step (`dualStep`) -/

/-- Apply an integer dual update `Δ` to `st`, keeping labels, parent pointers, and external
matching unchanged. -/
@[expose] def dualStep (st : PhaseState n) (Δ : ℕ) : PhaseState n where
  vertexPot := (st.toDualState.update Δ).vertexPot
  entries := st.entries.map fun fe =>
    ⟨fe.blossom.updateTopWeight fe.label Δ, fe.label, fe.parentEdge⟩
  extMatch := st.extMatch

theorem toDualState_dualStep (st : PhaseState n) (Δ : ℕ) :
    (st.dualStep Δ).toDualState = st.toDualState.update Δ := by
  simp only [dualStep, toDualState, DualState.update, List.map_map, Function.comp_def]

theorem exposedCount_dualStep (st : PhaseState n) (Δ : ℕ) :
    (st.dualStep Δ).exposedCount = st.exposedCount := by
  simp only [dualStep, exposedCount, List.countP_map, Function.comp_def,
    Blossom.base_updateTopWeight]

theorem potential_dualStep (st : PhaseState n) (Δ : ℕ) :
    (st.dualStep Δ).potential = st.potential := by
  have hnt : ∀ (lbl : BlossomLabel) (b : Blossom n),
      (b.updateTopWeight lbl Δ).nonTrivialCount = b.nonTrivialCount := by
    intro lbl b
    cases b with
    | leaf v => simp [Blossom.updateTopWeight]
    | node w head tail =>
      cases lbl <;> simp [Blossom.updateTopWeight, Blossom.nonTrivialCount]
  simp only [potential, outerVertsCount, nonOuterNonTrivialCount, dualStep, List.filter_map,
    List.map_map, Function.comp_def, Blossom.verts_updateTopWeight, hnt]

/-- Every external matching edge in a valid state connects entries with opposite dual-update
signs (`free`–`free` or `inner`–`outer`), so its edge dual is unchanged by dual updates. -/
theorem Valid.extMatch_label_sign_sum_zero {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {fe₁ fe₂ : ForestEntry n} (h₁ : fe₁ ∈ st.entries) (h₂ : fe₂ ∈ st.entries)
    (hpm : PairMatched st.extMatch fe₁.blossom.base fe₂.blossom.base) :
    fe₁.label.sign + fe₂.label.sign = 0 := by
  cases hl₁ : fe₁.label with
  | free =>
    obtain ⟨_, partner, hpart, hpf, hpm'⟩ := hv.freeSpec fe₁ h₁ hl₁
    rw [← (hv.base_eq_iff hpart h₂).mp (hpm'.unique_right hv.extNodup hpm), hpf]
    rfl
  | inner =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
    obtain ⟨_, k, hk, _, hk_out, _, hk_pm⟩ := hv.innerSpec i hi hl₁
    rw [← (hv.base_eq_iff (List.getElem_mem hk) h₂).mp (hk_pm.unique_right hv.extNodup hpm), hk_out]
    rfl
  | outer =>
    cases hpar : fe₁.parentEdge with
    | none => exact absurd hpm.mem_endpoints_left (hv.outerRootSpec fe₁ h₁ hl₁ hpar)
    | some p =>
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
      obtain ⟨j, hj, hj_in, hp_eq, hj_pm⟩ := hv.outerChildSpec i hi hl₁ p hpar
      rw [hp_eq] at hj_pm
      rw [← (hv.base_eq_iff (List.getElem_mem (by omega)) h₂).mp
        (hj_pm.symm.unique_right hv.extNodup hpm), hj_in]
      rfl

/-- Dual step preservation: if `Δ` satisfies inner blossom weights, outer–free slacks, and
outer–outer half-slacks, then `st.dualStep Δ` preserves `Valid δ`. -/
theorem valid_dualStep {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {Δ : ℕ}
    (hvalid : st.toDualState.ValidInnerStep Δ)
    (hOF : ∀ fe₁ ∈ st.entries, fe₁.label = .outer → ∀ fe₂ ∈ st.entries, fe₂.label = .free →
      ∀ u ∈ fe₁.blossom.verts, ∀ v ∈ fe₂.blossom.verts,
        (Δ : ℤ) ≤ 2 * (δ u v : ℤ) - (st.toDualState.toOddSetDual hv.isPart).edgeDual (u, v))
    (hFO : ∀ fe₁ ∈ st.entries, fe₁.label = .free → ∀ fe₂ ∈ st.entries, fe₂.label = .outer →
      ∀ u ∈ fe₁.blossom.verts, ∀ v ∈ fe₂.blossom.verts,
        (Δ : ℤ) ≤ 2 * (δ u v : ℤ) - (st.toDualState.toOddSetDual hv.isPart).edgeDual (u, v))
    (hOO : ∀ fe₁ ∈ st.entries, fe₁.label = .outer → ∀ fe₂ ∈ st.entries, fe₂.label = .outer →
      fe₁ ≠ fe₂ → ∀ u ∈ fe₁.blossom.verts, ∀ v ∈ fe₂.blossom.verts,
        2 * (Δ : ℤ) ≤ 2 * (δ u v : ℤ) - (st.toDualState.toOddSetDual hv.isPart).edgeDual (u, v)) :
    (st.dualStep Δ).Valid δ := by
  have hp' : (st.dualStep Δ).toDualState.IsPartition := by
    rw [toDualState_dualStep]
    exact DualState.isPartition_update hv.isPart Δ
  have hfeas' : ((st.dualStep Δ).toDualState.toOddSetDual hp').IsFeasible
      fun u v => 2 * (δ u v : ℤ) := by
    have hf := DualState.isFeasible_update hv.isPart hv.feasible hvalid
      (by simpa [toDualState] using hOF) (by simpa [toDualState] using hFO)
      (by
        simpa [toDualState] using fun fe₁ h₁ hl₁ fe₂ h₂ hl₂ hne =>
          hOO fe₁ h₁ hl₁ fe₂ h₂ hl₂ fun h => hne (congrArg ForestEntry.blossom h)
            (congrArg ForestEntry.label h))
    simpa only [toDualState_dualStep] using hf
  have hdiff : ∀ {fe₁ fe₂ : ForestEntry n}, fe₁ ∈ st.entries → fe₂ ∈ st.entries → fe₁ ≠ fe₂ →
      ∀ {u v : Fin n}, u ∈ fe₁.blossom.verts → v ∈ fe₂.blossom.verts →
        ((st.dualStep Δ).toDualState.toOddSetDual hp').edgeDual (u, v) =
          (st.toDualState.toOddSetDual hv.isPart).edgeDual (u, v) +
            (fe₁.label.sign + fe₂.label.sign) * (Δ : ℤ) := by
    intro fe₁ fe₂ h₁ h₂ hne u v hu hv'
    have hne_lb : (⟨fe₁.blossom, fe₁.label⟩ : LabeledBlossom n) ≠ ⟨fe₂.blossom, fe₂.label⟩ :=
      fun heq => hne (hv.unique_entry_of_mem h₁ h₂ hu
        (congrArg (fun lb => lb.blossom.verts) heq ▸ hu))
    simpa only [toDualState_dualStep] using DualState.edgeDual_update_diff_blossom hv.isPart hvalid
      (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂) hne_lb hu hv'
  refine ⟨hp', hfeas', hv.extNodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    exposedCount_dualStep st Δ ▸ hv.evenExposed, ?_⟩
  · intro v hv_ep
    obtain ⟨fe, hfe, rfl⟩ := hv.extBases v hv_ep
    exact ⟨_, List.mem_map_of_mem hfe, Blossom.base_updateTopWeight _ _ _⟩
  · intro e he
    have hpm : PairMatched st.extMatch e.1 e.2 := Or.inl he
    obtain ⟨fe₁, h₁, hb₁⟩ := hv.extBases e.1 hpm.mem_endpoints_left
    obtain ⟨fe₂, h₂, hb₂⟩ := hv.extBases e.2 hpm.mem_endpoints_right
    have hne : fe₁ ≠ fe₂ := fun h => hpm.ne hv.extNodup (hb₁.symm.trans (h ▸ hb₂))
    rw [hdiff h₁ h₂ hne (hb₁ ▸ Blossom.base_mem_verts _) (hb₂ ▸ Blossom.base_mem_verts _),
      hv.extMatch_label_sign_sum_zero h₁ h₂ (hb₁ ▸ hb₂ ▸ hpm), zero_mul, add_zero]
    exact hv.extTight e he
  · rintro _ hfe' e he
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    rw [Blossom.allEdges_updateTopWeight] at he
    obtain ⟨h1, h2, hne⟩ := Blossom.mem_verts_of_mem_allEdges (hv.entry_structValid hfe) he
    simpa only [toDualState_dualStep, DualState.edgeDual_update_same_blossom hv.isPart Δ
      (List.mem_map_of_mem hfe) h1 h2 hne] using hv.blossomTight fe hfe e he
  · rintro _ hfe' hfree
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    obtain ⟨hpar, partner, hpart, hpf, hpm⟩ := hv.freeSpec fe hfe hfree
    exact ⟨hpar, _, List.mem_map_of_mem hpart, hpf,
      by simpa only [dualStep, Blossom.base_updateTopWeight] using hpm⟩
  · rintro _ hfe' houter hpar
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    simpa only [dualStep, Blossom.base_updateTopWeight] using hv.outerRootSpec fe hfe houter hpar
  · intro i hi houter p hpar
    simp only [dualStep, List.length_map, List.getElem_map] at hi houter hpar ⊢
    obtain ⟨j, hj, hj_in, hp_eq, hpm⟩ := hv.outerChildSpec i hi houter p hpar
    exact ⟨j, hj, hj_in, by simpa only [Blossom.base_updateTopWeight] using hp_eq, hpm⟩
  · intro i hi hinner
    simp only [dualStep, List.length_map, List.getElem_map] at hi hinner
    obtain ⟨⟨p, hpar, j, hj, hj_out, hp1, hp2, htp⟩, k, hk, hik, hk_out, hk_par, hk_pm⟩ :=
      hv.innerSpec i hi hinner
    have hne_ji : st.entries[j] ≠ st.entries[i] := fun h => by
      rw [h, hinner] at hj_out
      cases hj_out
    refine ⟨⟨p, by simp [dualStep, hpar], j, hj, by simp [dualStep, hj_out],
        by simp [dualStep, Blossom.verts_updateTopWeight, hp1],
        by simp [dualStep, Blossom.verts_updateTopWeight, hp2], ?_⟩,
      k, by simp [dualStep, hk], hik, by simp [dualStep, hk_out],
      by simp [dualStep, Blossom.base_updateTopWeight, hk_par],
      by simp [dualStep, Blossom.base_updateTopWeight, hk_pm]⟩
    rw [hdiff (List.getElem_mem (by omega)) (List.getElem_mem hi) hne_ji hp1 hp2, hj_out, hinner]
    simpa only [BlossomLabel.sign, add_neg_cancel, zero_mul, add_zero] using htp
  · obtain ⟨p, hp_par⟩ := hv.parity
    refine ⟨p ↔ Even (Δ : ℤ), fun fe' hfe' hnf v hv' => ?_⟩
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    simpa only [toDualState_dualStep] using DualState.effPot_parity_update hv.isPart hvalid
      (by simpa [toDualState] using hp_par) ⟨fe.blossom.updateTopWeight fe.label Δ, fe.label⟩
      (by
        simp only [DualState.update, toDualState, List.map_map, Function.comp_def]
        exact List.mem_map_of_mem hfe) hnf v hv'
  · rintro _ hfe' hexp
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    have hexp₀ : fe.blossom.base ∉ endpoints st.extMatch := by
      simpa only [dualStep, Blossom.base_updateTopWeight] using hexp
    have hupd : ((st.dualStep Δ).toDualState.toOddSetDual hp').effPot fe.blossom.base =
        (st.toDualState.toOddSetDual hv.isPart).effPot fe.blossom.base + (Δ : ℤ) := by
      simpa only [toDualState_dualStep, ((hv.exposed_iff hfe).mp hexp₀).1, BlossomLabel.sign,
        one_mul] using DualState.effPot_update hv.isPart hvalid (lb := ⟨fe.blossom, fe.label⟩)
          (List.mem_map_of_mem hfe) (Blossom.base_mem_verts _)
    have hnn := hv.exposedNonneg fe hfe hexp₀
    rw [Blossom.base_updateTopWeight, hupd]
    omega

end PhaseState

end Cslib.Algorithms.Lean.Matching
