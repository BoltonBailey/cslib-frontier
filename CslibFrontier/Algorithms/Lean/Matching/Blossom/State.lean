/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matching.Blossom.DualUpdate
import CslibFrontier.Foundations.Data.List.Finset
import Mathlib.Data.List.Flatten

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

* `Cslib.Algorithms.Lean.Matching.findMatchedPartner`: finds the matched partner of a vertex in an
  undirected edge list.
* `Cslib.Algorithms.Lean.Matching.removeMatchingEdge`, `removeMatchingEdges`: undirected edge
  removal from an external matching.
* `Cslib.Algorithms.Lean.Matching.ForestEntry`: top-level labeled blossom with optional tree parent
  edge.
* `Cslib.Algorithms.Lean.Matching.PhaseState`: primal-dual and alternating-forest state.
* `Cslib.Algorithms.Lean.Matching.PhaseState.Valid`: full primal-dual, alternating-forest,
  parent-before-child ordering, and parity invariant.
* `Cslib.Algorithms.Lean.Matching.PhaseState.potential`: phase termination potential `Φ ≤ 2 * n`.
* `Cslib.Algorithms.Lean.Matching.PhaseState.initState`, `PhaseState.startPhase`,
  `PhaseState.growStep`, `PhaseState.dualStep`: state transitions.

## Main results

* `endpoints_removeMatchingEdge_perm`, `pairMatched_removeMatchingEdge_iff`,
  `removeMatchingEdges_sublist`, `endpoints_removeMatchingEdges_perm`,
  `pairMatched_removeMatchingEdges_iff`: endpoint-permutation and membership laws for undirected
  edge removal.
* `PhaseState.Valid.endpoints_fullMatching_perm`, `PhaseState.Valid.sum_fullMatching_le`: when
  `st.exposedCount = 0`, `st.fullMatching` is a minimum-weight perfect matching on `Fin n`.
* `PhaseState.isPartition_of_map_blossom_perm`, `PhaseState.isPartition_of_wrap`: partition
  transfer under blossom permutation and odd-cycle wrapping.
* `PhaseState.exposedCount_add_length_endpoints`: exposed and matched top-level blossoms partition
  `st.entries`.
* `PhaseState.Valid.potential_le`, `PhaseState.Valid.length_entries_le`: `st.potential ≤ 2 * n`
  and `st.entries.length ≤ n`.
* `PhaseState.valid_initState`, `PhaseState.valid_startPhase_of_pre`,
  `PhaseState.valid_startPhase`: initialization and phase reset preserve `Valid`.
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
@[expose] def PairMatched {V : Type*} (M : List (V × V)) (a b : V) : Prop :=
  (a, b) ∈ M ∨ (b, a) ∈ M

theorem PairMatched.symm {V : Type*} {M : List (V × V)} {a b : V} (h : PairMatched M a b) :
    PairMatched M b a :=
  Or.symm h

theorem PairMatched.mem_endpoints_left {V : Type*} {M : List (V × V)} {a b : V}
    (h : PairMatched M a b) : a ∈ endpoints M := by
  rcases h with h | h
  · exact mem_endpoints.mpr ⟨(a, b), h, Or.inl rfl⟩
  · exact mem_endpoints.mpr ⟨(b, a), h, Or.inr rfl⟩

theorem PairMatched.mem_endpoints_right {V : Type*} {M : List (V × V)} {a b : V}
    (h : PairMatched M a b) : b ∈ endpoints M :=
  h.symm.mem_endpoints_left

theorem PairMatched.unique_right {V : Type*} {M : List (V × V)} (hnd : (endpoints M).Nodup)
    {a b c : V} (hb : PairMatched M a b) (hc : PairMatched M a c) : b = c := by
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

theorem PairMatched.ne {V : Type*} {M : List (V × V)} (hnd : (endpoints M).Nodup)
    {a b : V} (h : PairMatched M a b) : a ≠ b := by
  induction M with
  | nil => cases h with | inl h => cases h | inr h => cases h
  | cons e M ih =>
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases h with h | h <;> rcases List.mem_cons.mp h with he | hM
    · subst he; exact hnd.1.1
    · exact ih hnd.2.2 (Or.inl hM)
    · subst he; exact Ne.symm hnd.1.1
    · exact ih hnd.2.2 (Or.inr hM)

/-- Find the matched partner of vertex `x` in an undirected edge list `M`, if any. -/
@[expose] def findMatchedPartner {V : Type*} [DecidableEq V] (M : List (V × V)) (x : V) :
    Option V :=
  M.findSome? fun e => if e.1 = x then some e.2 else if e.2 = x then some e.1 else none

theorem findMatchedPartner_isSome_iff {V : Type*} [DecidableEq V] {M : List (V × V)} {x : V} :
    (findMatchedPartner M x).isSome = true ↔ x ∈ endpoints M := by
  rw [findMatchedPartner, List.findSome?_isSome_iff, mem_endpoints]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  by_cases h1 : e.1 = x
  · simp [h1]
  · by_cases h2 : e.2 = x <;> simp [h1, h2, Ne.symm]

theorem findMatchedPartner_eq_some_iff {V : Type*} [DecidableEq V] {M : List (V × V)}
    (hnd : (endpoints M).Nodup) {x y : V} :
    findMatchedPartner M x = some y ↔ PairMatched M x y := by
  have hfwd : ∀ z, findMatchedPartner M x = some z → PairMatched M x z := by
    intro z hz
    obtain ⟨l₁, e, l₂, hM, he, _⟩ := List.findSome?_eq_some_iff.mp hz
    have hmem : e ∈ M := hM ▸ List.mem_append_right _ List.mem_cons_self
    split_ifs at he with h1 h2
    · exact Or.inl (by rwa [← h1, ← Option.some.inj he])
    · exact Or.inr (by rwa [← h2, ← Option.some.inj he])
  refine ⟨hfwd y, fun hpm => ?_⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
    (findMatchedPartner_isSome_iff.mpr hpm.mem_endpoints_left)
  exact ((hfwd z hz).unique_right hnd hpm) ▸ hz

/-! ### Undirected edge removal from an external matching -/

section RemoveEdges

variable {V : Type*} [DecidableEq V]

/-- Remove the first occurrence of the undirected edge `{a, b}` from matching `M`. -/
@[expose] def removeMatchingEdge (M : List (V × V)) (a b : V) : List (V × V) :=
  M.eraseP fun e => decide ((e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a))

theorem endpoints_removeMatchingEdge_perm {M : List (V × V)} {a b : V}
    (h : PairMatched M a b) :
    (a :: b :: endpoints (removeMatchingEdge M a b)).Perm (endpoints M) := by
  induction M with
  | nil => rcases h with h | h <;> cases h
  | cons e M ih =>
    rcases e with ⟨x, y⟩
    simp only [removeMatchingEdge, List.eraseP_cons]
    by_cases hmatch : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    · simp only [decide_eq_true hmatch, ↓reduceIte, endpoints]
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact List.Perm.refl _
      · exact List.Perm.swap _ _ _
    · simp only [decide_eq_false hmatch, endpoints]
      have hrest : PairMatched M a b := by
        rcases h with hm | hm <;> rcases List.mem_cons.mp hm with heq | hm'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact absurd (Or.inl ⟨rfl, rfl⟩) hmatch
        · exact Or.inl hm'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact absurd (Or.inr ⟨rfl, rfl⟩) hmatch
        · exact Or.inr hm'
      have h1 : (a :: b :: x :: y :: endpoints (removeMatchingEdge M a b)).Perm
          (x :: y :: a :: b :: endpoints (removeMatchingEdge M a b)) := by
        simpa only [List.cons_append, List.nil_append] using
          (List.perm_append_comm (l₁ := [a, b]) (l₂ := [x, y])).append_right
            (endpoints (removeMatchingEdge M a b))
      exact h1.trans (((ih hrest).cons y).cons x)

theorem pairMatched_removeMatchingEdge_iff {M : List (V × V)} (hnd : (endpoints M).Nodup)
    {a b : V} (hab : PairMatched M a b) (x y : V) :
    PairMatched (removeMatchingEdge M a b) x y ↔
      PairMatched M x y ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b := by
  have hperm := endpoints_removeMatchingEdge_perm hab
  have hnd_rem := hperm.nodup_iff.mpr hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd_rem
  have hsub : removeMatchingEdge M a b ⊆ M := List.eraseP_sublist.subset
  constructor
  · intro hpm
    have hx_ep := hpm.mem_endpoints_left
    have hy_ep := hpm.mem_endpoints_right
    exact ⟨hpm.imp (fun h => hsub h) (fun h => hsub h),
      fun h => hnd_rem.1.2 (h ▸ hx_ep), fun h => hnd_rem.2.1 (h ▸ hx_ep),
      fun h => hnd_rem.1.2 (h ▸ hy_ep), fun h => hnd_rem.2.1 (h ▸ hy_ep)⟩
  · rintro ⟨hpm, hxa, hxb, hya, hyb⟩
    rcases hpm with hm | hm
    · exact Or.inl ((List.mem_eraseP_of_neg (by simp [hxa, hxb])).mpr hm)
    · exact Or.inr ((List.mem_eraseP_of_neg (by simp [hya, hyb])).mpr hm)

/-- Remove every undirected edge of `es` from matching `M`. -/
@[expose] def removeMatchingEdges (M : List (V × V)) : List (V × V) → List (V × V)
  | [] => M
  | (a, b) :: es => removeMatchingEdge (removeMatchingEdges M es) a b

theorem removeMatchingEdges_sublist (M es : List (V × V)) :
    (removeMatchingEdges M es).Sublist M := by
  induction es with
  | nil => exact List.Sublist.refl _
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    exact List.eraseP_sublist.trans ih

omit [DecidableEq V] in
private theorem endpoints_sublist_of_sublist {M₁ M₂ : List (V × V)} (h : M₁.Sublist M₂) :
    (endpoints M₁).Sublist (endpoints M₂) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => exact (ih.cons a.2).cons a.1
  | cons_cons a _ ih => exact (ih.cons_cons a.2).cons_cons a.1

private theorem pairMatched_removeMatchingEdges_of_not_mem {M : List (V × V)} {a b : V}
    (hab : PairMatched M a b) :
    ∀ {es : List (V × V)}, a ∉ endpoints es → PairMatched (removeMatchingEdges M es) a b
  | [], _ => hab
  | (c, d) :: es, ha => by
    simp only [endpoints, List.mem_cons, not_or] at ha
    obtain ⟨hac, had, ha_es⟩ := ha
    rcases pairMatched_removeMatchingEdges_of_not_mem hab ha_es with hm | hm
    · exact Or.inl ((List.mem_eraseP_of_neg (by simp [hac, had])).mpr hm)
    · exact Or.inr ((List.mem_eraseP_of_neg (by simp [hac, had])).mpr hm)

theorem endpoints_removeMatchingEdges_perm {M es : List (V × V)}
    (hndEs : (endpoints es).Nodup) (hall : ∀ e ∈ es, PairMatched M e.1 e.2) :
    (endpoints es ++ endpoints (removeMatchingEdges M es)).Perm (endpoints M) := by
  induction es with
  | nil => exact List.Perm.refl _
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hndEs
    obtain ⟨⟨_, ha_es⟩, _, hnd_rest⟩ := hndEs
    have hperm_rest := ih hnd_rest fun e' he' => hall e' (List.mem_cons_of_mem _ he')
    have hab_rem : PairMatched (removeMatchingEdges M es) a b :=
      pairMatched_removeMatchingEdges_of_not_mem (hall (a, b) List.mem_cons_self) ha_es
    have hperm_one := endpoints_removeMatchingEdge_perm hab_rem
    have s1 : (a :: b :: endpoints es).Perm (endpoints es ++ [a, b]) := by
      simpa only [List.cons_append, List.nil_append] using
        List.perm_append_comm (l₁ := [a, b]) (l₂ := endpoints es)
    have h1 : (a :: b :: (endpoints es ++
        endpoints (removeMatchingEdge (removeMatchingEdges M es) a b))).Perm
        (endpoints es ++ a :: b ::
          endpoints (removeMatchingEdge (removeMatchingEdges M es) a b)) := by
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using
        s1.append_right (endpoints (removeMatchingEdge (removeMatchingEdges M es) a b))
    exact h1.trans ((hperm_one.append_left _).trans hperm_rest)

theorem pairMatched_removeMatchingEdges_iff {M : List (V × V)}
    (hndM : (endpoints M).Nodup) {es : List (V × V)}
    (hall : ∀ e ∈ es, PairMatched M e.1 e.2) (x y : V) :
    PairMatched (removeMatchingEdges M es) x y ↔
      PairMatched M x y ∧ x ∉ endpoints es ∧ y ∉ endpoints es := by
  induction es generalizing x y with
  | nil => simp [removeMatchingEdges, endpoints]
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    have hpm_rest := ih (fun e' he' => hall e' (List.mem_cons_of_mem _ he')) x y
    have hnd_rem : (endpoints (removeMatchingEdges M es)).Nodup :=
      hndM.sublist (endpoints_sublist_of_sublist (removeMatchingEdges_sublist M es))
    by_cases hab_rem : PairMatched (removeMatchingEdges M es) a b
    · rw [removeMatchingEdges, pairMatched_removeMatchingEdge_iff hnd_rem hab_rem, hpm_rest]
      simp only [endpoints, List.mem_cons, not_or]
      tauto
    · have herase : removeMatchingEdge (removeMatchingEdges M es) a b =
          removeMatchingEdges M es := by
        refine List.eraseP_of_forall_not fun p hp => ?_
        rcases p with ⟨u, v⟩
        simp only [decide_eq_true_eq, not_or]
        exact ⟨fun ⟨h1, h2⟩ => hab_rem (Or.inl (h1 ▸ h2 ▸ hp)),
          fun ⟨h1, h2⟩ => hab_rem (Or.inr (h1 ▸ h2 ▸ hp))⟩
      have hab_M : PairMatched M a b := hall (a, b) List.mem_cons_self
      have hab_in_es : a ∈ endpoints es ∨ b ∈ endpoints es := by
        by_contra hnot
        have ⟨ha_not, hb_not⟩ := not_or.mp hnot
        exact hab_rem ((ih (fun e' he' => hall e' (List.mem_cons_of_mem _ he')) a b).mpr
          ⟨hab_M, ha_not, hb_not⟩)
      rw [removeMatchingEdges, herase, hpm_rest]
      simp only [endpoints, List.mem_cons, not_or]
      constructor
      · rintro ⟨hpm, hx_es, hy_es⟩
        have hne_ab : ∀ u v, PairMatched M u v → u ∉ endpoints es → v ∉ endpoints es →
            u ≠ a ∧ u ≠ b := fun u v huv hu hv =>
          ⟨fun hua => by
              have hvb := (hua ▸ huv).unique_right hndM hab_M
              exact hab_in_es.elim (hua ▸ hu) (hvb ▸ hv),
           fun hub => by
              have hva := (hub ▸ huv).unique_right hndM hab_M.symm
              exact hab_in_es.elim (hva ▸ hv) (hub ▸ hu)⟩
        obtain ⟨hxa, hxb⟩ := hne_ab x y hpm hx_es hy_es
        obtain ⟨hya, hyb⟩ := hne_ab y x hpm.symm hy_es hx_es
        exact ⟨hpm, ⟨hxa, hxb, hx_es⟩, ⟨hya, hyb, hy_es⟩⟩
      · rintro ⟨hpm, ⟨_, _, hx_es⟩, ⟨_, _, hy_es⟩⟩
        exact ⟨hpm, hx_es, hy_es⟩

end RemoveEdges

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

/-! ### Shared odd-set permutation helpers for `toOddSetDual` -/

/-- Projecting the `oddSets` of `st.toDualState.toOddSetDual hp` to `(verts, weight)` recovers
the flat-mapped `oddSetEntries` of all top-level blossoms. -/
theorem map_oddSets_verts_weight (st : PhaseState n) (hp : st.toDualState.IsPartition) :
    (st.toDualState.toOddSetDual hp).oddSets.map (fun B => (B.verts, B.weight)) =
      (st.entries.map ForestEntry.blossom).flatMap Blossom.oddSetEntries := by
  simp only [DualState.toOddSetDual, toDualState, List.map_flatMap]
  have h1 :
      ((st.entries.map fun fe => (⟨fe.blossom, fe.label⟩ : LabeledBlossom n)).attach.flatMap
        fun x => (x.val.blossom.toOddSets (hp.1 x.val x.property)).map
          fun B => (B.verts, B.weight)) =
      (st.entries.map fun fe => (⟨fe.blossom, fe.label⟩ : LabeledBlossom n)).attach.flatMap
        fun x => x.val.blossom.oddSetEntries := by
    congr 1
    funext x
    exact Blossom.toOddSets_verts_weight x.val.blossom (hp.1 x.val x.property)
  rw [h1, List.flatMap_def, List.map_attach_eq_pmap]
  dsimp only
  rw [List.pmap_eq_map, ← List.flatMap_def, List.flatMap_map, List.flatMap_map]

/-- If two `PhaseState`s have permuted lists of top-level blossoms, their extracted `oddSets`
lists are permutations of each other. -/
theorem oddSets_perm_of_map_blossom_perm {st₁ st₂ : PhaseState n}
    (hp₁ : st₁.toDualState.IsPartition) (hp₂ : st₂.toDualState.IsPartition)
    (hperm : (st₁.entries.map ForestEntry.blossom).Perm (st₂.entries.map ForestEntry.blossom)) :
    (st₁.toDualState.toOddSetDual hp₁).oddSets.Perm
      (st₂.toDualState.toOddSetDual hp₂).oddSets := by
  let f : OddSet n → Finset (Fin n) × ℕ := fun B => (B.verts, B.weight)
  have hf : Function.Injective f := fun _ _ h => OddSet.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  rw [← List.map_perm_map_iff hf, map_oddSets_verts_weight, map_oddSets_verts_weight]
  exact hperm.flatMap_right Blossom.oddSetEntries

/-- If two `PhaseState`s have permuted positive-weight `oddSetEntries`, then their filtered
positive-weight `oddSets` are permutations of each other. -/
theorem oddSets_filter_pos_perm_of_entries_perm {st₁ st₂ : PhaseState n}
    (hp₁ : st₁.toDualState.IsPartition) (hp₂ : st₂.toDualState.IsPartition)
    (hperm :
      (((st₁.entries.map ForestEntry.blossom).flatMap Blossom.oddSetEntries).filter
          fun p => decide (0 < p.2)).Perm
        (((st₂.entries.map ForestEntry.blossom).flatMap Blossom.oddSetEntries).filter
          fun p => decide (0 < p.2))) :
    ((st₁.toDualState.toOddSetDual hp₁).oddSets.filter fun B => decide (0 < B.weight)).Perm
      ((st₂.toDualState.toOddSetDual hp₂).oddSets.filter fun B => decide (0 < B.weight)) := by
  let f : OddSet n → Finset (Fin n) × ℕ := fun B => (B.verts, B.weight)
  have hf : Function.Injective f := fun _ _ h => OddSet.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  rw [← List.map_perm_map_iff hf]
  change ((((st₁.toDualState.toOddSetDual hp₁).oddSets.filter
      ((fun p => decide (0 < p.2)) ∘ f)).map f)).Perm
    ((((st₂.toDualState.toOddSetDual hp₂).oddSets.filter
      ((fun p => decide (0 < p.2)) ∘ f)).map f))
  rw [← List.filter_map, ← List.filter_map, map_oddSets_verts_weight, map_oddSets_verts_weight]
  exact hperm

/-- Unwrapping (or wrapping) a zero-weight `Blossom.node 0 head tail` preserves the positive-weight
`oddSets` up to permutation. -/
theorem oddSets_filter_pos_perm_of_unwrap {st₁ st₂ : PhaseState n}
    (hp₁ : st₁.toDualState.IsPartition) (hp₂ : st₂.toDualState.IsPartition)
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    {rest : List (Blossom n)}
    (h₁ : (st₁.entries.map ForestEntry.blossom).Perm (Blossom.node 0 head tail :: rest))
    (h₂ : (st₂.entries.map ForestEntry.blossom).Perm
      ((head :: tail).map BlossomSlot.sub ++ rest)) :
    ((st₁.toDualState.toOddSetDual hp₁).oddSets.filter fun B => decide (0 < B.weight)).Perm
      ((st₂.toDualState.toOddSetDual hp₂).oddSets.filter fun B => decide (0 < B.weight)) := by
  refine oddSets_filter_pos_perm_of_entries_perm hp₁ hp₂ ?_
  have hp1 : ((st₁.entries.map ForestEntry.blossom).flatMap Blossom.oddSetEntries).Perm
      ((Blossom.node 0 head tail).oddSetEntries ++ rest.flatMap Blossom.oddSetEntries) := by
    simpa only [List.flatMap_cons] using h₁.flatMap_right Blossom.oddSetEntries
  have hp2 : ((st₂.entries.map ForestEntry.blossom).flatMap Blossom.oddSetEntries).Perm
      (((head :: tail).flatMap fun s => s.sub.oddSetEntries) ++
        rest.flatMap Blossom.oddSetEntries) := by
    simpa only [List.flatMap_append, List.flatMap_map, Function.comp_def] using
      h₂.flatMap_right Blossom.oddSetEntries
  have hfilt :
      (((Blossom.node 0 head tail).oddSetEntries ++ rest.flatMap Blossom.oddSetEntries).filter
        fun p => decide (0 < p.2)) =
      ((((head :: tail).flatMap fun s => s.sub.oddSetEntries) ++
        rest.flatMap Blossom.oddSetEntries).filter fun p => decide (0 < p.2)) := by
    rw [Blossom.oddSetEntries_node, List.cons_append, List.filter_cons]
    simp
  exact (hp1.filter _).trans (hfilt ▸ (hp2.filter _).symm)

/-! ### Basic consequences of `IsPartition`, `Valid`, and potential bound -/

theorem entry_structValid_of_isPartition {st : PhaseState n} (hp : st.toDualState.IsPartition)
    {fe : ForestEntry n} (hfe : fe ∈ st.entries) : fe.blossom.StructValid :=
  hp.1 ⟨fe.blossom, fe.label⟩ (List.mem_map_of_mem hfe)

theorem unique_entry_idx_of_isPartition {st : PhaseState n} (hp : st.toDualState.IsPartition)
    {i j : ℕ} (hi : i < st.entries.length) (hj : j < st.entries.length)
    {v : Fin n} (hv₁ : v ∈ st.entries[i].blossom.verts)
    (hv₂ : v ∈ st.entries[j].blossom.verts) : i = j :=
  hp.unique_idx (by simpa [toDualState] using hi) (by simpa [toDualState] using hj)
    (by simpa [toDualState] using hv₁) (by simpa [toDualState] using hv₂)

theorem Valid.entry_structValid {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {fe : ForestEntry n} (hfe : fe ∈ st.entries) : fe.blossom.StructValid :=
  entry_structValid_of_isPartition hv.isPart hfe

theorem Valid.pairwise_disjoint {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) :
    st.entries.Pairwise fun fe₁ fe₂ => Disjoint fe₁.blossom.verts fe₂.blossom.verts := by
  have h := hv.isPart.2.1
  simp only [toDualState, List.pairwise_map] at h
  exact h

theorem Valid.nodup_entries {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) : st.entries.Nodup := by
  refine hv.pairwise_disjoint.imp_of_mem fun {a b} _ _ hdisj heq => ?_
  subst heq
  exact Finset.disjoint_left.mp hdisj (Blossom.base_mem_verts a.blossom)
    (Blossom.base_mem_verts a.blossom)

theorem Valid.unique_entry_idx {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {i j : ℕ} (hi : i < st.entries.length) (hj : j < st.entries.length)
    {v : Fin n} (hv₁ : v ∈ st.entries[i].blossom.verts)
    (hv₂ : v ∈ st.entries[j].blossom.verts) : i = j :=
  unique_entry_idx_of_isPartition hv.isPart hi hj hv₁ hv₂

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

theorem Valid.exists_two_exposed_of_exposedCount_pos {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hpos : 0 < st.exposedCount) :
    ∃ fe₁ ∈ st.entries, ∃ fe₂ ∈ st.entries,
      fe₁ ≠ fe₂ ∧ fe₁.blossom.base ∉ endpoints st.extMatch ∧
      fe₂.blossom.base ∉ endpoints st.extMatch := by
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
    exact ⟨a, ha.1, b, hb.1, fun h => hnd.1 (h ▸ List.mem_cons_self),
      of_decide_eq_true ha.2, of_decide_eq_true hb.2⟩

theorem Valid.exists_two_outer_of_exposedCount_pos {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hpos : 0 < st.exposedCount) :
    ∃ fe₁ ∈ st.entries, ∃ fe₂ ∈ st.entries,
      fe₁ ≠ fe₂ ∧ fe₁.label = .outer ∧ fe₂.label = .outer := by
  obtain ⟨fe₁, h₁, fe₂, h₂, hne, hexp₁, hexp₂⟩ := hv.exists_two_exposed_of_exposedCount_pos hpos
  exact ⟨fe₁, h₁, fe₂, h₂, hne, ((hv.exposed_iff h₁).mp hexp₁).1, ((hv.exposed_iff h₂).mp hexp₂).1⟩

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

/-- Every valid phase state has at most `n` top-level entries. -/
theorem Valid.length_entries_le {st : PhaseState n} {δ : Fin n → Fin n → ℕ} (hv : st.Valid δ) :
    st.entries.length ≤ n := by
  have h1 : ∀ l : List (ForestEntry n), l.length ≤ (l.map fun fe => fe.blossom.verts.card).sum := by
    intro l
    induction l with
    | nil => simp
    | cons fe l ih =>
      have hpos : 0 < fe.blossom.verts.card :=
        Finset.card_pos.mpr ⟨fe.blossom.base, Blossom.base_mem_verts _⟩
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  exact (h1 st.entries).trans hv.sum_verts_card_eq.le

theorem Valid.sum_nonTrivialCount_le {st : PhaseState n} {δ : Fin n → Fin n → ℕ} (hv : st.Valid δ) :
    (st.entries.map fun fe => fe.blossom.nonTrivialCount).sum ≤ n := by
  have hcard_sum := hv.sum_verts_card_eq
  have hle : (st.entries.map fun fe => fe.blossom.nonTrivialCount).sum ≤
      (st.entries.map fun fe => fe.blossom.verts.card).sum :=
    List.sum_le_sum fun fe hfe => by
      have := Blossom.two_mul_nonTrivialCount_le_card (hv.entry_structValid hfe)
      omega
  omega

theorem Valid.potential_le {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) : st.potential ≤ 2 * n := by
  have h1 : st.nonOuterNonTrivialCount ≤
      (st.entries.map fun fe => fe.blossom.nonTrivialCount).sum :=
    ((List.filter_sublist).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  have h2 := hv.sum_nonTrivialCount_le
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
      have h1 : fe.blossom.internalMatching.Sublist
          (st.entries.flatMap fun f => f.blossom.internalMatching) := by
        simpa only [List.flatMap_singleton] using
          (List.singleton_sublist.mpr hfe).flatMap fun f => f.blossom.internalMatching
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

/-- When top-level blossom bases and external matching endpoints are both duplicate-free and every
external matching endpoint is a top-level base, the exposed and matched top-level blossoms
partition `st.entries`. -/
theorem exposedCount_add_length_endpoints (st : PhaseState n)
    (hnd_bases : (st.entries.map fun fe => fe.blossom.base).Nodup)
    (hnd_ep : (endpoints st.extMatch).Nodup)
    (hbases : ∀ v ∈ endpoints st.extMatch, ∃ fe ∈ st.entries, fe.blossom.base = v) :
    st.exposedCount + (endpoints st.extMatch).length = st.entries.length := by
  have hpart := List.length_eq_countP_add_countP (l := st.entries)
    (fun fe => decide (fe.blossom.base ∉ endpoints st.extMatch))
  have hmatched_eq : (st.entries.countP fun a =>
      decide (¬decide (a.blossom.base ∉ endpoints st.extMatch) = true)) =
      (endpoints st.extMatch).length := by
    rw [List.countP_eq_length_filter]
    have hperm : ((st.entries.filter fun a =>
        decide (¬decide (a.blossom.base ∉ endpoints st.extMatch) = true)).map
          fun fe => fe.blossom.base).Perm (endpoints st.extMatch) := by
      rw [List.perm_ext_iff_of_nodup (hnd_bases.sublist (List.filter_sublist.map _)) hnd_ep]
      intro v
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, not_not]
      exact ⟨fun ⟨fe, ⟨_, hv⟩, hbe⟩ => hbe ▸ hv,
        fun hv => let ⟨fe, hfe, hbe⟩ := hbases v hv; ⟨fe, ⟨hfe, hbe.symm ▸ hv⟩, hbe⟩⟩
    simpa only [List.length_map] using hperm.length_eq
  rw [exposedCount, hpart, hmatched_eq]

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

/-- Wrapping a list of top-level blossoms `head :: tail` into a structurally valid `Blossom.node`
preserves `DualState.IsPartition`. -/
theorem isPartition_of_wrap {st st' : PhaseState n}
    (hpart : st.toDualState.IsPartition)
    {w : ℕ} {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    (hvalid_b : (Blossom.node w head tail).StructValid)
    {rest : List (Blossom n)}
    (hperm_new : (st'.entries.map ForestEntry.blossom).Perm (Blossom.node w head tail :: rest))
    (hperm_orig : (st.entries.map ForestEntry.blossom).Perm
      ((head :: tail).map BlossomSlot.sub ++ rest)) :
    st'.toDualState.IsPartition := by
  have hpw_orig : (st.entries.map ForestEntry.blossom).Pairwise
      fun b₁ b₂ => Disjoint b₁.verts b₂.verts := by
    simpa only [toDualState, List.pairwise_map] using hpart.2.1
  have hpw_split :=
    (hperm_orig.pairwise_iff (R := fun b₁ b₂ : Blossom n => Disjoint b₁.verts b₂.verts)
      fun {_ _} h => h.symm).mp hpw_orig
  rw [List.pairwise_append] at hpw_split
  have hpw_new : (Blossom.node w head tail :: rest).Pairwise
      fun b₁ b₂ => Disjoint b₁.verts b₂.verts := by
    rw [List.pairwise_cons]
    refine ⟨fun b hb => Finset.disjoint_left.mpr fun x hxbNew hxb => ?_, hpw_split.2.1⟩
    obtain ⟨s, hs, hxs⟩ := Blossom.mem_verts_node_iff.mp hxbNew
    exact Finset.disjoint_left.mp (hpw_split.2.2 s.sub (List.mem_map_of_mem hs) b hb) hxs hxb
  refine ⟨?_, ?_, ?_⟩
  · intro lb hlb
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
    rcases List.mem_cons.mp (hperm_new.subset (List.mem_map_of_mem hfe)) with hb | hrest
    · exact hb ▸ hvalid_b
    · obtain ⟨fe₀, hfe₀, hfe₀b⟩ :=
        List.mem_map.mp (hperm_orig.symm.subset (List.mem_append_right _ hrest))
      exact hfe₀b ▸ hpart.1 ⟨fe₀.blossom, fe₀.label⟩ (List.mem_map_of_mem hfe₀)
  · simpa only [toDualState, List.pairwise_map] using
      (hperm_new.symm.pairwise_iff (R := fun b₁ b₂ : Blossom n => Disjoint b₁.verts b₂.verts)
        fun {_ _} h => h.symm).mp hpw_new
  · intro x
    obtain ⟨lb, hlb, hxlb⟩ := hpart.2.2 x
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
    rcases List.mem_append.mp (hperm_orig.subset (List.mem_map_of_mem hfe)) with hcyc | hrest
    · obtain ⟨s, hs, hsb⟩ := List.mem_map.mp hcyc
      obtain ⟨fe', hfe', hfe'b⟩ :=
        List.mem_map.mp (hperm_new.symm.subset List.mem_cons_self)
      exact ⟨⟨fe'.blossom, fe'.label⟩, List.mem_map_of_mem hfe',
        hfe'b ▸ Blossom.mem_verts_node_iff.mpr ⟨s, hs, hsb ▸ hxlb⟩⟩
    · obtain ⟨fe', hfe', hfe'b⟩ :=
        List.mem_map.mp (hperm_new.symm.subset (List.mem_cons_of_mem _ hrest))
      exact ⟨⟨fe'.blossom, fe'.label⟩, List.mem_map_of_mem hfe', hfe'b ▸ hxlb⟩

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

/-- If two `PhaseState`s have the same number of entries with pointwise structurally valid blossoms
and identical vertex sets, `IsPartition` transfers from one to the other. -/
theorem isPartition_of_verts_eq {st st' : PhaseState n} (hp : st.toDualState.IsPartition)
    (hlen : st'.entries.length = st.entries.length)
    (hvalid : ∀ (i : ℕ) (hi : i < st'.entries.length), st'.entries[i].blossom.StructValid)
    (hverts : ∀ (i : ℕ) (hi : i < st.entries.length),
      (st'.entries[i]'(hlen.symm ▸ hi)).blossom.verts = st.entries[i].blossom.verts) :
    st'.toDualState.IsPartition := by
  refine ⟨fun lb hlb => ?_, ?_, fun x => ?_⟩
  · obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfe
    exact hvalid i hi
  · simp only [toDualState, List.pairwise_iff_getElem, List.length_map, List.getElem_map]
    intro a b ha hb hab
    change Disjoint st'.entries[a].blossom.verts st'.entries[b].blossom.verts
    rw [hverts a (by omega), hverts b (by omega)]
    have hpw := List.pairwise_iff_getElem.mp hp.2.1 a b (by simp [toDualState]; omega)
      (by simp [toDualState]; omega) hab
    simpa [toDualState] using hpw
  · obtain ⟨lb, hlb, hxlb⟩ := hp.2.2 x
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfe
    refine ⟨⟨(st'.entries[i]'(by omega)).blossom, (st'.entries[i]'(by omega)).label⟩,
      List.mem_map_of_mem (List.getElem_mem (by omega)), ?_⟩
    rw [hverts i hi]
    exact hxlb

/-- Phase reset `startPhase` produces a `Valid` state from any pre-reset state satisfying the
label-independent primal-dual invariants (partition, feasibility, external matching invariants,
blossom tightness, exposed parity, even exposed count, and exposed nonnegativity). -/
theorem valid_startPhase_of_pre {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hp : st.toDualState.IsPartition)
    (hfeas : (st.toDualState.toOddSetDual hp).IsFeasible fun u v => 2 * (δ u v : ℤ))
    (hnd : (endpoints st.extMatch).Nodup)
    (hbases : ∀ v ∈ endpoints st.extMatch, ∃ fe ∈ st.entries, fe.blossom.base = v)
    (hextT : ∀ e ∈ st.extMatch,
      (st.toDualState.toOddSetDual hp).edgeDual e = 2 * (δ e.1 e.2 : ℤ))
    (hblosT : ∀ fe ∈ st.entries, ∀ e ∈ fe.blossom.allEdges,
      (st.toDualState.toOddSetDual hp).edgeDual e = 2 * (δ e.1 e.2 : ℤ))
    (hpar : ∃ p : Prop, ∀ fe ∈ st.entries, fe.blossom.base ∉ endpoints st.extMatch →
      ∀ v ∈ fe.blossom.verts, Even ((st.toDualState.toOddSetDual hp).effPot v) ↔ p)
    (heven : Even st.exposedCount)
    (hexpNN : ∀ fe ∈ st.entries, fe.blossom.base ∉ endpoints st.extMatch →
      0 ≤ (st.toDualState.toOddSetDual hp).effPot fe.blossom.base) :
    (startPhase st).Valid δ := by
  have hp' : (startPhase st).toDualState.IsPartition :=
    isPartition_of_verts_eq hp (by simp [startPhase])
      (fun i hi => by
        simp only [startPhase, List.getElem_map]
        exact hp.1 _ (List.mem_map_of_mem (List.getElem_mem (by simpa [startPhase] using hi))))
      (fun i hi => by simp [startPhase])
  have hodd := oddSets_perm_of_map_blossom_perm hp' hp (by simp [startPhase, Function.comp_def])
  have hedge := OddSetDual.edgeDual_eq_of_filter_pos_perm
    (d₁ := (startPhase st).toDualState.toOddSetDual hp')
    (d₂ := st.toDualState.toOddSetDual hp) rfl (hodd.filter _)
  have heff := OddSetDual.effPot_eq_of_filter_pos_perm
    (d₁ := (startPhase st).toDualState.toOddSetDual hp')
    (d₂ := st.toDualState.toOddSetDual hp) rfl (hodd.filter _)
  refine ⟨hp', (OddSetDual.isFeasible_iff_of_filter_pos_perm
      (d₁ := (startPhase st).toDualState.toOddSetDual hp')
      (d₂ := st.toDualState.toOddSetDual hp) rfl (hodd.filter _) _).mpr hfeas,
    hnd, ?_, fun e he => (hedge e).trans (hextT e he), ?_, ?_, ?_, ?_, ?_, ?_,
    (exposedCount_startPhase st).symm ▸ heven, ?_⟩
  · intro v hv_ep
    obtain ⟨fe, hfe, hbe⟩ := hbases v hv_ep
    exact ⟨_, List.mem_map_of_mem hfe, hbe⟩
  · intro fe' hfe' e he
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    exact (hedge e).trans (hblosT fe hfe e he)
  · intro fe' hfe' hfree
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    dsimp only at hfree
    have hmem : fe.blossom.base ∈ endpoints st.extMatch := by
      by_contra hnot
      simp [hnot] at hfree
    obtain ⟨⟨u, v⟩, huv, hbase_eq⟩ := mem_endpoints.mp hmem
    obtain ⟨b, hpm⟩ : ∃ b, PairMatched st.extMatch fe.blossom.base b :=
      hbase_eq.elim (fun h => ⟨v, Or.inl (h ▸ huv)⟩) (fun h => ⟨u, Or.inr (h ▸ huv)⟩)
    obtain ⟨partner, hpart, hbase⟩ := hbases b hpm.mem_endpoints_right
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
  · obtain ⟨p, hp_par⟩ := hpar
    refine ⟨p, fun fe' hfe' hnf v hv_fe => ?_⟩
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    dsimp only at hnf hv_fe
    have hexp : fe.blossom.base ∉ endpoints st.extMatch := fun hmem => by simp [hmem] at hnf
    exact (heff v).symm ▸ hp_par fe hfe hexp v hv_fe
  · intro fe' hfe' hexp
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    rw [heff]
    exact hexpNN fe hfe hexp

theorem valid_startPhase {st : PhaseState n} {δ : Fin n → Fin n → ℕ} (hv : st.Valid δ) :
    (startPhase st).Valid δ :=
  valid_startPhase_of_pre hv.isPart hv.feasible hv.extNodup hv.extBases hv.extTight
    hv.blossomTight
    (let ⟨p, hp⟩ := hv.parity
     ⟨p, fun fe hfe hexp v hv_fe =>
       hp fe hfe (by simp [((hv.exposed_iff hfe).mp hexp).1]) v hv_fe⟩)
    hv.evenExposed hv.exposedNonneg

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
    (hy_ne : y.label ≠ .outer) (hz_ne : z.label ≠ .outer) :
    (st.growStep u v y z).potential < st.potential := by
  have hperm := perm_entries_growStep hv hy hz hyz
  have hy_beq : (y.label == .outer) = false := beq_false_of_ne hy_ne
  have hz_beq : (z.label == .outer) = false := beq_false_of_ne hz_ne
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
        exact hz_ne (beq_iff_eq.mp ha.2)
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
      List.map_append, List.sum_append, hy_beq, hz_beq] at h1 ⊢
    simp at h1 ⊢
    omega
  have hnt_eq : (st.growStep u v y z).nonOuterNonTrivialCount + z.blossom.nonTrivialCount =
      st.nonOuterNonTrivialCount := by
    have h1 := ((hperm.filter fun fe => fe.label != .outer).map
      fun fe => fe.blossom.nonTrivialCount).sum_eq
    simp only [growStep, nonOuterNonTrivialCount, List.filter_append, List.filter_cons,
      List.filter_nil, List.map_append, List.sum_append, bne, hy_beq, hz_beq] at h1 ⊢
    simp at h1 ⊢
    omega
  have hz_pos : 0 < z.blossom.verts.card :=
    Finset.card_pos.mpr ⟨z.blossom.base, Blossom.base_mem_verts _⟩
  rw [potential, potential, houter_eq]
  omega

/-- Transport `effPot` parity across an even-dual edge `(a, b)` into every vertex of a valid
top-level blossom containing `b`. -/
theorem Valid.effPot_parity_blossom_of_even_edge {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {fe : ForestEntry n} (hfe : fe ∈ st.entries) {p : Prop}
    {a b : Fin n} (ha : Even ((st.toDualState.toOddSetDual hv.isPart).effPot a) ↔ p)
    (hb : b ∈ fe.blossom.verts)
    (heven : Even ((st.toDualState.toOddSetDual hv.isPart).edgeDual (a, b))) :
    ∀ w ∈ fe.blossom.verts, Even ((st.toDualState.toOddSetDual hv.isPart).effPot w) ↔ p :=
  fun w hw =>
    (effPot_parity_inside_blossom (hv.entry_structValid hfe)
      (fun e he => ⟨(δ e.1 e.2 : ℤ), by rw [hv.blossomTight fe hfe e he, two_mul]⟩) w hw b hb).trans
      (((OddSetDual.even_edgeDual_iff_effPot_parity _ a b).mp heven).symm.trans ha)

/-- Every external matching pair `(a, b)` in a valid state has even `edgeDual`. -/
theorem Valid.even_edgeDual_of_pairMatched {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {a b : Fin n} (h : PairMatched st.extMatch a b) :
    Even ((st.toDualState.toOddSetDual hv.isPart).edgeDual (a, b)) := by
  rcases h with h | h
  · exact ⟨(δ a b : ℤ), by rw [hv.extTight _ h, two_mul]⟩
  · rw [← OddSetDual.edgeDual_swap]
    exact ⟨(δ b a : ℤ), by rw [hv.extTight _ h, two_mul]⟩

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
  have hkept_ne : ∀ fe ∈ st.entries, fe ≠ y → fe ≠ z → fe ∈ kept := fun fe hfe h1 h2 =>
    List.mem_filter.mpr ⟨hfe, Bool.and_eq_true_iff.mpr
      ⟨bne_iff_ne.mpr fun h => h1 ((hv.base_eq_iff hfe hy).mp h),
       bne_iff_ne.mpr fun h => h2 ((hv.base_eq_iff hfe hz).mp h)⟩⟩
  have hkept_nf : ∀ fe ∈ st.entries, fe.label ≠ .free → fe ∈ kept := fun fe hfe hnf =>
    hkept_ne fe hfe (fun h => hnf (h ▸ hy_free)) (fun h => hnf (h ▸ hz_free))
  obtain ⟨emb, hemb⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp
    (List.filter_sublist (l := st.entries) (p := keepPred))
  have hlen : (st.growStep u v y z).entries.length = kept.length + 2 := by
    simp [growStep, kept, keepPred]
  have hkept_get : ∀ (i : ℕ) (hik : i < kept.length),
      (st.growStep u v y z).entries[i]'(by omega) = st.entries[(emb ⟨i, hik⟩).val] := fun i hik =>
    by simpa only [growStep, kept, keepPred, List.getElem_append_left hik, List.get_eq_getElem]
      using hemb ⟨i, hik⟩
  have hlast0 : (st.growStep u v y z).entries[kept.length]'(by omega) =
      ⟨y.blossom, .inner, some (u, v)⟩ := by simp [growStep, kept, keepPred]
  have hlast1 : (st.growStep u v y z).entries[kept.length + 1]'(by omega) =
      ⟨z.blossom, .outer, some (y.blossom.base, z.blossom.base)⟩ := by
    simp [growStep, kept, keepPred]
  have hlift : ∀ (i : ℕ) (hik : i < kept.length) (m : ℕ) (hm : m < st.entries.length),
      st.entries[m].label ≠ .free →
      ∃ (q : ℕ) (hq : q < kept.length),
        (st.growStep u v y z).entries[q]'(by omega) = st.entries[m] ∧
        (q < i ↔ m < (emb ⟨i, hik⟩).val) ∧ (i < q ↔ (emb ⟨i, hik⟩).val < m) := by
    intro i hik m hm hnf
    obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp (hkept_nf _ (List.getElem_mem hm) hnf)
    have heq : emb ⟨q, hq⟩ = ⟨m, hm⟩ := Fin.ext ((List.Nodup.getElem_inj_iff hv.nodup_entries).mp
      ((hemb ⟨q, hq⟩).symm.trans hqeq))
    exact ⟨q, hq, by simp only [hkept_get q hq, heq],
      by simpa only [heq, Fin.lt_def] using (emb.lt_iff_lt (a := ⟨q, hq⟩) (b := ⟨i, hik⟩)).symm,
      by simpa only [heq, Fin.lt_def] using (emb.lt_iff_lt (a := ⟨i, hik⟩) (b := ⟨q, hq⟩)).symm⟩
  refine hv.of_map_blossom_perm rfl rfl (by simpa [growStep, kept, keepPred] using
    (perm_entries_growStep hv hy hz hyz).map ForestEntry.blossom) ?_ ?_ ?_ ?_ ?_
  · intro fe hfe hfree
    rcases List.mem_append.mp hfe with hfe | hfe
    · obtain ⟨hfe_st, hkp⟩ := List.mem_filter.mp hfe
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hkp
      obtain ⟨hpar, partner, hpart, hpfree, hpm⟩ := hv.freeSpec fe hfe_st hfree
      refine ⟨hpar, partner, List.mem_append_left _ (hkept_ne partner hpart
        (fun h => hkp.2 (hmatch.unique_right hv.extNodup (h ▸ hpm).symm).symm)
        (fun h => hkp.1 (hmatch.symm.unique_right hv.extNodup (h ▸ hpm).symm).symm)), hpfree, hpm⟩
    · rcases (by simpa using hfe : fe = _ ∨ fe = _) with rfl | rfl <;> cases hfree
  · intro fe hfe houter hpar
    rcases List.mem_append.mp hfe with hfe | hfe
    · exact hv.outerRootSpec fe (List.mem_filter.mp hfe).1 houter hpar
    · rcases (by simpa using hfe : fe = _ ∨ fe = _) with rfl | rfl <;> simp at houter hpar
  · intro i hi houter p hpar
    by_cases hik : i < kept.length
    · rw [hkept_get i hik] at houter hpar
      obtain ⟨j₀, hj₀, hj₀_in, hp_eq, hpm⟩ := hv.outerChildSpec _ _ houter p hpar
      obtain ⟨j₁, hj₁, hj₁_eq, hjlt, _⟩ := hlift i hik j₀ (by omega) (by simp [hj₀_in])
      exact ⟨j₁, hjlt.mpr hj₀, hj₁_eq.symm ▸ hj₀_in,
        hj₁_eq.symm ▸ (hkept_get i hik).symm ▸ hp_eq, hpm⟩
    · rcases (show i = kept.length ∨ i = kept.length + 1 by omega) with rfl | rfl
      · cases hlast0 ▸ houter
      · obtain rfl := Option.some.inj (hlast1 ▸ hpar)
        exact ⟨kept.length, by omega, by rw [hlast0], by rw [hlast0, hlast1], hmatch⟩
  · intro i hi hinner
    by_cases hik : i < kept.length
    · rw [hkept_get i hik] at hinner
      obtain ⟨⟨p, hpar, j₀, hj₀, hj₀_out, hp1, hp2, htp⟩,
          k₀, hk₀, hik₀, hk₀_out, hk₀_par, hk₀_pm⟩ := hv.innerSpec _ _ hinner
      obtain ⟨j₁, hj₁, hj₁_eq, hjlt, _⟩ := hlift i hik j₀ (by omega) (by simp [hj₀_out])
      obtain ⟨k₁, hk₁, hk₁_eq, _, hklt⟩ := hlift i hik k₀ hk₀ (by simp [hk₀_out])
      exact ⟨⟨p, (hkept_get i hik).symm ▸ hpar, j₁, hjlt.mpr hj₀, hj₁_eq.symm ▸ hj₀_out,
          hj₁_eq.symm ▸ hp1, (hkept_get i hik).symm ▸ hp2, htp⟩,
        k₁, by omega, hklt.mpr hik₀, hk₁_eq.symm ▸ hk₀_out,
        hk₁_eq.symm ▸ (hkept_get i hik).symm ▸ hk₀_par,
        hk₁_eq.symm ▸ (hkept_get i hik).symm ▸ hk₀_pm⟩
    · rcases (show i = kept.length ∨ i = kept.length + 1 by omega) with rfl | rfl
      · obtain ⟨jx, hjx, hxeq⟩ := List.mem_iff_getElem.mp (hkept_nf x hx (by simp [hx_out]))
        have hjx_eq : (st.growStep u v y z).entries[jx]'(by omega) = x := by
          simpa only [growStep, kept, keepPred, List.getElem_append_left hjx] using hxeq
        exact ⟨⟨(u, v), by rw [hlast0], jx, hjx, hjx_eq.symm ▸ hx_out, hjx_eq.symm ▸ hu,
            hlast0.symm ▸ hv_y, htight⟩,
          kept.length + 1, by omega, by omega, by rw [hlast1], by rw [hlast0, hlast1],
          by
            rw [hlast0, hlast1]
            exact hmatch⟩
      · cases hlast1 ▸ hinner
  · obtain ⟨p, hp_par⟩ := hv.parity
    refine ⟨p, fun fe hfe hnf w hw_fe => ?_⟩
    rcases List.mem_append.mp hfe with hfe | hfe
    · exact hp_par fe (List.mem_filter.mp hfe).1 hnf w hw_fe
    · have hy_par := hv.effPot_parity_blossom_of_even_edge hy
        (hp_par x hx (by simp [hx_out]) u hu) hv_y ⟨(δ u v : ℤ), by rw [htight, two_mul]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfe
      rcases hfe with rfl | rfl
      · exact hy_par w hw_fe
      · exact hv.effPot_parity_blossom_of_even_edge hz
          (hy_par y.blossom.base (Blossom.base_mem_verts _)) (Blossom.base_mem_verts _)
          (hv.even_edgeDual_of_pairMatched hmatch) w hw_fe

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
    | leaf v => simp [Blossom.updateTopWeight, Blossom.nonTrivialCount_leaf]
    | node w head tail =>
      cases lbl <;> simp [Blossom.updateTopWeight, Blossom.nonTrivialCount_node]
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
