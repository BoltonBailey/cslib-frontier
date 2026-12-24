/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matching.Blossom.Paths
import CslibFrontier.Foundations.Data.List.LookupBEq

/-!
# Alternating-Path Augmentation for Edmonds' Weighted Blossom Algorithm

This module implements the augmenting-path transition (`PhaseState.augmentStep`) for Edmonds'
weighted blossom algorithm on complete graphs `Fin n` with symmetric `ℕ` edge weights
([Edmonds1965]; [KorteVygen2018], Chapter 11). Given a tight edge `(u, v)` connecting two `outer`
blossoms `i₁, i₂` in distinct alternating trees, `augmentStep` computes the reroot targets and
alternating matching swaps along both root paths (`augmentPathData`), updates `extMatch`, resets
the alternating forest for the next phase via `startPhase`, decreases `exposedCount` by `2`, and
preserves `PhaseState.Valid δ`.

This is part of Milestone 3 (`#20970`) toward Edmonds' polynomial-time weighted blossom algorithm
and polynomial-time Christofides `3/2`-approximation for metric TSP.

## Main definitions

* `Cslib.Algorithms.Lean.Matching.PhaseState.AugmentPathData`: record of reroot targets, old
  external matching edges to remove, and new external matching edges to insert along an alternating
  root path.
* `Cslib.Algorithms.Lean.Matching.PhaseState.augmentPathData`: computes `AugmentPathData` along an
  odd-length alternating root path.
* `Cslib.Algorithms.Lean.Matching.PhaseState.augmentStep`: augments the matching along a tight
  edge between two `outer` blossoms with distinct roots and resets the forest.

## Main results

* `Cslib.Algorithms.Lean.Matching.PhaseState.augmentPathData_spec`: specification of reroot
  targets, matching edges, tightness, and endpoint permutations produced by `augmentPathData`.
* `Cslib.Algorithms.Lean.Matching.PhaseState.exposedCount_augmentStep`: augmentation decreases
  `exposedCount` by `2`.
* `Cslib.Algorithms.Lean.Matching.PhaseState.valid_augmentStep`: augmentation preserves
  `PhaseState.Valid δ`.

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

/-! ### Alternating-path augmentation (`augmentStep`) -/

/-- Data collected along an odd-length alternating root path for augmentation: reroot targets
`(entryIdx, newBase)`, old external matching edges to remove, and new external matching edges to
insert. -/
structure AugmentPathData (n : ℕ) where
  /-- Pairs `(idx, target)` specifying the new base vertex for each blossom on the root path. -/
  reroots : List (ℕ × Fin n)
  /-- Old external matching edges along the root path to remove from `extMatch`. -/
  oldMs : List (Fin n × Fin n)
  /-- New external matching edges along the root path to insert into `extMatch`. -/
  newMs : List (Fin n × Fin n)

/-- Along an odd-length alternating root path `p` ending with target vertex `t`, compute the
reroot targets, old external matching edges to remove, and new external matching edges to add. -/
@[expose] def augmentPathData (entries : List (ForestEntry n)) (t : Fin n) :
    List ℕ → AugmentPathData n
  | [] => ⟨[], [], []⟩
  | [r] => ⟨[(r, t)], [], []⟩
  | [r₀, r₁] => ⟨[(r₀, t), (r₁, t)], [], []⟩
  | r₀ :: r₁ :: r₂ :: rest =>
      let (a, b) := (entries[r₁]?.bind ForestEntry.parentEdge).getD (t, t)
      let oldEdge := (entries[r₂]?.bind ForestEntry.parentEdge).getD (t, t)
      let d := augmentPathData entries t (r₂ :: rest)
      ⟨(r₀, a) :: (r₁, b) :: d.reroots, oldEdge :: d.oldMs, (a, b) :: d.newMs⟩

/-- Augment the matching along a tight edge `(u, v)` connecting two `outer` entries `i₁, i₂` with
distinct exposed roots, rerooting every blossom on both root paths and resetting the alternating
forest for the next phase via `startPhase`. -/
@[expose] def augmentStep (st : PhaseState n) (i₁ i₂ : ℕ) (u v : Fin n) : PhaseState n :=
  let p₁ := rootPath st.entries i₁
  let p₂ := rootPath st.entries i₂
  let d₁ := augmentPathData st.entries u p₁
  let d₂ := augmentPathData st.entries v p₂
  let reroots := d₁.reroots ++ d₂.reroots
  let extMatch' := (u, v) :: (d₁.newMs ++ d₂.newMs) ++
    removeMatchingEdges st.extMatch (d₁.oldMs ++ d₂.oldMs)
  let entries' := st.entries.zipIdx.map fun p =>
    let b' := match reroots.find? fun q => q.1 == p.2 with
      | some (_, target) => p.1.blossom.reroot target
      | none => p.1.blossom
    ⟨b', .outer, none⟩
  startPhase { vertexPot := st.vertexPot, entries := entries', extMatch := extMatch' }

/-- Specification of `augmentPathData` on an odd-length alternating root path ending at a blossom
containing `t`. -/
theorem augmentPathData_spec {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hp : st.toDualState.IsPartition) :
    ∀ (p : List ℕ) (t : Fin n) (hodd : p.length % 2 = 1)
      (hlt : ∀ k ∈ p, k < st.entries.length)
      (_ht_last : t ∈ (st.entries[p[p.length - 1]'(by omega)]'(
        hlt _ (List.getElem_mem (by omega)))).blossom.verts)
      (_hinner : ∀ (j : ℕ) (hj : 2 * j + 1 < p.length),
        ∃ e, (st.entries[p[2 * j + 1]'hj]'(hlt _ (List.getElem_mem hj))).parentEdge = some e ∧
          e.1 ∈ (st.entries[p[2 * j]'(by omega)]'(
            hlt _ (List.getElem_mem (by omega)))).blossom.verts ∧
          e.2 ∈ (st.entries[p[2 * j + 1]'hj]'(hlt _ (List.getElem_mem hj))).blossom.verts ∧
          (st.toDualState.toOddSetDual hp).edgeDual e = 2 * (δ e.1 e.2 : ℤ))
      (_houter : ∀ (j : ℕ) (hj : 2 * j + 2 < p.length),
        (st.entries[p[2 * j + 2]'hj]'(hlt _ (List.getElem_mem hj))).parentEdge =
          some ((st.entries[p[2 * j + 1]'(by omega)]'(
              hlt _ (List.getElem_mem (by omega)))).blossom.base,
            (st.entries[p[2 * j + 2]'hj]'(hlt _ (List.getElem_mem hj))).blossom.base) ∧
        PairMatched st.extMatch
          (st.entries[p[2 * j + 1]'(by omega)]'(hlt _ (List.getElem_mem (by omega)))).blossom.base
          (st.entries[p[2 * j + 2]'hj]'(hlt _ (List.getElem_mem hj))).blossom.base),
      let d := augmentPathData st.entries t p
      d.reroots.map Prod.fst = p ∧
      (∀ q ∈ d.reroots, ∃ hk : q.1 < st.entries.length, q.2 ∈ st.entries[q.1].blossom.verts) ∧
      (∀ e ∈ d.oldMs, PairMatched st.extMatch e.1 e.2) ∧
      (∀ e ∈ d.newMs, (st.toDualState.toOddSetDual hp).edgeDual e = 2 * (δ e.1 e.2 : ℤ)) ∧
      (endpoints d.oldMs = p.tail.pmap (fun k hk => (st.entries[k]'hk).blossom.base)
        (fun k hk => hlt k (List.mem_of_mem_tail hk))) ∧
      (t :: endpoints d.newMs).Perm (d.reroots.map Prod.snd)
  | [], _, hodd, _, _, _, _ => by simp at hodd
  | [r], t, _, hlt, ht_last, _, _ => by
    simp only [augmentPathData]
    refine ⟨rfl, ?_, by simp, by simp, rfl, by simp [endpoints]⟩
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨hlt r List.mem_cons_self, by simpa using ht_last⟩
  | [_, _], _, hodd, _, _, _, _ => by simp at hodd
  | r₀ :: r₁ :: r₂ :: rest, t, hodd, hlt, ht_last, hinner, houter => by
    have hlt' : ∀ k ∈ r₂ :: rest, k < st.entries.length :=
      fun k hk => hlt k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))
    have ht_last' : t ∈ (st.entries[(r₂ :: rest)[(r₂ :: rest).length - 1]'(by simp)]'(
        hlt' _ (List.getElem_mem (by simp)))).blossom.verts := by
      have hlen_eq : (r₀ :: r₁ :: r₂ :: rest).length - 1 = ((r₂ :: rest).length - 1) + 2 := by
        simp
      simpa only [hlen_eq, List.getElem_cons_succ] using ht_last
    obtain ⟨hih_fst, hih_mem, hih_old, hih_new, hih_ep_old, hih_ep_new⟩ :=
      augmentPathData_spec hp (r₂ :: rest) t (by simp at hodd ⊢; omega) hlt' ht_last'
        (fun j hj => by
          simpa [show 2 * (j + 1) = 2 * j + 2 by omega,
            show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega] using
            hinner (j + 1) (by simp at hj ⊢; omega))
        (fun j hj => by
          simpa [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
            show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega] using
            houter (j + 1) (by simp at hj ⊢; omega))
    obtain ⟨⟨a, b⟩, hpar1, ha0, hb1, htab⟩ := hinner 0 (by simp)
    obtain ⟨hpar2, hpm12⟩ := houter 0 (by simp)
    have hr0_lt : r₀ < st.entries.length := hlt r₀ List.mem_cons_self
    have hr1_lt : r₁ < st.entries.length := hlt r₁ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hr2_lt : r₂ < st.entries.length :=
      hlt r₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero,
      List.getElem_cons_succ] at hpar1 ha0 hb1 htab hpar2 hpm12
    have hbind1 : (st.entries[r₁]?.bind ForestEntry.parentEdge).getD (t, t) = (a, b) := by
      simp [List.getElem?_eq_getElem hr1_lt, hpar1]
    have hbind2 : (st.entries[r₂]?.bind ForestEntry.parentEdge).getD (t, t) =
        (st.entries[r₁].blossom.base, st.entries[r₂].blossom.base) := by
      simp [List.getElem?_eq_getElem hr2_lt, hpar2]
    simp only [augmentPathData, hbind1, hbind2]
    refine ⟨by simp [hih_fst], ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hrest
      · exact ⟨hr0_lt, ha0⟩
      · exact ⟨hr1_lt, hb1⟩
      · exact hih_mem q hrest
    · intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact hpm12
      · exact hih_old e hrest
    · intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact htab
      · exact hih_new e hrest
    · simp only [endpoints, List.tail_cons, List.pmap]
      exact congrArg (st.entries[r₁].blossom.base :: st.entries[r₂].blossom.base :: ·) hih_ep_old
    · simp only [endpoints, List.map_cons]
      have hswap : (t :: a :: b :: endpoints (augmentPathData st.entries t (r₂ :: rest)).newMs).Perm
          (a :: b :: t :: endpoints (augmentPathData st.entries t (r₂ :: rest)).newMs) :=
        (List.Perm.swap a t _).trans (List.Perm.cons a (List.Perm.swap b t _))
      exact hswap.trans ((hih_ep_new.cons b).cons a)

/-- Shared structural invariants of the two disjoint augmenting root paths and the updated matching,
used by both `exposedCount_augmentStep` and `valid_augmentStep`. -/
private structure AugmentSetup {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (i₁ i₂ : ℕ) (u v : Fin n) where
  hs₁ : st.RootPathSpec δ hv (rootPath st.entries i₁)
  hs₂ : st.RootPathSpec δ hv (rootPath st.entries i₂)
  hdisj : ∀ k ∈ rootPath st.entries i₁, k ∉ rootPath st.entries i₂
  hrr_fst :
    ((augmentPathData st.entries u (rootPath st.entries i₁)).reroots ++
      (augmentPathData st.entries v (rootPath st.entries i₂)).reroots).map Prod.fst =
      rootPath st.entries i₁ ++ rootPath st.entries i₂
  hrr_nd :
    (((augmentPathData st.entries u (rootPath st.entries i₁)).reroots ++
      (augmentPathData st.entries v (rootPath st.entries i₂)).reroots).map Prod.fst).Nodup
  hrr_mem : ∀ q ∈ (augmentPathData st.entries u (rootPath st.entries i₁)).reroots ++
      (augmentPathData st.entries v (rootPath st.entries i₂)).reroots,
    ∃ hk : q.1 < st.entries.length, q.2 ∈ st.entries[q.1].blossom.verts
  hnew1_tight : ∀ e ∈ (augmentPathData st.entries u (rootPath st.entries i₁)).newMs,
    (st.toDualState.toOddSetDual hv.isPart).edgeDual e = 2 * (δ e.1 e.2 : ℤ)
  hnew2_tight : ∀ e ∈ (augmentPathData st.entries v (rootPath st.entries i₂)).newMs,
    (st.toDualState.toOddSetDual hv.isPart).edgeDual e = 2 * (δ e.1 e.2 : ℤ)
  hold1_ep :
    endpoints (augmentPathData st.entries u (rootPath st.entries i₁)).oldMs =
      (rootPath st.entries i₁).tail.pmap (fun k hk => (st.entries[k]'hk).blossom.base)
        (fun k hk => hs₁.lt_len k (List.mem_of_mem_tail hk))
  hold2_ep :
    endpoints (augmentPathData st.entries v (rootPath st.entries i₂)).oldMs =
      (rootPath st.entries i₂).tail.pmap (fun k hk => (st.entries[k]'hk).blossom.base)
        (fun k hk => hs₂.lt_len k (List.mem_of_mem_tail hk))
  hep_rem :
    (endpoints ((augmentPathData st.entries u (rootPath st.entries i₁)).oldMs ++
        (augmentPathData st.entries v (rootPath st.entries i₂)).oldMs) ++
      endpoints (removeMatchingEdges st.extMatch
        ((augmentPathData st.entries u (rootPath st.entries i₁)).oldMs ++
          (augmentPathData st.entries v (rootPath st.entries i₂)).oldMs))).Perm
      (endpoints st.extMatch)
  hnew_ep_perm :
    (endpoints ((u, v) ::
      ((augmentPathData st.entries u (rootPath st.entries i₁)).newMs ++
        (augmentPathData st.entries v (rootPath st.entries i₂)).newMs))).Perm
      (((augmentPathData st.entries u (rootPath st.entries i₁)).reroots ++
        (augmentPathData st.entries v (rootPath st.entries i₂)).reroots).map Prod.snd)

private theorem augment_setup {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {i₁ i₂ : ℕ} (hi₁ : i₁ < st.entries.length) (hi₂ : i₂ < st.entries.length)
    (ho₁ : st.entries[i₁].label = .outer) (ho₂ : st.entries[i₂].label = .outer)
    (hdiff : (rootPath st.entries i₁).head? ≠ (rootPath st.entries i₂).head?)
    {u v : Fin n} (hu : u ∈ st.entries[i₁].blossom.verts)
    (hv_m : v ∈ st.entries[i₂].blossom.verts) :
    Nonempty (AugmentSetup hv i₁ i₂ u v) := by
  obtain ⟨hs₁, hlast₁, hlen₁⟩ := rootPath_outer_spec hv hi₁ ho₁
  obtain ⟨hs₂, hlast₂, hlen₂⟩ := rootPath_outer_spec hv hi₂ ho₂
  set p₁ := rootPath st.entries i₁
  set p₂ := rootPath st.entries i₂
  have hdisj := rootPath_disjoint_of_ne_head hdiff
  have hlast_eq : ∀ {p : List ℕ} {i : ℕ} (hne : p ≠ []), p.getLast? = some i →
      p[p.length - 1]'(List.length_pos_of_ne_nil hne |> fun h => by omega) = i := fun hne h => by
    have hg := List.getLast?_eq_some_getLast hne
    rw [h] at hg
    simpa [List.getLast_eq_getElem] using (Option.some.inj hg).symm
  obtain ⟨hrr1_fst, hrr1_mem, hold1_pm, hnew1_tight, hold1_ep, hnew1_ep⟩ :=
    augmentPathData_spec hv.isPart p₁ u hlen₁ hs₁.lt_len
      (by simpa only [hlast_eq hs₁.nonempty hlast₁] using hu)
      (fun j hj => hs₁.inner_step (2 * j) hj (by omega))
      (fun j hj => hs₁.outer_step (2 * j + 1) hj (by omega))
  obtain ⟨hrr2_fst, hrr2_mem, hold2_pm, hnew2_tight, hold2_ep, hnew2_ep⟩ :=
    augmentPathData_spec hv.isPart p₂ v hlen₂ hs₂.lt_len
      (by simpa only [hlast_eq hs₂.nonempty hlast₂] using hv_m)
      (fun j hj => hs₂.inner_step (2 * j) hj (by omega))
      (fun j hj => hs₂.outer_step (2 * j + 1) hj (by omega))
  have hp_nd : (p₁ ++ p₂).Nodup := by
    rw [List.nodup_append]
    exact ⟨hs₁.increasing.imp fun h => Nat.ne_of_lt h,
      hs₂.increasing.imp fun h => Nat.ne_of_lt h,
      fun a ha b hb heq => hdisj ha (heq ▸ hb)⟩
  have hrr_fst : ((augmentPathData st.entries u p₁).reroots ++
      (augmentPathData st.entries v p₂).reroots).map Prod.fst = p₁ ++ p₂ := by
    simp [hrr1_fst, hrr2_fst]
  have htail_lt : ∀ k ∈ p₁.tail ++ p₂.tail, k < st.entries.length := fun k hk =>
    (List.mem_append.mp hk).elim (fun h => hs₁.lt_len k (List.mem_of_mem_tail h))
      (fun h => hs₂.lt_len k (List.mem_of_mem_tail h))
  have hold_nd : (endpoints ((augmentPathData st.entries u p₁).oldMs ++
      (augmentPathData st.entries v p₂).oldMs)).Nodup := by
    rw [endpoints_append, hold1_ep, hold2_ep,
      ← List.pmap_append (p := fun k => k < st.entries.length)
        (f := fun k hk => (st.entries[k]'hk).blossom.base) (h := htail_lt)]
    exact (hp_nd.sublist ((List.tail_sublist p₁).append (List.tail_sublist p₂))).pmap
      fun a ha b hb hbase => hv.unique_entry_idx ha hb (Blossom.base_mem_verts _)
        (hbase ▸ Blossom.base_mem_verts _)
  have hold_pm : ∀ e ∈ (augmentPathData st.entries u p₁).oldMs ++
      (augmentPathData st.entries v p₂).oldMs, PairMatched st.extMatch e.1 e.2 := fun e he =>
    (List.mem_append.mp he).elim (hold1_pm e) (hold2_pm e)
  have hnew_ep_perm : (endpoints ((u, v) :: ((augmentPathData st.entries u p₁).newMs ++
      (augmentPathData st.entries v p₂).newMs))).Perm
      (((augmentPathData st.entries u p₁).reroots ++
        (augmentPathData st.entries v p₂).reroots).map Prod.snd) := by
    simp only [endpoints, endpoints_append, List.map_append]
    have h1 : (u :: v :: (endpoints (augmentPathData st.entries u p₁).newMs ++
        endpoints (augmentPathData st.entries v p₂).newMs)).Perm
        ((u :: endpoints (augmentPathData st.entries u p₁).newMs) ++
          (v :: endpoints (augmentPathData st.entries v p₂).newMs)) := by
      have s := List.Perm.cons u (List.perm_middle
        (l₁ := endpoints (augmentPathData st.entries u p₁).newMs)
        (l₂ := endpoints (augmentPathData st.entries v p₂).newMs) (a := v)).symm
      simpa only [List.cons_append] using s
    exact h1.trans (hnew1_ep.append hnew2_ep)
  exact ⟨⟨hs₁, hs₂, fun _ h => hdisj h, hrr_fst, hrr_fst ▸ hp_nd,
    fun q hq => (List.mem_append.mp hq).elim (hrr1_mem q) (hrr2_mem q),
    hnew1_tight, hnew2_tight, hold1_ep, hold2_ep,
    endpoints_removeMatchingEdges_perm hold_nd hold_pm, hnew_ep_perm⟩⟩

private def augmentBlossomOf (reroots : List (ℕ × Fin n)) (p : ForestEntry n × ℕ) : Blossom n :=
  match reroots.find? fun q => q.1 == p.2 with
  | some (_, target) => p.1.blossom.reroot target
  | none => p.1.blossom

private def augmentPreState (st : PhaseState n) (i₁ i₂ : ℕ) (u v : Fin n) : PhaseState n :=
  let d₁ := augmentPathData st.entries u (rootPath st.entries i₁)
  let d₂ := augmentPathData st.entries v (rootPath st.entries i₂)
  let reroots := d₁.reroots ++ d₂.reroots
  let extMatch' := (u, v) :: (d₁.newMs ++ d₂.newMs) ++
    removeMatchingEdges st.extMatch (d₁.oldMs ++ d₂.oldMs)
  { vertexPot := st.vertexPot
    entries := st.entries.zipIdx.map fun p => ⟨augmentBlossomOf reroots p, .outer, none⟩
    extMatch := extMatch' }

/-- Shared base-membership characterization for blossoms inside and outside the augmenting paths,
used by both `augment_extMatch_spec` and `valid_augmentStep`. -/
private theorem augment_base_mem_cases {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} {i₁ i₂ : ℕ} {u v : Fin n} (has : AugmentSetup hv i₁ i₂ u v) :
    let p₁ := rootPath st.entries i₁
    let p₂ := rootPath st.entries i₂
    let d₁ := augmentPathData st.entries u p₁
    let d₂ := augmentPathData st.entries v p₂
    let reroots := d₁.reroots ++ d₂.reroots
    let extMatch' := (u, v) :: (d₁.newMs ++ d₂.newMs) ++
      removeMatchingEdges st.extMatch (d₁.oldMs ++ d₂.oldMs)
    (∀ (k : ℕ) (hk : k < st.entries.length) (targ : Fin n), (k, targ) ∈ reroots →
      (augmentBlossomOf reroots (st.entries[k], k)).base = targ) ∧
    (∀ (k : ℕ) (hk : k < st.entries.length), k ∈ p₁ ++ p₂ →
      (augmentBlossomOf reroots (st.entries[k], k)).base ∈ endpoints extMatch') ∧
    (∀ (k : ℕ) (hk : k < st.entries.length), k ∉ p₁ ++ p₂ →
      augmentBlossomOf reroots (st.entries[k], k) = st.entries[k].blossom ∧
      ((augmentBlossomOf reroots (st.entries[k], k)).base ∈ endpoints extMatch' ↔
        st.entries[k].blossom.base ∈ endpoints st.extMatch)) ∧
    (∀ (k : ℕ) (hk : k < st.entries.length),
      st.entries[k].blossom.base ∈ endpoints st.extMatch →
      st.entries[k].blossom.base ∉ endpoints (d₁.oldMs ++ d₂.oldMs) →
      k ∉ p₁ ++ p₂) := by
  intro p₁ p₂ d₁ d₂ reroots extMatch'
  have hbase_eq : ∀ (k : ℕ) (hk : k < st.entries.length) (targ : Fin n), (k, targ) ∈ reroots →
      (augmentBlossomOf reroots (st.entries[k], k)).base = targ := by
    intro k hk targ hqt
    obtain ⟨y, hy, hfind, hfy⟩ :=
      List.find?_of_mem_map (f := Prod.fst) (List.mem_map_of_mem hqt)
    have hy_eq : y = (k, targ) := List.inj_on_of_nodup_map has.hrr_nd hy hqt hfy
    simp only [augmentBlossomOf, hy_eq ▸ hfind]
    exact Blossom.base_reroot (has.hrr_mem (k, targ) hqt).2
  refine ⟨hbase_eq, fun k hk hmem => ?_, fun k hk hnot => ?_, fun k hk horig hnot_old hk_in => ?_⟩
  · obtain ⟨⟨k', targ⟩, hqt, hk_eq⟩ := List.mem_map.mp (has.hrr_fst.symm ▸ hmem)
    dsimp only at hk_eq
    subst k'
    rw [hbase_eq k hk targ hqt, endpoints_append]
    exact List.mem_append_left _ (has.hnew_ep_perm.symm.subset (List.mem_map_of_mem hqt))
  · have hfind : reroots.find? (fun q => q.1 == k) = none :=
      List.find?_eq_none.mpr fun q hq => by
        simp only [beq_iff_eq]
        exact fun h => hnot (has.hrr_fst ▸ h ▸ List.mem_map_of_mem hq)
    have hb_eq : augmentBlossomOf reroots (st.entries[k], k) = st.entries[k].blossom := by
      simp [augmentBlossomOf, hfind]
    refine ⟨hb_eq, ?_⟩
    rw [hb_eq, endpoints_append, List.mem_append]
    have hnot_new : st.entries[k].blossom.base ∉ endpoints ((u, v) :: (d₁.newMs ++ d₂.newMs)) := by
      intro hm
      obtain ⟨⟨k', targ⟩, hqt, htarg_eq⟩ := List.mem_map.mp (has.hnew_ep_perm.subset hm)
      dsimp only at htarg_eq
      obtain ⟨hk'_lt, htarg_v⟩ := has.hrr_mem (k', targ) hqt
      have hk_eq := hv.unique_entry_idx hk hk'_lt (Blossom.base_mem_verts _) (htarg_eq ▸ htarg_v)
      exact hnot (has.hrr_fst ▸ hk_eq ▸ List.mem_map_of_mem hqt)
    have hnot_old : st.entries[k].blossom.base ∉ endpoints (d₁.oldMs ++ d₂.oldMs) := by
      intro hm
      have htail_lt : ∀ k' ∈ p₁.tail ++ p₂.tail, k' < st.entries.length := fun k' hk' =>
        (List.mem_append.mp hk').elim (fun h => has.hs₁.lt_len k' (List.mem_of_mem_tail h))
          (fun h => has.hs₂.lt_len k' (List.mem_of_mem_tail h))
      rw [endpoints_append, has.hold1_ep, has.hold2_ep,
        ← List.pmap_append (p := fun k' => k' < st.entries.length)
          (f := fun k' hk' => (st.entries[k']'hk').blossom.base) (h := htail_lt)] at hm
      obtain ⟨k', hk', hbase_k'⟩ := List.mem_pmap.mp hm
      have hk_eq := hv.unique_entry_idx hk (htail_lt k' hk') (Blossom.base_mem_verts _)
        (hbase_k' ▸ Blossom.base_mem_verts _)
      exact hnot (hk_eq ▸ (List.mem_append.mp hk').elim
        (fun h => List.mem_append_left _ (List.mem_of_mem_tail h))
        (fun h => List.mem_append_right _ (List.mem_of_mem_tail h)))
    exact ⟨fun h => h.elim (absurd · hnot_new)
        (fun h2 => has.hep_rem.subset (List.mem_append_right _ h2)),
      fun hm => Or.inr ((List.mem_append.mp (has.hep_rem.symm.subset hm)).resolve_left hnot_old)⟩
  · have hstep : ∀ {p : List ℕ} (hs : st.RootPathSpec δ hv p), k ∈ p →
        (st.entries[k].blossom.base ∈ p.tail.pmap (fun k' hk' => (st.entries[k']'hk').blossom.base)
          (fun k' hk' => hs.lt_len k' (List.mem_of_mem_tail hk'))) := by
      intro p hs hkp
      rcases List.exists_cons_of_ne_nil hs.nonempty with ⟨r, tl, hp_eq⟩
      rw [hp_eq, List.mem_cons] at hkp
      rcases hkp with rfl | htl
      · exact absurd horig (hv.outerRootSpec st.entries[k] (List.getElem_mem hk)
          (by simpa [hp_eq] using hs.label_even 0 (by rw [hp_eq]; simp) rfl)
          (by simpa [hp_eq] using hs.root_none (by rw [hp_eq]; simp)))
      · exact List.mem_pmap.mpr ⟨k, by rw [hp_eq, List.tail_cons]; exact htl, rfl⟩
    exact hnot_old (by
      rw [endpoints_append, has.hold1_ep, has.hold2_ep]
      exact (List.mem_append.mp hk_in).elim (fun h => List.mem_append_left _ (hstep has.hs₁ h))
        (fun h => List.mem_append_right _ (hstep has.hs₂ h)))

/-- Shared external-matching invariants for the pre-reset augmented state `augmentPreState`, used
by both `exposedCount_augmentStep` and `valid_augmentStep`. -/
private theorem augment_extMatch_spec {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} {i₁ i₂ : ℕ} {u v : Fin n} (has : AugmentSetup hv i₁ i₂ u v) :
    let pre := augmentPreState st i₁ i₂ u v
    (pre.entries.map fun fe => fe.blossom.base).Nodup ∧
    (endpoints pre.extMatch).Nodup ∧
    (∀ x ∈ endpoints pre.extMatch, ∃ fe ∈ pre.entries, fe.blossom.base = x) ∧
    (endpoints pre.extMatch).length = (endpoints st.extMatch).length + 2 := by
  obtain ⟨hbase_eq, _, hbase_out, hnot_paths⟩ := augment_base_mem_cases has
  set pre := augmentPreState st i₁ i₂ u v
  set p₁ := rootPath st.entries i₁
  set p₂ := rootPath st.entries i₂
  set d₁ := augmentPathData st.entries u p₁
  set d₂ := augmentPathData st.entries v p₂
  set reroots := d₁.reroots ++ d₂.reroots
  set rem := removeMatchingEdges st.extMatch (d₁.oldMs ++ d₂.oldMs)
  have hverts_bOf : ∀ (k : ℕ) (hk : k < st.entries.length),
      (augmentBlossomOf reroots (st.entries[k], k)).verts = st.entries[k].blossom.verts := by
    intro k hk
    unfold augmentBlossomOf
    cases reroots.find? fun q => q.1 == k with
    | none => rfl
    | some q => exact Blossom.verts_reroot _ _
  have hnd_bases : (pre.entries.map fun fe => fe.blossom.base).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    simp only [pre, augmentPreState, List.length_map, List.length_zipIdx] at ha hb
    simp only [pre, augmentPreState, List.getElem_map, List.getElem_zipIdx, Nat.zero_add] at heq
    have ha_v : (augmentBlossomOf reroots (st.entries[a], a)).base ∈ st.entries[a].blossom.verts :=
      hverts_bOf a ha ▸ Blossom.base_mem_verts _
    have hb_v : (augmentBlossomOf reroots (st.entries[b], b)).base ∈ st.entries[b].blossom.verts :=
      hverts_bOf b hb ▸ Blossom.base_mem_verts _
    exact Fin.ext (hv.unique_entry_idx ha hb ha_v (heq ▸ hb_v))
  have hnd_app := has.hep_rem.nodup_iff.mpr hv.extNodup
  have hnot_rem : ∀ x ∈ endpoints rem, ∃ (k : ℕ) (hk : k < st.entries.length),
      st.entries[k].blossom.base = x ∧ k ∉ p₁ ++ p₂ := by
    intro x hx
    have hx_orig := has.hep_rem.subset (List.mem_append_right _ hx)
    obtain ⟨fe, hfe_m, hfe_b⟩ := hv.extBases x hx_orig
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hfe_m
    exact ⟨k, hk, hfe_b, hnot_paths k hk (hfe_b ▸ hx_orig)
      (hfe_b ▸ fun h => (List.nodup_append.mp hnd_app).2.2 x h x hx rfl)⟩
  have hnd_new : (endpoints ((u, v) :: (d₁.newMs ++ d₂.newMs))).Nodup := by
    rw [has.hnew_ep_perm.nodup_iff, List.nodup_map_iff_inj_on has.hrr_nd.of_map]
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨h1_lt, h1_v⟩ := has.hrr_mem q₁ hq₁
    obtain ⟨h2_lt, h2_v⟩ := has.hrr_mem q₂ hq₂
    exact List.inj_on_of_nodup_map has.hrr_nd hq₁ hq₂
      (hv.unique_entry_idx h1_lt h2_lt h1_v (heq ▸ h2_v))
  have hnd_ext' : (endpoints pre.extMatch).Nodup := by
    change (endpoints ((u, v) :: (d₁.newMs ++ d₂.newMs) ++ rem)).Nodup
    rw [endpoints_append, List.nodup_append]
    refine ⟨hnd_new, (List.nodup_append.mp hnd_app).2.1, fun x hx₁ y hy₂ heq => ?_⟩
    subst heq
    obtain ⟨⟨k, targ⟩, hqt, rfl⟩ := List.mem_map.mp (has.hnew_ep_perm.subset hx₁)
    obtain ⟨hk_lt, htarg_v⟩ := has.hrr_mem (k, targ) hqt
    obtain ⟨k', hk', hbase', hk'_not⟩ := hnot_rem targ hy₂
    have hk_eq := hv.unique_entry_idx hk_lt hk' htarg_v (hbase' ▸ Blossom.base_mem_verts _)
    exact hk'_not (hk_eq ▸ has.hrr_fst ▸ List.mem_map_of_mem hqt)
  have hbases_ext' : ∀ x ∈ endpoints pre.extMatch, ∃ fe ∈ pre.entries, fe.blossom.base = x := by
    intro x hx
    change x ∈ endpoints ((u, v) :: (d₁.newMs ++ d₂.newMs) ++ rem) at hx
    rw [endpoints_append, List.mem_append] at hx
    rcases hx with hx_new | hx_rem
    · obtain ⟨⟨k, targ⟩, hqt, rfl⟩ := List.mem_map.mp (has.hnew_ep_perm.subset hx_new)
      obtain ⟨hk_lt, _⟩ := has.hrr_mem (k, targ) hqt
      refine ⟨pre.entries[k]'(by simp [pre, augmentPreState, hk_lt]), List.getElem_mem _, ?_⟩
      simpa [pre, augmentPreState, List.getElem_zipIdx] using hbase_eq k hk_lt targ hqt
    · obtain ⟨k, hk_lt, hbase_k, hk_not⟩ := hnot_rem x hx_rem
      refine ⟨pre.entries[k]'(by simp [pre, augmentPreState, hk_lt]), List.getElem_mem _, ?_⟩
      simp only [pre, augmentPreState, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      rw [(hbase_out k hk_lt hk_not).1, hbase_k]
  have hlen_ext' : (endpoints pre.extMatch).length = (endpoints st.extMatch).length + 2 := by
    have h1 := has.hnew_ep_perm.length_eq
    have h2 := congrArg List.length has.hrr_fst
    have h3 := has.hep_rem.length_eq
    have h4 := congrArg List.length has.hold1_ep
    have h5 := congrArg List.length has.hold2_ep
    have hp1_pos : 0 < (rootPath st.entries i₁).length :=
      List.length_pos_of_ne_nil has.hs₁.nonempty
    have hp2_pos : 0 < (rootPath st.entries i₂).length :=
      List.length_pos_of_ne_nil has.hs₂.nonempty
    simp only [pre, augmentPreState, endpoints_append, List.length_append, List.length_map,
      List.length_pmap, List.length_tail] at h1 h2 h3 h4 h5 ⊢
    omega
  exact ⟨hnd_bases, hnd_ext', hbases_ext', hlen_ext'⟩

/-- Augmenting along an edge `(u, v)` between two `outer` entries with distinct roots reduces
`exposedCount` by `2`. -/
theorem exposedCount_augmentStep {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < st.entries.length) (hi₂ : i₂ < st.entries.length)
    (ho₁ : st.entries[i₁].label = .outer) (ho₂ : st.entries[i₂].label = .outer)
    (hdiff : (rootPath st.entries i₁).head? ≠ (rootPath st.entries i₂).head?)
    {u v : Fin n} (hu : u ∈ st.entries[i₁].blossom.verts)
    (hv_m : v ∈ st.entries[i₂].blossom.verts) :
    (st.augmentStep i₁ i₂ u v).exposedCount + 2 = st.exposedCount := by
  obtain ⟨has⟩ := augment_setup hv hi₁ hi₂ ho₁ ho₂ hdiff hu hv_m
  obtain ⟨hnd_bases_pre, hnd_ext', hbases_ext', hlen_ext'⟩ := augment_extMatch_spec has
  have hnd_bases_st : (st.entries.map fun fe => fe.blossom.base).Nodup := by
    rw [List.nodup_map_iff_inj_on hv.nodup_entries]
    exact fun a ha b hb hab => (hv.base_eq_iff ha hb).mp hab
  have h1 := exposedCount_add_length_endpoints st hnd_bases_st hv.extNodup hv.extBases
  have h2 := exposedCount_add_length_endpoints (augmentPreState st i₁ i₂ u v)
    hnd_bases_pre hnd_ext' hbases_ext'
  have hlen_entries : (augmentPreState st i₁ i₂ u v).entries.length = st.entries.length := by
    simp [augmentPreState]
  change (startPhase (augmentPreState st i₁ i₂ u v)).exposedCount + 2 = st.exposedCount
  rw [exposedCount_startPhase]
  omega

/-- Augmenting along a tight edge between two `outer` entries with distinct roots preserves
`PhaseState.Valid δ`. -/
theorem valid_augmentStep {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hsym : ∀ a b, δ a b = δ b a)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < st.entries.length) (hi₂ : i₂ < st.entries.length)
    (ho₁ : st.entries[i₁].label = .outer) (ho₂ : st.entries[i₂].label = .outer)
    (hdiff : (rootPath st.entries i₁).head? ≠ (rootPath st.entries i₂).head?)
    {u v : Fin n} (hu : u ∈ st.entries[i₁].blossom.verts) (hv_m : v ∈ st.entries[i₂].blossom.verts)
    (htight_uv : (st.toDualState.toOddSetDual hv.isPart).edgeDual (u, v) = 2 * (δ u v : ℤ)) :
    (st.augmentStep i₁ i₂ u v).Valid δ := by
  obtain ⟨has⟩ := augment_setup hv hi₁ hi₂ ho₁ ho₂ hdiff hu hv_m
  obtain ⟨_, hbase_in, hbase_out, _⟩ := augment_base_mem_cases has
  obtain ⟨_, hnd_ext', hbases_ext', _⟩ := augment_extMatch_spec has
  set pre := augmentPreState st i₁ i₂ u v
  set reroots := (augmentPathData st.entries u (rootPath st.entries i₁)).reroots ++
    (augmentPathData st.entries v (rootPath st.entries i₂)).reroots
  set bOf := augmentBlossomOf reroots
  change (startPhase pre).Valid δ
  have hbOf_spec : ∀ (k : ℕ) (hk : k < st.entries.length),
      (bOf (st.entries[k], k)).verts = st.entries[k].blossom.verts ∧
      (bOf (st.entries[k], k)).StructValid ∧
      (bOf (st.entries[k], k)).oddSetEntries.Perm st.entries[k].blossom.oddSetEntries ∧
      (∀ e ∈ (bOf (st.entries[k], k)).allEdges,
        (st.toDualState.toOddSetDual hv.isPart).edgeDual e = 2 * (δ e.1 e.2 : ℤ)) := by
    intro k hk
    have hvalid_k := hv.entry_structValid (List.getElem_mem hk)
    have htight_k := hv.blossomTight st.entries[k] (List.getElem_mem hk)
    cases hfind : reroots.find? fun q => q.1 == k with
    | none =>
      simp only [bOf, augmentBlossomOf, hfind]
      exact ⟨trivial, hvalid_k, .refl _, htight_k⟩
    | some q =>
      simp only [bOf, augmentBlossomOf, hfind]
      exact ⟨Blossom.verts_reroot _ _, Blossom.structValid_reroot hvalid_k _,
        Blossom.oddSetEntries_reroot_perm _ _,
        Blossom.allEdges_reroot_symm _ _
          (fun _ _ hab => by rwa [OddSetDual.edgeDual_swap, hsym]) htight_k⟩
  have hlen_pre : pre.entries.length = st.entries.length := by simp [pre, augmentPreState]
  have hget_pre : ∀ (k : ℕ) (hk : k < st.entries.length),
      (pre.entries[k]'(by omega)).blossom = bOf (st.entries[k], k) := fun k hk => by
    simp [pre, augmentPreState, bOf, reroots, List.getElem_zipIdx]
  have hp' : pre.toDualState.IsPartition :=
    isPartition_of_verts_eq hv.isPart hlen_pre
      (fun k hk => (hget_pre k (by omega)).symm ▸ (hbOf_spec k (by omega)).2.1)
      (fun k hk => (hget_pre k hk).symm ▸ (hbOf_spec k hk).1)
  have hodd_entries_perm :
      ((pre.entries.map ForestEntry.blossom).flatMap Blossom.oddSetEntries).Perm
        ((st.entries.map ForestEntry.blossom).flatMap Blossom.oddSetEntries) := by
    have hmap_old : st.entries.map ForestEntry.blossom =
        st.entries.zipIdx.map fun p => p.1.blossom := by
      conv_lhs => rw [← List.zipIdx_map_fst 0 st.entries]
      rw [List.map_map]
      rfl
    simp only [pre, augmentPreState, List.map_map, Function.comp_def]
    rw [hmap_old, List.flatMap_map, List.flatMap_map]
    refine List.Perm.flatMap_left st.entries.zipIdx fun ⟨fe, k⟩ hp => ?_
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp
      (by simpa using (List.mem_zipIdx_iff_getElem? (l := st.entries)).mp hp)
    exact (hbOf_spec k hk).2.2.1
  have hodd_perm :=
    oddSets_filter_pos_perm_of_entries_perm hp' hv.isPart (hodd_entries_perm.filter _)
  let d₁ := pre.toDualState.toOddSetDual hp'
  let d₂ := st.toDualState.toOddSetDual hv.isPart
  have hedge_eq := OddSetDual.edgeDual_eq_of_filter_pos_perm (d₁ := d₁) (d₂ := d₂) rfl hodd_perm
  have heff_eq := OddSetDual.effPot_eq_of_filter_pos_perm (d₁ := d₁) (d₂ := d₂) rfl hodd_perm
  have hexp_orig : ∀ fe ∈ pre.entries, fe.blossom.base ∉ endpoints pre.extMatch →
      ∃ fe₀ ∈ st.entries, fe.blossom = fe₀.blossom ∧ fe₀.blossom.base ∉ endpoints st.extMatch := by
    intro fe hfe hnot_ep_e
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hfe
    have hk_lt : k < st.entries.length := by omega
    have hnot_ep : (bOf (st.entries[k], k)).base ∉ endpoints pre.extMatch := by
      simpa only [hget_pre k hk_lt] using hnot_ep_e
    obtain ⟨hb_eq, hiff⟩ := hbase_out k hk_lt fun hmem => hnot_ep (hbase_in k hk_lt hmem)
    exact ⟨st.entries[k], List.getElem_mem hk_lt, (hget_pre k hk_lt).trans hb_eq,
      fun hm => hnot_ep (hiff.mpr hm)⟩
  refine valid_startPhase_of_pre hp'
    ((OddSetDual.isFeasible_iff_of_filter_pos_perm (d₁ := d₁) (d₂ := d₂) rfl hodd_perm _).mpr
      hv.feasible)
    hnd_ext' hbases_ext' ?_ ?_ ?_ ?_ ?_
  · intro e he
    rw [hedge_eq]
    simp only [pre, augmentPreState, List.cons_append, List.mem_cons, List.mem_append] at he
    rcases he with rfl | (h1 | h2) | hrem
    · exact htight_uv
    · exact has.hnew1_tight e h1
    · exact has.hnew2_tight e h2
    · exact hv.extTight e ((removeMatchingEdges_sublist _ _).subset hrem)
  · intro fe hfe e he
    rw [hedge_eq]
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hfe
    rw [hget_pre k (by omega)] at he
    exact (hbOf_spec k (by omega)).2.2.2 e he
  · obtain ⟨p, hpar_p⟩ := hv.parity
    refine ⟨p, fun fe hfe hexp x hx => ?_⟩
    obtain ⟨fe₀, hfe₀, hbeq, hnot_orig⟩ := hexp_orig fe hfe hexp
    rw [heff_eq]
    exact hpar_p fe₀ hfe₀ (by simp [((hv.exposed_iff hfe₀).mp hnot_orig).1]) x (hbeq ▸ hx)
  · have hexp : pre.exposedCount + 2 = st.exposedCount := by
      rw [← exposedCount_startPhase pre]
      exact exposedCount_augmentStep hv hi₁ hi₂ ho₁ ho₂ hdiff hu hv_m
    obtain ⟨m, hm⟩ := hv.evenExposed
    exact ⟨m - 1, by omega⟩
  · intro fe hfe hexp
    obtain ⟨fe₀, hfe₀, hbeq, hnot_orig⟩ := hexp_orig fe hfe hexp
    rw [heff_eq, hbeq]
    exact hv.exposedNonneg fe₀ hfe₀ hnot_orig

/-! ### Non-vacuity witness -/

/-- Witness on `Fin 4`: augmenting along the tight edge `(2, 3)` between two `outer` entries in
distinct alternating trees preserves `Valid` and reduces `exposedCount` from `2` to `0`. -/
private example :
    let st : PhaseState 4 :=
      { vertexPot := fun _ => 0
        entries :=
          [⟨Blossom.leaf 0, .outer, none⟩,
           ⟨Blossom.leaf 1, .inner, some (0, 1)⟩,
           ⟨Blossom.leaf 2, .outer, some (1, 2)⟩,
           ⟨Blossom.leaf 3, .outer, none⟩]
        extMatch := [(1, 2)] }
    let δ : Fin 4 → Fin 4 → ℕ := fun _ _ => 0
    (st.augmentStep 2 3 2 3).Valid δ ∧
    (st.augmentStep 2 3 2 3).exposedCount + 2 = st.exposedCount := by
  intro st δ
  have hp : st.toDualState.IsPartition :=
    isPartition_of_map_blossom_perm (valid_initState 4 δ ⟨2, rfl⟩)
      (List.Perm.of_eq (rfl : st.entries.map ForestEntry.blossom =
        (initState 4).entries.map ForestEntry.blossom))
  have hodd_nil : (st.toDualState.toOddSetDual hp).oddSets = [] :=
    List.map_eq_nil_iff.mp (by rw [map_oddSets_verts_weight]; simp [st, Blossom.oddSetEntries_leaf])
  have hedge (e) : (st.toDualState.toOddSetDual hp).edgeDual e = 0 := by
    rw [OddSetDual.edgeDual, hodd_nil]
    simp [DualState.toOddSetDual, st, toDualState]
  have heff (x) : (st.toDualState.toOddSetDual hp).effPot x = 0 := by
    rw [OddSetDual.effPot, hodd_nil]
    simp [DualState.toOddSetDual, st, toDualState]
  have hv : st.Valid δ :=
    ⟨hp, fun _ _ => by simp [δ, hedge], by simp [st, endpoints],
      fun x hx => (by
        rcases by simpa [st, endpoints] using hx with rfl | rfl
        · exact ⟨⟨Blossom.leaf 1, .inner, some (0, 1)⟩, by simp [st], Blossom.base_leaf 1⟩
        · exact ⟨⟨Blossom.leaf 2, .outer, some (1, 2)⟩, by simp [st], Blossom.base_leaf 2⟩),
      fun _ _ => by simp [δ, hedge],
      fun fe hfe e he => (by
        rcases by simpa [st] using hfe with rfl | rfl | rfl | rfl <;>
          simp [Blossom.allEdges_leaf] at he),
      fun fe hfe hfr => (by
        rcases by simpa [st] using hfe with rfl | rfl | rfl | rfl <;> cases hfr),
      fun fe hfe ho hp0 => (by
        rcases by simpa [st] using hfe with rfl | rfl | rfl | rfl <;>
          simp_all [st, endpoints, Blossom.base_leaf]),
      fun i hi ho p hp_i => match i, hi, ho, hp_i with
        | 0, _, _, hp_i | 3, _, _, hp_i => nomatch hp_i
        | 1, _, ho, _ => nomatch ho
        | 2, _, _, hp_i => (by
            obtain rfl := Option.some.inj hp_i
            exact ⟨1, by omega, rfl, by simp [st, Blossom.base_leaf], Or.inl List.mem_cons_self⟩)
        | n + 4, hi, _, _ => (by simp [st] at hi),
      fun i hi hin => match i, hi, hin with
        | 0, _, hin | 2, _, hin | 3, _, hin => nomatch hin
        | 1, _, _ => ⟨⟨(0, 1), rfl, 0, by omega, rfl, by simp [st, Blossom.verts_leaf],
              by simp [st, Blossom.verts_leaf], by simp [δ, hedge]⟩,
            2, by simp [st], by omega, rfl, by simp [st, Blossom.base_leaf],
            by simp [st, Blossom.base_leaf, PairMatched]⟩
        | n + 4, hi, _ => (by simp [st] at hi),
      ⟨True, fun _ _ _ _ _ => by simp [heff]⟩,
      ⟨1, by simp [st, exposedCount, endpoints, Blossom.base_leaf]⟩,
      fun _ _ _ => by simp [heff]⟩
  have hr0 : rootPath st.entries 0 = [0] := rootPath_eq_singleton_of_none (by simp [st]) rfl
  have hr1 : rootPath st.entries 1 = [0, 1] := by
    simpa [hr0] using rootPath_eq_append_singleton_of_parent hv (i := 1) (j := 0)
      (by simp [st]) (by omega) rfl (by simp [st, Blossom.verts_leaf])
  have hr2 : rootPath st.entries 2 = [0, 1, 2] := by
    simpa [hr1] using rootPath_eq_append_singleton_of_parent hv (i := 2) (j := 1)
      (by simp [st]) (by omega) rfl (by simp [st, Blossom.verts_leaf])
  have hr3 : rootPath st.entries 3 = [3] := rootPath_eq_singleton_of_none (by simp [st]) rfl
  have hdiff : (rootPath st.entries 2).head? ≠ (rootPath st.entries 3).head? := by
    simp [hr2, hr3]
  exact ⟨valid_augmentStep hv (fun _ _ => rfl) (by simp [st]) (by simp [st]) rfl rfl hdiff
      (by simp [st, Blossom.verts_leaf]) (by simp [st, Blossom.verts_leaf]) (by simp [δ, hedge]),
    exposedCount_augmentStep hv (by simp [st]) (by simp [st]) rfl rfl hdiff
      (by simp [st, Blossom.verts_leaf]) (by simp [st, Blossom.verts_leaf])⟩

end PhaseState

end Cslib.Algorithms.Lean.Matching
