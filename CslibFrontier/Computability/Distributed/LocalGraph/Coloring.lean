/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import CslibFrontier.Computability.Distributed.LocalGraph.Coloring.Reduction
public import CslibFrontier.Computability.Distributed.OrientedCycle.ColeVishkin
public import Mathlib.Data.Multiset.Sort

/-!
# Deterministic `(Δ + 1)`-Coloring on Bounded-Degree Graphs in the `LOCAL` Model

Deterministic synchronous `LOCAL` vertex-coloring protocols on finite simple graphs
`G : SimpleGraph V` of maximum degree `G.maxDegree ≤ Δ` (steps towards `#7505`, after
[Cole and Vishkin][ColeVishkin1986], [Goldberg, Plotkin and Shannon][GoldbergPlotkinShannon1988],
[Kuhn and Wattenhofer][KuhnWattenhofer2006], [Wattenhofer][Wattenhofer2016] Chapter 1, and
[Hirvonen and Suomela][HirvonenSuomela2020] Chapter 4).

This module re-exports the one-round building blocks from
`CslibFrontier.Computability.Distributed.LocalGraph.Coloring.Reduction`
(`greedyColorReduction` and `kwCompressProtocol`) and formalizes:

* **Orientation-decomposed Cole–Vishkin `(Δ + 1)`-coloring (`deltaPlusOneColoring Δ C`):**
  from injective node identifiers below `C`, Round `0` collects and sorts each node's `≤ Δ`
  neighbor identifiers to decompose incident constraints into `Δ` functional out-edge slots;
  the next `Nat.logStar C` rounds run `Cslib.Distributed.OrientedCycle.cvColor` in parallel across
  all `Δ` slots to obtain `Δ` proper `6`-colorings; and `Δ` merging phases of `5 (Δ + 1)` greedy
  reduction rounds fold the slot colorings into a single proper `Fin (Δ + 1)`-coloring within
  `deltaPlusOneRounds Δ C = 1 + Nat.logStar C + 5 * Δ * (Δ + 1)` rounds (`O(log* C + Δ²)`, hence
  `O(Δ log* C + Δ²)`), stabilizing for all later rounds (`deltaPlusOneColoring_isProperColoring`).
  Polynomial cover-free set-system reduction (`O(log* C + Δ log Δ)`) is formalized in
  `CslibFrontier.Computability.Distributed.LocalGraph.LinialColoring`, while linear-in-`Δ`
  coloring remains open under `#7505`.

## Main definitions

* `Cslib.Distributed.LocalGraph.greedyStep`, `greedyColorReduction`: one-round greedy
  local-maximum color reduction (using `Cslib.ForMathlib.Finset.firstMissing`).
* `Cslib.Distributed.LocalGraph.kwBound`, `kwCompress`, `kwCompressProtocol`: Kuhn–Wattenhofer
  palette bound `⌈m (Δ + 1) / (Δ + 2)⌉` and one-round disjoint-block compression protocol.
* `Cslib.Distributed.LocalGraph.ColoringState`, `deltaPlusOneRounds`, `deltaPlusOneColoring`:
  local state, round bound `1 + log* C + 5 Δ (Δ + 1)`, and deterministic `(Δ + 1)`-coloring
  `BroadcastProtocol`.

## Main results

* `Cslib.Distributed.LocalGraph.greedyStep_ne_of_adj`, `greedyStep_lt`,
  `greedyColorReduction_run`: properness and `q - r` palette bound of `greedyColorReduction`.
* `Cslib.Distributed.LocalGraph.kwBound_lt`, `kwCompressProtocol_run`: Kuhn–Wattenhofer one-round
  proper compression step from `m` to `kwBound Δ m` colors (after `[KuhnWattenhofer2006]`,
  Theorem 5.1).
* `Cslib.Distributed.LocalGraph.deltaPlusOneRounds_le`,
  `deltaPlusOneColoring_isProperColoring`,
  `deltaPlusOneGraphColoring`: explicit `O(log* C + Δ²)` / `O(Δ log* C + Δ²)` round bound,
  proper `Fin (Δ + 1)`-coloring correctness, and bundled `G.Coloring (Fin (Δ + 1))` constructor
  for `deltaPlusOneColoring Δ C` from unique identifiers below `C`.

## References

* [R. Cole and U. Vishkin, *Deterministic coin tossing with applications to optimal parallel list
  ranking*][ColeVishkin1986]
* [A. V. Goldberg, S. A. Plotkin and G. E. Shannon, *Parallel symmetry-breaking in sparse
  graphs*][GoldbergPlotkinShannon1988]
* [F. Kuhn and R. Wattenhofer, *On the complexity of distributed graph
  coloring*][KuhnWattenhofer2006], §5, Theorem 5.1
* [R. Wattenhofer, *Principles of Distributed Computing*][Wattenhofer2016], Chapter 1
* [J. Hirvonen and J. Suomela, *Distributed Algorithms 2020*][HirvonenSuomela2020], §4.5, Lemma 4.1
-/

public section

namespace Cslib.Distributed.LocalGraph

open Cslib.Distributed.OrientedCycle

/-! ### Orientation-decomposed Cole–Vishkin `(Δ + 1)`-coloring in `O(log* C + Δ²)` rounds -/

/-- Local node state for `deltaPlusOneColoring Δ C`. -/
structure ColoringState (Δ : ℕ) where
  /-- Node's permanent initial identifier. -/
  uid : ℕ
  /-- Sorted list of neighbor UIDs recorded in Round `0` (length `= G.degree u ≤ Δ`). -/
  nbrUIDs : List ℕ
  /-- Per-slot Cole–Vishkin color across the `Δ` functional out-edge orientations. -/
  slotColor : Fin Δ → ℕ
  /-- Merged color maintained across the `Δ` greedy orientation-merging phases. -/
  mergedColor : ℕ
  deriving @[expose] DecidableEq

/-- Round bound for `deltaPlusOneColoring Δ C`: `1` discovery round, `Nat.logStar C` parallel
Cole–Vishkin rounds, and `Δ` merging phases of `5 (Δ + 1)` greedy reduction rounds each. -/
@[expose] def deltaPlusOneRounds (Δ C : ℕ) : ℕ :=
  1 + Nat.logStar C + 5 * Δ * (Δ + 1)

/-- Explicit `O(Δ log* C + Δ²)` bound: for `1 ≤ Δ`, `deltaPlusOneRounds Δ C` is bounded by
`Δ * Nat.logStar C + 10 * Δ ^ 2 + 1` (and in fact equals `1 + Nat.logStar C + 5 * Δ * (Δ + 1)`). -/
theorem deltaPlusOneRounds_le {Δ : ℕ} (hΔ : 1 ≤ Δ) (C : ℕ) :
    deltaPlusOneRounds Δ C ≤ Δ * Nat.logStar C + 10 * Δ ^ 2 + 1 := by
  unfold deltaPlusOneRounds
  have h1 : Nat.logStar C ≤ Δ * Nat.logStar C := Nat.le_mul_of_pos_left _ hΔ
  have h2 : Δ ≤ Δ * Δ := Nat.le_mul_self Δ
  rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
  omega

/-- Deterministic `(Δ + 1)`-coloring step function at round `r`. -/
@[expose] def deltaPlusOneStep (Δ C r : ℕ) (s : ColoringState Δ)
    (msgs : Multiset (ColoringState Δ)) : ColoringState Δ :=
  let K := Nat.logStar C
  let L := 5 * (Δ + 1)
  if r = 0 then
    { s with nbrUIDs := (msgs.map ColoringState.uid).sort (· ≤ ·) }
  else if hrK : r < 1 + K then
    { s with
      slotColor := fun i =>
        match s.nbrUIDs[i.val]? with
        | none => cvColor (s.slotColor i) (if s.slotColor i = 0 then 1 else 0)
        | some tid =>
          let target :=
            ((msgs.filterMap fun m : ColoringState Δ =>
              if m.uid = tid then some (m.slotColor i) else none).sort (· ≤ ·)).headD 0
          cvColor (s.slotColor i) target }
  else if hphase : r < 1 + K + Δ * L then
    let offset := r - (1 + K)
    let k := offset / L
    let j := offset % L
    have hk : k < Δ := by
      dsimp only [k, offset, K, L] at hrK hphase ⊢
      exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    let kFin : Fin Δ := ⟨k, hk⟩
    let valOf : ColoringState Δ → ℕ :=
      if j = 0 then fun m => 6 * m.mergedColor + m.slotColor kFin
      else ColoringState.mergedColor
    let activeMsgs := msgs.filterMap fun m : ColoringState Δ =>
      if m.uid ∈ s.nbrUIDs.take (k + 1) ∨ s.uid ∈ m.nbrUIDs.take (k + 1) then
        some (valOf m)
      else none
    { s with mergedColor := greedyStep Δ (valOf s) activeMsgs.toFinset }
  else
    s

/-- Deterministic synchronous `LOCAL` `(Δ + 1)`-coloring protocol (`BroadcastProtocol`) from
injective node identifiers below `C` on graphs of maximum degree `≤ Δ`. -/
@[expose] def deltaPlusOneColoring (Δ C : ℕ) :
    BroadcastProtocol ℕ (ColoringState Δ) (ColoringState Δ) (Fin (Δ + 1)) :=
  BroadcastProtocol.fullInfo
    (fun x => { uid := x, nbrUIDs := [], slotColor := fun _ => x, mergedColor := 0 })
    (deltaPlusOneStep Δ C)
    (fun s => Fin.clamp s.mergedColor Δ)

section Correctness

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem deltaPlusOneColoring_state_succ (Δ C : ℕ) (x : V → ℕ) (r : ℕ) (u : V) :
    (deltaPlusOneColoring Δ C).state G x (r + 1) u =
      deltaPlusOneStep Δ C r ((deltaPlusOneColoring Δ C).state G x r u)
        ((G.neighborFinset u).val.map ((deltaPlusOneColoring Δ C).state G x r)) := rfl

private theorem deltaPlusOneColoring_run_eq (Δ C : ℕ) (x : V → ℕ) (r : ℕ) (u : V) :
    (deltaPlusOneColoring Δ C).run G x r u =
      Fin.clamp (((deltaPlusOneColoring Δ C).state G x r u).mergedColor) Δ := rfl

/-- Canonical sorted neighbor UID list of `u` under `x`. -/
private def nbrList (x : V → ℕ) (u : V) : List ℕ :=
  ((G.neighborFinset u).val.map x).sort (· ≤ ·)

private theorem length_nbrList (x : V → ℕ) (u : V) :
    (nbrList G x u).length = G.degree u := by
  simp only [nbrList, Multiset.length_sort, Multiset.card_map, ← Finset.card_def,
    SimpleGraph.card_neighborFinset_eq_degree]

private theorem mem_nbrList_iff {x : V → ℕ} (hx : Function.Injective x) {u w : V} :
    x w ∈ nbrList G x u ↔ G.Adj u w := by
  simp only [nbrList, Multiset.mem_sort, Multiset.mem_map, Finset.mem_val,
    SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨z, hz, hzx⟩ => hx hzx ▸ hz, fun huw => ⟨w, huw, rfl⟩⟩

/-- Symmetric partial graph `G_at k` formed by edges appearing among the first `k` sorted neighbor
slots of either endpoint. -/
private def partialGraph (x : V → ℕ) (k : ℕ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (x v ∈ (nbrList G x u).take k ∨ x u ∈ (nbrList G x v).take k)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

private instance (x : V → ℕ) (k : ℕ) : DecidableRel (partialGraph G x k).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

private instance (x : V → ℕ) (k : ℕ) : (partialGraph G x k).LocallyFinite :=
  inferInstance

private theorem partialGraph_degree_le (x : V → ℕ) (k : ℕ) (u : V) :
    (partialGraph G x k).degree u ≤ G.degree u := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun w hw =>
    (SimpleGraph.mem_neighborFinset _ _ _).2 ((SimpleGraph.mem_neighborFinset _ _ _).1 hw).1

private theorem partialGraph_eq_self {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) {x : V → ℕ}
    (hx : Function.Injective x) {u v : V} :
    (partialGraph G x Δ).Adj u v ↔ G.Adj u v := by
  refine ⟨fun h => h.1, fun huv => ⟨huv, Or.inl ?_⟩⟩
  have hlen : (nbrList G x u).length ≤ Δ :=
    (length_nbrList G x u).trans_le ((G.degree_le_maxDegree u).trans hΔ)
  rw [List.take_of_length_le hlen]
  exact (mem_nbrList_iff G hx).2 huv

private theorem state_uid (Δ C : ℕ) (x : V → ℕ) (r : ℕ) (u : V) :
    ((deltaPlusOneColoring Δ C).state G x r u).uid = x u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [deltaPlusOneColoring_state_succ]
    dsimp only [deltaPlusOneStep]
    split_ifs <;> exact ih u

private theorem state_nbrUIDs_of_pos (Δ C : ℕ) (x : V → ℕ) {r : ℕ} (hr : 1 ≤ r) (u : V) :
    ((deltaPlusOneColoring Δ C).state G x r u).nbrUIDs = nbrList G x u := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction t generalizing u with
  | zero =>
    rw [Nat.add_comm 1 0, deltaPlusOneColoring_state_succ]
    simp only [deltaPlusOneStep, nbrList, ↓reduceIte, Multiset.map_map]
    rfl
  | succ t ih =>
    have hpos : 1 + t ≠ 0 := by omega
    rw [← Nat.add_assoc, deltaPlusOneColoring_state_succ]
    simp only [deltaPlusOneStep, hpos, ↓reduceIte]
    split_ifs <;> exact ih u

private theorem two_le_iterate_cvBound {C : ℕ} (hC : 2 ≤ C) (s : ℕ) :
    2 ≤ cvBound^[s] C := by
  induction s with
  | zero => exact hC
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.le_mul_of_pos_right 2 (Nat.clog_pos one_lt_two (by omega))

private theorem multiset_filterMap_eq_zero {α β : Type*} {m : Multiset α} {f : α → Option β}
    (h : ∀ a ∈ m, f a = none) : m.filterMap f = 0 :=
  Multiset.eq_zero_of_forall_notMem fun b hb => by
    obtain ⟨a, ha, hfa⟩ := (Multiset.mem_filterMap _ _).1 hb
    simp [h a ha] at hfa

private theorem filterMap_unique_neighbor {Δ C : ℕ} {x : V → ℕ} (hx : Function.Injective x)
    (r : ℕ) (u w : V) (huw : G.Adj u w) (i : Fin Δ) :
    ((((G.neighborFinset u).val.map ((deltaPlusOneColoring Δ C).state G x r)).filterMap
      fun m : ColoringState Δ =>
        if m.uid = x w then some (m.slotColor i) else none).sort (· ≤ ·)).headD 0 =
      ((deltaPlusOneColoring Δ C).state G x r w).slotColor i := by
  classical
  have hmem : w ∈ (G.neighborFinset u).val := (G.mem_neighborFinset u w).2 huw
  have hnodup : (G.neighborFinset u).val.Nodup := (G.neighborFinset u).nodup
  rw [← Multiset.cons_erase hmem] at hnodup ⊢
  obtain ⟨hw_not, _⟩ := Multiset.nodup_cons.1 hnodup
  rw [Multiset.map_cons, Multiset.filterMap_cons, state_uid G Δ C x r w]
  simp only [↓reduceIte, Option.map_some, Option.getD_some]
  have hzero : ((((G.neighborFinset u).val.erase w).map
      ((deltaPlusOneColoring Δ C).state G x r)).filterMap fun m : ColoringState Δ =>
        if m.uid = x w then some (m.slotColor i) else none) = 0 := by
    refine multiset_filterMap_eq_zero fun m hm => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hm
    have hzw : z ≠ w := fun h => hw_not (h ▸ hz)
    rw [state_uid G Δ C x r z]
    simp only [hx.eq_iff.not.2 hzw, ↓reduceIte]
  rw [hzero, add_zero, Multiset.sort_singleton]
  rfl

/-- After Round `0` and `s ≤ Nat.logStar C` Cole–Vishkin rounds, every slot coloring is proper on
its directed out-edges, bounded by `cvBound^[s] C` when `2 ≤ C` (or `< C` when `s = 0`), and
`mergedColor = 0`. -/
private theorem state_cv_phase {Δ C : ℕ} {x : V → ℕ} (hx : Function.Injective x)
    (hC : ∀ u, x u < C) {s : ℕ} (hs : s ≤ Nat.logStar C) :
    (∀ (i : Fin Δ) (u w : V), G.Adj u w → (nbrList G x u)[i.val]? = some (x w) →
      ((deltaPlusOneColoring Δ C).state G x (1 + s) u).slotColor i ≠
        ((deltaPlusOneColoring Δ C).state G x (1 + s) w).slotColor i) ∧
    (∀ (i : Fin Δ) (u : V),
      ((deltaPlusOneColoring Δ C).state G x (1 + s) u).slotColor i <
        if s = 0 then C else cvBound^[s] C) ∧
    ∀ u : V, ((deltaPlusOneColoring Δ C).state G x (1 + s) u).mergedColor = 0 := by
  induction s with
  | zero =>
    exact ⟨fun i u w huw _ heq => G.ne_of_adj huw (hx heq), fun i u => hC u, fun _ => rfl⟩
  | succ s ih =>
    have hC2 : 2 ≤ C := by
      by_contra hle
      exact absurd (Nat.logStar_of_le_one (Nat.le_of_not_lt hle)) (by omega)
    obtain ⟨ih_ne, ih_lt, ih_m⟩ := ih (by omega)
    have ih_lt' : ∀ (i : Fin Δ) (u : V),
        ((deltaPlusOneColoring Δ C).state G x (1 + s) u).slotColor i < cvBound^[s] C :=
      fun i u => by cases s <;> simpa using ih_lt i u
    have hnz : 1 + s ≠ 0 := by omega
    have hlt : 1 + s < 1 + Nat.logStar C := by omega
    let st := (deltaPlusOneColoring Δ C).state G x (1 + s)
    let st' := (deltaPlusOneColoring Δ C).state G x (1 + (s + 1))
    have hunfold (u : V) : st' u = deltaPlusOneStep Δ C (1 + s) (st u)
        ((G.neighborFinset u).val.map st) := by
      dsimp only [st', st]
      rw [← Nat.add_assoc, deltaPlusOneColoring_state_succ]
    have hslot_some {i : Fin Δ} {u w : V} (huw : G.Adj u w)
        (hout : (nbrList G x u)[i.val]? = some (x w)) :
        (st' u).slotColor i = cvColor ((st u).slotColor i) ((st w).slotColor i) := by
      rw [hunfold u]
      simp only [deltaPlusOneStep, hnz, ↓reduceIte, hlt, ↓reduceDIte,
        state_nbrUIDs_of_pos G Δ C x (by omega : 1 ≤ 1 + s) u, st, hout]
      rw [filterMap_unique_neighbor G hx (1 + s) u w huw i]
    have hm_succ (u : V) : (st' u).mergedColor = 0 := by
      rw [hunfold u]
      simp [deltaPlusOneStep, hlt, st, ih_m u]
    refine ⟨fun i u w huw hout => ?_, fun i u => ?_, hm_succ⟩
    · change (st' u).slotColor i ≠ (st' w).slotColor i
      rw [hslot_some huw hout, hunfold w]
      simp only [deltaPlusOneStep, hnz, ↓reduceIte, hlt, ↓reduceDIte]
      cases (st w).nbrUIDs[i.val]? <;> exact cvColor_ne (ih_ne i u w huw hout)
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Function.iterate_succ_apply']
      have h2B : 2 ≤ cvBound^[s] C := two_le_iterate_cvBound hC2 s
      cases hopt : (nbrList G x u)[i.val]? with
      | none =>
        change (st' u).slotColor i < _
        rw [hunfold u]
        simp only [deltaPlusOneStep, hnz, ↓reduceIte, hlt, ↓reduceDIte,
          state_nbrUIDs_of_pos G Δ C x (by omega : 1 ≤ 1 + s) u, st, hopt]
        split_ifs with ha0
        · exact cvColor_lt (ha0 ▸ Nat.zero_ne_one) (ih_lt' i u) h2B
        · exact cvColor_lt ha0 (ih_lt' i u) (Nat.zero_lt_of_lt h2B)
      | some tid =>
        obtain ⟨w, hw_mem, rfl⟩ :=
          Multiset.mem_map.1 ((Multiset.mem_sort _).1 (List.mem_of_getElem? hopt))
        have huw : G.Adj u w := (G.mem_neighborFinset u w).1 hw_mem
        change (st' u).slotColor i < _
        rw [hslot_some huw hopt]
        exact cvColor_lt (ih_ne i u w huw hopt) (ih_lt' i u) (ih_lt' i w)

/-- After `1 + Nat.logStar C` rounds, all `Δ` slot colorings stay fixed for all subsequent rounds,
take values `< 6`, and properly color their respective out-edges. -/
private theorem slotColor_after_cv {Δ C : ℕ} {x : V → ℕ} (hx : Function.Injective x)
    (hC : ∀ u, x u < C) :
    (∀ t u, ((deltaPlusOneColoring Δ C).state G x (1 + Nat.logStar C + t) u).slotColor =
      ((deltaPlusOneColoring Δ C).state G x (1 + Nat.logStar C) u).slotColor) ∧
    (∀ (i : Fin Δ) (u w : V), G.Adj u w → (nbrList G x u)[i.val]? = some (x w) →
      ((deltaPlusOneColoring Δ C).state G x (1 + Nat.logStar C) u).slotColor i ≠
        ((deltaPlusOneColoring Δ C).state G x (1 + Nat.logStar C) w).slotColor i) ∧
    ∀ (i : Fin Δ) (u : V),
      ((deltaPlusOneColoring Δ C).state G x (1 + Nat.logStar C) u).slotColor i < 6 := by
  obtain ⟨hcv_ne, hcv_lt, _⟩ := state_cv_phase G hx hC le_rfl
  refine ⟨?_, hcv_ne, fun i u => ?_⟩
  · intro t u
    induction t generalizing u with
    | zero => rfl
    | succ t ih =>
      rw [← Nat.add_assoc, deltaPlusOneColoring_state_succ]
      simp only [deltaPlusOneStep, show 1 + Nat.logStar C + t ≠ 0 by omega, ↓reduceIte,
        show ¬ 1 + Nat.logStar C + t < 1 + Nat.logStar C by omega, ↓reduceDIte]
      split_ifs <;> exact ih u
  · have h := hcv_lt i u
    split_ifs at h with hs0
    · exact h.trans_le <| (Nat.le_of_not_lt fun h2 =>
        absurd (Nat.logStar_of_two_le h2) (by omega)).trans (by decide)
    · exact lt_of_lt_of_le h (iterate_cvBound_logStar_le C)

private theorem getElem?_eq_some_of_mem_take_succ {α : Type*} {l : List α} {k : ℕ} {a : α}
    (hmem : a ∈ l.take (k + 1)) (hnot : a ∉ l.take k) : l[k]? = some a := by
  rw [List.take_add_one, List.mem_append] at hmem
  simpa [hnot] using hmem

/-- Adding slot `k` turns a proper `(Δ + 1)`-coloring of `partialGraph G x k` into a proper
`6 (Δ + 1)`-coloring of `partialGraph G x (k + 1)`. -/
private theorem combined_proper_partialGraph {x : V → ℕ} {k : ℕ} {mc : V → ℕ} {sc : V → ℕ}
    (hmc_prop : ∀ u v, (partialGraph G x k).Adj u v → mc u ≠ mc v)
    (hsc_lt : ∀ u, sc u < 6)
    (hsc_ne : ∀ u w, G.Adj u w → (nbrList G x u)[k]? = some (x w) → sc u ≠ sc w)
    {u v : V} (huv : (partialGraph G x (k + 1)).Adj u v) :
    6 * mc u + sc u ≠ 6 * mc v + sc v := by
  have hsu := hsc_lt u
  have hsv := hsc_lt v
  by_cases hprev : (partialGraph G x k).Adj u v
  · have hne := hmc_prop u v hprev
    omega
  · obtain ⟨hn1, hn2⟩ := not_or.1 fun h => hprev ⟨huv.1, h⟩
    rcases huv.2 with hu | hv
    · have := hsc_ne u v huv.1 (getElem?_eq_some_of_mem_take_succ hu hn1)
      omega
    · have := hsc_ne v u huv.1.symm (getElem?_eq_some_of_mem_take_succ hv hn2)
      omega

private theorem activeMsgs_toFinset_eq {Δ C : ℕ} (x : V → ℕ) {r : ℕ} (hr : 1 ≤ r)
    (k : ℕ) (valOf : ColoringState Δ → ℕ) (u : V) :
    ((((G.neighborFinset u).val.map ((deltaPlusOneColoring Δ C).state G x r)).filterMap fun m =>
      if m.uid ∈ ((deltaPlusOneColoring Δ C).state G x r u).nbrUIDs.take (k + 1) ∨
          ((deltaPlusOneColoring Δ C).state G x r u).uid ∈ m.nbrUIDs.take (k + 1) then
        some (valOf m)
      else none)).toFinset =
      ((partialGraph G x (k + 1)).neighborFinset u).image
        (fun w => valOf ((deltaPlusOneColoring Δ C).state G x r w)) := by
  ext c
  simp only [Multiset.mem_toFinset, Multiset.mem_filterMap, Multiset.mem_map, Finset.mem_val,
    SimpleGraph.mem_neighborFinset, Finset.mem_image, exists_exists_and_eq_and, state_uid,
    state_nbrUIDs_of_pos G Δ C x hr, Option.ite_none_right_eq_some, Option.some.injEq]
  exact exists_congr fun _ => and_assoc.symm

/-- Value tracked at step `j` of orientation-merging phase `k` (`0 ≤ j ≤ 5 (Δ + 1)`). -/
private def mergePhaseVal {Δ : ℕ} (C : ℕ) (x : V → ℕ) (k : ℕ) (hk : k < Δ)
    (j : ℕ) (w : V) : ℕ :=
  let st := (deltaPlusOneColoring Δ C).state G x (1 + Nat.logStar C + k * (5 * (Δ + 1)) + j) w
  if j = 0 then
    6 * st.mergedColor +
      ((deltaPlusOneColoring Δ C).state G x (1 + Nat.logStar C) w).slotColor ⟨k, hk⟩
  else st.mergedColor

private theorem mergePhaseVal_succ {Δ C : ℕ} {x : V → ℕ} {k j : ℕ}
    (hk : k < Δ) (hj : j < 5 * (Δ + 1))
    (hslot_const : ∀ t u,
      ((deltaPlusOneColoring Δ C).state G x (1 + Nat.logStar C + t) u).slotColor =
        ((deltaPlusOneColoring Δ C).state G x (1 + Nat.logStar C) u).slotColor)
    (w : V) :
    mergePhaseVal G C x k hk (j + 1) w =
      greedyStep Δ (mergePhaseVal G C x k hk j w)
        (((partialGraph G x (k + 1)).neighborFinset w).image (mergePhaseVal G C x k hk j)) := by
  set r := 1 + Nat.logStar C + k * (5 * (Δ + 1)) + j
  have hphase : r < 1 + Nat.logStar C + Δ * (5 * (Δ + 1)) := by
    have hmul := Nat.mul_le_mul_right (5 * (Δ + 1)) (Nat.succ_le_of_lt hk)
    rw [Nat.add_one_mul] at hmul
    omega
  have hdiv : (r - (1 + Nat.logStar C)) / (5 * (Δ + 1)) = k := by
    rw [show r - (1 + Nat.logStar C) = j + k * (5 * (Δ + 1)) by omega,
      Nat.add_mul_div_right _ _ (by omega : 0 < 5 * (Δ + 1)), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (r - (1 + Nat.logStar C)) % (5 * (Δ + 1)) = j := by
    rw [show r - (1 + Nat.logStar C) = j + k * (5 * (Δ + 1)) by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hk_r : (r - (1 + Nat.logStar C)) / (5 * (Δ + 1)) < Δ := hdiv ▸ hk
  have hval_eq : ∀ z,
      (if (r - (1 + Nat.logStar C)) % (5 * (Δ + 1)) = 0 then
        fun m : ColoringState Δ =>
          6 * m.mergedColor + m.slotColor ⟨(r - (1 + Nat.logStar C)) / (5 * (Δ + 1)), hk_r⟩
       else ColoringState.mergedColor)
        ((deltaPlusOneColoring Δ C).state G x r z) = mergePhaseVal G C x k hk j z := by
    intro z
    simp only [hmod]
    split_ifs with hj0
    · subst hj0
      simp only [r, mergePhaseVal, ↓reduceIte, Nat.add_zero, hslot_const]
      congr 2
      exact Fin.ext hdiv
    · simp only [mergePhaseVal, hj0, ↓reduceIte]
      rfl
  conv_lhs => simp only [mergePhaseVal, Nat.succ_ne_zero, ↓reduceIte]
  rw [show 1 + Nat.logStar C + k * (5 * (Δ + 1)) + (j + 1) = r + 1 by omega,
    deltaPlusOneColoring_state_succ]
  dsimp only [deltaPlusOneStep]
  simp only [show r ≠ 0 by omega, ↓reduceIte, show ¬ r < 1 + Nat.logStar C by omega,
    hphase, ↓reduceDIte]
  rw [activeMsgs_toFinset_eq G (Δ := Δ) (C := C) x (by omega : 1 ≤ r)
    ((r - (1 + Nat.logStar C)) / (5 * (Δ + 1))) _ w, hval_eq w,
    Finset.image_congr (fun z _ => hval_eq z), hdiv]

/-- Inductive invariant across the `Δ` greedy orientation-merging phases: after `k` completed
phases (`0 ≤ k ≤ Δ`), `mergedColor` is a proper `(Δ + 1)`-coloring of `partialGraph G x k`. -/
private theorem state_merge_phases {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ) {x : V → ℕ}
    (hx : Function.Injective x) (hC : ∀ u, x u < C) {k : ℕ} (hk : k ≤ Δ) :
    (∀ u v, (partialGraph G x k).Adj u v →
      ((deltaPlusOneColoring Δ C).state G x
        (1 + Nat.logStar C + k * (5 * (Δ + 1))) u).mergedColor ≠
        ((deltaPlusOneColoring Δ C).state G x
          (1 + Nat.logStar C + k * (5 * (Δ + 1))) v).mergedColor) ∧
    ∀ u, ((deltaPlusOneColoring Δ C).state G x
      (1 + Nat.logStar C + k * (5 * (Δ + 1))) u).mergedColor < Δ + 1 := by
  obtain ⟨hslot_const, hslot_ne, hslot_lt⟩ := slotColor_after_cv G (Δ := Δ) hx hC
  obtain ⟨_, _, hm0⟩ := state_cv_phase G (Δ := Δ) hx hC le_rfl
  have hdeg_part : ∀ m w, (partialGraph G x m).degree w ≤ Δ := fun m w =>
    (partialGraph_degree_le G x m w).trans ((G.degree_le_maxDegree w).trans hΔ)
  induction k with
  | zero =>
    exact ⟨fun u v huv => by simp [partialGraph] at huv, fun u => by simp [hm0 u]⟩
  | succ k ih =>
    obtain ⟨ih_prop, ih_lt⟩ := ih (by omega)
    have hk_lt : k < Δ := by omega
    have hinv : ∀ j ≤ 5 * (Δ + 1),
        (∀ u v, (partialGraph G x (k + 1)).Adj u v →
          mergePhaseVal G C x k hk_lt j u ≠ mergePhaseVal G C x k hk_lt j v) ∧
          ∀ w, mergePhaseVal G C x k hk_lt j w < 6 * (Δ + 1) - j := by
      intro j hj
      induction j with
      | zero =>
        refine ⟨fun u v huv => combined_proper_partialGraph G ih_prop
          (hslot_lt ⟨k, hk_lt⟩) (hslot_ne ⟨k, hk_lt⟩) huv, fun w => ?_⟩
        have hm := ih_lt w
        have hs := hslot_lt ⟨k, hk_lt⟩ w
        dsimp only [mergePhaseVal]
        simp only [↓reduceIte, Nat.add_zero]
        omega
      | succ j ihj =>
        obtain ⟨hfj_prop, hfj_lt⟩ := ihj (by omega)
        have hstep (w) := mergePhaseVal_succ G (C := C) (x := x) hk_lt hj hslot_const w
        refine ⟨fun u v huv => (hstep u).symm ▸ (hstep v).symm ▸
          greedyStep_ne_of_adj (hdeg_part (k + 1)) hfj_prop huv, fun u => ?_⟩
        have hlt := greedyStep_lt (Δ := Δ) (f := mergePhaseVal G C x k hk_lt j) hfj_prop hfj_lt u
        rw [hstep u]
        omega
    obtain ⟨hL_prop, hL_lt⟩ := hinv _ le_rfl
    simp only [mergePhaseVal, show 5 * (Δ + 1) ≠ 0 by omega, ↓reduceIte] at hL_prop hL_lt
    rw [Nat.add_one_mul, ← Nat.add_assoc]
    exact ⟨hL_prop, fun u => Nat.lt_of_lt_of_le (hL_lt u) (by omega)⟩

/-- After `deltaPlusOneRounds Δ C` rounds, every node's state remains permanently fixed. -/
theorem deltaPlusOneColoring_state_add (Δ C : ℕ) (x : V → ℕ) (t : ℕ) (u : V) :
    (deltaPlusOneColoring Δ C).state G x (deltaPlusOneRounds Δ C + t) u =
      (deltaPlusOneColoring Δ C).state G x (deltaPlusOneRounds Δ C) u := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    have h1 : ¬ deltaPlusOneRounds Δ C + t < 1 + Nat.logStar C := by
      unfold deltaPlusOneRounds
      omega
    have h2 : ¬ deltaPlusOneRounds Δ C + t < 1 + Nat.logStar C + Δ * (5 * (Δ + 1)) := by
      unfold deltaPlusOneRounds
      rw [Nat.mul_comm 5 Δ, Nat.mul_assoc]
      omega
    rw [← Nat.add_assoc, deltaPlusOneColoring_state_succ]
    simp only [deltaPlusOneStep, show deltaPlusOneRounds Δ C + t ≠ 0 by omega,
      ↓reduceIte, h1, h2, ↓reduceDIte]
    exact ih u

/-- Step towards `#7505` (not the cited endpoint, after [Cole and Vishkin][ColeVishkin1986],
[Goldberg, Plotkin and Shannon][GoldbergPlotkinShannon1988], and
[Hirvonen and Suomela][HirvonenSuomela2020], §4.5): on any finite simple graph `G` with
`G.maxDegree ≤ Δ` and injective node identifiers `x : V → ℕ` bounded below `C`,
`deltaPlusOneColoring Δ C` outputs a proper `Fin (Δ + 1)`-coloring (`G.IsProperColoring`) in every
round `r ≥ deltaPlusOneRounds Δ C` (`= 1 + Nat.logStar C + 5 * Δ * (Δ + 1)`). -/
theorem deltaPlusOneColoring_isProperColoring {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : Function.Injective x) (hC : ∀ u, x u < C)
    {r : ℕ} (hr : deltaPlusOneRounds Δ C ≤ r) :
    G.IsProperColoring ((deltaPlusOneColoring Δ C).run G x r) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨hprop, hlt⟩ := state_merge_phases G (C := C) hΔ hx hC le_rfl
  have hR : 1 + Nat.logStar C + Δ * (5 * (Δ + 1)) = deltaPlusOneRounds Δ C := by
    unfold deltaPlusOneRounds
    rw [Nat.mul_comm 5 Δ, Nat.mul_assoc]
  rw [hR] at hprop hlt
  refine (G.isProperColoring_iff).2 fun u v huv heq => ?_
  have hval := congrArg Fin.val heq
  rw [deltaPlusOneColoring_run_eq, deltaPlusOneColoring_run_eq,
    deltaPlusOneColoring_state_add G Δ C x t u, deltaPlusOneColoring_state_add G Δ C x t v,
    Fin.val_clamp, Fin.val_clamp, Nat.min_eq_left (Nat.le_of_lt_succ (hlt u)),
    Nat.min_eq_left (Nat.le_of_lt_succ (hlt v))] at hval
  exact hprop u v ((partialGraph_eq_self G hΔ hx).2 huv) hval

/-- Construct a `SimpleGraph.Coloring` directly from `deltaPlusOneColoring Δ C` after
`r ≥ deltaPlusOneRounds Δ C` synchronous `LOCAL` rounds. -/
@[expose] def deltaPlusOneGraphColoring {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : Function.Injective x) (hC : ∀ u, x u < C)
    {r : ℕ} (hr : deltaPlusOneRounds Δ C ≤ r) :
    G.Coloring (Fin (Δ + 1)) :=
  SimpleGraph.Coloring.mk ((deltaPlusOneColoring Δ C).run G x r) fun {_ _} huv =>
    (SimpleGraph.isProperColoring_iff G).1
      (deltaPlusOneColoring_isProperColoring G hΔ hx hC hr) _ _ huv

end Correctness

end Cslib.Distributed.LocalGraph
