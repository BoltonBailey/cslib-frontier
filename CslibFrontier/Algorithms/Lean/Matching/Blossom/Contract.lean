/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matching.Blossom.Paths
import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Foundations.Data.List.Finset

/-!
# Odd-Cycle Blossom Contraction

This module implements odd-cycle blossom contraction (`contractStep`) for Edmonds' weighted blossom
algorithm on complete graphs `Fin n` ([Edmonds1965]; [KorteVygen2018], Chapter 11): given a tight
edge `(u, v)` between two distinct `outer` entries sharing an alternating-tree root, `contractStep`
contracts the odd cycle from their `outer` lowest common ancestor into a new zero-weight `outer`
blossom `Blossom.node 0 head tail`, preserving `PhaseState.Valid δ` and `exposedCount` while
strictly decreasing `potential`.

This is part of Milestone 3 (`#20970`) toward Edmonds' polynomial-time weighted blossom algorithm
and polynomial-time Christofides `3/2`-approximation for metric TSP.

## Main definitions

* `Cslib.Algorithms.Lean.Matching.PhaseState.contractStep`: contract an odd alternating cycle into
  a zero-weight `outer` blossom.

## Main results

* `PhaseState.exposedCount_contractStep`, `PhaseState.potential_contractStep_lt`,
  `PhaseState.valid_contractStep`: contraction preserves `exposedCount` and `Valid δ` and strictly
  decreases `potential`.

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Chapter 11.
-/

public section

namespace Cslib.Algorithms.Lean.Matching

open Cslib.Algorithms.Lean.VertexCover Cslib.ForMathlib.List

variable {n : ℕ}

namespace PhaseState

/-! ### Blossom contraction (`contractStep`) -/

/-- Build the forward half of a blossom ring starting at `curr` along suffix `rem`, closing with
`endEdge` at the final slot. -/
@[expose] def buildForwardSlots (entries : List (ForestEntry n)) (endEdge : CycleEdge n) :
    ℕ → List ℕ → List (BlossomSlot (Blossom n) n)
  | curr, [] =>
      match entries[curr]? with
      | some fe => [⟨fe.blossom, endEdge⟩]
      | none => []
  | curr, next :: rest =>
      match entries[curr]?, entries[next]? with
      | some fe, some feNext =>
          let e := match feNext.parentEdge with
            | some (a, b) => ⟨a, b⟩
            | none => endEdge
          ⟨fe.blossom, e⟩ :: buildForwardSlots entries endEdge next rest
      | _, _ => []

/-- Build the backward half of a blossom ring along a reversed suffix `remRev`, reversing each
node's tree `parentEdge` so it points back toward its parent. -/
@[expose] def buildBackwardSlots (entries : List (ForestEntry n)) (fallback : CycleEdge n) :
    List ℕ → List (BlossomSlot (Blossom n) n)
  | [] => []
  | curr :: rest =>
      match entries[curr]? with
      | some fe =>
          let e := match fe.parentEdge with
            | some (a, b) => ⟨b, a⟩
            | none => fallback
          ⟨fe.blossom, e⟩ :: buildBackwardSlots entries fallback rest
      | none => []

/-- Contract the odd alternating cycle formed by two `outer` entries `i₁, i₂` sharing a root and a
tight edge `(u, v)` between them into a new zero-weight `outer` blossom placed at their LCA. -/
@[expose] def contractStep (st : PhaseState n) (i₁ i₂ : ℕ) (u v : Fin n) : PhaseState n :=
  let (common, rem₁, rem₂) := splitCommonPrefix (rootPath st.entries i₁) (rootPath st.entries i₂)
  match common.getLast? with
  | none => st
  | some lca =>
      let slots := buildForwardSlots st.entries ⟨u, v⟩ lca rem₁ ++
        buildBackwardSlots st.entries ⟨u, v⟩ rem₂.reverse
      match slots with
      | [] => st
      | head :: tail =>
          let bNew := Blossom.node 0 head tail
          let dropSet := rem₁ ++ rem₂
          let entries' := st.entries.zipIdx.filterMap fun p =>
            if p.2 = lca then some ⟨bNew, .outer, p.1.parentEdge⟩
            else if p.2 ∈ dropSet then none
            else some p.1
          { vertexPot := st.vertexPot
            entries := entries'
            extMatch := removeMatchingEdges st.extMatch (Blossom.oddSlotEdges tail) }

/-! ### Slot-builder and odd-slot-matching helpers -/

private theorem buildForwardSlots_map_sub (entries : List (ForestEntry n))
    (endEdge : CycleEdge n) :
    ∀ (curr : ℕ) (rem : List ℕ) (hlt : ∀ k ∈ curr :: rem, k < entries.length),
      (buildForwardSlots entries endEdge curr rem).map BlossomSlot.sub =
        (curr :: rem).pmap (fun k hk => (entries[k]'hk).blossom) hlt
  | curr, [], hlt => by
    have hc : curr < entries.length := hlt curr List.mem_cons_self
    simp [buildForwardSlots, List.getElem?_eq_getElem hc]
  | curr, next :: rest, hlt => by
    have hc : curr < entries.length := hlt curr List.mem_cons_self
    have hn : next < entries.length := hlt next (List.mem_cons_of_mem _ List.mem_cons_self)
    have ih := buildForwardSlots_map_sub entries endEdge next rest
      (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
    simp only [buildForwardSlots, List.getElem?_eq_getElem hc, List.getElem?_eq_getElem hn,
      List.map_cons, List.pmap]
    exact congrArg (entries[curr].blossom :: ·) ih

private theorem buildBackwardSlots_map_sub (entries : List (ForestEntry n))
    (fallback : CycleEdge n) :
    ∀ (l : List ℕ) (hlt : ∀ k ∈ l, k < entries.length),
      (buildBackwardSlots entries fallback l).map BlossomSlot.sub =
        l.pmap (fun k hk => (entries[k]'hk).blossom) hlt
  | [], _ => rfl
  | curr :: rest, hlt => by
    have hc : curr < entries.length := hlt curr List.mem_cons_self
    have ih := buildBackwardSlots_map_sub entries fallback rest
      (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
    simp only [buildBackwardSlots, List.getElem?_eq_getElem hc, List.map_cons, List.pmap]
    exact congrArg (entries[curr].blossom :: ·) ih

private theorem buildForwardSlots_getElem {entries : List (ForestEntry n)} {endEdge : CycleEdge n} :
    ∀ (curr : ℕ) (rem : List ℕ) (hlt : ∀ k ∈ curr :: rem, k < entries.length),
      (buildForwardSlots entries endEdge curr rem).length = (curr :: rem).length ∧
      (∀ (t : ℕ) (ht : t < (curr :: rem).length),
        let slots := buildForwardSlots entries endEdge curr rem
        have hs : t < slots.length := by
          rw [show slots.length = (curr :: rem).length from
            (by simpa only [List.length_map, List.length_pmap] using
              congrArg List.length (buildForwardSlots_map_sub entries endEdge curr rem hlt))]
          exact ht
        (slots[t]'hs).sub = (entries[(curr :: rem)[t]'ht]'(hlt _ (List.getElem_mem ht))).blossom ∧
        (∀ ht1 : t + 1 < (curr :: rem).length,
          (slots[t]'hs).edge =
            match (entries[(curr :: rem)[t + 1]'ht1]'(hlt _ (List.getElem_mem ht1))).parentEdge with
            | some (a, b) => ⟨a, b⟩
            | none => endEdge) ∧
        (t + 1 = (curr :: rem).length → (slots[t]'hs).edge = endEdge))
  | curr, [], hlt => by
    have hc : curr < entries.length := hlt curr List.mem_cons_self
    refine ⟨by simp [buildForwardSlots, List.getElem?_eq_getElem hc], fun t ht => ?_⟩
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0
    simp only [buildForwardSlots, List.getElem?_eq_getElem hc, List.getElem_cons_zero,
      List.length_singleton]
    exact ⟨trivial, fun ht1 => by omega, fun _ => trivial⟩
  | curr, next :: rest, hlt => by
    have hc : curr < entries.length := hlt curr List.mem_cons_self
    have hn : next < entries.length := hlt next (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨hlen_ih, hget_ih⟩ :=
      buildForwardSlots_getElem (endEdge := endEdge) next rest
        (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
    refine ⟨by simp only [buildForwardSlots, List.getElem?_eq_getElem hc,
      List.getElem?_eq_getElem hn, List.length_cons, hlen_ih], fun t ht => ?_⟩
    match t with
    | 0 =>
      simp only [buildForwardSlots, List.getElem?_eq_getElem hc, List.getElem?_eq_getElem hn,
        List.getElem_cons_zero, List.getElem_cons_succ, List.length_cons]
      exact ⟨trivial, fun _ => trivial, fun h => by omega⟩
    | t + 1 =>
      have ht' : t < (next :: rest).length := by simp only [List.length_cons] at ht ⊢; omega
      obtain ⟨hsub, hedge, hend⟩ := hget_ih t ht'
      simp only [buildForwardSlots, List.getElem?_eq_getElem hc, List.getElem?_eq_getElem hn,
        List.getElem_cons_succ]
      exact ⟨hsub, fun ht1 => hedge (by simp only [List.length_cons] at ht1 ⊢; omega),
        fun hlast => hend (by simp only [List.length_cons] at hlast ⊢; omega)⟩

private theorem buildBackwardSlots_getElem {entries : List (ForestEntry n)}
    {fallback : CycleEdge n} :
    ∀ (l : List ℕ) (hlt : ∀ k ∈ l, k < entries.length),
      (buildBackwardSlots entries fallback l).length = l.length ∧
      (∀ (t : ℕ) (ht : t < l.length),
        let slots := buildBackwardSlots entries fallback l
        have hs : t < slots.length := by
          rw [show slots.length = l.length from
            (by simpa only [List.length_map, List.length_pmap] using
              congrArg List.length (buildBackwardSlots_map_sub entries fallback l hlt))]
          exact ht
        (slots[t]'hs).sub = (entries[l[t]'ht]'(hlt _ (List.getElem_mem ht))).blossom ∧
        (slots[t]'hs).edge =
          match (entries[l[t]'ht]'(hlt _ (List.getElem_mem ht))).parentEdge with
          | some (a, b) => ⟨b, a⟩
          | none => fallback)
  | [], _ => ⟨rfl, fun _ ht => by simp at ht⟩
  | curr :: rest, hlt => by
    have hc : curr < entries.length := hlt curr List.mem_cons_self
    obtain ⟨hlen_ih, hget_ih⟩ :=
      buildBackwardSlots_getElem (fallback := fallback) rest
        (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
    refine ⟨by simp only [buildBackwardSlots, List.getElem?_eq_getElem hc,
      List.length_cons, hlen_ih], fun t ht => ?_⟩
    match t with
    | 0 =>
      simp only [buildBackwardSlots, List.getElem?_eq_getElem hc, List.getElem_cons_zero]
      exact ⟨trivial, trivial⟩
    | t + 1 =>
      have ht' : t < rest.length := by simp at ht; omega
      simp only [buildBackwardSlots, List.getElem?_eq_getElem hc, List.getElem_cons_succ]
      exact hget_ih t ht'

private theorem mem_oddSlotEdges_imp_pair :
    ∀ {l : List (BlossomSlot (Blossom n) n)},
      ∀ e ∈ Blossom.oddSlotEdges l,
        ∃ (r : ℕ) (hr : 2 * r + 1 < l.length), e = l[2 * r].edge.toPair
  | [], _, he => by cases he
  | [_], _, he => by cases he
  | s₁ :: s₂ :: rest, e, he => by
    simp only [Blossom.oddSlotEdges, List.mem_cons] at he
    rcases he with rfl | hrest
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨r, hr, rfl⟩ := mem_oddSlotEdges_imp_pair e hrest
      refine ⟨r + 1, by simp; omega, ?_⟩
      simp [show 2 * (r + 1) = 2 * r + 2 by omega]

/-! ### Shared root-path suffix indexing and cycle specification -/

private theorem rootPath_suffix_getElem {c rem p : List ℕ}
    (heq : c ++ rem = p) (hc : 0 < c.length) :
    let lca := c[c.length - 1]'(by omega)
    (p[c.length - 1]'(by rw [← heq]; simp; omega) = lca) ∧
    (∀ (t : ℕ) (ht : t < rem.length),
      p[c.length + t]'(by rw [← heq]; simp; omega) = rem[t]'ht) ∧
    (∀ (t : ℕ) (ht : t < (lca :: rem).length),
      (lca :: rem)[t]'ht = p[c.length - 1 + t]'(by rw [← heq]; simp at ht ⊢; omega)) := by
  intro lca
  have hlca_p : p[c.length - 1]'(by rw [← heq]; simp; omega) = lca := by
    subst heq
    rw [List.getElem_append_left (by omega)]
  have hp_rem : ∀ (t : ℕ) (ht : t < rem.length),
      p[c.length + t]'(by rw [← heq]; simp; omega) = rem[t]'ht := fun t ht => by
    subst heq
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega
  refine ⟨hlca_p, hp_rem, fun t ht => ?_⟩
  match t with
  | 0 => simp [hlca_p]
  | t + 1 =>
    have ht' : t < rem.length := by simp at ht; omega
    have hidx : c.length - 1 + (t + 1) = c.length + t := by omega
    simp only [List.getElem_cons_succ, hidx, hp_rem t ht']

private theorem getElem_lca_cons_last {c rem p : List ℕ} {i : ℕ}
    (heq : c ++ rem = p) (hc : 0 < c.length) (hlast : p.getLast? = some i) :
    ((c[c.length - 1]'(by omega)) :: rem)[rem.length]'(by simp) = i := by
  rw [(rootPath_suffix_getElem heq hc).2.2]
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by rw [← heq]; simp; omega)
  have hlen : p.length = c.length + rem.length := by rw [← heq]; simp
  have hget := List.getLast?_eq_some_getLast hp_ne
  rw [hlast] at hget
  have hl := (Option.some.inj hget).symm
  rw [List.getLast_eq_getElem] at hl
  simpa only [hlen, show c.length - 1 + rem.length = c.length + rem.length - 1 by omega] using hl

private theorem rootPath_step_align_tight {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} (hsym : ∀ a b, δ a b = δ b a)
    {p : List ℕ} (hs : st.RootPathSpec δ hv p) {t : ℕ} (ht : t + 1 < p.length) :
    ∃ e, (st.entries[p[t + 1]]'(hs.lt_len _ (List.getElem_mem ht))).parentEdge = some e ∧
      e.1 ∈ (st.entries[p[t]]'(hs.lt_len _ (List.getElem_mem (by omega)))).blossom.verts ∧
      e.2 ∈ (st.entries[p[t + 1]]'(hs.lt_len _ (List.getElem_mem ht))).blossom.verts ∧
      (st.toDualState.toOddSetDual hv.isPart).edgeDual e = 2 * (δ e.1 e.2 : ℤ) := by
  by_cases hev : t % 2 = 0
  · exact hs.inner_step t ht hev
  · obtain ⟨he_par, he_pm⟩ := hs.outer_step t ht (by omega)
    refine ⟨_, he_par, Blossom.base_mem_verts _, Blossom.base_mem_verts _, ?_⟩
    rcases he_pm with hm | hm
    · exact hv.extTight _ hm
    · rw [OddSetDual.edgeDual_swap, hsym]
      exact hv.extTight _ hm

private theorem suffix_matched_in_rem {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} {c rem p : List ℕ} (heq : c ++ rem = p) (hs : st.RootPathSpec δ hv p)
    (hc_odd : c.length % 2 = 1) (hrem_ev : rem.length % 2 = 0) :
    ∀ k ∈ rem, ∃ hk : k < st.entries.length, st.entries[k].label ≠ .free ∧
      ∃ k' ∈ rem, ∃ hk' : k' < st.entries.length,
        PairMatched st.extMatch st.entries[k].blossom.base st.entries[k'].blossom.base := by
  have hrem_lt : ∀ k ∈ rem, k < st.entries.length :=
    fun k hk => hs.lt_len k (heq ▸ List.mem_append_right _ hk)
  have hp_rem := (rootPath_suffix_getElem heq (by omega)).2.1
  intro k hk
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hk
  have hlen : c.length + t < p.length := by rw [← heq]; simp; omega
  have hpt := hp_rem t ht
  refine ⟨hrem_lt _ hk, ?_, ?_⟩
  · by_cases htev : t % 2 = 0
    · have hl := hs.label_odd (c.length + t) hlen (by omega)
      simp only [hpt] at hl
      simp [hl]
    · have hl := hs.label_even (c.length + t) hlen (by omega)
      simp only [hpt] at hl
      simp [hl]
  · by_cases htev : t % 2 = 0
    · have ht1 : t + 1 < rem.length := by omega
      have hstep := (hs.outer_step (c.length + t) (by rw [← heq]; simp; omega) (by omega)).2
      have hpt1 := hp_rem (t + 1) ht1
      simp only [hpt, show c.length + t + 1 = c.length + (t + 1) by omega, hpt1] at hstep
      exact ⟨rem[t + 1]'ht1, List.getElem_mem ht1, hrem_lt _ (List.getElem_mem ht1), hstep⟩
    · have ht1 : t - 1 < rem.length := by omega
      have hstep := (hs.outer_step (c.length + (t - 1)) (by rw [← heq]; simp; omega) (by omega)).2
      have hpt1 := hp_rem (t - 1) ht1
      simp only [hpt1, show c.length + (t - 1) + 1 = c.length + t by omega, hpt] at hstep
      exact ⟨rem[t - 1]'ht1, List.getElem_mem ht1, hrem_lt _ (List.getElem_mem ht1), hstep.symm⟩

/-- Structural data for the odd cycle contracted by `st.contractStep i₁ i₂ u v`. -/
private structure ContractCycleSpec {δ : Fin n → Fin n → ℕ} (st : PhaseState n)
    (hv : st.Valid δ) (i₁ i₂ : ℕ) (u v : Fin n) where
  c : List ℕ
  r₁ : List ℕ
  r₂ : List ℕ
  hsp : splitCommonPrefix (rootPath st.entries i₁) (rootPath st.entries i₂) = (c, r₁, r₂)
  heq₁ : c ++ r₁ = rootPath st.entries i₁
  heq₂ : c ++ r₂ = rootPath st.entries i₂
  hs₁ : st.RootPathSpec δ hv (rootPath st.entries i₁)
  hs₂ : st.RootPathSpec δ hv (rootPath st.entries i₂)
  hlast₁ : (rootPath st.entries i₁).getLast? = some i₁
  hlast₂ : (rootPath st.entries i₂).getLast? = some i₂
  hc_pos : 0 < c.length
  lca : ℕ
  hlca_eq : c[c.length - 1]'(by omega) = lca
  hlca_last : c.getLast? = some lca
  hlca_lt : lca < st.entries.length
  hlca_out : st.entries[lca].label = .outer
  head : BlossomSlot (Blossom n) n
  tail : List (BlossomSlot (Blossom n) n)
  hslots_eq : buildForwardSlots st.entries ⟨u, v⟩ lca r₁ ++
      buildBackwardSlots st.entries ⟨u, v⟩ r₂.reverse = head :: tail
  hhead_sub : head.sub = st.entries[lca].blossom
  htail_ge2 : 2 ≤ tail.length
  hsub_valid : ∀ s ∈ head :: tail, s.sub.StructValid
  hsub_disj : (head :: tail).Pairwise fun s₁ s₂ => Disjoint s₁.sub.verts s₂.sub.verts
  hodd_matched : Blossom.OddSlotsMatched tail
  hdrop_lt : ∀ k ∈ r₁ ++ r₂, k < st.entries.length
  hmap_perm : ((head :: tail).map BlossomSlot.sub).Perm
      ((lca :: (r₁ ++ r₂)).pmap (fun k hk => (st.entries[k]'hk).blossom)
        (fun k hk => (List.mem_cons.mp hk).elim (· ▸ hlca_lt) (hdrop_lt k)))
  hep_odd_perm : (endpoints (Blossom.oddSlotEdges tail)).Perm
      ((r₁ ++ r₂).pmap (fun k hk => (st.entries[k]'hk).blossom.base) hdrop_lt)
  hpm_odd : ∀ e ∈ Blossom.oddSlotEdges tail, PairMatched st.extMatch e.1 e.2
  hgt_all : ∀ k ∈ r₁ ++ r₂, lca < k
  hdrop_nd : (r₁ ++ r₂).Nodup
  hdrop_matched : ∀ k ∈ r₁ ++ r₂, ∃ hk : k < st.entries.length, st.entries[k].label ≠ .free ∧
      ∃ k' ∈ r₁ ++ r₂, ∃ hk' : k' < st.entries.length,
        PairMatched st.extMatch st.entries[k].blossom.base st.entries[k'].blossom.base
  hex_inner : ∃ k ∈ r₁ ++ r₂, ∃ hk : k < st.entries.length, st.entries[k].label = .inner

private theorem contract_tailFwd_matched {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} {c r₁ p₁ : List ℕ} {lca : ℕ} {endEdge : CycleEdge n}
    (heq₁ : c ++ r₁ = p₁) (hs₁ : st.RootPathSpec δ hv p₁)
    (hc_odd : c.length % 2 = 1) (hr1_ev : r₁.length % 2 = 0)
    (hfwd_lt : ∀ k ∈ lca :: r₁, k < st.entries.length)
    {head : BlossomSlot (Blossom n) n} {tailFwd : List (BlossomSlot (Blossom n) n)}
    (hfwd_eq : buildForwardSlots st.entries endEdge lca r₁ = head :: tailFwd) :
    Blossom.OddSlotsMatched tailFwd ∧
    ∀ e ∈ Blossom.oddSlotEdges tailFwd, PairMatched st.extMatch e.1 e.2 := by
  obtain ⟨hfwd_len, hfwd_get⟩ :=
    buildForwardSlots_getElem (endEdge := endEdge) lca r₁ hfwd_lt
  have htail_len : tailFwd.length = r₁.length := by
    have h := congrArg List.length hfwd_eq
    rw [hfwd_len] at h
    simp only [List.length_cons] at h
    omega
  have hp1_rem := (rootPath_suffix_getElem heq₁ (by omega)).2.1
  have hpair : ∀ (r : ℕ) (hr : 2 * r + 1 < tailFwd.length),
      tailFwd[2 * r].edge.exitVert = tailFwd[2 * r].sub.base ∧
      tailFwd[2 * r].edge.nextEntry = tailFwd[2 * r + 1].sub.base ∧
      PairMatched st.extMatch tailFwd[2 * r].edge.exitVert tailFwd[2 * r].edge.nextEntry := by
    intro r hr
    have h1 : tailFwd[2 * r]'(by omega) =
        (buildForwardSlots st.entries endEdge lca r₁)[2 * r + 1]'(
          by rw [hfwd_eq]; simp; omega) := by
      simp [hfwd_eq]
    have h2 : tailFwd[2 * r + 1]'hr =
        (buildForwardSlots st.entries endEdge lca r₁)[2 * r + 2]'(
          by rw [hfwd_eq]; simp; omega) := by
      simp [hfwd_eq]
    rw [h1, h2]
    have hk1 : 2 * r + 1 < (lca :: r₁).length := by simp; omega
    have hk2 : 2 * r + 2 < (lca :: r₁).length := by simp; omega
    obtain ⟨hsub1, hedge1, _⟩ := hfwd_get (2 * r + 1) hk1
    obtain ⟨hsub2, _, _⟩ := hfwd_get (2 * r + 2) hk2
    rw [hsub1, hsub2, hedge1 hk2]
    have hstep_len : c.length + 2 * r + 1 < p₁.length := by rw [← heq₁]; simp at hk2 ⊢; omega
    obtain ⟨he_par, he_pm⟩ := hs₁.outer_step (c.length + 2 * r) hstep_len (by omega)
    have hidx1 : (lca :: r₁)[2 * r + 1]'hk1 = p₁[c.length + 2 * r]'(by omega) :=
      (hp1_rem (2 * r) (by omega)).symm
    have hidx2 : (lca :: r₁)[2 * r + 2]'hk2 = p₁[c.length + 2 * r + 1]'hstep_len :=
      (hp1_rem (2 * r + 1) (by omega)).symm.trans (by congr 1)
    simp only [hidx1, hidx2, he_par]
    exact ⟨trivial, trivial, he_pm⟩
  refine ⟨Blossom.oddSlotsMatched_iff_getElem.mpr
      ⟨Nat.even_iff.mpr (by omega), fun r hr => ⟨(hpair r hr).1, (hpair r hr).2.1⟩⟩,
    fun e he => ?_⟩
  obtain ⟨r, hr, rfl⟩ := mem_oddSlotEdges_imp_pair e he
  exact (hpair r hr).2.2

private theorem contract_bwd_matched {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} {c r₂ p₂ : List ℕ} {endEdge : CycleEdge n}
    (heq₂ : c ++ r₂ = p₂) (hs₂ : st.RootPathSpec δ hv p₂)
    (hc_odd : c.length % 2 = 1) (hr2_ev : r₂.length % 2 = 0)
    (hbwd_lt : ∀ k ∈ r₂.reverse, k < st.entries.length) :
    let bwd := buildBackwardSlots st.entries endEdge r₂.reverse
    Blossom.OddSlotsMatched bwd ∧
    ∀ e ∈ Blossom.oddSlotEdges bwd, PairMatched st.extMatch e.1 e.2 := by
  intro bwd
  obtain ⟨hbwd_len, hbwd_get⟩ := buildBackwardSlots_getElem (fallback := endEdge) r₂.reverse hbwd_lt
  have hbwd_len' : bwd.length = r₂.length := by simpa using hbwd_len
  have hp2_rem := (rootPath_suffix_getElem heq₂ (by omega)).2.1
  have hpair : ∀ (r : ℕ) (hr : 2 * r + 1 < bwd.length),
      bwd[2 * r].edge.exitVert = bwd[2 * r].sub.base ∧
      bwd[2 * r].edge.nextEntry = bwd[2 * r + 1].sub.base ∧
      PairMatched st.extMatch bwd[2 * r].edge.exitVert bwd[2 * r].edge.nextEntry := by
    intro r hr
    have hr_rev : 2 * r + 1 < r₂.reverse.length := by rw [← hbwd_len]; exact hr
    obtain ⟨hsub1, hedge1⟩ := hbwd_get (2 * r) (by omega)
    obtain ⟨hsub2, _⟩ := hbwd_get (2 * r + 1) hr_rev
    rw [hsub1, hsub2, hedge1]
    set q := r₂.length - 1 - (2 * r + 1)
    have hq1_lt : q + 1 < r₂.length := by omega
    have hrev1 : r₂.reverse[2 * r]'(by omega) = r₂[q + 1]'hq1_lt := by
      simp only [List.getElem_reverse]
      congr 1
      omega
    have hrev2 : r₂.reverse[2 * r + 1]'hr_rev = r₂[q]'(by omega) := by
      simp only [List.getElem_reverse]
      congr 1
    have hstep_len : c.length + q + 1 < p₂.length := by rw [← heq₂]; simp; omega
    obtain ⟨he_par, he_pm⟩ := hs₂.outer_step (c.length + q) hstep_len (by omega)
    have hp2_1 := hp2_rem q (by omega)
    have hp2_2' : r₂[q + 1]'hq1_lt = p₂[c.length + q + 1]'hstep_len :=
      (hp2_rem (q + 1) hq1_lt).symm.trans (by congr 1)
    simp only [hrev1, hrev2, hp2_2', ← hp2_1, he_par]
    exact ⟨trivial, trivial, he_pm.symm⟩
  refine ⟨Blossom.oddSlotsMatched_iff_getElem.mpr
      ⟨Nat.even_iff.mpr (by omega), fun r hr => ⟨(hpair r hr).1, (hpair r hr).2.1⟩⟩,
    fun e he => ?_⟩
  obtain ⟨r, hr, rfl⟩ := mem_oddSlotEdges_imp_pair e he
  exact (hpair r hr).2.2

private theorem oddSlotEdges_append_of_even :
    ∀ {l₁ l₂ : List (BlossomSlot (Blossom n) n)}, l₁.length % 2 = 0 →
      Blossom.oddSlotEdges (l₁ ++ l₂) = Blossom.oddSlotEdges l₁ ++ Blossom.oddSlotEdges l₂
  | [], _, _ => rfl
  | [_], _, hev => by simp at hev
  | s₁ :: s₂ :: rest, l₂, hev => by
    rw [List.cons_append, List.cons_append, Blossom.oddSlotEdges, Blossom.oddSlotEdges,
      oddSlotEdges_append_of_even (l₁ := rest) (l₂ := l₂)
        (by rw [List.length_cons, List.length_cons] at hev; omega),
      List.cons_append]

private theorem contract_cycle_spec {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < st.entries.length) (hi₂ : i₂ < st.entries.length)
    (ho₁ : st.entries[i₁].label = .outer) (ho₂ : st.entries[i₂].label = .outer)
    (hne : i₁ ≠ i₂)
    (hsame : (rootPath st.entries i₁).head? = (rootPath st.entries i₂).head?)
    (u v : Fin n) :
    Nonempty (ContractCycleSpec st hv i₁ i₂ u v) := by
  obtain ⟨hs₁, hlast₁, _⟩ := rootPath_outer_spec hv hi₁ ho₁
  obtain ⟨hs₂, hlast₂, _⟩ := rootPath_outer_spec hv hi₂ ho₂
  rcases hsp : splitCommonPrefix (rootPath st.entries i₁) (rootPath st.entries i₂) with ⟨c, r₁, r₂⟩
  obtain ⟨heq₁, heq₂, _⟩ := by
    simpa only [hsp] using splitCommonPrefix_spec (rootPath st.entries i₁) (rootPath st.entries i₂)
  obtain ⟨hne_c, hc_odd, hr1_ev, hr2_ev, hsum_pos, hdisj, hgt1, hgt2⟩ := by
    simpa only [hsp] using lca_spec hv hi₁ hi₂ ho₁ ho₂ hne hsame
  have hc_pos : 0 < c.length := List.length_pos_of_ne_nil hne_c
  have hlen₁ : (rootPath st.entries i₁).length = c.length + r₁.length := heq₁ ▸ List.length_append
  have hlen₂ : (rootPath st.entries i₂).length = c.length + r₂.length := heq₂ ▸ List.length_append
  set lca := c[c.length - 1]'(by omega)
  have hlca_mem_c : lca ∈ c := List.getElem_mem (by omega)
  obtain ⟨hlca_p1, hp1_rem, _⟩ := rootPath_suffix_getElem heq₁ hc_pos
  have hp2_rem := (rootPath_suffix_getElem heq₂ hc_pos).2.1
  have hlca_lt : lca < st.entries.length :=
    hs₁.lt_len lca (heq₁ ▸ List.mem_append_left _ hlca_mem_c)
  have hr1_lt : ∀ k ∈ r₁, k < st.entries.length :=
    fun k hk => hs₁.lt_len k (heq₁ ▸ List.mem_append_right _ hk)
  have hr2_lt : ∀ k ∈ r₂, k < st.entries.length :=
    fun k hk => hs₂.lt_len k (heq₂ ▸ List.mem_append_right _ hk)
  have hfwd_lt : ∀ k ∈ lca :: r₁, k < st.entries.length :=
    fun k hk => (List.mem_cons.mp hk).elim (· ▸ hlca_lt) (hr1_lt k)
  have hbwd_lt : ∀ k ∈ r₂.reverse, k < st.entries.length := fun k hk => hr2_lt k (by simpa using hk)
  have hdrop_lt : ∀ k ∈ r₁ ++ r₂, k < st.entries.length :=
    fun k hk => (List.mem_append.mp hk).elim (hr1_lt k) (hr2_lt k)
  have hgt_all : ∀ k ∈ r₁ ++ r₂, lca < k := fun k hk => (List.mem_append.mp hk).elim
    (fun h => hgt1 k h lca hlca_mem_c) (fun h => hgt2 k h lca hlca_mem_c)
  have hdrop_nd : (r₁ ++ r₂).Nodup := List.nodup_append.mpr
    ⟨(List.pairwise_append.mp (heq₁.symm ▸ hs₁.increasing)).2.1.imp Nat.ne_of_lt,
     (List.pairwise_append.mp (heq₂.symm ▸ hs₂.increasing)).2.1.imp Nat.ne_of_lt,
     fun a ha b hb h => hdisj ha (h ▸ hb)⟩
  set fwd := buildForwardSlots st.entries ⟨u, v⟩ lca r₁
  set bwd := buildBackwardSlots st.entries ⟨u, v⟩ r₂.reverse
  obtain ⟨hfwd_len, hfwd_get⟩ := buildForwardSlots_getElem (endEdge := ⟨u, v⟩) lca r₁ hfwd_lt
  obtain ⟨hbwd_len, _⟩ := buildBackwardSlots_getElem (fallback := ⟨u, v⟩) r₂.reverse hbwd_lt
  obtain ⟨head, tailFwd, hfwd_eq⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (by simp [fwd, hfwd_len] : 0 < fwd.length))
  set tail := tailFwd ++ bwd
  have hslots_eq : fwd ++ bwd = head :: tail := hfwd_eq ▸ rfl
  have htailFwd_len : tailFwd.length = r₁.length := by simpa [fwd, hfwd_eq] using hfwd_len
  have htail_len : tail.length = r₁.length + r₂.length := by
    simp [tail, bwd, htailFwd_len, hbwd_len]
  have hmap_slots : (head :: tail).map BlossomSlot.sub =
      (lca :: (r₁ ++ r₂.reverse)).pmap (fun k hk => (st.entries[k]'hk).blossom)
        (fun k hk => (List.mem_cons.mp hk).elim (· ▸ hlca_lt)
          (fun h => (List.mem_append.mp h).elim (hr1_lt k) (hbwd_lt k))) := by
    rw [← hslots_eq, List.map_append, buildForwardSlots_map_sub _ _ lca r₁ hfwd_lt,
      buildBackwardSlots_map_sub _ _ r₂.reverse hbwd_lt]
    simp [List.pmap_append]
  have hperm_idx : (lca :: (r₁ ++ r₂.reverse)).Perm (lca :: (r₁ ++ r₂)) :=
    ((List.reverse_perm r₂).append_left r₁).cons lca
  have hsub_disj : (head :: tail).Pairwise fun s₁ s₂ => Disjoint s₁.sub.verts s₂.sub.verts := by
    refine (List.pairwise_map (R := fun b₁ b₂ : Blossom n => Disjoint b₁.verts b₂.verts)
      (f := BlossomSlot.sub)).mp ?_
    rw [hmap_slots, List.pairwise_iff_getElem]
    have hnd_rev := hperm_idx.nodup_iff.mpr
      (List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl lca (hgt_all lca h), hdrop_nd⟩)
    intro a b ha hb hab
    simp only [List.length_pmap, List.getElem_pmap] at ha hb ⊢
    exact (Nat.lt_or_gt_of_ne (List.pairwise_iff_getElem.mp hnd_rev a b ha hb hab)).elim
      (List.pairwise_iff_getElem.mp hv.pairwise_disjoint _ _ _ _)
      fun h => (List.pairwise_iff_getElem.mp hv.pairwise_disjoint _ _ _ _ h).symm
  obtain ⟨hm_fwd, hpm_fwd⟩ := contract_tailFwd_matched heq₁ hs₁ hc_odd hr1_ev hfwd_lt hfwd_eq
  obtain ⟨hm_bwd, hpm_bwd⟩ := contract_bwd_matched heq₂ hs₂ hc_odd hr2_ev hbwd_lt
  have hep_odd_perm : (endpoints (Blossom.oddSlotEdges tail)).Perm
      ((r₁ ++ r₂).pmap (fun k hk => (st.entries[k]'hk).blossom.base) hdrop_lt) := by
    have hts := congrArg List.tail hmap_slots
    simp only [List.map_cons, List.tail_cons, List.pmap] at hts
    rw [Blossom.endpoints_oddSlotEdges (hm_fwd.append hm_bwd),
      show (tail.map fun s => s.sub.base) = (tail.map BlossomSlot.sub).map Blossom.base from
        by simp [List.map_map, Function.comp_def], hts, List.map_pmap]
    exact ((List.reverse_perm r₂).append_left r₁).pmap _
  exact ⟨⟨c, r₁, r₂, hsp, heq₁, heq₂, hs₁, hs₂, hlast₁, hlast₂, hc_pos, lca, rfl,
    (List.getLast?_eq_some_getLast hne_c).trans (congrArg some (List.getLast_eq_getElem hne_c)),
    hlca_lt, by simpa only [hlca_p1] using hs₁.label_even (c.length - 1) (by omega) (by omega),
    head, tail, hslots_eq,
    (by simp [hfwd_eq] : fwd[0]'(by simp [hfwd_eq]) = head) ▸ (hfwd_get 0 (by simp)).1, by omega,
    fun s hs => let ⟨_, _, hkb⟩ := List.mem_pmap.mp (hmap_slots ▸ List.mem_map_of_mem hs)
      hkb ▸ hv.entry_structValid (List.getElem_mem _),
    hsub_disj, hm_fwd.append hm_bwd, hdrop_lt,
    hmap_slots ▸ hperm_idx.pmap _, hep_odd_perm,
    fun e he => (List.mem_append.mp
      (oddSlotEdges_append_of_even (l₁ := tailFwd) (by omega) ▸ he)).elim (hpm_fwd e) (hpm_bwd e),
    hgt_all, hdrop_nd,
    fun k hk => (List.mem_append.mp hk).elim
      (fun h => let ⟨a, b, k', m, d, e⟩ := suffix_matched_in_rem heq₁ hs₁ hc_odd hr1_ev k h
        ⟨a, b, k', List.mem_append_left _ m, d, e⟩)
      (fun h => let ⟨a, b, k', m, d, e⟩ := suffix_matched_in_rem heq₂ hs₂ hc_odd hr2_ev k h
        ⟨a, b, k', List.mem_append_right _ m, d, e⟩),
    if h1 : 0 < r₁.length then
      ⟨r₁[0]'h1, List.mem_append_left _ (List.getElem_mem h1), hr1_lt _ (List.getElem_mem h1),
        by simpa only [hp1_rem 0 h1] using hs₁.label_odd (c.length + 0) (by omega) (by omega)⟩
    else
      ⟨r₂[0]'(by omega), List.mem_append_right _ (List.getElem_mem (by omega)),
        hr2_lt _ (List.getElem_mem (by omega)),
        by simpa only [hp2_rem 0 (by omega)] using
          hs₂.label_odd (c.length + 0) (by omega) (by omega)⟩⟩⟩

/-! ### Ring alignment and tightness for the contracted blossom -/

private theorem getElem_mod_eq {α : Type*} {l : List α} {k : ℕ}
    (hl : 0 < l.length) (j : ℕ) (hj : j < l.length) (hmod : k % l.length = j) :
    l[k % l.length]'(Nat.mod_lt _ hl) = l[j]'hj := by
  congr 1

private theorem contract_ring_align_tight_fwd {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} (hsym : ∀ a b, δ a b = δ b a)
    {i₁ i₂ : ℕ} {u v : Fin n} (hcs : ContractCycleSpec st hv i₁ i₂ u v)
    (hfwd_lt : ∀ k ∈ hcs.lca :: hcs.r₁, k < st.entries.length)
    {k : ℕ} (hk : k < (hcs.head :: hcs.tail).length)
    (hk_fwd : k + 1 < (buildForwardSlots st.entries ⟨u, v⟩ hcs.lca hcs.r₁).length) :
    let next := (hcs.head :: hcs.tail)[(k + 1) % (hcs.head :: hcs.tail).length]'(
      Nat.mod_lt _ (by simp))
    (hcs.head :: hcs.tail)[k].edge.exitVert ∈ (hcs.head :: hcs.tail)[k].sub.verts ∧
    (hcs.head :: hcs.tail)[k].edge.nextEntry ∈ next.sub.verts ∧
    (st.toDualState.toOddSetDual hv.isPart).edgeDual (hcs.head :: hcs.tail)[k].edge.toPair =
      2 * (δ (hcs.head :: hcs.tail)[k].edge.exitVert
        (hcs.head :: hcs.tail)[k].edge.nextEntry : ℤ) := by
  set fwd := buildForwardSlots st.entries ⟨u, v⟩ hcs.lca hcs.r₁
  obtain ⟨hfwd_len, hfwd_get⟩ :=
    buildForwardSlots_getElem (endEdge := ⟨u, v⟩) hcs.lca hcs.r₁ hfwd_lt
  have hfwd_l : fwd.length = (hcs.lca :: hcs.r₁).length := hfwd_len
  have hring_l : (hcs.head :: hcs.tail).length = fwd.length +
      (buildBackwardSlots st.entries ⟨u, v⟩ hcs.r₂.reverse).length := by
    rw [← hcs.hslots_eq, List.length_append]
  have hsl : fwd ++ buildBackwardSlots st.entries ⟨u, v⟩ hcs.r₂.reverse = hcs.head :: hcs.tail :=
    hcs.hslots_eq
  have hg1 : (hcs.head :: hcs.tail)[k]'hk = fwd[k]'(by omega) := by
    simp only [← hsl, List.getElem_append_left (by omega : k < fwd.length)]
  have hg2 : (hcs.head :: hcs.tail)[(k + 1) % (hcs.head :: hcs.tail).length]'(
      Nat.mod_lt _ (by simp)) = fwd[k + 1]'hk_fwd := by
    rw [getElem_mod_eq (by simp) (k + 1) (by omega) (Nat.mod_eq_of_lt (by omega))]
    simp only [← hsl, List.getElem_append_left hk_fwd]
  dsimp only
  rw [hg1, hg2]
  have hk1 : k < (hcs.lca :: hcs.r₁).length := by omega
  have hk2 : k + 1 < (hcs.lca :: hcs.r₁).length := by omega
  obtain ⟨hsub_k, hedge_k, _⟩ := hfwd_get k hk1
  obtain ⟨hsub_k1, _, _⟩ := hfwd_get (k + 1) hk2
  rw [hsub_k, hsub_k1, hedge_k hk2]
  have hget_p := (rootPath_suffix_getElem hcs.heq₁ hcs.hc_pos).2.2
  have hstep_len : hcs.c.length - 1 + k + 1 < (rootPath st.entries i₁).length := by
    have := hcs.hc_pos
    rw [← hcs.heq₁]
    simp at hk2 ⊢
    omega
  obtain ⟨e, he_par, he1, he2, het⟩ := rootPath_step_align_tight hsym hcs.hs₁ hstep_len
  have h1 : (hcs.lca :: hcs.r₁)[k]'hk1 =
      (rootPath st.entries i₁)[hcs.c.length - 1 + k]'(by omega) := by
    simpa only [hcs.hlca_eq] using hget_p k (by simpa only [hcs.hlca_eq] using hk1)
  have h2 : (hcs.lca :: hcs.r₁)[k + 1]'hk2 =
      (rootPath st.entries i₁)[hcs.c.length - 1 + k + 1]'hstep_len := by
    simpa only [hcs.hlca_eq, Nat.add_assoc] using
      hget_p (k + 1) (by simpa only [hcs.hlca_eq] using hk2)
  simp only [h1, h2, he_par]
  exact ⟨he1, he2, het⟩

private theorem contract_ring_align_tight_bwd {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} (hsym : ∀ a b, δ a b = δ b a)
    {i₁ i₂ : ℕ} {u v : Fin n} (hcs : ContractCycleSpec st hv i₁ i₂ u v)
    (hr2_lt : ∀ k ∈ hcs.r₂, k < st.entries.length)
    {k : ℕ} (hk : k < (hcs.head :: hcs.tail).length)
    (hk_ge : (buildForwardSlots st.entries ⟨u, v⟩ hcs.lca hcs.r₁).length ≤ k) :
    let next := (hcs.head :: hcs.tail)[(k + 1) % (hcs.head :: hcs.tail).length]'(
      Nat.mod_lt _ (by simp))
    (hcs.head :: hcs.tail)[k].edge.exitVert ∈ (hcs.head :: hcs.tail)[k].sub.verts ∧
    (hcs.head :: hcs.tail)[k].edge.nextEntry ∈ next.sub.verts ∧
    (st.toDualState.toOddSetDual hv.isPart).edgeDual (hcs.head :: hcs.tail)[k].edge.toPair =
      2 * (δ (hcs.head :: hcs.tail)[k].edge.exitVert
        (hcs.head :: hcs.tail)[k].edge.nextEntry : ℤ) := by
  have hbwd_lt : ∀ m ∈ hcs.r₂.reverse, m < st.entries.length :=
    fun m hm => hr2_lt m (List.mem_reverse.mp hm)
  set fwd := buildForwardSlots st.entries ⟨u, v⟩ hcs.lca hcs.r₁
  set bwd := buildBackwardSlots st.entries ⟨u, v⟩ hcs.r₂.reverse
  obtain ⟨hbwd_len, hbwd_get⟩ :=
    buildBackwardSlots_getElem (fallback := ⟨u, v⟩) hcs.r₂.reverse hbwd_lt
  have hbwd_l : bwd.length = hcs.r₂.reverse.length := hbwd_len
  have hbwd_l' : bwd.length = hcs.r₂.length := by simpa using hbwd_l
  have hring_len : (hcs.head :: hcs.tail).length = fwd.length + bwd.length := by
    rw [← hcs.hslots_eq, List.length_append]
  set t := k - fwd.length
  have ht_lt : t < bwd.length := by omega
  have ht_r2 : t < hcs.r₂.reverse.length := by omega
  have hsl : fwd ++ bwd = hcs.head :: hcs.tail := hcs.hslots_eq
  have hget_k : (hcs.head :: hcs.tail)[k]'hk = bwd[t]'ht_lt := by
    simp only [← hsl, List.getElem_append_right hk_ge]
    rfl
  dsimp only
  rw [hget_k]
  obtain ⟨hsub_t, hedge_t⟩ := hbwd_get t ht_r2
  rw [hsub_t, hedge_t]
  set q := hcs.r₂.length - 1 - t
  have hq_lt : q < hcs.r₂.length := by omega
  have hq_cons : q < (hcs.lca :: hcs.r₂).length := by simp only [List.length_cons]; omega
  have hq_mem_lt : (hcs.lca :: hcs.r₂)[q]'hq_cons < st.entries.length :=
    (List.mem_cons.mp (List.getElem_mem hq_cons)).elim (fun h => h.symm ▸ hcs.hlca_lt) (hr2_lt _)
  have hnext_sub :
      ((hcs.head :: hcs.tail)[(k + 1) % (hcs.head :: hcs.tail).length]'(
        Nat.mod_lt _ (by simp))).sub =
        (st.entries[(hcs.lca :: hcs.r₂)[q]'hq_cons]'hq_mem_lt).blossom := by
    by_cases ht_last : t + 1 < bwd.length
    · rw [getElem_mod_eq (by simp) (fwd.length + (t + 1)) (by omega)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      have hgn : (hcs.head :: hcs.tail)[fwd.length + (t + 1)]'(by omega) = bwd[t + 1]'ht_last := by
        simp only [← hsl,
          List.getElem_append_right (by omega : fwd.length ≤ fwd.length + (t + 1)),
          Nat.add_sub_cancel_left]
      rw [hgn, (hbwd_get (t + 1) (by omega)).1]
      have hrev_t1 : hcs.r₂.reverse[t + 1]'(by omega) = (hcs.lca :: hcs.r₂)[q]'hq_cons := by
        simp only [List.getElem_reverse]
        have hq_eq : q = hcs.r₂.length - 1 - (t + 1) + 1 := by omega
        simp [hq_eq]
      simp only [hrev_t1]
    · rw [getElem_mod_eq (by simp) 0 (by simp)
        (by rw [show k + 1 = (hcs.head :: hcs.tail).length by omega, Nat.mod_self])]
      rw [List.getElem_cons_zero, hcs.hhead_sub]
      simp only [show q = 0 by omega, List.getElem_cons_zero]
  rw [hnext_sub]
  obtain ⟨_, hp2_rem, hlca_r2⟩ := rootPath_suffix_getElem hcs.heq₂ hcs.hc_pos
  have hc_pos := hcs.hc_pos
  have hstep_len : hcs.c.length - 1 + q + 1 < (rootPath st.entries i₂).length := by
    rw [← hcs.heq₂, List.length_append]; omega
  obtain ⟨e, he_par, he1, he2, het⟩ := rootPath_step_align_tight hsym hcs.hs₂ hstep_len
  have hrev_t : hcs.r₂.reverse[t]'ht_r2 = hcs.r₂[q]'hq_lt := by
    simp only [List.getElem_reverse]; congr 1
  have hp2_par : (hcs.lca :: hcs.r₂)[q]'hq_cons =
      (rootPath st.entries i₂)[hcs.c.length - 1 + q]'(by omega) := by
    simpa only [hcs.hlca_eq] using hlca_r2 q (by simpa only [hcs.hlca_eq] using hq_cons)
  have hp2_ch : hcs.r₂[q]'hq_lt =
      (rootPath st.entries i₂)[hcs.c.length - 1 + q + 1]'hstep_len :=
    (hp2_rem q hq_lt).symm.trans (by congr 1; omega)
  simp only [hrev_t, hp2_par, hp2_ch, he_par]
  exact ⟨he2, he1, by rw [CycleEdge.toPair, OddSetDual.edgeDual_swap, hsym]; exact het⟩

private theorem contract_blossom_valid_and_tight {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} (hsym : ∀ a b, δ a b = δ b a)
    {i₁ i₂ : ℕ} {u v : Fin n} (hu : u ∈ st.entries[i₁]?.elim ∅ (fun fe => fe.blossom.verts))
    (hv_m : v ∈ st.entries[i₂]?.elim ∅ (fun fe => fe.blossom.verts))
    (htight_uv : (st.toDualState.toOddSetDual hv.isPart).edgeDual (u, v) = 2 * (δ u v : ℤ))
    (hcs : ContractCycleSpec st hv i₁ i₂ u v)
    (hi₁ : i₁ < st.entries.length) (hi₂ : i₂ < st.entries.length) :
    (Blossom.node 0 hcs.head hcs.tail).StructValid ∧
    (∀ e ∈ (Blossom.node 0 hcs.head hcs.tail).allEdges,
      (st.toDualState.toOddSetDual hv.isPart).edgeDual e = 2 * (δ e.1 e.2 : ℤ)) := by
  simp only [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
    Option.elim_some] at hu hv_m
  have hfwd_lt : ∀ k ∈ hcs.lca :: hcs.r₁, k < st.entries.length :=
    fun k hk => (List.mem_cons.mp hk).elim (· ▸ hcs.hlca_lt)
      (fun h => hcs.hdrop_lt k (List.mem_append_left _ h))
  have hr2_lt : ∀ k ∈ hcs.r₂, k < st.entries.length :=
    fun k hk => hcs.hdrop_lt k (List.mem_append_right _ hk)
  have hbwd_lt : ∀ k ∈ hcs.r₂.reverse, k < st.entries.length :=
    fun k hk => hr2_lt k (List.mem_reverse.mp hk)
  set fwd := buildForwardSlots st.entries ⟨u, v⟩ hcs.lca hcs.r₁
  set bwd := buildBackwardSlots st.entries ⟨u, v⟩ hcs.r₂.reverse
  obtain ⟨hfwd_len, hfwd_get⟩ :=
    buildForwardSlots_getElem (endEdge := ⟨u, v⟩) hcs.lca hcs.r₁ hfwd_lt
  obtain ⟨hbwd_len, hbwd_get⟩ :=
    buildBackwardSlots_getElem (fallback := ⟨u, v⟩) hcs.r₂.reverse hbwd_lt
  have hfwd_l : fwd.length = hcs.r₁.length + 1 := by simpa using hfwd_len
  have hbwd_l : bwd.length = hcs.r₂.length := by simpa using hbwd_len
  have hsl : fwd ++ bwd = hcs.head :: hcs.tail := hcs.hslots_eq
  have hring : ∀ (k : ℕ) (hk : k < (hcs.head :: hcs.tail).length),
      let next := (hcs.head :: hcs.tail)[(k + 1) % (hcs.head :: hcs.tail).length]'(
        Nat.mod_lt _ (by simp))
      (hcs.head :: hcs.tail)[k].edge.exitVert ∈ (hcs.head :: hcs.tail)[k].sub.verts ∧
      (hcs.head :: hcs.tail)[k].edge.nextEntry ∈ next.sub.verts ∧
      (st.toDualState.toOddSetDual hv.isPart).edgeDual (hcs.head :: hcs.tail)[k].edge.toPair =
        2 * (δ (hcs.head :: hcs.tail)[k].edge.exitVert
          (hcs.head :: hcs.tail)[k].edge.nextEntry : ℤ) := by
    intro k hk
    by_cases hk_fwd : k + 1 < fwd.length
    · exact contract_ring_align_tight_fwd hsym hcs hfwd_lt hk hk_fwd
    · by_cases hk_bridge : k + 1 = fwd.length
      · have hring_len : (hcs.head :: hcs.tail).length = fwd.length + bwd.length := by
          rw [← hsl, List.length_append]
        have hg_k : (hcs.head :: hcs.tail)[k]'hk = fwd[k]'(by omega) := by
          simp only [← hsl, List.getElem_append_left (by omega : k < fwd.length)]
        obtain ⟨hsub_k, _, hend_k⟩ := hfwd_get k (by simp; omega)
        have hki1 : (hcs.lca :: hcs.r₁)[k]'(by simp; omega) = i₁ := by
          have hk_eq : k = hcs.r₁.length := by omega
          simpa only [hk_eq, ← hcs.hlca_eq] using
            getElem_lca_cons_last hcs.heq₁ hcs.hc_pos hcs.hlast₁
        have hi2_last := getElem_lca_cons_last hcs.heq₂ hcs.hc_pos hcs.hlast₂
        have hnext_i2 :
            ((hcs.head :: hcs.tail)[(k + 1) % (hcs.head :: hcs.tail).length]'(
              Nat.mod_lt _ (by simp))).sub = st.entries[i₂].blossom := by
          by_cases hr2_nil : hcs.r₂.length = 0
          · rw [getElem_mod_eq (by simp) 0 (by simp)
              (by rw [show k + 1 = (hcs.head :: hcs.tail).length by omega, Nat.mod_self]),
              List.getElem_cons_zero, hcs.hhead_sub]
            simp only [show hcs.lca = i₂ by
              simpa only [hr2_nil, List.getElem_cons_zero, hcs.hlca_eq] using hi2_last]
          · rw [getElem_mod_eq (by simp) fwd.length (by omega)
              (by rw [hk_bridge, Nat.mod_eq_of_lt (by omega)])]
            have hgn : (hcs.head :: hcs.tail)[fwd.length]'(by omega) = bwd[0]'(by omega) := by
              simp only [← hsl, List.getElem_append_right le_rfl, Nat.sub_self]
            rw [hgn, (hbwd_get 0 (by simp; omega)).1]
            have hrev0 : hcs.r₂.reverse[0]'(by simp; omega) = i₂ := by
              have hc_pos := hcs.hc_pos
              simp only [List.getElem_reverse]
              have h1 : (hcs.c[hcs.c.length - 1]'(by omega) :: hcs.r₂)[hcs.r₂.length]'(by simp) =
                  (hcs.c[hcs.c.length - 1]'(by omega) :: hcs.r₂)[(hcs.r₂.length - 1 - 0) + 1]'(
                    by simp; omega) := by congr 1; omega
              exact h1.symm.trans hi2_last
            simp only [hrev0]
        dsimp only
        rw [hg_k, hsub_k, hend_k (by simp; omega), hnext_i2]
        simp only [CycleEdge.toPair, hki1]
        exact ⟨hu, hv_m, htight_uv⟩
      · exact contract_ring_align_tight_bwd hsym hcs hr2_lt hk (by change fwd.length ≤ k; omega)
  refine ⟨(Blossom.structValid_node_iff 0 hcs.head hcs.tail).mpr
    ⟨hcs.htail_ge2, hcs.hsub_valid, hcs.hsub_disj,
      fun k hk => ⟨(hring k hk).1, (hring k hk).2.1⟩, hcs.hodd_matched⟩, fun e he => ?_⟩
  rw [Blossom.allEdges_node, List.mem_append] at he
  rcases he with hsub | hring_m
  · obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp hsub
    obtain ⟨k, hk_lt, hkb⟩ := List.mem_pmap.mp (hcs.hmap_perm.subset (List.mem_map_of_mem hs))
    have hk' : k < st.entries.length :=
      (List.mem_cons.mp hk_lt).elim (· ▸ hcs.hlca_lt) (hcs.hdrop_lt k)
    exact hv.blossomTight (st.entries[k]'hk') (List.getElem_mem hk') e (hkb ▸ hes)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hring_m
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
    exact (hring k hk).2.2

/-! ### Entries partition, index order-embedding, and shared step setup -/

private theorem contract_entries_perm_new {st : PhaseState n} {lca : ℕ}
    (hlca_lt : lca < st.entries.length) {dropSet : List ℕ} (bNew : Blossom n) :
    (st.entries.zipIdx.filterMap fun p =>
      if p.2 = lca then some (⟨bNew, .outer, p.1.parentEdge⟩ : ForestEntry n)
      else if p.2 ∈ dropSet then none
      else some p.1).Perm
    (⟨bNew, .outer, st.entries[lca].parentEdge⟩ ::
      st.entries.zipIdx.filterMap fun p =>
        if p.2 = lca ∨ p.2 ∈ dropSet then none else some p.1) := by
  classical
  let f : ForestEntry n × ℕ → Option (ForestEntry n) := fun p =>
    if p.2 = lca then some ⟨bNew, .outer, p.1.parentEdge⟩
    else if p.2 ∈ dropSet then none
    else some p.1
  have hnd_zip : st.entries.zipIdx.Nodup :=
    List.Nodup.of_map Prod.snd (by simpa only [List.zipIdx_map_snd] using List.nodup_range')
  have hmem : (st.entries[lca], lca) ∈ st.entries.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hlca_lt])
  have hperm := perm_cons_filterMap_filter_update_none st.entries.zipIdx hnd_zip f
    (st.entries[lca], lca) ⟨bNew, .outer, st.entries[lca].parentEdge⟩ hmem (by simp [f])
  have hfilt : (st.entries.zipIdx.filter (· != (st.entries[lca], lca))).filterMap
        (Function.update f (st.entries[lca], lca) none) =
      st.entries.zipIdx.filterMap fun p =>
        if p.2 = lca ∨ p.2 ∈ dropSet then none else some p.1 := by
    rw [List.filterMap_filter]
    refine List.filterMap_congr rfl fun p hp => ?_
    have hget := List.mem_zipIdx_iff_getElem?.mp hp
    by_cases hkl : p.2 = lca
    · have hp_eq : p = (st.entries[lca], lca) := by
        rw [hkl, List.getElem?_eq_getElem hlca_lt, Option.some.injEq] at hget
        exact Prod.ext hget.symm hkl
      simp [hp_eq]
    · have hp_ne : p ≠ (st.entries[lca], lca) := fun h => hkl (congrArg Prod.snd h)
      simp [f, hkl, Function.update_of_ne hp_ne, bne_iff_ne.mpr hp_ne]
  exact (hfilt ▸ hperm).symm

private theorem contract_entries_perm_orig {st : PhaseState n} {lca : ℕ}
    (hlca_lt : lca < st.entries.length)
    {dropSet : List ℕ} (hdrop_lt : ∀ k ∈ dropSet, k < st.entries.length)
    (hdrop_nd : dropSet.Nodup) (hlca_not : lca ∉ dropSet) :
    st.entries.Perm (st.entries[lca] ::
      (dropSet.pmap (fun k hk => st.entries[k]'hk) hdrop_lt ++
        st.entries.zipIdx.filterMap fun p =>
          if p.2 = lca ∨ p.2 ∈ dropSet then none else some p.1)) := by
  have hmem_zip : ∀ {p : ForestEntry n × ℕ},
      p ∈ st.entries.zipIdx ↔ ∃ h : p.2 < st.entries.length, st.entries[p.2]'h = p.1 := by
    intro p
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  have hnd_zip : st.entries.zipIdx.Nodup :=
    List.Nodup.of_map Prod.snd (by simpa only [List.zipIdx_map_snd] using List.nodup_range')
  set filt := st.entries.zipIdx.filter fun p => !(p.2 == lca || decide (p.2 ∈ dropSet))
  have hnd_rhs : ((st.entries[lca], lca) ::
      (dropSet.pmap (fun k hk => (st.entries[k]'hk, k)) hdrop_lt ++ filt)).Nodup := by
    refine List.Nodup.of_map Prod.snd ?_
    have hpmap_snd : (dropSet.pmap (fun k hk => (st.entries[k]'hk, k)) hdrop_lt).map Prod.snd =
        dropSet := by simp [List.map_pmap]
    simp only [List.map_cons, List.map_append, hpmap_snd, List.nodup_cons, List.mem_append, not_or,
      List.nodup_append]
    refine ⟨⟨hlca_not, fun hm => ?_⟩, hdrop_nd, ?_, fun a ha b hb hab => ?_⟩
    · obtain ⟨q, hq, hq2⟩ := List.mem_map.mp hm
      simp [filt, hq2] at hq
    · exact List.Nodup.map_on (fun p hp q hq hpq => by
        obtain ⟨_, hp1⟩ := hmem_zip.mp (List.mem_filter.mp hp).1
        obtain ⟨_, hq1⟩ := hmem_zip.mp (List.mem_filter.mp hq).1
        exact Prod.ext (hp1.symm.trans (by simpa only [hpq] using hq1)) hpq) (hnd_zip.filter _)
    · subst hab
      obtain ⟨q, hq, hq2⟩ := List.mem_map.mp hb
      simp [filt, hq2, ha] at hq
  have hzip_perm : st.entries.zipIdx.Perm
      ((st.entries[lca], lca) ::
        (dropSet.pmap (fun k hk => (st.entries[k]'hk, k)) hdrop_lt ++ filt)) := by
    rw [List.perm_ext_iff_of_nodup hnd_zip hnd_rhs]
    intro ⟨fe, k⟩
    simp only [List.mem_cons, List.mem_append, List.mem_pmap, List.mem_filter, filt,
      Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
      Prod.mk.injEq]
    constructor
    · intro hmem
      obtain ⟨hk_lt, hfe_eq⟩ := hmem_zip.mp hmem
      by_cases hkl : k = lca
      · subst hkl; exact Or.inl ⟨hfe_eq.symm, rfl⟩
      · by_cases hkd : k ∈ dropSet
        · exact Or.inr (Or.inl ⟨k, hkd, hfe_eq, rfl⟩)
        · exact Or.inr (Or.inr ⟨hmem, hkl, hkd⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨k', hk', h1, rfl⟩ | ⟨hmem, _, _⟩)
      · exact hmem_zip.mpr ⟨hlca_lt, rfl⟩
      · exact hmem_zip.mpr ⟨hdrop_lt k' hk', h1⟩
      · exact hmem
  have hfst_filt : filt.map Prod.fst =
      st.entries.zipIdx.filterMap fun p =>
        if p.2 = lca ∨ p.2 ∈ dropSet then none else some p.1 := by
    rw [← List.filterMap_eq_map, List.filterMap_filter]
    refine List.filterMap_congr rfl fun p _ => ?_
    by_cases h1 : p.2 = lca <;> by_cases h2 : p.2 ∈ dropSet <;> simp [h1, h2]
  simpa only [List.zipIdx_map_fst, List.map_cons, List.map_append, List.map_pmap, hfst_filt] using
    hzip_perm.map Prod.fst

private theorem contract_step_eq {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} {i₁ i₂ : ℕ} {u v : Fin n} (hcs : ContractCycleSpec st hv i₁ i₂ u v) :
    let bNew := Blossom.node 0 hcs.head hcs.tail
    let dropSet := hcs.r₁ ++ hcs.r₂
    st.contractStep i₁ i₂ u v =
      { vertexPot := st.vertexPot
        entries := st.entries.zipIdx.filterMap fun p =>
          if p.2 = hcs.lca then some ⟨bNew, .outer, p.1.parentEdge⟩
          else if p.2 ∈ dropSet then none
          else some p.1
        extMatch := removeMatchingEdges st.extMatch (Blossom.oddSlotEdges hcs.tail) } := by
  unfold contractStep
  rw [hcs.hsp]
  dsimp only
  rw [hcs.hlca_last]
  dsimp only
  rw [hcs.hslots_eq]

private theorem contract_nodup_oddSlotEdges {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} {i₁ i₂ : ℕ} {u v : Fin n} (hcs : ContractCycleSpec st hv i₁ i₂ u v) :
    (endpoints (Blossom.oddSlotEdges hcs.tail)).Nodup := by
  rw [hcs.hep_odd_perm.nodup_iff, List.nodup_iff_injective_getElem]
  intro ⟨a, ha⟩ ⟨b, hb⟩ heq
  simp only [List.length_pmap] at ha hb
  simp only [List.getElem_pmap] at heq
  have hidx_eq := hv.unique_entry_idx (hcs.hdrop_lt _ (List.getElem_mem ha))
    (hcs.hdrop_lt _ (List.getElem_mem hb)) (Blossom.base_mem_verts _)
    (heq ▸ Blossom.base_mem_verts _)
  exact Fin.ext (Fin.mk.inj
    (List.nodup_iff_injective_getElem.mp hcs.hdrop_nd (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hidx_eq))

private theorem contract_not_in_odd_of_not_drop {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} {i₁ i₂ : ℕ} {u v : Fin n} (hcs : ContractCycleSpec st hv i₁ i₂ u v)
    {k : ℕ} (hk : k < st.entries.length) (hnot : k ∉ hcs.r₁ ++ hcs.r₂) :
    st.entries[k].blossom.base ∉ endpoints (Blossom.oddSlotEdges hcs.tail) := by
  intro hmem_odd
  obtain ⟨k', hk', hbase_k'⟩ := List.mem_pmap.mp (hcs.hep_odd_perm.subset hmem_odd)
  have hk_eq := hv.unique_entry_idx hk (hcs.hdrop_lt k' hk') (Blossom.base_mem_verts _)
    (hbase_k' ▸ Blossom.base_mem_verts _)
  exact hnot (hk_eq ▸ hk')

/-! ### Main contraction theorems (`exposedCount`, `potential`, `Valid`) -/

/-- Contracting an odd alternating cycle preserves `exposedCount`. -/
theorem exposedCount_contractStep {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < st.entries.length) (hi₂ : i₂ < st.entries.length)
    (ho₁ : st.entries[i₁].label = .outer) (ho₂ : st.entries[i₂].label = .outer)
    (hne : i₁ ≠ i₂)
    (hsame : (rootPath st.entries i₁).head? = (rootPath st.entries i₂).head?)
    (u v : Fin n) :
    (st.contractStep i₁ i₂ u v).exposedCount = st.exposedCount := by
  obtain ⟨hcs⟩ := contract_cycle_spec hv hi₁ hi₂ ho₁ ho₂ hne hsame u v
  rw [contract_step_eq hcs]
  set dropSet := hcs.r₁ ++ hcs.r₂
  have hlca_not : hcs.lca ∉ dropSet := fun h => Nat.lt_irrefl hcs.lca (hcs.hgt_all hcs.lca h)
  set bNew := Blossom.node 0 hcs.head hcs.tail
  set kept := st.entries.zipIdx.filterMap fun p =>
    if p.2 = hcs.lca ∨ p.2 ∈ dropSet then none else some p.1
  have hperm_e' := contract_entries_perm_new hcs.hlca_lt (dropSet := dropSet) bNew
  have hperm_orig := contract_entries_perm_orig hcs.hlca_lt hcs.hdrop_lt hcs.hdrop_nd hlca_not
  have hep_rem := endpoints_removeMatchingEdges_perm (contract_nodup_oddSlotEdges hcs) hcs.hpm_odd
  have hlca_lt := hcs.hlca_lt
  have hbase_new : bNew.base = (st.entries[hcs.lca]'hlca_lt).blossom.base := by
    rw [Blossom.base_node, hcs.hhead_sub]
  have hmem_rem_of_not_drop : ∀ (k : ℕ) (hk : k < st.entries.length), k ∉ dropSet →
      (st.entries[k].blossom.base ∈
        endpoints (removeMatchingEdges st.extMatch (Blossom.oddSlotEdges hcs.tail)) ↔
       st.entries[k].blossom.base ∈ endpoints st.extMatch) := fun k hk hnot =>
    ⟨fun hm => hep_rem.subset (List.mem_append_right _ hm),
     fun hm => (List.mem_append.mp (hep_rem.symm.subset hm)).resolve_left
       (contract_not_in_odd_of_not_drop hcs hk hnot)⟩
  have hdrop_zero : (dropSet.pmap (fun k hk => st.entries[k]'hk) hcs.hdrop_lt).countP
      (fun fe => decide (fe.blossom.base ∉ endpoints st.extMatch)) = 0 := by
    rw [List.countP_eq_zero]
    intro fe hfe
    obtain ⟨k, hk, rfl⟩ := List.mem_pmap.mp hfe
    obtain ⟨_, _, _, _, _, hpm_k⟩ := hcs.hdrop_matched k hk
    simp [hpm_k.mem_endpoints_left]
  simp only [exposedCount]
  rw [hperm_e'.countP_eq, hperm_orig.countP_eq, List.countP_cons, List.countP_cons,
    List.countP_append, hdrop_zero, Nat.zero_add]
  have hkept_eq :
      kept.countP (fun fe => decide
        (fe.blossom.base ∉
          endpoints (removeMatchingEdges st.extMatch (Blossom.oddSlotEdges hcs.tail)))) =
      kept.countP (fun fe => decide (fe.blossom.base ∉ endpoints st.extMatch)) := by
    refine List.countP_congr fun fe hfe => ?_
    obtain ⟨⟨fe', k⟩, hmem_zip, hfm⟩ := List.mem_filterMap.mp hfe
    dsimp only at hfm
    by_cases hkd : k = hcs.lca ∨ k ∈ dropSet
    · simp [hkd] at hfm
    · simp only [hkd, ↓reduceIte, Option.some.injEq] at hfm
      subst hfm
      have hget := List.mem_zipIdx_iff_getElem?.mp hmem_zip
      rw [List.getElem?_eq_some_iff] at hget
      obtain ⟨hk_lt, hget_eq⟩ := hget
      dsimp only at hget_eq
      rw [← hget_eq]
      simp [hmem_rem_of_not_drop k hk_lt fun h => hkd (Or.inr h)]
  simp only [hbase_new, hmem_rem_of_not_drop hcs.lca hlca_lt hlca_not]
  change kept.countP _ + _ = kept.countP _ + _
  rw [hkept_eq]

/-- Contracting an odd alternating cycle strictly decreases `potential`: at least one `inner`
blossom on the cycle is absorbed into the new `outer` blossom, strictly increasing
`outerVertsCount` while `nonOuterNonTrivialCount` does not increase. -/
theorem potential_contractStep_lt {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < st.entries.length) (hi₂ : i₂ < st.entries.length)
    (ho₁ : st.entries[i₁].label = .outer) (ho₂ : st.entries[i₂].label = .outer)
    (hne : i₁ ≠ i₂)
    (hsame : (rootPath st.entries i₁).head? = (rootPath st.entries i₂).head?)
    (u v : Fin n) :
    (st.contractStep i₁ i₂ u v).potential < st.potential := by
  obtain ⟨hcs⟩ := contract_cycle_spec hv hi₁ hi₂ ho₁ ho₂ hne hsame u v
  rw [contract_step_eq hcs]
  let dropSet := hcs.r₁ ++ hcs.r₂
  have hlca_not : hcs.lca ∉ dropSet := fun h => Nat.lt_irrefl hcs.lca (hcs.hgt_all hcs.lca h)
  let bNew := Blossom.node 0 hcs.head hcs.tail
  let entries' := st.entries.zipIdx.filterMap fun p =>
    if p.2 = hcs.lca then some (⟨bNew, .outer, p.1.parentEdge⟩ : ForestEntry n)
    else if p.2 ∈ dropSet then none
    else some p.1
  have hperm_e' := contract_entries_perm_new hcs.hlca_lt (dropSet := dropSet) bNew
  have hperm_orig := contract_entries_perm_orig hcs.hlca_lt hcs.hdrop_lt hcs.hdrop_nd hlca_not
  have hlca_lt := hcs.hlca_lt
  let dropEntries := dropSet.pmap (fun k hk => st.entries[k]'hk) hcs.hdrop_lt
  have hbNew_card : bNew.verts.card =
      (st.entries[hcs.lca]'hlca_lt).blossom.verts.card +
        (dropEntries.map fun fe => fe.blossom.verts.card).sum := by
    have hcard_b : bNew.verts.card =
        ((hcs.head :: hcs.tail).map fun s => s.sub.verts.card).sum := by
      rw [Blossom.verts_node]
      simpa only [List.map_map, Function.comp_def] using
        Cslib.ForMathlib.Finset.card_foldr_union_of_pairwise (List.pairwise_map.mpr hcs.hsub_disj)
    have hdrop_map : (dropEntries.map fun fe => fe.blossom.verts.card) =
        (dropSet.pmap (fun k hk => (st.entries[k]'hk).blossom) hcs.hdrop_lt).map
          fun b => b.verts.card := by
      simp [dropEntries, List.map_pmap]
    rw [hcard_b]
    simpa only [List.map_map, Function.comp_def, List.pmap, List.map_cons, List.sum_cons,
      hdrop_map] using (hcs.hmap_perm.map fun b => b.verts.card).sum_eq
  obtain ⟨k_in, hk_in_mem, hk_in_lt, hk_in_lbl⟩ := hcs.hex_inner
  have houter_lt : st.outerVertsCount <
      (PhaseState.mk st.vertexPot entries'
        (removeMatchingEdges st.extMatch (Blossom.oddSlotEdges hcs.tail))).outerVertsCount := by
    simp only [outerVertsCount]
    rw [((hperm_e'.filter _).map _).sum_eq, ((hperm_orig.filter _).map _).sum_eq,
      List.filter_cons, List.filter_cons, List.filter_append]
    simp only [hcs.hlca_out, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, hbNew_card]
    have hkin_mem : st.entries[k_in] ∈ dropEntries := List.mem_pmap.mpr ⟨k_in, hk_in_mem, rfl⟩
    have hcard_pos : 0 < st.entries[k_in].blossom.verts.card :=
      Finset.card_pos.mpr ⟨st.entries[k_in].blossom.base, Blossom.base_mem_verts _⟩
    obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem hkin_mem
    have hperm_kin : dropEntries.Perm (st.entries[k_in] :: (l₁ ++ l₂)) := hl_eq ▸ List.perm_middle
    have hfilt_eq := ((hperm_kin.filter fun fe => fe.label == .outer).map
      fun fe => fe.blossom.verts.card).sum_eq
    have hsum_eq := (hperm_kin.map fun fe => fe.blossom.verts.card).sum_eq
    simp only [List.filter_cons, hk_in_lbl, beq_iff_eq, reduceCtorEq, ↓reduceIte,
      List.map_cons, List.sum_cons] at hfilt_eq hsum_eq
    have hsub_le : (((l₁ ++ l₂).filter fun fe => fe.label == .outer).map
        fun fe => fe.blossom.verts.card).sum ≤
        ((l₁ ++ l₂).map fun fe => fe.blossom.verts.card).sum :=
      (List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _
    dsimp only [dropEntries, dropSet] at hfilt_eq hsum_eq ⊢
    rw [hfilt_eq, hsum_eq]
    omega
  have houter'_le :
      (PhaseState.mk st.vertexPot entries'
        (removeMatchingEdges st.extMatch (Blossom.oddSlotEdges hcs.tail))).outerVertsCount ≤ n := by
    have htot := hv.sum_verts_card_eq
    rw [(hperm_orig.map _).sum_eq, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append] at htot
    have htot' : (entries'.map fun fe => fe.blossom.verts.card).sum = n := by
      rw [(hperm_e'.map _).sum_eq, List.map_cons, List.sum_cons, hbNew_card]
      dsimp only [dropEntries, dropSet] at htot ⊢
      omega
    exact ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans (le_of_eq htot')
  have hnt_le :
      (PhaseState.mk st.vertexPot entries'
        (removeMatchingEdges st.extMatch (Blossom.oddSlotEdges hcs.tail))).nonOuterNonTrivialCount ≤
      st.nonOuterNonTrivialCount := by
    simp only [nonOuterNonTrivialCount]
    rw [((hperm_e'.filter _).map _).sum_eq, ((hperm_orig.filter _).map _).sum_eq,
      List.filter_cons, List.filter_cons, List.filter_append]
    simp only [hcs.hlca_out, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.map_append,
      List.sum_append]
    dsimp only [dropSet]
    omega
  simp only [potential]
  dsimp only [entries', bNew, dropSet] at houter_lt houter'_le hnt_le ⊢
  omega

/-! ### Index-embedding and invariant helpers for `valid_contractStep` -/

private theorem contract_bNew_verts_iff {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} {i₁ i₂ : ℕ} {u v : Fin n} (hcs : ContractCycleSpec st hv i₁ i₂ u v)
    (x : Fin n) :
    x ∈ (Blossom.node 0 hcs.head hcs.tail).verts ↔
      x ∈ (st.entries[hcs.lca]'hcs.hlca_lt).blossom.verts ∨
        ∃ k, ∃ hk : k ∈ hcs.r₁ ++ hcs.r₂,
          x ∈ (st.entries[k]'(hcs.hdrop_lt k hk)).blossom.verts := by
  rw [Blossom.mem_verts_node_iff]
  constructor
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨k, hk, hkb⟩ := List.mem_pmap.mp (hcs.hmap_perm.subset (List.mem_map_of_mem hs))
    rcases List.mem_cons.mp hk with rfl | hkd
    · exact Or.inl (hkb ▸ hxs)
    · exact Or.inr ⟨k, hkd, hkb ▸ hxs⟩
  · rintro (hlca_x | ⟨k, hk, hkx⟩)
    · obtain ⟨s, hs, hsb⟩ := List.mem_map.mp
        (hcs.hmap_perm.symm.subset (List.mem_pmap.mpr ⟨hcs.lca, List.mem_cons_self, rfl⟩))
      exact ⟨s, hs, hsb ▸ hlca_x⟩
    · obtain ⟨s, hs, hsb⟩ := List.mem_map.mp
        (hcs.hmap_perm.symm.subset (List.mem_pmap.mpr ⟨k, List.mem_cons_of_mem _ hk, rfl⟩))
      exact ⟨s, hs, hsb ▸ hkx⟩

/-- Order-embedding from contracted `entries'` back into original `st.entries` indices, derived via
`List.sublist_iff_exists_fin_orderEmbedding_get_eq` on `st.entries.zipIdx.filter`. -/
private theorem contract_entries_orderEmbedding {st : PhaseState n} {lca : ℕ}
    {dropSet : List ℕ} (hlca_not : lca ∉ dropSet) (bNew : Blossom n) :
    let entries' := st.entries.zipIdx.filterMap fun p =>
      if p.2 = lca then some (⟨bNew, .outer, p.1.parentEdge⟩ : ForestEntry n)
      else if p.2 ∈ dropSet then none
      else some p.1
    ∃ emb : Fin entries'.length ↪o Fin st.entries.length,
      (∀ (pos : Fin entries'.length), (emb pos).val ∉ dropSet ∧
        entries'[pos.val] =
          if (emb pos).val = lca then ⟨bNew, .outer, st.entries[(emb pos).val].parentEdge⟩
          else st.entries[(emb pos).val]) ∧
      (∀ (k : Fin st.entries.length), k.val ∉ dropSet → ∃ pos, emb pos = k) := by
  intro entries'
  set filt := st.entries.zipIdx.filter fun p => decide (p.2 ∉ dropSet)
  let g : ForestEntry n × ℕ → ForestEntry n := fun p =>
    if p.2 = lca then ⟨bNew, .outer, p.1.parentEdge⟩ else p.1
  have hentries_eq : entries' = filt.map g := by
    rw [← List.filterMap_eq_map, List.filterMap_filter]
    refine List.filterMap_congr rfl fun p _ => ?_
    by_cases hkl : p.2 = lca
    · simp [g, hkl, hlca_not]
    · by_cases hkd : p.2 ∈ dropSet <;> simp [g, hkl, hkd]
  have hlen_f : filt.length = entries'.length := by rw [hentries_eq, List.length_map]
  obtain ⟨emb0, hemb0⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp
    (List.filter_sublist (l := st.entries.zipIdx) (p := fun p => decide (p.2 ∉ dropSet)))
  let emb : Fin entries'.length ↪o Fin st.entries.length :=
    OrderEmbedding.ofStrictMono
      (fun pos => ⟨(emb0 ⟨pos.val, hlen_f.symm ▸ pos.isLt⟩).val,
        Nat.lt_of_lt_of_eq (emb0 ⟨pos.val, hlen_f.symm ▸ pos.isLt⟩).isLt List.length_zipIdx⟩)
      (fun a b hab => emb0.lt_iff_lt.mpr hab)
  refine ⟨emb, fun pos => ?_, fun k hk => ?_⟩
  · have hpos_f : pos.val < filt.length := hlen_f.symm ▸ pos.isLt
    have hget_f : filt[pos.val]'hpos_f =
        st.entries.zipIdx[(emb pos).val]'(List.length_zipIdx.symm ▸ (emb pos).isLt) := by
      have h := hemb0 ⟨pos.val, hpos_f⟩
      simp only [List.get_eq_getElem] at h
      exact h
    have hpair : st.entries.zipIdx[(emb pos).val]'(List.length_zipIdx.symm ▸ (emb pos).isLt) =
        (st.entries[(emb pos).val], (emb pos).val) := by simp [List.getElem_zipIdx]
    have hnot_d : (emb pos).val ∉ dropSet := by
      have h := (List.mem_filter.mp (List.getElem_mem hpos_f)).2
      rw [hget_f, hpair] at h
      exact of_decide_eq_true h
    refine ⟨hnot_d, ?_⟩
    have hget_e : entries'[pos.val] = g (filt[pos.val]'hpos_f) := by
      simp only [hentries_eq, List.getElem_map]
    rw [hget_e, hget_f, hpair]
  · have hmem_f : (st.entries[k.val], k.val) ∈ filt :=
      List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr (by simp), decide_eq_true hk⟩
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem_f
    refine ⟨⟨j, hlen_f ▸ hj⟩, Fin.ext ?_⟩
    have hget_f : filt[j]'hj =
        st.entries.zipIdx[(emb ⟨j, hlen_f ▸ hj⟩).val]'(List.length_zipIdx.symm ▸ (emb _).isLt) := by
      have h := hemb0 ⟨j, hj⟩
      simp only [List.get_eq_getElem] at h
      exact h
    rw [hj_eq, List.getElem_zipIdx] at hget_f
    simpa using (Prod.mk.inj hget_f).2.symm

private theorem contract_emb_props {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} {i₁ i₂ : ℕ} {u v : Fin n} (hcs : ContractCycleSpec st hv i₁ i₂ u v)
    {entries' : List (ForestEntry n)} {emb : Fin entries'.length ↪o Fin st.entries.length}
    (hemb_spec : ∀ pos : Fin entries'.length,
      entries'[pos.val] =
        if (emb pos).val = hcs.lca then
          ⟨Blossom.node 0 hcs.head hcs.tail, .outer, st.entries[(emb pos).val].parentEdge⟩
        else st.entries[(emb pos).val])
    (pos : Fin entries'.length) :
    entries'[pos.val].label = st.entries[(emb pos).val].label ∧
    entries'[pos.val].parentEdge = st.entries[(emb pos).val].parentEdge ∧
    entries'[pos.val].blossom.base = st.entries[(emb pos).val].blossom.base ∧
    st.entries[(emb pos).val].blossom.verts ⊆ entries'[pos.val].blossom.verts := by
  have hget := hemb_spec pos
  by_cases hkl : (emb pos).val = hcs.lca
  · simp only [hget, hkl, ↓reduceIte, true_and]
    refine ⟨by simpa only [hkl] using hcs.hlca_out.symm,
      by rw [Blossom.base_node, hcs.hhead_sub],
      fun x hx => (contract_bNew_verts_iff hcs x).mpr (Or.inl (by simpa only [hkl] using hx))⟩
  · simp [hget, hkl]

private theorem contract_emb_lift {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} {i₁ i₂ : ℕ} {u v : Fin n} (hcs : ContractCycleSpec st hv i₁ i₂ u v)
    {entries' : List (ForestEntry n)} {emb : Fin entries'.length ↪o Fin st.entries.length}
    (hemb_spec : ∀ pos : Fin entries'.length,
      entries'[pos.val] =
        if (emb pos).val = hcs.lca then
          ⟨Blossom.node 0 hcs.head hcs.tail, .outer, st.entries[(emb pos).val].parentEdge⟩
        else st.entries[(emb pos).val])
    (hemb_surj : ∀ k : Fin st.entries.length, k.val ∉ hcs.r₁ ++ hcs.r₂ → ∃ pos, emb pos = k)
    {k : ℕ} (hk : k < st.entries.length) (hk_not : k ∉ hcs.r₁ ++ hcs.r₂) :
    ∃ pos : Fin entries'.length, emb pos = ⟨k, hk⟩ ∧
      entries'[pos.val].label = st.entries[k].label ∧
      entries'[pos.val].parentEdge = st.entries[k].parentEdge ∧
      entries'[pos.val].blossom.base = st.entries[k].blossom.base ∧
      st.entries[k].blossom.verts ⊆ entries'[pos.val].blossom.verts := by
  obtain ⟨pos, hpos⟩ := hemb_surj ⟨k, hk⟩ hk_not
  have hpos_v : (emb pos).val = k := congrArg Fin.val hpos
  obtain ⟨hlbl, hpar, hbase, hsub⟩ := contract_emb_props hcs hemb_spec pos
  exact ⟨pos, hpos, hpos_v ▸ hlbl, hpos_v ▸ hpar, hpos_v ▸ hbase, hpos_v ▸ hsub⟩

private theorem contract_forest_specs {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} {i₁ i₂ : ℕ} {u v : Fin n} (hcs : ContractCycleSpec st hv i₁ i₂ u v)
    (hlca_not : hcs.lca ∉ hcs.r₁ ++ hcs.r₂) :
    let dropSet := hcs.r₁ ++ hcs.r₂
    let bNew := Blossom.node 0 hcs.head hcs.tail
    let entries' := st.entries.zipIdx.filterMap fun p =>
      if p.2 = hcs.lca then some (⟨bNew, .outer, p.1.parentEdge⟩ : ForestEntry n)
      else if p.2 ∈ dropSet then none
      else some p.1
    let extMatch' := removeMatchingEdges st.extMatch (Blossom.oddSlotEdges hcs.tail)
    (∀ (pos : ℕ) (hpos : pos < entries'.length), entries'[pos].label = .outer →
      ∀ p, entries'[pos].parentEdge = some p →
        ∃ (j : ℕ) (hj : j < pos), entries'[j].label = .inner ∧
          p = (entries'[j].blossom.base, entries'[pos].blossom.base) ∧
          PairMatched extMatch' p.1 p.2) ∧
    (∀ (pos : ℕ) (hpos : pos < entries'.length), entries'[pos].label = .inner →
      (∃ p, entries'[pos].parentEdge = some p ∧
        ∃ (j : ℕ) (hj : j < pos), entries'[j].label = .outer ∧
          p.1 ∈ entries'[j].blossom.verts ∧ p.2 ∈ entries'[pos].blossom.verts ∧
          (st.toDualState.toOddSetDual hv.isPart).edgeDual p = 2 * (δ p.1 p.2 : ℤ)) ∧
      (∃ (kc : ℕ) (hkc : kc < entries'.length), pos < kc ∧
        entries'[kc].label = .outer ∧
        entries'[kc].parentEdge = some (entries'[pos].blossom.base, entries'[kc].blossom.base) ∧
        PairMatched extMatch' entries'[pos].blossom.base entries'[kc].blossom.base)) := by
  intro dropSet bNew entries' extMatch'
  obtain ⟨emb, hemb_spec, hemb_surj⟩ := contract_entries_orderEmbedding hlca_not bNew
  have hpm_rem := pairMatched_removeMatchingEdges_iff hv.extNodup hcs.hpm_odd
  have hpartner_not_drop : ∀ (k k' : ℕ) (hk : k < st.entries.length) (hk' : k' < st.entries.length),
      k ∉ dropSet → PairMatched st.extMatch st.entries[k].blossom.base st.entries[k'].blossom.base →
      k' ∉ dropSet := fun k k' hk hk' hk_not hpm hk'_in => by
    obtain ⟨_, _, k'', hk''_in, hk''_lt, hpm'⟩ := hcs.hdrop_matched k' hk'_in
    have hbase_eq := hpm.symm.unique_right hv.extNodup hpm'
    exact hk_not ((hv.unique_entry_idx hk hk''_lt (Blossom.base_mem_verts _)
      (hbase_eq ▸ Blossom.base_mem_verts _)) ▸ hk''_in)
  have hprops := contract_emb_props hcs (fun pos => (hemb_spec pos).2)
  have hlift := fun {k} hk hk_not =>
    contract_emb_lift hcs (fun pos => (hemb_spec pos).2) hemb_surj (k := k) hk hk_not
  refine ⟨fun pos hpos houter p hpar_p => ?_, fun pos hpos hin => ?_⟩
  · set pF : Fin entries'.length := ⟨pos, hpos⟩
    obtain ⟨hlbl, hpar, hbase, _⟩ := hprops pF
    obtain ⟨jp, hjp_lt, hjp_in, hp_eq, hpm⟩ := hv.outerChildSpec (emb pF).val (emb pF).isLt
      (hlbl.symm.trans houter) p (hpar.symm.trans hpar_p)
    have hjp_not := hpartner_not_drop (emb pF).val jp (emb pF).isLt (by omega)
      (hemb_spec pF).1 (hp_eq ▸ hpm.symm)
    obtain ⟨posj, hposj, hlbl_j, _, hbase_j, _⟩ := hlift (by omega : jp < st.entries.length) hjp_not
    refine ⟨posj.val,
      emb.lt_iff_lt.mp (show (emb posj).val < (emb pF).val from congrArg Fin.val hposj ▸ hjp_lt),
      hlbl_j.trans hjp_in, hp_eq.trans (Prod.ext hbase_j.symm hbase.symm), ?_⟩
    rw [hp_eq] at hpm ⊢
    exact (hpm_rem _ _).mpr ⟨hpm, contract_not_in_odd_of_not_drop hcs (by omega) hjp_not,
      contract_not_in_odd_of_not_drop hcs (emb pF).isLt (hemb_spec pF).1⟩
  · set pF : Fin entries'.length := ⟨pos, hpos⟩
    obtain ⟨hlbl, hpar, hbase, hsub⟩ := hprops pF
    obtain ⟨⟨p, hpar_k, jp, hjp_lt, hjp_out, hp1, hp2, htp⟩,
      kc, hkc_lt, hk_lt_kc, hkc_out, hkc_par, hpm_kc⟩ :=
      hv.innerSpec (emb pF).val (emb pF).isLt (hlbl.symm.trans hin)
    constructor
    · by_cases hjp_in : jp ∈ dropSet
      · obtain ⟨posl, hposl⟩ := hemb_surj ⟨hcs.lca, hcs.hlca_lt⟩ hlca_not
        have hposl_v : (emb posl).val = hcs.lca := congrArg Fin.val hposl
        have hget_l :
            entries'[posl.val] = ⟨bNew, .outer, (st.entries[hcs.lca]'hcs.hlca_lt).parentEdge⟩ := by
          simpa only [hposl_v, ↓reduceIte] using (hemb_spec posl).2
        refine ⟨p, hpar.trans hpar_k, posl.val,
          emb.lt_iff_lt.mp (show (emb posl).val < (emb pF).val from
            hposl_v.symm ▸ Nat.lt_trans (hcs.hgt_all jp hjp_in) hjp_lt),
          by rw [hget_l], ?_, hsub hp2, htp⟩
        rw [hget_l]
        exact (contract_bNew_verts_iff hcs p.1).mpr (Or.inr ⟨jp, hjp_in, hp1⟩)
      · obtain ⟨posj, hposj, hlbl_j, _, _, hsub_j⟩ :=
          hlift (by omega : jp < st.entries.length) hjp_in
        exact ⟨p, hpar.trans hpar_k, posj.val,
          emb.lt_iff_lt.mp (show (emb posj).val < (emb pF).val from
            congrArg Fin.val hposj ▸ hjp_lt),
          hlbl_j.trans hjp_out, hsub_j hp1, hsub hp2, htp⟩
    · have hkc_not := hpartner_not_drop (emb pF).val kc (emb pF).isLt hkc_lt (hemb_spec pF).1 hpm_kc
      obtain ⟨posc, hposc, hlbl_c, hpar_c, hbase_c, _⟩ := hlift hkc_lt hkc_not
      refine ⟨posc.val, posc.isLt,
        emb.lt_iff_lt.mp (show (emb pF).val < (emb posc).val from
          congrArg Fin.val hposc ▸ hk_lt_kc),
        hlbl_c.trans hkc_out,
        hpar_c.trans (hkc_par.trans (congrArg some (Prod.ext hbase.symm hbase_c.symm))), ?_⟩
      rw [hbase, hbase_c]
      exact (hpm_rem _ _).mpr ⟨hpm_kc,
        contract_not_in_odd_of_not_drop hcs (emb pF).isLt (hemb_spec pF).1,
        contract_not_in_odd_of_not_drop hcs hkc_lt hkc_not⟩

private theorem contract_entry_specs {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    {hv : st.Valid δ} {i₁ i₂ : ℕ} {u v : Fin n} (hcs : ContractCycleSpec st hv i₁ i₂ u v)
    (hlca_not : hcs.lca ∉ hcs.r₁ ++ hcs.r₂) :
    let dropSet := hcs.r₁ ++ hcs.r₂
    let bNew := Blossom.node 0 hcs.head hcs.tail
    let entries' := st.entries.zipIdx.filterMap fun p =>
      if p.2 = hcs.lca then some (⟨bNew, .outer, p.1.parentEdge⟩ : ForestEntry n)
      else if p.2 ∈ dropSet then none
      else some p.1
    let extMatch' := removeMatchingEdges st.extMatch (Blossom.oddSlotEdges hcs.tail)
    (∀ x ∈ endpoints extMatch', ∃ fe ∈ entries', fe.blossom.base = x) ∧
    (∀ fe ∈ entries', fe.label = .free → fe.parentEdge = none ∧
      ∃ partner ∈ entries', partner.label = .free ∧
        PairMatched extMatch' fe.blossom.base partner.blossom.base) ∧
    (∀ fe ∈ entries', fe.label = .outer → fe.parentEdge = none →
      fe.blossom.base ∉ endpoints extMatch') ∧
    (∃ p : Prop, ∀ fe ∈ entries', fe.label ≠ .free → ∀ x ∈ fe.blossom.verts,
      Even ((st.toDualState.toOddSetDual hv.isPart).effPot x) ↔ p) ∧
    (∀ fe ∈ entries', fe.blossom.base ∉ endpoints extMatch' →
      0 ≤ (st.toDualState.toOddSetDual hv.isPart).effPot fe.blossom.base) := by
  intro dropSet bNew entries' extMatch'
  obtain ⟨emb, hemb_spec, hemb_surj⟩ := contract_entries_orderEmbedding hlca_not bNew
  have hprops := contract_emb_props hcs (fun pos => (hemb_spec pos).2)
  have hlift := fun {k} hk hk_not =>
    contract_emb_lift hcs (fun pos => (hemb_spec pos).2) hemb_surj (k := k) hk hk_not
  have hep_rem := endpoints_removeMatchingEdges_perm (contract_nodup_oddSlotEdges hcs) hcs.hpm_odd
  have hpm_rem := pairMatched_removeMatchingEdges_iff hv.extNodup hcs.hpm_odd
  have hperm_e' := contract_entries_perm_new hcs.hlca_lt (dropSet := dropSet) bNew
  have hperm_orig := contract_entries_perm_orig hcs.hlca_lt hcs.hdrop_lt hcs.hdrop_nd hlca_not
  have hkept_sub : ∀ fe ∈ st.entries.zipIdx.filterMap (fun p =>
      if p.2 = hcs.lca ∨ p.2 ∈ dropSet then none else some p.1), fe ∈ st.entries := fun fe hfe =>
    hperm_orig.symm.subset (List.mem_cons_of_mem _ (List.mem_append_right _ hfe))
  refine ⟨fun x hx => ?_, fun fe hfe hfree => ?_, fun fe hfe houter hpar0 => ?_, ?_,
    fun fe hfe hexp => ?_⟩
  · have hx_not_odd : x ∉ endpoints (Blossom.oddSlotEdges hcs.tail) := fun h =>
      (List.nodup_append.mp (hep_rem.nodup_iff.mpr hv.extNodup)).2.2 x h x hx rfl
    obtain ⟨fe, hfe_m, hfe_b⟩ := hv.extBases x (hep_rem.subset (List.mem_append_right _ hx))
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hfe_m
    have hk_not : k ∉ dropSet := fun hkd =>
      hx_not_odd (hcs.hep_odd_perm.symm.subset (List.mem_pmap.mpr ⟨k, hkd, hfe_b⟩))
    obtain ⟨pos, _, _, _, hbase, _⟩ := hlift hk hk_not
    exact ⟨entries'[pos.val], List.getElem_mem pos.isLt, hbase.trans hfe_b⟩
  · obtain ⟨pos, hpos, rfl⟩ := List.mem_iff_getElem.mp hfe
    set pF : Fin entries'.length := ⟨pos, hpos⟩
    obtain ⟨hlbl, hpar, hbase, _⟩ := hprops pF
    obtain ⟨hpar0, partner, hpm_mem, hpl, hpm⟩ :=
      hv.freeSpec _ (List.getElem_mem (emb pF).isLt) (hlbl.symm.trans hfree)
    obtain ⟨kp, hkp, rfl⟩ := List.mem_iff_getElem.mp hpm_mem
    have hkp_not : kp ∉ dropSet := fun hkd => (hcs.hdrop_matched kp hkd).2.1 hpl
    obtain ⟨posp, _, hlbl_p, _, hbase_p, _⟩ := hlift hkp hkp_not
    refine ⟨hpar.trans hpar0, entries'[posp.val], List.getElem_mem posp.isLt,
      hlbl_p.trans hpl, ?_⟩
    rw [hbase, hbase_p]
    exact (hpm_rem _ _).mpr ⟨hpm,
      contract_not_in_odd_of_not_drop hcs (emb pF).isLt (hemb_spec pF).1,
      contract_not_in_odd_of_not_drop hcs hkp hkp_not⟩
  · obtain ⟨pos, hpos, rfl⟩ := List.mem_iff_getElem.mp hfe
    set pF : Fin entries'.length := ⟨pos, hpos⟩
    obtain ⟨hlbl, hpar, hbase, _⟩ := hprops pF
    exact fun hm => hv.outerRootSpec _ (List.getElem_mem (emb pF).isLt) (hlbl.symm.trans houter)
      (hpar.symm.trans hpar0) (hbase ▸ hep_rem.subset (List.mem_append_right _ hm))
  · obtain ⟨p, hpar_p⟩ := hv.parity
    refine ⟨p, fun fe hfe hnf x hx => ?_⟩
    rcases List.mem_cons.mp (hperm_e'.subset hfe) with rfl | hfk
    · rcases (contract_bNew_verts_iff hcs x).mp hx with hlca_x | ⟨k, hk, hkx⟩
      · exact hpar_p (st.entries[hcs.lca]'hcs.hlca_lt) (List.getElem_mem hcs.hlca_lt)
          (by simp [hcs.hlca_out]) x hlca_x
      · obtain ⟨hk_lt, hknf, _⟩ := hcs.hdrop_matched k hk
        exact hpar_p st.entries[k] (List.getElem_mem hk_lt) hknf x hkx
    · exact hpar_p fe (hkept_sub fe hfk) hnf x hx
  · obtain ⟨pos, hpos, rfl⟩ := List.mem_iff_getElem.mp hfe
    set pF : Fin entries'.length := ⟨pos, hpos⟩
    obtain ⟨_, _, hbase, _⟩ := hprops pF
    rw [hbase] at hexp ⊢
    exact hv.exposedNonneg _ (List.getElem_mem (emb pF).isLt) fun hm =>
      hexp ((List.mem_append.mp (hep_rem.symm.subset hm)).resolve_left
        (contract_not_in_odd_of_not_drop hcs (emb pF).isLt (hemb_spec pF).1))

/-- Contracting an odd alternating cycle preserves `PhaseState.Valid δ`. -/
theorem valid_contractStep {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hsym : ∀ a b, δ a b = δ b a)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < st.entries.length) (hi₂ : i₂ < st.entries.length)
    (ho₁ : st.entries[i₁].label = .outer) (ho₂ : st.entries[i₂].label = .outer)
    (hne : i₁ ≠ i₂)
    (hsame : (rootPath st.entries i₁).head? = (rootPath st.entries i₂).head?)
    {u v : Fin n} (hu : u ∈ st.entries[i₁].blossom.verts) (hv_m : v ∈ st.entries[i₂].blossom.verts)
    (htight_uv : (st.toDualState.toOddSetDual hv.isPart).edgeDual (u, v) = 2 * (δ u v : ℤ)) :
    (st.contractStep i₁ i₂ u v).Valid δ := by
  obtain ⟨hcs⟩ := contract_cycle_spec hv hi₁ hi₂ ho₁ ho₂ hne hsame u v
  obtain ⟨hvalid_b, htight_b⟩ := contract_blossom_valid_and_tight hsym
    (by simpa [List.getElem?_eq_getElem hi₁] using hu)
    (by simpa [List.getElem?_eq_getElem hi₂] using hv_m) htight_uv hcs hi₁ hi₂
  have hexp_eq := exposedCount_contractStep hv hi₁ hi₂ ho₁ ho₂ hne hsame u v
  rw [contract_step_eq hcs] at hexp_eq ⊢
  let dropSet := hcs.r₁ ++ hcs.r₂
  have hlca_not : hcs.lca ∉ dropSet := fun h => Nat.lt_irrefl hcs.lca (hcs.hgt_all hcs.lca h)
  let bNew := Blossom.node 0 hcs.head hcs.tail
  let kept := st.entries.zipIdx.filterMap fun p =>
    if p.2 = hcs.lca ∨ p.2 ∈ dropSet then none else some p.1
  let entries' := st.entries.zipIdx.filterMap fun p =>
    if p.2 = hcs.lca then some (⟨bNew, .outer, p.1.parentEdge⟩ : ForestEntry n)
    else if p.2 ∈ dropSet then none
    else some p.1
  let extMatch' := removeMatchingEdges st.extMatch (Blossom.oddSlotEdges hcs.tail)
  let st' : PhaseState n := ⟨st.vertexPot, entries', extMatch'⟩
  have hperm_e' := contract_entries_perm_new hcs.hlca_lt (dropSet := dropSet) bNew
  have hperm_orig := contract_entries_perm_orig hcs.hlca_lt hcs.hdrop_lt hcs.hdrop_nd hlca_not
  have hkept_sub : ∀ fe ∈ kept, fe ∈ st.entries := fun fe hfe =>
    hperm_orig.symm.subset (List.mem_cons_of_mem _ (List.mem_append_right _ hfe))
  have hperm_b_new :
      (st'.entries.map ForestEntry.blossom).Perm (bNew :: kept.map ForestEntry.blossom) := by
    simpa only [List.map_cons] using hperm_e'.map ForestEntry.blossom
  have hperm_b_orig : (st.entries.map ForestEntry.blossom).Perm
      ((hcs.head :: hcs.tail).map BlossomSlot.sub ++ kept.map ForestEntry.blossom) := by
    have h1 := hperm_orig.map ForestEntry.blossom
    simp only [List.map_cons, List.map_append] at h1
    have hpmap_m : (hcs.lca :: dropSet).pmap (fun k hk => (st.entries[k]'hk).blossom)
        (fun k hk => (List.mem_cons.mp hk).elim (· ▸ hcs.hlca_lt) (hcs.hdrop_lt k)) =
        (st.entries[hcs.lca]'hcs.hlca_lt).blossom ::
          (dropSet.pmap (fun k hk => st.entries[k]'hk) hcs.hdrop_lt).map ForestEntry.blossom := by
      simp [List.pmap, List.map_pmap]
    exact h1.trans ((hpmap_m ▸ hcs.hmap_perm.symm).append_right _)
  have hp' : st'.toDualState.IsPartition :=
    isPartition_of_wrap hv.isPart hvalid_b hperm_b_new hperm_b_orig
  have hodd_perm := oddSets_filter_pos_perm_of_unwrap hp' hv.isPart hperm_b_new hperm_b_orig
  let d₁ := st'.toDualState.toOddSetDual hp'
  let d₂ := st.toDualState.toOddSetDual hv.isPart
  have hedge_eq : ∀ e, d₁.edgeDual e = d₂.edgeDual e := fun e =>
    OddSetDual.edgeDual_eq_of_filter_pos_perm (d₁ := d₁) (d₂ := d₂) rfl hodd_perm e
  have heff_eq : ∀ x, d₁.effPot x = d₂.effPot x := fun x =>
    OddSetDual.effPot_eq_of_filter_pos_perm (d₁ := d₁) (d₂ := d₂) rfl hodd_perm x
  have hep_rem := endpoints_removeMatchingEdges_perm (contract_nodup_oddSlotEdges hcs) hcs.hpm_odd
  obtain ⟨houter_ch, hinner_sp⟩ := contract_forest_specs hcs hlca_not
  obtain ⟨hext_b, hfree_sp, hroot_sp, ⟨p_par, hpar_inv⟩, hexp_nn⟩ :=
    contract_entry_specs hcs hlca_not
  refine ⟨hp',
    (OddSetDual.isFeasible_iff_of_filter_pos_perm (d₁ := d₁) (d₂ := d₂) rfl hodd_perm _).mpr
      hv.feasible,
    (List.nodup_append.mp (hep_rem.nodup_iff.mpr hv.extNodup)).2.1,
    hext_b,
    fun e he => hedge_eq e ▸ hv.extTight e ((removeMatchingEdges_sublist _ _).subset he),
    fun fe hfe e he => by
      rw [hedge_eq]
      rcases List.mem_cons.mp (hperm_e'.subset hfe) with rfl | hfk
      · exact htight_b e he
      · exact hv.blossomTight fe (hkept_sub fe hfk) e he,
    hfree_sp, hroot_sp, houter_ch,
    fun pos hpos hin => by
      obtain ⟨⟨p, hp, j, hj, ho, hp1, hp2, ht⟩, hc⟩ := hinner_sp pos hpos hin
      exact ⟨⟨p, hp, j, hj, ho, hp1, hp2, hedge_eq p ▸ ht⟩, hc⟩,
    ⟨p_par, fun fe hfe hnf x hx => heff_eq x ▸ hpar_inv fe hfe hnf x hx⟩,
    hexp_eq ▸ hv.evenExposed,
    fun fe hfe hexp => heff_eq _ ▸ hexp_nn fe hfe hexp⟩

/-! ### Non-vacuity witness -/

/-- Witness on `Fin 4`: contracting a triangle `{0, 1, 2}` from two `outer` entries `0` and `2`
in a valid zero-cost state preserves `Valid`, preserves `exposedCount`, and strictly decreases
`potential`. -/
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
    (st.contractStep 0 2 0 2).Valid δ ∧
    (st.contractStep 0 2 0 2).exposedCount = st.exposedCount ∧
    (st.contractStep 0 2 0 2).potential < st.potential := by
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
  refine ⟨valid_contractStep hv (fun _ _ => rfl) (by simp [st]) (by simp [st]) rfl rfl (by decide)
      (by simp [hr0, hr2]) (by simp [st, Blossom.verts_leaf]) (by simp [st, Blossom.verts_leaf])
      (by simp [δ, hedge]),
    exposedCount_contractStep hv (by simp [st]) (by simp [st]) rfl rfl (by decide)
      (by simp [hr0, hr2]) 0 2,
    potential_contractStep_lt hv (by simp [st]) (by simp [st]) rfl rfl (by decide)
      (by simp [hr0, hr2]) 0 2⟩

end PhaseState

end Cslib.Algorithms.Lean.Matching
