/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.GreedyClean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residual branching tree over greedy paired-DNF cleanup (`cleanDiff`)

This module extends `GreedyClean` with the canonical depth-`s` residual branching tree
`cleanDiffAux` / `cleanDiff` over `greedyClean` for Rossman's constant-depth circuit approximation
[Rossman2008]: it approximates `D₀ ∧ ¬listPairEval items` into a raw `PairDNF` whose negative
guards are `(cleanAt ... x).blocked`, with deterministic soundness, completeness up to
exponentially small truncation leaves, polynomial-in-`M` spreadness, and prefix `Small k`
potential witnesses.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.ItemsValid`, `posItems`, `cleanAt`, `cleanDiffNeg`.
* `Cslib.Circuits.Boolean.RossmanClique.cleanDiffAux`, `cleanDiff`, `cleanDiffToPairDNF`.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.cleanDiffAux_sound`, `cleanDiffAux_complete`,
  `cleanDiffAux_trunc_weight_le`, `cleanDiffAux_nodes_weight_le`, `cleanDiffAux_sum_sdiff_le`,
  `cleanDiffAux_exists_high_potential`.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph

variable {n : ℕ}

/-! ### Residual branching tree over `greedyClean` (`cleanDiffAux` / `cleanDiff`) -/

/-- Valid item-list precondition for `cleanDiffAux`. -/
@[expose] def ItemsValid (V : Finset (Edge n)) (p γ : ℝ) (rPos rNeg : ℕ)
    (items : List (PairTerm n)) : Prop :=
  ∀ item ∈ items,
    item.pos.Nonempty ∧ item.pos.card ≤ rPos ∧ item.pos ⊆ V ∧
    item.neg.BoundedIn V rNeg ∧ IsSpread p γ item.neg ∧ ∀ B₀ ∈ item.neg, Disjoint B₀ item.pos

/-- Disjunctive evaluation of a list of `PairTerm`s on a graph `G`. -/
@[expose] def listPairEval (items : List (PairTerm n)) (G : Finset (Edge n)) : Prop :=
  ∃ item ∈ items, item.pos ⊆ G ∧ ¬item.neg.eval G

/-- Negative guards of items whose positive conjunction is already contained in `E` and whose
negative guard is not yet triggered by `E`, reduced modulo `E`. -/
def zeroNegs (E : Finset (Edge n)) (items : List (PairTerm n)) :
    List (PosDNF n) :=
  (items.filter fun it => decide (it.pos ⊆ E ∧ ¬it.neg.eval E)).map fun it => reduceDNF E it.neg

/-- Membership characterization for `zeroNegs`. -/
private theorem mem_zeroNegs {E : Finset (Edge n)} {items : List (PairTerm n)} {D : PosDNF n} :
    D ∈ zeroNegs E items ↔
      ∃ it ∈ items, it.pos ⊆ E ∧ ¬it.neg.eval E ∧ reduceDNF E it.neg = D := by
  simp only [zeroNegs, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨it, ⟨h1, h2, h3⟩, h4⟩ => ⟨it, h1, h2, h3, h4⟩,
    fun ⟨it, h1, h2, h3, h4⟩ => ⟨it, ⟨h1, h2, h3⟩, h4⟩⟩

/-- Surviving items not yet satisfied positively by `E` and not killed negatively by `E`, reduced
modulo `E`. -/
def posItems (E : Finset (Edge n)) (items : List (PairTerm n)) :
    List (PairTerm n) :=
  (items.filter fun it => decide (¬it.pos ⊆ E ∧ ¬it.neg.eval E)).map fun it =>
    ⟨it.pos \ E, reduceDNF E it.neg⟩

/-- Deterministic `greedyClean` state on `posItems E items` inside `V \ E`. -/
noncomputable def cleanAt (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ)
    (items : List (PairTerm n)) (E : Finset (Edge n)) : CleanState n :=
  greedyClean (V \ E) p τ rPos thresh (posItems E items)

/-- Negative guard attached to an accepted set `E` of `cleanDiffAux`. -/
@[expose] noncomputable def cleanDiffNeg (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ)
    (items : List (PairTerm n)) (E : Finset (Edge n)) : PosDNF n :=
  (cleanAt V p τ rPos thresh items E).blocked

private theorem posItems_valid {V : Finset (Edge n)} {p γ : ℝ} {rPos rNeg : ℕ}
    {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hitems : ItemsValid V p γ rPos rNeg items)
    (E : Finset (Edge n)) :
    ItemsValid (V \ E) p ((2 : ℝ) ^ E.card * γ) rPos rNeg (posItems E items) := by
  intro it' hit'
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hit'
  obtain ⟨hitm, hcond⟩ := List.mem_filter.mp hit
  have hv := hitems it hitm
  refine ⟨sdiff_nonempty.mpr (of_decide_eq_true hcond).1, (card_le_card sdiff_subset).trans hv.2.1,
    sdiff_subset_sdiff hv.2.2.1 Subset.rfl, fun B' hB' => ?_,
    isSpread_reduceDNF hp0 hγ0 hv.2.2.2.2.1 E, fun B' hB' => ?_⟩
  · obtain ⟨hne, _, B, hBD, _, rfl⟩ := mem_reduceDNF_props hB'
    have hBv := hv.2.2.2.1 B hBD
    exact ⟨hne, (card_le_card sdiff_subset).trans hBv.2.1, sdiff_subset_sdiff hBv.2.2 Subset.rfl⟩
  · obtain ⟨_, _, B, hBD, _, rfl⟩ := mem_reduceDNF_props hB'
    exact (hv.2.2.2.2.2 B hBD).mono sdiff_subset sdiff_subset

/-- Structural `CleanInv` invariant for `cleanAt ... E` inside `V \ E`. -/
theorem cleanAt_inv {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    (E : Finset (Edge n)) :
    CleanInv (V \ E) p ((2 : ℝ) ^ E.card * γ) τ rPos rNeg thresh (posItems E items) 0
      (cleanAt V p τ rPos thresh items E) :=
  greedyClean_inv hp0 hp1 (by positivity) hτ0 hτ1 hrPos hth_anti hth_one hth_nn
    (posItems_valid hp0 hγ0 hitems E)

private theorem listPairEval_posItems_imp {E G : Finset (Edge n)}
    {items : List (PairTerm n)}
    (hEG : E ⊆ G) (h : listPairEval (posItems E items) G) : listPairEval items G := by
  obtain ⟨_, hit', h1, h2⟩ := h
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hit'
  obtain ⟨hitm, hcond⟩ := List.mem_filter.mp hit
  have hno : ∀ B ∈ it.neg, ¬B ⊆ E := fun B hB hBE => (of_decide_eq_true hcond).2 ⟨B, hB, hBE⟩
  exact ⟨it, hitm, (sdiff_le_iff.mp h1).trans (union_subset hEG Subset.rfl),
    fun hev => h2 ((reduceDNF_eval_iff hEG hno).mpr hev)⟩

/-- Recursive depth-`s` residual branching tree over `greedyClean` approximating
`E ⊆ G ∧ ¬listPairEval items G`. Every `greedyClean` call happens at some `x ∈ nodes`, so batch
goodness can be quantified directly over `x ∈ nodes` without duplicating batch lists. -/
noncomputable def cleanDiffAux (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ)
    (items : List (PairTerm n)) : ℕ → Finset (Edge n) → PosBranchOut n
  | 0, E => ⟨∅, {E}, {E}⟩
  | s + 1, E =>
    match zeroNegs E items with
    | D₀ :: _ =>
      let sub := fun B => cleanDiffAux V p τ rPos thresh items s (E ∪ B)
      ⟨D₀.biUnion (fun B => (sub B).accept),
       D₀.biUnion (fun B => (sub B).trunc),
       insert E (D₀.biUnion (fun B => (sub B).nodes))⟩
    | [] =>
      let st := cleanAt V p τ rPos thresh items E
      if st.halted then
        let D₀ := st.neg ∅
        let sub := fun B => cleanDiffAux V p τ rPos thresh items s (E ∪ B)
        ⟨D₀.biUnion (fun B => (sub B).accept),
         D₀.biUnion (fun B => (sub B).trunc),
         insert E (D₀.biUnion (fun B => (sub B).nodes))⟩
      else
        let D_br := st.blocked.biUnion fun T => (st.neg T).image (T ∪ ·)
        let sub := fun C => cleanDiffAux V p τ rPos thresh items s (E ∪ C)
        ⟨insert E (D_br.biUnion (fun C => (sub C).accept)),
         D_br.biUnion (fun C => (sub C).trunc),
         insert E (st.blocked.image (E ∪ ·) ∪ D_br.biUnion (fun C => (sub C).nodes))⟩

/-- Base case `s = 0` of `cleanDiffAux`. -/
@[simp] theorem cleanDiffAux_zero (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ)
    (items : List (PairTerm n)) (E : Finset (Edge n)) :
    cleanDiffAux V p τ rPos thresh items 0 E = ⟨∅, {E}, {E}⟩ := by
  unfold cleanDiffAux
  rfl

/-- Top-level `cleanDiff` starting from every `B ∈ D₀`. -/
@[expose] noncomputable def cleanDiff (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ)
    (items : List (PairTerm n)) (s : ℕ) (D₀ : PosDNF n) : PosBranchOut n :=
  ⟨D₀.biUnion (fun B => (cleanDiffAux V p τ rPos thresh items s B).accept),
   D₀.biUnion (fun B => (cleanDiffAux V p τ rPos thresh items s B).trunc),
   D₀.biUnion (fun B => (cleanDiffAux V p τ rPos thresh items s B).nodes)⟩

/-- Convert `(cleanDiff ...).accept` into a `PairDNF` guarded by `cleanDiffNeg`. -/
@[expose] noncomputable def cleanDiffToPairDNF (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ)
    (thresh : ℕ → ℝ) (items : List (PairTerm n)) (s : ℕ) (D₀ : PosDNF n) :
    PairDNF n :=
  ⟨(cleanDiff V p τ rPos thresh items s D₀).accept, cleanDiffNeg V p τ rPos thresh items⟩

private theorem cleanDiffAux_self_mem_nodes (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ)
    (thresh : ℕ → ℝ) (items : List (PairTerm n)) (s : ℕ) (E : Finset (Edge n)) :
    E ∈ (cleanDiffAux V p τ rPos thresh items s E).nodes := by
  cases s with
  | zero => exact mem_singleton_self _
  | succ s =>
    unfold cleanDiffAux
    cases zeroNegs E items with
    | cons _ _ => exact mem_insert_self _ _
    | nil =>
      dsimp only
      split_ifs <;> exact mem_insert_self _ _

private theorem cleanDiffAux_accept_and_trunc_subset_nodes (V : Finset (Edge n)) (p τ : ℝ)
    (rPos : ℕ) (thresh : ℕ → ℝ) (items : List (PairTerm n)) (s : ℕ) (E : Finset (Edge n)) :
    (cleanDiffAux V p τ rPos thresh items s E).accept ⊆
        (cleanDiffAux V p τ rPos thresh items s E).nodes ∧
      (cleanDiffAux V p τ rPos thresh items s E).trunc ⊆
        (cleanDiffAux V p τ rPos thresh items s E).nodes := by
  induction s generalizing E with
  | zero => simp [cleanDiffAux]
  | succ s ih =>
    have hbi : ∀ (D : PosDNF n),
        D.biUnion (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).accept) ⊆
          D.biUnion (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).nodes) ∧
        D.biUnion (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).trunc) ⊆
          D.biUnion (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).nodes) := fun D =>
      ⟨biUnion_subset.mpr fun C hC _ hx => mem_biUnion.mpr ⟨C, hC, (ih (E ∪ C)).1 hx⟩,
       biUnion_subset.mpr fun C hC _ hx => mem_biUnion.mpr ⟨C, hC, (ih (E ∪ C)).2 hx⟩⟩
    unfold cleanDiffAux
    cases zeroNegs E items with
    | cons D₀ _ =>
      exact ⟨(hbi D₀).1.trans (subset_insert _ _), (hbi D₀).2.trans (subset_insert _ _)⟩
    | nil =>
      dsimp only
      split_ifs
      · exact ⟨(hbi _).1.trans (subset_insert _ _), (hbi _).2.trans (subset_insert _ _)⟩
      · exact ⟨insert_subset_insert E ((hbi _).1.trans subset_union_right),
          (hbi _).2.trans (subset_union_right.trans (subset_insert _ _))⟩

/-- Every accepted leaf of `cleanDiffAux` is recorded in its `nodes` family. -/
theorem cleanDiffAux_accept_subset_nodes (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ)
    (thresh : ℕ → ℝ) (items : List (PairTerm n)) (s : ℕ) (E : Finset (Edge n)) :
    (cleanDiffAux V p τ rPos thresh items s E).accept ⊆
      (cleanDiffAux V p τ rPos thresh items s E).nodes :=
  (cleanDiffAux_accept_and_trunc_subset_nodes V p τ rPos thresh items s E).1

/-- Every truncated leaf of `cleanDiffAux` is recorded in its `nodes` family. -/
theorem cleanDiffAux_trunc_subset_nodes (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ)
    (thresh : ℕ → ℝ) (items : List (PairTerm n)) (s : ℕ) (E : Finset (Edge n)) :
    (cleanDiffAux V p τ rPos thresh items s E).trunc ⊆
      (cleanDiffAux V p τ rPos thresh items s E).nodes :=
  (cleanDiffAux_accept_and_trunc_subset_nodes V p τ rPos thresh items s E).2

/-- Every accepted set `x` of `cleanDiffAux` has `zeroNegs x items = []` and
`(cleanAt ... x).halted = false`. -/
theorem cleanDiffAux_accept_spec {V : Finset (Edge n)} {p τ : ℝ} {rPos : ℕ} {thresh : ℕ → ℝ}
    {items : List (PairTerm n)} {s : ℕ} {E x : Finset (Edge n)}
    (hx : x ∈ (cleanDiffAux V p τ rPos thresh items s E).accept) :
    zeroNegs x items = [] ∧ (cleanAt V p τ rPos thresh items x).halted = false := by
  induction s generalizing E with
  | zero => simp [cleanDiffAux] at hx
  | succ s ih =>
    unfold cleanDiffAux at hx
    cases hzn : zeroNegs E items with
    | cons _ _ =>
      rw [hzn] at hx
      exact (mem_biUnion.mp hx).elim fun _ h => ih h.2
    | nil =>
      rw [hzn] at hx
      dsimp only at hx
      split_ifs at hx with hh
      · exact (mem_biUnion.mp hx).elim fun _ h => ih h.2
      · exact (mem_insert.mp hx).elim (fun h => h ▸ ⟨hzn, Bool.eq_false_iff.mpr hh⟩)
          fun hx' => (mem_biUnion.mp hx').elim fun _ h => ih h.2

/-- Deterministic soundness of `cleanDiffAux`: any accepted set `x` holding in `G` with its
negative guard `(cleanAt ... x).blocked` false on `G` implies `¬listPairEval items G`. -/
theorem cleanDiffAux_sound {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E G x : Finset (Edge n)}
    (hx : x ∈ (cleanDiffAux V p τ rPos thresh items s E).accept)
    (hxG : x ⊆ G) (hno : ¬(cleanDiffNeg V p τ rPos thresh items x).eval G) :
    ¬listPairEval items G := by
  obtain ⟨hzn, hhf⟩ := cleanDiffAux_accept_spec hx
  have hinv := cleanAt_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems x
  rintro ⟨it, hit, hitG, hnotD⟩
  have hnotDx : ¬it.neg.eval x := fun h => hnotD (PosDNF.eval_mono hxG h)
  by_cases hsub : it.pos ⊆ x
  · exact absurd (mem_zeroNegs.mpr ⟨it, hit, hsub, hnotDx, rfl⟩) (hzn ▸ List.not_mem_nil)
  · obtain ⟨T, hT, hTsub⟩ := hinv.covered hhf _
      (List.mem_map.mpr ⟨it, List.mem_filter.mpr ⟨hit, decide_eq_true ⟨hsub, hnotDx⟩⟩, rfl⟩)
    exact hno ⟨T, hT, hTsub.trans (sdiff_subset.trans hitG)⟩

/-- Completeness of `cleanDiffAux` up to `trunc`, assuming all batches of `cleanAt ... x` for
`x ∈ nodes` are `GoodOn G E_X`. -/
theorem cleanDiffAux_complete {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E G E_X : Finset (Edge n)}
    (hEG : E ⊆ G ∪ E_X) (hnot : ¬listPairEval items (G ∪ E_X))
    (hgood : ∀ x ∈ (cleanDiffAux V p τ rPos thresh items s E).nodes,
      ∀ b ∈ (cleanAt V p τ rPos thresh items x).batches, b.GoodOn G E_X) :
    (∃ x ∈ (cleanDiffAux V p τ rPos thresh items s E).accept,
      x ⊆ G ∪ E_X ∧ ¬(cleanDiffNeg V p τ rPos thresh items x).eval (G ∪ E_X)) ∨
      (cleanDiffAux V p τ rPos thresh items s E).trunc.eval (G ∪ E_X) := by
  induction s generalizing E with
  | zero => exact Or.inr ⟨E, by simp [cleanDiffAux], hEG⟩
  | succ s ih =>
    unfold cleanDiffAux at hgood ⊢
    have hlift : ∀ {C : Finset (Edge n)} {A Tr N : PosDNF n},
        C ⊆ G ∪ E_X →
        (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).accept ⊆ A →
        (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).trunc ⊆ Tr →
        (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).nodes ⊆ N →
        (∀ x ∈ N, ∀ b ∈ (cleanAt V p τ rPos thresh items x).batches, b.GoodOn G E_X) →
        (∃ x ∈ A, x ⊆ G ∪ E_X ∧ ¬(cleanDiffNeg V p τ rPos thresh items x).eval (G ∪ E_X)) ∨
          Tr.eval (G ∪ E_X) := fun hCG hA hTr hN hg =>
      (ih (union_subset hEG hCG) fun x hx => hg x (hN hx)).imp
        (fun ⟨x, hx, hxG, hno⟩ => ⟨x, hA hx, hxG, hno⟩) fun ⟨x, hx, hxG⟩ => ⟨x, hTr hx, hxG⟩
    cases hzn : zeroNegs E items with
    | cons D₀ _ =>
      simp only [hzn] at hgood ⊢
      obtain ⟨it, hit, hsub, hnotE, rfl⟩ := mem_zeroNegs.mp (hzn ▸ List.mem_cons_self)
      obtain ⟨B, hB, hBG⟩ := (reduceDNF_eval_iff hEG fun B hB hBE => hnotE ⟨B, hB, hBE⟩).mpr
        (by_contra fun hc => hnot ⟨it, hit, hsub.trans hEG, hc⟩)
      exact hlift hBG (fun _ hx => mem_biUnion.mpr ⟨B, hB, hx⟩)
        (fun _ hx => mem_biUnion.mpr ⟨B, hB, hx⟩)
        (fun _ hx => mem_insert_of_mem (mem_biUnion.mpr ⟨B, hB, hx⟩)) hgood
    | nil =>
      simp only [hzn] at hgood ⊢
      set st := cleanAt V p τ rPos thresh items E
      have hinv := cleanAt_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems E
      have hneg_ev : ∀ {T}, T ∈ st.blocked → T ⊆ G ∪ E_X →
          (∀ b ∈ st.batches, b.GoodOn G E_X) → (st.neg T).eval (G ∪ E_X) :=
        fun {T} hT hTG hgE => by_contra fun hc =>
          let ⟨t, ht, htev⟩ := greedyClean_eval_sound hinv hgE ⟨T, hT, hTG, hc⟩
          hnot (listPairEval_posItems_imp hEG ⟨t, ht, (PairDNF.eval_singleton _ _ _).mp htev⟩)
      split_ifs at hgood ⊢ with hh
      · dsimp only at hgood ⊢
        obtain ⟨B, hB, hBG⟩ := hneg_ev (hinv.halted_iff.mp hh) (empty_subset _)
          (hgood E (mem_insert_self _ _))
        exact hlift hBG (fun _ hx => mem_biUnion.mpr ⟨B, hB, hx⟩)
          (fun _ hx => mem_biUnion.mpr ⟨B, hB, hx⟩)
          (fun _ hx => mem_insert_of_mem (mem_biUnion.mpr ⟨B, hB, hx⟩)) hgood
      · dsimp only at hgood ⊢
        by_cases hblk : st.blocked.eval (G ∪ E_X)
        · obtain ⟨T, hT, hTG⟩ := hblk
          obtain ⟨B₀, hB₀, hB₀G⟩ := hneg_ev hT hTG (hgood E (mem_insert_self _ _))
          have hC : T ∪ B₀ ∈ st.blocked.biUnion fun T' => (st.neg T').image (T' ∪ ·) :=
            mem_biUnion.mpr ⟨T, hT, mem_image.mpr ⟨B₀, hB₀, rfl⟩⟩
          exact hlift (union_subset hTG hB₀G)
            (fun _ hx => mem_insert_of_mem (mem_biUnion.mpr ⟨_, hC, hx⟩))
            (fun _ hx => mem_biUnion.mpr ⟨_, hC, hx⟩)
            (fun _ hx => mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨_, hC, hx⟩)))
            hgood
        · exact Or.inl ⟨E, mem_insert_self _ _, hEG, hblk⟩

/-- Single-step structural and spread decomposition of `cleanDiffAux ... (s + 1) E`, unifying the
`zeroNegs`, halted, and open branches into `T_set.biUnion (fun T => (negF T).image (T ∪ ·))`. -/
private theorem cleanDiffAux_step_props {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    (s : ℕ) {E : Finset (Edge n)} :
    ∃ (T_set : PosDNF n) (negF : Finset (Edge n) → PosDNF n) (acc₀ : PosDNF n),
      let D_br := T_set.biUnion fun T => (negF T).image (T ∪ ·)
      let nod₀ := insert E (T_set.image (E ∪ ·))
      (cleanDiffAux V p τ rPos thresh items (s + 1) E).accept =
          acc₀ ∪ D_br.biUnion (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).accept) ∧
      (cleanDiffAux V p τ rPos thresh items (s + 1) E).trunc =
          D_br.biUnion (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).trunc) ∧
      (cleanDiffAux V p τ rPos thresh items (s + 1) E).nodes =
          nod₀ ∪ D_br.biUnion (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).nodes) ∧
      (acc₀ = ∅ ∨ acc₀ = {E}) ∧
      IsSpread p (cleanSpreadBound rPos (thresh 0 + 1)) T_set ∧
      weightSum p T_set ≤ 1 + cleanSpreadBound rPos (thresh 0 + 1) ∧
      ∑ x ∈ nod₀, p ^ (x \ E).card ≤ 1 + cleanSpreadBound rPos (thresh 0 + 1) ∧
      (∀ T ∈ T_set, Disjoint T E ∧ T.card ≤ rPos ∧ T ⊆ V) ∧
      ∀ T ∈ T_set,
        (∀ B ∈ negF T, B.Nonempty ∧ Disjoint B T ∧ Disjoint B E ∧ B.card ≤ rNeg ∧ B ⊆ V) ∧
        IsSpread p ((2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos) (negF T) := by
  set M := cleanSpreadBound rPos (thresh 0 + 1)
  have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos (by linarith [hth_nn 0])
  have hτinv1 : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ0).mpr hτ1
  have hsingle : ∀ D : PosDNF n, ({∅} : PosDNF n).biUnion (fun T => D.image (T ∪ ·)) = D :=
    fun D => by simp only [singleton_biUnion, empty_union, image_id']
  have hnod0 : insert E (({∅} : PosDNF n).image (E ∪ ·)) = {E} := by simp
  have hT0 : IsSpread p M ({∅} : PosDNF n) ∧ weightSum p ({∅} : PosDNF n) ≤ 1 + M ∧
      ∑ x ∈ insert E (({∅} : PosDNF n).image (E ∪ ·)), p ^ (x \ E).card ≤ 1 + M ∧
      ∀ T ∈ ({∅} : PosDNF n), Disjoint T E ∧ T.card ≤ rPos ∧ T ⊆ V :=
    ⟨fun S => (extSum_eq_zero_of_width (D := {∅}) (r := 0)
        (fun _ hA => by rw [mem_singleton.mp hA, card_empty]) (Nat.zero_le _)).symm ▸ hM0,
      by simpa [weightSum] using hM0,
      hnod0.symm ▸ by simpa only [sum_singleton, Finset.sdiff_self, card_empty, pow_zero] using
        le_add_of_nonneg_right hM0,
      fun _ h => (mem_singleton.mp h).symm ▸ ⟨disjoint_empty_left E, Nat.zero_le _, empty_subset _⟩⟩
  rw [cleanDiffAux]
  cases hzn : zeroNegs E items with
  | cons D₀ _ =>
    obtain ⟨it, hit, _, _, rfl⟩ := mem_zeroNegs.mp (hzn ▸ List.mem_cons_self)
    refine ⟨{∅}, fun _ => reduceDNF E it.neg, ∅, by rw [empty_union, hsingle], by rw [hsingle],
      by rw [hnod0, singleton_union, hsingle], Or.inl rfl, hT0.1, hT0.2.1, hT0.2.2.1, hT0.2.2.2,
      fun _ hT => (mem_singleton.mp hT).symm ▸ ⟨fun B hB => by
          obtain ⟨hne, hdisj, B_orig, hBo, _, rfl⟩ := mem_reduceDNF_props hB
          exact ⟨hne, disjoint_empty_right _, hdisj,
            (card_le_card sdiff_subset).trans ((hitems it hit).2.2.2.1 B_orig hBo).2.1,
            sdiff_subset.trans ((hitems it hit).2.2.2.1 B_orig hBo).2.2⟩,
        (isSpread_reduceDNF hp0 hγ0 (hitems it hit).2.2.2.2.1 E).mono_gamma
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hτinv1))⟩⟩
  | nil =>
    dsimp only
    set st := cleanAt V p τ rPos thresh items E
    have hinv := cleanAt_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems E
    split_ifs with hh
    · have hnp := hinv.neg_props ∅ (hinv.halted_iff.mp hh)
      set D₀ := st.neg ∅
      refine ⟨{∅}, fun _ => D₀, ∅, by rw [empty_union, hsingle], by rw [hsingle],
        by rw [hnod0, singleton_union, hsingle], Or.inl rfl, hT0.1, hT0.2.1, hT0.2.2.1, hT0.2.2.2,
        fun _ h => (mem_singleton.mp h).symm ▸ ⟨fun B hB => ⟨(hnp.1 B hB).1, disjoint_empty_right _,
            disjoint_of_subset_left (hnp.1 B hB).2.2 disjoint_sdiff_self_left,
            (hnp.1 B hB).2.1, (hnp.1 B hB).2.2.trans sdiff_subset⟩, by
          simpa only [card_empty, Nat.sub_zero] using hnp.2.1⟩⟩
    · have h0not : (∅ : Finset (Edge n)) ∉ st.blocked := mt hinv.halted_iff.mpr hh
      have hblk_sp : IsSpread p M st.blocked :=
        erase_eq_of_notMem h0not ▸ greedyClean_isSpread hp0 hrPos hth_anti hth_one hinv
      have hblk_w : weightSum p st.blocked ≤ M := weightSum_le_of_isSpread
        (fun T hT => ne_empty_iff_nonempty.mp fun h => h0not (h ▸ hT)) hblk_sp
      have hblk_p : ∀ T ∈ st.blocked, Disjoint T E ∧ T.card ≤ rPos ∧ T ⊆ V := fun T hT =>
        ⟨disjoint_of_subset_left (hinv.blocked_sub T hT).2 disjoint_sdiff_self_left,
          (hinv.blocked_sub T hT).1, (hinv.blocked_sub T hT).2.trans sdiff_subset⟩
      refine ⟨st.blocked, st.neg, {E}, (singleton_union _ _).symm, rfl, (insert_union _ _ _).symm,
        Or.inr rfl, hblk_sp, by linarith, (sum_pow_sdiff_insert_le hp0 E E _).trans
          (add_le_add (by simp) ((sum_image_le_of_nonneg fun _ _ => pow_nonneg hp0 _).trans
            ((sum_congr rfl fun T h => by rw [union_sdiff_cancel_left (hblk_p T h).1.symm]).trans_le
              hblk_w))), hblk_p,
        fun T hT => let hnp := hinv.neg_props T hT
          ⟨fun B hB => ⟨(hnp.1 B hB).1, hnp.2.2 B hB,
              disjoint_of_subset_left (hnp.1 B hB).2.2 disjoint_sdiff_self_left,
              (hnp.1 B hB).2.1, (hnp.1 B hB).2.2.trans sdiff_subset⟩,
            hnp.2.1.mono_gamma (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hτinv1 (Nat.sub_le rPos T.card)) (by positivity))⟩⟩

/-- Width and containment of every node in `cleanDiffAux`. -/
theorem cleanDiffAux_nodes_props {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E : Finset (Edge n)} (hEV : E ⊆ V) :
    ∀ x ∈ (cleanDiffAux V p τ rPos thresh items s E).nodes,
      E ⊆ x ∧ x.card ≤ E.card + s * (rPos + rNeg) ∧ x ⊆ V := by
  induction s generalizing E with
  | zero =>
    intro x hx
    obtain rfl := mem_singleton.mp hx
    exact ⟨Subset.rfl, by simp, hEV⟩
  | succ s ih =>
    intro x hx
    obtain ⟨T_set, negF, _, _, _, hnod, _, _, _, _, hTp, hneg⟩ :=
      cleanDiffAux_step_props hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems s (E := E)
    rcases mem_union.mp (hnod ▸ hx) with hx0 | hxD
    · rcases mem_insert.mp hx0 with rfl | hxT
      · exact ⟨Subset.rfl, Nat.le_add_right _ _, hEV⟩
      · obtain ⟨T, hT, rfl⟩ := mem_image.mp hxT
        exact ⟨subset_union_left, (card_union_le E T).trans (Nat.add_le_add_left
            (((hTp T hT).2.1.trans (Nat.le_add_right _ _)).trans
              (Nat.le_mul_of_pos_left _ (Nat.succ_pos s))) _),
          union_subset hEV (hTp T hT).2.2⟩
    · obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hxD
      obtain ⟨T, hT, hCT⟩ := mem_biUnion.mp hC
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hCT
      obtain ⟨h1, h2, h3⟩ :=
        ih (union_subset hEV (union_subset (hTp T hT).2.2 ((hneg T hT).1 B hB).2.2.2.2)) x hxC
      exact ⟨subset_union_left.trans h1, (h2.trans (Nat.add_le_add_right
        ((card_union_le E (T ∪ B)).trans (Nat.add_le_add_left
          ((card_union_le T B).trans (Nat.add_le_add (hTp T hT).2.1
            ((hneg T hT).1 B hB).2.2.2.1)) _)) _)).trans_eq (by ring), h3⟩

/-- Simultaneous truncation-weight and total-node-weight bounds for `cleanDiffAux`. -/
private theorem cleanDiffAux_weights_le {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items) :
    ∀ {s : ℕ} {E : Finset (Edge n)}, E ⊆ V →
      ∑ x ∈ (cleanDiffAux V p τ rPos thresh items s E).trunc, p ^ (x \ E).card ≤
          ((1 + cleanSpreadBound rPos (thresh 0 + 1)) *
            (2 : ℝ) ^ (E.card + s * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos) ^ s ∧
        ∑ x ∈ (cleanDiffAux V p τ rPos thresh items s E).nodes, p ^ (x \ E).card ≤
          (1 + cleanSpreadBound rPos (thresh 0 + 1)) *
            (1 + (1 + cleanSpreadBound rPos (thresh 0 + 1)) *
              (2 : ℝ) ^ (E.card + s * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos) ^ s := by
  set M := cleanSpreadBound rPos (thresh 0 + 1)
  have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos (by linarith [hth_nn 0])
  intro s
  induction s with
  | zero =>
    intro E _
    simp only [cleanDiffAux, pow_zero, sum_singleton, Finset.sdiff_self, card_empty, mul_one]
    exact ⟨by norm_num, by linarith⟩
  | succ s ih =>
    intro E hEV
    set W := (1 + M) * (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos
    obtain ⟨T_set, negF, _, _, htr, hnod, _, _, hTw, hnod_w, hTp, hneg⟩ :=
      cleanDiffAux_step_props hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems s (E := E)
    set D_br := T_set.biUnion fun T => (negF T).image (T ∪ ·)
    have hD_p : ∀ C ∈ D_br, Disjoint C E ∧ C.card ≤ rPos + rNeg ∧ C ⊆ V := fun _ hC => by
      obtain ⟨T, hT, hCT⟩ := mem_biUnion.mp hC
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hCT
      exact ⟨disjoint_union_left.mpr ⟨(hTp T hT).1, ((hneg T hT).1 B hB).2.2.1⟩,
        (card_union_le T B).trans (Nat.add_le_add (hTp T hT).2.1 ((hneg T hT).1 B hB).2.2.2.1),
        union_subset (hTp T hT).2.2 ((hneg T hT).1 B hB).2.2.2.2⟩
    have hW_ge : (1 + M) * ((2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos) ≤ W := by
      rw [show W = (1 + M) * ((2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos) by
        simp only [W]
        ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)) hγ0) (by positivity)) (by linarith)
    have hDw : weightSum p D_br ≤ W := by
      refine ((weightSum_biUnion_le_sum hp0 _ _).trans ?_).trans hW_ge
      refine (sum_le_sum fun T hT =>
          (sum_image_le_of_nonneg fun _ _ => pow_nonneg hp0 _).trans ?_).trans
        ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hTw (by positivity)))
      rw [sum_congr (g := fun B => p ^ T.card * p ^ B.card) rfl fun B hB => by
          rw [card_union_of_disjoint ((hneg T hT).1 B hB).2.1.symm, pow_add], ← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (weightSum_le_of_isSpread (fun B h => ((hneg T hT).1 B h).1) (hneg T hT).2)
        (pow_nonneg hp0 _)
    have hWm : ∀ C ∈ D_br, (1 + M) * (2 : ℝ) ^ ((E ∪ C).card + s * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos ≤
        W := fun C hC =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) ((Nat.add_le_add_right ((card_union_le E C).trans
          (Nat.add_le_add_left (hD_p C hC).2.1 _)) _).trans_eq (by ring)))
        (by linarith)) hγ0) (by positivity)
    have hbi : ∀ (f : Finset (Edge n) → PosDNF n) (R : ℝ),
        (∀ C ∈ D_br, f C ⊆ (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).nodes) →
        (∀ C ∈ D_br, ∑ x ∈ f C, p ^ (x \ (E ∪ C)).card ≤ R) →
        ∑ x ∈ D_br.biUnion f, p ^ (x \ E).card ≤ weightSum p D_br * R := fun f R hf_sub hf_w => by
      refine (sum_pow_sdiff_biUnion_le hp0 D_br f E).trans ?_
      rw [weightSum, sum_mul]
      refine sum_le_sum fun C hC => ?_
      rw [sum_congr (g := fun x => p ^ C.card * p ^ (x \ (E ∪ C)).card) rfl fun x hx => by
          have hECx := (cleanDiffAux_nodes_props hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one
            hth_nn hitems (union_subset hEV (hD_p C hC).2.2) x (hf_sub C hC hx)).1
          rw [← pow_add, show (x \ E).card = C.card + (x \ (E ∪ C)).card by
            have h1 := card_sdiff_add_card_eq_card (subset_union_left.trans hECx)
            have h2 := card_sdiff_add_card_eq_card hECx
            rw [card_union_of_disjoint (hD_p C hC).1.symm] at h2
            omega], ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hf_w C hC) (pow_nonneg hp0 _)
    rw [htr, hnod]
    refine ⟨(hbi _ (W ^ s) (fun _ _ => cleanDiffAux_trunc_subset_nodes _ _ _ _ _ _ _ _) fun C hC =>
        (ih (union_subset hEV (hD_p C hC).2.2)).1.trans (pow_le_pow_left₀ (by positivity)
          (hWm C hC) s)).trans ((mul_le_mul_of_nonneg_right hDw (by positivity)).trans_eq
            (pow_succ' W s).symm), ?_⟩
    have hsub_n : ∑ x ∈ D_br.biUnion
        (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).nodes),
        p ^ (x \ E).card ≤ (1 + M) * (W * (1 + W) ^ s) :=
      (hbi _ ((1 + M) * (1 + W) ^ s) (fun _ _ => Subset.rfl) fun C hC =>
        (ih (union_subset hEV (hD_p C hC).2.2)).2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hWm C hC)) s) (by linarith))).trans
        ((mul_le_mul_of_nonneg_right hDw (by positivity)).trans_eq (by ring))
    have h1W : (1 : ℝ) ≤ (1 + W) ^ s := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    rw [pow_succ']
    nlinarith only [hnod_w, hsub_n, h1W, hM0, sum_union_inter (s₁ := insert E (T_set.image (E ∪ ·)))
      (s₂ := D_br.biUnion fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).nodes)
      (f := fun x => p ^ (x \ E).card),
      sum_nonneg (s := insert E (T_set.image (E ∪ ·)) ∩ D_br.biUnion fun C =>
        (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).nodes)
        (f := fun x => p ^ (x \ E).card) fun _ _ => pow_nonneg hp0 _]

/-- Truncation weight bound for `cleanDiffAux`. -/
theorem cleanDiffAux_trunc_weight_le {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E : Finset (Edge n)} (hEV : E ⊆ V) :
    ∑ x ∈ (cleanDiffAux V p τ rPos thresh items s E).trunc, p ^ (x \ E).card ≤
      ((1 + cleanSpreadBound rPos (thresh 0 + 1)) *
        (2 : ℝ) ^ (E.card + s * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos) ^ s :=
  (cleanDiffAux_weights_le hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems hEV).1

/-- Total weight bound for all intermediate nodes of `cleanDiffAux`. -/
theorem cleanDiffAux_nodes_weight_le {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E : Finset (Edge n)} (hEV : E ⊆ V) :
    ∑ x ∈ (cleanDiffAux V p τ rPos thresh items s E).nodes, p ^ (x \ E).card ≤
      (1 + cleanSpreadBound rPos (thresh 0 + 1)) *
        (1 + (1 + cleanSpreadBound rPos (thresh 0 + 1)) *
          (2 : ℝ) ^ (E.card + s * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos) ^ s :=
  (cleanDiffAux_weights_le hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems hEV).2

/-- Extension-spread bound for `(cleanDiffAux ...).accept`: sums `p ^ #(x \ S)` over all accepted
sets `x` under the single-level spread budget `hγ_bound`, yielding a polynomial-in-`M` bound that
vertex subsampling subsequently shrinks back to `γ_{next}`. -/
theorem cleanDiffAux_sum_sdiff_le {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E : Finset (Edge n)} (hEV : E ⊆ V)
    (hγ_bound : (2 : ℝ) ^ (E.card + s * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos ≤ 1)
    (S : Finset (Edge n)) :
    ∑ x ∈ (cleanDiffAux V p τ rPos thresh items s E).accept, p ^ (x \ S).card ≤
      ((2 : ℝ) ^ (2 * (E.card + s * (rPos + rNeg) + S.card) + 2) *
        (1 + cleanSpreadBound rPos (thresh 0 + 1))) ^ s * p ^ (E \ S).card := by
  set M := cleanSpreadBound rPos (thresh 0 + 1)
  have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos (by linarith [hth_nn 0])
  induction s generalizing E with
  | zero =>
    simp only [cleanDiffAux, sum_empty, pow_zero, one_mul]
    exact pow_nonneg hp0 _
  | succ s ih =>
    set K := (2 : ℝ) ^ (2 * (E.card + (s + 1) * (rPos + rNeg) + S.card) + 2) * (1 + M)
    obtain ⟨T_set, negF, acc₀, hacc, _, _, hacc₀, hTsp, _, _, hTp, hneg⟩ :=
      cleanDiffAux_step_props hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems s (E := E)
    set D_br := T_set.biUnion fun T => (negF T).image (T ∪ ·)
    have hK_ge2 : 2 ≤ K :=
      (by norm_num : (2 : ℝ) ≤ 2 ^ 1 * 1).trans (mul_le_mul
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith) zero_le_one (by positivity))
    have hγE1 : (2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)) hγ0)
        (by positivity)).trans hγ_bound
    have hDs : ∑ C ∈ D_br, p ^ (C \ (E ∪ S)).card ≤ K / 2 := by
      have hKhalf : (2 : ℝ) ^ (2 * (E ∪ S).card + 1) * (1 + M) ≤ K / 2 := by
        rw [le_div_iff₀ (by norm_num), mul_right_comm, ← pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by
          have := card_union_le E S
          omega)) (by linarith)
      refine ((sum_pow_sdiff_biUnion_le hp0 T_set _ (E ∪ S)).trans ?_).trans hKhalf
      refine (?_ : ∑ T ∈ T_set, ∑ C ∈ (negF T).image (T ∪ ·), p ^ (C \ (E ∪ S)).card ≤
          (∑ T ∈ T_set, p ^ (T \ (E ∪ S)).card) * ((2 : ℝ) ^ (E ∪ S).card * 2)).trans
        ((mul_le_mul_of_nonneg_right (sum_sdiff_all_le hp0 hTsp (E ∪ S)) (by positivity)).trans_eq
          (by
            rw [pow_succ, two_mul, pow_add]
            ring))
      rw [sum_mul]
      refine sum_le_sum fun T hT => (sum_image_le_of_nonneg fun _ _ => pow_nonneg hp0 _).trans ?_
      rw [sum_congr (g := fun B => p ^ (T \ (E ∪ S)).card * p ^ (B \ (E ∪ S)).card) rfl
          fun B hB => by
            rw [union_sdiff_distrib,
              card_union_of_disjoint (((hneg T hT).1 B hB).2.1.symm.mono sdiff_subset sdiff_subset),
              pow_add], ← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_sdiff_all_le hp0 (hneg T hT).2 (E ∪ S)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (pow_nonneg hp0 _)
    have hbr : ∑ x ∈ D_br.biUnion
        (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).accept),
        p ^ (x \ S).card ≤ (K / 2) * K ^ s * p ^ (E \ S).card := by
      refine (sum_pow_sdiff_biUnion_le hp0 D_br _ S).trans ?_
      refine (?_ : _ ≤ (∑ C ∈ D_br, p ^ (C \ (E ∪ S)).card) * K ^ s * p ^ (E \ S).card).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDs (by positivity))
          (pow_nonneg hp0 _))
      rw [sum_mul, sum_mul]
      refine sum_le_sum fun C hC => ?_
      obtain ⟨T, hT, hCT⟩ := mem_biUnion.mp hC
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hCT
      have hce : (E ∪ (T ∪ B)).card + s * (rPos + rNeg) ≤ E.card + (s + 1) * (rPos + rNeg) :=
        (Nat.add_le_add_right ((card_union_le E (T ∪ B)).trans (Nat.add_le_add_left
          ((card_union_le T B).trans (Nat.add_le_add (hTp T hT).2.1
            ((hneg T hT).1 B hB).2.2.2.1)) _)) _).trans_eq (by ring)
      have hγ_sub : (2 : ℝ) ^ ((E ∪ (T ∪ B)).card + s * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos ≤ 1 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hce) hγ0) (by positivity)).trans hγ_bound
      refine (ih (union_subset hEV
        (union_subset (hTp T hT).2.2 ((hneg T hT).1 B hB).2.2.2.2)) hγ_sub).trans ?_
      have hcard : ((E ∪ (T ∪ B)) \ S).card = (E \ S).card + ((T ∪ B) \ (E ∪ S)).card := by
        rw [show (E ∪ (T ∪ B)) \ S = (E \ S) ∪ ((T ∪ B) \ (E ∪ S)) by
            ext e
            simp only [mem_sdiff, mem_union]
            tauto,
          card_union_of_disjoint (disjoint_left.mpr fun e h1 h2 =>
            (mem_sdiff.mp h2).2 (mem_union_left S (mem_sdiff.mp h1).1))]
      rw [hcard, pow_add p, show p ^ ((T ∪ B) \ (E ∪ S)).card * K ^ s * p ^ (E \ S).card =
        K ^ s * (p ^ (E \ S).card * p ^ ((T ∪ B) \ (E ∪ S)).card) by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith)) s)
        (by positivity)
    rw [hacc]
    have h1K : (1 : ℝ) ≤ (K / 2) * K ^ s := by
      have hKs : (1 : ℝ) ≤ K ^ s := one_le_pow₀ (by linarith only [hK_ge2])
      nlinarith only [hK_ge2, hKs]
    have hpE : (0 : ℝ) ≤ p ^ (E \ S).card := pow_nonneg hp0 _
    rcases hacc₀ with rfl | rfl
    · rw [empty_union, pow_succ']
      nlinarith only [hbr, h1K, hpE]
    · rw [singleton_union]
      refine (sum_pow_sdiff_insert_le hp0 E S _).trans ?_
      rw [pow_succ']
      nlinarith only [hbr, h1K, hpE]

/-- Transfer of `Small k`-or-singleton witnesses from `items` to `posItems E items`. -/
private theorem posItems_smallOn_or_singleton {k : ℕ} {items : List (PairTerm n)}
    {E G E_X : Finset (Edge n)} (hEG : E ⊆ G ∪ E_X)
    (hitems_sm : ∀ item ∈ items, item.pos ⊆ G ∪ E_X →
      (RossmanClique.Small k (item.pos ∩ E_X) ∨ ∃ e : Edge n, item.pos = {e}) ∧
        ∀ B₀ ∈ item.neg, B₀ ⊆ G ∪ E_X → RossmanClique.Small k (B₀ ∩ E_X)) :
    ∀ item ∈ posItems E items, item.pos ⊆ G ∪ E_X →
      (RossmanClique.Small k (item.pos ∩ E_X) ∨ ∃ e : Edge n, item.pos = {e}) ∧
        ∀ B₀ ∈ item.neg, B₀ ⊆ G ∪ E_X → RossmanClique.Small k (B₀ ∩ E_X) := by
  intro _ hit' hit'G
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hit'
  obtain ⟨hitm, hcond⟩ := List.mem_filter.mp hit
  have hres := hitems_sm it hitm ((sdiff_le_iff.mp hit'G).trans (union_subset hEG Subset.rfl))
  refine ⟨hres.1.imp (fun hsm => hsm.mono (inter_subset_inter sdiff_subset Subset.rfl))
      fun ⟨e, heq⟩ => ⟨e, by
        have heE : e ∉ E := fun h => (of_decide_eq_true hcond).1 (heq ▸ singleton_subset_iff.mpr h)
        dsimp only
        rw [heq]
        exact sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr heE)⟩,
    fun B₀ hB₀ hB₀G => ?_⟩
  obtain ⟨_, _, B_orig, hBo, _, rfl⟩ := mem_reduceDNF_props hB₀
  exact (hres.2 B_orig hBo ((sdiff_le_iff.mp hB₀G).trans (union_subset hEG Subset.rfl))).mono
    (inter_subset_inter sdiff_subset Subset.rfl)

/-- Prefix `Small k` witness lemma for `cleanDiffAux`: if any accepted set `x` or any negative
guard term `T ∈ cleanDiffNeg ... x` violates `Small k (· ∩ E_X)` on `G ∪ E_X`, then some node
`y ∈ nodes` satisfies `y ⊆ G ∪ E_X` and `potential k (y ∩ E_X) ≥ (k + 1) / 4`. -/
theorem cleanDiffAux_exists_high_potential {k : ℕ} (hk : 3 ≤ k)
    {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E G E_X : Finset (Edge n)}
    (hEV : E ⊆ V) (hE : RossmanClique.Small k (E ∩ E_X))
    (hgood : ∀ x ∈ (cleanDiffAux V p τ rPos thresh items s E).nodes,
      ∀ b ∈ (cleanAt V p τ rPos thresh items x).batches, b.GoodOn G E_X)
    (hitems_sm : ∀ item ∈ items, item.pos ⊆ G ∪ E_X →
      (RossmanClique.Small k (item.pos ∩ E_X) ∨ ∃ e : Edge n, item.pos = {e}) ∧
        ∀ B₀ ∈ item.neg, B₀ ⊆ G ∪ E_X → RossmanClique.Small k (B₀ ∩ E_X))
    {x : Finset (Edge n)} (hx : x ∈ (cleanDiffAux V p τ rPos thresh items s E).accept)
    (hxG : x ⊆ G ∪ E_X)
    (hfail : ¬RossmanClique.Small k (x ∩ E_X) ∨
      ∃ T ∈ cleanDiffNeg V p τ rPos thresh items x,
        T ⊆ G ∪ E_X ∧ ¬RossmanClique.Small k (T ∩ E_X)) :
    ∃ y ∈ (cleanDiffAux V p τ rPos thresh items s E).nodes,
      y ⊆ G ∪ E_X ∧ ((k : ℝ) + 1) / 4 ≤ potential k (y ∩ E_X) := by
  induction s generalizing E with
  | zero => simp [cleanDiffAux] at hx
  | succ s ih =>
    have hEG : E ⊆ G ∪ E_X :=
      (cleanDiffAux_nodes_props hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems hEV x
        (cleanDiffAux_accept_subset_nodes _ _ _ _ _ _ _ _ hx)).1.trans hxG
    have hsubG : ∀ {C : Finset (Edge n)}, E ∪ C ⊆ V →
        x ∈ (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).accept → E ∪ C ⊆ G ∪ E_X :=
      fun {C} hECV hxC => (cleanDiffAux_nodes_props hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one
        hth_nn hitems hECV x (cleanDiffAux_accept_subset_nodes _ _ _ _ _ _ _ _ hxC)).1.trans hxG
    have hsplit : ∀ {E' C : Finset (Edge n)} {N : PosDNF n},
        RossmanClique.Small k (E' ∩ E_X) → E' ∪ C ⊆ V →
        (cleanDiffAux V p τ rPos thresh items s (E' ∪ C)).nodes ⊆ N →
        (∀ z ∈ N, ∀ b ∈ (cleanAt V p τ rPos thresh items z).batches, b.GoodOn G E_X) →
        x ∈ (cleanDiffAux V p τ rPos thresh items s (E' ∪ C)).accept →
        RossmanClique.Small k (C ∩ E_X) →
        ∃ y ∈ N, y ⊆ G ∪ E_X ∧ ((k : ℝ) + 1) / 4 ≤ potential k (y ∩ E_X) :=
      fun {E'} {C} {_} hE' hECV hsub hg hxC hCsm => by
        by_cases hsm : RossmanClique.Small k ((E' ∪ C) ∩ E_X)
        · obtain ⟨y, hy, hyG, hpot⟩ := ih hECV hsm (fun z hz => hg z (hsub hz)) hxC
          exact ⟨y, hsub hy, hyG, hpot⟩
        · exact ⟨E' ∪ C, hsub (cleanDiffAux_self_mem_nodes _ _ _ _ _ _ _ _),
            (cleanDiffAux_nodes_props hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems
              hECV x (cleanDiffAux_accept_subset_nodes _ _ _ _ _ _ _ _ hxC)).1.trans hxG,
            potential_ge_of_small_union_or_singleton hk hE' (Or.inl hCsm) hsm⟩
    have hgoodE := hgood E (cleanDiffAux_self_mem_nodes _ _ _ _ _ _ _ _)
    rw [cleanDiffAux] at hx hgood ⊢
    cases hzn : zeroNegs E items with
    | cons D₀ _ =>
      simp only [hzn] at hx hgood ⊢
      obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
      obtain ⟨it, hit, hsub_it, _, rfl⟩ := mem_zeroNegs.mp (hzn ▸ List.mem_cons_self)
      obtain ⟨_, _, B_orig, hBo, _, rfl⟩ := mem_reduceDNF_props hB
      have hEBV : E ∪ (B_orig \ E) ⊆ V :=
        union_subset hEV (sdiff_subset.trans ((hitems it hit).2.2.2.1 B_orig hBo).2.2)
      have hBoG : B_orig ⊆ G ∪ E_X := (sdiff_le_iff.mp
        (subset_union_right.trans (hsubG hEBV hxB))).trans (union_subset hEG Subset.rfl)
      exact hsplit hE hEBV (fun _ hz => mem_insert_of_mem (mem_biUnion.mpr ⟨_, hB, hz⟩)) hgood hxB
        (((hitems_sm it hit (hsub_it.trans hEG)).2 B_orig hBo hBoG).mono
          (inter_subset_inter sdiff_subset Subset.rfl))
    | nil =>
      simp only [hzn] at hx hgood ⊢
      set st := cleanAt V p τ rPos thresh items E
      have hinv := cleanAt_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems E
      have hst_sm := greedyClean_smallOn_or_singleton (by omega : 1 ≤ k) hinv hgoodE
        (posItems_smallOn_or_singleton hEG hitems_sm)
      split_ifs at hx hgood ⊢ with hh
      · dsimp only at hx hgood ⊢
        obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
        have h0 : (∅ : Finset (Edge n)) ∈ st.blocked := hinv.halted_iff.mp hh
        have hEBV : E ∪ B ⊆ V :=
          union_subset hEV (((hinv.neg_props ∅ h0).1 B hB).2.2.trans sdiff_subset)
        exact hsplit hE hEBV (fun _ hz => mem_insert_of_mem (mem_biUnion.mpr ⟨B, hB, hz⟩)) hgood hxB
          ((hst_sm ∅ h0 (empty_subset _)).2 B hB (subset_union_right.trans (hsubG hEBV hxB)))
      · dsimp only at hx hgood ⊢
        rcases mem_insert.mp hx with rfl | hx'
        · rcases hfail with hnotE | ⟨T, hT, hTG, hnotT⟩
          · exact absurd hE hnotE
          · exact ⟨x ∪ T, mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨T, hT, rfl⟩)),
              union_subset hEG hTG, potential_ge_of_small_union_or_singleton hk hE
                (hst_sm T hT hTG).1 fun hsm =>
                  hnotT (hsm.mono (inter_subset_inter subset_union_right Subset.rfl))⟩
        · obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hx'
          obtain ⟨T, hT, hCT⟩ := mem_biUnion.mp hC
          obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hCT
          have hECV : E ∪ (T ∪ B₀) ⊆ V := union_subset hEV (union_subset
            ((hinv.blocked_sub T hT).2.trans sdiff_subset)
            (((hinv.neg_props T hT).1 B₀ hB₀).2.2.trans sdiff_subset))
          have hECG := hsubG hECV hxC
          have hTG : T ⊆ G ∪ E_X := (subset_union_left.trans subset_union_right).trans hECG
          have hTpair := hst_sm T hT hTG
          by_cases hETsm : RossmanClique.Small k ((E ∪ T) ∩ E_X)
          · exact hsplit hETsm (union_assoc E T B₀ ▸ hECV)
              (fun _ hz => mem_insert_of_mem (mem_union_right _
                (mem_biUnion.mpr ⟨_, hC, union_assoc E T B₀ ▸ hz⟩)))
              hgood (union_assoc E T B₀ ▸ hxC)
              (hTpair.2 B₀ hB₀ ((subset_union_right.trans subset_union_right).trans hECG))
          · exact ⟨E ∪ T, mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨T, hT, rfl⟩)),
              union_subset hEG hTG, potential_ge_of_small_union_or_singleton hk hE hTpair.1 hETsm⟩

end Cslib.Circuits.Boolean.RossmanClique
