/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.GreedyClean
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Positivity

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
  simp only [zeroNegs, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]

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
    have hbi : ∀ D : PosDNF n,
        D.biUnion (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).accept) ⊆
          D.biUnion (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).nodes) ∧
        D.biUnion (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).trunc) ⊆
          D.biUnion (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).nodes) := fun D =>
      ⟨biUnion_subset.mpr fun C hC => (ih (E ∪ C)).1.trans
          (fun _ hx => mem_biUnion.mpr ⟨C, hC, hx⟩),
       biUnion_subset.mpr fun C hC => (ih (E ∪ C)).2.trans
          (fun _ hx => mem_biUnion.mpr ⟨C, hC, hx⟩)⟩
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
    have hlift : ∀ {C : Finset (Edge n)} {A Tr N : PosDNF n}, C ⊆ G ∪ E_X →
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
      exact hlift hBG (fun _ hx => mem_biUnion.mpr ⟨_, hB, hx⟩)
        (fun _ hx => mem_biUnion.mpr ⟨_, hB, hx⟩)
        (fun _ hx => mem_insert_of_mem (mem_biUnion.mpr ⟨_, hB, hx⟩)) hgood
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
      · obtain ⟨B, hB, hBG⟩ := hneg_ev (hinv.halted_iff.mp hh) (empty_subset _)
          (hgood E (mem_insert_self _ _))
        exact hlift hBG (fun _ hx => mem_biUnion.mpr ⟨_, hB, hx⟩)
          (fun _ hx => mem_biUnion.mpr ⟨_, hB, hx⟩)
          (fun _ hx => mem_insert_of_mem (mem_biUnion.mpr ⟨_, hB, hx⟩)) hgood
      · by_cases hblk : st.blocked.eval (G ∪ E_X)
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
  let res := cleanDiffAux V p τ rPos thresh items (s + 1) E
  let sub := fun C => cleanDiffAux V p τ rPos thresh items s (E ∪ C)
  suffices (∃ D₀ : PosDNF n, (res.accept = D₀.biUnion (fun C => (sub C).accept) ∧
      res.trunc = D₀.biUnion (fun C => (sub C).trunc) ∧
      res.nodes = insert E (D₀.biUnion (fun C => (sub C).nodes))) ∧
      (∀ B ∈ D₀, B.Nonempty ∧ Disjoint B E ∧ B.card ≤ rNeg ∧ B ⊆ V) ∧
      IsSpread p ((2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos) D₀) ∨
      (zeroNegs E items = [] ∧ (cleanAt V p τ rPos thresh items E).halted = false) by
    rcases this with ⟨D₀, ⟨ha, ht, hn⟩, hD₀, hD₀sp⟩ | ⟨hzn, hh⟩
    · exact ⟨{∅}, fun _ => D₀, ∅, by simpa using ha, by simpa using ht, by simpa using hn,
        Or.inl rfl, fun _ => (extSum_eq_zero_of_width (D := {∅}) (r := 0)
          (fun _ hA => by rw [mem_singleton.mp hA, card_empty]) (Nat.zero_le _)).symm ▸ hM0,
        by simpa [weightSum] using hM0, by simpa using hM0,
        fun _ h => mem_singleton.mp h ▸ by simp, fun _ h => mem_singleton.mp h ▸
          ⟨fun B hB => ⟨(hD₀ B hB).1, disjoint_empty_right _, (hD₀ B hB).2⟩, hD₀sp⟩⟩
    · set st := cleanAt V p τ rPos thresh items E
      have hinv := cleanAt_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems E
      have h0 : ∅ ∉ st.blocked := fun h => Bool.noConfusion ((hinv.halted_iff.mpr h).symm.trans hh)
      have hbsp : IsSpread p M st.blocked :=
        erase_eq_of_notMem h0 ▸ greedyClean_isSpread hp0 hrPos hth_anti hth_one hinv
      have hbp : ∀ T ∈ st.blocked, Disjoint T E ∧ T.card ≤ rPos ∧ T ⊆ V := fun T hT =>
        ⟨disjoint_of_subset_left (hinv.blocked_sub T hT).2 disjoint_sdiff_self_left,
          (hinv.blocked_sub T hT).1, (hinv.blocked_sub T hT).2.trans sdiff_subset⟩
      have hbw := weightSum_le_of_isSpread (fun _ h => ne_empty_iff_nonempty.mp (h0 <| · ▸ h)) hbsp
      exact ⟨st.blocked, st.neg, {E},
        by simp only [cleanDiffAux, hzn, st, hh, Bool.false_eq_true, ↓reduceIte, singleton_union],
        by simp only [cleanDiffAux, hzn, st, hh, Bool.false_eq_true, ↓reduceIte],
        by simp only [cleanDiffAux, hzn, st, hh, Bool.false_eq_true, ↓reduceIte, insert_union],
        Or.inr rfl, hbsp, by linarith, (sum_pow_sdiff_insert_le hp0 E E _).trans
          (add_le_add (by simp) ((sum_image_le_of_nonneg fun _ _ => pow_nonneg hp0 _).trans
            ((sum_congr rfl fun T h => by rw [union_sdiff_cancel_left (hbp T h).1.symm]).trans_le
              hbw))), hbp,
        fun T hT => let ⟨h1, h2, h3⟩ := hinv.neg_props T hT
          ⟨fun B hB => ⟨(h1 B hB).1, h3 B hB,
              disjoint_of_subset_left (h1 B hB).2.2 disjoint_sdiff_self_left,
              (h1 B hB).2.1, (h1 B hB).2.2.trans sdiff_subset⟩,
            h2.mono_gamma (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ ((one_le_inv₀ hτ0).mpr hτ1) (Nat.sub_le rPos T.card))
              (by positivity))⟩⟩
  cases hzn : zeroNegs E items with
  | cons D₀ _ =>
    obtain ⟨it, hit, _, _, rfl⟩ := mem_zeroNegs.mp (hzn ▸ List.mem_cons_self)
    exact Or.inl ⟨_, by simp only [res, sub, cleanDiffAux, hzn, and_self], fun B hB =>
        let ⟨hne, hdisj, Bo, hBo, _, heq⟩ := mem_reduceDNF_props hB
        ⟨hne, hdisj, heq ▸ (card_le_card sdiff_subset).trans ((hitems it hit).2.2.2.1 Bo hBo).2.1,
          heq ▸ sdiff_subset.trans ((hitems it hit).2.2.2.1 Bo hBo).2.2⟩,
      (isSpread_reduceDNF hp0 hγ0 (hitems it hit).2.2.2.2.1 E).mono_gamma
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ((one_le_inv₀ hτ0).mpr hτ1)))⟩
  | nil =>
    exact if hh : (cleanAt V p τ rPos thresh items E).halted = true then
      let hinv := cleanAt_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems E
      let hnp := hinv.neg_props ∅ (hinv.halted_iff.mp hh)
      Or.inl ⟨_, by simp only [res, sub, cleanDiffAux, hzn, hh, ↓reduceIte, and_self], fun B hB =>
          ⟨(hnp.1 B hB).1, disjoint_of_subset_left (hnp.1 B hB).2.2 disjoint_sdiff_self_left,
            (hnp.1 B hB).2.1, (hnp.1 B hB).2.2.trans sdiff_subset⟩,
        by simpa only [card_empty, Nat.sub_zero] using hnp.2.1⟩
    else Or.inr ⟨rfl, Bool.eq_false_iff.mpr hh⟩

/-- Shared membership properties of a branching step
`C ∈ T_set.biUnion (fun T => (negF T).image (T ∪ ·))`. -/
private theorem mem_step_branch_props {V E C : Finset (Edge n)} {rPos rNeg : ℕ}
    {T_set : PosDNF n} {negF : Finset (Edge n) → PosDNF n}
    (hTp : ∀ T ∈ T_set, Disjoint T E ∧ T.card ≤ rPos ∧ T ⊆ V)
    (hneg : ∀ T ∈ T_set, ∀ B ∈ negF T,
      B.Nonempty ∧ Disjoint B T ∧ Disjoint B E ∧ B.card ≤ rNeg ∧ B ⊆ V)
    (hC : C ∈ T_set.biUnion fun T => (negF T).image (T ∪ ·)) :
    Disjoint C E ∧ C.card ≤ rPos + rNeg ∧ C ⊆ V := by
  obtain ⟨T, hT, hCT⟩ := mem_biUnion.mp hC
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hCT
  exact ⟨disjoint_union_left.mpr ⟨(hTp T hT).1, (hneg T hT B hB).2.2.1⟩,
    (card_union_le T B).trans (Nat.add_le_add (hTp T hT).2.1 (hneg T hT B hB).2.2.2.1),
    union_subset (hTp T hT).2.2 (hneg T hT B hB).2.2.2.2⟩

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
        have := card_union_le E T
        have := (hTp T hT).2.1
        exact ⟨subset_union_left, by nlinarith, union_subset hEV (hTp T hT).2.2⟩
    · obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hxD
      have hCp := mem_step_branch_props hTp (fun T hT => (hneg T hT).1) hC
      obtain ⟨h1, h2, h3⟩ := ih (union_subset hEV hCp.2.2) x hxC
      have := card_union_le E C
      exact ⟨subset_union_left.trans h1, by nlinarith [hCp.2.1], h3⟩

/-- Shared `sdiff`-weight bound across a branching step
`T_set.biUnion (fun T => (negF T).image (T ∪ ·))`. -/
private theorem sum_pow_sdiff_branch_le {p R : ℝ} (hp0 : 0 ≤ p)
    {T_set : PosDNF n} {negF : Finset (Edge n) → PosDNF n} {S : Finset (Edge n)}
    (hdisj : ∀ T ∈ T_set, ∀ B ∈ negF T, Disjoint B T)
    (hneg : ∀ T ∈ T_set, ∑ B ∈ negF T, p ^ (B \ S).card ≤ R) :
    ∑ C ∈ T_set.biUnion (fun T => (negF T).image (T ∪ ·)), p ^ (C \ S).card ≤
      (∑ T ∈ T_set, p ^ (T \ S).card) * R := by
  refine (sum_pow_sdiff_biUnion_le hp0 T_set _ S).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun T hT => (sum_image_le_of_nonneg fun _ _ => pow_nonneg hp0 _).trans ?_
  rw [sum_congr (g := fun B => p ^ (T \ S).card * p ^ (B \ S).card) rfl fun B hB => by
      rw [union_sdiff_distrib,
        card_union_of_disjoint ((hdisj T hT B hB).symm.mono sdiff_subset sdiff_subset), pow_add],
    ← mul_sum]
  exact mul_le_mul_of_nonneg_left (hneg T hT) (pow_nonneg hp0 _)

/-- Simultaneous truncation-weight and total-node-weight bounds for `cleanDiffAux`. -/
private theorem cleanDiffAux_weights_le {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E : Finset (Edge n)} (hEV : E ⊆ V) :
    ∑ x ∈ (cleanDiffAux V p τ rPos thresh items s E).trunc, p ^ (x \ E).card ≤
        ((1 + cleanSpreadBound rPos (thresh 0 + 1)) *
          (2 : ℝ) ^ (E.card + s * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos) ^ s ∧
      ∑ x ∈ (cleanDiffAux V p τ rPos thresh items s E).nodes, p ^ (x \ E).card ≤
        (1 + cleanSpreadBound rPos (thresh 0 + 1)) *
          (1 + (1 + cleanSpreadBound rPos (thresh 0 + 1)) *
            (2 : ℝ) ^ (E.card + s * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos) ^ s := by
  set M := cleanSpreadBound rPos (thresh 0 + 1)
  have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos (by linarith [hth_nn 0])
  induction s generalizing E with
  | zero => exact ⟨by simp [cleanDiffAux], by simpa [cleanDiffAux] using hM0⟩
  | succ s ih =>
    set W := (1 + M) * (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos
    obtain ⟨T_set, negF, _, _, htr, hnod, _, _, hTw, hnod_w, hTp, hneg⟩ :=
      cleanDiffAux_step_props hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems s (E := E)
    set D_br := T_set.biUnion fun T => (negF T).image (T ∪ ·)
    have hD_p : ∀ C ∈ D_br, Disjoint C E ∧ C.card ≤ rPos + rNeg ∧ C ⊆ V :=
      fun _ hC => mem_step_branch_props hTp (fun T hT => (hneg T hT).1) hC
    have hDw : weightSum p D_br ≤ W := by
      have h1 : weightSum p D_br ≤ weightSum p T_set * ((2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos) := by
        simpa only [weightSum, sdiff_empty] using
          sum_pow_sdiff_branch_le hp0 (S := ∅) (fun T hT B hB => ((hneg T hT).1 B hB).2.1)
            fun T hT => by simpa only [weightSum, sdiff_empty] using
              weightSum_le_of_isSpread (fun B h => ((hneg T hT).1 B h).1) (hneg T hT).2
      refine h1.trans ?_
      rw [← mul_assoc, ← mul_assoc]
      dsimp only [W]
      gcongr
      · norm_num
      · exact Nat.le_add_right _ _
    have hWm : ∀ C ∈ D_br,
        (1 + M) * (2 : ℝ) ^ ((E ∪ C).card + s * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos ≤ W :=
      fun C hC => by
        have hpow : (2 : ℝ) ^ ((E ∪ C).card + s * (rPos + rNeg)) ≤
            (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) :=
          pow_le_pow_right₀ (by norm_num) (by nlinarith [card_union_le E C, (hD_p C hC).2.1])
        dsimp only [W]
        gcongr
    have hbi : ∀ (f : Finset (Edge n) → PosDNF n) (R : ℝ),
        (∀ C ∈ D_br, f C ⊆ (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).nodes ∧
          ∑ x ∈ f C, p ^ (x \ (E ∪ C)).card ≤ R) →
        ∑ x ∈ D_br.biUnion f, p ^ (x \ E).card ≤ weightSum p D_br * R := fun f R hf =>
      (sum_pow_sdiff_biUnion_le hp0 D_br f E).trans <|
        (sum_le_sum (g := fun C => p ^ C.card * R) fun C hC => by
          rw [sum_congr (g := fun x => p ^ C.card * p ^ (x \ (E ∪ C)).card) rfl fun x hx => by
              have := (cleanDiffAux_nodes_props hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one
                hth_nn hitems (union_subset hEV (hD_p C hC).2.2) x ((hf C hC).1 hx)).1
              have := (hD_p C hC).1
              rw [← pow_add, show (x \ E).card = C.card + (x \ (E ∪ C)).card by finset_card],
            ← mul_sum]
          exact mul_le_mul_of_nonneg_left (hf C hC).2 (pow_nonneg hp0 _)).trans_eq
          (by rw [weightSum, sum_mul])
    rw [htr, hnod]
    refine ⟨(hbi _ (W ^ s) fun C hC => ⟨cleanDiffAux_trunc_subset_nodes ..,
        (ih (union_subset hEV (hD_p C hC).2.2)).1.trans
          (pow_le_pow_left₀ (by positivity) (hWm C hC) s)⟩).trans
        ((mul_le_mul_of_nonneg_right hDw (by positivity)).trans_eq (pow_succ' W s).symm),
      (sum_union_le_of_nonneg fun _ _ => pow_nonneg hp0 _).trans <| by
        have hsub_n := (hbi _ ((1 + M) * (1 + W) ^ s) fun C hC => ⟨Subset.rfl,
            (ih (union_subset hEV (hD_p C hC).2.2)).2.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hWm C hC)) s)
              (by linarith))⟩).trans (mul_le_mul_of_nonneg_right hDw (by positivity))
        rw [pow_succ']
        nlinarith only [hnod_w, hsub_n,
          one_le_pow₀ (le_add_of_nonneg_right (by positivity : 0 ≤ W)) (n := s), hM0]⟩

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
    set A_br := D_br.biUnion fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).accept
    have hK_ge2 : 2 ≤ K := (by norm_num : (2 : ℝ) ≤ 2 ^ 1 * 1).trans (mul_le_mul
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith) zero_le_one (by positivity))
    have hγE1 : (2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos ≤ 1 := hγ_bound.trans' (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)) hγ0)
      (by positivity))
    have hDs : ∑ C ∈ D_br, p ^ (C \ (E ∪ S)).card ≤ K / 2 := by
      refine ((sum_pow_sdiff_branch_le (R := (2 : ℝ) ^ (E ∪ S).card * 2) hp0
          (fun T hT B hB => ((hneg T hT).1 B hB).2.1) fun T hT =>
        (sum_sdiff_all_le hp0 (hneg T hT).2 (E ∪ S)).trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))).trans <|
        (mul_le_mul_of_nonneg_right (sum_sdiff_all_le hp0 hTsp (E ∪ S))
          (by positivity : 0 ≤ (2 : ℝ) ^ (E ∪ S).card * 2)).trans_eq
          (c := (2 : ℝ) ^ (2 * (E ∪ S).card + 1) * (1 + M)) (by
            rw [pow_succ, two_mul, pow_add]
            ring)).trans ?_
      rw [le_div_iff₀ (by norm_num), mul_right_comm, ← pow_succ]
      have := card_union_le E S
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith)
    have hbr : ∑ x ∈ A_br, p ^ (x \ S).card ≤ (K / 2) * K ^ s * p ^ (E \ S).card := by
      refine (sum_pow_sdiff_biUnion_le hp0 D_br _ S).trans <|
        (?_ : _ ≤ (∑ C ∈ D_br, p ^ (C \ (E ∪ S)).card) * K ^ s * p ^ (E \ S).card).trans
          (by gcongr)
      rw [sum_mul, sum_mul]
      refine sum_le_sum fun C hC => ?_
      have hCp := mem_step_branch_props hTp (fun T hT => (hneg T hT).1) hC
      have hce : (E ∪ C).card + s * (rPos + rNeg) ≤ E.card + (s + 1) * (rPos + rNeg) := by
        have := card_union_le E C
        nlinarith [hCp.2.1]
      refine (ih (union_subset hEV hCp.2.2) (hγ_bound.trans' (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hce) hγ0)
        (by positivity)))).trans ?_
      rw [show ((E ∪ C) \ S).card = (E \ S).card + (C \ (E ∪ S)).card by finset_card, pow_add p,
        show p ^ (C \ (E ∪ S)).card * K ^ s * p ^ (E \ S).card =
          K ^ s * (p ^ (E \ S).card * p ^ (C \ (E ∪ S)).card) by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith)) s)
        (by positivity)
    rw [hacc]
    have h1K : (1 : ℝ) ≤ (K / 2) * K ^ s := by
      nlinarith only [hK_ge2, one_le_pow₀ (by linarith only [hK_ge2] : (1 : ℝ) ≤ K) (n := s)]
    have hpE : (0 : ℝ) ≤ p ^ (E \ S).card := pow_nonneg hp0 _
    rcases hacc₀ with rfl | rfl
    · rw [empty_union, pow_succ']
      nlinarith only [hbr, h1K, hpE]
    · rw [singleton_union, pow_succ']
      nlinarith only [sum_pow_sdiff_insert_le hp0 E S A_br, hbr, h1K, hpE]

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
  set cd := cleanDiffAux V p τ rPos thresh items
  induction s generalizing E with
  | zero => simp [cd] at hx
  | succ s ih =>
    have haccG : ∀ {m E'}, E' ⊆ V → x ∈ (cd m E').accept → E' ⊆ G ∪ E_X := fun hV hxa =>
      (cleanDiffAux_nodes_props hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems hV x
        (cleanDiffAux_accept_subset_nodes _ _ _ _ _ _ _ _ hxa)).1.trans hxG
    have hEG := haccG hEV hx
    have hsplit : ∀ {N E' C}, RossmanClique.Small k (E' ∩ E_X) → E' ∪ C ⊆ V →
        (cd s (E' ∪ C)).nodes ⊆ N →
        (∀ z ∈ N, ∀ b ∈ (cleanAt V p τ rPos thresh items z).batches, b.GoodOn G E_X) →
        x ∈ (cd s (E' ∪ C)).accept → (C ⊆ G ∪ E_X → RossmanClique.Small k (C ∩ E_X)) →
        ∃ y ∈ N, y ⊆ G ∪ E_X ∧ ((k : ℝ) + 1) / 4 ≤ potential k (y ∩ E_X) :=
      fun hE' hV hsub hg hxC hCsm => if hsm : RossmanClique.Small k ((_ ∪ _) ∩ E_X) then
        (ih hV hsm (fun z hz => hg z (hsub hz)) hxC).imp fun _ ⟨hy, h⟩ => ⟨hsub hy, h⟩
      else ⟨_ ∪ _, hsub (cleanDiffAux_self_mem_nodes ..), haccG hV hxC,
        potential_ge_of_small_union_or_singleton hk hE'
          (Or.inl (hCsm (subset_union_right.trans (haccG hV hxC)))) hsm⟩
    dsimp only [cd] at hgood hx ⊢
    unfold cleanDiffAux at hgood hx ⊢
    cases hzn : zeroNegs E items with
    | cons D₀ _ =>
      simp only [hzn] at hgood hx ⊢
      obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
      obtain ⟨it, hit, hsi, _, rfl⟩ := mem_zeroNegs.mp (hzn ▸ List.mem_cons_self)
      obtain ⟨_, _, Bo, hBo, _, rfl⟩ := mem_reduceDNF_props hB
      exact hsplit hE (union_subset hEV (sdiff_subset.trans ((hitems it hit).2.2.2.1 Bo hBo).2.2))
        (fun _ hz => mem_insert_of_mem (mem_biUnion.mpr ⟨_, hB, hz⟩)) hgood hxB fun hBG =>
          ((hitems_sm it hit (hsi.trans hEG)).2 Bo hBo ((sdiff_le_iff.mp hBG).trans (union_subset
            hEG Subset.rfl))).mono (inter_subset_inter sdiff_subset Subset.rfl)
    | nil =>
      simp only [hzn] at hgood hx ⊢
      have hinv := cleanAt_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems E
      have hst_sm := greedyClean_smallOn_or_singleton (by omega : 1 ≤ k) hinv (hgood E (by
        split_ifs <;> exact mem_insert_self _ _)) (posItems_smallOn_or_singleton hEG hitems_sm)
      split_ifs at hgood hx ⊢ with hh
      · obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
        have h0 := hinv.halted_iff.mp hh
        exact hsplit hE (union_subset hEV (((hinv.neg_props ∅ h0).1 B hB).2.2.trans sdiff_subset))
          (fun _ hz => mem_insert_of_mem (mem_biUnion.mpr ⟨B, hB, hz⟩)) hgood hxB
          ((hst_sm ∅ h0 (empty_subset _)).2 B hB)
      · rcases mem_insert.mp hx with rfl | hx'
        · exact hfail.elim (absurd hE) fun ⟨T, hT, hTG, h⟩ => ⟨x ∪ T,
            mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨T, hT, rfl⟩)), union_subset hEG hTG,
            potential_ge_of_small_union_or_singleton hk hE (hst_sm T hT hTG).1 fun hsm =>
              h (hsm.mono (inter_subset_inter subset_union_right Subset.rfl))⟩
        · obtain ⟨_, hC, hxC⟩ := mem_biUnion.mp hx'
          obtain ⟨T, hT, B₀, hB₀, rfl⟩ := by simpa only [mem_biUnion, mem_image] using hC
          have hECV := union_subset hEV (union_subset ((hinv.blocked_sub T hT).2.trans sdiff_subset)
            (((hinv.neg_props T hT).1 B₀ hB₀).2.2.trans sdiff_subset))
          have hTG := (subset_union_left.trans subset_union_right).trans (haccG hECV hxC)
          exact if hETsm : RossmanClique.Small k ((E ∪ T) ∩ E_X) then
            hsplit hETsm (union_assoc E T B₀ ▸ hECV) (fun _ hz => mem_insert_of_mem (mem_union_right
              _ (mem_biUnion.mpr ⟨T ∪ B₀, hC, union_assoc E T B₀ ▸ hz⟩))) hgood
              (union_assoc E T B₀ ▸ hxC) ((hst_sm T hT hTG).2 B₀ hB₀)
          else ⟨E ∪ T, mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨T, hT, rfl⟩)),
            union_subset hEG hTG,
            potential_ge_of_small_union_or_singleton hk hE (hst_sm T hT hTG).1 hETsm⟩

end Cslib.Circuits.Boolean.RossmanClique
