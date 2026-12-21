/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GramIsometry
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.MooreBoundsAndStronglyRegular
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.WeisfeilerLeman
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Data.Fintype.FiberEquiv

/-!
# The Shrikhande graph, `2-WL` equivalence of `SRG(16, 6, 2, 2)`, and `3-WL` separation

This file defines the `4 × 4` rook graph `Cslib.ForMathlib.SimpleGraph.rookGraph` (`L₂(4)`) and the
Shrikhande graph `Cslib.ForMathlib.SimpleGraph.shrikhandeGraph` ([Shrikhande1959]), proves that
both are strongly regular graphs with parameters `SRG(16, 6, 2, 2)`, and formalizes their
Weisfeiler–Leman (`k-WL`) equivalence/separation profile ([CaiFurerImmerman1992]) together with the
induced lattice non-isometry of their `13 I + A` Gram matrices.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.rookGraph`: the `4 × 4` rook graph on `Fin 4 × Fin 4`.
* `Cslib.ForMathlib.SimpleGraph.shrikhandeDiffs`, `Cslib.ForMathlib.SimpleGraph.shrikhandeGraph`:
  the difference set `{±(1, 0), ±(0, 1), ±(1, 1)}` and resulting Cayley graph on `ZMod 4 × ZMod 4`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.isStronglyRegular_rookGraph`,
  `Cslib.ForMathlib.SimpleGraph.isStronglyRegular_shrikhandeGraph`: both graphs are strongly
  regular with parameters `SRG(16, 6, 2, 2)`.
* `Cslib.ForMathlib.SimpleGraph.isStronglyRegular_wlColoring_two_eq`,
  `Cslib.ForMathlib.SimpleGraph.isStronglyRegular_wlHistogram_two_eq`,
  `Cslib.ForMathlib.SimpleGraph.rookGraph_wlHistogram_two_eq_shrikhandeGraph`: any two strongly
  regular graphs sharing `(v, k, λ, μ)` agree on `2-WL` tuple colors and histograms in every round
  `n`, so `rookGraph.wlHistogram 2 n = shrikhandeGraph.wlHistogram 2 n`.
* `Cslib.ForMathlib.SimpleGraph.card_cliqueFinset_rookGraph_four`,
  `Cslib.ForMathlib.SimpleGraph.shrikhandeGraph_cliqueFree_four`: `rookGraph` has `8` copies of
  `K_4`, whereas `shrikhandeGraph` is `K_4`-free.
* `Cslib.ForMathlib.SimpleGraph.rookGraph_wlHistogram_three_one_ne_shrikhandeGraph`,
  `Cslib.ForMathlib.SimpleGraph.isEmpty_iso_rookGraph_shrikhandeGraph`: round-`1` `3-WL` separation
  and non-isomorphism of `rookGraph` and `shrikhandeGraph`.
* `Cslib.ForMathlib.SimpleGraph.posDef_latticeGram_thirteen_rook_and_shrikhande`,
  `Cslib.ForMathlib.SimpleGraph.not_exists_gramIsometry_thirteen_rookGraph_shrikhandeGraph`:
  positive definiteness and non-isometry of their `13 I + A` integer Gram lattices.

## References

* S. S. Shrikhande, *The uniqueness of the `L₂` association scheme*, Ann. Math. Statist. 30
  (1959), no. 3, 781–798 (`Shrikhande1959`).
* J.-Y. Cai, M. Fürer, and N. Immerman, *An optimal lower bound on the number of variables for
  graph identification*, Combinatorica 12 (1992), no. 4, 389–410 (`CaiFurerImmerman1992`).
-/

public section

open SimpleGraph Cslib.Combinatorics.MooreAndFriendship Matrix

namespace Cslib.ForMathlib.SimpleGraph

section Definitions

/-- The `4 × 4` rook graph on `Fin 4 × Fin 4`: distinct vertices are adjacent iff they share a
row or column. -/
@[expose] def rookGraph : SimpleGraph (Fin 4 × Fin 4) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel rookGraph.Adj := fun u v =>
  decidable_of_iff (u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2)) Iff.rfl

/-- Symmetric generating set of the Shrikhande Cayley graph on `ZMod 4 × ZMod 4`. -/
@[expose] def shrikhandeDiffs : Finset (ZMod 4 × ZMod 4) :=
  {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}

private theorem shrikhandeDiffs_symm {d : ZMod 4 × ZMod 4} (hd : d ∈ shrikhandeDiffs) :
    -d ∈ shrikhandeDiffs := by
  revert d hd
  decide

private theorem zero_notMem_shrikhandeDiffs : (0, 0) ∉ shrikhandeDiffs := by decide

/-- The Shrikhande graph (`[Shrikhande1959]`): the Cayley graph on `ZMod 4 × ZMod 4` with
difference set `{±(1, 0), ±(0, 1), ±(1, 1)}`. -/
@[expose] def shrikhandeGraph : SimpleGraph (ZMod 4 × ZMod 4) where
  Adj u v := v - u ∈ shrikhandeDiffs
  symm := ⟨fun u v h => by
    have hneg : -(v - u) ∈ shrikhandeDiffs := shrikhandeDiffs_symm h
    rwa [neg_sub] at hneg⟩
  loopless := ⟨fun u h => by
    rw [sub_self] at h
    exact zero_notMem_shrikhandeDiffs h⟩

instance : DecidableRel shrikhandeGraph.Adj := fun u v =>
  decidable_of_iff (v - u ∈ shrikhandeDiffs) Iff.rfl

end Definitions

section StronglyRegular

private theorem degree_eq_card_filter_univ {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    G.degree x = (Finset.univ.filter (G.Adj x)).card := by
  rw [← G.card_neighborFinset_eq_degree]
  exact congrArg Finset.card (Finset.ext fun _ => by simp)

private theorem shrikhandeGraph_adj_sub (u v x : ZMod 4 × ZMod 4) :
    shrikhandeGraph.Adj (u - x) (v - x) ↔ shrikhandeGraph.Adj u v := by
  change (v - x) - (u - x) ∈ shrikhandeDiffs ↔ v - u ∈ shrikhandeDiffs
  rw [sub_sub_sub_cancel_right]

private theorem card_filter_subRight (u : ZMod 4 × ZMod 4)
    (p q : ZMod 4 × ZMod 4 → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ y, p y ↔ q (y - u)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  simp only [Finset.card_filter, hpq]
  exact Fintype.sum_equiv (Equiv.subRight u) _ _ fun _ => rfl

private theorem shrikhandeGraph_filter_card_eq_zero (u : ZMod 4 × ZMod 4) :
    (Finset.univ.filter (shrikhandeGraph.Adj u)).card =
      (Finset.univ.filter (shrikhandeGraph.Adj 0)).card :=
  card_filter_subRight u _ _ fun y => by
    simpa only [sub_self] using (shrikhandeGraph_adj_sub u y u).symm

private theorem shrikhandeGraph_commonNeighborCard_eq_zero (u w : ZMod 4 × ZMod 4) :
    commonNeighborCard shrikhandeGraph u w =
      commonNeighborCard shrikhandeGraph 0 (w - u) :=
  card_filter_subRight u _ _ fun y => by
    simp only [← shrikhandeGraph_adj_sub u y u, ← shrikhandeGraph_adj_sub w y u, sub_self]

/-- `rookGraph` is strongly regular with parameters `SRG(16, 6, 2, 2)`. -/
theorem isStronglyRegular_rookGraph : IsStronglyRegular rookGraph 16 6 2 2 where
  card_eq := by decide
  regular u := (degree_eq_card_filter_univ rookGraph u).trans
    ((by decide : ∀ u, (Finset.univ.filter (rookGraph.Adj u)).card = 6) u)
  adj_common := by decide
  nonadj_common := by decide

/-- `shrikhandeGraph` is strongly regular with parameters `SRG(16, 6, 2, 2)`. -/
theorem isStronglyRegular_shrikhandeGraph : IsStronglyRegular shrikhandeGraph 16 6 2 2 where
  card_eq := by decide
  regular u := by
    rw [degree_eq_card_filter_univ, shrikhandeGraph_filter_card_eq_zero]
    decide
  adj_common u w h := shrikhandeGraph_commonNeighborCard_eq_zero u w ▸
    (by decide : ∀ z, shrikhandeGraph.Adj 0 z → commonNeighborCard shrikhandeGraph 0 z = 2)
      (w - u) (by simpa using (shrikhandeGraph_adj_sub u w u).2 h)
  nonadj_common u w hne h := shrikhandeGraph_commonNeighborCard_eq_zero u w ▸
    (by decide : ∀ z, 0 ≠ z → ¬ shrikhandeGraph.Adj 0 z →
      commonNeighborCard shrikhandeGraph 0 z = 2) (w - u)
      (fun heq => hne (eq_of_sub_eq_zero heq.symm).symm)
      (fun hadj => h ((shrikhandeGraph_adj_sub u w u).1 (by simpa using hadj)))

end StronglyRegular

section WL2Equivalence

private def pairRel {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : Fin 2 → V) (x : V) : Bool × Bool × Bool × Bool :=
  (decide (x = u 0), decide (x = u 1), decide (G.Adj (u 0) x), decide (G.Adj (u 1) x))

private def srgRelCount (v k lam mu : ℕ) (same adj : Bool) (b : Bool × Bool × Bool × Bool) : ℕ :=
  match b with
  | (true, b1, b2, b3) => if !b2 && (b1 == same) && (b3 == adj) then 1 else 0
  | (false, true, b2, b3) => if !same && !b3 && (b2 == adj) then 1 else 0
  | (false, false, true, true) => if same then k else if adj then lam else mu
  | (false, false, true, false) => if same then 0 else if adj then k - lam - 1 else k - mu
  | (false, false, false, true) => if same then 0 else if adj then k - lam - 1 else k - mu
  | (false, false, false, false) =>
      if same then v - (k + 1) else if adj then v - (2 * k - lam) else v - (2 + (2 * k - mu))

private theorem srg_inter_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (a b : V) :
    (G.neighborFinset a ∩ G.neighborFinset b).card =
      if a = b then k else if G.Adj a b then lam else mu := by
  split_ifs with hab hadj
  · rw [hab, Finset.inter_self, G.card_neighborFinset_eq_degree, hG.regular]
  · simpa [← Cslib.Combinatorics.MooreAndFriendship.commonNeighborCard_eq_card_inter] using
      hG.adj_common a b hadj
  · simpa [← Cslib.Combinatorics.MooreAndFriendship.commonNeighborCard_eq_card_inter] using
      hG.nonadj_common a b hab hadj

private theorem srg_onlyLeft_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (a b : V) :
    (Finset.univ.filter (fun x => x ≠ b ∧ G.Adj a x ∧ ¬ G.Adj b x)).card =
      if a = b then 0 else if G.Adj a b then k - lam - 1 else k - mu := by
  have heq : Finset.univ.filter (fun x => x ≠ b ∧ G.Adj a x ∧ ¬ G.Adj b x) =
      (G.neighborFinset a \ G.neighborFinset b).erase b := Finset.ext fun _ => by simp
  have hsdiff := Finset.card_sdiff_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  rw [G.card_neighborFinset_eq_degree, hG.regular a, srg_inter_card hG a b] at hsdiff
  rw [heq]
  split_ifs at hsdiff ⊢ with hab hadj
  · rw [hab, sdiff_self, Finset.bot_eq_empty, Finset.erase_empty, Finset.card_empty]
  · rw [Finset.card_erase_of_mem (by simp [hadj])]
    omega
  · rw [Finset.erase_eq_self.2 (by simp [hadj])]
    omega

private theorem card_filter_eq_ite {V : Type*} [Fintype V] {P : V → Prop} [DecidablePred P]
    (a : V) (ha : ∀ x, P x → x = a) :
    (Finset.univ.filter P).card = if P a then 1 else 0 := by
  rw [Finset.card_filter, Finset.sum_eq_single a] <;> grind

private theorem card_filter_pairRel_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (u : Fin 2 → V) {b : Bool × Bool × Bool × Bool}
    (hb : b ≠ (false, false, false, false)) :
    (Finset.univ.filter (fun x => pairRel G u x = b)).card =
      srgRelCount v k lam mu (decide (u 0 = u 1)) (decide (G.Adj (u 0) (u 1))) b := by
  rcases b with ⟨b0, b1, b2, b3⟩
  match b0, b1, b2, b3 with
  | false, false, false, false => exact absurd rfl hb
  | false, false, false, true =>
    rw [show Finset.univ.filter (fun x => pairRel G u x = (false, false, false, true)) =
          Finset.univ.filter (fun x => x ≠ u 0 ∧ G.Adj (u 1) x ∧ ¬ G.Adj (u 0) x) from
        Finset.ext fun _ => by
          clear hG
          grind [pairRel, G.loopless.irrefl],
      srg_onlyLeft_card hG (u 1) (u 0)]
    simp [srgRelCount, eq_comm (a := u 1), G.adj_comm (u 1) (u 0)]
  | false, false, true, false =>
    rw [show Finset.univ.filter (fun x => pairRel G u x = (false, false, true, false)) =
          Finset.univ.filter (fun x => x ≠ u 1 ∧ G.Adj (u 0) x ∧ ¬ G.Adj (u 1) x) from
        Finset.ext fun _ => by
          clear hG
          grind [pairRel, G.loopless.irrefl],
      srg_onlyLeft_card hG (u 0) (u 1)]
    simp [srgRelCount]
  | false, false, true, true =>
    rw [show Finset.univ.filter (fun x => pairRel G u x = (false, false, true, true)) =
          G.neighborFinset (u 0) ∩ G.neighborFinset (u 1) from
        Finset.ext fun _ => by
          clear hG
          grind [pairRel, G.mem_neighborFinset, G.loopless.irrefl],
      srg_inter_card hG (u 0) (u 1)]
    simp [srgRelCount]
  | true, b1, b2, b3 =>
    rw [card_filter_eq_ite (u 0) fun x hx => of_decide_eq_true (congrArg Prod.fst hx),
      show pairRel G u (u 0) = (true, decide (u 0 = u 1), false, decide (G.Adj (u 0) (u 1))) by
        simp [pairRel, G.adj_comm (u 1)]]
    cases decide (u 0 = u 1) <;> cases decide (G.Adj (u 0) (u 1)) <;>
      cases b1 <;> cases b2 <;> cases b3 <;> rfl
  | false, true, b2, b3 =>
    rw [card_filter_eq_ite (u 1) fun x hx => of_decide_eq_true (congrArg (fun p => p.2.1) hx),
      show pairRel G u (u 1) = (decide (u 0 = u 1), true, decide (G.Adj (u 0) (u 1)), false) by
        simp [pairRel, eq_comm (a := u 1)]]
    cases decide (u 0 = u 1) <;> cases decide (G.Adj (u 0) (u 1)) <;>
      cases b2 <;> cases b3 <;> rfl

private theorem sum_srgRelCount_ne_none (v k lam mu : ℕ) (s a : Bool) :
    (∑ c ∈ Finset.univ.erase (false, false, false, false), srgRelCount v k lam mu s a c) =
      if s then 1 + k
      else if a then 2 + lam + 2 * (k - lam - 1) else 2 + mu + 2 * (k - mu) := by
  have hsum : (∑ c ∈ Finset.univ.erase (false, false, false, false), srgRelCount v k lam mu s a c) +
      srgRelCount v k lam mu s a (false, false, false, false) =
      ∑ c : Bool × Bool × Bool × Bool, srgRelCount v k lam mu s a c := by
    rw [add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ _)]
  cases s <;> cases a <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, srgRelCount, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_true,
      Bool.true_beq, Bool.false_beq] at hsum ⊢ <;> omega

private theorem card_filter_pairRel_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (u : Fin 2 → V) (b : Bool × Bool × Bool × Bool) :
    (Finset.univ.filter (fun x => pairRel G u x = b)).card =
      srgRelCount v k lam mu (decide (u 0 = u 1)) (decide (G.Adj (u 0) (u 1))) b := by
  by_cases hb : b = (false, false, false, false)
  · subst hb
    have htot := Finset.card_eq_sum_card_fiberwise (f := pairRel G u)
      (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _
    rw [Finset.card_univ, hG.card_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (false, false, false, false)),
      Finset.sum_congr rfl fun _ hc => card_filter_pairRel_ne hG u (Finset.ne_of_mem_erase hc),
      sum_srgRelCount_ne_none] at htot
    have hsdiff :=
      Finset.card_sdiff_add_card_inter (G.neighborFinset (u 0)) (G.neighborFinset (u 1))
    rw [G.card_neighborFinset_eq_degree, hG.regular, srg_inter_card hG] at hsdiff
    split_ifs at hsdiff with h01 hadj
    · simp only [h01, decide_true, ↓reduceIte, srgRelCount] at htot ⊢; omega
    · have : 0 < (G.neighborFinset (u 0) \ G.neighborFinset (u 1)).card :=
        Finset.card_pos.2 ⟨u 1, by simp [hadj]⟩
      simp only [h01, hadj, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        srgRelCount] at htot ⊢; omega
    · simp only [h01, hadj, decide_false, Bool.false_eq_true, ↓reduceIte, srgRelCount] at htot ⊢
      omega
  · exact card_filter_pairRel_ne hG u hb

private theorem update_eq_snoc_comp {U : Type*} (t : Fin 2 → U) (i : Fin 2) (z : U) :
    Function.update t i z =
      Fin.snoc t z ∘ fun j => if j = i then Fin.last 2 else j.castSucc := by
  ext j
  by_cases hj : j = i
  · simp only [hj, ↓reduceIte, Function.update_self, Function.comp_apply, Fin.snoc_last]
  · simp [hj]

private theorem wlStepProfile_eq_of_pairRel_eq {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {u : Fin 2 → V} {w : Fin 2 → W} {x : V} {y : W}
    (h0 : G.tupleAtom u = H.tupleAtom w) (hrel : pairRel G u x = pairRel H w y) :
    G.wlStepProfile G.tupleAtom u x = H.wlStepProfile H.tupleAtom w y := by
  have hatom := tupleAtom_eq_iff.1 h0
  simp only [pairRel, Prod.mk.injEq, decide_eq_decide] at hrel
  have hxy (i : Fin 2) : (x = u i ↔ y = w i) ∧ (G.Adj (u i) x ↔ H.Adj (w i) y) := by
    fin_cases i <;> tauto
  have hsnoc : G.tupleAtom (Fin.snoc u x) = H.tupleAtom (Fin.snoc w y) := by
    refine tupleAtom_eq_iff.2 (Fin.lastCases ?_ fun i => Fin.lastCases ?_ fun j => ?_)
    · refine Fin.lastCases ⟨by simp, by simp⟩ fun j => ?_
      simpa only [Fin.snoc_last, Fin.snoc_castSucc, G.adj_comm _ (u j), H.adj_comm _ (w j)] using
        hxy j
    · simpa only [Fin.snoc_castSucc, Fin.snoc_last, eq_comm (a := u i), eq_comm (a := w i)] using
        hxy i
    · simpa only [Fin.snoc_castSucc] using hatom i j
  refine wlStepProfile_eq_iff.2 ⟨hsnoc, fun i => ?_⟩
  rw [update_eq_snoc_comp u i x, update_eq_snoc_comp w i y]
  exact tupleAtom_comp_eq hsnoc _

private theorem wlRefine_tupleAtom_eq_of_isStronglyRegular
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hH : IsStronglyRegular H v k lam mu)
    {u : Fin 2 → V} {w : Fin 2 → W} (h0 : G.tupleAtom u = H.tupleAtom w) :
    G.wlRefine G.tupleAtom u = H.wlRefine H.tupleAtom w := by
  classical
  have hatom := tupleAtom_eq_iff.1 h0 0 1
  obtain ⟨f, hf⟩ := Equiv.exists_apply_eq_iff_map_univ_eq.2 <| show
      (Finset.univ : Finset V).val.map (pairRel G u) =
      (Finset.univ : Finset W).val.map (pairRel H w) by
    ext b
    simp only [Multiset.count_map_univ, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter_pairRel_eq hG u b, card_filter_pairRel_eq hH w b,
      decide_eq_decide.2 hatom.1, decide_eq_decide.2 hatom.2]
  exact wlRefine_eq_wlRefine_iff.2 ⟨h0, Equiv.exists_apply_eq_iff_map_univ_eq.1
    ⟨f, fun x => (wlStepProfile_eq_of_pairRel_eq h0 (hf x).symm).symm⟩⟩

/-- **Folklore `2-WL` equivalence of strongly regular graphs.** Any two strongly regular graphs
sharing parameters `(v, k, λ, μ)` assign identical `2-WL` tuple colors in every round `n`
whenever two pairs have the same atomic type. -/
theorem isStronglyRegular_wlColoring_two_eq
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hH : IsStronglyRegular H v k lam mu) :
    ∀ (n : ℕ) {u : Fin 2 → V} {w : Fin 2 → W},
      G.tupleAtom u = H.tupleAtom w → G.wlColoring n u = H.wlColoring n w
  | 0, u, w, h0 => wlColoring_zero_eq_iff.2 (tupleAtom_eq_iff.1 h0)
  | n + 1, u, w, h0 => by
    rw [wlColoring_succ, wlColoring_succ]
    exact wlRefine_eq_of_imp (fun u' w' => isStronglyRegular_wlColoring_two_eq hG hH n)
      (wlRefine_tupleAtom_eq_of_isStronglyRegular hG hH h0)

private def pairKind {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (u : Fin 2 → V) : Bool × Bool :=
  (decide (u 0 = u 1), decide (G.Adj (u 0) (u 1)))

private theorem card_filter_pairKind_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (p : Bool × Bool) :
    (Finset.univ.filter (fun u : Fin 2 → V => pairKind G u = p)).card =
      match p with
      | (true, true) => 0
      | (true, false) => v
      | (false, true) => v * k
      | (false, false) => v * (v - (k + 1)) := by
  rw [Finset.card_filter, ← (finTwoArrowEquiv V).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, pairKind, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← Finset.card_filter]
  have hrow (x : V) : (Finset.univ.filter fun y => (decide (x = y), decide (G.Adj x y)) = p).card =
      srgRelCount v k lam mu true false (p.1, p.1, p.2, p.2) := by
    rw [show Finset.univ.filter (fun y => (decide (x = y), decide (G.Adj x y)) = p) =
          Finset.univ.filter (fun y => pairRel G ![x, x] y = (p.1, p.1, p.2, p.2)) from
        Finset.ext fun _ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairRel,
            Matrix.cons_val_zero, Matrix.cons_val_one, Prod.ext_iff, eq_comm (a := x)]
          tauto,
      card_filter_pairRel_eq hG ![x, x]]
    simp
  simp only [hrow]
  rcases p with ⟨⟨⟩, ⟨⟩⟩ <;> simp [srgRelCount, hG.card_eq]

/-- **Folklore `2-WL` histogram equivalence of strongly regular graphs.** Any two strongly
regular graphs with the same parameters `(v, k, λ, μ)` have identical `2-WL` histograms in
every round `n : ℕ`. -/
theorem isStronglyRegular_wlHistogram_two_eq
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hH : IsStronglyRegular H v k lam mu) (n : ℕ) :
    G.wlHistogram 2 n = H.wlHistogram 2 n := by
  classical
  obtain ⟨e, he⟩ := Equiv.exists_apply_eq_iff_map_univ_eq.2 <| show
      (Finset.univ : Finset (Fin 2 → V)).val.map (pairKind G) =
      (Finset.univ : Finset (Fin 2 → W)).val.map (pairKind H) by
    ext p
    simp only [Multiset.count_map_univ, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter_pairKind_eq hG p, card_filter_pairKind_eq hH p]
  rw [wlHistogram_eq, wlHistogram_eq]
  refine Equiv.exists_apply_eq_iff_map_univ_eq.1
    ⟨e, fun u => (isStronglyRegular_wlColoring_two_eq hG hH n ?_).symm⟩
  have hkind := he u
  simp only [pairKind, Prod.mk.injEq, decide_eq_decide] at hkind
  refine tupleAtom_eq_iff.2 fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [eq_comm, G.adj_comm, H.adj_comm, hkind.1, hkind.2]

/-- `rookGraph` and `shrikhandeGraph` have the same `2-WL` histogram in every round `n : ℕ`. -/
theorem rookGraph_wlHistogram_two_eq_shrikhandeGraph (n : ℕ) :
    rookGraph.wlHistogram 2 n = shrikhandeGraph.wlHistogram 2 n :=
  isStronglyRegular_wlHistogram_two_eq isStronglyRegular_rookGraph
    isStronglyRegular_shrikhandeGraph n

end WL2Equivalence

section SeparationAndLattice

private theorem shrikhandeDiffs_triangleFree :
    ∀ b ∈ shrikhandeDiffs, ∀ c ∈ shrikhandeDiffs, ∀ d ∈ shrikhandeDiffs,
      b ≠ c → b ≠ d → c ≠ d →
        ¬ (shrikhandeGraph.Adj b c ∧ shrikhandeGraph.Adj b d ∧ shrikhandeGraph.Adj c d) := by
  decide

/-- The Shrikhande graph is `K_4`-free. -/
theorem shrikhandeGraph_cliqueFree_four : shrikhandeGraph.CliqueFree 4 := by
  intro s hs
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [hs.card_eq]; decide)
  obtain ⟨x, y, z, hxy, hxz, hyz, heq⟩ :=
    Finset.card_eq_three.1 (by rw [Finset.card_erase_of_mem ha, hs.card_eq])
  have hmem {w} (hw : w ∈ ({x, y, z} : Finset _)) : w ∈ s ∧ w - a ∈ shrikhandeDiffs :=
    let ⟨hwa, hws⟩ := Finset.mem_erase.1 (heq ▸ hw)
    ⟨hws, hs.isClique ha hws hwa.symm⟩
  have hadj {u v} (hu : u ∈ ({x, y, z} : Finset _)) (hv : v ∈ ({x, y, z} : Finset _))
      (h : u ≠ v) := (shrikhandeGraph_adj_sub u v a).2 (hs.isClique (hmem hu).1 (hmem hv).1 h)
  exact shrikhandeDiffs_triangleFree (x - a) (hmem (w := x) (by simp)).2
    (y - a) (hmem (w := y) (by simp)).2 (z - a) (hmem (w := z) (by simp)).2
    (by simp [hxy]) (by simp [hxz]) (by simp [hyz])
    ⟨hadj (by simp) (by simp) hxy, hadj (by simp) (by simp) hxz, hadj (by simp) (by simp) hyz⟩

private def rookRowSet (r : Fin 4) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.image (Prod.mk r)

private def rookColSet (c : Fin 4) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.image (fun r => (r, c))

private theorem rookRowSet_isNClique (r : Fin 4) : rookGraph.IsNClique 4 (rookRowSet r) :=
  ⟨fun _ hx _ hy hxy => ⟨hxy, Or.inl (by
      simp only [rookRowSet, Finset.mem_coe, Finset.mem_image] at hx hy; grind)⟩,
   by rw [rookRowSet, Finset.card_image_of_injective _ (Prod.mk_right_injective r),
        Finset.card_fin]⟩

private theorem rookColSet_isNClique (c : Fin 4) : rookGraph.IsNClique 4 (rookColSet c) :=
  ⟨fun _ hx _ hy hxy => ⟨hxy, Or.inr (by
      simp only [rookColSet, Finset.mem_coe, Finset.mem_image] at hx hy; grind)⟩,
   by rw [rookColSet, Finset.card_image_of_injective _ (Prod.mk_left_injective c), Finset.card_fin]⟩

private theorem coord_eq_of_isNClique_pair {s : Finset (Fin 4 × Fin 4)}
    (hs : rookGraph.IsNClique 4 s) {f g : Fin 4 × Fin 4 → Fin 4}
    (hfg_adj : ∀ u v : Fin 4 × Fin 4, rookGraph.Adj u v → f u = f v ∨ g u = g v)
    (hfg_inj : ∀ u v : Fin 4 × Fin 4, f u = f v → g u = g v → u = v)
    {a b : Fin 4 × Fin 4} (ha : a ∈ s) (hb : b ∈ s) (hba : b ≠ a) (hfa : f a = f b) :
    ∀ x ∈ s, f x = f a := fun x hx => by
  have := hs.isClique ha hx
  have := hs.isClique hb hx
  grind

private theorem rookGraph_isNClique_four_iff (s : Finset (Fin 4 × Fin 4)) :
    rookGraph.IsNClique 4 s ↔ (∃ r, s = rookRowSet r) ∨ (∃ c, s = rookColSet c) := by
  refine ⟨fun hs => ?_, fun h => h.elim (fun ⟨r, hr⟩ => hr ▸ rookRowSet_isNClique r)
    (fun ⟨c, hc⟩ => hc ▸ rookColSet_isNClique c)⟩
  obtain ⟨a, ha, b, hbs, hab⟩ := Finset.one_lt_card.1 (by rw [hs.card_eq]; decide)
  rcases (hs.isClique ha hbs hab).2 with h1 | h2
  · have hall := coord_eq_of_isNClique_pair hs (fun _ _ h => h.2)
      (fun _ _ h1 h2 => Prod.ext h1 h2) ha hbs hab.symm h1
    exact Or.inl ⟨a.1, Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_image.2 ⟨x.2, Finset.mem_univ _, by rw [← hall x hx]⟩)
      (by rw [(rookRowSet_isNClique a.1).card_eq, hs.card_eq])⟩
  · have hall := coord_eq_of_isNClique_pair hs (fun _ _ h => h.2.symm)
      (fun _ _ h1 h2 => Prod.ext h2 h1) ha hbs hab.symm h2
    exact Or.inr ⟨a.2, Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_image.2 ⟨x.1, Finset.mem_univ _, by rw [← hall x hx]⟩)
      (by rw [(rookColSet_isNClique a.2).card_eq, hs.card_eq])⟩

/-- `rookGraph` contains exactly `8` `K_4` cliques (its `4` rows and `4` columns). -/
theorem card_cliqueFinset_rookGraph_four : (rookGraph.cliqueFinset 4).card = 8 := by
  have hcf : rookGraph.cliqueFinset 4 =
      Finset.univ.image rookRowSet ∪ Finset.univ.image rookColSet := Finset.ext fun _ => by
    simp [SimpleGraph.mem_cliqueFinset_iff, rookGraph_isNClique_four_iff, eq_comm]
  have hrow : Function.Injective rookRowSet := fun r₁ r₂ h => by
    simpa [rookRowSet, eq_comm] using (Finset.ext_iff.1 h (r₁, 0)).1 (by simp [rookRowSet])
  have hcol : Function.Injective rookColSet := fun c₁ c₂ h => by
    simpa [rookColSet, eq_comm] using (Finset.ext_iff.1 h (0, c₁)).1 (by simp [rookColSet])
  have hdisj : Disjoint (Finset.univ.image rookRowSet) (Finset.univ.image rookColSet) :=
    Finset.disjoint_left.2 fun _ h1 h2 => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨c, -, heq⟩ := Finset.mem_image.1 h2
      have hc (k : Fin 4) : c = k := by
        simpa [rookColSet] using (Finset.ext_iff.1 heq (r, k)).2 (by simp [rookRowSet])
      exact absurd ((hc 0).symm.trans (hc 1)) (by decide)
  rw [hcf, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hrow,
    Finset.card_image_of_injective _ hcol, Finset.card_fin]

private def rookTriangleWitness : Fin 3 → Fin 4 × Fin 4 :=
  ![(0, 0), (0, 1), (0, 2)]

/-- `3-WL` distinguishes `rookGraph` and `shrikhandeGraph` after a single round. -/
theorem rookGraph_wlHistogram_three_one_ne_shrikhandeGraph :
    rookGraph.wlHistogram 3 1 ≠ shrikhandeGraph.wlHistogram 3 1 := by
  intro heq
  obtain ⟨w, hw⟩ := mem_wlHistogram.1 (heq ▸ mem_wlHistogram.2 ⟨rookTriangleWitness, rfl⟩)
  have hstep := (wlColoring_succ_eq_iff.1 hw).2
  simp_rw [wlColoring_zero] at hstep
  let p : Fin 4 → Fin 4 × Fin 4 := Fin.snoc rookTriangleWitness ((0 : Fin 4), (3 : Fin 4))
  obtain ⟨y, -, hy⟩ := Multiset.mem_map.1 <| hstep ▸ Multiset.mem_map_of_mem
    (rookGraph.wlStepProfile rookGraph.tupleAtom rookTriangleWitness) (Finset.mem_univ (0, 3))
  have hhatom := tupleAtom_eq_iff.1 (wlStepProfile_eq_iff.1 hy).1
  have hcl : ∀ i j : Fin 4, i ≠ j → p i ≠ p j ∧ rookGraph.Adj (p i) (p j) := by decide
  refine shrikhandeGraph_cliqueFree_four (Finset.univ.image (Fin.snoc w y)) ⟨?_, by
    rw [Finset.card_image_of_injective _ fun i j hij =>
          by_contra fun hne => (hcl i j hne).1 ((hhatom i j).1.1 hij), Finset.card_fin]⟩
  rintro _ ha _ hb hab
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  exact (hhatom i j).2.2 (hcl i j fun h => hab (h ▸ rfl)).2

/-- `rookGraph` and `shrikhandeGraph` are not isomorphic. -/
theorem isEmpty_iso_rookGraph_shrikhandeGraph : IsEmpty (rookGraph ≃g shrikhandeGraph) :=
  isEmpty_iso_of_wlHistogram_ne rookGraph_wlHistogram_three_one_ne_shrikhandeGraph

/-- Their `13 I + A` Gram matrices are real positive definite. -/
theorem posDef_latticeGram_thirteen_rook_and_shrikhande :
    ((latticeGram rookGraph 13).map Int.cast :
        Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ).PosDef ∧
      ((latticeGram shrikhandeGraph 13).map Int.cast :
        Matrix (ZMod 4 × ZMod 4) (ZMod 4 × ZMod 4) ℝ).PosDef :=
  ⟨posDef_latticeGram (fun v => (isStronglyRegular_rookGraph.regular v).le) (by decide),
   posDef_latticeGram (fun w => (isStronglyRegular_shrikhandeGraph.regular w).le) (by decide)⟩

/-- Although `rookGraph` and `shrikhandeGraph` agree in every `2-WL` round, their `13 I + A`
integer Gram lattices are not isometric. -/
theorem not_exists_gramIsometry_thirteen_rookGraph_shrikhandeGraph :
    ¬ ∃ T : ((ZMod 4 × ZMod 4) → ℤ) ≃ₗ[ℤ] ((Fin 4 × Fin 4) → ℤ),
      ∀ y : (ZMod 4 × ZMod 4) → ℤ,
        dotProduct (T y) (latticeGram rookGraph 13 *ᵥ T y) =
          dotProduct y (latticeGram shrikhandeGraph 13 *ᵥ y) := by
  rw [← nonempty_iso_iff_exists_gramIsometry
    (fun v => (isStronglyRegular_rookGraph.regular v).le) (by omega)]
  exact not_nonempty_iff.2 isEmpty_iso_rookGraph_shrikhandeGraph

end SeparationAndLattice

end Cslib.ForMathlib.SimpleGraph
