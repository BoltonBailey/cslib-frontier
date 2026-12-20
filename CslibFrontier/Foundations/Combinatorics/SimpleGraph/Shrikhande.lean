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
import Mathlib.Tactic.FinCases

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
  congr 1
  ext y
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]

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
  regular u := by
    rw [degree_eq_card_filter_univ]
    revert u
    decide
  adj_common := by decide
  nonadj_common := by decide

/-- `shrikhandeGraph` is strongly regular with parameters `SRG(16, 6, 2, 2)`. -/
theorem isStronglyRegular_shrikhandeGraph : IsStronglyRegular shrikhandeGraph 16 6 2 2 where
  card_eq := by decide
  regular u := by
    rw [degree_eq_card_filter_univ, shrikhandeGraph_filter_card_eq_zero]
    decide
  adj_common u w h := by
    rw [shrikhandeGraph_commonNeighborCard_eq_zero]
    have h0 : shrikhandeGraph.Adj 0 (w - u) := by
      simpa only [sub_self] using (shrikhandeGraph_adj_sub u w u).2 h
    generalize w - u = z at h0 ⊢
    revert z h0
    decide
  nonadj_common u w hne h := by
    rw [shrikhandeGraph_commonNeighborCard_eq_zero]
    have hne0 : (0 : ZMod 4 × ZMod 4) ≠ w - u := fun heq => hne (eq_of_sub_eq_zero heq.symm).symm
    have h0 : ¬ shrikhandeGraph.Adj 0 (w - u) := fun hadj =>
      h ((shrikhandeGraph_adj_sub u w u).1 (by simpa only [sub_self] using hadj))
    generalize w - u = z at hne0 h0 ⊢
    revert z hne0 h0
    decide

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
  rw [← Cslib.Combinatorics.MooreAndFriendship.commonNeighborCard_eq_card_inter]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Cslib.Combinatorics.MooreAndFriendship.commonNeighborCard_eq_card_inter,
      Finset.inter_self, G.card_neighborFinset_eq_degree, hG.regular a]
  · by_cases hadj : G.Adj a b
    · simp only [hab, ↓reduceIte, hadj, hG.adj_common a b hadj]
    · simp only [hab, ↓reduceIte, hadj, hG.nonadj_common a b hab hadj]

private theorem srg_onlyLeft_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (a b : V) :
    (Finset.univ.filter (fun x => x ≠ b ∧ G.Adj a x ∧ ¬ G.Adj b x)).card =
      if a = b then 0 else if G.Adj a b then k - lam - 1 else k - mu := by
  have heq : Finset.univ.filter (fun x => x ≠ b ∧ G.Adj a x ∧ ¬ G.Adj b x) =
      (G.neighborFinset a \ G.neighborFinset b).erase b := Finset.ext fun x => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff,
      G.mem_neighborFinset]
  have hsdiff := Finset.card_sdiff_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  rw [G.card_neighborFinset_eq_degree, hG.regular a, srg_inter_card hG a b] at hsdiff
  rw [heq]
  by_cases hab : a = b
  · subst hab
    simp only [sdiff_self, Finset.bot_eq_empty, Finset.erase_empty, Finset.card_empty, ↓reduceIte]
  · by_cases hadj : G.Adj a b
    · have hb : b ∈ G.neighborFinset a \ G.neighborFinset b := Finset.mem_sdiff.2
        ⟨(G.mem_neighborFinset a b).2 hadj, G.notMem_neighborFinset_self b⟩
      rw [Finset.card_erase_of_mem hb]
      simp only [hab, ↓reduceIte, hadj] at hsdiff ⊢
      omega
    · have hb : b ∉ G.neighborFinset a \ G.neighborFinset b := fun h =>
        hadj ((G.mem_neighborFinset a b).1 (Finset.mem_sdiff.1 h).1)
      rw [Finset.erase_eq_self.2 hb]
      simp only [hab, ↓reduceIte, hadj] at hsdiff ⊢
      omega

private theorem card_filter_eq_ite {V : Type*} [Fintype V] {P : V → Prop} [DecidablePred P]
    (a : V) (ha : ∀ x, P x → x = a) :
    (Finset.univ.filter P).card = if P a then 1 else 0 := by
  by_cases h : P a
  · have : Finset.univ.filter P = {a} := Finset.ext fun x => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨ha x, fun hx => hx ▸ h⟩
    simp only [this, Finset.card_singleton, h, ↓reduceIte]
  · have : Finset.univ.filter P = ∅ := Finset.ext fun x => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun hx => h (ha x hx ▸ hx)
    simp only [this, Finset.card_empty, h, ↓reduceIte]

private theorem card_filter_pairRel_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (u : Fin 2 → V) {b : Bool × Bool × Bool × Bool}
    (hb : b ≠ (false, false, false, false)) :
    (Finset.univ.filter (fun x => pairRel G u x = b)).card =
      srgRelCount v k lam mu (decide (u 0 = u 1)) (decide (G.Adj (u 0) (u 1))) b := by
  rcases b with ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
  · exact absurd rfl hb
  · have heq : Finset.univ.filter (fun x => pairRel G u x = (false, false, false, true)) =
        Finset.univ.filter (fun x => x ≠ u 0 ∧ G.Adj (u 1) x ∧ ¬ G.Adj (u 0) x) :=
      Finset.ext fun x => by
        simp only [pairRel, Prod.mk.injEq, decide_eq_false_iff_not, decide_eq_true_eq,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h0, _, h2, h3⟩ => ⟨h0, h3, h2⟩,
          fun ⟨h0, h3, h2⟩ => ⟨h0, fun he => G.loopless.irrefl _ (he ▸ h3), h2, h3⟩⟩
    rw [heq, srg_onlyLeft_card hG (u 1) (u 0)]
    simp only [srgRelCount, eq_comm (a := u 1), G.adj_comm (u 1) (u 0), decide_eq_true_eq]
  · have heq : Finset.univ.filter (fun x => pairRel G u x = (false, false, true, false)) =
        Finset.univ.filter (fun x => x ≠ u 1 ∧ G.Adj (u 0) x ∧ ¬ G.Adj (u 1) x) :=
      Finset.ext fun x => by
        simp only [pairRel, Prod.mk.injEq, decide_eq_false_iff_not, decide_eq_true_eq,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h1, h2, h3⟩ => ⟨h1, h2, h3⟩,
          fun ⟨h1, h2, h3⟩ => ⟨fun he => G.loopless.irrefl _ (he ▸ h2), h1, h2, h3⟩⟩
    rw [heq, srg_onlyLeft_card hG (u 0) (u 1)]
    simp only [srgRelCount, decide_eq_true_eq]
  · have heq : Finset.univ.filter (fun x => pairRel G u x = (false, false, true, true)) =
        G.neighborFinset (u 0) ∩ G.neighborFinset (u 1) := Finset.ext fun x => by
      simp only [pairRel, Prod.mk.injEq, decide_eq_false_iff_not, decide_eq_true_eq,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, G.mem_neighborFinset]
      exact ⟨fun ⟨_, _, h2, h3⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ =>
        ⟨fun he => G.loopless.irrefl _ (he ▸ h2), fun he => G.loopless.irrefl _ (he ▸ h3), h2, h3⟩⟩
    rw [heq, srg_inter_card hG (u 0) (u 1)]
    simp only [srgRelCount, decide_eq_true_eq]
  all_goals
    first
    | (rw [card_filter_eq_ite (u 0) (fun x hx => of_decide_eq_true (congrArg Prod.fst hx))]
       have h0 : pairRel G u (u 0) =
           (true, decide (u 0 = u 1), false, decide (G.Adj (u 0) (u 1))) := by
         simp [pairRel, decide_eq_decide.2 (G.adj_comm (u 1) (u 0))]
       rw [h0]
       cases decide (u 0 = u 1) <;> cases decide (G.Adj (u 0) (u 1)) <;> rfl)
    | (rw [card_filter_eq_ite (u 1)
           (fun x hx => of_decide_eq_true (congrArg (fun p => p.2.1) hx))]
       have h1 : pairRel G u (u 1) =
           (decide (u 0 = u 1), true, decide (G.Adj (u 0) (u 1)), false) := by
         simp [pairRel, eq_comm (a := u 1)]
       rw [h1]
       cases decide (u 0 = u 1) <;> cases decide (G.Adj (u 0) (u 1)) <;> rfl)

private theorem sum_srgRelCount_ne_none (v k lam mu : ℕ) (s a : Bool) :
    (∑ c ∈ Finset.univ.erase (false, false, false, false), srgRelCount v k lam mu s a c) =
      if s then 1 + k
      else if a then 2 + lam + 2 * (k - lam - 1) else 2 + mu + 2 * (k - mu) := by
  have hconv :
      (∑ c ∈ Finset.univ.erase (false, false, false, false), srgRelCount v k lam mu s a c) =
      ∑ c : Bool × Bool × Bool × Bool,
        if c = (false, false, false, false) then 0 else srgRelCount v k lam mu s a c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (false, false, false, false)),
      ite_eq_left rfl, zero_add]
    exact Finset.sum_congr rfl fun c hc => (ite_eq_right (Finset.ne_of_mem_erase hc)).symm
  have h1 : (∑ c : Bool × Bool × Bool,
      if (true, c) = (false, false, false, false) then 0
      else srgRelCount v k lam mu s a (true, c)) = 1 := by
    simp only [srgRelCount]
    cases s <;> cases a <;> decide
  have h2 : (∑ c : Bool × Bool,
      if (false, true, c) = (false, false, false, false) then 0
      else srgRelCount v k lam mu s a (false, true, c)) = if s then 0 else 1 := by
    simp only [srgRelCount]
    cases s <;> cases a <;> decide
  rw [hconv, Fintype.sum_prod_type, Fintype.sum_bool]
  conv_lhs => arg 2; rw [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [h1, h2]
  cases s <;> cases a <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, srgRelCount, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte] <;>
    omega

private theorem card_filter_pairRel_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (u : Fin 2 → V) (b : Bool × Bool × Bool × Bool) :
    (Finset.univ.filter (fun x => pairRel G u x = b)).card =
      srgRelCount v k lam mu (decide (u 0 = u 1)) (decide (G.Adj (u 0) (u 1))) b := by
  by_cases hb : b = (false, false, false, false)
  · subst hb
    have htot := Finset.card_eq_sum_card_fiberwise (f := pairRel G u)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, hG.card_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (false, false, false, false)),
      Finset.sum_congr rfl (fun c hc =>
        card_filter_pairRel_ne hG u (Finset.ne_of_mem_erase hc)),
      sum_srgRelCount_ne_none] at htot
    have hlam : G.Adj (u 0) (u 1) → lam + 1 ≤ k := fun hadj => by
      have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨Finset.inter_subset_left, fun h => by
          have hm : u 1 ∈ G.neighborFinset (u 0) ∩ G.neighborFinset (u 1) :=
            h.symm ▸ (G.mem_neighborFinset (u 0) (u 1)).2 hadj
          exact G.notMem_neighborFinset_self (u 1) (Finset.mem_inter.1 hm).2⟩)
      rw [srg_inter_card hG (u 0) (u 1), G.card_neighborFinset_eq_degree, hG.regular (u 0)] at hcard
      simp only [G.ne_of_adj hadj, ↓reduceIte, hadj] at hcard
      exact hcard
    have hmu : u 0 ≠ u 1 → ¬ G.Adj (u 0) (u 1) → mu ≤ k := fun hne hnadj => by
      have hcard := Finset.card_le_card
        (Finset.inter_subset_left : G.neighborFinset (u 0) ∩ G.neighborFinset (u 1) ⊆ _)
      rw [srg_inter_card hG (u 0) (u 1), G.card_neighborFinset_eq_degree, hG.regular (u 0)] at hcard
      simp only [hne, ↓reduceIte, hnadj] at hcard
      exact hcard
    by_cases h01 : u 0 = u 1
    · simp only [h01, decide_true, ↓reduceIte, srgRelCount] at htot ⊢
      omega
    · by_cases hadj : G.Adj (u 0) (u 1)
      · have := hlam hadj
        simp only [h01, hadj, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          srgRelCount] at htot ⊢
        omega
      · have := hmu h01 hadj
        simp only [h01, hadj, decide_false, Bool.false_eq_true, ↓reduceIte, srgRelCount] at htot ⊢
        omega
  · exact card_filter_pairRel_ne hG u hb

private theorem update_eq_snoc_comp {U : Type*} (t : Fin 2 → U) (i : Fin 2) (z : U) :
    Function.update t i z =
      Fin.snoc t z ∘ fun j => if j = i then Fin.last 2 else j.castSucc := by
  ext j
  by_cases hj : j = i
  · simp only [hj, ↓reduceIte, Function.update_self, Function.comp_apply, Fin.snoc_last]
  · simp only [hj, ↓reduceIte, Function.update_of_ne hj, Function.comp_apply, Fin.snoc_castSucc]

private theorem wlStepProfile_eq_of_pairRel_eq {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {u : Fin 2 → V} {w : Fin 2 → W} {x : V} {y : W}
    (h0 : G.tupleAtom u = H.tupleAtom w) (hrel : pairRel G u x = pairRel H w y) :
    G.wlStepProfile G.tupleAtom u x = H.wlStepProfile H.tupleAtom w y := by
  have hatom := tupleAtom_eq_iff.1 h0
  have heq0 : x = u 0 ↔ y = w 0 := by
    simpa only [pairRel, decide_eq_decide] using congrArg Prod.fst hrel
  have heq1 : x = u 1 ↔ y = w 1 := by
    simpa only [pairRel, decide_eq_decide] using congrArg (fun p => p.2.1) hrel
  have hadj0 : G.Adj (u 0) x ↔ H.Adj (w 0) y := by
    simpa only [pairRel, decide_eq_decide] using congrArg (fun p => p.2.2.1) hrel
  have hadj1 : G.Adj (u 1) x ↔ H.Adj (w 1) y := by
    simpa only [pairRel, decide_eq_decide] using congrArg (fun p => p.2.2.2) hrel
  have heq : ∀ i : Fin 2, x = u i ↔ y = w i := fun i => by
    fin_cases i
    · exact heq0
    · exact heq1
  have hadj : ∀ i : Fin 2, G.Adj (u i) x ↔ H.Adj (w i) y := fun i => by
    fin_cases i
    · exact hadj0
    · exact hadj1
  have hsnoc : G.tupleAtom (Fin.snoc u x) = H.tupleAtom (Fin.snoc w y) := by
    refine tupleAtom_eq_iff.2 (Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_)))
    · refine Fin.lastCases
        ⟨iff_of_true rfl rfl, by simp only [G.loopless.irrefl, H.loopless.irrefl]⟩ fun j => ?_
      simp only [Fin.snoc_last, Fin.snoc_castSucc, G.adj_comm _ (u j), H.adj_comm _ (w j)]
      exact ⟨heq j, hadj j⟩
    · simp only [Fin.snoc_castSucc, Fin.snoc_last, eq_comm (a := u i), eq_comm (a := w i)]
      exact ⟨heq i, hadj i⟩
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
  refine wlRefine_eq_wlRefine_iff.2 ⟨h0, ?_⟩
  have hatom := tupleAtom_eq_iff.1 h0 0 1
  have hm : (Finset.univ : Finset V).val.map (pairRel G u) =
      (Finset.univ : Finset W).val.map (pairRel H w) := by
    ext b
    simp only [Multiset.count_map_univ, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter_pairRel_eq hG u b, card_filter_pairRel_eq hH w b,
      decide_eq_decide.2 hatom.1, decide_eq_decide.2 hatom.2]
  obtain ⟨f, hf⟩ := Equiv.exists_apply_eq_iff_map_univ_eq.2 hm
  exact Equiv.exists_apply_eq_iff_map_univ_eq.1
    ⟨f, fun x => (wlStepProfile_eq_of_pairRel_eq h0 (hf x).symm).symm⟩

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
  rcases p with ⟨⟨⟩, ⟨⟩⟩
  · have hrow : ∀ x : V, (Finset.univ.filter (fun y : V =>
        (decide (x = y), decide (G.Adj x y)) = (false, false))).card = v - (k + 1) := fun x => by
      have heq : Finset.univ.filter (fun y : V =>
          (decide (x = y), decide (G.Adj x y)) = (false, false)) =
          (insert x (G.neighborFinset x))ᶜ := Finset.ext fun y => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          decide_eq_false_iff_not, Finset.mem_compl, Finset.mem_insert, G.mem_neighborFinset,
          not_or, eq_comm (a := x)]
      rw [heq, Finset.card_compl, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
        G.card_neighborFinset_eq_degree, hG.regular x, hG.card_eq]
    simp only [hrow, Finset.sum_const, Finset.card_univ, hG.card_eq, smul_eq_mul]
  · have hrow : ∀ x : V, (Finset.univ.filter (fun y : V =>
        (decide (x = y), decide (G.Adj x y)) = (false, true))).card = k := fun x => by
      have heq : Finset.univ.filter (fun y : V =>
          (decide (x = y), decide (G.Adj x y)) = (false, true)) = G.neighborFinset x :=
        Finset.ext fun y => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
            decide_eq_false_iff_not, decide_eq_true_eq, G.mem_neighborFinset]
          exact ⟨And.right, fun h => ⟨G.ne_of_adj h, h⟩⟩
      rw [heq, G.card_neighborFinset_eq_degree, hG.regular x]
    simp only [hrow, Finset.sum_const, Finset.card_univ, hG.card_eq, smul_eq_mul]
  · have hrow : ∀ x : V, (Finset.univ.filter (fun y : V =>
        (decide (x = y), decide (G.Adj x y)) = (true, false))).card = 1 := fun x => by
      have heq : Finset.univ.filter (fun y : V =>
          (decide (x = y), decide (G.Adj x y)) = (true, false)) = {x} := Finset.ext fun y => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          decide_eq_true_eq, decide_eq_false_iff_not, Finset.mem_singleton]
        exact ⟨fun ⟨h, _⟩ => h.symm, fun h => ⟨h.symm, h ▸ G.loopless.irrefl x⟩⟩
      rw [heq, Finset.card_singleton]
    simp only [hrow, Finset.sum_const, Finset.card_univ, hG.card_eq, smul_eq_mul, mul_one]
  · simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Prod.mk.injEq, decide_eq_true_eq]
    rintro x y ⟨rfl, hadj⟩
    exact G.loopless.irrefl x hadj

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
  have hm : (Finset.univ : Finset (Fin 2 → V)).val.map (pairKind G) =
      (Finset.univ : Finset (Fin 2 → W)).val.map (pairKind H) := by
    rw [Multiset.ext]
    intro p
    rw [Multiset.count_map_univ, Multiset.count_map_univ, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype,
      card_filter_pairKind_eq hG p, card_filter_pairKind_eq hH p]
  obtain ⟨e, he⟩ := Equiv.exists_apply_eq_iff_map_univ_eq.2 hm
  rw [wlHistogram_eq, wlHistogram_eq]
  refine Equiv.exists_apply_eq_iff_map_univ_eq.1 ⟨e, fun u => ?_⟩
  have hkind : pairKind H (e u) = pairKind G u := he u
  have hatom : G.tupleAtom u = H.tupleAtom (e u) := by
    refine tupleAtom_eq_iff.2 fun i j => ?_
    have hk : (H.Adj (e u 0) (e u 1) ↔ G.Adj (u 0) (u 1)) ∧ (e u 0 = e u 1 ↔ u 0 = u 1) := by
      have h1 := congrArg Prod.fst hkind
      have h2 := congrArg Prod.snd hkind
      simp only [pairKind, decide_eq_decide] at h1 h2
      exact ⟨h2, h1⟩
    fin_cases i <;> fin_cases j
    · exact ⟨iff_of_true rfl rfl, by simp only [G.loopless.irrefl, H.loopless.irrefl]⟩
    · exact ⟨hk.2.symm, hk.1.symm⟩
    · change (u 1 = u 0 ↔ e u 1 = e u 0) ∧ (G.Adj (u 1) (u 0) ↔ H.Adj (e u 1) (e u 0))
      exact ⟨⟨fun h => (hk.2.symm.1 h.symm).symm, fun h => (hk.2.1 h.symm).symm⟩, by
        rw [G.adj_comm (u 1) (u 0), H.adj_comm (e u 1) (e u 0)]; exact hk.1.symm⟩
    · exact ⟨iff_of_true rfl rfl, by simp only [G.loopless.irrefl, H.loopless.irrefl]⟩
  exact (isStronglyRegular_wlColoring_two_eq hG hH n hatom).symm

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

private theorem card_four_pick_two {α : Type*} [DecidableEq α] {s : Finset α} (hcard : s.card = 4) :
    ∃ a ∈ s, ∃ b ∈ s, b ≠ a ∧ ((s.erase a).erase b).card = 2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
  have hcard1 : (s.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < (s.erase a).card)
  exact ⟨a, ha, b, (Finset.mem_erase.1 hb).2, (Finset.mem_erase.1 hb).1,
    by rw [Finset.card_erase_of_mem hb, hcard1]⟩

/-- The Shrikhande graph is `K_4`-free. -/
theorem shrikhandeGraph_cliqueFree_four : shrikhandeGraph.CliqueFree 4 := by
  intro s hs
  obtain ⟨a, ha, x, hxs, hxa, hcard2⟩ := card_four_pick_two hs.card_eq
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (by omega : 0 < ((s.erase a).erase x).card)
  have hyx : y ≠ x := (Finset.mem_erase.1 hy).1
  have hya : y ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).1
  have hys : y ∈ s := (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).2
  have hcard1 : (((s.erase a).erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hy, hcard2]
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < (((s.erase a).erase x).erase y).card)
  have hzy : z ≠ y := (Finset.mem_erase.1 hz).1
  have hzx : z ≠ x := (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).1
  have hza : z ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).2).1
  have hzs : z ∈ s := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).2).2
  have hmem : ∀ {w : ZMod 4 × ZMod 4}, w ∈ s → w ≠ a → w - a ∈ shrikhandeDiffs := fun {w} hw hwa =>
    show w - a ∈ shrikhandeDiffs from hs.isClique ha hw hwa.symm
  exact shrikhandeDiffs_triangleFree (x - a) (hmem hxs hxa) (y - a) (hmem hys hya)
    (z - a) (hmem hzs hza) (fun he => hyx (sub_left_inj.1 he).symm)
    (fun he => hzx (sub_left_inj.1 he).symm) (fun he => hzy (sub_left_inj.1 he).symm)
    ⟨(shrikhandeGraph_adj_sub x y a).2 (hs.isClique hxs hys hyx.symm),
      (shrikhandeGraph_adj_sub x z a).2 (hs.isClique hxs hzs hzx.symm),
      (shrikhandeGraph_adj_sub y z a).2 (hs.isClique hys hzs hzy.symm)⟩

private def rookRowSet (r : Fin 4) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.image (Prod.mk r)

private def rookColSet (c : Fin 4) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.image (fun r => (r, c))

private theorem rookRowSet_isNClique (r : Fin 4) : rookGraph.IsNClique 4 (rookRowSet r) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [rookRowSet, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨c₁, rfl⟩
    rcases hy with ⟨c₂, rfl⟩
    change (r, c₁) ≠ (r, c₂) ∧ (r = r ∨ c₁ = c₂)
    exact ⟨hxy, Or.inl rfl⟩
  · rw [rookRowSet, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
      Finset.card_fin]

private theorem rookColSet_isNClique (c : Fin 4) : rookGraph.IsNClique 4 (rookColSet c) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [rookColSet, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨r₁, rfl⟩
    rcases hy with ⟨r₂, rfl⟩
    change (r₁, c) ≠ (r₂, c) ∧ (r₁ = r₂ ∨ c = c)
    exact ⟨hxy, Or.inr rfl⟩
  · rw [rookColSet, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
      Finset.card_fin]

private theorem coord_eq_of_isNClique_pair {s : Finset (Fin 4 × Fin 4)}
    (hs : rookGraph.IsNClique 4 s) {f g : Fin 4 × Fin 4 → Fin 4}
    (hfg_adj : ∀ u v : Fin 4 × Fin 4, rookGraph.Adj u v → f u = f v ∨ g u = g v)
    (hfg_inj : ∀ u v : Fin 4 × Fin 4, f u = f v → g u = g v → u = v)
    {a b : Fin 4 × Fin 4} (ha : a ∈ s) (hb : b ∈ s) (hba : b ≠ a) (hfa : f a = f b) :
    ∀ x ∈ s, f x = f a := by
  intro x hx
  by_cases hxa : x = a
  · rw [hxa]
  · by_cases hxb : x = b
    · rw [hxb, hfa]
    · rcases hfg_adj a x (hs.isClique ha hx (Ne.symm hxa)) with h1 | h1
      · exact h1.symm
      · rcases hfg_adj b x (hs.isClique hb hx (Ne.symm hxb)) with h2 | h2
        · exact h2.symm.trans hfa.symm
        · exfalso; exact hba (hfg_inj b a hfa.symm (h2.trans h1.symm))

private theorem rookGraph_isNClique_four_iff (s : Finset (Fin 4 × Fin 4)) :
    rookGraph.IsNClique 4 s ↔ (∃ r, s = rookRowSet r) ∨ (∃ c, s = rookColSet c) := by
  constructor
  · intro hs
    obtain ⟨a, ha, b, hbs, hba, _⟩ := card_four_pick_two hs.card_eq
    have hadj : a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2) := hs.isClique ha hbs hba.symm
    rcases hadj.2 with h1 | h2
    · have hall : ∀ x ∈ s, x.1 = a.1 := coord_eq_of_isNClique_pair hs
        (fun _ _ h => h.2) (fun _ _ h1 h2 => Prod.ext h1 h2) ha hbs hba h1
      refine Or.inl ⟨a.1, Finset.eq_of_subset_of_card_le
        (fun x hx => Finset.mem_image.2 ⟨x.2, Finset.mem_univ _, by rw [← hall x hx]⟩)
        (by rw [(rookRowSet_isNClique a.1).card_eq, hs.card_eq])⟩
    · have hall : ∀ x ∈ s, x.2 = a.2 := coord_eq_of_isNClique_pair hs
        (fun _ _ h => h.2.symm) (fun _ _ h1 h2 => Prod.ext h2 h1) ha hbs hba h2
      refine Or.inr ⟨a.2, Finset.eq_of_subset_of_card_le
        (fun x hx => Finset.mem_image.2 ⟨x.1, Finset.mem_univ _, by rw [← hall x hx]⟩)
        (by rw [(rookColSet_isNClique a.2).card_eq, hs.card_eq])⟩
  · rintro (⟨r, rfl⟩ | ⟨c, rfl⟩)
    · exact rookRowSet_isNClique r
    · exact rookColSet_isNClique c

/-- `rookGraph` contains exactly `8` `K_4` cliques (its `4` rows and `4` columns). -/
theorem card_cliqueFinset_rookGraph_four : (rookGraph.cliqueFinset 4).card = 8 := by
  have hcf : rookGraph.cliqueFinset 4 =
      Finset.univ.image rookRowSet ∪ Finset.univ.image rookColSet := by
    ext s
    simp only [SimpleGraph.mem_cliqueFinset_iff, rookGraph_isNClique_four_iff, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
  have hrow_inj : Function.Injective rookRowSet := fun r₁ r₂ h => by
    have hmem : (r₁, (0 : Fin 4)) ∈ rookRowSet r₂ := by
      rw [← h]; exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.1 hmem with ⟨_, _, heq⟩
    exact (Prod.mk.inj heq).1.symm
  have hcol_inj : Function.Injective rookColSet := fun c₁ c₂ h => by
    have hmem : ((0 : Fin 4), c₁) ∈ rookColSet c₂ := by
      rw [← h]; exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.1 hmem with ⟨_, _, heq⟩
    exact (Prod.mk.inj heq).2.symm
  have hdisj : Disjoint (Finset.univ.image rookRowSet) (Finset.univ.image rookColSet) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.1 hs1 with ⟨r, _, rfl⟩
    rcases Finset.mem_image.1 hs2 with ⟨c, _, heq⟩
    have hm0 : (r, (0 : Fin 4)) ∈ rookColSet c := by
      rw [heq]; exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    have hm1 : (r, (1 : Fin 4)) ∈ rookColSet c := by
      rw [heq]; exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.1 hm0 with ⟨_, _, h0⟩
    rcases Finset.mem_image.1 hm1 with ⟨_, _, h1⟩
    have hc0 : (0 : Fin 4) = 1 := (Prod.mk.inj h0).2.symm.trans (Prod.mk.inj h1).2
    exact absurd hc0 (by decide)
  rw [hcf, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hrow_inj,
    Finset.card_image_of_injective _ hcol_inj, Finset.card_fin]

private def rookTriangleWitness : Fin 3 → Fin 4 × Fin 4 :=
  ![(0, 0), (0, 1), (0, 2)]

/-- `3-WL` distinguishes `rookGraph` and `shrikhandeGraph` after a single round. -/
theorem rookGraph_wlHistogram_three_one_ne_shrikhandeGraph :
    rookGraph.wlHistogram 3 1 ≠ shrikhandeGraph.wlHistogram 3 1 := by
  intro heq
  have hmem : rookGraph.wlColoring 1 rookTriangleWitness ∈ shrikhandeGraph.wlHistogram 3 1 := by
    rw [← heq]
    exact mem_wlHistogram.2 ⟨rookTriangleWitness, rfl⟩
  obtain ⟨w, hw⟩ := mem_wlHistogram.1 hmem
  have hstep := (wlColoring_succ_eq_iff.1 hw).2
  simp_rw [wlColoring_zero] at hstep
  let p : Fin 4 → Fin 4 × Fin 4 := Fin.snoc rookTriangleWitness ((0 : Fin 4), (3 : Fin 4))
  have hin : rookGraph.wlStepProfile rookGraph.tupleAtom rookTriangleWitness
      ((0 : Fin 4), (3 : Fin 4)) ∈
      (Finset.univ : Finset (ZMod 4 × ZMod 4)).val.map
        (shrikhandeGraph.wlStepProfile shrikhandeGraph.tupleAtom w) :=
    hstep ▸ Multiset.mem_map_of_mem
      (rookGraph.wlStepProfile rookGraph.tupleAtom rookTriangleWitness)
      (Finset.mem_univ ((0 : Fin 4), (3 : Fin 4)))
  obtain ⟨y, _, hy⟩ := Multiset.mem_map.1 hin
  let q : Fin 4 → ZMod 4 × ZMod 4 := Fin.snoc w y
  have hsnoc : shrikhandeGraph.tupleAtom q = rookGraph.tupleAtom p :=
    (wlStepProfile_eq_iff.1 hy).1
  have hclique_rook : ∀ i j : Fin 4, i ≠ j → p i ≠ p j ∧ rookGraph.Adj (p i) (p j) := by
    decide
  have hhatom := tupleAtom_eq_iff.1 hsnoc
  have hq_inj : Function.Injective q := fun i j hij => by
    by_contra hne
    exact (hclique_rook i j hne).1 ((hhatom i j).1.1 hij)
  have hclique_shrik : shrikhandeGraph.IsNClique 4 (Finset.univ.image q) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_image.1 ha with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 hb with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hab (by rw [h])
      exact (hhatom i j).2.2 (hclique_rook i j hij).2
    · rw [Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
  exact shrikhandeGraph_cliqueFree_four _ hclique_shrik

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
