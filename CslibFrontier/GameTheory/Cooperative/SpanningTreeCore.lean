/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import CslibFrontier.GameTheory.Cooperative.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# Minimum spanning tree cost-sharing games and Bird's core rule

Given a set of agents `V`, a root `none : Option V`, and symmetric real edge costs
`w : Sym2 (Option V) → ℝ` on the complete graph `⊤` over `Option V`, the **minimum spanning tree
cost-sharing game** (`spanningTreeGame w : CostSharingGame V`) assigns to every finite coalition
`S : Finset V` the minimum total edge weight `coalitionMstCost w S` of a spanning tree on the
induced complete graph over `S⁺ = Option S` (`none` together with the agents in `S`;
[TardosVazirani2007], Exercise 1.8, p. 28).

Given any minimum spanning tree `T` of `(⊤ : SimpleGraph (Option V))` rooted at `none`, **Bird's
cost-sharing rule** (`birdShare hT w`) charges each agent `i : V` the weight of the first edge on
the unique path from `some i` to `none` in `T`, namely `w s(some i, hT.parent none (some i))`.
Because every edge of `T` joins a unique non-root vertex to its parent, the shares are
budget-balanced (`sum_birdShare_eq_edgeWeightSum`). Deleting the Bird edges of a coalition `S` from
`T` and inserting any spanning tree `T_S` on `S⁺` yields another spanning tree `T'` of `Option V`,
so optimality of `T` yields `∑ i ∈ S, birdShare hT w i ≤ edgeWeightSum T_S (coalitionWeight w S)`
(`sum_birdShare_le_of_isTree`). Consequently, `birdShare hT w` lies in the exact core of
`spanningTreeGame w` (`birdShare_inCore`), and every minimum spanning tree game has a nonempty core
(`spanningTreeGame_nonemptyCore`).

Note that [TardosVazirani2007], Exercise 1.8 (p. 28) states the exercise for positive integer edge
costs satisfying the triangle inequality; the core theorem proved here holds for arbitrary real
edge weights `w : Sym2 (Option V) → ℝ` without requiring integrality, nonnegativity, or the
triangle inequality.

## Main definitions

* `Cslib.GameTheory.coalitionEmbed`: canonical vertex embedding `Option S ↪ Option V`.
* `Cslib.GameTheory.coalitionWeight`: induced edge weight on `Option S`.
* `Cslib.GameTheory.coalitionMstCost`: minimum spanning tree cost on the complete graph over
  `Option S`.
* `Cslib.GameTheory.spanningTreeGame`: the minimum spanning tree `CostSharingGame V`.
* `Cslib.GameTheory.birdShare`: Bird's rooted-tree cost allocation
  `i ↦ w s(some i, hT.parent none (some i))`.

## Main results

* `Cslib.GameTheory.coalitionMstCost_eq_of_isMST`,
  `Cslib.GameTheory.coalitionMstCost_le_of_isTree`,
  `Cslib.GameTheory.coalitionMstCost_empty`,
  `Cslib.GameTheory.coalitionMstCost_univ_eq_of_isMST`: characterization of coalition MST costs.
* `Cslib.GameTheory.spanningTreeGame_isSubadditive`: the minimum spanning tree game is subadditive.
* `Cslib.GameTheory.sum_birdShare_eq_edgeWeightSum`: budget balance of `birdShare` for any tree `T`.
* `Cslib.GameTheory.sum_birdShare_le_of_isTree`,
  `Cslib.GameTheory.birdShare_isCoreFeasible`,
  `Cslib.GameTheory.birdShare_inCore`,
  `Cslib.GameTheory.spanningTreeGame_nonemptyCore`: Bird's cost-sharing allocation on any MST lies
  in the core of `spanningTreeGame w` ([TardosVazirani2007], Exercise 1.8, p. 28).

## References

* [É. Tardos and V. V. Vazirani, *Basic Solution Concepts and Computational Issues*, Chapter 1 of
  *Algorithmic Game Theory*][TardosVazirani2007], Exercise 1.8, p. 28.
-/

public section

namespace Cslib.GameTheory

open Finset SimpleGraph

section CoalitionMST

variable {V : Type*}

/-- Canonical embedding of the rooted coalition vertex set `S⁺ = Option S` (`none` for the root,
`some ⟨i, hi⟩` for `i ∈ S`) into `Option V`. -/
@[expose] def coalitionEmbed (S : Finset V) : Option S ↪ Option V :=
  ⟨Option.map Subtype.val, Option.map_injective Subtype.val_injective⟩

@[simp]
theorem coalitionEmbed_none (S : Finset V) : coalitionEmbed S none = none := rfl

@[simp]
theorem coalitionEmbed_some (S : Finset V) (i : S) :
    coalitionEmbed S (some i) = some i.val := rfl

/-- Induced edge weight function on `Option S` obtained by pulling back `w` along
`coalitionEmbed S`. -/
@[expose] def coalitionWeight (w : Sym2 (Option V) → ℝ) (S : Finset V) :
    Sym2 (Option S) → ℝ :=
  fun e => w (e.map (coalitionEmbed S))

private theorem exists_isMST_coalition (w : Sym2 (Option V) → ℝ) (S : Finset V) :
    ∃ T : SimpleGraph (Option S), IsMST (⊤ : SimpleGraph (Option S)) (coalitionWeight w S) T :=
  SimpleGraph.exists_isMST SimpleGraph.connected_top (coalitionWeight w S)

/-- Minimum spanning tree cost `c(S)` of the complete graph induced on `S⁺ = Option S`
([TardosVazirani2007], Exercise 1.8, p. 28). -/
noncomputable def coalitionMstCost (w : Sym2 (Option V) → ℝ) (S : Finset V) : ℝ :=
  edgeWeightSum (exists_isMST_coalition w S).choose (coalitionWeight w S)

theorem coalitionMstCost_eq_of_isMST {w : Sym2 (Option V) → ℝ} {S : Finset V}
    {T : SimpleGraph (Option S)} (hT : IsMST (⊤ : SimpleGraph (Option S)) (coalitionWeight w S) T) :
    coalitionMstCost w S = edgeWeightSum T (coalitionWeight w S) := by
  have hspec := (exists_isMST_coalition w S).choose_spec
  exact le_antisymm (hspec.2 T hT.1) (hT.2 _ hspec.1)

theorem coalitionMstCost_le_of_isTree (w : Sym2 (Option V) → ℝ) (S : Finset V)
    {T : SimpleGraph (Option S)} (hT : T.IsTree) :
    coalitionMstCost w S ≤ edgeWeightSum T (coalitionWeight w S) :=
  (exists_isMST_coalition w S).choose_spec.2 T ⟨le_top, hT⟩

theorem coalitionMstCost_empty (w : Sym2 (Option V) → ℝ) :
    coalitionMstCost w (∅ : Finset V) = 0 := by
  classical
  have hT := (exists_isMST_coalition w ∅).choose_spec.1.2
  have hcard : (exists_isMST_coalition w ∅).choose.edgeFinset.card = 0 := by
    have h := hT.card_edgeFinset
    simp only [Fintype.card_option, Fintype.card_coe, Finset.card_empty] at h
    omega
  rw [coalitionMstCost, edgeWeightSum_eq_sum_edgeFinset, Finset.card_eq_zero.mp hcard,
    Finset.sum_empty]

theorem coalitionMstCost_nonneg {w : Sym2 (Option V) → ℝ} (hw : ∀ e, 0 ≤ w e) (S : Finset V) :
    0 ≤ coalitionMstCost w S := by
  classical
  rw [coalitionMstCost, edgeWeightSum_eq_sum_edgeFinset]
  exact Finset.sum_nonneg fun e _ => hw _

/-- The **minimum spanning tree cost-sharing game** on agent set `V` with root `none` and symmetric
edge costs `w : Sym2 (Option V) → ℝ` ([TardosVazirani2007], Exercise 1.8, p. 28). -/
noncomputable def spanningTreeGame (w : Sym2 (Option V) → ℝ) : CostSharingGame V where
  cost := coalitionMstCost w
  cost_empty := coalitionMstCost_empty w

@[simp]
theorem spanningTreeGame_cost (w : Sym2 (Option V) → ℝ) (S : Finset V) :
    (spanningTreeGame w).cost S = coalitionMstCost w S := by
  rw [spanningTreeGame]

private theorem edgeFinset_map_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α ↪ β) (G : SimpleGraph α) [DecidableRel G.Adj] [DecidableRel (G.map f).Adj] :
    (G.map f).edgeFinset = G.edgeFinset.image (Sym2.map f) := by
  ext e
  simp only [mem_edgeFinset, Finset.mem_image]
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet, SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨s(a, b), G.mem_edgeSet.mpr hab, rfl⟩
    · rintro ⟨e', he', hmap⟩
      induction e' using Sym2.ind with
      | _ a b =>
        rw [G.mem_edgeSet] at he'
        change s(f a, f b) = s(x, y) at hmap
        rw [Sym2.eq_iff] at hmap
        rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a, b, he', rfl, rfl⟩
        · exact ⟨b, a, he'.symm, rfl, rfl⟩

private theorem edgeWeightSum_map {α β : Type*} [Finite α] [Finite β]
    (f : α ↪ β) (G : SimpleGraph α) (w : Sym2 β → ℝ) :
    edgeWeightSum (G.map f) w = edgeWeightSum G (fun e => w (e.map f)) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  classical
  rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset, edgeFinset_map_eq,
    Finset.sum_image]
  intro e₁ _ e₂ _ h
  exact Sym2.map.injective f.injective h

private theorem reachable_map {α β : Type*} (f : α ↪ β) {G : SimpleGraph α} {a b : α}
    (h : G.Reachable a b) : (G.map f).Reachable (f a) (f b) := by
  obtain ⟨p⟩ := h
  exact ⟨p.map (SimpleGraph.Embedding.map f G).toHom⟩

theorem coalitionMstCost_univ_eq_of_isMST [Fintype V] {w : Sym2 (Option V) → ℝ}
    {T : SimpleGraph (Option V)} (hMST : IsMST (⊤ : SimpleGraph (Option V)) w T) :
    coalitionMstCost w Finset.univ = edgeWeightSum T w := by
  classical
  let eFin : (Finset.univ : Finset V) ≃ V :=
    ⟨Subtype.val, fun v => ⟨v, Finset.mem_univ v⟩, fun _ => rfl, fun _ => rfl⟩
  let eEquiv : Option (Finset.univ : Finset V) ≃ Option V := Equiv.optionCongr eFin
  have he_eq : (eEquiv : Option (Finset.univ : Finset V) → Option V) =
      coalitionEmbed Finset.univ := by
    funext x
    cases x <;> rfl
  let T_u : SimpleGraph (Option (Finset.univ : Finset V)) := T.map eEquiv.symm.toEmbedding
  have hTu_iso : T_u ≃g T :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {a b} => by
        change T.Adj (eEquiv a) (eEquiv b) ↔ (T.map eEquiv.symm.toEmbedding).Adj a b
        rw [SimpleGraph.map_adj]
        constructor
        · intro h
          exact ⟨eEquiv a, eEquiv b, h,
            eEquiv.symm_apply_apply a, eEquiv.symm_apply_apply b⟩
        · rintro ⟨x, y, hxy, hx, hy⟩
          have hx' : eEquiv a = x := by rw [← hx, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
          have hy' : eEquiv b = y := by rw [← hy, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
          rw [hx', hy']
          exact hxy }
  have hTu_tree : T_u.IsTree := by
    have hconn : T_u.Connected := hTu_iso.connected_iff.mpr hMST.1.2.connected
    have hcard : T_u.edgeFinset.card + 1 = Fintype.card (Option (Finset.univ : Finset V)) := by
      have hmap : T_u.edgeFinset.card = T.edgeFinset.card := by
        rw [edgeFinset_map_eq, Finset.card_image_of_injective _
          (Sym2.map.injective eEquiv.symm.toEmbedding.injective)]
      rw [hmap, Fintype.card_congr eEquiv]
      exact hMST.1.2.card_edgeFinset
    rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← edgeFinset_card]
    exact ⟨hconn, hcard⟩
  have hTu_wt : edgeWeightSum T_u (coalitionWeight w Finset.univ) = edgeWeightSum T w := by
    rw [edgeWeightSum_map]
    refine congrArg (edgeWeightSum T) (funext fun e => ?_)
    simp only [coalitionWeight, ← he_eq, Sym2.map_map]
    have hid : (⇑eEquiv ∘ ⇑eEquiv.symm.toEmbedding) = id :=
      funext fun x => eEquiv.apply_symm_apply x
    rw [hid, Sym2.map_id]
    rfl
  have hle : coalitionMstCost w Finset.univ ≤ edgeWeightSum T w := by
    rw [← hTu_wt]
    exact coalitionMstCost_le_of_isTree w Finset.univ hTu_tree
  have hge : edgeWeightSum T w ≤ coalitionMstCost w Finset.univ := by
    let T_opt := (exists_isMST_coalition w Finset.univ).choose
    have hopt_spec := (exists_isMST_coalition w Finset.univ).choose_spec
    let T_lift : SimpleGraph (Option V) := T_opt.map (coalitionEmbed Finset.univ)
    have hlift_iso : T_opt ≃g T_lift :=
      { toEquiv := eEquiv
        map_rel_iff' := fun {a b} => by
          change (T_opt.map (coalitionEmbed Finset.univ)).Adj (eEquiv a) (eEquiv b) ↔ T_opt.Adj a b
          rw [SimpleGraph.map_adj]
          simp only [← he_eq]
          constructor
          · rintro ⟨x, y, hxy, hx, hy⟩
            rw [← eEquiv.injective hx, ← eEquiv.injective hy]
            exact hxy
          · intro h
            exact ⟨a, b, h, rfl, rfl⟩ }
    have hlift_tree : T_lift.IsTree := by
      have hconn : T_lift.Connected := hlift_iso.connected_iff.mp hopt_spec.1.2.connected
      have hcard : T_lift.edgeFinset.card + 1 = Fintype.card (Option V) := by
        rw [edgeFinset_map_eq, Finset.card_image_of_injective _
          (Sym2.map.injective (coalitionEmbed Finset.univ).injective), ← Fintype.card_congr eEquiv]
        exact hopt_spec.1.2.card_edgeFinset
      rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ← edgeFinset_card]
      exact ⟨hconn, hcard⟩
    have hwt : edgeWeightSum T_lift w = coalitionMstCost w Finset.univ := by
      rw [edgeWeightSum_map]
      rfl
    rw [← hwt]
    exact hMST.2 T_lift ⟨le_top, hlift_tree⟩
  exact le_antisymm hle hge

/-- The minimum spanning tree cost-sharing game is subadditive: for disjoint coalitions `S₁, S₂`,
combining their MSTs at the shared root `none` produces a spanning tree on `(S₁ ∪ S₂)⁺`. -/
theorem spanningTreeGame_isSubadditive [DecidableEq V] (w : Sym2 (Option V) → ℝ) :
    (spanningTreeGame w).IsSubadditive := by
  classical
  intro S₁ S₂ hdisj
  let T₁ := (exists_isMST_coalition w S₁).choose
  let T₂ := (exists_isMST_coalition w S₂).choose
  have hT₁ := (exists_isMST_coalition w S₁).choose_spec.1.2
  have hT₂ := (exists_isMST_coalition w S₂).choose_spec.1.2
  let f₁ : Option S₁ ↪ Option (S₁ ∪ S₂ : Finset V) :=
    ⟨Option.map fun i => ⟨i.val, Finset.mem_union_left S₂ i.property⟩,
      Option.map_injective fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  let f₂ : Option S₂ ↪ Option (S₁ ∪ S₂ : Finset V) :=
    ⟨Option.map fun i => ⟨i.val, Finset.mem_union_right S₁ i.property⟩,
      Option.map_injective fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  let L₁ := T₁.map f₁
  let L₂ := T₂.map f₂
  let T_u := L₁ ⊔ L₂
  have hdisj_edges : Disjoint L₁.edgeFinset L₂.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [mem_edgeFinset] at he₁ he₂
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet, SimpleGraph.map_adj] at he₁ he₂
      obtain ⟨a₁, b₁, hab₁, hx₁, hy₁⟩ := he₁
      obtain ⟨a₂, b₂, _, hx₂, hy₂⟩ := he₂
      have hne_none : x ≠ none ∨ y ≠ none := by
        by_contra h
        push Not at h
        have ha₁ : a₁ = none := by cases a₁ <;> simp [f₁, h.1] at hx₁ ⊢
        have hb₁ : b₁ = none := by cases b₁ <;> simp [f₁, h.2] at hy₁ ⊢
        exact hab₁.ne (ha₁.trans hb₁.symm)
      have hcontra : ∀ {z : Option (S₁ ∪ S₂ : Finset V)} {u₁ : Option S₁} {u₂ : Option S₂},
          z ≠ none → f₁ u₁ = z → f₂ u₂ = z → False := by
        intro z u₁ u₂ hz hu₁ hu₂
        cases u₁ with
        | none => exact hz hu₁.symm
        | some i₁ =>
          cases u₂ with
          | none => exact hz hu₂.symm
          | some i₂ =>
            have hi : i₁.val = i₂.val := by simpa [f₁, f₂] using hu₁.trans hu₂.symm
            exact Finset.disjoint_left.mp hdisj i₁.property (hi ▸ i₂.property)
      rcases hne_none with hx | hy
      · exact hcontra hx hx₁ hx₂
      · exact hcontra hy hy₁ hy₂
  have hreach_none : ∀ x : Option (S₁ ∪ S₂ : Finset V), T_u.Reachable x none := by
    rintro (_ | ⟨v, hv⟩)
    · exact SimpleGraph.Reachable.rfl
    · rcases Finset.mem_union.mp hv with hv₁ | hv₂
      · exact (reachable_map f₁ (hT₁.connected (some ⟨v, hv₁⟩) none)).mono le_sup_left
      · exact (reachable_map f₂ (hT₂.connected (some ⟨v, hv₂⟩) none)).mono le_sup_right
  have hconn : T_u.Connected := ⟨fun x y => (hreach_none x).trans (hreach_none y).symm⟩
  have hedge_union : T_u.edgeFinset = L₁.edgeFinset ∪ L₂.edgeFinset := by
    ext e
    simp [T_u, mem_edgeFinset]
  have hcard : T_u.edgeFinset.card + 1 = Fintype.card (Option (S₁ ∪ S₂ : Finset V)) := by
    rw [hedge_union, Finset.card_union_of_disjoint hdisj_edges,
      edgeFinset_map_eq, edgeFinset_map_eq,
      Finset.card_image_of_injective _ (Sym2.map.injective f₁.injective),
      Finset.card_image_of_injective _ (Sym2.map.injective f₂.injective)]
    have hc₁ : T₁.edgeFinset.card + 1 = S₁.card + 1 := by
      simpa only [Fintype.card_option, Fintype.card_coe] using hT₁.card_edgeFinset
    have hc₂ : T₂.edgeFinset.card + 1 = S₂.card + 1 := by
      simpa only [Fintype.card_option, Fintype.card_coe] using hT₂.card_edgeFinset
    simp only [Fintype.card_option, Fintype.card_coe, Finset.card_union_of_disjoint hdisj]
    omega
  have hTu_tree : T_u.IsTree := by
    rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← edgeFinset_card]
    exact ⟨hconn, hcard⟩
  have hwt : edgeWeightSum T_u (coalitionWeight w (S₁ ∪ S₂)) =
      coalitionMstCost w S₁ + coalitionMstCost w S₂ := by
    rw [edgeWeightSum_eq_sum_edgeFinset, hedge_union, Finset.sum_union hdisj_edges,
      ← edgeWeightSum_eq_sum_edgeFinset, ← edgeWeightSum_eq_sum_edgeFinset,
      edgeWeightSum_map, edgeWeightSum_map]
    have h₁ : (fun e : Sym2 (Option S₁) => coalitionWeight w (S₁ ∪ S₂) (e.map f₁)) =
        coalitionWeight w S₁ := by
      funext e
      simp only [coalitionWeight, Sym2.map_map]
      congr 1
      refine congrArg (fun g => Sym2.map g e) (funext fun x => ?_)
      cases x <;> rfl
    have h₂ : (fun e : Sym2 (Option S₂) => coalitionWeight w (S₁ ∪ S₂) (e.map f₂)) =
        coalitionWeight w S₂ := by
      funext e
      simp only [coalitionWeight, Sym2.map_map]
      congr 1
      refine congrArg (fun g => Sym2.map g e) (funext fun x => ?_)
      cases x <;> rfl
    rw [h₁, h₂]
    rfl
  simpa only [spanningTreeGame_cost, ← hwt] using coalitionMstCost_le_of_isTree w (S₁ ∪ S₂) hTu_tree

end CoalitionMST

section BirdRule

variable {V : Type*}

/-- The first edge `s(some i, hT.parent none (some i))` on the unique path from `some i` to the
root `none` in a tree `T` on `Option V`. -/
private noncomputable def birdEdge {T : SimpleGraph (Option V)} (hT : T.IsTree) (i : V) :
    Sym2 (Option V) :=
  s(some i, hT.parent none (some i))

private theorem birdEdge_mem_edgeSet {T : SimpleGraph (Option V)} (hT : T.IsTree) (i : V) :
    birdEdge hT i ∈ T.edgeSet :=
  T.mem_edgeSet.mpr (hT.adj_parent none (Option.some_ne_none i))

private theorem birdEdge_injective {T : SimpleGraph (Option V)} (hT : T.IsTree) :
    Function.Injective (birdEdge hT) := by
  intro i j h
  rw [birdEdge, birdEdge, Sym2.eq_iff] at h
  rcases h with ⟨hij, _⟩ | ⟨hi, hj⟩
  · exact Option.some.inj hij
  · have h₁ := hT.length_pathTo_parent none (Option.some_ne_none i)
    have h₂ := hT.length_pathTo_parent none (Option.some_ne_none j)
    rw [hj] at h₁
    rw [← hi] at h₂
    omega

/-- **Bird's cost-sharing allocation** on a tree `T` over `Option V` rooted at `none`
([TardosVazirani2007], Exercise 1.8, p. 28): agent `i : V` pays the cost of the first edge on the
unique path from `some i` to the root `none` in `T`. -/
noncomputable def birdShare {T : SimpleGraph (Option V)} (hT : T.IsTree)
    (w : Sym2 (Option V) → ℝ) (i : V) : ℝ :=
  w s(some i, hT.parent none (some i))

theorem birdShare_eq {T : SimpleGraph (Option V)} (hT : T.IsTree) (w : Sym2 (Option V) → ℝ)
    (i : V) : birdShare hT w i = w s(some i, hT.parent none (some i)) := by
  rw [birdShare]

theorem birdShare_nonneg {T : SimpleGraph (Option V)} (hT : T.IsTree) {w : Sym2 (Option V) → ℝ}
    (hw : ∀ e, 0 ≤ w e) (i : V) : 0 ≤ birdShare hT w i :=
  hw _

/-- **Budget balance of Bird's cost-sharing rule** ([TardosVazirani2007], Exercise 1.8, p. 28):
for any spanning tree `T` on `Option V`, the sum of agents' shares equals the total edge weight of
`T`. -/
theorem sum_birdShare_eq_edgeWeightSum [Fintype V] {T : SimpleGraph (Option V)} (hT : T.IsTree)
    (w : Sym2 (Option V) → ℝ) :
    ∑ i : V, birdShare hT w i = edgeWeightSum T w := by
  classical
  rw [edgeWeightSum_eq_sum_edgeFinset]
  refine Finset.sum_bij (fun i _ => birdEdge hT i)
    (fun i _ => mem_edgeFinset.mpr (birdEdge_mem_edgeSet hT i))
    (fun i _ j _ h => birdEdge_injective hT h)
    (fun e he => ?_)
    (fun _ _ => rfl)
  rw [mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet] at he
    rcases (hT.adj_iff_parent none).mp he with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · cases x with
      | none => exact absurd rfl hx
      | some i => exact ⟨i, Finset.mem_univ i, rfl⟩
    · cases y with
      | none => exact absurd rfl hy
      | some j => exact ⟨j, Finset.mem_univ j, by simp [birdEdge, Sym2.eq_swap]⟩

/-- **Core inequality against any coalition tree** ([TardosVazirani2007], Exercise 1.8, p. 28):
if `T` is a minimum spanning tree of `(⊤ : SimpleGraph (Option V))` under `w`, then for every
coalition `S : Finset V` and every spanning tree `T_S` on `Option S`, the total Bird cost charged
to `S` is at most the edge weight of `T_S`. -/
theorem sum_birdShare_le_of_isTree [Finite V] {w : Sym2 (Option V) → ℝ}
    {T : SimpleGraph (Option V)} (hMST : IsMST (⊤ : SimpleGraph (Option V)) w T)
    (S : Finset V) {T_S : SimpleGraph (Option S)} (hTS : T_S.IsTree) :
    ∑ i ∈ S, birdShare hMST.left.right w i ≤ edgeWeightSum T_S (coalitionWeight w S) := by
  have := Fintype.ofFinite V
  classical
  have hT : T.IsTree := hMST.1.2
  let E_S_fin : Finset (Sym2 (Option V)) := S.image (birdEdge hT)
  let F : SimpleGraph (Option V) := T.deleteEdges (E_S_fin : Set (Sym2 (Option V)))
  let L : SimpleGraph (Option V) := T_S.map (coalitionEmbed S)
  let T' : SimpleGraph (Option V) := F ⊔ L
  have hF_reach : ∀ x : Option V, ∃ a : Option S, F.Reachable x (coalitionEmbed S a) := by
    intro x
    induction hlen : (hT.pathTo none x).length using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      cases x with
      | none => exact ⟨none, SimpleGraph.Reachable.rfl⟩
      | some j =>
        by_cases hj : j ∈ S
        · exact ⟨some ⟨j, hj⟩, SimpleGraph.Reachable.rfl⟩
        · have hadj : T.Adj (some j) (hT.parent none (some j)) :=
            hT.adj_parent none (Option.some_ne_none j)
          have hnot_mem : birdEdge hT j ∉ (E_S_fin : Set (Sym2 (Option V))) := by
            simp only [E_S_fin, Finset.mem_coe, Finset.mem_image]
            rintro ⟨i, hi, heq⟩
            exact hj (birdEdge_injective hT heq ▸ hi)
          have hFadj : F.Adj (some j) (hT.parent none (some j)) := by
            rw [deleteEdges_adj]
            exact ⟨hadj, hnot_mem⟩
          have hlt : (hT.pathTo none (hT.parent none (some j))).length < k := by
            have hstep := hT.length_pathTo_parent none (Option.some_ne_none j)
            omega
          obtain ⟨a, ha⟩ := ih _ hlt _ rfl
          exact ⟨a, hFadj.reachable.trans ha⟩
  have hT'_conn : T'.Connected := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, ha⟩ := hF_reach x
    obtain ⟨b, hb⟩ := hF_reach y
    have hab : L.Reachable (coalitionEmbed S a) (coalitionEmbed S b) :=
      reachable_map (coalitionEmbed S) (hTS.connected a b)
    exact (ha.mono le_sup_left).trans ((hab.mono le_sup_right).trans (hb.mono le_sup_left).symm)
  have hdisj_FL : Disjoint F.edgeFinset L.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e heF heL
    rw [mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff] at heF
    rw [mem_edgeFinset] at heL
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet, SimpleGraph.map_adj] at heL
      obtain ⟨a, b, _, rfl, rfl⟩ := heL
      have hTadj : T.Adj (coalitionEmbed S a) (coalitionEmbed S b) := T.mem_edgeSet.mp heF.1
      rcases (hT.adj_iff_parent none).mp hTadj with ⟨ha, hpar⟩ | ⟨hb, hpar⟩
      · cases a with
        | none => exact absurd rfl ha
        | some i =>
          refine heF.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i.val, i.property, ?_⟩))
          simp only [coalitionEmbed_some] at hpar
          simp only [birdEdge, coalitionEmbed_some, hpar]
      · cases b with
        | none => exact absurd rfl hb
        | some j =>
          refine heF.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j.val, j.property, ?_⟩))
          simp only [coalitionEmbed_some] at hpar
          simp only [birdEdge, coalitionEmbed_some, hpar, Sym2.eq_swap]
  have hE_sub : E_S_fin ⊆ T.edgeFinset := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact mem_edgeFinset.mpr (birdEdge_mem_edgeSet hT i)
  have hF_edges : F.edgeFinset = T.edgeFinset \ E_S_fin := by
    ext e
    simp [F, mem_edgeFinset]
  have hT'_edges : T'.edgeFinset = F.edgeFinset ∪ L.edgeFinset := by
    ext e
    simp [T', mem_edgeFinset]
  have hE_card : E_S_fin.card = S.card :=
    Finset.card_image_of_injective S (birdEdge_injective hT)
  have hL_card : L.edgeFinset.card = S.card := by
    rw [edgeFinset_map_eq,
      Finset.card_image_of_injective _ (Sym2.map.injective (coalitionEmbed S).injective)]
    have hc := hTS.card_edgeFinset
    simp only [Fintype.card_option, Fintype.card_coe] at hc
    omega
  have hT'_card : T'.edgeFinset.card + 1 = Fintype.card (Option V) := by
    rw [hT'_edges, Finset.card_union_of_disjoint hdisj_FL, hF_edges,
      Finset.card_sdiff_of_subset hE_sub, hE_card, hL_card]
    have hcT := hT.card_edgeFinset
    have hle_card : S.card ≤ T.edgeFinset.card := hE_card ▸ Finset.card_le_card hE_sub
    omega
  have hT'_tree : T'.IsTree := by
    rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← edgeFinset_card]
    exact ⟨hT'_conn, hT'_card⟩
  have hsum_F : edgeWeightSum F w + ∑ i ∈ S, birdShare hT w i = edgeWeightSum T w := by
    rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset, hF_edges]
    have hbird_sum : ∑ i ∈ S, birdShare hT w i = ∑ e ∈ E_S_fin, w e := by
      rw [Finset.sum_image (fun i _ j _ h => birdEdge_injective hT h)]
      rfl
    rw [hbird_sum, Finset.sum_sdiff hE_sub]
  have hsum_T' : edgeWeightSum T' w = edgeWeightSum F w + edgeWeightSum L w := by
    rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset,
      edgeWeightSum_eq_sum_edgeFinset, hT'_edges, Finset.sum_union hdisj_FL]
  have hwt_L : edgeWeightSum L w = edgeWeightSum T_S (coalitionWeight w S) :=
    edgeWeightSum_map (coalitionEmbed S) T_S w
  have hopt : edgeWeightSum T w ≤ edgeWeightSum T' w := hMST.2 T' ⟨le_top, hT'_tree⟩
  linarith

/-- Bird's cost-sharing allocation on any minimum spanning tree satisfies every core inequality. -/
theorem birdShare_isCoreFeasible [Finite V] {w : Sym2 (Option V) → ℝ}
    {T : SimpleGraph (Option V)} (hMST : IsMST (⊤ : SimpleGraph (Option V)) w T) :
    (spanningTreeGame w).IsCoreFeasible (birdShare hMST.left.right w) := by
  intro S
  exact sum_birdShare_le_of_isTree hMST S (exists_isMST_coalition w S).choose_spec.left.right

/-- **Bird's theorem (NRTV Exercise 1.8)** ([TardosVazirani2007], Exercise 1.8, p. 28):
for any minimum spanning tree `T` of the complete graph on `Option V` with edge costs `w`, charging
each agent `i : V` the cost of the first edge on the unique path from `some i` to the root `none`
in `T` is a budget-balanced allocation in the core of `spanningTreeGame w`. -/
theorem birdShare_inCore [Fintype V] {w : Sym2 (Option V) → ℝ}
    {T : SimpleGraph (Option V)} (hMST : IsMST (⊤ : SimpleGraph (Option V)) w T) :
    (spanningTreeGame w).InCore (birdShare hMST.left.right w) :=
  ⟨(sum_birdShare_eq_edgeWeightSum hMST.left.right w).trans
      (coalitionMstCost_univ_eq_of_isMST hMST).symm,
    birdShare_isCoreFeasible hMST⟩

/-- Every finite minimum spanning tree cost-sharing game has a nonempty core
([TardosVazirani2007], Exercise 1.8, p. 28). -/
theorem spanningTreeGame_nonemptyCore [Fintype V] (w : Sym2 (Option V) → ℝ) :
    (spanningTreeGame w).NonemptyCore := by
  obtain ⟨T, hMST⟩ := SimpleGraph.exists_isMST (SimpleGraph.connected_top :
    (⊤ : SimpleGraph (Option V)).Connected) w
  exact ⟨birdShare hMST.1.2 w, birdShare_inCore hMST⟩

end BirdRule

end Cslib.GameTheory
