/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.RotationSystems
public import Mathlib.Combinatorics.SimpleGraph.Clique

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.EulerPoincare
import CslibFrontier.Foundations.GroupTheory.Perm.CycleSurgery
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Combinatorial Planarity, Bounded-Genus Sparsity, and Subgraph Genus Monotonicity

Develops combinatorial planarity (`IsCombPlanar`), additive decomposition of rotation systems along
edge-closed vertex subsets (`restrictClosedRot`, `split_closed_subset`), face-length lower bounds
(`≥ 3` on connected graphs with `V ≥ 3`, `≥ 4` when triangle-free), planar and bounded-genus edge
and minimum-degree inequalities, and genus monotonicity under spanning subgraph inclusion
(`exists_rot_of_le`) and vertex deletion (`exists_rot_delete_vertex`).

## Main definitions

* `Cslib.Combinatorics.PlanarAndRotationSystems.IsCombPlanar`: existence of a genus-`0` rotation
  system on `G`.
* `Cslib.Combinatorics.PlanarAndRotationSystems.restrictClosedRot`: restriction of a rotation
  system to an edge-closed subset of vertices.
* `Cslib.Combinatorics.PlanarAndRotationSystems.ClosedSubsetSplit`: additive decomposition of
  `V`, `E`, `c`, `F`, and `eulerGenus` across an edge-closed subset and its complement.

## Main results

* `Cslib.Combinatorics.PlanarAndRotationSystems.split_closed_subset`: `ClosedSubsetSplit` holds
  for every edge-closed subset `S`.
* `Cslib.Combinatorics.PlanarAndRotationSystems.three_le_face_card_of_connected`: every dart-face
  orbit in a connected simple graph with `V ≥ 3` has length at least `3`.
* `Cslib.Combinatorics.PlanarAndRotationSystems.planar_and_genus_edge_and_degree_bounds`:
  `E ≤ 3 V - 6` (with triangulation equality `iff`), triangle-free `E ≤ 2 V - 4`, planar minimum
  degree `≤ 5`, and connected genus-`g` bound `E ≤ 3 V + 6 (g - 1)`.
* `Cslib.Combinatorics.PlanarAndRotationSystems.exists_rot_of_le`: spanning subgraphs inherit
  rotation systems of non-increasing genus preserving cyclic vertex-rotation order.
* `Cslib.Combinatorics.PlanarAndRotationSystems.exists_rot_delete_vertex`: deleting a vertex yields
  an induced rotation system of non-increasing genus.

## Implementation notes

Component additivity is packaged in the `Prop`-valued structure `ClosedSubsetSplit` so callers
access `card_verts`, `card_edges`, `comp_count`, `face_count`, and `euler_genus` by name rather
than nested conjunction projections.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PlanarAndRotationSystems

open scoped BigOperators
open Cslib.ForMathlib.SimpleGraph.Reachable (imp_of_adj)

universe u

section PlanarAndGenusBounds

variable {V : Type u}

/-- A finite simple graph `G` is combinatorially planar if it admits a rotation system of Euler
genus `0`. -/
@[expose] def IsCombPlanar [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ R : GraphRotationSystem G, eulerGenus R = 0

private lemma permOrbitCount_sumCongr {α β : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    permOrbitCount (Equiv.Perm.sumCongr σ τ) = permOrbitCount σ + permOrbitCount τ := by
  simp only [permOrbitCount_eq_card_quotient]
  rw [Nat.card_congr (Equiv.Perm.sumOrbitEquiv σ τ), Nat.card_sum]

lemma compl_closed_of_closed [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hclosed : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S)) :
    ∀ u v : V, G.Adj u v → (u ∈ Sᶜ ↔ v ∈ Sᶜ) := fun u v h => by
  simpa only [Finset.mem_compl] using not_congr (hclosed u v h)

private lemma induce_reachable_iff_of_closed {G : SimpleGraph V}
    (T : Finset V) (hT : ∀ u v : V, G.Adj u v → (u ∈ T ↔ v ∈ T))
    (u v : ↥(T : Set V)) :
    (G.induce (T : Set V)).Reachable u v ↔ G.Reachable u.val v.val :=
  ⟨fun h => h.map (SimpleGraph.Embedding.induce (T : Set V)).toHom,
    fun h => h.induce_of_closed (fun _ _ hab => (hT _ _ hab).mp) u.property v.property⟩

variable [Fintype V] [DecidableEq V]

/-- Restriction of a rotation system `R` to an edge-closed subset `S : Finset V`. -/
@[expose] def restrictClosedRot {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) (S : Finset V)
    (hclosed : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S)) :
    GraphRotationSystem (G.induce (S : Set V)) :=
  let lift : (G.induce (S : Set V)).Dart → G.Dart :=
    fun d => ⟨(d.fst.val, d.snd.val), d.adj⟩
  let step : (G.induce (S : Set V)).Dart → (G.induce (S : Set V)).Dart :=
    fun d =>
      let r := R.rot (lift d)
      have h1 : r.fst ∈ (S : Set V) := by
        rw [R.rot_fst]
        exact d.fst.property
      have h2 : r.snd ∈ (S : Set V) := (hclosed r.fst r.snd r.adj).mp h1
      ⟨(⟨r.fst, h1⟩, ⟨r.snd, h2⟩), r.adj⟩
  let stepInv : (G.induce (S : Set V)).Dart → (G.induce (S : Set V)).Dart :=
    fun d =>
      let r := R.rot.symm (lift d)
      have hfst : r.fst = d.fst.val := by
        have h := R.rot_fst r
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      have h1 : r.fst ∈ (S : Set V) := hfst.symm ▸ d.fst.property
      have h2 : r.snd ∈ (S : Set V) := (hclosed r.fst r.snd r.adj).mp h1
      ⟨(⟨r.fst, h1⟩, ⟨r.snd, h2⟩), r.adj⟩
  { rot :=
      { toFun := step
        invFun := stepInv
        left_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext
          (Subtype.ext (congrArg (fun x : G.Dart => x.fst)
            (R.rot.symm_apply_apply (lift d))))
          (Subtype.ext (congrArg (fun x : G.Dart => x.snd)
            (R.rot.symm_apply_apply (lift d)))))
        right_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext
          (Subtype.ext (congrArg (fun x : G.Dart => x.fst)
            (R.rot.apply_symm_apply (lift d))))
          (Subtype.ext (congrArg (fun x : G.Dart => x.snd)
            (R.rot.apply_symm_apply (lift d))))) }
    rot_fst := fun d => Subtype.ext (R.rot_fst (lift d))
    rot_single_orbit := fun d₁ d₂ hfst => by
      have hlift_eq : (lift d₁).fst = (lift d₂).fst := congrArg Subtype.val hfst
      have horb := R.rot_single_orbit (lift d₁) (lift d₂) hlift_eq
      obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff R.rot (lift d₁) (lift d₂)).mp horb
      refine (mem_permOrbitFinset_iff _ d₁ d₂).mpr ⟨k, ?_⟩
      have hiter : ∀ n : ℕ, lift (step^[n] d₁) = R.rot^[n] (lift d₁) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      have h1 : lift (step^[k] d₁) = lift d₂ := (hiter k).trans hk
      exact SimpleGraph.Dart.ext _ _ (Prod.ext
        (Subtype.ext (congrArg (fun x : G.Dart => x.fst) h1))
        (Subtype.ext (congrArg (fun x : G.Dart => x.snd) h1))) }

private lemma isoCount_induce_of_closed (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (hT : ∀ u v : V, G.Adj u v → (u ∈ T ↔ v ∈ T)) :
    (Finset.univ.filter fun v : V => (∀ w : V, ¬ G.Adj v w) ∧ v ∈ T).card =
      isoCount (G.induce (T : Set V)) :=
  Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).right.right⟩)
    (fun _ hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w h =>
      (Finset.mem_filter.mp hv).right.left w.val h⟩)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun v hv => ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨fun w h => (Finset.mem_filter.mp hv).right ⟨w, (hT v.val w h).mp v.property⟩ h,
       v.property⟩⟩, Subtype.ext rfl⟩)

private lemma graphCompCount_induce_of_closed (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (hT : ∀ u v : V, G.Adj u v → (u ∈ T ↔ v ∈ T)) :
    graphCompCount (G.induce (T : Set V)) = (T.image (compFinset G)).card := by
  have hcomp : ∀ u : ↥(T : Set V),
      (compFinset (G.induce (T : Set V)) u).image Subtype.val = compFinset G u.val := fun u => by
    ext v
    rw [Finset.mem_image, mem_compFinset_iff_reachable]
    refine ⟨fun ⟨w, hw, h⟩ => h ▸ (induce_reachable_iff_of_closed T hT u w).mp
        ((mem_compFinset_iff_reachable _ u w).mp hw), fun h => ?_⟩
    have hv : v ∈ (T : Set V) := (h.iff_of_adj fun _ _ hab => hT _ _ hab).mp u.property
    exact ⟨⟨v, hv⟩, (mem_compFinset_iff_reachable _ u ⟨v, hv⟩).mpr
      ((induce_reachable_iff_of_closed T hT u ⟨v, hv⟩).mpr h), rfl⟩
  rw [graphCompCount, ← Finset.card_image_of_injective _
    (Finset.image_injective Subtype.val_injective)]
  congr 1
  ext C
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, ⟨u, rfl⟩, h⟩ => ⟨u.val, u.property, (hcomp u).symm.trans h⟩,
    fun ⟨u, hu, h⟩ => ⟨compFinset _ ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩, (hcomp ⟨u, hu⟩).trans h⟩⟩

lemma compFinset_closed (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    ∀ u v : V, G.Adj u v → (u ∈ compFinset G v₀ ↔ v ∈ compFinset G v₀) := fun _ _ huv => by
  simpa only [mem_compFinset_iff_reachable] using
    ⟨fun h => h.trans huv.reachable, fun h => h.trans huv.symm.reachable⟩

lemma connected_induce_compFinset (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    (G.induce ((compFinset G v₀ : Finset V) : Set V)).Connected :=
  have : Nonempty ↥((compFinset G v₀ : Finset V) : Set V) :=
    ⟨⟨v₀, (mem_compFinset_iff_reachable G v₀ v₀).mpr .rfl⟩⟩
  ⟨fun a b => (induce_reachable_iff_of_closed _ (compFinset_closed G v₀) a b).mpr
    (((mem_compFinset_iff_reachable G v₀ a.val).mp a.property).symm.trans
      ((mem_compFinset_iff_reachable G v₀ b.val).mp b.property))⟩

/-- Additive decomposition of vertex, edge, component, face, and Euler genus invariants across an
edge-closed subset `S` and its complement `Sᶜ`. -/
structure ClosedSubsetSplit {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) (S : Finset V)
    (hclosed : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S)) : Prop where
  /-- Vertex cardinality splits additively across `S` and `Sᶜ`. -/
  card_verts :
    Fintype.card V = Fintype.card ↥(S : Set V) + Fintype.card ↥((Sᶜ : Finset V) : Set V)
  /-- Edge cardinality splits additively across `G[S]` and `G[Sᶜ]`. -/
  card_edges :
    G.edgeFinset.card =
      (G.induce (S : Set V)).edgeFinset.card +
        (G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset.card
  /-- Connected-component count splits additively across `G[S]` and `G[Sᶜ]`. -/
  comp_count :
    graphCompCount G =
      graphCompCount (G.induce (S : Set V)) +
        graphCompCount (G.induce ((Sᶜ : Finset V) : Set V))
  /-- Face count splits additively across the restricted rotation systems. -/
  face_count :
    faceCount R =
      faceCount (restrictClosedRot R S hclosed) +
        faceCount (restrictClosedRot R Sᶜ (compl_closed_of_closed hclosed))
  /-- Euler genus splits additively across the restricted rotation systems. -/
  euler_genus :
    eulerGenus R =
      eulerGenus (restrictClosedRot R S hclosed) +
        eulerGenus (restrictClosedRot R Sᶜ (compl_closed_of_closed hclosed))

/-- Splitting a graph and rotation system along an edge-closed finset `S` adds `V, E, c, F, g`
additively. -/
lemma split_closed_subset {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    (S : Finset V) (hclosed : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S)) :
    ClosedSubsetSplit R S hclosed := by
  let G₁ := G.induce (S : Set V)
  let G₂ := G.induce ((Sᶜ : Finset V) : Set V)
  have hclosedC := compl_closed_of_closed hclosed
  let R₁ := restrictClosedRot R S hclosed
  let R₂ := restrictClosedRot R Sᶜ hclosedC
  have hV : Fintype.card V =
      Fintype.card ↥(S : Set V) + Fintype.card ↥((Sᶜ : Finset V) : Set V) := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter] using
      (Finset.card_add_card_compl S).symm
  let eD : G₁.Dart ⊕ G₂.Dart ≃ G.Dart :=
    { toFun := Sum.elim (fun d => ⟨(d.fst.val, d.snd.val), d.adj⟩)
        (fun d => ⟨(d.fst.val, d.snd.val), d.adj⟩)
      invFun := fun d =>
        if hp : d.fst ∈ S then
          .inl ⟨(⟨d.fst, hp⟩, ⟨d.snd, (hclosed _ _ d.adj).mp hp⟩), d.adj⟩
        else
          have hpC : d.fst ∈ Sᶜ := Finset.mem_compl.mpr hp
          .inr ⟨(⟨d.fst, hpC⟩, ⟨d.snd, (hclosedC _ _ d.adj).mp hpC⟩), d.adj⟩
      left_inv := fun s => by
        rcases s with d | d
        · simp
        · simp [Finset.mem_compl.mp d.fst.property]
      right_inv := fun d => by by_cases hp : d.fst ∈ S <;> simp [hp] }
  have hE : G.edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card := by
    have := (Fintype.card_congr eD).symm.trans Fintype.card_sum
    have := (rotationSystem_basic_and_bridge_laws G).2.2.1
    have := (rotationSystem_basic_and_bridge_laws G₁).2.2.1
    have := (rotationSystem_basic_and_bridge_laws G₂).2.2.1
    omega
  have horb : permOrbitCount (faceNext R) =
      permOrbitCount (faceNext R₁) + permOrbitCount (faceNext R₂) := by
    rw [show faceNext R = eD.permCongr (Equiv.Perm.sumCongr (faceNext R₁) (faceNext R₂)) by
        refine Equiv.ext fun d => SimpleGraph.Dart.ext _ _ ?_
        by_cases hp : d.fst ∈ S <;>
          simp only [Equiv.permCongr_apply, eD, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, hp,
            ↓reduceDIte] <;>
          rfl,
      permOrbitCount_permCongr, permOrbitCount_sumCongr]
  have hiso : isoCount G = isoCount G₁ + isoCount G₂ := by
    rw [← isoCount_induce_of_closed G S hclosed, ← isoCount_induce_of_closed G Sᶜ hclosedC]
    simpa only [isoCount, Finset.filter_filter, Finset.mem_compl] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun v : V =>
        ∀ w : V, ¬ G.Adj v w) (p := (· ∈ S))).symm
  have hC : graphCompCount G = graphCompCount G₁ + graphCompCount G₂ := by
    rw [graphCompCount_induce_of_closed G S hclosed,
      graphCompCount_induce_of_closed G Sᶜ hclosedC, ← Finset.card_union_of_disjoint,
      ← Finset.image_union, Finset.union_compl]
    · rfl
    · refine Finset.disjoint_left.mpr fun C h1 h2 => ?_
      rcases Finset.mem_image.mp h1 with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨v, hv, heq⟩
      have hr : G.Reachable v u := (mem_compFinset_iff_reachable G v u).mp
        (heq ▸ (mem_compFinset_iff_reachable G u u).mpr .rfl)
      exact Finset.mem_compl.mp hv ((hr.iff_of_adj fun _ _ hab => hclosed _ _ hab).mpr hu)
  have he0 := (euler_poincare_and_deleteEdge_laws R).2.2.1
  have he1 := (euler_poincare_and_deleteEdge_laws R₁).2.2.1
  have he2 := (euler_poincare_and_deleteEdge_laws R₂).2.2.1
  dsimp only [faceCount, G₁, G₂, R₁, R₂] at horb hiso hE hC he0 he1 he2
  exact ⟨hV, hE, hC, by dsimp only [faceCount]; omega, by omega⟩

/-- Every dart-face boundary orbit of a connected simple graph on at least `3` vertices has length
at least `3`. -/
lemma three_le_face_card_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∀ O ∈ dartFaceSet R, 3 ≤ O.card := by
  intro O hO
  rcases Finset.mem_image.mp hO with ⟨d, -, rfl⟩
  let d₁ := faceNext R d
  let d₂ := faceNext R d₁
  have hd01 : d ≠ d₁ := fun h =>
    G.ne_of_adj d.adj ((congrArg (·.fst) h).trans (faceNext_fst R d))
  have hd12 : d₁ ≠ d₂ := fun h => hd01 ((faceNext R).injective h)
  have hd02 : d ≠ d₂ := fun h => by
    have hd1 : d₁ = d.symm := SimpleGraph.Dart.ext _ _
      (Prod.ext (faceNext_fst R d) ((faceNext_fst R d₁).symm.trans (congrArg (·.fst) h.symm)))
    have hrot_d : R.rot d = d := by
      have h1 : R.rot d.symm.symm = d := hd1 ▸ h.symm
      rwa [SimpleGraph.Dart.symm_symm d] at h1
    have hdeg1 : ∀ e : G.Dart, R.rot e = e → ∀ c, G.Adj e.fst c → c = e.snd :=
      fun e hfix c hac => by
        obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff R.rot e ⟨(e.fst, c), hac⟩).mp
          (R.rot_single_orbit e _ rfl)
        rw [Function.iterate_fixed hfix k] at hk
        exact (congrArg (·.snd) hk).symm
    have hsub : (Finset.univ : Finset V) ⊆ {d.fst, d.snd} := fun x _ => by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        imp_of_adj (hconn d.fst x) (P := fun a => a = d.fst ∨ a = d.snd) (fun _ c hac ha => by
          rcases ha with rfl | rfl
          · exact Or.inr (hdeg1 d hrot_d c hac)
          · exact Or.inl (hdeg1 d.symm hd1 c hac)) (Or.inl rfl)
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  have hsub3 : ({d, d₁, d₂} : Finset G.Dart) ⊆ permOrbitFinset (faceNext R) d := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_permOrbitFinset_self _ _
    · exact (mem_permOrbitFinset_iff _ d d₁).mpr ⟨1, rfl⟩
    · exact (mem_permOrbitFinset_iff _ d d₂).mpr ⟨2, rfl⟩
  have h3 : ({d, d₁, d₂} : Finset G.Dart).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hd01, hd02]), Finset.card_pair hd12]
  exact h3 ▸ Finset.card_le_card hsub3

private lemma four_le_face_card_of_cliqueFree_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (htri : G.CliqueFree 3) :
    ∀ O ∈ dartFaceSet R, 4 ≤ O.card := by
  intro O hO
  have hge3 := three_le_face_card_of_connected R hconn hcard O hO
  rcases Finset.mem_image.mp hO with ⟨d, -, rfl⟩
  let σ := faceNext R
  let p := Function.minimalPeriod σ d
  have hp_pos : 0 < p :=
    Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts d)
  have hsub : permOrbitFinset σ d ⊆ (Finset.range p).image (fun k => σ^[k] d) := fun x hx => by
    obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff σ d x).mp hx
    exact Finset.mem_image.mpr ⟨k % p, Finset.mem_range.mpr (Nat.mod_lt k hp_pos),
      Function.IsPeriodicPt.iterate_mod_apply Function.iterate_minimalPeriod k⟩
  have hp3 : 3 ≤ p := by
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at this
    dsimp only [σ] at this
    omega
  by_contra hlt
  have hp_eq : p = 3 := by
    by_contra hpne
    have hsub4 : (Finset.range 4).image (fun k => σ^[k] d) ⊆ permOrbitFinset σ d := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨k, -, rfl⟩
      exact (mem_permOrbitFinset_iff σ d _).mpr ⟨k, rfl⟩
    have hinj : Set.InjOn (fun k => σ^[k] d) (Finset.range 4 : Set ℕ) :=
      Function.iterate_injOn_Iio_minimalPeriod.mono fun _ hk =>
        lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega)
    have := Finset.card_le_card hsub4
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
    dsimp only [σ] at this
    omega
  have hd3 : σ^[3] d = d := hp_eq ▸ Function.iterate_minimalPeriod
  have hbc : G.Adj d.snd (σ d).snd := faceNext_fst R d ▸ (σ d).adj
  have hca : G.Adj (σ d).snd d.fst := by
    have h1 : (σ (σ d)).fst = (σ d).snd := faceNext_fst R (σ d)
    have h2 : (σ (σ d)).snd = d.fst :=
      (faceNext_fst R (σ (σ d))).symm.trans (congrArg (·.fst) hd3)
    exact h1 ▸ h2 ▸ (σ (σ d)).adj
  exact htri {d.fst, d.snd, (σ d).snd} (SimpleGraph.is3Clique_triple_iff.mpr ⟨d.adj, hca.symm, hbc⟩)

private lemma connected_face_lower_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (k : ℕ) (hge : ∀ O ∈ dartFaceSet R, k ≤ O.card) :
    faceCount R = (dartFaceSet R).card ∧
    k * faceCount R ≤ 2 * G.edgeFinset.card ∧
    Fintype.card V + faceCount R + 2 * eulerGenus R = G.edgeFinset.card + 2 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hiso0 : isoCount G = 0 := isoCount_eq_zero_of_forall_adj G fun v => by
    obtain ⟨w, hwv⟩ := exists_ne v
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact absurd rfl hwv
    | cons hadj _ => exact ⟨_, hadj⟩
  have hbasic := rotationSystem_basic_and_bridge_laws G
  have hcomp1 : graphCompCount G = 1 := hbasic.2.1.mpr hconn
  have hsumF := (hbasic.2.2.2 R).1
  have hF_eq : faceCount R = (dartFaceSet R).card := (hbasic.2.2.2 R).2 hiso0
  have heuler := (euler_poincare_and_deleteEdge_laws R).2.2.1
  have hkF : k * faceCount R ≤ 2 * G.edgeFinset.card := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_comm, hF_eq, hsumF] using Finset.sum_le_sum hge
  exact ⟨hF_eq, hkF, by omega⟩

private lemma connected_genus_edge_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    G.edgeFinset.card + 6 ≤ 3 * Fintype.card V + 6 * eulerGenus R ∧
    (G.edgeFinset.card + 6 = 3 * Fintype.card V + 6 * eulerGenus R ↔
      ∀ O ∈ dartFaceSet R, O.card = 3) := by
  have hge3 := three_le_face_card_of_connected R hconn hcard
  have ⟨hF_eq, h3F, heuler⟩ := connected_face_lower_bound R hconn (by omega) 3 hge3
  have hsumF := ((rotationSystem_basic_and_bridge_laws G).2.2.2 R).1
  have hiff := Finset.sum_eq_sum_iff_of_le hge3
  rw [Finset.sum_const, smul_eq_mul, mul_comm, ← hF_eq, hsumF] at hiff
  refine ⟨by omega, ?_⟩
  simpa only [eq_comm (a := 3)] using Iff.trans (by omega) hiff

private lemma connected_planar_cliqueFree_edge_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) (hconn : G.Connected) (hplan : eulerGenus R = 0)
    (hcard : 3 ≤ Fintype.card V) (htri : G.CliqueFree 3) :
    G.edgeFinset.card + 4 ≤ 2 * Fintype.card V := by
  have ⟨_, h4F, heuler⟩ := connected_face_lower_bound R hconn (by omega) 4
    (four_le_face_card_of_cliqueFree_three R hconn hcard htri)
  omega

private lemma planar_all_card_bounds :
    ∀ c : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj] (R : GraphRotationSystem G),
      graphCompCount G = c → eulerGenus R = 0 → 3 ≤ Fintype.card W →
      (G.edgeFinset.card ≤ 3 * Fintype.card W - 6 ∧
        (G.edgeFinset.card = 3 * Fintype.card W - 6 ↔
          G.Connected ∧ ∀ O ∈ dartFaceSet R, O.card = 3)) ∧
      (G.CliqueFree 3 → G.edgeFinset.card ≤ 2 * Fintype.card W - 4) := by
  intro c
  induction c with
  | zero =>
    intro W _ _ G _ R hc0 _ hV3
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    exact absurd (show 0 < graphCompCount G from Finset.card_pos.mpr
      ⟨compFinset G v₀, Finset.mem_image_of_mem _ (Finset.mem_univ v₀)⟩) (by omega)
  | succ c ih =>
    intro W _ _ G _ R hc hplan hV3
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · have hconn : G.Connected := (rotationSystem_basic_and_bridge_laws G).2.1.mp hc
      have ⟨hbd, hiff⟩ := connected_genus_edge_bound R hconn hV3
      rw [hplan, mul_zero, add_zero] at hbd hiff
      refine ⟨⟨by omega, ⟨fun h => ⟨hconn, hiff.mp (by omega)⟩,
        fun ⟨_, hall⟩ => Nat.eq_sub_of_add_eq (hiff.mpr hall)⟩⟩, fun htri => ?_⟩
      have := connected_planar_cliqueFree_edge_bound R hconn hplan hV3 htri
      omega
    · have hnot_conn : ¬ G.Connected :=
        mt (rotationSystem_basic_and_bridge_laws G).2.1.mpr (by omega)
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
      let S : Finset W := compFinset G v₀
      have hclosed := compFinset_closed G v₀
      let G₁ := G.induce (S : Set W)
      let G₂ := G.induce ((Sᶜ : Finset W) : Set W)
      let R₁ := restrictClosedRot R S hclosed
      let R₂ := restrictClosedRot R Sᶜ (compl_closed_of_closed hclosed)
      have hsp := split_closed_subset R S hclosed
      have hV_eq := hsp.card_verts
      have hE_eq : G.edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card := hsp.card_edges
      have hC_eq : graphCompCount G = graphCompCount G₁ + graphCompCount G₂ := hsp.comp_count
      have hg_eq : eulerGenus R = eulerGenus R₁ + eulerGenus R₂ := hsp.euler_genus
      have hG₁_conn : G₁.Connected := connected_induce_compFinset G v₀
      have hC₁ : graphCompCount G₁ = 1 :=
        (rotationSystem_basic_and_bridge_laws G₁).2.1.mpr hG₁_conn
      have hplan₁ : eulerGenus R₁ = 0 := by omega
      have hV₁_pos : 1 ≤ Fintype.card ↥(S : Set W) := Fintype.card_pos_iff.mpr hG₁_conn.nonempty
      have hV₂_pos : 1 ≤ Fintype.card ↥((Sᶜ : Finset W) : Set W) :=
        Fintype.card_pos_iff.mpr <| not_isEmpty_iff.mp fun _ => by
          have : graphCompCount G₂ = 0 := by simp [graphCompCount]
          omega
      have hpiece : ∀ {U : Type u} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
          [DecidableRel H.Adj] (a : ℕ), 2 ≤ a → 1 ≤ Fintype.card U →
          (3 ≤ Fintype.card U → H.edgeFinset.card + 2 * a ≤ a * Fintype.card U) →
          H.edgeFinset.card + a + (if 2 ≤ Fintype.card U then 1 else 0) ≤ a * Fintype.card U := by
        intro U _ _ H _ a ha h1 h3
        by_cases h3U : 3 ≤ Fintype.card U
        · have := h3 h3U
          split_ifs <;> omega
        · have hch := H.card_edgeFinset_le_card_choose_two
          rcases (by omega : Fintype.card U = 1 ∨ Fintype.card U = 2) with h | h
          · rw [h] at hch ⊢
            have : H.edgeFinset.card ≤ 0 := hch
            split_ifs <;> omega
          · rw [h] at hch ⊢
            have : H.edgeFinset.card ≤ 1 := hch
            split_ifs <;> omega
      have hcomb : ∀ a : ℕ, 2 ≤ a →
          (3 ≤ Fintype.card ↥(S : Set W) →
            G₁.edgeFinset.card + 2 * a ≤ a * Fintype.card ↥(S : Set W)) →
          (3 ≤ Fintype.card ↥((Sᶜ : Finset W) : Set W) →
            G₂.edgeFinset.card + 2 * a ≤ a * Fintype.card ↥((Sᶜ : Finset W) : Set W)) →
          G.edgeFinset.card < a * Fintype.card W - 2 * a := fun a ha h1 h2 => by
        have hp1 := hpiece G₁ a ha hV₁_pos h1
        have hp2 := hpiece G₂ a ha hV₂_pos h2
        rw [hE_eq, hV_eq, Nat.mul_add]
        split_ifs at hp1 hp2 <;> omega
      have hih₂ := ih G₂ R₂ (by omega) (by omega)
      have hstrict3 : G.edgeFinset.card < 3 * Fintype.card W - 6 := hcomb 3 (by decide)
        (fun h3 => by simpa only [hplan₁, mul_zero, add_zero] using
          (connected_genus_edge_bound R₁ hG₁_conn h3).1)
        (fun h3 => Nat.add_le_of_le_sub (by omega) (hih₂ h3).1.1)
      refine ⟨⟨le_of_lt hstrict3, ⟨fun heq => by omega, fun ⟨hc', _⟩ => absurd hc' hnot_conn⟩⟩,
        fun htri => le_of_lt (hcomb 2 (by decide)
          (fun h3 => connected_planar_cliqueFree_edge_bound R₁ hG₁_conn hplan₁ h3
            (htri.comap (SimpleGraph.Embedding.induce _).isContained))
          (fun h3 => Nat.add_le_of_le_sub (by omega)
            ((hih₂ h3).2 (htri.comap (SimpleGraph.Embedding.induce _).isContained))))⟩

/-- Bounded-genus edge inequality (`E ≤ 3 V + 6 g - 6` for `g ≥ 1`), planar sparsity (`E ≤ 3 V - 6`
for `V ≥ 3` with equality iff `G` is a connected planar triangulation), triangle-free / bipartite
planar bound (`E ≤ 2 V - 4` for `V ≥ 3`), and planar minimum-degree `≤ 5` theorem. -/
theorem planar_and_genus_edge_and_degree_bounds (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ R : GraphRotationSystem G, eulerGenus R = 0 → 3 ≤ Fintype.card V →
      G.edgeFinset.card ≤ 3 * Fintype.card V - 6 ∧
      (G.edgeFinset.card = 3 * Fintype.card V - 6 ↔
        G.Connected ∧ ∀ O ∈ dartFaceSet R, O.card = 3)) ∧
    (IsCombPlanar G → 3 ≤ Fintype.card V → G.CliqueFree 3 →
      G.edgeFinset.card ≤ 2 * Fintype.card V - 4) ∧
    (IsCombPlanar G → 1 ≤ Fintype.card V → ∃ v : V, G.degree v ≤ 5) ∧
    (∀ (R : GraphRotationSystem G) (g : ℕ), 1 ≤ g → eulerGenus R ≤ g →
      G.Connected → 3 ≤ Fintype.card V →
      G.edgeFinset.card ≤ 3 * Fintype.card V + 6 * (g - 1)) := by
  refine ⟨fun R hplan hV3 => (planar_all_card_bounds (graphCompCount G) G R rfl hplan hV3).1,
    fun ⟨R, hplan⟩ hV3 htri => (planar_all_card_bounds (graphCompCount G) G R rfl hplan hV3).2 htri,
    fun ⟨R, hplan⟩ hV1 => ?_, fun R g hg1 hgle hconn hV3 => ?_⟩
  · by_cases hV3 : 3 ≤ Fintype.card V
    · have hE := (planar_all_card_bounds (graphCompCount G) G R rfl hplan hV3).1.1
      by_contra hall
      push Not at hall
      have h6 : 6 * Fintype.card V ≤ ∑ v : V, G.degree v := by
        simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] using
          Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Nat.succ_le_of_lt (hall v)
      have hsum := G.sum_degrees_eq_twice_card_edges
      omega
    · obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      have := G.degree_lt_card_verts v₀
      exact ⟨v₀, by omega⟩
  · have ⟨hbd, _⟩ := connected_genus_edge_bound R hconn hV3
    omega

end PlanarAndGenusBounds

/-! ### Subgraph and vertex-deletion genus monotonicity -/

section SubgraphAndVertexDeletion

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Advancing one step in `(deleteEdgeRot R huv).rot` advances by `1` or `2` steps along `R.rot`,
skipping only darts of the deleted edge `{u, v}`. -/
private lemma deleteEdgeRot_rot_step {G H : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) {u v : V} (huv : G.Adj u v) (hnotH : ¬ H.Adj u v)
    (z : (G.deleteEdges {s(u, v)}).Dart) :
    ∃ t : ℕ, 0 < t ∧
      (R.rot^[t] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩).toProd =
        ((deleteEdgeRot R huv).rot z).toProd ∧
      ∀ j : ℕ, 0 < j → j < t →
        ¬ H.Adj (R.rot^[j] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩).fst
          (R.rot^[j] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩).snd := by
  let duv : G.Dart := ⟨(u, v), huv⟩
  let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  have hz_adj := deleteEdge_adj_iff.mp z.adj
  let zg : G.Dart := ⟨z.toProd, hz_adj.1⟩
  have hne_u : zg ≠ duv := fun h => hz_adj.2 (Or.inl ⟨congrArg (·.fst) h, congrArg (·.snd) h⟩)
  have hne_v : zg ≠ dvu := fun h => hz_adj.2 (Or.inr ⟨congrArg (·.fst) h, congrArg (·.snd) h⟩)
  have hne_d : duv ≠ dvu := edgeDartNe huv
  have hrot_dvu : R.rot dvu ≠ duv := fun h =>
    G.ne_of_adj huv ((R.rot_fst dvu).symm.trans (congrArg (·.fst) h)).symm
  have hrot_duv : R.rot duv ≠ dvu := fun h =>
    G.ne_of_adj huv ((R.rot_fst duv).symm.trans (congrArg (·.fst) h))
  have hR'_val : ((deleteEdgeRot R huv).rot z).toProd =
      (splicePerm (spliceRestrict R.rot duv) ⟨dvu, hne_d.symm⟩ ⟨zg, hne_u⟩).val.toProd := rfl
  rw [splicePerm_apply_of_ne (spliceRestrict R.rot duv)
    (mt (congrArg Subtype.val) hne_v)] at hR'_val
  have hsr_zg : (spliceRestrict R.rot duv ⟨zg, hne_u⟩).val =
      if R.rot zg = duv then R.rot duv else R.rot zg := splicePerm_apply_of_ne R.rot hne_u
  by_cases hit_u : R.rot zg = duv
  · rw [ite_eq_left hit_u] at hsr_zg
    rw [ite_eq_right (fun h => hrot_duv (hsr_zg.symm.trans (congrArg Subtype.val h))),
      hsr_zg] at hR'_val
    refine ⟨2, by decide,
      by rw [Function.iterate_succ_apply', Function.iterate_one, hit_u, hR'_val],
      fun j h1 h2 => ?_⟩
    obtain rfl : j = 1 := by omega
    change ¬ H.Adj (R.rot^[1] zg).fst (R.rot^[1] zg).snd
    simpa only [Function.iterate_one, hit_u] using hnotH
  · rw [ite_eq_right hit_u] at hsr_zg
    by_cases hit_v : R.rot zg = dvu
    · rw [ite_eq_left (Subtype.ext (hsr_zg.trans hit_v))] at hR'_val
      have hρ₁ : (spliceRestrict R.rot duv ⟨dvu, hne_d.symm⟩).val = R.rot dvu := by
        change splicePerm R.rot duv dvu = R.rot dvu
        rw [splicePerm_apply_of_ne R.rot hne_d.symm, ite_eq_right hrot_dvu]
      rw [hρ₁] at hR'_val
      refine ⟨2, by decide,
        by rw [Function.iterate_succ_apply', Function.iterate_one, hit_v, hR'_val],
        fun j h1 h2 => ?_⟩
      obtain rfl : j = 1 := by omega
      change ¬ H.Adj (R.rot^[1] zg).fst (R.rot^[1] zg).snd
      simpa only [Function.iterate_one, hit_v] using fun h => hnotH h.symm
    · rw [ite_eq_right (fun h => hit_v (hsr_zg.symm.trans (congrArg Subtype.val h))),
        hsr_zg] at hR'_val
      exact ⟨1, Nat.zero_lt_one, by rw [Function.iterate_one, hR'_val], fun j h1 h2 => by omega⟩

/-- Every spanning subgraph `H ≤ G` inherits a rotation system of Euler genus at most `eulerGenus R`
whose vertex rotations follow the first-hit cyclic order of `R.rot` on darts of `H`. -/
lemma exists_rot_of_le {G H : SimpleGraph V} [instG : DecidableRel G.Adj]
    [instH : DecidableRel H.Adj] (R : GraphRotationSystem G) (hle : H ≤ G) :
    ∃ R_H : GraphRotationSystem H,
      eulerGenus R_H ≤ eulerGenus R ∧
      ∀ d : H.Dart,
        ∃ m : ℕ, 0 < m ∧
          (R.rot^[m] ⟨d.toProd, hle d.adj⟩).toProd = (R_H.rot d).toProd ∧
          ∀ j : ℕ, 0 < j → j < m →
            ¬ H.Adj (R.rot^[j] ⟨d.toProd, hle d.adj⟩).fst
              (R.rot^[j] ⟨d.toProd, hle d.adj⟩).snd := by
  generalize hk : G.edgeFinset.card - H.edgeFinset.card = k
  induction k generalizing G H instG instH with
  | zero =>
    have hE_le := Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)
    have hHG : H = G := SimpleGraph.edgeFinset_inj.mp
      (Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hle) (by omega))
    subst hHG
    obtain rfl := Subsingleton.elim instH instG
    exact ⟨R, le_rfl, fun d => ⟨1, Nat.zero_lt_one, rfl, fun j _ _ => by omega⟩⟩
  | succ k ih =>
    have hex_edge : ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v := by
      by_contra hnone
      push Not at hnone
      have := Finset.card_le_card (SimpleGraph.edgeFinset_mono (G₁ := G) (G₂ := H) hnone)
      omega
    obtain ⟨u, v, huv, hnotH⟩ := hex_edge
    let G' := G.deleteEdges {s(u, v)}
    let R' := deleteEdgeRot R huv
    have hle' : H ≤ G' := fun x y hxy => deleteEdge_adj_iff.mpr ⟨hle hxy, by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnotH hxy
      · exact hnotH hxy.symm⟩
    have hedge' := graphEdgeCount_delEdgeGraph huv
    have hg_le' := ((euler_poincare_and_deleteEdge_laws R).2.2.2.1 huv).2.1
    obtain ⟨R_H, hg_H, hord'⟩ := ih R' hle' (by omega)
    refine ⟨R_H, hg_H.trans hg_le', fun d => ?_⟩
    obtain ⟨m', hm'_pos, hm'_eq, hm'_min⟩ := hord' d
    have hlift : ∀ n : ℕ, ∀ z : G'.Dart,
        (∀ r, 0 < r → r ≤ n → ¬ H.Adj (R'.rot^[r] z).fst (R'.rot^[r] z).snd) →
        ∃ t : ℕ, 0 < t ∧
          (R.rot^[t] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).1⟩).toProd =
            (R'.rot^[n + 1] z).toProd ∧
          ∀ j, 0 < j → j < t →
            ¬ H.Adj (R.rot^[j] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).1⟩).fst
              (R.rot^[j] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).1⟩).snd := by
      intro n
      induction n with
      | zero => exact fun z _ => deleteEdgeRot_rot_step R huv hnotH z
      | succ r ihr =>
        intro z hmid
        obtain ⟨t₁, ht₁_pos, ht₁_eq, ht₁_min⟩ := deleteEdgeRot_rot_step R huv hnotH z
        obtain ⟨t₂, ht₂_pos, ht₂_eq, ht₂_min⟩ := ihr (R'.rot z) fun s hs1 hsr => by
          rw [← Function.iterate_succ_apply]
          exact hmid (s + 1) (by omega) (by omega)
        have heq_dart : R.rot^[t₁] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).1⟩ =
            ⟨(R'.rot z).toProd, (deleteEdge_adj_iff.mp (R'.rot z).adj).1⟩ :=
          SimpleGraph.Dart.ext _ _ ht₁_eq
        refine ⟨t₂ + t₁, by omega, by
          rw [Function.iterate_add_apply, heq_dart, ht₂_eq, ← Function.iterate_succ_apply],
          fun j hj1 hjlt => ?_⟩
        rcases lt_trichotomy j t₁ with hlt | rfl | hgt
        · exact ht₁_min j hj1 hlt
        · rw [heq_dart]
          simpa only [Function.iterate_one] using hmid 1 Nat.zero_lt_one (by omega)
        · rw [← Nat.sub_add_cancel hgt.le, Function.iterate_add_apply, heq_dart]
          exact ht₂_min (j - t₁) (by omega) (by omega)
    obtain ⟨t, ht_pos, ht_eq, ht_min⟩ :=
      hlift (m' - 1) ⟨d.toProd, hle' d.adj⟩ fun r hr1 hrm => hm'_min r hr1 (by omega)
    rw [Nat.sub_add_cancel hm'_pos] at ht_eq
    exact ⟨t, ht_pos, ht_eq.trans hm'_eq, ht_min⟩

/-- Deleting a vertex `v` from `(G, R)` yields a rotation system on `G.induce {x : V | x ≠ v}`
of Euler genus at most `eulerGenus R`. -/
lemma exists_rot_delete_vertex {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) (v : V) :
    ∃ R_v : GraphRotationSystem (G.induce ((Finset.univ.erase v : Finset V) : Set V)),
      eulerGenus R_v ≤ eulerGenus R := by
  let G_iso : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ x ≠ v ∧ y ≠ v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have : DecidableRel G_iso.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  obtain ⟨R_iso, hg_iso, -⟩ := exists_rot_of_le R (show G_iso ≤ G from fun _ _ h => h.1)
  let S : Finset V := Finset.univ.erase v
  have hclosed : ∀ x y : V, G_iso.Adj x y → (x ∈ S ↔ y ∈ S) := fun x y h => by
    simp [S, h.2.1, h.2.2]
  have hsp := (split_closed_subset R_iso S hclosed).euler_genus
  have hG_eq : G_iso.induce (S : Set V) = G.induce (S : Set V) := by
    ext x y
    simp [G_iso, S, (Finset.mem_erase.mp x.property).1, (Finset.mem_erase.mp y.property).1]
  have hcast : ∀ (H₁ H₂ : SimpleGraph ↥(S : Set V)) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj],
      H₁ = H₂ → ∀ R₁ : GraphRotationSystem H₁,
      ∃ R₂ : GraphRotationSystem H₂, eulerGenus R₂ = eulerGenus R₁ := by
    intro H₁ H₂ i₁ i₂ heq R₁
    subst heq
    obtain rfl := Subsingleton.elim i₁ i₂
    exact ⟨R₁, rfl⟩
  obtain ⟨R_out, hge⟩ := hcast _ _ hG_eq (restrictClosedRot R_iso S hclosed)
  exact ⟨R_out, by omega⟩

end SubgraphAndVertexDeletion

end Cslib.Combinatorics.PlanarAndRotationSystems
