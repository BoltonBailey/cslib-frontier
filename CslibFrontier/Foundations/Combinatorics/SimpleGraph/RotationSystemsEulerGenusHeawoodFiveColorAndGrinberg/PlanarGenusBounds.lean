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
import Mathlib.Tactic.Lemma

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
  simp only [Finset.mem_compl]
  exact not_congr (hclosed u v h)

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

private lemma compFinset_induce_of_closed (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (hT : ∀ u v : V, G.Adj u v → (u ∈ T ↔ v ∈ T)) (u : ↥(T : Set V)) :
    (compFinset (G.induce (T : Set V)) u).image Subtype.val = compFinset G u.val := by
  have hreach_T : ∀ {a b : V}, G.Reachable a b → (a ∈ T ↔ b ∈ T) :=
    fun h => h.iff_of_adj fun _ _ hab => hT _ _ hab
  ext v
  rw [Finset.mem_image, mem_compFinset_iff_reachable]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (induce_reachable_iff_of_closed T hT u w).mp ((mem_compFinset_iff_reachable _ u w).mp hw)
  · intro h
    have hv : v ∈ (T : Set V) := (hreach_T h).mp u.property
    exact ⟨⟨v, hv⟩, (mem_compFinset_iff_reachable _ u ⟨v, hv⟩).mpr
      ((induce_reachable_iff_of_closed T hT u ⟨v, hv⟩).mpr h), rfl⟩

lemma compFinset_closed (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    ∀ u v : V, G.Adj u v → (u ∈ compFinset G v₀ ↔ v ∈ compFinset G v₀) := fun u v huv => by
  simp only [mem_compFinset_iff_reachable]
  exact ⟨fun h => h.trans huv.reachable, fun h => h.trans huv.symm.reachable⟩

lemma connected_induce_compFinset (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    (G.induce ((compFinset G v₀ : Finset V) : Set V)).Connected := by
  have hv₀ : v₀ ∈ ((compFinset G v₀ : Finset V) : Set V) :=
    (mem_compFinset_iff_reachable G v₀ v₀).mpr (SimpleGraph.Reachable.refl _)
  have : Nonempty ↥((compFinset G v₀ : Finset V) : Set V) := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨fun a b => (induce_reachable_iff_of_closed (compFinset G v₀)
    (compFinset_closed G v₀) a b).mpr ?_⟩
  have ha : G.Reachable v₀ a.val := (mem_compFinset_iff_reachable G v₀ a.val).mp a.property
  have hb : G.Reachable v₀ b.val := (mem_compFinset_iff_reachable G v₀ b.val).mp b.property
  exact ha.symm.trans hb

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
  -- Vertex and dart partitions across `S` and `Sᶜ`.
  have hV : Fintype.card V =
      Fintype.card ↥(S : Set V) + Fintype.card ↥((Sᶜ : Finset V) : Set V) := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (Finset.card_add_card_compl S).symm
  let eD : G₁.Dart ⊕ G₂.Dart ≃ G.Dart :=
    { toFun := fun s => match s with
        | Sum.inl d => ⟨(d.fst.val, d.snd.val), d.adj⟩
        | Sum.inr d => ⟨(d.fst.val, d.snd.val), d.adj⟩
      invFun := fun d =>
        if hp : d.fst ∈ S then
          Sum.inl ⟨(⟨d.fst, hp⟩, ⟨d.snd, (hclosed _ _ d.adj).mp hp⟩), d.adj⟩
        else
          have hpC : d.fst ∈ Sᶜ := Finset.mem_compl.mpr hp
          Sum.inr ⟨(⟨d.fst, hpC⟩, ⟨d.snd, (hclosedC _ _ d.adj).mp hpC⟩), d.adj⟩
      left_inv := fun s => by
        rcases s with d | d
        · have hp : d.fst.val ∈ S := d.fst.property
          simp only [dite_eq_left hp]
        · have hp : d.fst.val ∉ S := Finset.mem_compl.mp d.fst.property
          simp only [dite_eq_right hp]
      right_inv := fun d => by
        by_cases hp : d.fst ∈ S <;> simp [hp] }
  have hcardD : Fintype.card G.Dart = Fintype.card G₁.Dart + Fintype.card G₂.Dart := by
    rw [← Fintype.card_congr eD, Fintype.card_sum]
  have hE : G.edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card := by
    have h0 := (rotationSystem_basic_and_bridge_laws G).right.right.left
    have h1 := (rotationSystem_basic_and_bridge_laws G₁).right.right.left
    have h2 := (rotationSystem_basic_and_bridge_laws G₂).right.right.left
    omega
  -- Face-orbit and isolated-vertex additivity.
  have hface_conj :
      faceNext R = eD.permCongr (Equiv.Perm.sumCongr (faceNext R₁) (faceNext R₂)) := by
    refine Equiv.ext fun d => SimpleGraph.Dart.ext _ _ ?_
    by_cases hp : d.fst ∈ S
    · change (R.rot d.symm).toProd =
        (eD (Equiv.Perm.sumCongr (faceNext R₁) (faceNext R₂) (eD.symm d))).toProd
      simp only [eD, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, dite_eq_left hp]
      rfl
    · change (R.rot d.symm).toProd =
        (eD (Equiv.Perm.sumCongr (faceNext R₁) (faceNext R₂) (eD.symm d))).toProd
      simp only [eD, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, dite_eq_right hp]
      rfl
  have horb : permOrbitCount (faceNext R) =
      permOrbitCount (faceNext R₁) + permOrbitCount (faceNext R₂) := by
    rw [hface_conj, permOrbitCount_permCongr, permOrbitCount_sumCongr]
  have hiso : isoCount G = isoCount G₁ + isoCount G₂ := by
    have hsplit_f : (Finset.univ.filter fun v : V => ∀ w : V, ¬ G.Adj v w) =
        (Finset.univ.filter fun v : V => (∀ w : V, ¬ G.Adj v w) ∧ v ∈ S) ∪
        (Finset.univ.filter fun v : V => (∀ w : V, ¬ G.Adj v w) ∧ v ∈ Sᶜ) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_compl]
      tauto
    have hdisj_f : Disjoint
        (Finset.univ.filter fun v : V => (∀ w : V, ¬ G.Adj v w) ∧ v ∈ S)
        (Finset.univ.filter fun v : V => (∀ w : V, ¬ G.Adj v w) ∧ v ∈ Sᶜ) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact Finset.mem_compl.mp (Finset.mem_filter.mp h2).right.right
        (Finset.mem_filter.mp h1).right.right
    change (Finset.univ.filter fun v : V => ∀ w : V, ¬ G.Adj v w).card = isoCount G₁ + isoCount G₂
    rw [hsplit_f, Finset.card_union_of_disjoint hdisj_f,
      isoCount_induce_of_closed G S hclosed, isoCount_induce_of_closed G Sᶜ hclosedC]
  have hF : faceCount R = faceCount R₁ + faceCount R₂ := by
    change permOrbitCount (faceNext R) + isoCount G =
      (permOrbitCount (faceNext R₁) + isoCount G₁) + (permOrbitCount (faceNext R₂) + isoCount G₂)
    omega
  -- Connected-component additivity and final genus equation via Euler–Poincaré.
  have hreach_S : ∀ {u v : V}, G.Reachable u v → (u ∈ S ↔ v ∈ S) :=
    fun h => h.iff_of_adj fun _ _ hab => hclosed _ _ hab
  have hC : graphCompCount G = graphCompCount G₁ + graphCompCount G₂ := by
    unfold graphCompCount
    let S₁ := ((Finset.univ : Finset ↥(S : Set V)).image (compFinset G₁)).image
      (Finset.image Subtype.val)
    let S₂ := ((Finset.univ : Finset ↥((Sᶜ : Finset V) : Set V)).image (compFinset G₂)).image
      (Finset.image Subtype.val)
    have hcomp1 := compFinset_induce_of_closed G S hclosed
    have hcomp2 := compFinset_induce_of_closed G Sᶜ hclosedC
    have hunion : (Finset.univ : Finset V).image (compFinset G) = S₁ ∪ S₂ := by
      ext C
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂]
      constructor
      · rintro ⟨u, rfl⟩
        by_cases hp : u ∈ S
        · left
          exact ⟨compFinset G₁ ⟨u, hp⟩, ⟨⟨u, hp⟩, rfl⟩, hcomp1 ⟨u, hp⟩⟩
        · have hpC : u ∈ Sᶜ := Finset.mem_compl.mpr hp
          right
          exact ⟨compFinset G₂ ⟨u, hpC⟩, ⟨⟨u, hpC⟩, rfl⟩, hcomp2 ⟨u, hpC⟩⟩
      · rintro (⟨C₀, ⟨u, rfl⟩, rfl⟩ | ⟨C₀, ⟨u, rfl⟩, rfl⟩)
        · exact ⟨u.val, (hcomp1 u).symm⟩
        · exact ⟨u.val, (hcomp2 u).symm⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro C hC1 hC2
      rcases Finset.mem_image.mp hC1 with ⟨C₁, hC₁, rfl⟩
      rcases Finset.mem_image.mp hC₁ with ⟨u, -, rfl⟩
      rcases Finset.mem_image.mp hC2 with ⟨C₂, hC₂, heq⟩
      rcases Finset.mem_image.mp hC₂ with ⟨v, -, rfl⟩
      rw [hcomp1 u, hcomp2 v] at heq
      have hu_in : u.val ∈ compFinset G v.val :=
        heq.symm ▸ (mem_compFinset_iff_reachable G u.val u.val).mpr (SimpleGraph.Reachable.refl _)
      exact Finset.mem_compl.mp v.property
        ((hreach_S ((mem_compFinset_iff_reachable G v.val u.val).mp hu_in)).mpr u.property)
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Finset.image_injective Subtype.val_injective),
      Finset.card_image_of_injective _ (Finset.image_injective Subtype.val_injective)]
  have he0 := (euler_poincare_and_deleteEdge_laws R).right.right.left
  have he1 : Fintype.card ↥(S : Set V) + faceCount R₁ + 2 * eulerGenus R₁ =
      G₁.edgeFinset.card + 2 * graphCompCount G₁ :=
    (euler_poincare_and_deleteEdge_laws R₁).right.right.left
  have he2 : Fintype.card ↥((Sᶜ : Finset V) : Set V) + faceCount R₂ + 2 * eulerGenus R₂ =
      G₂.edgeFinset.card + 2 * graphCompCount G₂ :=
    (euler_poincare_and_deleteEdge_laws R₂).right.right.left
  refine ⟨hV, hE, hC, hF, ?_⟩
  change eulerGenus R = eulerGenus R₁ + eulerGenus R₂
  omega

/-- Every dart-face boundary orbit of a connected simple graph on at least `3` vertices has length
at least `3`. -/
lemma three_le_face_card_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∀ O ∈ dartFaceSet R, 3 ≤ O.card := by
  intro O hO
  rcases Finset.mem_image.mp hO with ⟨d, -, rfl⟩
  let d₁ := faceNext R d
  let d₂ := faceNext R d₁
  have hd_ne_d1 : d ≠ d₁ := fun h =>
    G.ne_of_adj d.adj ((congrArg (fun x : G.Dart => x.fst) h).trans (faceNext_fst R d))
  have hd_mem : d ∈ permOrbitFinset (faceNext R) d := mem_permOrbitFinset_self _ _
  have hd1_mem : d₁ ∈ permOrbitFinset (faceNext R) d :=
    (mem_permOrbitFinset_iff (faceNext R) d d₁).mpr ⟨1, rfl⟩
  have hd2_mem : d₂ ∈ permOrbitFinset (faceNext R) d :=
    (mem_permOrbitFinset_iff (faceNext R) d d₂).mpr ⟨2, rfl⟩
  have hd1_ne_d2 : d₁ ≠ d₂ := fun h => hd_ne_d1 ((faceNext R).injective h)
  -- A face of length `2` would force both endpoints of `d` to have degree `1`, bounding `V ≤ 2`.
  have hd_ne_d2 : d ≠ d₂ := by
    intro h
    have hfst1 : d₁.fst = d.snd := faceNext_fst R d
    have hfst2 : d₂.fst = d₁.snd := faceNext_fst R d₁
    have hsnd1 : d₁.snd = d.fst := by rw [← hfst2, ← h]
    have hd1_eq_rev : d₁ = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext hfst1 hsnd1)
    have hrot_rev : R.rot d.symm = d.symm := hd1_eq_rev
    have hrot_d : R.rot d = d := by
      have h1 : faceNext R d.symm = d := by
        rw [← hd1_eq_rev]
        exact h.symm
      change R.rot d.symm.symm = d at h1
      rwa [SimpleGraph.Dart.symm_symm d] at h1
    have hdeg1 : ∀ (e : G.Dart), R.rot e = e → ∀ c : V, G.Adj e.fst c → c = e.snd := by
      intro e hfix c hac
      obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff R.rot e ⟨(e.fst, c), hac⟩).mp
        (R.rot_single_orbit e ⟨(e.fst, c), hac⟩ rfl)
      rw [Function.iterate_fixed hfix k] at hk
      exact (congrArg (fun z : G.Dart => z.snd) hk).symm
    have hsub : ∀ x : V, x = d.fst ∨ x = d.snd := fun x =>
      imp_of_adj (hconn d.fst x) (P := fun a => a = d.fst ∨ a = d.snd)
        (fun _ c hac ha => by
          rcases ha with rfl | rfl
          · exact Or.inr (hdeg1 d hrot_d c hac)
          · exact Or.inl (hdeg1 d.symm hrot_rev c hac))
        (Or.inl rfl)
    have hle2 : Fintype.card V ≤ 2 := by
      have hsub_u : (Finset.univ : Finset V) ⊆ {d.fst, d.snd} := by
        intro x _
        rcases hsub x with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.card_le_card hsub_u).trans Finset.card_le_two
    omega
  have hsub3 : ({d, d₁, d₂} : Finset G.Dart) ⊆ permOrbitFinset (faceNext R) d := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hd_mem
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hd1_mem
      · rw [Finset.mem_singleton.mp hx]
        exact hd2_mem
  have hcard3 : ({d, d₁, d₂} : Finset G.Dart).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hd_ne_d1, hd_ne_d2]), Finset.card_pair hd1_ne_d2]
  exact hcard3 ▸ Finset.card_le_card hsub3

private lemma four_le_face_card_of_cliqueFree_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (htri : G.CliqueFree 3) :
    ∀ O ∈ dartFaceSet R, 4 ≤ O.card := by
  intro O hO
  have hge3 : 3 ≤ O.card := three_le_face_card_of_connected R hconn hcard O hO
  rcases Finset.mem_image.mp hO with ⟨d, -, rfl⟩
  by_contra hlt
  have hcard3 : (permOrbitFinset (faceNext R) d).card = 3 := by omega
  let d₁ := faceNext R d
  let d₂ := faceNext R d₁
  let d₃ := faceNext R d₂
  have hfst1 : d₁.fst = d.snd := faceNext_fst R d
  have hfst2 : d₂.fst = d₁.snd := faceNext_fst R d₁
  have hfst3 : d₃.fst = d₂.snd := faceNext_fst R d₂
  have hd_ne_d1 : d ≠ d₁ := fun h =>
    G.ne_of_adj d.adj ((congrArg (fun x : G.Dart => x.fst) h).trans hfst1)
  have hd1_ne_d2 : d₁ ≠ d₂ := fun h => hd_ne_d1 ((faceNext R).injective h)
  have hd_ne_d2 : d ≠ d₂ := by
    intro h
    have hsub2 : permOrbitFinset (faceNext R) d ⊆ {d, d₁} := by
      intro x hx
      obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff (faceNext R) d x).mp hx
      have hev : ∀ n : ℕ, (faceNext R)^[n] d = if n % 2 = 0 then d else d₁ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          by_cases h2 : n % 2 = 0
          · have h2' : (n + 1) % 2 ≠ 0 := by omega
            simp [h2, h2', d₁]
          · have h2' : (n + 1) % 2 = 0 := by omega
            simp [h2, h2', ← h, d₂]
      rw [hev k]
      split_ifs
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have := (Finset.card_le_card hsub2).trans Finset.card_le_two
    omega
  -- A face of length `3` closes after `3` steps and exhibits a triangle `{a, b, c}`.
  have hset_eq : ({d, d₁, d₂} : Finset G.Dart) = permOrbitFinset (faceNext R) d := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact mem_permOrbitFinset_self _ _
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (mem_permOrbitFinset_iff (faceNext R) d d₁).mpr ⟨1, rfl⟩
        · rw [Finset.mem_singleton.mp hx]
          exact (mem_permOrbitFinset_iff (faceNext R) d d₂).mpr ⟨2, rfl⟩
    · rw [Finset.card_insert_of_notMem (by simp [hd_ne_d1, hd_ne_d2]), Finset.card_pair hd1_ne_d2,
        hcard3]
  have hd3_in : d₃ ∈ ({d, d₁, d₂} : Finset G.Dart) :=
    hset_eq.symm ▸ (mem_permOrbitFinset_iff (faceNext R) d d₃).mpr ⟨3, rfl⟩
  have hd3_eq_d : d₃ = d := by
    rcases Finset.mem_insert.mp hd3_in with h | hd3_in
    · exact h
    · rcases Finset.mem_insert.mp hd3_in with h | hd3_in
      · exact absurd ((faceNext R).injective h) hd_ne_d2.symm
      · exact absurd ((faceNext R).injective ((faceNext R).injective
          (Finset.mem_singleton.mp hd3_in))) hd_ne_d1.symm
  let a := d.fst
  let b := d.snd
  let c := d₁.snd
  have hab : G.Adj a b := d.adj
  have hbc : G.Adj b c := by
    have h := d₁.adj
    rwa [hfst1] at h
  have hca : G.Adj c a := by
    have h2fst : d₂.fst = c := hfst2
    have h2snd : d₂.snd = a := by rw [← hfst3, hd3_eq_d]
    have h := d₂.adj
    rwa [h2fst, h2snd] at h
  have hclique : G.IsNClique 3 ({a, b, c} : Finset V) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hca.symm
      · exact hab.symm
      · exact absurd rfl hxy
      · exact hbc
      · exact hca
      · exact hbc.symm
      · exact absurd rfl hxy
    · rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hab, (G.ne_of_adj hca).symm]),
        Finset.card_pair (G.ne_of_adj hbc)]
  exact htri {a, b, c} hclique

private lemma connected_face_lower_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (k : ℕ) (hge : ∀ O ∈ dartFaceSet R, k ≤ O.card) :
    faceCount R = (dartFaceSet R).card ∧
    k * faceCount R ≤ 2 * G.edgeFinset.card ∧
    Fintype.card V + faceCount R + 2 * eulerGenus R = G.edgeFinset.card + 2 := by
  have hiso0 : isoCount G = 0 := isoCount_eq_zero_of_forall_adj G fun v => by
    have hne : ∃ w : V, w ≠ v := by
      by_contra hall
      push Not at hall
      have := Finset.card_le_card (show (Finset.univ : Finset V) ⊆ {v} from
        fun x _ => Finset.mem_singleton.mpr (hall x))
      rw [Finset.card_univ, Finset.card_singleton] at this
      omega
    obtain ⟨w, hwv⟩ := hne
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact absurd rfl hwv
    | cons hadj _ => exact ⟨_, hadj⟩
  have hbasic := rotationSystem_basic_and_bridge_laws G
  have hcomp1 : graphCompCount G = 1 := hbasic.right.left.mpr hconn
  have hsumF : ∑ O ∈ dartFaceSet R, O.card = 2 * G.edgeFinset.card :=
    (hbasic.right.right.right R).left
  have hF_eq : faceCount R = (dartFaceSet R).card :=
    (hbasic.right.right.right R).right hiso0
  have heuler := (euler_poincare_and_deleteEdge_laws R).right.right.left
  have hkF : k * faceCount R ≤ 2 * G.edgeFinset.card := by
    rw [hF_eq, ← hsumF]
    calc
      k * (dartFaceSet R).card = ∑ _O ∈ dartFaceSet R, k := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ O ∈ dartFaceSet R, O.card := Finset.sum_le_sum hge
  exact ⟨hF_eq, hkF, by omega⟩

private lemma connected_genus_edge_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    G.edgeFinset.card + 6 ≤ 3 * Fintype.card V + 6 * eulerGenus R ∧
    (G.edgeFinset.card + 6 = 3 * Fintype.card V + 6 * eulerGenus R ↔
      ∀ O ∈ dartFaceSet R, O.card = 3) := by
  have hge3 : ∀ O ∈ dartFaceSet R, 3 ≤ O.card := three_le_face_card_of_connected R hconn hcard
  have ⟨hF_eq, h3F, heuler⟩ := connected_face_lower_bound R hconn (by omega) 3 hge3
  have hsumF : ∑ O ∈ dartFaceSet R, O.card = 2 * G.edgeFinset.card :=
    ((rotationSystem_basic_and_bridge_laws G).right.right.right R).left
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq O hO
    have hsum_eq : ∑ O' ∈ dartFaceSet R, 3 = ∑ O' ∈ dartFaceSet R, O'.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm, ← hF_eq, hsumF]
      omega
    by_contra hne3
    have hgt3 : 3 < O.card := lt_of_le_of_ne (hge3 O hO) (Ne.symm hne3)
    have hlt := Finset.sum_lt_sum hge3 ⟨O, hO, hgt3⟩
    omega
  · intro hall
    have h3F_eq : 3 * faceCount R = 2 * G.edgeFinset.card := by
      rw [hF_eq, ← hsumF]
      calc
        3 * (dartFaceSet R).card = ∑ _O ∈ dartFaceSet R, 3 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ O ∈ dartFaceSet R, O.card := Finset.sum_congr rfl fun O hO => (hall O hO).symm
    omega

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
      graphCompCount G = c → eulerGenus R = 0 →
      (Fintype.card W ≤ 1 → G.edgeFinset.card = 0) ∧
      (Fintype.card W = 2 → G.edgeFinset.card ≤ 1) ∧
      (3 ≤ Fintype.card W →
        G.edgeFinset.card ≤ 3 * Fintype.card W - 6 ∧
        (G.edgeFinset.card = 3 * Fintype.card W - 6 ↔
          G.Connected ∧ ∀ O ∈ dartFaceSet R, O.card = 3)) ∧
      (3 ≤ Fintype.card W → G.CliqueFree 3 → G.edgeFinset.card ≤ 2 * Fintype.card W - 4) := by
  intro c
  induction c with
  | zero =>
    intro W _ _ G _ R hc0 _
    have hV0 : Fintype.card W = 0 := by
      by_contra hne
      have hpos : 0 < Fintype.card W := Nat.pos_of_ne_zero hne
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
      have h1 : 1 ≤ graphCompCount G :=
        Finset.card_pos.mpr ⟨compFinset G v₀, Finset.mem_image.mpr ⟨v₀, Finset.mem_univ _, rfl⟩⟩
      omega
    have hE0 : G.edgeFinset.card = 0 := by
      have := G.card_edgeFinset_le_card_choose_two
      rw [hV0] at this
      exact Nat.eq_zero_of_le_zero this
    exact ⟨fun _ => hE0, fun h => by omega, fun h => by omega, fun h _ => by omega⟩
  | succ c ih =>
    intro W _ _ G _ R hc hplan
    have hle1 : Fintype.card W ≤ 1 → G.edgeFinset.card = 0 := fun hV1 => by
      have hch := G.card_edgeFinset_le_card_choose_two
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hV1 with h0 | h1
      · rw [h0] at hch
        exact Nat.eq_zero_of_le_zero hch
      · rw [h1] at hch
        exact Nat.eq_zero_of_le_zero hch
    have hle2 : Fintype.card W = 2 → G.edgeFinset.card ≤ 1 := fun hV2 => by
      have hch := G.card_edgeFinset_le_card_choose_two
      rw [hV2] at hch
      exact hch
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · -- Single connected component (`c = 0`): apply connected Euler bounds directly.
      have hconn : G.Connected := (rotationSystem_basic_and_bridge_laws G).right.left.mp hc
      refine ⟨hle1, hle2, fun hV3 => ?_, fun hV3 htri => ?_⟩
      · have ⟨hbd, hiff⟩ := connected_genus_edge_bound R hconn hV3
        rw [hplan, mul_zero, add_zero] at hbd hiff
        refine ⟨by omega, ?_⟩
        constructor
        · intro heq
          exact ⟨hconn, hiff.mp (by omega)⟩
        · rintro ⟨-, hall⟩
          have := hiff.mpr hall
          omega
      · have hbd := connected_planar_cliqueFree_edge_bound R hconn hplan hV3 htri
        omega
    · -- Multiple components (`c ≥ 1`): peel off one connected component `S` and combine strictly.
      have hnot_conn : ¬ G.Connected := fun h => by
        have := (rotationSystem_basic_and_bridge_laws G).right.left.mpr h
        omega
      have hVpos : 0 < Fintype.card W := by
        by_contra h0
        have hV0 : Fintype.card W = 0 := by omega
        have hE : IsEmpty W := Fintype.card_eq_zero_iff.mp hV0
        have hc0 : graphCompCount G = 0 := by simp [graphCompCount]
        omega
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hVpos
      let S : Finset W := compFinset G v₀
      have hclosed := compFinset_closed G v₀
      have hsp := split_closed_subset R S hclosed
      let G₁ := G.induce (S : Set W)
      let G₂ := G.induce ((Sᶜ : Finset W) : Set W)
      let R₁ := restrictClosedRot R S hclosed
      let R₂ := restrictClosedRot R Sᶜ (compl_closed_of_closed hclosed)
      have hV_eq := hsp.card_verts
      have hE_eq := hsp.card_edges
      have hC_eq := hsp.comp_count
      have hg_eq := hsp.euler_genus
      have hG₁_conn : G₁.Connected := connected_induce_compFinset G v₀
      have hC₁ : graphCompCount G₁ = 1 :=
        (rotationSystem_basic_and_bridge_laws G₁).right.left.mpr hG₁_conn
      have hC₂ : graphCompCount G₂ = c := by
        dsimp only [G₁, G₂] at hC_eq hC₁ ⊢
        omega
      have hplan₁ : eulerGenus R₁ = 0 := by
        dsimp only [R₁, R₂] at hg_eq ⊢
        omega
      have hplan₂ : eulerGenus R₂ = 0 := by
        dsimp only [R₁, R₂] at hg_eq ⊢
        omega
      have hV₁_pos : 1 ≤ Fintype.card ↥(S : Set W) :=
        Fintype.card_pos_iff.mpr hG₁_conn.nonempty
      have hV₂_pos : 1 ≤ Fintype.card ↥((Sᶜ : Finset W) : Set W) := by
        by_contra h0
        have hV20 : Fintype.card ↥((Sᶜ : Finset W) : Set W) = 0 := by omega
        have hE2 : IsEmpty ↥((Sᶜ : Finset W) : Set W) := Fintype.card_eq_zero_iff.mp hV20
        have hc20 : graphCompCount G₂ = 0 := by simp [graphCompCount]
        omega
      have hih₂ := ih G₂ R₂ hC₂ hplan₂
      have hE₁_1 : Fintype.card ↥(S : Set W) ≤ 1 → G₁.edgeFinset.card = 0 := fun h1 => by
        have hch := G₁.card_edgeFinset_le_card_choose_two
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h
        · rw [h] at hch
          exact Nat.eq_zero_of_le_zero hch
        · rw [h] at hch
          exact Nat.eq_zero_of_le_zero hch
      have hE₁_2 : Fintype.card ↥(S : Set W) = 2 → G₁.edgeFinset.card ≤ 1 := fun h2 => by
        have hch := G₁.card_edgeFinset_le_card_choose_two
        rw [h2] at hch
        exact hch
      have hcomb : ∀ a : ℕ, 2 ≤ a →
          (3 ≤ Fintype.card ↥(S : Set W) →
            G₁.edgeFinset.card + 2 * a ≤ a * Fintype.card ↥(S : Set W)) →
          (3 ≤ Fintype.card ↥((Sᶜ : Finset W) : Set W) →
            G₂.edgeFinset.card + 2 * a ≤ a * Fintype.card ↥((Sᶜ : Finset W) : Set W)) →
          3 ≤ Fintype.card W → G.edgeFinset.card < a * Fintype.card W - 2 * a := by
        intro a ha h3₁ h3₂ hV3
        set n₁ := Fintype.card ↥(S : Set W)
        set n₂ := Fintype.card ↥((Sᶜ : Finset W) : Set W)
        set e₁ := G₁.edgeFinset.card
        set e₂ := G₂.edgeFinset.card
        suffices h : e₁ + e₂ + 2 * a < a * (n₁ + n₂) by
          rw [hE_eq, hV_eq]
          omega
        rw [Nat.mul_add]
        rcases (by omega : n₁ = 1 ∨ n₁ = 2 ∨ 3 ≤ n₁) with h1 | h1 | h1 <;>
        rcases (by omega : n₂ = 1 ∨ n₂ = 2 ∨ 3 ≤ n₂) with h2 | h2 | h2
        · omega
        · have := hE₁_1 (by omega)
          have := hih₂.right.left h2
          rw [h1, h2]
          omega
        · have := hE₁_1 (by omega)
          have := h3₂ h2
          rw [h1]
          omega
        · have := hE₁_2 h1
          have := hih₂.left (by omega)
          rw [h1, h2]
          omega
        · have := hE₁_2 h1
          have := hih₂.right.left h2
          rw [h1, h2]
          omega
        · have := hE₁_2 h1
          have := h3₂ h2
          rw [h1]
          omega
        · have := h3₁ h1
          have := hih₂.left (by omega)
          rw [h2]
          omega
        · have := h3₁ h1
          have := hih₂.right.left h2
          rw [h2]
          omega
        · have := h3₁ h1
          have := h3₂ h2
          omega
      refine ⟨hle1, hle2, fun hV3 => ?_, fun hV3 htri => ?_⟩
      · have hstrict : G.edgeFinset.card < 3 * Fintype.card W - 6 :=
          hcomb 3 (by decide)
            (fun h3 => by
              have hbd := (connected_genus_edge_bound R₁ hG₁_conn h3).left
              rw [hplan₁, mul_zero, add_zero] at hbd
              omega)
            (fun h3 => by
              have := (hih₂.right.right.left h3).left
              omega) hV3
        exact ⟨le_of_lt hstrict, ⟨fun heq => by omega, fun ⟨hc', _⟩ => absurd hc' hnot_conn⟩⟩
      · have htri_ind : ∀ T : Finset W, (G.induce (T : Set W)).CliqueFree 3 := fun T s hs => by
          obtain ⟨hcl, hsc⟩ := hs
          exact htri (s.image Subtype.val) ⟨fun x hx y hy hxy => by
            rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
            exact hcl ha hb (fun h => hxy (congrArg Subtype.val h)),
            by rw [Finset.card_image_of_injective s Subtype.val_injective, hsc]⟩
        exact le_of_lt (hcomb 2 (by decide)
          (fun h3 => connected_planar_cliqueFree_edge_bound R₁ hG₁_conn hplan₁ h3 (htri_ind S))
          (fun h3 => by
            have := hih₂.right.right.right h3 (htri_ind Sᶜ)
            omega) hV3)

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
  refine ⟨fun R hplan hV3 =>
      (planar_all_card_bounds (graphCompCount G) G R rfl hplan).right.right.left hV3,
    fun ⟨R, hplan⟩ hV3 htri =>
      (planar_all_card_bounds (graphCompCount G) G R rfl hplan).right.right.right hV3 htri,
    fun ⟨R, hplan⟩ hV1 => ?_, fun R g hg1 hgle hconn hV3 => ?_⟩
  · by_cases hV3 : 3 ≤ Fintype.card V
    · have hE :=
        ((planar_all_card_bounds (graphCompCount G) G R rfl hplan).right.right.left hV3).left
      by_contra hall
      push Not at hall
      have h6 : 6 * Fintype.card V ≤ ∑ v : V, G.degree v := by
        calc
          6 * Fintype.card V = ∑ _v : V, 6 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
          _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ => hall v
      have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
      omega
    · obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      have hdeg_lt : G.degree v₀ < Fintype.card V := G.degree_lt_card_verts v₀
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
  let zg : G.Dart := ⟨z.toProd, hz_adj.left⟩
  have hne_u : zg ≠ duv := fun h => hz_adj.right (Or.inl
    ⟨congrArg (fun t : G.Dart => t.fst) h, congrArg (fun t : G.Dart => t.snd) h⟩)
  have hne_v : zg ≠ dvu := fun h => hz_adj.right (Or.inr
    ⟨congrArg (fun t : G.Dart => t.fst) h, congrArg (fun t : G.Dart => t.snd) h⟩)
  have hne_d : duv ≠ dvu := edgeDartNe huv
  have hrot_dvu_ne_duv : R.rot dvu ≠ duv := fun h =>
    G.ne_of_adj huv
      ((R.rot_fst dvu).symm.trans (congrArg (fun t : G.Dart => t.fst) h)).symm
  have hrot_duv_ne_dvu : R.rot duv ≠ dvu := fun h =>
    G.ne_of_adj huv
      ((R.rot_fst duv).symm.trans (congrArg (fun t : G.Dart => t.fst) h))
  have hR'_val : ((deleteEdgeRot R huv).rot z).toProd =
      (splicePerm (spliceRestrict R.rot duv) ⟨dvu, hne_d.symm⟩ ⟨zg, hne_u⟩).val.toProd := rfl
  have hsub_ne : (⟨zg, hne_u⟩ : {w : G.Dart // w ≠ duv}) ≠ ⟨dvu, hne_d.symm⟩ :=
    fun h => hne_v (congrArg Subtype.val h)
  rw [splicePerm_apply_of_ne (spliceRestrict R.rot duv) hsub_ne] at hR'_val
  by_cases hit_u : R.rot zg = duv
  · have hrot1_val : (spliceRestrict R.rot duv ⟨zg, hne_u⟩).val = R.rot duv := by
      change splicePerm R.rot duv zg = R.rot duv
      rw [splicePerm_apply_of_ne R.rot hne_u, ite_eq_left hit_u]
    have hnot_v : spliceRestrict R.rot duv ⟨zg, hne_u⟩ ≠ ⟨dvu, hne_d.symm⟩ := fun h =>
      hrot_duv_ne_dvu (hrot1_val.symm.trans (congrArg Subtype.val h))
    rw [ite_eq_right hnot_v, hrot1_val] at hR'_val
    refine ⟨2, by decide, ?_, fun j hj1 hj2 => ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_one, hit_u, hR'_val]
    · have hj_eq : j = 1 := by omega
      subst hj_eq
      rw [Function.iterate_one, hit_u]
      exact hnotH
  · have hrot1_val : (spliceRestrict R.rot duv ⟨zg, hne_u⟩).val = R.rot zg := by
      change splicePerm R.rot duv zg = R.rot zg
      rw [splicePerm_apply_of_ne R.rot hne_u, ite_eq_right hit_u]
    by_cases hit_v : R.rot zg = dvu
    · have hsub_eq : spliceRestrict R.rot duv ⟨zg, hne_u⟩ = ⟨dvu, hne_d.symm⟩ :=
        Subtype.ext (hrot1_val.trans hit_v)
      rw [ite_eq_left hsub_eq] at hR'_val
      have hρ₁_dvu : (spliceRestrict R.rot duv ⟨dvu, hne_d.symm⟩).val = R.rot dvu := by
        change splicePerm R.rot duv dvu = R.rot dvu
        rw [splicePerm_apply_of_ne R.rot hne_d.symm, ite_eq_right hrot_dvu_ne_duv]
      rw [hρ₁_dvu] at hR'_val
      refine ⟨2, by decide, ?_, fun j hj1 hj2 => ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_one, hit_v, hR'_val]
      · have hj_eq : j = 1 := by omega
        subst hj_eq
        rw [Function.iterate_one, hit_v]
        exact fun h => hnotH h.symm
    · have hnot_v : spliceRestrict R.rot duv ⟨zg, hne_u⟩ ≠ ⟨dvu, hne_d.symm⟩ := fun h =>
        hit_v (hrot1_val.symm.trans (congrArg Subtype.val h))
      rw [ite_eq_right hnot_v, hrot1_val] at hR'_val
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
    have hE_le : H.edgeFinset.card ≤ G.edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)
    have hE_eq : H.edgeFinset.card = G.edgeFinset.card := by omega
    have hHG : H = G := by
      have hsub : H.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hle
      have hfeq : H.edgeFinset = G.edgeFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact SimpleGraph.edgeFinset_inj.mp hfeq
    subst hHG
    have hinst : instH = instG := Subsingleton.elim _ _
    subst hinst
    exact ⟨R, le_rfl, fun d => ⟨1, Nat.zero_lt_one, rfl, fun j hj1 hjlt => by omega⟩⟩
  | succ k ih =>
    have hE_lt : H.edgeFinset.card < G.edgeFinset.card := by omega
    have hex_edge : ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v := by
      by_contra hnone
      push Not at hnone
      have hge : G ≤ H := fun u v huv => hnone u v huv
      have := Finset.card_le_card (SimpleGraph.edgeFinset_mono hge)
      omega
    obtain ⟨u, v, huv, hnotH⟩ := hex_edge
    let G' := G.deleteEdges {s(u, v)}
    let R' := deleteEdgeRot R huv
    have hle' : H ≤ G' := fun x y hxy =>
      deleteEdge_adj_iff.mpr ⟨hle hxy, by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnotH hxy
        · exact hnotH hxy.symm⟩
    have hedge' : G'.edgeFinset.card + 1 = G.edgeFinset.card := graphEdgeCount_delEdgeGraph huv
    have hg_le' : eulerGenus R' ≤ eulerGenus R :=
      ((euler_poincare_and_deleteEdge_laws R).right.right.right.left huv).right.left
    obtain ⟨R_H, hg_H, hord'⟩ :=
      ih R' hle' (show G'.edgeFinset.card - H.edgeFinset.card = k by omega)
    refine ⟨R_H, hg_H.trans hg_le', fun d => ?_⟩
    obtain ⟨m', hm'_pos, hm'_eq, hm'_min⟩ := hord' d
    -- Lift `m'` steps of `R'.rot` to steps of `R.rot` via `deleteEdgeRot_rot_step`.
    have hlift_iter : ∀ n : ℕ, n ≤ m' → ∀ z : G'.Dart,
        (∀ r : ℕ, 0 < r → r < n →
          ¬ H.Adj (R'.rot^[r] z).fst (R'.rot^[r] z).snd) →
        ∃ t : ℕ, (n = 0 → t = 0) ∧ (0 < n → 0 < t) ∧
          (R.rot^[t] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩).toProd =
            (R'.rot^[n] z).toProd ∧
          ∀ j : ℕ, 0 < j → j < t →
            ¬ H.Adj (R.rot^[j] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩).fst
              (R.rot^[j] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩).snd := by
      intro n
      induction n with
      | zero =>
        intro _ z _
        exact ⟨0, fun _ => rfl, fun h => by omega, rfl, fun j h1 h2 => by omega⟩
      | succ r ihr =>
        intro hr z hmid
        obtain ⟨t₁, ht₁_pos, ht₁_eq, ht₁_min⟩ := deleteEdgeRot_rot_step R huv hnotH z
        have hmid' : ∀ s : ℕ, 0 < s → s < r →
            ¬ H.Adj (R'.rot^[s] (R'.rot z)).fst (R'.rot^[s] (R'.rot z)).snd := by
          intro s hs1 hsr
          have h1 : R'.rot^[s] (R'.rot z) = R'.rot^[s + 1] z :=
            (Function.iterate_succ_apply R'.rot s z).symm
          rw [h1]
          exact hmid (s + 1) (by omega) (by omega)
        obtain ⟨t₂, ht₂_zero, ht₂_pos, ht₂_eq, ht₂_min⟩ := ihr (by omega) (R'.rot z) hmid'
        refine ⟨t₂ + t₁, fun h => by omega, fun _ => by omega, ?_, fun j hj1 hjlt => ?_⟩
        · have heq_dart : R.rot^[t₁] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩ =
              ⟨(R'.rot z).toProd, (deleteEdge_adj_iff.mp (R'.rot z).adj).left⟩ :=
            SimpleGraph.Dart.ext _ _ ht₁_eq
          rw [Function.iterate_add_apply, heq_dart, ht₂_eq, Function.iterate_succ_apply]
        · by_cases hlt1 : j < t₁
          · exact ht₁_min j hj1 hlt1
          · by_cases heq1 : j = t₁
            · have hnot0 : r ≠ 0 := fun hr0 => by
                have := ht₂_zero hr0
                omega
              have heq_dart : R.rot^[t₁] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩ =
                  ⟨(R'.rot z).toProd, (deleteEdge_adj_iff.mp (R'.rot z).adj).left⟩ :=
                SimpleGraph.Dart.ext _ _ ht₁_eq
              rw [heq1, heq_dart]
              have h1 := hmid 1 (by decide) (by omega)
              rwa [Function.iterate_one] at h1
            · have hjt : 0 < j - t₁ ∧ j - t₁ < t₂ := by omega
              have heq_dart : R.rot^[t₁] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩ =
                  ⟨(R'.rot z).toProd, (deleteEdge_adj_iff.mp (R'.rot z).adj).left⟩ :=
                SimpleGraph.Dart.ext _ _ ht₁_eq
              have hsplit : R.rot^[j] ⟨z.toProd, (deleteEdge_adj_iff.mp z.adj).left⟩ =
                  R.rot^[j - t₁] ⟨(R'.rot z).toProd,
                    (deleteEdge_adj_iff.mp (R'.rot z).adj).left⟩ := by
                rw [← heq_dart, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
              rw [hsplit]
              exact ht₂_min (j - t₁) hjt.left hjt.right
    obtain ⟨t, -, ht_pos, ht_eq, ht_min⟩ := hlift_iter m' le_rfl ⟨d.toProd, hle' d.adj⟩ hm'_min
    exact ⟨t, ht_pos hm'_pos, ht_eq.trans hm'_eq, ht_min⟩

/-- Deleting a vertex `v` from `(G, R)` yields a rotation system on `G.induce {x : V | x ≠ v}`
of Euler genus at most `eulerGenus R`. -/
lemma exists_rot_delete_vertex {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) (v : V) :
    ∃ R_v : GraphRotationSystem (G.induce ((Finset.univ.erase v : Finset V) : Set V)),
      eulerGenus R_v ≤ eulerGenus R := by
  let G_iso : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ x ≠ v ∧ y ≠ v
      symm := ⟨fun _ _ h => ⟨h.left.symm, h.right.right, h.right.left⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.left⟩ }
  have : DecidableRel G_iso.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  have hle : G_iso ≤ G := fun _ _ h => h.left
  obtain ⟨R_iso, hg_iso, -⟩ := exists_rot_of_le R hle
  let S : Finset V := Finset.univ.erase v
  have hclosed : ∀ x y : V, G_iso.Adj x y → (x ∈ S ↔ y ∈ S) := fun x y h => by
    simp [S, h.right.left, h.right.right]
  have hsp := split_closed_subset R_iso S hclosed
  let R₁ := restrictClosedRot R_iso S hclosed
  have hg₁ : eulerGenus R₁ ≤ eulerGenus R_iso := by
    have h := hsp.euler_genus
    change eulerGenus R_iso = eulerGenus R₁ + _ at h
    omega
  -- Transport `R₁` from `G_iso.induce S` to the equal graph `G.induce S`.
  have hG_eq : G_iso.induce (S : Set V) = G.induce (S : Set V) := by
    ext x y
    have hx : x.val ≠ v := (Finset.mem_erase.mp x.property).left
    have hy : y.val ≠ v := (Finset.mem_erase.mp y.property).left
    simp [G_iso, hx, hy]
  let lift : (G.induce (S : Set V)).Dart ≃ (G_iso.induce (S : Set V)).Dart :=
    { toFun := fun d => ⟨d.toProd, ⟨d.adj,
        (Finset.mem_erase.mp d.fst.property).left,
        (Finset.mem_erase.mp d.snd.property).left⟩⟩
      invFun := fun d => ⟨d.toProd, d.adj.left⟩
      left_inv := fun _ => SimpleGraph.Dart.ext _ _ rfl
      right_inv := fun _ => SimpleGraph.Dart.ext _ _ rfl }
  let R_out : GraphRotationSystem (G.induce (S : Set V)) :=
    { rot := lift.symm.permCongr R₁.rot
      rot_fst := fun d => R₁.rot_fst (lift d)
      rot_single_orbit := fun d₁ d₂ hfst => by
        have horb := R₁.rot_single_orbit (lift d₁) (lift d₂) hfst
        have hpc := permOrbitFinset_permCongr lift.symm R₁.rot (lift d₁)
        rw [Equiv.symm_apply_apply] at hpc
        rw [hpc]
        exact Finset.mem_image.mpr ⟨lift d₂, horb, Equiv.symm_apply_apply lift d₂⟩ }
  refine ⟨R_out, ?_⟩
  have hge_eq : eulerGenus R_out = eulerGenus R₁ := by
    unfold eulerGenus faceCount graphCompCount isoCount
    have hedge : (G.induce (S : Set V)).edgeFinset.card =
        (G_iso.induce (S : Set V)).edgeFinset.card := by
      congr 1
      ext e
      simp [hG_eq]
    have hcomp : ((Finset.univ : Finset ↥(S : Set V)).image
          (compFinset (G.induce (S : Set V)))).card =
        ((Finset.univ : Finset ↥(S : Set V)).image
          (compFinset (G_iso.induce (S : Set V)))).card := by
      congr 2
      ext u v
      rw [mem_compFinset_iff_reachable, mem_compFinset_iff_reachable, hG_eq]
    have hiso_eq : (Finset.univ.filter fun u : ↥(S : Set V) =>
          ∀ w : ↥(S : Set V), ¬ (G.induce (S : Set V)).Adj u w).card =
        (Finset.univ.filter fun u : ↥(S : Set V) =>
          ∀ w : ↥(S : Set V), ¬ (G_iso.induce (S : Set V)).Adj u w).card := by
      congr 1
      ext u
      simp [hG_eq]
    have hfn : faceNext R_out = lift.symm.permCongr (faceNext R₁) :=
      Equiv.ext fun d => SimpleGraph.Dart.ext _ _ rfl
    rw [hedge, hcomp, hiso_eq, hfn, permOrbitCount_permCongr]
  exact (le_of_eq hge_eq).trans (hg₁.trans hg_iso)

end SubgraphAndVertexDeletion

end Cslib.Combinatorics.PlanarAndRotationSystems
