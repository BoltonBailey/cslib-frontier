/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.RotationSystems

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport
import CslibFrontier.Foundations.GroupTheory.Perm.CycleSurgery
import Mathlib.Tactic.Lemma

/-!
# Edge Deletion on Rotation Systems and the Combinatorial Euler–Poincaré Identity

Constructs single-edge deletion `deleteEdgeRot` on a `GraphRotationSystem G` by splicing the two
opposite darts `(u, v)` and `(v, u)` out of the vertex rotations, and derives the unconditional
orientable Euler–Poincaré identity `V + F + 2 g = E + 2 c` for every finite simple graph.

## Main definitions

* `Cslib.Combinatorics.PlanarAndRotationSystems.dartDelTwoEquiv`: equivalence identifying the darts
  of `G.deleteEdges {s(u, v)}` with the nested complement of the two opposite darts of `{u, v}`.
* `Cslib.Combinatorics.PlanarAndRotationSystems.deleteEdgeRot`: induced rotation system on
  `G.deleteEdges {s(u, v)}` obtained by splicing out `(u, v)` and `(v, u)`.

## Main results

* `Cslib.Combinatorics.PlanarAndRotationSystems.faceNext_deleteEdgeRot_eq`: conjugation identity
  relating `faceNext (deleteEdgeRot R huv)` to
  `spliceTwoRestrict (faceNext R * Equiv.swap duv dvu)`.
* `Cslib.Combinatorics.PlanarAndRotationSystems.faceCount_deleteEdgeRot_cases`: exact `±1` change
  in `faceCount` depending on whether the two opposite darts lie in the same face orbit.
* `Cslib.Combinatorics.PlanarAndRotationSystems.euler_poincare_and_deleteEdge_laws`: the
  Euler–Poincaré identity, edge-deletion trichotomy (bridge / face merge / handle cut), genus
  monotonicity, and forest genus-`0` characterization.

## Implementation notes

The proof proceeds by induction on the edge count `E` via `deleteEdgeRot`, reducing the face-orbit
count change to cycle-surgery multiplication by a single transposition `Equiv.swap duv dvu` followed
by two `spliceRestrict` removals whose fixed-point corrections cancel identically with the newly
created isolated vertices in `isoCount`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PlanarAndRotationSystems

open Cslib.ForMathlib.SimpleGraph.Reachable (imp_of_adj)

universe u

section DeleteEdgeAndEuler

variable {V : Type u}

lemma edgeDartNe {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ :=
  fun h => G.ne_of_adj huv (congrArg (fun x : G.Dart => x.fst) h)

/-- Sequential complement equivalence identifying darts of `G.deleteEdges {s(u, v)}` with the
nested subtype obtained by removing `(u, v)` and then `(v, u)`. -/
@[expose] def dartDelTwoEquiv {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).Dart ≃
      {w : {z : G.Dart // z ≠ ⟨(u, v), huv⟩} //
        w ≠ ⟨⟨(v, u), huv.symm⟩, (edgeDartNe huv).symm⟩} where
  toFun d :=
    have hd := deleteEdge_adj_iff.mp d.adj
    ⟨⟨⟨d.toProd, hd.left⟩,
      fun h => hd.right (Or.inl ⟨congrArg (fun x : G.Dart => x.fst) h,
        congrArg (fun x : G.Dart => x.snd) h⟩)⟩,
      fun h => hd.right (Or.inr ⟨congrArg (fun x : G.Dart => x.fst) (congrArg Subtype.val h),
        congrArg (fun x : G.Dart => x.snd) (congrArg Subtype.val h)⟩)⟩
  invFun w := ⟨w.val.val.toProd, deleteEdge_adj_iff.mpr ⟨w.val.val.adj, fun h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact w.val.property (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
    · exact w.property (Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)))⟩⟩
  left_inv _ := SimpleGraph.Dart.ext _ _ (Prod.ext rfl rfl)
  right_inv _ := Subtype.ext (Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext rfl rfl)))

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma deleteEdgeRot_rot_fst (R : GraphRotationSystem G) {u v : V} (huv : G.Adj u v)
    (d : (G.deleteEdges {s(u, v)}).Dart) :
    ((dartDelTwoEquiv huv).symm.permCongr
      (spliceRestrict (spliceRestrict R.rot ⟨(u, v), huv⟩)
        ⟨⟨(v, u), huv.symm⟩, (edgeDartNe huv).symm⟩) d).fst = d.fst := by
  let duv : G.Dart := ⟨(u, v), huv⟩
  let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  let hne_d : duv ≠ dvu := edgeDartNe huv
  let ρ₁ : Equiv.Perm {z : G.Dart // z ≠ duv} := spliceRestrict R.rot duv
  have hstep : ∀ z : G.Dart, (splicePerm R.rot duv z).fst = z.fst := fun z => by
    by_cases hz : z = duv
    · subst hz
      rw [splicePerm_self]
    · rw [splicePerm_apply_of_ne R.rot hz]
      split_ifs with hhit
      · rw [R.rot_fst, ← hhit, R.rot_fst]
      · exact R.rot_fst z
  have hstep2 : ∀ w : {z : G.Dart // z ≠ duv},
      (splicePerm ρ₁ ⟨dvu, hne_d.symm⟩ w).val.fst = w.val.fst := fun w => by
    by_cases hw : w = ⟨dvu, hne_d.symm⟩
    · subst hw
      rw [splicePerm_self]
    · rw [splicePerm_apply_of_ne ρ₁ hw]
      split_ifs with hhit
      · calc
          (ρ₁ ⟨dvu, hne_d.symm⟩).val.fst = dvu.fst := hstep dvu
          _ = (ρ₁ w).val.fst :=
            (congrArg (fun t : {z : G.Dart // z ≠ duv} => t.val.fst) hhit).symm
          _ = w.val.fst := hstep w.val
      · exact hstep w.val
  exact hstep2 (dartDelTwoEquiv huv d)

private lemma deleteEdgeRot_rot_single_orbit (R : GraphRotationSystem G) {u v : V} (huv : G.Adj u v)
    (d₁ d₂ : (G.deleteEdges {s(u, v)}).Dart) (hfst : d₁.fst = d₂.fst) :
    d₂ ∈ permOrbitFinset
      ((dartDelTwoEquiv huv).symm.permCongr
        (spliceRestrict (spliceRestrict R.rot ⟨(u, v), huv⟩)
          ⟨⟨(v, u), huv.symm⟩, (edgeDartNe huv).symm⟩)) d₁ := by
  let duv : G.Dart := ⟨(u, v), huv⟩
  let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  let hne_d : duv ≠ dvu := edgeDartNe huv
  let ρ₁ : Equiv.Perm {z : G.Dart // z ≠ duv} := spliceRestrict R.rot duv
  let ρ₂ : Equiv.Perm {w : {z : G.Dart // z ≠ duv} // w ≠ ⟨dvu, hne_d.symm⟩} :=
    spliceRestrict ρ₁ ⟨dvu, hne_d.symm⟩
  let e := dartDelTwoEquiv huv
  have h1 : d₂ ∈ permOrbitFinset (e.symm.permCongr ρ₂) d₁ ↔
      e d₂ ∈ permOrbitFinset ρ₂ (e d₁) := by
    have hpc := permOrbitFinset_permCongr e.symm ρ₂ (e d₁)
    rw [Equiv.symm_apply_apply] at hpc
    rw [hpc, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, hwd⟩
      have : e d₂ = w := by rw [← hwd, Equiv.apply_symm_apply]
      rwa [this]
    · intro h
      exact ⟨e d₂, h, Equiv.symm_apply_apply e d₂⟩
  rw [h1]
  have h2 : (permOrbitFinset ρ₂ (e d₁)).image Subtype.val =
      (permOrbitFinset ρ₁ (e d₁).val).erase ⟨dvu, hne_d.symm⟩ :=
    permOrbitFinset_spliceRestrict ρ₁ ⟨dvu, hne_d.symm⟩ (e d₁)
  have h3 : (permOrbitFinset ρ₁ (e d₁).val).image Subtype.val =
      (permOrbitFinset R.rot (e d₁).val.val).erase duv :=
    permOrbitFinset_spliceRestrict R.rot duv (e d₁).val
  have horb_R : (e d₂).val.val ∈ permOrbitFinset R.rot (e d₁).val.val :=
    R.rot_single_orbit (e d₁).val.val (e d₂).val.val hfst
  have hmem3 : (e d₂).val.val ∈ (permOrbitFinset ρ₁ (e d₁).val).image Subtype.val := by
    rw [h3]
    exact Finset.mem_erase.mpr ⟨(e d₂).val.property, horb_R⟩
  have hmem_ρ₁ : (e d₂).val ∈ permOrbitFinset ρ₁ (e d₁).val := by
    rcases Finset.mem_image.mp hmem3 with ⟨w, hw, hweq⟩
    exact (Subtype.ext hweq) ▸ hw
  have hmem2 : (e d₂).val ∈ (permOrbitFinset ρ₂ (e d₁)).image Subtype.val := by
    rw [h2]
    exact Finset.mem_erase.mpr ⟨(e d₂).property, hmem_ρ₁⟩
  rcases Finset.mem_image.mp hmem2 with ⟨w, hw, hweq⟩
  exact (Subtype.ext hweq) ▸ hw

/-- Induced rotation system `deleteEdgeRot R huv` on `G.deleteEdges {s(u, v)}` obtained by
splicing out the two opposite darts `(u, v)` and `(v, u)` from the vertex rotations at `u`
and `v`. -/
@[expose] def deleteEdgeRot (R : GraphRotationSystem G) {u v : V} (huv : G.Adj u v) :
    GraphRotationSystem (G.deleteEdges {s(u, v)}) where
  rot := (dartDelTwoEquiv huv).symm.permCongr
    (spliceRestrict (spliceRestrict R.rot ⟨(u, v), huv⟩)
      ⟨⟨(v, u), huv.symm⟩, (edgeDartNe huv).symm⟩)
  rot_fst := by exact deleteEdgeRot_rot_fst R huv
  rot_single_orbit := by exact deleteEdgeRot_rot_single_orbit R huv

/-- Conjugation formula for `faceNext (deleteEdgeRot R huv)`: splicing the two deleted darts out of
`faceNext R * Equiv.swap duv dvu` yields the face-boundary permutation of the deleted map. -/
lemma faceNext_deleteEdgeRot_eq (R : GraphRotationSystem G) {u v : V} (huv : G.Adj u v) :
    faceNext (deleteEdgeRot R huv) =
      (dartDelTwoEquiv huv).symm.permCongr
        (spliceTwoRestrict
          (faceNext R * Equiv.swap (⟨(u, v), huv⟩ : G.Dart) ⟨(v, u), huv.symm⟩)
          (edgeDartNe huv)) := by
  let duv : G.Dart := ⟨(u, v), huv⟩
  let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  let hne_d : duv ≠ dvu := edgeDartNe huv
  let e := dartDelTwoEquiv huv
  let φmid : Equiv.Perm G.Dart := faceNext R * Equiv.swap duv dvu
  let φ₁ : Equiv.Perm {z : G.Dart // z ≠ duv} := spliceRestrict φmid duv
  let φ₂ : Equiv.Perm {w : {z : G.Dart // z ≠ duv} // w ≠ ⟨dvu, hne_d.symm⟩} :=
    spliceTwoRestrict φmid hne_d
  -- Evaluate `φmid` on the deleted darts; their `R.rot`-images stay off the opposite dart.
  have hrev_duv : SimpleGraph.Dart.symm duv = dvu := SimpleGraph.Dart.ext _ _ (Prod.ext rfl rfl)
  have hrev_dvu : SimpleGraph.Dart.symm dvu = duv := SimpleGraph.Dart.ext _ _ (Prod.ext rfl rfl)
  have hφmid_duv : φmid duv = R.rot duv := by
    change R.rot (SimpleGraph.Dart.symm (Equiv.swap duv dvu duv)) = R.rot duv
    rw [Equiv.swap_apply_left, hrev_dvu]
  have hφmid_dvu : φmid dvu = R.rot dvu := by
    change R.rot (SimpleGraph.Dart.symm (Equiv.swap duv dvu dvu)) = R.rot dvu
    rw [Equiv.swap_apply_right, hrev_duv]
  have hrot_dvu_ne_duv : R.rot dvu ≠ duv := fun h =>
    G.ne_of_adj huv
      ((R.rot_fst dvu).symm.trans (congrArg (fun x : G.Dart => x.fst) h)).symm
  -- Compare both sides pointwise on any surviving dart `d`.
  refine Equiv.ext fun d => SimpleGraph.Dart.ext _ _ ?_
  change ((deleteEdgeRot R huv).rot d.symm).toProd = (e.symm (φ₂ (e d))).toProd
  let x : G.Dart := (e d).val.val
  have hx_ne_duv : x ≠ duv := (e d).val.property
  have hx_ne_dvu : x ≠ dvu := fun h => (e d).property (Subtype.ext h)
  let rx : G.Dart := SimpleGraph.Dart.symm x
  have hrx_ne_duv : rx ≠ duv := fun h => hx_ne_dvu (by
    have h1 := congrArg SimpleGraph.Dart.symm h
    have h2 : SimpleGraph.Dart.symm rx = x := SimpleGraph.Dart.symm_symm x
    exact h2.symm.trans (h1.trans hrev_duv))
  have hrx_ne_dvu : rx ≠ dvu := fun h => hx_ne_duv (by
    have h1 := congrArg SimpleGraph.Dart.symm h
    have h2 : SimpleGraph.Dart.symm rx = x := SimpleGraph.Dart.symm_symm x
    exact h2.symm.trans (h1.trans hrev_dvu))
  have hφmid_x : φmid x = R.rot rx := by
    change R.rot (SimpleGraph.Dart.symm (Equiv.swap duv dvu x)) = R.rot (SimpleGraph.Dart.symm x)
    rw [Equiv.swap_apply_of_ne_of_ne hx_ne_duv hx_ne_dvu]
  have hφ₁_dvu : (φ₁ ⟨dvu, hne_d.symm⟩).val = R.rot dvu := by
    change splicePerm φmid duv dvu = R.rot dvu
    rw [splicePerm_apply_of_ne φmid hne_d.symm, hφmid_dvu, ite_eq_right hrot_dvu_ne_duv]
  have hρ₁_dvu : (spliceRestrict R.rot duv ⟨dvu, hne_d.symm⟩).val = R.rot dvu := by
    change splicePerm R.rot duv dvu = R.rot dvu
    rw [splicePerm_apply_of_ne R.rot hne_d.symm, ite_eq_right hrot_dvu_ne_duv]
  have hφ₁_x : (φ₁ ⟨x, hx_ne_duv⟩).val =
      (spliceRestrict R.rot duv ⟨rx, hrx_ne_duv⟩).val := by
    change splicePerm φmid duv x = splicePerm R.rot duv rx
    rw [splicePerm_apply_of_ne φmid hx_ne_duv, splicePerm_apply_of_ne R.rot hrx_ne_duv,
      hφmid_x, hφmid_duv]
  have h_lhs : ((deleteEdgeRot R huv).rot d.symm).toProd =
      (splicePerm (spliceRestrict R.rot duv) ⟨dvu, hne_d.symm⟩
        ⟨rx, hrx_ne_duv⟩).val.toProd := rfl
  have h_rhs : (e.symm (φ₂ (e d))).toProd =
      (splicePerm φ₁ ⟨dvu, hne_d.symm⟩ ⟨x, hx_ne_duv⟩).val.toProd := rfl
  rw [h_lhs, h_rhs]
  congr 1
  congr 1
  have hne1 : (⟨rx, hrx_ne_duv⟩ : {z : G.Dart // z ≠ duv}) ≠ ⟨dvu, hne_d.symm⟩ :=
    fun h => hrx_ne_dvu (congrArg Subtype.val h)
  have hne2 : (⟨x, hx_ne_duv⟩ : {z : G.Dart // z ≠ duv}) ≠ ⟨dvu, hne_d.symm⟩ :=
    fun h => hx_ne_dvu (congrArg Subtype.val h)
  rw [splicePerm_apply_of_ne (spliceRestrict R.rot duv) hne1,
    splicePerm_apply_of_ne φ₁ hne2]
  have heq_sub : φ₁ ⟨x, hx_ne_duv⟩ = spliceRestrict R.rot duv ⟨rx, hrx_ne_duv⟩ :=
    Subtype.ext hφ₁_x
  rw [heq_sub]
  split_ifs
  · exact Subtype.ext (hρ₁_dvu.trans hφ₁_dvu.symm)
  · rfl

lemma graphEdgeCount_delEdgeGraph {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).edgeFinset.card + 1 = G.edgeFinset.card := by
  let duv : G.Dart := ⟨(u, v), huv⟩
  let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  have hne : duv ≠ dvu := edgeDartNe huv
  have hcard : Fintype.card ((G.deleteEdges {s(u, v)}).Dart) + 2 = Fintype.card G.Dart := by
    rw [Fintype.card_congr (dartDelTwoEquiv huv),
      Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hge2 : 2 ≤ Fintype.card G.Dart := by
      have hsub : ({duv, dvu} : Finset G.Dart) ⊆ Finset.univ := Finset.subset_univ _
      have hc2 : ({duv, dvu} : Finset G.Dart).card = 2 := Finset.card_pair hne
      simpa [hc2] using Finset.card_le_card hsub
    omega
  have h1 := (rotationSystem_basic_and_bridge_laws G).right.right.left
  have h2 := (rotationSystem_basic_and_bridge_laws (G.deleteEdges {s(u, v)})).right.right.left
  omega

private lemma isoCount_delEdgeGraph (R : GraphRotationSystem G) {u v : V} (huv : G.Adj u v) :
    isoCount (G.deleteEdges {s(u, v)}) =
      isoCount G +
        (if R.rot ⟨(u, v), huv⟩ = ⟨(u, v), huv⟩ then 1 else 0) +
        (if R.rot ⟨(v, u), huv.symm⟩ = ⟨(v, u), huv.symm⟩ then 1 else 0) := by
  let duv : G.Dart := ⟨(u, v), huv⟩
  let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  -- An endpoint becomes isolated after deleting `{a, b}` iff `R.rot` fixes its sole outgoing dart.
  have hrot_fix_iff : ∀ {a b : V} (hab : G.Adj a b),
      R.rot ⟨(a, b), hab⟩ = ⟨(a, b), hab⟩ ↔ ∀ w : V, ¬ (G.deleteEdges {s(a, b)}).Adj a w := by
    intro a b hab
    let dab : G.Dart := ⟨(a, b), hab⟩
    constructor
    · intro hfix w hwadj
      have horb : (⟨(a, w), hwadj.left⟩ : G.Dart) ∈ permOrbitFinset R.rot dab :=
        R.rot_single_orbit dab ⟨(a, w), hwadj.left⟩ rfl
      obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff R.rot dab _).mp horb
      rw [Function.iterate_fixed hfix k] at hk
      have hwb : w = b := (congrArg (fun d : G.Dart => d.snd) hk).symm
      exact (deleteEdge_adj_iff.mp hwadj).right (Or.inl ⟨rfl, hwb⟩)
    · intro hiso
      by_contra hne
      have hfst : (R.rot dab).fst = a := R.rot_fst dab
      let w := (R.rot dab).snd
      have haw : G.Adj a w := hfst ▸ (R.rot dab).adj
      have hwb : w ≠ b := fun h => hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst h))
      exact hiso w (deleteEdge_adj_iff.mpr ⟨haw, fun h => by
        rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact hwb h2
        · exact G.ne_of_adj hab h1⟩)
  have hdel_comm : G.deleteEdges {s(v, u)} = G.deleteEdges {s(u, v)} := by
    rw [Sym2.eq_swap]
  have hu_iff : R.rot duv = duv ↔ ∀ w : V, ¬ (G.deleteEdges {s(u, v)}).Adj u w :=
    hrot_fix_iff huv
  have hv_iff : R.rot dvu = dvu ↔ ∀ w : V, ¬ (G.deleteEdges {s(u, v)}).Adj v w := by
    rw [← hdel_comm]
    exact hrot_fix_iff huv.symm
  -- Compute the difference between the new and old sets of isolated vertices.
  have huv_ne : u ≠ v := G.ne_of_adj huv
  let I := Finset.univ.filter fun x : V => ∀ w : V, ¬ G.Adj x w
  let I' := Finset.univ.filter fun x : V => ∀ w : V, ¬ (G.deleteEdges {s(u, v)}).Adj x w
  have hI_sub : I ⊆ I' := by
    intro x hx
    simp only [I, I', Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact fun w hw => hx w hw.left
  have hI'_diff : I' \ I =
      (if R.rot duv = duv then {u} else ∅) ∪ (if R.rot dvu = dvu then {v} else ∅) := by
    ext x
    simp only [Finset.mem_sdiff, I', I, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · rintro ⟨hx', hnx⟩
      push Not at hnx
      obtain ⟨w, hxw⟩ := hnx
      have hhit : (x = u ∧ w = v) ∨ (x = v ∧ w = u) := by
        by_contra hno
        exact hx' w (deleteEdge_adj_iff.mpr ⟨hxw, hno⟩)
      rcases hhit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        rw [ite_eq_left (hu_iff.mpr hx')]
        exact Finset.mem_singleton_self _
      · right
        rw [ite_eq_left (hv_iff.mpr hx')]
        exact Finset.mem_singleton_self _
    · rintro (hu_m | hv_m)
      · split_ifs at hu_m with hru
        · rw [Finset.mem_singleton.mp hu_m]
          exact ⟨hu_iff.mp hru, fun h => h v huv⟩
        · exact absurd hu_m (Finset.notMem_empty _)
      · split_ifs at hv_m with hrv
        · rw [Finset.mem_singleton.mp hv_m]
          exact ⟨hv_iff.mp hrv, fun h => h u huv.symm⟩
        · exact absurd hv_m (Finset.notMem_empty _)
  have hcard_sdiff : (I' \ I).card =
      (if R.rot duv = duv then 1 else 0) + (if R.rot dvu = dvu then 1 else 0) := by
    rw [hI'_diff, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs <;> simp [huv_ne]
  calc
    isoCount (G.deleteEdges {s(u, v)}) = (I' \ I).card + I.card :=
      (Finset.card_sdiff_add_card_eq_card hI_sub).symm
    _ = I.card + (if R.rot duv = duv then 1 else 0) + (if R.rot dvu = dvu then 1 else 0) := by
      rw [hcard_sdiff, Nat.add_comm, Nat.add_assoc]

/-- Deleting an edge decreases `faceCount` by `1` when its two opposite darts lie in distinct faces,
and increases `faceCount` by `1` when they lie in the same face. -/
lemma faceCount_deleteEdgeRot_cases (R : GraphRotationSystem G) {u v : V} (huv : G.Adj u v) :
    ((⟨(v, u), huv.symm⟩ : G.Dart) ∉ permOrbitFinset (faceNext R) ⟨(u, v), huv⟩ →
      faceCount (deleteEdgeRot R huv) + 1 = faceCount R) ∧
    ((⟨(v, u), huv.symm⟩ : G.Dart) ∈ permOrbitFinset (faceNext R) ⟨(u, v), huv⟩ →
      faceCount (deleteEdgeRot R huv) = faceCount R + 1) := by
  let duv : G.Dart := ⟨(u, v), huv⟩
  let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  have hne_d : duv ≠ dvu := edgeDartNe huv
  let φmid : Equiv.Perm G.Dart := faceNext R * Equiv.swap duv dvu
  let φ₁ : Equiv.Perm {z : G.Dart // z ≠ duv} := spliceRestrict φmid duv
  have hcnt_eq : permOrbitCount (faceNext (deleteEdgeRot R huv)) =
      permOrbitCount (spliceTwoRestrict φmid hne_d) := by
    rw [faceNext_deleteEdgeRot_eq R huv, permOrbitCount_permCongr]
  have hφmid_duv : φmid duv = R.rot duv := by
    change R.rot (SimpleGraph.Dart.symm (Equiv.swap duv dvu duv)) = R.rot duv
    rw [Equiv.swap_apply_left]
    rfl
  have hφmid_dvu : φmid dvu = R.rot dvu := by
    change R.rot (SimpleGraph.Dart.symm (Equiv.swap duv dvu dvu)) = R.rot dvu
    rw [Equiv.swap_apply_right]
    rfl
  have hrot_dvu_ne_duv : R.rot dvu ≠ duv := fun h =>
    G.ne_of_adj huv
      ((R.rot_fst dvu).symm.trans (congrArg (fun x : G.Dart => x.fst) h)).symm
  have hφ₁_dvu : (φ₁ ⟨dvu, hne_d.symm⟩).val = R.rot dvu := by
    change splicePerm φmid duv dvu = R.rot dvu
    rw [splicePerm_apply_of_ne φmid hne_d.symm, hφmid_dvu, ite_eq_right hrot_dvu_ne_duv]
  -- Fixed-point indicators under the two splice steps match the isolated-vertex indicators.
  have hfix1 : (φmid duv = duv) ↔ (R.rot duv = duv) := by rw [hφmid_duv]
  have hfix2 : (φ₁ ⟨dvu, hne_d.symm⟩ = ⟨dvu, hne_d.symm⟩) ↔ (R.rot dvu = dvu) := by
    constructor
    · intro h
      rw [← hφ₁_dvu, h]
    · intro h
      exact Subtype.ext (hφ₁_dvu.trans h)
  have hs1 := permOrbitCount_spliceRestrict φmid duv
  have hs2 := permOrbitCount_spliceRestrict φ₁ ⟨dvu, hne_d.symm⟩
  simp only [hfix1] at hs1
  simp only [hfix2] at hs2
  change permOrbitCount φ₁ + (if R.rot duv = duv then 1 else 0) = permOrbitCount φmid at hs1
  change permOrbitCount (spliceTwoRestrict φmid hne_d) + (if R.rot dvu = dvu then 1 else 0) =
    permOrbitCount φ₁ at hs2
  have hiso := isoCount_delEdgeGraph R huv
  dsimp only [duv, dvu] at hs1 hs2
  have hbridge : faceCount (deleteEdgeRot R huv) = permOrbitCount φmid + isoCount G := by
    unfold faceCount
    rw [hcnt_eq, hiso]
    omega
  -- Apply transposition cycle surgery to `faceNext R * Equiv.swap duv dvu`.
  have hsw := Equiv.Perm.CycleSurgery.card_orbits_mul_swap (faceNext R) duv dvu hne_d
  simp only [← permOrbitCount_eq_card_quotient, ← mem_permOrbitFinset_iff_sameCycle] at hsw
  change (dvu ∈ permOrbitFinset (faceNext R) duv →
      permOrbitCount φmid = permOrbitCount (faceNext R) + 1) ∧
    (dvu ∉ permOrbitFinset (faceNext R) duv →
      permOrbitCount φmid + 1 = permOrbitCount (faceNext R)) at hsw
  refine ⟨fun hnot => ?_, fun hmem => ?_⟩
  · have := hsw.2 hnot
    rw [hbridge]
    unfold faceCount
    omega
  · have := hsw.1 hmem
    rw [hbridge]
    unfold faceCount
    omega

private lemma reachable_delEdge_of_diff_face (R : GraphRotationSystem G) {u v : V}
    (huv : G.Adj u v)
    (hnot : (⟨(v, u), huv.symm⟩ : G.Dart) ∉ permOrbitFinset (faceNext R) ⟨(u, v), huv⟩) :
    (G.deleteEdges {s(u, v)}).Reachable u v := by
  let duv : G.Dart := ⟨(u, v), huv⟩
  let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  have hex_p : ∃ p : ℕ, 0 < p ∧ (faceNext R)^[p] duv = duv :=
    (faceNext R).injective.mem_periodicPts duv
  let p := Nat.find hex_p
  have hp : 0 < p ∧ (faceNext R)^[p] duv = duv := Nat.find_spec hex_p
  -- Walk along the rest of the face boundary of `duv` from `v` back to `u` without using `{u, v}`.
  have hwalk : ∀ k : ℕ, 1 ≤ k → k ≤ p →
      (G.deleteEdges {s(u, v)}).Reachable v ((faceNext R)^[k] duv).fst := by
    intro k hk1 hkp
    induction k with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · change (G.deleteEdges {s(u, v)}).Reachable v (faceNext R duv).fst
        rw [faceNext_fst]
      · have hprev := ih hm_pos (by omega)
        let dm := (faceNext R)^[m] duv
        have hdm_ne_duv : dm ≠ duv := fun h => Nat.find_min hex_p (by omega) ⟨hm_pos, h⟩
        have hdm_ne_dvu : dm ≠ dvu := fun h =>
          hnot ((mem_permOrbitFinset_iff (faceNext R) duv dvu).mpr ⟨m, h⟩)
        have hadj_del : (G.deleteEdges {s(u, v)}).Adj dm.fst dm.snd := by
          refine deleteEdge_adj_iff.mpr ⟨dm.adj, fun h => ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hdm_ne_duv (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
          · exact hdm_ne_dvu (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
        have hnext_fst : ((faceNext R)^[m + 1] duv).fst = dm.snd := by
          rw [Function.iterate_succ_apply']
          exact faceNext_fst R dm
        rw [hnext_fst]
        exact hprev.trans hadj_del.reachable
  have hvu := hwalk p hp.left le_rfl
  rw [hp.right] at hvu
  exact hvu.symm

private lemma graphCompCount_delEdge_of_reachable {u v : V}
    (hreach : (G.deleteEdges {s(u, v)}).Reachable u v) :
    graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G := by
  have hle : G.deleteEdges {s(u, v)} ≤ G := fun _ _ h => h.left
  have hreach_iff : ∀ x y : V, (G.deleteEdges {s(u, v)}).Reachable x y ↔ G.Reachable x y := by
    intro x y
    refine ⟨fun h => h.mono hle, fun h => h.map_of_adj_reachable id fun a b hab => ?_⟩
    by_cases hhit : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · rcases hhit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hreach
      · exact hreach.symm
    · exact SimpleGraph.Adj.reachable (deleteEdge_adj_iff.mpr ⟨hab, hhit⟩)
  have hcomp_eq : compFinset (G.deleteEdges {s(u, v)}) = compFinset G := by
    funext x
    ext y
    rw [mem_compFinset_iff_reachable, mem_compFinset_iff_reachable, hreach_iff]
  unfold graphCompCount
  rw [hcomp_eq]

private lemma graphCompCount_delEdge_of_not_reachable {u v : V} (huv : G.Adj u v)
    (hnot : ¬ (G.deleteEdges {s(u, v)}).Reachable u v) :
    graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G + 1 := by
  let G' := G.deleteEdges {s(u, v)}
  have hle : G' ≤ G := fun _ _ h => h.left
  -- Vertices in `u`'s component split into the `G'`-components of `u` and `v`; others are fixed.
  have hsplit : ∀ w : V, G.Reachable u w → G'.Reachable u w ∨ G'.Reachable v w := by
    intro w hw
    refine imp_of_adj hw (P := fun x => G'.Reachable u x ∨ G'.Reachable v x)
      (fun x₁ x₂ hx₁₂ hx₁ => ?_) (Or.inl (SimpleGraph.Reachable.refl u))
    by_cases hhit : (x₁ = u ∧ x₂ = v) ∨ (x₁ = v ∧ x₂ = u)
    · rcases hhit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (SimpleGraph.Reachable.refl _)
      · exact Or.inl (SimpleGraph.Reachable.refl _)
    · have hadj : G'.Adj x₁ x₂ := deleteEdge_adj_iff.mpr ⟨hx₁₂, hhit⟩
      exact hx₁.elim (fun h => Or.inl (h.trans hadj.reachable))
        (fun h => Or.inr (h.trans hadj.reachable))
  have hother : ∀ x : V, ¬ G.Reachable u x → compFinset G' x = compFinset G x := by
    intro x hnx
    ext y
    rw [mem_compFinset_iff_reachable, mem_compFinset_iff_reachable]
    refine ⟨fun h => h.mono hle, fun h => (imp_of_adj h
      (P := fun z => ¬ G.Reachable u z ∧ G'.Reachable x z) (fun a b hab ⟨hna, hxa⟩ => ?_)
      ⟨hnx, SimpleGraph.Reachable.refl _⟩).2⟩
    have hnb : ¬ G.Reachable u b := fun h => hna (h.trans hab.symm.reachable)
    have hne_uv : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
      rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · exact hna (SimpleGraph.Reachable.refl _)
      · exact hna huv.reachable
    exact ⟨hnb, hxa.trans (deleteEdge_adj_iff.mpr ⟨hab, hne_uv⟩).reachable⟩
  -- Express the new component set as `insert Cu' (insert Cv' (S.erase Cu))`.
  let S := (Finset.univ : Finset V).image (compFinset G)
  let S' := (Finset.univ : Finset V).image (compFinset G')
  let Cu := compFinset G u
  let Cu' := compFinset G' u
  let Cv' := compFinset G' v
  have hCu_mem : Cu ∈ S := Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
  have hCu'_ne_Cv' : Cu' ≠ Cv' := fun h => by
    have hv_in : v ∈ Cu' :=
      h ▸ (mem_compFinset_iff_reachable G' v v).mpr (SimpleGraph.Reachable.refl v)
    exact hnot ((mem_compFinset_iff_reachable G' u v).mp hv_in)
  have hCu'_not_rest : Cu' ∉ S.erase Cu := by
    intro hmem
    rcases Finset.mem_erase.mp hmem with ⟨hne, hmemS⟩
    rcases Finset.mem_image.mp hmemS with ⟨x, -, hx⟩
    have hu_in : u ∈ compFinset G x :=
      hx ▸ (mem_compFinset_iff_reachable G' u u).mpr (SimpleGraph.Reachable.refl u)
    exact hne (hx.symm.trans (compFinset_eq_of_reachable
      ((mem_compFinset_iff_reachable G x u).mp hu_in)))
  have hCv'_not_rest : Cv' ∉ S.erase Cu := by
    intro hmem
    rcases Finset.mem_erase.mp hmem with ⟨hne, hmemS⟩
    rcases Finset.mem_image.mp hmemS with ⟨x, -, hx⟩
    have hv_in : v ∈ compFinset G x :=
      hx ▸ (mem_compFinset_iff_reachable G' v v).mpr (SimpleGraph.Reachable.refl v)
    exact hne (hx.symm.trans (compFinset_eq_of_reachable
      (((mem_compFinset_iff_reachable G x v).mp hv_in).trans huv.symm.reachable)))
  have hS'_eq : S' = insert Cu' (insert Cv' (S.erase Cu)) := by
    ext C
    simp only [S', S, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hux : G.Reachable u x
      · rcases hsplit x hux with h1 | h2
        · left
          exact (compFinset_eq_of_reachable h1).symm
        · right
          left
          exact (compFinset_eq_of_reachable h2).symm
      · right
        right
        rw [hother x hux]
        refine ⟨fun heq => hux ?_, x, rfl⟩
        have hx_in : x ∈ Cu :=
          heq ▸ (mem_compFinset_iff_reachable G x x).mpr (SimpleGraph.Reachable.refl x)
        exact (mem_compFinset_iff_reachable G u x).mp hx_in
    · rintro (rfl | rfl | ⟨hne, x, rfl⟩)
      · exact ⟨u, rfl⟩
      · exact ⟨v, rfl⟩
      · have hnx : ¬ G.Reachable u x := fun h => hne (compFinset_eq_of_reachable h.symm)
        exact ⟨x, hother x hnx⟩
  change S'.card = S.card + 1
  rw [hS'_eq, Finset.card_insert_of_notMem (by simp [hCu'_ne_Cv', hCu'_not_rest]),
    Finset.card_insert_of_notMem hCv'_not_rest, Finset.card_erase_add_one hCu_mem]

private lemma euler_induction :
    ∀ k : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (R : GraphRotationSystem G),
      G.edgeFinset.card = k →
      Fintype.card V + faceCount R ≤ G.edgeFinset.card + 2 * graphCompCount G ∧
      Even (G.edgeFinset.card + 2 * graphCompCount G - (Fintype.card V + faceCount R)) := by
  intro k
  induction k with
  | zero =>
    intro G _ R hk0
    -- Base case (`E = 0`): every vertex is isolated, so `F = c = V`.
    have hdart0 : Fintype.card G.Dart = 0 := by
      have h1 := (rotationSystem_basic_and_bridge_laws G).right.right.left
      omega
    have hno_adj : ∀ u v : V, ¬ G.Adj u v := fun u v huv => by
      have hpos : 0 < Fintype.card G.Dart := Fintype.card_pos_iff.mpr ⟨⟨(u, v), huv⟩⟩
      omega
    have horb0 : permOrbitCount (faceNext R) = 0 := by
      have hsub : IsEmpty G.Dart := Fintype.card_eq_zero_iff.mp hdart0
      simp [permOrbitCount]
    have hiso : isoCount G = Fintype.card V := by
      unfold isoCount
      rw [Finset.filter_true_of_mem fun v _ => fun w => hno_adj v w, Finset.card_univ]
    have hcomp : graphCompCount G = Fintype.card V := by
      unfold graphCompCount
      have hsing : compFinset G = fun u : V => ({u} : Finset V) := by
        funext u
        ext v
        rw [mem_compFinset_iff_reachable, Finset.mem_singleton]
        constructor
        · rintro ⟨p⟩
          cases p with
          | nil => rfl
          | cons hab _ => exact absurd hab (hno_adj _ _)
        · rintro rfl
          exact SimpleGraph.Reachable.refl _
      rw [hsing, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
    have hF : faceCount R = Fintype.card V := by
      unfold faceCount
      omega
    rw [hk0, hF, hcomp]
    exact ⟨by omega, ⟨0, by omega⟩⟩
  | succ k ih =>
    intro G _ R hk
    -- Inductive step: delete an arbitrary edge `{u, v}` and split on the face/bridge trichotomy.
    have hdart_pos : 0 < Fintype.card G.Dart := by
      have h1 := (rotationSystem_basic_and_bridge_laws G).right.right.left
      omega
    obtain ⟨d⟩ := Fintype.card_pos_iff.mp hdart_pos
    let u := d.fst
    let v := d.snd
    have huv : G.Adj u v := d.adj
    let G' := G.deleteEdges {s(u, v)}
    let R' := deleteEdgeRot R huv
    have hedge : G'.edgeFinset.card + 1 = G.edgeFinset.card := graphEdgeCount_delEdgeGraph huv
    have ⟨hle', hev'⟩ := ih G' R' (by omega)
    have hfc := faceCount_deleteEdgeRot_cases R huv
    by_cases hsame : (⟨(v, u), huv.symm⟩ : G.Dart) ∈ permOrbitFinset (faceNext R) ⟨(u, v), huv⟩
    · have hF : faceCount R' = faceCount R + 1 := hfc.right hsame
      by_cases hreach : G'.Reachable u v
      · have hC : graphCompCount G' = graphCompCount G :=
          graphCompCount_delEdge_of_reachable hreach
        obtain ⟨m, hm⟩ := hev'
        refine ⟨by omega, ⟨m + 1, ?_⟩⟩
        omega
      · have hC : graphCompCount G' = graphCompCount G + 1 :=
          graphCompCount_delEdge_of_not_reachable huv hreach
        obtain ⟨m, hm⟩ := hev'
        refine ⟨by omega, ⟨m, ?_⟩⟩
        omega
    · have hF : faceCount R' + 1 = faceCount R := hfc.left hsame
      have hreach : G'.Reachable u v := reachable_delEdge_of_diff_face R huv hsame
      have hC : graphCompCount G' = graphCompCount G :=
        graphCompCount_delEdge_of_reachable hreach
      obtain ⟨m, hm⟩ := hev'
      refine ⟨by omega, ⟨m, ?_⟩⟩
      omega

/-- Every connected component of `G` contains either an isolated vertex or an entire face orbit of
`R`, so `graphCompCount G ≤ faceCount R`. -/
private lemma graphCompCount_le_faceCount (R : GraphRotationSystem G) :
    graphCompCount G ≤ faceCount R := by
  classical
  have hC_sub : ∀ C ∈ (Finset.univ : Finset V).image (compFinset G),
      (∃ v ∈ C, ∀ w : V, ¬ G.Adj v w) ∨
      (∃ O ∈ dartFaceSet R, ∀ d ∈ O, d.fst ∈ C) := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨u, -, rfl⟩
    by_cases hiso : ∀ w : V, ¬ G.Adj u w
    · exact Or.inl ⟨u, (mem_compFinset_iff_reachable G u u).mpr (SimpleGraph.Reachable.refl u),
        hiso⟩
    · push Not at hiso
      obtain ⟨w, huw⟩ := hiso
      let d₀ : G.Dart := ⟨(u, w), huw⟩
      refine Or.inr ⟨permOrbitFinset (faceNext R) d₀,
        Finset.mem_image.mpr ⟨d₀, Finset.mem_univ _, rfl⟩, fun d hd => ?_⟩
      obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff (faceNext R) d₀ d).mp hd
      clear hd
      rw [mem_compFinset_iff_reachable]
      induction k with
      | zero => exact SimpleGraph.Reachable.refl u
      | succ m ih =>
        rw [Function.iterate_succ_apply', faceNext_fst]
        exact ih.trans ((faceNext R)^[m] d₀).adj.reachable
  -- Map each dart face or isolated vertex to the connected component containing it.
  let isoSet := Finset.univ.filter fun v : V => ∀ w : V, ¬ G.Adj v w
  let compSet := (Finset.univ : Finset V).image (compFinset G)
  let f_map : Finset G.Dart ⊕ V → Finset V := fun s =>
    match s with
    | Sum.inl O =>
      if hne : O.Nonempty then compFinset G (Classical.choose hne).fst else ∅
    | Sum.inr v => compFinset G v
  have hsurj : compSet ⊆ (Finset.disjSum (dartFaceSet R) isoSet).image f_map := by
    intro C hC
    rcases hC_sub C hC with ⟨v, hvC, hviso⟩ | ⟨O, hO, hOsub⟩
    · refine Finset.mem_image.mpr ⟨Sum.inr v,
        Finset.mem_disjSum.mpr (Or.inr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hviso⟩,
          rfl⟩), ?_⟩
      rcases Finset.mem_image.mp hC with ⟨u, -, rfl⟩
      exact (compFinset_eq_of_reachable ((mem_compFinset_iff_reachable G u v).mp hvC)).symm
    · rcases Finset.mem_image.mp hO with ⟨d₀, -, rfl⟩
      have hne : (permOrbitFinset (faceNext R) d₀).Nonempty :=
        ⟨d₀, mem_permOrbitFinset_self _ _⟩
      refine Finset.mem_image.mpr ⟨Sum.inl (permOrbitFinset (faceNext R) d₀),
        Finset.mem_disjSum.mpr (Or.inl ⟨permOrbitFinset (faceNext R) d₀, hO, rfl⟩), ?_⟩
      simp only [f_map, dite_eq_left hne]
      have hd'_inC : (Classical.choose hne).fst ∈ C :=
        hOsub (Classical.choose hne) (Classical.choose_spec hne)
      rcases Finset.mem_image.mp hC with ⟨u, -, rfl⟩
      exact (compFinset_eq_of_reachable ((mem_compFinset_iff_reachable G u _).mp hd'_inC)).symm
  have hle_card := (Finset.card_le_card hsurj).trans Finset.card_image_le
  rw [Finset.card_disjSum] at hle_card
  exact hle_card

/-- Combinatorial Euler–Poincaré identity, edge-deletion trichotomy (bridge / face merge / handle
cut), genus monotonicity, and empty/edgeless/forest genus-`0` laws for ALL finite simple graphs. -/
theorem euler_poincare_and_deleteEdge_laws (R : GraphRotationSystem G) :
    Fintype.card V + faceCount R ≤ G.edgeFinset.card + 2 * graphCompCount G ∧
    Even (G.edgeFinset.card + 2 * graphCompCount G - (Fintype.card V + faceCount R)) ∧
    Fintype.card V + faceCount R + 2 * eulerGenus R = G.edgeFinset.card + 2 * graphCompCount G ∧
    (∀ {u v : V} (huv : G.Adj u v),
      (G.deleteEdges {s(u, v)}).edgeFinset.card + 1 = G.edgeFinset.card ∧
      eulerGenus (deleteEdgeRot R huv) ≤ eulerGenus R ∧
      ((¬ (G.deleteEdges {s(u, v)}).Reachable u v ∧
          graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G + 1 ∧
          faceCount (deleteEdgeRot R huv) = faceCount R + 1 ∧
          eulerGenus (deleteEdgeRot R huv) = eulerGenus R) ∨
        ((G.deleteEdges {s(u, v)}).Reachable u v ∧
          graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G ∧
          ((faceCount (deleteEdgeRot R huv) + 1 = faceCount R ∧
              eulerGenus (deleteEdgeRot R huv) = eulerGenus R) ∨
            (faceCount (deleteEdgeRot R huv) = faceCount R + 1 ∧
              eulerGenus (deleteEdgeRot R huv) + 1 = eulerGenus R))))) ∧
    (G.edgeFinset.card + graphCompCount G = Fintype.card V →
      faceCount R = graphCompCount G ∧ eulerGenus R = 0) := by
  have ⟨hle, hev⟩ := euler_induction G.edgeFinset.card G R rfl
  have heuler : Fintype.card V + faceCount R + 2 * eulerGenus R =
      G.edgeFinset.card + 2 * graphCompCount G := by
    obtain ⟨m, hm⟩ := hev
    unfold eulerGenus
    omega
  refine ⟨hle, hev, heuler, ?_, ?_⟩
  · -- Edge-deletion trichotomy: bridge, face merge, or handle cut.
    intro u v huv
    have hedge : (G.deleteEdges {s(u, v)}).edgeFinset.card + 1 = G.edgeFinset.card :=
      graphEdgeCount_delEdgeGraph huv
    have ⟨hle', hev'⟩ :=
      euler_induction (G.deleteEdges {s(u, v)}).edgeFinset.card (G.deleteEdges {s(u, v)})
        (deleteEdgeRot R huv) rfl
    have heuler' : Fintype.card V + faceCount (deleteEdgeRot R huv) +
        2 * eulerGenus (deleteEdgeRot R huv) =
        (G.deleteEdges {s(u, v)}).edgeFinset.card +
          2 * graphCompCount (G.deleteEdges {s(u, v)}) := by
      obtain ⟨m, hm⟩ := hev'
      unfold eulerGenus
      omega
    have hfc := faceCount_deleteEdgeRot_cases R huv
    by_cases hsame : (⟨(v, u), huv.symm⟩ : G.Dart) ∈ permOrbitFinset (faceNext R) ⟨(u, v), huv⟩
    · have hF : faceCount (deleteEdgeRot R huv) = faceCount R + 1 := hfc.right hsame
      by_cases hreach : (G.deleteEdges {s(u, v)}).Reachable u v
      · have hC : graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G :=
          graphCompCount_delEdge_of_reachable hreach
        refine ⟨hedge, by omega, Or.inr ⟨hreach, hC, Or.inr ⟨hF, by omega⟩⟩⟩
      · have hC : graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G + 1 :=
          graphCompCount_delEdge_of_not_reachable huv hreach
        refine ⟨hedge, by omega, Or.inl ⟨hreach, hC, hF, by omega⟩⟩
    · have hF : faceCount (deleteEdgeRot R huv) + 1 = faceCount R := hfc.left hsame
      have hreach : (G.deleteEdges {s(u, v)}).Reachable u v :=
        reachable_delEdge_of_diff_face R huv hsame
      have hC : graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G :=
        graphCompCount_delEdge_of_reachable hreach
      refine ⟨hedge, by omega, Or.inr ⟨hreach, hC, Or.inl ⟨hF, by omega⟩⟩⟩
  · -- Forest law: `E + c = V` forces `F = c` and `g = 0`.
    intro hforest
    have hge : graphCompCount G ≤ faceCount R := graphCompCount_le_faceCount R
    exact ⟨by omega, by omega⟩

end DeleteEdgeAndEuler

end Cslib.Combinatorics.PlanarAndRotationSystems
