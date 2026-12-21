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
  have hsplice : ∀ {α : Type u} [DecidableEq α] (f : α → V) (σ : Equiv.Perm α) (x : α),
      (∀ z, f (σ z) = f z) → ∀ z, f (splicePerm σ x z) = f z := by
    intro α _ f σ x h z
    rcases eq_or_ne z x with rfl | hz
    · rw [splicePerm_self]
    · rw [splicePerm_apply_of_ne σ hz]
      split_ifs with hhit
      · rw [h, ← hhit, h]
      · exact h z
  exact hsplice (fun w => w.val.fst) (spliceRestrict R.rot ⟨(u, v), huv⟩) _
    (fun w => hsplice (fun z => z.fst) R.rot _ R.rot_fst w.val) (dartDelTwoEquiv huv d)

private lemma deleteEdgeRot_rot_single_orbit (R : GraphRotationSystem G) {u v : V} (huv : G.Adj u v)
    (d₁ d₂ : (G.deleteEdges {s(u, v)}).Dart) (hfst : d₁.fst = d₂.fst) :
    d₂ ∈ permOrbitFinset
      ((dartDelTwoEquiv huv).symm.permCongr
        (spliceRestrict (spliceRestrict R.rot ⟨(u, v), huv⟩)
          ⟨⟨(v, u), huv.symm⟩, (edgeDartNe huv).symm⟩)) d₁ := by
  let e := dartDelTwoEquiv huv
  have hmem_sr : ∀ {α : Type u} [Fintype α] [DecidableEq α] (ψ : Equiv.Perm α) (x : α)
      (a b : {z : α // z ≠ x}),
      b ∈ permOrbitFinset (spliceRestrict ψ x) a ↔ b.val ∈ permOrbitFinset ψ a.val := by
    intro α _ _ ψ x a b
    rw [← Subtype.val_injective.mem_finset_image, permOrbitFinset_spliceRestrict, Finset.mem_erase]
    exact and_iff_right b.property
  have hpc := permOrbitFinset_permCongr e.symm
    (spliceRestrict (spliceRestrict R.rot ⟨(u, v), huv⟩)
      ⟨⟨(v, u), huv.symm⟩, (edgeDartNe huv).symm⟩) (e d₁)
  rw [Equiv.symm_apply_apply] at hpc
  rw [hpc, ← e.symm_apply_apply d₂, e.symm.injective.mem_finset_image, hmem_sr, hmem_sr]
  exact R.rot_single_orbit _ _ hfst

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

private lemma faceMid_splice_eval (R : GraphRotationSystem G) {u v : V} (huv : G.Adj u v) :
    let duv : G.Dart := ⟨(u, v), huv⟩
    let dvu : G.Dart := ⟨(v, u), huv.symm⟩
    let φmid := faceNext R * Equiv.swap duv dvu
    φmid duv = R.rot duv ∧
    R.rot dvu ≠ duv ∧
    (spliceRestrict φmid duv ⟨dvu, (edgeDartNe huv).symm⟩).val = R.rot dvu := by
  intro duv dvu φmid
  have h1 : φmid duv = R.rot duv :=
    congrArg R.rot (congrArg SimpleGraph.Dart.symm (Equiv.swap_apply_left duv dvu))
  have h2 : φmid dvu = R.rot dvu :=
    congrArg R.rot (congrArg SimpleGraph.Dart.symm (Equiv.swap_apply_right duv dvu))
  have hne : R.rot dvu ≠ duv := fun h =>
    G.ne_of_adj huv ((R.rot_fst dvu).symm.trans (congrArg (·.fst) h)).symm
  refine ⟨h1, hne, ?_⟩
  change splicePerm φmid duv dvu = R.rot dvu
  rw [splicePerm_apply_of_ne φmid (edgeDartNe huv).symm, h2, ite_eq_right hne]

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
  let φmid : Equiv.Perm G.Dart := faceNext R * Equiv.swap duv dvu
  let φ₁ := spliceRestrict φmid duv
  obtain ⟨hφmid_duv, hrot_dvu_ne_duv, hφ₁_dvu⟩ := faceMid_splice_eval R huv
  have hρ₁_dvu : (spliceRestrict R.rot duv ⟨dvu, hne_d.symm⟩).val = R.rot dvu := by
    change splicePerm R.rot duv dvu = R.rot dvu
    rw [splicePerm_apply_of_ne R.rot hne_d.symm, ite_eq_right hrot_dvu_ne_duv]
  refine Equiv.ext fun d => SimpleGraph.Dart.ext _ _ ?_
  let x : G.Dart := (dartDelTwoEquiv huv d).val.val
  have hx_ne_duv : x ≠ duv := (dartDelTwoEquiv huv d).val.property
  have hx_ne_dvu : x ≠ dvu := fun h => (dartDelTwoEquiv huv d).property (Subtype.ext h)
  have hrx_ne_duv : x.symm ≠ duv := fun h =>
    hx_ne_dvu ((SimpleGraph.Dart.symm_symm x).symm.trans (congrArg SimpleGraph.Dart.symm h))
  have hrx_ne_dvu : x.symm ≠ dvu := fun h =>
    hx_ne_duv ((SimpleGraph.Dart.symm_symm x).symm.trans (congrArg SimpleGraph.Dart.symm h))
  have hφmid_x : φmid x = R.rot x.symm :=
    congrArg R.rot (congrArg SimpleGraph.Dart.symm
      (Equiv.swap_apply_of_ne_of_ne hx_ne_duv hx_ne_dvu))
  have heq_sub : φ₁ ⟨x, hx_ne_duv⟩ = spliceRestrict R.rot duv ⟨x.symm, hrx_ne_duv⟩ := by
    apply Subtype.ext
    change splicePerm φmid duv x = splicePerm R.rot duv x.symm
    rw [splicePerm_apply_of_ne φmid hx_ne_duv, splicePerm_apply_of_ne R.rot hrx_ne_duv,
      hφmid_x, hφmid_duv]
  change (splicePerm (spliceRestrict R.rot duv) ⟨dvu, hne_d.symm⟩ ⟨x.symm, hrx_ne_duv⟩).val.toProd =
    (splicePerm φ₁ ⟨dvu, hne_d.symm⟩ ⟨x, hx_ne_duv⟩).val.toProd
  congr 2
  rw [splicePerm_apply_of_ne _ (mt (congrArg Subtype.val) hrx_ne_dvu),
    splicePerm_apply_of_ne _ (mt (congrArg Subtype.val) hx_ne_dvu), heq_sub]
  split_ifs
  · exact Subtype.ext (hρ₁_dvu.trans hφ₁_dvu.symm)
  · rfl

lemma graphEdgeCount_delEdgeGraph {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).edgeFinset.card + 1 = G.edgeFinset.card := by
  have heq : (G.deleteEdges {s(u, v)}).edgeFinset = G.edgeFinset.erase s(u, v) := by
    ext e
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, and_comm]
  rw [heq, Finset.card_erase_add_one (SimpleGraph.mem_edgeFinset.mpr huv)]

private lemma isoCount_delEdgeGraph (R : GraphRotationSystem G) {u v : V} (huv : G.Adj u v) :
    isoCount (G.deleteEdges {s(u, v)}) =
      isoCount G +
        (if R.rot ⟨(u, v), huv⟩ = ⟨(u, v), huv⟩ then 1 else 0) +
        (if R.rot ⟨(v, u), huv.symm⟩ = ⟨(v, u), huv.symm⟩ then 1 else 0) := by
  let duv : G.Dart := ⟨(u, v), huv⟩
  let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  let G' := G.deleteEdges {s(u, v)}
  have hrot_fix : ∀ {a b : V} (hab : G.Adj a b),
      R.rot ⟨(a, b), hab⟩ = ⟨(a, b), hab⟩ ↔ ∀ w, ¬ (G.deleteEdges {s(a, b)}).Adj a w := by
    intro a b hab
    let dab : G.Dart := ⟨(a, b), hab⟩
    refine ⟨fun hfix w hw => ?_, fun hiso => ?_⟩
    · obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff R.rot dab ⟨(a, w), hw.1⟩).mp
        (R.rot_single_orbit dab _ rfl)
      rw [Function.iterate_fixed hfix k] at hk
      exact (deleteEdge_adj_iff.mp hw).2 (Or.inl ⟨rfl, (congrArg (·.snd) hk).symm⟩)
    · have hfst : (R.rot dab).fst = a := R.rot_fst dab
      have hwb : (R.rot dab).snd = b := by
        by_contra hne
        exact hiso (R.rot dab).snd (deleteEdge_adj_iff.mpr ⟨hfst ▸ (R.rot dab).adj, by
          rintro (⟨-, h2⟩ | ⟨h1, -⟩)
          · exact hne h2
          · exact G.ne_of_adj hab h1⟩)
      exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst hwb)
  have hu_iff : R.rot duv = duv ↔ ∀ w, ¬ G'.Adj u w := hrot_fix huv
  have hv_iff : R.rot dvu = dvu ↔ ∀ w, ¬ G'.Adj v w := by
    simpa only [G', Sym2.eq_swap] using hrot_fix huv.symm
  let I := Finset.univ.filter fun x : V => ∀ w, ¬ G.Adj x w
  let I' := Finset.univ.filter fun x : V => ∀ w, ¬ G'.Adj x w
  have hdiff : I' \ I = ({u, v} : Finset V).filter (fun x => ∀ w, ¬ G'.Adj x w) := by
    ext x
    simp only [I', I, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_forall, not_not]
    refine ⟨fun ⟨hx', w, hxw⟩ => ?_, fun ⟨hxv, hx'⟩ => ?_⟩
    · by_contra h
      exact hx' w (deleteEdge_adj_iff.mpr ⟨hxw, by tauto⟩)
    · rcases hxv with rfl | rfl
      · exact ⟨hx', v, huv⟩
      · exact ⟨hx', u, huv.symm⟩
  have hcard : (I' \ I).card = (if R.rot duv = duv then 1 else 0) +
      (if R.rot dvu = dvu then 1 else 0) := by
    rw [hdiff, Finset.card_filter, Finset.sum_pair (G.ne_of_adj huv),
      if_congr hu_iff.symm rfl rfl, if_congr hv_iff.symm rfl rfl]
  have hsub : I ⊆ I' := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => (Finset.mem_filter.mp hx).2 w hw.1⟩
  have := Finset.card_sdiff_add_card_eq_card hsub
  dsimp only [duv, dvu] at hcard
  change I'.card = I.card + _ + _
  omega

/-- Deleting an edge decreases `faceCount` by `1` when its two opposite darts lie in distinct faces,
and increases `faceCount` by `1` when they lie in the same face. -/
lemma faceCount_deleteEdgeRot_cases (R : GraphRotationSystem G) {u v : V} (huv : G.Adj u v) :
    ((⟨(v, u), huv.symm⟩ : G.Dart) ∉ permOrbitFinset (faceNext R) ⟨(u, v), huv⟩ →
      faceCount (deleteEdgeRot R huv) + 1 = faceCount R) ∧
    ((⟨(v, u), huv.symm⟩ : G.Dart) ∈ permOrbitFinset (faceNext R) ⟨(u, v), huv⟩ →
      faceCount (deleteEdgeRot R huv) = faceCount R + 1) := by
  let duv : G.Dart := ⟨(u, v), huv⟩
  let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  let φmid := faceNext R * Equiv.swap duv dvu
  let φ₁ := spliceRestrict φmid duv
  obtain ⟨hφmid_duv, -, hφ₁_dvu⟩ := faceMid_splice_eval R huv
  have hs1 := permOrbitCount_spliceRestrict φmid duv
  have hs2 := permOrbitCount_spliceRestrict φ₁ ⟨dvu, (edgeDartNe huv).symm⟩
  have hfix2 : (φ₁ ⟨dvu, (edgeDartNe huv).symm⟩ = ⟨dvu, (edgeDartNe huv).symm⟩) ↔
      R.rot dvu = dvu :=
    ⟨fun h => hφ₁_dvu.symm.trans (congrArg Subtype.val h), fun h => Subtype.ext (hφ₁_dvu.trans h)⟩
  rw [hφmid_duv] at hs1
  rw [if_congr hfix2 rfl rfl] at hs2
  have hcnt : permOrbitCount (faceNext (deleteEdgeRot R huv)) =
      permOrbitCount (spliceTwoRestrict φmid (edgeDartNe huv)) := by
    rw [faceNext_deleteEdgeRot_eq R huv, permOrbitCount_permCongr]
  have hiso := isoCount_delEdgeGraph R huv
  have hsw := Equiv.Perm.CycleSurgery.card_orbits_mul_swap (faceNext R) duv dvu (edgeDartNe huv)
  simp only [← permOrbitCount_eq_card_quotient, ← mem_permOrbitFinset_iff_sameCycle] at hsw
  have hbridge : faceCount (deleteEdgeRot R huv) = permOrbitCount φmid + isoCount G := by
    unfold faceCount
    rw [hcnt, hiso]
    dsimp only [spliceTwoRestrict, φ₁, duv, dvu] at hs1 hs2 ⊢
    omega
  have hF : faceCount R = permOrbitCount (faceNext R) + isoCount G := rfl
  dsimp only [φmid, duv, dvu] at hbridge hsw
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hsw.2 h
    omega
  · have := hsw.1 h
    omega

private lemma reachable_delEdge_of_diff_face (R : GraphRotationSystem G) {u v : V}
    (huv : G.Adj u v)
    (hnot : (⟨(v, u), huv.symm⟩ : G.Dart) ∉ permOrbitFinset (faceNext R) ⟨(u, v), huv⟩) :
    (G.deleteEdges {s(u, v)}).Reachable u v := by
  let duv : G.Dart := ⟨(u, v), huv⟩
  let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  let p := Function.minimalPeriod (faceNext R) duv
  have hp_pos : 0 < p :=
    Function.minimalPeriod_pos_of_mem_periodicPts ((faceNext R).injective.mem_periodicPts duv)
  have hwalk : ∀ k < p, (G.deleteEdges {s(u, v)}).Reachable v ((faceNext R)^[k + 1] duv).fst := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Function.iterate_one, faceNext_fst]
    | succ m ih =>
      intro hm
      let dm := (faceNext R)^[m + 1] duv
      have hne_u : dm ≠ duv := fun h =>
        absurd (Function.IsPeriodicPt.minimalPeriod_le (Nat.succ_pos m) h) (by omega)
      have hne_v : dm ≠ dvu := fun h =>
        hnot ((mem_permOrbitFinset_iff (faceNext R) duv dvu).mpr ⟨m + 1, h⟩)
      have hadj : (G.deleteEdges {s(u, v)}).Adj dm.fst dm.snd :=
        deleteEdge_adj_iff.mpr ⟨dm.adj, by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hne_u (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
          · exact hne_v (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))⟩
      rw [Function.iterate_succ_apply', faceNext_fst]
      exact (ih (by omega)).trans hadj.reachable
  have hvu := hwalk (p - 1) (by omega)
  rw [Nat.sub_add_cancel hp_pos, Function.iterate_minimalPeriod] at hvu
  exact hvu.symm

private lemma graphCompCount_delEdge_of_reachable {u v : V}
    (hreach : (G.deleteEdges {s(u, v)}).Reachable u v) :
    graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G := by
  have hcomp : compFinset (G.deleteEdges {s(u, v)}) = compFinset G := by
    funext x
    ext y
    rw [mem_compFinset_iff_reachable, mem_compFinset_iff_reachable]
    refine ⟨fun h => h.mono (SimpleGraph.deleteEdges_le {s(u, v)}),
      fun h => h.map_of_adj_reachable id fun a b hab => ?_⟩
    by_cases hhit : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · rcases hhit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hreach; exact hreach.symm]
    · exact (deleteEdge_adj_iff.mpr ⟨hab, hhit⟩).reachable
  simp only [graphCompCount, hcomp]

private lemma graphCompCount_delEdge_of_not_reachable {u v : V} (huv : G.Adj u v)
    (hnot : ¬ (G.deleteEdges {s(u, v)}).Reachable u v) :
    graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G + 1 := by
  let G' := G.deleteEdges {s(u, v)}
  have hsplit : ∀ w, G.Reachable u w → G'.Reachable u w ∨ G'.Reachable v w := fun w hw =>
    imp_of_adj hw (P := fun x => G'.Reachable u x ∨ G'.Reachable v x) (fun a b hab ha => by
      by_cases hhit : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      · rcases hhit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr .rfl; exact Or.inl .rfl]
      · exact ha.imp (·.trans (deleteEdge_adj_iff.mpr ⟨hab, hhit⟩).reachable)
          (·.trans (deleteEdge_adj_iff.mpr ⟨hab, hhit⟩).reachable)) (Or.inl .rfl)
  have hother : ∀ x, ¬ G.Reachable u x → compFinset G' x = compFinset G x := fun x hnx => by
    ext y
    rw [mem_compFinset_iff_reachable, mem_compFinset_iff_reachable]
    refine ⟨fun h => h.mono (SimpleGraph.deleteEdges_le {s(u, v)}), fun h => (imp_of_adj h
      (P := fun z => ¬ G.Reachable u z ∧ G'.Reachable x z) (fun a b hab ⟨hna, hxa⟩ =>
        ⟨fun hb => hna (hb.trans hab.symm.reachable), hxa.trans (deleteEdge_adj_iff.mpr ⟨hab, by
          rintro (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> [exact hna .rfl; exact hna huv.reachable]⟩).reachable⟩)
      ⟨hnx, .rfl⟩).2⟩
  let S := (Finset.univ : Finset V).image (compFinset G)
  let S' := (Finset.univ : Finset V).image (compFinset G')
  let Cu := compFinset G u
  have hCu'_ne_Cv' : compFinset G' u ≠ compFinset G' v := fun h =>
    hnot ((mem_compFinset_iff_reachable G' u v).mp
      (h ▸ (mem_compFinset_iff_reachable G' v v).mpr .rfl))
  have hnot_rest : ∀ y, G.Reachable u y → compFinset G' y ∉ S.erase Cu := by
    intro y huy hmem
    rcases Finset.mem_erase.mp hmem with ⟨hne, hS⟩
    rcases Finset.mem_image.mp hS with ⟨x, -, hx⟩
    have hy : y ∈ compFinset G x := hx ▸ (mem_compFinset_iff_reachable G' y y).mpr .rfl
    exact hne (hx.symm.trans (compFinset_eq_of_reachable
      (((mem_compFinset_iff_reachable G x y).mp hy).trans huy.symm)))
  have hS'_eq : S' = insert (compFinset G' u) (insert (compFinset G' v) (S.erase Cu)) := by
    ext C
    simp only [S', S, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      by_cases hux : G.Reachable u x
      · rcases hsplit x hux with h | h
        · exact Or.inl (compFinset_eq_of_reachable h).symm
        · exact Or.inr (Or.inl (compFinset_eq_of_reachable h).symm)
      · exact Or.inr (Or.inr ⟨fun heq => hux ((mem_compFinset_iff_reachable G u x).mp
          (show x ∈ Cu from heq ▸ (mem_compFinset_iff_reachable G' x x).mpr .rfl)),
          x, (hother x hux).symm⟩)
    · rintro (rfl | rfl | ⟨hne, x, rfl⟩)
      · exact ⟨u, rfl⟩
      · exact ⟨v, rfl⟩
      · exact ⟨x, hother x fun h => hne (compFinset_eq_of_reachable h.symm)⟩
  change S'.card = S.card + 1
  rw [hS'_eq, Finset.card_insert_of_notMem (by simp [hCu'_ne_Cv', hnot_rest u .rfl]),
    Finset.card_insert_of_notMem (hnot_rest v huv.reachable),
    Finset.card_erase_add_one (Finset.mem_image_of_mem _ (Finset.mem_univ u))]

private lemma deleteEdge_trichotomy (R : GraphRotationSystem G) {u v : V} (huv : G.Adj u v) :
    (¬ (G.deleteEdges {s(u, v)}).Reachable u v ∧
      graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G + 1 ∧
      faceCount (deleteEdgeRot R huv) = faceCount R + 1) ∨
    ((G.deleteEdges {s(u, v)}).Reachable u v ∧
      graphCompCount (G.deleteEdges {s(u, v)}) = graphCompCount G ∧
      (faceCount (deleteEdgeRot R huv) + 1 = faceCount R ∨
        faceCount (deleteEdgeRot R huv) = faceCount R + 1)) := by
  have hfc := faceCount_deleteEdgeRot_cases R huv
  by_cases hsame : (⟨(v, u), huv.symm⟩ : G.Dart) ∈ permOrbitFinset (faceNext R) ⟨(u, v), huv⟩
  · by_cases hreach : (G.deleteEdges {s(u, v)}).Reachable u v
    · exact Or.inr ⟨hreach, graphCompCount_delEdge_of_reachable hreach, Or.inr (hfc.2 hsame)⟩
    · exact Or.inl ⟨hreach, graphCompCount_delEdge_of_not_reachable huv hreach, hfc.2 hsame⟩
  · have hreach := reachable_delEdge_of_diff_face R huv hsame
    exact Or.inr ⟨hreach, graphCompCount_delEdge_of_reachable hreach, Or.inl (hfc.1 hsame)⟩

private lemma euler_induction :
    ∀ k : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (R : GraphRotationSystem G),
      G.edgeFinset.card = k →
      Fintype.card V + faceCount R ≤ G.edgeFinset.card + 2 * graphCompCount G ∧
      Even (G.edgeFinset.card + 2 * graphCompCount G - (Fintype.card V + faceCount R)) := by
  intro k
  induction k with
  | zero =>
    intro G _ R hk0
    have hno_adj : ∀ u v : V, ¬ G.Adj u v := fun u v huv =>
      Finset.notMem_empty s(u, v) (Finset.card_eq_zero.mp hk0 ▸ SimpleGraph.mem_edgeFinset.mpr huv)
    have : IsEmpty G.Dart := ⟨fun d => hno_adj _ _ d.adj⟩
    have horb0 : permOrbitCount (faceNext R) = 0 := by simp [permOrbitCount]
    have hiso : isoCount G = Fintype.card V := by
      unfold isoCount
      rw [Finset.filter_true_of_mem fun v _ => hno_adj v, Finset.card_univ]
    have hsing : compFinset G = fun u : V => ({u} : Finset V) := by
      funext u
      ext v
      rw [mem_compFinset_iff_reachable, Finset.mem_singleton]
      refine ⟨fun ⟨p⟩ => ?_, fun h => h ▸ .rfl⟩
      cases p with
      | nil => rfl
      | cons hab _ => exact absurd hab (hno_adj _ _)
    have hcomp : graphCompCount G = Fintype.card V := by
      simp [graphCompCount, hsing, Finset.card_image_of_injective _ Finset.singleton_injective]
    have hF : faceCount R = Fintype.card V := by
      unfold faceCount
      omega
    rw [hk0, hF, hcomp]
    exact ⟨by omega, ⟨0, by omega⟩⟩
  | succ k ih =>
    intro G _ R hk
    have hpos : 0 < Fintype.card G.Dart := by
      have := (rotationSystem_basic_and_bridge_laws G).2.2.1
      omega
    obtain ⟨d⟩ := Fintype.card_pos_iff.mp hpos
    have hedge := graphEdgeCount_delEdgeGraph d.adj
    obtain ⟨hle', m, hm⟩ := ih _ (deleteEdgeRot R d.adj) (by omega)
    rcases deleteEdge_trichotomy R d.adj with ⟨-, hC, hF⟩ | ⟨-, hC, hF | hF⟩
    · exact ⟨by omega, ⟨m, by omega⟩⟩
    · exact ⟨by omega, ⟨m, by omega⟩⟩
    · exact ⟨by omega, ⟨m + 1, by omega⟩⟩

/-- Every connected component of `G` contains either an isolated vertex or an entire face orbit of
`R`, so `graphCompCount G ≤ faceCount R`. -/
private lemma graphCompCount_le_faceCount (R : GraphRotationSystem G) :
    graphCompCount G ≤ faceCount R := by
  classical
  let isoSet := Finset.univ.filter fun v : V => ∀ w : V, ¬ G.Adj v w
  let f : Finset G.Dart ⊕ V → Finset V
    | .inl O => if h : O.Nonempty then compFinset G (Classical.choose h).fst else ∅
    | .inr v => compFinset G v
  have hreach_orb : ∀ (d₀ : G.Dart) (k : ℕ), G.Reachable d₀.fst ((faceNext R)^[k] d₀).fst := by
    intro d₀ k
    induction k with
    | zero => exact .rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', faceNext_fst]
      exact ih.trans ((faceNext R)^[m] d₀).adj.reachable
  have hsurj : (Finset.univ : Finset V).image (compFinset G) ⊆
      (Finset.disjSum (dartFaceSet R) isoSet).image f := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨u, -, rfl⟩
    by_cases hiso : ∀ w : V, ¬ G.Adj u w
    · exact Finset.mem_image.mpr ⟨.inr u, Finset.mem_disjSum.mpr
        (Or.inr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiso⟩, rfl⟩), rfl⟩
    · push Not at hiso
      obtain ⟨w, huw⟩ := hiso
      let d₀ : G.Dart := ⟨(u, w), huw⟩
      let O := permOrbitFinset (faceNext R) d₀
      have hne : O.Nonempty := ⟨d₀, mem_permOrbitFinset_self _ _⟩
      obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff _ d₀ _).mp (Classical.choose_spec hne)
      refine Finset.mem_image.mpr ⟨.inl O, Finset.mem_disjSum.mpr
        (Or.inl ⟨O, Finset.mem_image_of_mem _ (Finset.mem_univ d₀), rfl⟩), ?_⟩
      simp only [f, dite_eq_left hne]
      exact compFinset_eq_of_reachable (hk ▸ hreach_orb d₀ k).symm
  have hle := (Finset.card_le_card hsurj).trans Finset.card_image_le
  rw [Finset.card_disjSum] at hle
  exact hle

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
  have heuler_of : ∀ {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G),
      Fintype.card V + faceCount R ≤ G.edgeFinset.card + 2 * graphCompCount G ∧
      Even (G.edgeFinset.card + 2 * graphCompCount G - (Fintype.card V + faceCount R)) ∧
      Fintype.card V + faceCount R + 2 * eulerGenus R =
      G.edgeFinset.card + 2 * graphCompCount G := by
    intro G _ R
    obtain ⟨hle, m, hm⟩ := euler_induction G.edgeFinset.card G R rfl
    exact ⟨hle, ⟨m, hm⟩, by dsimp only [eulerGenus]; omega⟩
  obtain ⟨hle, hev, heuler⟩ := heuler_of R
  refine ⟨hle, hev, heuler, fun huv => ?_, fun hforest => ?_⟩
  · have hedge := graphEdgeCount_delEdgeGraph huv
    have heuler' := (heuler_of (deleteEdgeRot R huv)).2.2
    rcases deleteEdge_trichotomy R huv with ⟨hnr, hC, hF⟩ | ⟨hr, hC, hF | hF⟩
    · exact ⟨hedge, by omega, Or.inl ⟨hnr, hC, hF, by omega⟩⟩
    · exact ⟨hedge, by omega, Or.inr ⟨hr, hC, Or.inl ⟨hF, by omega⟩⟩⟩
    · exact ⟨hedge, by omega, Or.inr ⟨hr, hC, Or.inr ⟨hF, by omega⟩⟩⟩
  · have := graphCompCount_le_faceCount R
    exact ⟨by omega, by omega⟩

end DeleteEdgeAndEuler

end Cslib.Combinatorics.PlanarAndRotationSystems
