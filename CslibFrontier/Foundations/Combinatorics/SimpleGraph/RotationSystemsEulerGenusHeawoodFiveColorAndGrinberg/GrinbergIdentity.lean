/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.RotationSystems
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.EulerPoincare
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.PlanarGenusBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Lemma

/-!
# E. J. Grinberg's (1968) Planar Hamiltonian Face-Partition Identity

Proves Grinberg's necessary condition for a connected finite simple planar map `(G, R)` to be
Hamiltonian: any Hamiltonian cycle partitions `dartFaceSet R` into two nonempty disjoint face
families `Fin_set` and `Fout_set` satisfying `∑ O ∈ Fin_set, (O.card - 2) = V - 2`,
`∑ O ∈ Fout_set, (O.card - 2) = V - 2`, and the signed degree-weighted balance identity
`∑ k, (k - 2) * (f'_k - f''_k) = 0`.

## Main results

* `Cslib.Combinatorics.PlanarAndRotationSystems.grinberg_hamiltonian_face_identity`: E. J.
  Grinberg's (1968) full planar Hamiltonian face-partition identity.

## Implementation notes

The proof inducts on the number of chords `E - V` outside the Hamiltonian cycle. Deleting a chord
preserves the Hamiltonian cycle and planarity while merging the two distinct faces `Oa` and `Ob`
incident to the chord into a single face `Om` with `Om.card - 2 = (Oa.card - 2) + (Ob.card - 2)`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PlanarAndRotationSystems

open scoped BigOperators
open Cslib.ForMathlib.SimpleGraph.Reachable (imp_of_adj)

universe u

section GrinbergIdentity

variable {V : Type u}

/-- Canonical injection from darts of `G.deleteEdges {s(u, v)}` into darts of `G`. -/
private def delEdgeDartLift {G : SimpleGraph V} {u v : V}
    (d : (G.deleteEdges {s(u, v)}).Dart) : G.Dart :=
  ⟨d.toProd, (deleteEdge_adj_iff.mp d.adj).left⟩

private lemma delEdgeDartLift_injective {G : SimpleGraph V} {u v : V} :
    Function.Injective (@delEdgeDartLift V G u v) := fun _ _ h =>
  SimpleGraph.Dart.ext _ _ (congrArg (fun d : G.Dart => d.toProd) h)

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma two_le_vertDeg_of_isHamiltonianCycle {v₀ : V} {w : G.Walk v₀ v₀}
    (hw : w.IsHamiltonianCycle) (x : V) : 2 ≤ G.degree x := by
  let w' := w.rotate x (hw.mem_support x)
  have hw' : w'.IsHamiltonianCycle := hw.rotate (hw.mem_support x)
  have hlen3 : 3 ≤ w'.length := hw'.three_le_length
  have hnd : w'.edges.Nodup := hw'.isCycle.edges_nodup
  cases hw_eq : w' with
  | nil => exact absurd hw_eq hw'.ne_nil
  | @cons _ y _ hxy p =>
    have hplen : 2 ≤ p.length := by
      rw [hw_eq, SimpleGraph.Walk.length_cons] at hlen3
      omega
    have hnot_in : s(x, y) ∉ p.edges := by
      rw [hw_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.left
    cases hrev_eq : p.reverse with
    | nil =>
      have hp0 : p.length = 0 := by
        have h1 : p.reverse.length = 0 := by
          rw [hrev_eq]
          rfl
        rwa [SimpleGraph.Walk.length_reverse] at h1
      omega
    | @cons _ z _ hxz q =>
      have hxz_in : s(x, z) ∈ p.edges := by
        have h1 : s(x, z) ∈ p.reverse.edges := by
          rw [hrev_eq, SimpleGraph.Walk.edges_cons]
          exact List.mem_cons_self
        rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h1
      have hyz : y ≠ z := fun hyz_eq => hnot_in (hyz_eq ▸ hxz_in)
      have hsub : ({y, z} : Finset V) ⊆ Finset.univ.filter fun u : V => G.Adj x u := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hu with rfl | rfl
        · exact hxy
        · exact hxz
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hyz, ← degree_eq_card_filter_adj] at h2
      exact h2

private lemma rot_ne_self_of_two_le_vertDeg (R : GraphRotationSystem G)
    {d : G.Dart} (hdeg : 2 ≤ G.degree d.fst) : R.rot d ≠ d := by
  intro hfix
  have hle1 : G.degree d.fst ≤ 1 := by
    have hsub : (Finset.univ.filter fun w : V => G.Adj d.fst w) ⊆ {d.snd} := by
      intro w hw
      have hadj : G.Adj d.fst w := (Finset.mem_filter.mp hw).right
      have horb := R.rot_single_orbit d ⟨(d.fst, w), hadj⟩ rfl
      obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff R.rot d _).mp horb
      rw [Function.iterate_fixed hfix k] at hk
      exact Finset.mem_singleton.mpr (congrArg (fun z : G.Dart => z.snd) hk).symm
    rw [degree_eq_card_filter_adj]
    exact (Finset.card_le_card hsub).trans (by simp)
  omega

/-- Exact face-orbit merge under `deleteEdgeRot`: when opposite darts `(u, v)` and `(v, u)` lie in
distinct `faceNext R`-orbits `Oa ≠ Ob` and `R.rot ⟨(u, v), huv⟩ ≠ ⟨(u, v), huv⟩`, deleting `{u, v}`
merges `Oa` and `Ob` into a single face orbit `Om` with `Om.card + 2 = Oa.card + Ob.card`, while
all other face orbits lift bijectively preserving cardinality. -/
private lemma dartFaceSet_deleteEdgeRot_of_diff_face (R : GraphRotationSystem G)
    {u v : V} (huv : G.Adj u v)
    (hdiff : (⟨(v, u), huv.symm⟩ : G.Dart) ∉
      permOrbitFinset (faceNext R) ⟨(u, v), huv⟩)
    (hrot_u : R.rot ⟨(u, v), huv⟩ ≠ ⟨(u, v), huv⟩) :
    ∃ Om ∈ dartFaceSet (deleteEdgeRot R huv),
      permOrbitFinset (faceNext R) ⟨(u, v), huv⟩ ∈ dartFaceSet R ∧
      permOrbitFinset (faceNext R) ⟨(v, u), huv.symm⟩ ∈ dartFaceSet R ∧
      permOrbitFinset (faceNext R) ⟨(u, v), huv⟩ ≠
        permOrbitFinset (faceNext R) ⟨(v, u), huv.symm⟩ ∧
      Om.card + 2 =
        (permOrbitFinset (faceNext R) ⟨(u, v), huv⟩).card +
        (permOrbitFinset (faceNext R) ⟨(v, u), huv.symm⟩).card ∧
      ((dartFaceSet (deleteEdgeRot R huv)).erase Om).image (Finset.image delEdgeDartLift) =
        ((dartFaceSet R).erase (permOrbitFinset (faceNext R) ⟨(u, v), huv⟩)).erase
          (permOrbitFinset (faceNext R) ⟨(v, u), huv.symm⟩) := by
  let duv : G.Dart := ⟨(u, v), huv⟩
  let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  let Oa := permOrbitFinset (faceNext R) duv
  let Ob := permOrbitFinset (faceNext R) dvu
  let G' := G.deleteEdges {s(u, v)}
  let R' := deleteEdgeRot R huv
  let lift : G'.Dart → G.Dart := delEdgeDartLift
  have hne_d : duv ≠ dvu := edgeDartNe huv
  have hlift_inj : Function.Injective lift := delEdgeDartLift_injective
  let e := dartDelTwoEquiv huv
  let φmid : Equiv.Perm G.Dart := faceNext R * Equiv.swap duv dvu
  let φ₂ := spliceTwoRestrict φmid hne_d
  have hfn : faceNext R' = e.symm.permCongr φ₂ := faceNext_deleteEdgeRot_eq R huv
  -- Relate every `faceNext R'`-orbit to the spliced `φmid`-orbit under `lift`.
  have horb_lift : ∀ d : G'.Dart,
      (permOrbitFinset (faceNext R') d).image lift =
        ((permOrbitFinset φmid (lift d)).erase duv).erase dvu := by
    intro d
    have h1 : permOrbitFinset (faceNext R') d = (permOrbitFinset φ₂ (e d)).image e.symm := by
      rw [hfn]
      have hpc := permOrbitFinset_permCongr e.symm φ₂ (e d)
      rwa [Equiv.symm_apply_apply] at hpc
    have hcomp : lift ∘ e.symm = fun w => w.val.val := by
      funext w
      rfl
    rw [h1, Finset.image_image, hcomp]
    have hcomp2 : (fun w : {w : {z : G.Dart // z ≠ duv} // w ≠ ⟨dvu, hne_d.symm⟩} =>
        w.val.val) = Subtype.val ∘ Subtype.val := rfl
    rw [hcomp2, ← Finset.image_image]
    dsimp only [φ₂, spliceTwoRestrict]
    rw [permOrbitFinset_spliceRestrict, Finset.image_erase Subtype.val_injective,
      permOrbitFinset_spliceRestrict]
    rfl
  -- Identify the merged face orbit `Om` containing `R.rot duv` and compute its cardinality.
  have hmerge : permOrbitFinset φmid duv = Oa ∪ Ob :=
    permOrbitFinset_mul_swap_eq_union (faceNext R) hdiff
  have hOa_mem : Oa ∈ dartFaceSet R := Finset.mem_image.mpr ⟨duv, Finset.mem_univ _, rfl⟩
  have hOb_mem : Ob ∈ dartFaceSet R := Finset.mem_image.mpr ⟨dvu, Finset.mem_univ _, rfl⟩
  have hOa_ne_Ob : Oa ≠ Ob := fun h =>
    hdiff (by
      change dvu ∈ Oa
      rw [h]
      exact mem_permOrbitFinset_self (faceNext R) dvu)
  have hdisj_ab : Disjoint Oa Ob := by
    rw [Finset.disjoint_left]
    intro z hza hzb
    have h1 := (permOrbitFinset_eq_of_mem hza).symm.trans (permOrbitFinset_eq_of_mem hzb)
    exact hOa_ne_Ob h1
  let d₁ : G.Dart := R.rot duv
  have hd1_ne_duv : d₁ ≠ duv := hrot_u
  have hd1_ne_dvu : d₁ ≠ dvu := fun h =>
    G.ne_of_adj huv ((R.rot_fst duv).symm.trans (congrArg (fun x : G.Dart => x.fst) h))
  let d₀ : G'.Dart :=
    e.symm ⟨⟨d₁, hd1_ne_duv⟩, fun h => hd1_ne_dvu (congrArg Subtype.val h)⟩
  have hlift_d0 : lift d₀ = d₁ := rfl
  have hd1_in_ab : d₁ ∈ Oa ∪ Ob := by
    rw [← hmerge]
    have hstep : φmid duv = d₁ := by
      change R.rot (SimpleGraph.Dart.symm (Equiv.swap duv dvu duv)) = R.rot duv
      rw [Equiv.swap_apply_left]
      rfl
    exact (mem_permOrbitFinset_iff φmid duv d₁).mpr ⟨1, hstep⟩
  let Om := permOrbitFinset (faceNext R') d₀
  have hOm_mem : Om ∈ dartFaceSet R' := Finset.mem_image.mpr ⟨d₀, Finset.mem_univ _, rfl⟩
  have hOm_lift : Om.image lift = ((Oa ∪ Ob).erase duv).erase dvu := by
    rw [horb_lift d₀, hlift_d0]
    have hsame : permOrbitFinset φmid d₁ = permOrbitFinset φmid duv :=
      permOrbitFinset_eq_of_mem (hmerge ▸ hd1_in_ab)
    rw [hsame, hmerge]
  have hOm_card : Om.card + 2 = Oa.card + Ob.card := by
    have hduv_in : duv ∈ Oa ∪ Ob := Finset.mem_union_left _ (mem_permOrbitFinset_self _ _)
    have hdvu_in : dvu ∈ (Oa ∪ Ob).erase duv :=
      Finset.mem_erase.mpr ⟨hne_d.symm, Finset.mem_union_right _ (mem_permOrbitFinset_self _ _)⟩
    calc
      Om.card + 2 = (Om.image lift).card + 1 + 1 := by
        rw [Finset.card_image_of_injective Om hlift_inj]
      _ = ((Oa ∪ Ob).erase duv).card + 1 := by
        rw [hOm_lift, Finset.card_erase_add_one hdvu_in]
      _ = (Oa ∪ Ob).card := Finset.card_erase_add_one hduv_in
      _ = Oa.card + Ob.card := Finset.card_union_of_disjoint hdisj_ab
  -- Verify that all remaining face orbits lift bijectively onto `(dartFaceSet R \ {Oa, Ob})`.
  refine ⟨Om, hOm_mem, hOa_mem, hOb_mem, hOa_ne_Ob, hOm_card, ?_⟩
  ext O
  simp only [Finset.mem_image, Finset.mem_erase, dartFaceSet, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨O', ⟨hO'_ne, ⟨d, rfl⟩⟩, rfl⟩
    have hnot_u : lift d ∉ Oa ∪ Ob := fun hmem => by
      have hsame : permOrbitFinset φmid (lift d) = Oa ∪ Ob :=
        (permOrbitFinset_eq_of_mem (hmerge ▸ hmem)).trans hmerge
      have heq_img : (permOrbitFinset (faceNext R') d).image lift = Om.image lift := by
        rw [horb_lift d, hsame, hOm_lift]
      exact hO'_ne (Finset.image_injective hlift_inj heq_img)
    have hnot_ab : lift d ∉ Oa ∧ lift d ∉ Ob :=
      ⟨fun h => hnot_u (Finset.mem_union_left _ h), fun h => hnot_u (Finset.mem_union_right _ h)⟩
    have hφ_eq : permOrbitFinset φmid (lift d) = permOrbitFinset (faceNext R) (lift d) :=
      permOrbitFinset_mul_swap_of_notMem_both (faceNext R) hnot_ab.left hnot_ab.right
    have hduv_not : duv ∉ permOrbitFinset (faceNext R) (lift d) := fun h =>
      hnot_ab.left (permOrbitFinset_symm h)
    have hdvu_not : dvu ∉ permOrbitFinset (faceNext R) (lift d) := fun h =>
      hnot_ab.right (permOrbitFinset_symm h)
    have hO_eq : (permOrbitFinset (faceNext R') d).image lift =
        permOrbitFinset (faceNext R) (lift d) := by
      rw [horb_lift d, hφ_eq, Finset.erase_eq_of_notMem hduv_not,
        Finset.erase_eq_of_notMem hdvu_not]
    rw [hO_eq]
    refine ⟨fun h => hnot_ab.right (by
        change lift d ∈ permOrbitFinset (faceNext R) dvu
        rw [← h]
        exact mem_permOrbitFinset_self _ _),
      fun h => hnot_ab.left (by
        change lift d ∈ permOrbitFinset (faceNext R) duv
        rw [← h]
        exact mem_permOrbitFinset_self _ _), lift d, rfl⟩
  · rintro ⟨hO_ne_Ob, hO_ne_Oa, ⟨z, rfl⟩⟩
    have hz_not_a : z ∉ Oa := fun h => hO_ne_Oa (permOrbitFinset_eq_of_mem h)
    have hz_not_b : z ∉ Ob := fun h => hO_ne_Ob (permOrbitFinset_eq_of_mem h)
    have hz_ne_duv : z ≠ duv := fun h => hz_not_a (h ▸ mem_permOrbitFinset_self _ _)
    have hz_ne_dvu : z ≠ dvu := fun h => hz_not_b (h ▸ mem_permOrbitFinset_self _ _)
    let d : G'.Dart :=
      e.symm ⟨⟨z, hz_ne_duv⟩, fun h => hz_ne_dvu (congrArg Subtype.val h)⟩
    have hlift_d : lift d = z := rfl
    have hφ_eq : permOrbitFinset φmid z = permOrbitFinset (faceNext R) z :=
      permOrbitFinset_mul_swap_of_notMem_both (faceNext R) hz_not_a hz_not_b
    have hduv_not : duv ∉ permOrbitFinset (faceNext R) z := fun h =>
      hz_not_a (permOrbitFinset_symm h)
    have hdvu_not : dvu ∉ permOrbitFinset (faceNext R) z := fun h =>
      hz_not_b (permOrbitFinset_symm h)
    have hO_eq : (permOrbitFinset (faceNext R') d).image lift = permOrbitFinset (faceNext R) z := by
      rw [horb_lift d, hlift_d, hφ_eq, Finset.erase_eq_of_notMem hduv_not,
        Finset.erase_eq_of_notMem hdvu_not]
    have hne_Om : permOrbitFinset (faceNext R') d ≠ Om := by
      intro heq
      have hz_in : z ∈ Om.image lift := by
        rw [← heq, hO_eq]
        exact mem_permOrbitFinset_self _ _
      rw [hOm_lift] at hz_in
      have hz_u : z ∈ Oa ∪ Ob :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz_in)
      rcases Finset.mem_union.mp hz_u with h | h
      · exact hz_not_a h
      · exact hz_not_b h
    exact ⟨permOrbitFinset (faceNext R') d, ⟨hne_Om, d, rfl⟩, hO_eq⟩

private lemma hamiltonianCycle_edges_subset_and_card {v₀ : V} {w : G.Walk v₀ v₀}
    (hw : w.IsHamiltonianCycle) :
    w.edges.toFinset ⊆ G.edgeFinset ∧ w.edges.toFinset.card = Fintype.card V :=
  ⟨fun _ he => G.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he)), by
    rw [List.toFinset_card_of_nodup hw.isCycle.edges_nodup, SimpleGraph.Walk.length_edges,
      hw.length_eq]⟩

/-- Base case of Grinberg's partition: a planar connected Hamiltonian graph with `E = V` (a pure
`V`-cycle) has exactly two faces, each of length `V`. -/
private lemma grinberg_partition_hamiltonian_cycle (R : GraphRotationSystem G)
    (hconn : G.Connected) (hplan : eulerGenus R = 0)
    {v₀ : V} {w : G.Walk v₀ v₀} (hw : w.IsHamiltonianCycle)
    (hE_eq : G.edgeFinset.card = Fintype.card V) :
    ∃ Fin_set Fout_set : Finset (Finset G.Dart),
      Disjoint Fin_set Fout_set ∧
      Fin_set ∪ Fout_set = dartFaceSet R ∧
      Fin_set.Nonempty ∧ Fout_set.Nonempty ∧
      (∑ O ∈ Fin_set, (O.card - 2)) = Fintype.card V - 2 ∧
      (∑ O ∈ Fout_set, (O.card - 2)) = Fintype.card V - 2 := by
  have hdeg2_ge : ∀ x : V, 2 ≤ G.degree x := two_le_vertDeg_of_isHamiltonianCycle hw
  have hbasic := rotationSystem_basic_and_bridge_laws G
  have hdeg2 : ∀ x : V, G.degree x = 2 := by
    have hsum : ∑ x : V, G.degree x = 2 * Fintype.card V := by
      rw [G.sum_degrees_eq_twice_card_edges, hE_eq]
    intro x
    by_contra hne
    have hgt : 2 < G.degree x := lt_of_le_of_ne (hdeg2_ge x) (Ne.symm hne)
    have hlt := Finset.sum_lt_sum (fun y _ => hdeg2_ge y) ⟨x, Finset.mem_univ _, hgt⟩
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hlt
    omega
  have hiso0 : isoCount G = 0 := isoCount_eq_zero_of_pos_degree G fun x => by
    have := hdeg2 x
    omega
  have hcomp1 : graphCompCount G = 1 := hbasic.right.left.mpr hconn
  have hF_eq : faceCount R = (dartFaceSet R).card :=
    (hbasic.right.right.right R).right hiso0
  have heuler := (euler_poincare_and_deleteEdge_laws R).right.right.left
  have hcardF2 : (dartFaceSet R).card = 2 := by omega
  obtain ⟨O₁, O₂, hO12, hDF_eq⟩ := Finset.card_eq_two.mp hcardF2
  -- In a connected `2`-regular graph, every face orbit visits all vertices, so `O.card ≥ V`.
  have hO_ge_V : ∀ O ∈ dartFaceSet R, Fintype.card V ≤ O.card := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨d₀, -, rfl⟩
    let S : Finset V := (permOrbitFinset (faceNext R) d₀).image fun d => d.fst
    have hS_ne : S.Nonempty := ⟨d₀.fst, Finset.mem_image.mpr
      ⟨d₀, mem_permOrbitFinset_self _ _, rfl⟩⟩
    have hS_closed : ∀ x y : V, G.Adj x y → x ∈ S → y ∈ S := by
      intro x y hxy hxS
      rcases Finset.mem_image.mp hxS with ⟨d, hd_orb, hdx⟩
      by_cases hdy : d.snd = y
      · refine Finset.mem_image.mpr ⟨faceNext R d,
          permOrbitFinset_trans hd_orb ((mem_permOrbitFinset_iff _ d _).mpr ⟨1, rfl⟩), ?_⟩
        rw [faceNext_fst]
        exact hdy
      · let d' : G.Dart := ⟨(x, y), hxy⟩
        have hrot_d' : R.rot d' = d := by
          have hrot_ne : R.rot d' ≠ d' := rot_ne_self_of_two_le_vertDeg R (hdeg2_ge x)
          have hfst' : (R.rot d').fst = x := R.rot_fst d'
          have h2nbrs : (Finset.univ.filter fun u : V => G.Adj x u) = {d.snd, y} := by
            apply Finset.eq_of_subset_of_card_le
            · intro u hu
              have h2 := hdeg2 x
              rw [degree_eq_card_filter_adj] at h2
              have hsub : ({d.snd, y} : Finset V) ⊆
                  Finset.univ.filter fun w : V => G.Adj x w := by
                intro w hw
                rcases Finset.mem_insert.mp hw with rfl | hw
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdx ▸ d.adj⟩
                · rw [Finset.mem_singleton.mp hw]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
              have heq_f := Finset.eq_of_subset_of_card_le hsub (by
                rw [Finset.card_pair hdy, h2])
              exact heq_f ▸ hu
            · rw [Finset.card_pair hdy, ← degree_eq_card_filter_adj]
              exact le_of_eq (hdeg2 x).symm
          have hmem_r : (R.rot d').snd ∈ ({d.snd, y} : Finset V) := by
            rw [← h2nbrs]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst' ▸ (R.rot d').adj⟩
          rcases Finset.mem_insert.mp hmem_r with hs | hs
          · exact SimpleGraph.Dart.ext _ _ (Prod.ext (hfst'.trans hdx.symm) hs)
          · exact absurd
              (SimpleGraph.Dart.ext _ _ (Prod.ext hfst' (Finset.mem_singleton.mp hs))) hrot_ne
        let d'' : G.Dart := SimpleGraph.Dart.symm d'
        have hfn_d'' : faceNext R d'' = d := by
          change R.rot d'.symm.symm = d
          rw [SimpleGraph.Dart.symm_symm d', hrot_d']
        have hd''_orb : d'' ∈ permOrbitFinset (faceNext R) d₀ :=
          permOrbitFinset_trans hd_orb
            (permOrbitFinset_symm ((mem_permOrbitFinset_iff _ d'' d).mpr ⟨1, hfn_d''⟩))
        exact Finset.mem_image.mpr ⟨d'', hd''_orb, rfl⟩
    have hS_univ : S = Finset.univ := by
      obtain ⟨x₀, hx₀⟩ := hS_ne
      ext y
      simp only [Finset.mem_univ, iff_true]
      exact imp_of_adj (hconn x₀ y) (fun _ _ hab ha => hS_closed _ _ hab ha) hx₀
    calc
      Fintype.card V = S.card := by rw [hS_univ, Finset.card_univ]
      _ ≤ (permOrbitFinset (faceNext R) d₀).card := Finset.card_image_le
  have hO1_ge : Fintype.card V ≤ O₁.card :=
    hO_ge_V O₁ (hDF_eq ▸ Finset.mem_insert_self _ _)
  have hO2_ge : Fintype.card V ≤ O₂.card :=
    hO_ge_V O₂ (hDF_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hsum_O : O₁.card + O₂.card = 2 * Fintype.card V := by
    have h1 := (hbasic.right.right.right R).left
    rw [hDF_eq, Finset.sum_pair hO12, hE_eq] at h1
    exact h1
  have hO1_eq : O₁.card = Fintype.card V := by omega
  have hO2_eq : O₂.card = Fintype.card V := by omega
  refine ⟨{O₁}, {O₂}, Finset.disjoint_singleton.mpr hO12, ?_,
    Finset.singleton_nonempty O₁, Finset.singleton_nonempty O₂, ?_, ?_⟩
  · rw [Finset.singleton_union, hDF_eq]
  · rw [Finset.sum_singleton, hO1_eq]
  · rw [Finset.sum_singleton, hO2_eq]

/-- Inductive lift step for Grinberg's partition: given a balanced face partition `(A, B)` of
`deleteEdgeRot R huv` with the merged face `Om ∈ A`, replacing `Om` by the two split faces `Oa, Ob`
yields a balanced face partition of `R`. -/
private lemma grinberg_partition_lift_face_split (R : GraphRotationSystem G)
    {u v : V} (huv : G.Adj u v)
    {Om : Finset (G.deleteEdges {s(u, v)}).Dart}
    {Oa Ob : Finset G.Dart}
    (hOa_mem : Oa ∈ dartFaceSet R) (hOb_mem : Ob ∈ dartFaceSet R) (hOa_ne_Ob : Oa ≠ Ob)
    (hsplit_card : Om.card - 2 = (Oa.card - 2) + (Ob.card - 2))
    (hbij : ((dartFaceSet (deleteEdgeRot R huv)).erase Om).image (Finset.image delEdgeDartLift) =
      ((dartFaceSet R).erase Oa).erase Ob)
    (A B : Finset (Finset (G.deleteEdges {s(u, v)}).Dart))
    (hdisjAB : Disjoint A B) (hunionAB : A ∪ B = dartFaceSet (deleteEdgeRot R huv))
    (hneB : B.Nonempty) (hOmA : Om ∈ A)
    (hsumA : (∑ O' ∈ A, (O'.card - 2)) = Fintype.card V - 2)
    (hsumB : (∑ O' ∈ B, (O'.card - 2)) = Fintype.card V - 2) :
    ∃ A_new B_new : Finset (Finset G.Dart),
      Disjoint A_new B_new ∧ A_new ∪ B_new = dartFaceSet R ∧
      A_new.Nonempty ∧ B_new.Nonempty ∧
      (∑ O ∈ A_new, (O.card - 2)) = Fintype.card V - 2 ∧
      (∑ O ∈ B_new, (O.card - 2)) = Fintype.card V - 2 := by
  have hflift_inj : Function.Injective (Finset.image (@delEdgeDartLift V G u v)) :=
    Finset.image_injective delEdgeDartLift_injective
  have hOm_notB : Om ∉ B := Finset.disjoint_left.mp hdisjAB hOmA
  have hAe_sub : A.erase Om ⊆ (dartFaceSet (deleteEdgeRot R huv)).erase Om := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hne, hxA⟩
    exact Finset.mem_erase.mpr ⟨hne, hunionAB ▸ Finset.mem_union_left _ hxA⟩
  have hB_sub : B ⊆ (dartFaceSet (deleteEdgeRot R huv)).erase Om := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hOm_notB (h ▸ hx),
      hunionAB ▸ Finset.mem_union_right _ hx⟩
  have hAimg_sub : (A.erase Om).image (Finset.image delEdgeDartLift) ⊆
      ((dartFaceSet R).erase Oa).erase Ob :=
    hbij ▸ Finset.image_subset_image hAe_sub
  have hBimg_sub : B.image (Finset.image delEdgeDartLift) ⊆
      ((dartFaceSet R).erase Oa).erase Ob :=
    hbij ▸ Finset.image_subset_image hB_sub
  have hOa_notA : Oa ∉ (A.erase Om).image (Finset.image delEdgeDartLift) := fun h =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (hAimg_sub h)).right).left rfl
  have hOb_notA : Ob ∉ (A.erase Om).image (Finset.image delEdgeDartLift) := fun h =>
    (Finset.mem_erase.mp (hAimg_sub h)).left rfl
  have hOa_notB : Oa ∉ B.image (Finset.image delEdgeDartLift) := fun h =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (hBimg_sub h)).right).left rfl
  have hOb_notB : Ob ∉ B.image (Finset.image delEdgeDartLift) := fun h =>
    (Finset.mem_erase.mp (hBimg_sub h)).left rfl
  -- Define the lifted families `A_new` and `B_new` and check disjointness, union, and sums.
  let A_new := insert Oa (insert Ob ((A.erase Om).image (Finset.image delEdgeDartLift)))
  let B_new := B.image (Finset.image delEdgeDartLift)
  have hdisj_img : Disjoint ((A.erase Om).image (Finset.image delEdgeDartLift)) B_new := by
    rw [Finset.disjoint_left]
    intro O hOA hOB
    rcases Finset.mem_image.mp hOA with ⟨O₁, hO₁, rfl⟩
    rcases Finset.mem_image.mp hOB with ⟨O₂, hO₂, heq⟩
    exact Finset.disjoint_left.mp hdisjAB (Finset.mem_of_mem_erase hO₁)
      ((hflift_inj heq) ▸ hO₂)
  have hdisj_new : Disjoint A_new B_new := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_insert_left]
    exact ⟨hOa_notB, hOb_notB, hdisj_img⟩
  have hunion_new : A_new ∪ B_new = dartFaceSet R := by
    have h1 : (A.erase Om) ∪ B = (dartFaceSet (deleteEdgeRot R huv)).erase Om := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, ← hunionAB]
      constructor
      · rintro (⟨hne, hA⟩ | hB)
        · exact ⟨hne, Or.inl hA⟩
        · exact ⟨fun h => hOm_notB (h ▸ hB), Or.inr hB⟩
      · rintro ⟨hne, hA | hB⟩
        · exact Or.inl ⟨hne, hA⟩
        · exact Or.inr hB
    have h2 : ((A.erase Om).image (Finset.image delEdgeDartLift)) ∪ B_new =
        ((dartFaceSet R).erase Oa).erase Ob := by
      rw [← Finset.image_union, h1, hbij]
    ext O
    simp only [A_new, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ((rfl | rfl | hA) | hB)
      · exact hOa_mem
      · exact hOb_mem
      · have hmem : O ∈ ((dartFaceSet R).erase Oa).erase Ob :=
          h2 ▸ Finset.mem_union_left _ hA
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
      · have hmem : O ∈ ((dartFaceSet R).erase Oa).erase Ob :=
          h2 ▸ Finset.mem_union_right _ hB
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
    · intro hO
      by_cases h1a : O = Oa
      · exact Or.inl (Or.inl h1a)
      · by_cases h1b : O = Ob
        · exact Or.inl (Or.inr (Or.inl h1b))
        · have hmem : O ∈ ((dartFaceSet R).erase Oa).erase Ob :=
            Finset.mem_erase.mpr ⟨h1b, Finset.mem_erase.mpr ⟨h1a, hO⟩⟩
          rw [← h2, Finset.mem_union] at hmem
          rcases hmem with hA | hB
          · exact Or.inl (Or.inr (Or.inr hA))
          · exact Or.inr hB
  have hsumB_new : (∑ O ∈ B_new, (O.card - 2)) = Fintype.card V - 2 := by
    rw [Finset.sum_image (fun _ _ _ _ h => hflift_inj h)]
    rw [Finset.sum_congr rfl fun O' _ => by
      rw [Finset.card_image_of_injective O' delEdgeDartLift_injective]]
    exact hsumB
  have hsumA_new : (∑ O ∈ A_new, (O.card - 2)) = Fintype.card V - 2 := by
    have hOa_not_ins : Oa ∉ insert Ob ((A.erase Om).image (Finset.image delEdgeDartLift)) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hOa_ne_Ob, hOa_notA⟩
    rw [Finset.sum_insert hOa_not_ins, Finset.sum_insert hOb_notA,
      Finset.sum_image (fun _ _ _ _ h => hflift_inj h),
      Finset.sum_congr rfl fun O' _ => by
        rw [Finset.card_image_of_injective O' delEdgeDartLift_injective]]
    have hadd := Finset.add_sum_erase A (fun O' => O'.card - 2) hOmA
    omega
  exact ⟨A_new, B_new, hdisj_new, hunion_new, ⟨Oa, Finset.mem_insert_self _ _⟩,
    hneB.image _, hsumA_new, hsumB_new⟩

private lemma grinberg_partition :
    ∀ k : ℕ, ∀ {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
      (_hconn : G.Connected) (_hplan : eulerGenus R = 0)
      {v₀ : V} {w : G.Walk v₀ v₀} (_hw : w.IsHamiltonianCycle),
      G.edgeFinset.card - Fintype.card V = k →
      ∃ Fin_set Fout_set : Finset (Finset G.Dart),
        Disjoint Fin_set Fout_set ∧
        Fin_set ∪ Fout_set = dartFaceSet R ∧
        Fin_set.Nonempty ∧ Fout_set.Nonempty ∧
        (∑ O ∈ Fin_set, (O.card - 2)) = Fintype.card V - 2 ∧
        (∑ O ∈ Fout_set, (O.card - 2)) = Fintype.card V - 2 := by
  intro k
  induction k with
  | zero =>
    intro G _ R hconn hplan v₀ w hw hk0
    have ⟨hwe_sub, hwe_card⟩ := hamiltonianCycle_edges_subset_and_card hw
    have hE_ge : Fintype.card V ≤ G.edgeFinset.card := by
      rw [← hwe_card]
      exact Finset.card_le_card hwe_sub
    exact grinberg_partition_hamiltonian_cycle R hconn hplan hw (by omega)
  | succ k ih =>
    intro G _ R hconn hplan v₀ w hw hk
    have hV3 : 3 ≤ Fintype.card V := hw.length_eq ▸ hw.three_le_length
    have ⟨hwe_sub, hwe_card⟩ := hamiltonianCycle_edges_subset_and_card hw
    have hbasic := rotationSystem_basic_and_bridge_laws G
    have hlt_card : w.edges.toFinset.card < G.edgeFinset.card := by
      rw [hwe_card]
      omega
    -- Pick a chord `e = s(u, v) ∈ E(G) \ E(w)` and transfer the Hamiltonian cycle to `G \ {e}`.
    have hsdiff_ne : (G.edgeFinset \ w.edges.toFinset).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hwe_sub]
      omega
    obtain ⟨e, he_sdiff⟩ := hsdiff_ne
    rcases Finset.mem_sdiff.mp he_sdiff with ⟨he_G, he_not_w⟩
    revert he_G he_not_w
    refine Sym2.ind (fun u v huv_mem hnotw_mem => ?_) e
    have huv : G.Adj u v := G.mem_edgeFinset.mp huv_mem
    have hnotw : s(u, v) ∉ w.edges := fun h => hnotw_mem (List.mem_toFinset.mpr h)
    let G' := G.deleteEdges {s(u, v)}
    let R' := deleteEdgeRot R huv
    have hw_edges_G' : ∀ e' : Sym2 V, e' ∈ w.edges → e' ∈ G'.edgeSet := by
      intro e' he'
      have hG : e' ∈ G.edgeSet := w.edges_subset_edgeSet he'
      have hne : e' ≠ s(u, v) := fun h => hnotw (h ▸ he')
      revert hG hne
      refine Sym2.ind (fun x y hxy hne => deleteEdge_adj_iff.mpr ⟨hxy, fun h => hne ?_⟩) e'
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    let w' : G'.Walk v₀ v₀ := w.transfer G' hw_edges_G'
    have hw' : w'.IsHamiltonianCycle := hw.transfer hw_edges_G'
    have hconn' : G'.Connected := hw'.connected
    have hdel_laws := (euler_poincare_and_deleteEdge_laws R).right.right.right.left huv
    have hE' : G'.edgeFinset.card + 1 = G.edgeFinset.card := hdel_laws.left
    have hplan' : eulerGenus R' = 0 := by
      have hle : eulerGenus R' ≤ eulerGenus R := hdel_laws.right.left
      omega
    have hcomp1 : graphCompCount G = 1 := hbasic.right.left.mpr hconn
    have hcomp1' : graphCompCount G' = 1 :=
      (rotationSystem_basic_and_bridge_laws G').right.left.mpr hconn'
    have hdiff : (⟨(v, u), huv.symm⟩ : G.Dart) ∉
        permOrbitFinset (faceNext R) ⟨(u, v), huv⟩ := by
      intro hsame
      have hfc : faceCount R' = faceCount R + 1 := (faceCount_deleteEdgeRot_cases R huv).right hsame
      have heul := (euler_poincare_and_deleteEdge_laws R).right.right.left
      have heul' : Fintype.card V + faceCount R' + 2 * eulerGenus R' =
          G'.edgeFinset.card + 2 * graphCompCount G' :=
        (euler_poincare_and_deleteEdge_laws R').right.right.left
      omega
    have hrot_u : R.rot ⟨(u, v), huv⟩ ≠ ⟨(u, v), huv⟩ :=
      rot_ne_self_of_two_le_vertDeg R (two_le_vertDeg_of_isHamiltonianCycle hw u)
    obtain ⟨Fin', Fout', hdisj', hunion', hne_in', hne_out', hsum_in', hsum_out'⟩ :=
      ih R' hconn' hplan' hw' (by omega)
    let Oa := permOrbitFinset (faceNext R) ⟨(u, v), huv⟩
    let Ob := permOrbitFinset (faceNext R) ⟨(v, u), huv.symm⟩
    obtain ⟨Om, hOm_mem, hOa_mem, hOb_mem, hOa_ne_Ob, hOm_card, hbij⟩ :=
      dartFaceSet_deleteEdgeRot_of_diff_face R huv hdiff hrot_u
    have hOa_ge3 : 3 ≤ Oa.card := three_le_face_card_of_connected R hconn hV3 Oa hOa_mem
    have hOb_ge3 : 3 ≤ Ob.card := three_le_face_card_of_connected R hconn hV3 Ob hOb_mem
    have hsplit_card : Om.card - 2 = (Oa.card - 2) + (Ob.card - 2) := by
      dsimp only [Oa, Ob] at hOa_ge3 hOb_ge3 ⊢
      omega
    have hOm_u : Om ∈ Fin' ∪ Fout' := hunion'.symm ▸ hOm_mem
    rcases Finset.mem_union.mp hOm_u with hOm_in | hOm_out
    · exact grinberg_partition_lift_face_split R huv hOa_mem hOb_mem hOa_ne_Ob hsplit_card hbij
        Fin' Fout' hdisj' hunion' hne_out' hOm_in hsum_in' hsum_out'
    · obtain ⟨B_new, A_new, hdisj_ba, hunion_ba, hne_b, hne_a, hsum_b, hsum_a⟩ :=
        grinberg_partition_lift_face_split R huv hOa_mem hOb_mem hOa_ne_Ob hsplit_card hbij
          Fout' Fin' hdisj'.symm (Finset.union_comm Fout' Fin' ▸ hunion') hne_in' hOm_out
          hsum_out' hsum_in'
      exact ⟨A_new, B_new, hdisj_ba.symm, Finset.union_comm A_new B_new ▸ hunion_ba,
        hne_a, hne_b, hsum_a, hsum_b⟩

/-- E. J. Grinberg's (1968) planar Hamiltonian face-partition identity: every Hamiltonian cycle in
a connected finite simple planar map partitions `dartFaceSet R` into two nonempty disjoint face
families `Fin_set, Fout_set` satisfying `∑ O ∈ Fin_set, (O.card - 2) = V - 2`,
`∑ O ∈ Fout_set, (O.card - 2) = V - 2`, and the signed degree-weighted balance equation
`∑ k, (k - 2) * (f'_k - f''_k) = 0`. -/
theorem grinberg_hamiltonian_face_identity (R : GraphRotationSystem G)
    (hconn : G.Connected) (hplan : eulerGenus R = 0)
    {v₀ : V} {w : G.Walk v₀ v₀} (hw : w.IsHamiltonianCycle) :
    ∃ Fin_set Fout_set : Finset (Finset G.Dart),
      Disjoint Fin_set Fout_set ∧
      Fin_set ∪ Fout_set = dartFaceSet R ∧
      Fin_set.Nonempty ∧ Fout_set.Nonempty ∧
      (∑ O ∈ Fin_set, (O.card - 2)) = Fintype.card V - 2 ∧
      (∑ O ∈ Fout_set, (O.card - 2)) = Fintype.card V - 2 ∧
      (∑ k ∈ (dartFaceSet R).image Finset.card,
        ((k : ℤ) - 2) *
          (((Fin_set.filter fun O => O.card = k).card : ℤ) -
            ((Fout_set.filter fun O => O.card = k).card : ℤ))) = 0 := by
  obtain ⟨Fin_set, Fout_set, hdisj, hunion, hne_in, hne_out, hsum_in, hsum_out⟩ :=
    grinberg_partition (G.edgeFinset.card - Fintype.card V) R hconn hplan hw rfl
  have hV3 : 3 ≤ Fintype.card V := hw.length_eq ▸ hw.three_le_length
  have hsub_in : Fin_set ⊆ dartFaceSet R := hunion ▸ Finset.subset_union_left
  have hsub_out : Fout_set ⊆ dartFaceSet R := hunion ▸ Finset.subset_union_right
  let K := (dartFaceSet R).image Finset.card
  have hgrp : ∀ A : Finset (Finset G.Dart), A ⊆ dartFaceSet R →
      (∑ k ∈ K, ((k : ℤ) - 2) * ((A.filter fun O => O.card = k).card : ℤ)) =
        ((∑ O ∈ A, (O.card - 2) : ℕ) : ℤ) := by
    intro A hA
    have h1 : ∀ k ∈ K, ((k : ℤ) - 2) * ((A.filter fun O => O.card = k).card : ℤ) =
        ∑ O ∈ A.filter (fun O => O.card = k), ((O.card : ℤ) - 2) := by
      intro k _
      rw [Finset.sum_congr rfl fun O hO => by rw [(Finset.mem_filter.mp hO).right],
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl h1,
      Finset.sum_fiberwise_of_maps_to (fun O hO => Finset.mem_image_of_mem _ (hA hO)),
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun O hO => ?_
    have hge3 : 3 ≤ O.card := three_le_face_card_of_connected R hconn hV3 O (hA hO)
    rw [Nat.cast_sub (by omega : 2 ≤ O.card)]
    rfl
  refine ⟨Fin_set, Fout_set, hdisj, hunion, hne_in, hne_out, hsum_in, hsum_out, ?_⟩
  rw [Finset.sum_congr rfl (fun (k : ℕ) _ => mul_sub ((k : ℤ) - 2) _ _), Finset.sum_sub_distrib,
    hgrp Fin_set hsub_in, hgrp Fout_set hsub_out, hsum_in, hsum_out, sub_self]

end GrinbergIdentity

end Cslib.Combinatorics.PlanarAndRotationSystems
