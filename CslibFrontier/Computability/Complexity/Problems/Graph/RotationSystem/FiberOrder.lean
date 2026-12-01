/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
public import CslibFrontier.Foundations.GroupTheory.Perm.Fin
import CslibFrontier.Foundations.GroupTheory.Perm.Doubled
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Rotations from enumerated vertex fibers

An enumeration of each vertex's actual dart fiber determines its cyclic successor. Empty
fibers require no chosen dart, and both ends of a loop remain separate. The directed intervals
of this rotation are the cyclic order of the enumeration indices. This constructor is used to
recover the rotation of a polygonal embedding from its clockwise germ directions.
Inclusive prefix sums express dart-color differences between successive darts.
-/

public section

namespace Cslib.Complexity.Graph.RotationSystem

variable {G : Graph}

private def fiberNext
    (rank : ∀ v, {d : Dart G // d.vertex = v} ≃
      Fin (Fintype.card {d : Dart G // d.vertex = v})) (d : Dart G) : Dart G :=
  ((rank d.vertex).symm (finRotate _ (rank d.vertex ⟨d, rfl⟩))).val

private theorem fiberNext_at
    (rank : ∀ v, {d : Dart G // d.vertex = v} ≃
      Fin (Fintype.card {d : Dart G // d.vertex = v}))
    (v : ℕ) (d : {d : Dart G // d.vertex = v}) :
    fiberNext rank d.val = ((rank v).symm (finRotate _ (rank v d))).val := by
  rcases d with ⟨d, rfl⟩
  rfl

private theorem vertex_fiberNext
    (rank : ∀ v, {d : Dart G // d.vertex = v} ≃
      Fin (Fintype.card {d : Dart G // d.vertex = v})) (d : Dart G) :
    (fiberNext rank d).vertex = d.vertex :=
  ((rank d.vertex).symm (finRotate _ (rank d.vertex ⟨d, rfl⟩))).property

private theorem fiberNext_bijective
    (rank : ∀ v, {d : Dart G // d.vertex = v} ≃
      Fin (Fintype.card {d : Dart G // d.vertex = v})) :
    Function.Bijective (fiberNext rank) := by
  constructor
  · intro a b h
    have hv : b.vertex = a.vertex :=
      (vertex_fiberNext rank b).symm.trans
        ((congrArg Dart.vertex h).symm.trans (vertex_fiberNext rank a))
    have hh : ((rank a.vertex).symm (finRotate _ (rank a.vertex ⟨a, rfl⟩))).val =
        ((rank a.vertex).symm (finRotate _ (rank a.vertex ⟨b, hv⟩))).val := by
      rwa [← fiberNext_at rank a.vertex ⟨a, rfl⟩, ← fiberNext_at rank a.vertex ⟨b, hv⟩]
    exact congrArg Subtype.val ((rank a.vertex).injective
      ((finRotate _).injective ((rank a.vertex).symm.injective (Subtype.ext hh))))
  · intro b
    refine ⟨((rank b.vertex).symm ((finRotate _).symm (rank b.vertex ⟨b, rfl⟩))).val, ?_⟩
    rw [fiberNext_at]
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- Turn each enumeration of a vertex's full dart fiber into one cyclic rotation. -/
noncomputable def ofFiberEquiv
    (rank : ∀ v, {d : Dart G // d.vertex = v} ≃
      Fin (Fintype.card {d : Dart G // d.vertex = v})) : RotationSystem G where
  rotate := Equiv.ofBijective (fiberNext rank) (fiberNext_bijective rank)
  sameCycle_iff a b := by
    constructor
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      have hv (k : ℕ) : ((Equiv.ofBijective (fiberNext rank)
          (fiberNext_bijective rank) ^ k) a).vertex = a.vertex := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact (vertex_fiberNext rank _).trans ih
      have hvertex := hv n
      rw [hn] at hvertex
      exact hvertex.symm
    · intro hab
      let f : Fin (Fintype.card {d : Dart G // d.vertex = a.vertex}) → Dart G :=
        fun i => ((rank a.vertex).symm i).val
      have hs : Function.Semiconj f (finRotate _)
          (Equiv.ofBijective (fiberNext rank) (fiberNext_bijective rank)) := by
        intro i
        change ((rank a.vertex).symm (finRotate _ i)).val =
          fiberNext rank ((rank a.vertex).symm i).val
        rw [fiberNext_at rank a.vertex ((rank a.vertex).symm i)]
        simp only [Equiv.apply_symm_apply]
      have h := (Equiv.Perm.sameCycle_finRotate
        (rank a.vertex ⟨a, rfl⟩) (rank a.vertex ⟨b, hab.symm⟩)).map_of_semiconj hs
      simpa only [f, Equiv.symm_apply_apply] using h

/-- The successor follows the supplied fiber enumeration, including its wraparound. -/
theorem rotate_ofFiberEquiv
    (rank : ∀ v, {d : Dart G // d.vertex = v} ≃
      Fin (Fintype.card {d : Dart G // d.vertex = v}))
    (v : ℕ) (d : {d : Dart G // d.vertex = v}) :
    (ofFiberEquiv rank).rotate d.val =
      ((rank v).symm (finRotate _ (rank v d))).val :=
  fiberNext_at rank v d

private theorem pow_ofFiberEquiv
    (rank : ∀ v, {d : Dart G // d.vertex = v} ≃
      Fin (Fintype.card {d : Dart G // d.vertex = v}))
    (v : ℕ) (i : Fin (Fintype.card {d : Dart G // d.vertex = v})) (k : ℕ) :
    ((ofFiberEquiv rank).rotate ^ k) ((rank v).symm i).val =
      ((rank v).symm ((finRotate _ ^ k) i)).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, rotate_ofFiberEquiv,
      Equiv.apply_symm_apply, pow_succ', Equiv.Perm.mul_apply]

private theorem distance_ofFiberEquiv_zero
    (rank : ∀ v, {d : Dart G // d.vertex = v} ≃
      Fin (Fintype.card {d : Dart G // d.vertex = v}))
    (v : ℕ) (hpos : 0 < Fintype.card {d : Dart G // d.vertex = v})
    (d : {d : Dart G // d.vertex = v}) :
    (ofFiberEquiv rank).rotationDistance ((rank v).symm ⟨0, hpos⟩).val d.val =
      (rank v d).val := by
  have hp (k : Fin (Fintype.card {d : Dart G // d.vertex = v})) :
      (finRotate _ ^ k.val) (⟨0, hpos⟩ : Fin (Fintype.card {d : Dart G // d.vertex = v})) = k := by
    rw [← (finRotate _).iterate_eq_pow, ← finCycle_eq_finRotate_iterate]
    exact Fin.ext (by simp only [finCycle_apply, Fin.val_add, zero_add, Nat.mod_eq_of_lt k.isLt])
  apply rotationDistance_eq
    (h := ((rank v).symm ⟨0, hpos⟩).property.trans d.property.symm)
  · rw [pow_ofFiberEquiv, hp, Equiv.symm_apply_apply]
  · intro k hk heq
    rw [pow_ofFiberEquiv, hp ⟨k, hk.trans (rank v d).isLt⟩] at heq
    have heq' : (rank v).symm ⟨k, hk.trans (rank v d).isLt⟩ = (rank v).symm (rank v d) :=
      Subtype.ext (by simpa only [Equiv.symm_apply_apply] using heq)
    exact (Nat.ne_of_lt hk) (congrArg Fin.val ((rank v).symm.injective heq'))

/-- Literal directed intervals agree with cyclic comparison of the supplied fiber ranks. -/
theorem mem_rotationInterval_ofFiberEquiv_iff
    (rank : ∀ v, {d : Dart G // d.vertex = v} ≃
      Fin (Fintype.card {d : Dart G // d.vertex = v}))
    (v : ℕ) (a b c : {d : Dart G // d.vertex = v})
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    b.val ∈ (ofFiberEquiv rank).rotationInterval a.val c.val ↔
      (rank v a < rank v b ∧ rank v b < rank v c) ∨
      (rank v b < rank v c ∧ rank v c < rank v a) ∨
      (rank v c < rank v a ∧ rank v a < rank v b) := by
  have hpos : 0 < Fintype.card {d : Dart G // d.vertex = v} :=
    Fintype.card_pos_iff.mpr ⟨a⟩
  let o := ((rank v).symm ⟨0, hpos⟩).val
  rw [(ofFiberEquiv rank).mem_rotationInterval_iff_ranks o a.val b.val c.val
    (((rank v).symm ⟨0, hpos⟩).property.trans a.property.symm)
    (((rank v).symm ⟨0, hpos⟩).property.trans b.property.symm)
    (((rank v).symm ⟨0, hpos⟩).property.trans c.property.symm)
    (fun h => hab (Subtype.ext h)) (fun h => hbc (Subtype.ext h))
    (fun h => hac (Subtype.ext h)),
    distance_ofFiberEquiv_zero rank v hpos a,
    distance_ofFiberEquiv_zero rank v hpos b,
    distance_ofFiberEquiv_zero rank v hpos c]
  rfl

open Classical in
/-- Sector colors along a vertex cycle are the inclusive prefix sums of the
dart weights in the first-hit order, up to one constant at that vertex. -/
theorem color_eq_prefix_of_sector (r : RotationSystem G) (color weight : Dart G → Bool)
    (hsector : ∀ d, color d + color (r.rotate.symm d) = weight d)
    {v : ℕ} (o a : {d : Dart G // d.vertex = v}) :
    color a.val = color o.val + weight o.val +
      ∑ b : {d : Dart G // d.vertex = v},
        if r.rotationDistance o.val b.val ≤ r.rotationDistance o.val a.val then weight b.val
        else 0 := by
  classical
  let earlier (b : Dart G) :=
    r.rotationDistance o.val b ≤ r.rotationDistance o.val a.val
  have hoa : o.val.vertex = a.val.vertex := o.property.trans a.property.symm
  have interval (b : Dart G) : b ∈ r.rotationInterval o.val a.val ↔
      b.vertex = v ∧ b ≠ o.val ∧ earlier b := by
    constructor
    · intro hb
      have hv := (r.vertex_of_mem_rotationInterval o.val a.val b hb).trans o.property
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
      have hle : k + 1 ≤ r.rotationDistance o.val a.val := Finset.mem_range.mp hk
      have hlt := hle.trans_lt (r.rotationDistance_lt_period hoa)
      rw [show earlier ((r.rotate ^ (k + 1)) o.val) ↔
        r.rotationDistance o.val ((r.rotate ^ (k + 1)) o.val) ≤
          r.rotationDistance o.val a.val from Iff.rfl,
        r.rotationDistance_pow, Nat.mod_eq_of_lt hlt]
      refine ⟨hv, fun he => ?_, hle⟩
      have hd := r.rotationDistance_pow o.val (k + 1)
      rw [Nat.mod_eq_of_lt hlt, he, r.rotationDistance_self] at hd
      omega
    · rintro ⟨hv, hne, hle⟩
      have hob : o.val.vertex = b.vertex := o.property.trans hv.symm
      have hpos := r.rotationDistance_pos_of_ne o.val b hob hne
      exact Finset.mem_image.mpr ⟨r.rotationDistance o.val b - 1,
        Finset.mem_range.mpr (by change r.rotationDistance o.val b ≤ _ at hle; omega),
        by rw [Nat.sub_add_cancel hpos, r.pow_rotationDistance o.val b hob]⟩
  have hsubset :
      (Finset.univ.filter fun b : Dart G => b.vertex = v).filter earlier =
        insert o.val (r.rotationInterval o.val a.val) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, interval]
    by_cases h : b = o.val
    · subst b
      simp [o.property, earlier]
    · simp [h]
  have ho : o.val ∉ r.rotationInterval o.val a.val :=
    fun h => (interval o.val).mp h |>.2.1 rfl
  have hsum := r.sum_rotationInterval o.val a.val hoa color
  simp_rw [hsector] at hsum
  change _ = color o.val + weight o.val +
    ∑ b : {d : Dart G // d.vertex = v}, if earlier b.val then weight b.val else 0
  rw [← Finset.sum_subtype (Finset.univ.filter fun b : Dart G => b.vertex = v)
    (fun b => by simp) (fun b => if earlier b then weight b else 0),
    ← Finset.sum_filter, hsubset, Finset.sum_insert ho, hsum]
  calc
    color a.val = color a.val + (weight o.val + weight o.val) +
        (color o.val + color o.val) := by simp only [BooleanRing.add_self, add_zero]
    _ = _ := by abel

private theorem sum_prefix_add_sum_prefix_finRotate {n : ℕ} (weight : Fin n → Bool)
    (heven : ∑ i, weight i = 0) (i : Fin n) :
    (∑ k, if k ≤ finRotate n i then weight k else 0) +
      (∑ k, if k ≤ i then weight k else 0) = weight (finRotate n i) := by
  classical
  let j := finRotate n i
  have hj := val_finRotate i
  change j.val = (if i.val + 1 = n then 0 else i.val + 1) at hj
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  change (∑ k ∈ Finset.univ.filter (· ≤ j), weight k) +
    (∑ k ∈ Finset.univ.filter (· ≤ i), weight k) = weight j
  by_cases hi : i.val + 1 = n
  · rw [ite_eq_left hi] at hj
    have hfirst : Finset.univ.filter (· ≤ j) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    have hlast : Finset.univ.filter (· ≤ i) = Finset.univ := by
      refine Finset.filter_true_of_mem fun k _ => ?_
      rw [Fin.le_iff_val_le_val]
      omega
    rw [hfirst, hlast, Finset.sum_singleton, heven, add_zero]
  · rw [ite_eq_right hi] at hj
    have hbefore : j ∉ Finset.univ.filter (· ≤ i) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
      omega
    have happend : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· ≤ i)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    rw [happend, Finset.sum_insert hbefore, add_assoc, BooleanRing.add_self, add_zero]

open Classical in
/-- Inclusive prefix colors for an enumeration of a vertex fiber give the
sector differences of its cyclic successor, including wraparound when the
weights sum to zero on the fiber. -/
theorem color_add_rotate_of_prefix
    (rank : ∀ v, {d : Dart G // d.vertex = v} ≃
      Fin (Fintype.card {d : Dart G // d.vertex = v}))
    (color weight : Dart G → Bool) (offset : ℕ → Bool)
    (hprefix : ∀ v (a : {d : Dart G // d.vertex = v}), color a.val = offset v +
      ∑ b : {d : Dart G // d.vertex = v}, if rank v b ≤ rank v a then weight b.val else 0)
    (heven : ∀ v, (∑ b : {d : Dart G // d.vertex = v}, weight b.val) = 0)
    (d : Dart G) :
    color ((ofFiberEquiv rank).rotate d) + color d = weight ((ofFiberEquiv rank).rotate d) := by
  classical
  let v := d.vertex
  let a : {d : Dart G // d.vertex = v} := ⟨d, rfl⟩
  let i := rank v a
  let j := finRotate _ i
  let b := (rank v).symm j
  rw [show (ofFiberEquiv rank).rotate d = b.val from rotate_ofFiberEquiv rank v a]
  change color b.val + color a.val = weight b.val
  let w (k : Fin (Fintype.card {d : Dart G // d.vertex = v})) := weight ((rank v).symm k).val
  have hpref (k : Fin (Fintype.card {d : Dart G // d.vertex = v})) :
      (∑ z : {d : Dart G // d.vertex = v}, if rank v z ≤ k then weight z.val else 0) =
        ∑ l, if l ≤ k then w l else 0 := by
    simpa only [w, Equiv.apply_symm_apply] using
      ((rank v).symm.sum_comp
        (fun z => if rank v z ≤ k then weight z.val else 0)).symm
  have hw : ∑ k, w k = 0 :=
    ((rank v).symm.sum_comp fun z => weight z.val).trans (heven v)
  have hb : rank v b = j := Equiv.apply_symm_apply _ _
  rw [hprefix v b, hprefix v a, hb, hpref, hpref]
  calc
    _ = (offset v + offset v) +
        ((∑ k, if k ≤ j then w k else 0) + (∑ k, if k ≤ i then w k else 0)) := by abel
    _ = weight b.val := by
      rw [BooleanRing.add_self, zero_add, sum_prefix_add_sum_prefix_finRotate w hw i]

end Cslib.Complexity.Graph.RotationSystem
