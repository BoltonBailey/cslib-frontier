/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Fusion.RealCertificate.TriangleDag
public import CslibFrontier.Computability.Circuit.Fusion.Semifilter
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.RealProtocol
import CslibFrontier.Computability.Circuit.Fusion.Certificate
import CslibFrontier.Computability.Communication.Announce
import Mathlib.Tactic.Linarith

/-!
# Ordered-Value Semifilter Fusion and `PairCertificate → RealProtocol` Extraction

Develops ordered-value semifilter covers (`TrianglePairCover`) above `TriangleDag`, lossless
`MonRealDAG` and `PairCover` embeddings, and non-adaptive real-protocol extraction extending
`PairCertificate` [CavalarOliveira2025]:

* `TrianglePair`, `TrianglePair.fiberPair`, `TrianglePair.ofSetPair`, and `TrianglePairCover`:
  ordered comparison triangle pairs and covers defeating admissible semifilter witnesses.
* `TrianglePairCover.ofMonRealDAG` and `PairCover.toTrianglePairCover`: exact `binCount`- and
  pair-count-preserving extraction from any `MonRealDAG n V` or Boolean `PairCover`.
* `TrianglePairCover.exists_realProtocol_local_exceedsAt` and
  `TrianglePairCover.exists_realProtocol_exceedsAt`: non-adaptive `RealProtocol` extraction of
  depth `≤ 2 * t` (Alice-local output) and `≤ 2 * t + Nat.clog 2 n` (public leaf output), proved
  tight on `TH_2^5` by `not_exists_realProtocol_depth_le_two_mul_th2`.
* `exists_trianglePairCover_th2_length_one` and `trianglePairCover_length_one_disjoint`:
  unconditional `t = 1` upper bound on `TH_2^n` and the disjoint-fiber criterion for length-one
  covers.

## Main definitions

* `Cslib.Circuits.Fusion.TrianglePair`, `Cslib.Circuits.Fusion.TrianglePair.fiberPair`,
  `Cslib.Circuits.Fusion.TrianglePair.ofSetPair`, `Cslib.Circuits.Fusion.TrianglePairCover`,
  `Cslib.Circuits.Fusion.TrianglePairCover.ofMonRealDAG`,
  `Cslib.Circuits.Fusion.PairCover.toTrianglePairCover`.

## Main results

* `Cslib.Circuits.Fusion.TrianglePair.fiberPair_ofSetPair`: recovery of embedded fiber pairs for
  `v₀ < v₁`.
* `Cslib.Circuits.Fusion.TrianglePairCover.length_ofMonRealDAG`,
  `Cslib.Circuits.Fusion.PairCover.length_toTrianglePairCover`: exact cover-length bounds.
* `Cslib.Circuits.Fusion.TrianglePairCover.exists_realProtocol_local_exceedsAt`,
  `Cslib.Circuits.Fusion.TrianglePairCover.exists_realProtocol_exceedsAt`,
  `Cslib.Circuits.Fusion.not_exists_realProtocol_depth_le_two_mul_th2`: ordered-value fusion
  extraction, real-protocol compilation, and public-leaf depth tightness.
* `Cslib.Circuits.Fusion.exists_trianglePairCover_th2_length_one`,
  `Cslib.Circuits.Fusion.trianglePairCover_length_one_disjoint`: `t = 1` upper bound on `TH_2^n`
  and disjoint-fiber necessary condition for length-one covers.

## References

* [B. P. Cavalar and I. C. Oliveira, *Boolean Circuit Complexity and Two-Dimensional Cover
  Problems*][CavalarOliveira2025]
-/

public section

namespace Cslib.Circuits.Fusion

open Finset Cslib.Communication Cslib.Logic.PL

/-! ### Part 3: Ordered-Value Semifilter Fusion & `PairCertificate → RealProtocol` -/

/-- A pair of ordered-comparison triangles on `X × Y`. -/
structure TrianglePair (X Y V : Type*) [Preorder V] where
  /-- First comparison triangle. -/
  leftTri : RealTriangle X Y V
  /-- Second comparison triangle. -/
  rightTri : RealTriangle X Y V

/-- Complementary upper-level fiber pair `(p.leftTri.fiber x, p.rightTri.fiber x)` at `x : X`. -/
@[expose] def TrianglePair.fiberPair {X Y V : Type*} [Preorder V]
    (p : TrianglePair X Y V) (x : X) : Set Y × Set Y :=
  (p.leftTri.fiber x, p.rightTri.fiber x)

/-- Embed a fiber pair `p : Set Y × Set Y` as a constant-Alice, indicator-Bob `TrianglePair` on
`X × Y` taking values `v₀, v₁ : V`. -/
noncomputable def TrianglePair.ofSetPair {X Y V : Type*} [Preorder V] (v₀ v₁ : V)
    (p : Set Y × Set Y) : TrianglePair X Y V :=
  ⟨⟨fun _ => v₁, fun y => @ite _ (y ∈ p.fst) (Classical.propDecidable _) v₁ v₀⟩,
   ⟨fun _ => v₁, fun y => @ite _ (y ∈ p.snd) (Classical.propDecidable _) v₁ v₀⟩⟩

/-- When `v₀ < v₁`, the fiber pair of `TrianglePair.ofSetPair v₀ v₁ p` at any `x` equals `p`. -/
theorem TrianglePair.fiberPair_ofSetPair {X Y V : Type*} [Preorder V] {v₀ v₁ : V}
    (hlt : v₀ < v₁) (p : Set Y × Set Y) (x : X) :
    (TrianglePair.ofSetPair (X := X) v₀ v₁ p).fiberPair x = p := by
  have hside (S : Set Y) :
      {y : Y | v₁ ≤ @ite _ (y ∈ S) (Classical.propDecidable _) v₁ v₀} = S := by
    ext y
    change (v₁ ≤ @ite _ (y ∈ S) (Classical.propDecidable _) v₁ v₀) ↔ y ∈ S
    by_cases hy : y ∈ S
    · rw [ite_eq_left hy]
      exact ⟨fun _ => hy, fun _ => le_rfl⟩
    · rw [ite_eq_right hy]
      exact ⟨fun h => absurd h (not_le_of_gt hlt), fun h => absurd h hy⟩
  exact Prod.ext (hside p.fst) (hside p.snd)

/-- Finite list of ordered-comparison triangle pairs defeating every admissible semifilter witness
above `target`. -/
structure TrianglePairCover {U : Type*} {n : ℕ} (target : Set U)
    (input : Fin n → Set U) (V : Type*) [Preorder V]
    (admissible : Semifilter ↥(targetᶜ) → Prop := fun _ => True) where
  /-- Listed triangle pairs between `target` and `targetᶜ`. -/
  pairs : List (TrianglePair target ↥(targetᶜ) V)
  /-- Every admissible semifilter witness fails to preserve some listed triangle pair's fiber. -/
  isCover : ∀ w : SemifilterWitness target input admissible,
    ¬ ∀ p ∈ pairs, w.filter.PreservesPair (p.fiberPair w.point)

private def gateTrianglePair? {n : ℕ} {V : Type*} [Preorder V]
    {target : Set (BitString n)} (D : CuttingPlanes.MonRealDAG n V) (t : Fin D.size) :
    Option (TrianglePair target ↥(targetᶜ) V) :=
  match D.gates t with
  | .bin i j _ _ =>
      let wi : Fin D.size := ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩
      let wj : Fin D.size := ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩
      some ⟨⟨fun x => D.evalWire x.val wi, fun y => D.evalWire y.val wi⟩,
            ⟨fun x => D.evalWire x.val wj, fun y => D.evalWire y.val wj⟩⟩
  | _ => none

private theorem length_filterMap_gateTrianglePair {n : ℕ} {V : Type*} [Preorder V]
    {target : Set (BitString n)} (D : CuttingPlanes.MonRealDAG n V) :
    ∀ ls : List (Fin D.size),
      (ls.filterMap (gateTrianglePair? (target := target) D)).length =
        ls.countP (fun t => (D.gates t).isBin)
  | [] => rfl
  | t :: ts => by
    rw [List.filterMap_cons]
    have ih := length_filterMap_gateTrianglePair (target := target) D ts
    have hgt : gateTrianglePair? (target := target) D t =
        match D.gates t with
        | .bin i j _ _ =>
            let wi : Fin D.size := ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩
            let wj : Fin D.size := ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩
            some ⟨⟨fun x => D.evalWire x.val wi, fun y => D.evalWire y.val wi⟩,
                  ⟨fun x => D.evalWire x.val wj, fun y => D.evalWire y.val wj⟩⟩
        | _ => none := rfl
    rw [hgt]
    cases hg : D.gates t
    · simp only [List.countP_cons_of_neg, hg, CuttingPlanes.MonRealGate.isBin,
        Bool.false_eq_true, not_false_eq_true, ih]
    · simp only [List.countP_cons_of_neg, hg, CuttingPlanes.MonRealGate.isBin,
        Bool.false_eq_true, not_false_eq_true, ih]
    · simp only [List.countP_cons_of_neg, hg, CuttingPlanes.MonRealGate.isBin,
        Bool.false_eq_true, not_false_eq_true, ih]
    · simp only [List.length_cons, List.countP_cons_of_pos, hg,
        CuttingPlanes.MonRealGate.isBin, ih]

private theorem ofMonRealDAG_isCover {n : ℕ} {V : Type*} [Preorder V]
    {target : Set (BitString n)} (D : CuttingPlanes.MonRealDAG n V)
    (hsep : ∀ x ∈ target, ∀ y ∈ targetᶜ, ¬ D.eval x ≤ D.eval y)
    {admissible : Semifilter ↥(targetᶜ) → Prop}
    (w : SemifilterWitness target (fun i => {x : BitString n | x i = true}) admissible)
    (hp : ∀ p ∈ (List.finRange D.size).filterMap (gateTrianglePair? (target := target) D),
      w.filter.PreservesPair (p.fiberPair w.point)) : False := by
  have hwire : ∀ (t : ℕ) (ht : t < D.size),
      w.filter {y : ↥(targetᶜ) | D.evalWire w.point.val ⟨t, ht⟩ ≤ D.evalWire y.val ⟨t, ht⟩} := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      cases hg : D.gates ⟨t, ht⟩ with
      | const c =>
        suffices heq : {y : ↥(targetᶜ) |
            D.evalWire w.point.val ⟨t, ht⟩ ≤ D.evalWire y.val ⟨t, ht⟩} = Set.univ from
          heq ▸ w.filter.apply_univ
        exact Set.eq_univ_iff_forall.mpr fun y => by
          simp only [D.evalWire_const _ ⟨t, ht⟩ c hg, Set.mem_ofPred_eq, le_rfl]
      | var e v₀ v₁ hle =>
        cases hxe : w.point.val e
        · suffices heq : {y : ↥(targetᶜ) |
              D.evalWire w.point.val ⟨t, ht⟩ ≤ D.evalWire y.val ⟨t, ht⟩} = Set.univ from
            heq ▸ w.filter.apply_univ
          ext y
          simp only [D.evalWire_var _ ⟨t, ht⟩ e v₀ v₁ hle hg, hxe, Bool.false_eq_true,
            ↓reduceIte, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          cases y.val e <;> first | exact le_rfl | exact hle
        · refine w.filter.monotone (fun y hy => ?_) (w.above e hxe)
          simp only [D.evalWire_var _ ⟨t, ht⟩ e v₀ v₁ hle hg, hxe, show y.val e = true from hy,
            ↓reduceIte, Set.mem_ofPred_eq, le_rfl]
      | unary i f hf =>
        refine w.filter.monotone (fun y hy => ?_) (ih i.val i.isLt (Nat.lt_trans i.isLt ht))
        simp only [D.evalWire_unary _ ⟨t, ht⟩ i f hf hg, Set.mem_ofPred_eq]
        exact hf hy
      | bin i j g hgm =>
        let wi : Fin D.size := ⟨i.val, Nat.lt_trans i.isLt ht⟩
        let wj : Fin D.size := ⟨j.val, Nat.lt_trans j.isLt ht⟩
        let p : TrianglePair target ↥(targetᶜ) V :=
          ⟨⟨fun x => D.evalWire x.val wi, fun y => D.evalWire y.val wi⟩,
           ⟨fun x => D.evalWire x.val wj, fun y => D.evalWire y.val wj⟩⟩
        have hp_mem : p ∈ (List.finRange D.size).filterMap
            (gateTrianglePair? (target := target) D) := by
          rw [List.mem_filterMap]
          refine ⟨⟨t, ht⟩, List.mem_finRange _, ?_⟩
          unfold gateTrianglePair?
          rw [hg]
        have hpres := hp p hp_mem (ih i.val i.isLt wi.isLt) (ih j.val j.isLt wj.isLt)
        refine w.filter.monotone (fun y hy => ?_) hpres
        simp only [D.evalWire_bin _ ⟨t, ht⟩ i j g hgm hg, Set.mem_ofPred_eq]
        exact hgm hy.left hy.right
  have hout := hwire (D.size - 1) (Nat.sub_lt D.hPos Nat.zero_lt_one)
  have hemp : {y : ↥(targetᶜ) |
      D.evalWire w.point.val ⟨D.size - 1, Nat.sub_lt D.hPos Nat.zero_lt_one⟩ ≤
        D.evalWire y.val ⟨D.size - 1, Nat.sub_lt D.hPos Nat.zero_lt_one⟩} = ∅ := by
    ext y
    exact ⟨fun hle => absurd hle (hsep w.point.val w.point.property y.val y.property),
      fun h => nomatch h⟩
  rw [hemp] at hout
  exact w.filter.not_apply_empty hout

/-- Exact `binCount`-preserving extraction from any `MonRealDAG n V` over an arbitrary
`[Preorder V]` (constants, input wires, and monotone unary gates cost zero). -/
def TrianglePairCover.ofMonRealDAG {n : ℕ} {V : Type*} [Preorder V]
    {target : Set (BitString n)} (D : CuttingPlanes.MonRealDAG n V)
    (hsep : ∀ x ∈ target, ∀ y ∈ targetᶜ, ¬ D.eval x ≤ D.eval y)
    (admissible : Semifilter ↥(targetᶜ) → Prop := fun _ => True) :
    TrianglePairCover target (fun i => {x : BitString n | x i = true}) V admissible where
  pairs := (List.finRange D.size).filterMap (gateTrianglePair? (target := target) D)
  isCover w hp := ofMonRealDAG_isCover D hsep w hp

/-- `TrianglePairCover.ofMonRealDAG` produces a cover of exact length `D.binCount`. -/
@[simp] theorem TrianglePairCover.length_ofMonRealDAG {n : ℕ} {V : Type*} [Preorder V]
    {target : Set (BitString n)} (D : CuttingPlanes.MonRealDAG n V)
    (hsep : ∀ x ∈ target, ∀ y ∈ targetᶜ, ¬ D.eval x ≤ D.eval y)
    (admissible : Semifilter ↥(targetᶜ) → Prop := fun _ => True) :
    (TrianglePairCover.ofMonRealDAG D hsep admissible).pairs.length = D.binCount :=
  length_filterMap_gateTrianglePair D (List.finRange D.size)

/-- Lossless embedding of a Boolean `PairCover` into `TrianglePairCover` over `Bool`. -/
noncomputable def PairCover.toTrianglePairCover {U : Type*} {n : ℕ} {target : Set U}
    {input : Fin n → Set U} {admissible : Semifilter ↥(targetᶜ) → Prop}
    (c : PairCover target input admissible) :
    TrianglePairCover target input Bool admissible where
  pairs := c.pairs.map (TrianglePair.ofSetPair false true)
  isCover w hp :=
    c.isCover w fun p hp_mem =>
      TrianglePair.fiberPair_ofSetPair Bool.false_lt_true p w.point ▸
        hp _ (List.mem_map_of_mem hp_mem)

/-- `PairCover.toTrianglePairCover` preserves exact pair count. -/
@[simp] theorem PairCover.length_toTrianglePairCover {U : Type*} {n : ℕ} {target : Set U}
    {input : Fin n → Set U} {admissible : Semifilter ↥(targetᶜ) → Prop}
    (c : PairCover target input admissible) :
    c.toTrianglePairCover.pairs.length = c.pairs.length :=
  List.length_map _

private theorem trianglePairCover_compactInvalid {n : ℕ} {target : Set (BitString n)}
    (c : TrianglePairCover target (fun i => {x : BitString n | x i = true}) ℝ Semifilter.IsUltra)
    (x : target)
    (y : Fin (PairCertificate.compactSize (c.pairs.map fun p => p.fiberPair x)) → Bool) :
    PairCertificate.compactInvalid (c.pairs.map fun p => p.fiberPair x)
      (fun i => {u : ↥(targetᶜ) | u.val i = true}) x.val y := by
  classical
  let fx := c.pairs.map fun p => p.fiberPair x
  let sources : Fin n → Set ↥(targetᶜ) := fun i => {u | u.val i = true}
  rw [← PairCertificate.invalid_expandLabels_iff]
  by_contra hnot
  obtain ⟨F, hF, hl, ha⟩ :=
    PairCertificate.exists_filter_of_not_invalid fx sources x.val
      (PairCertificate.expandLabels fx y) hnot
  have hnb := PairCertificate.not_breaksPair_expandLabels fx y
  refine c.isCover ⟨x, F, hF, fun i hi => ha i hi⟩ fun p hp hleft hright => ?_
  have hp_fx : p.fiberPair x ∈ fx := List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨idx, hget⟩ := List.mem_iff_get.mp hp_fx
  by_contra hinter
  refine hnb ⟨idx, ?_, ?_, ?_⟩
  · exact (hl (some (PairCertificate.left fx idx))).mp
      (by simpa only [PairCertificate.sets_left, hget] using hleft)
  · exact (hl (some (PairCertificate.right fx idx))).mp
      (by simpa only [PairCertificate.sets_right, hget] using hright)
  · rw [Bool.eq_false_iff]
    intro hk
    exact hinter (by
      have hmem := (hl (some (PairCertificate.inter fx idx))).mpr hk
      simpa only [PairCertificate.sets_inter, hget] using hmem)

private noncomputable def buildNonAdaptiveQueries {X Y Z : Type*} :
    ∀ (qs : List (RealTriangle X Y ℝ)),
      ((Fin qs.length → Bool) → Z) →
      StabbingPlanes.RealProtocol X Y Z
  | [], leafFn => .output (leafFn Fin.elim0)
  | q :: qs, leafFn =>
      .query (fun x => -q.alice x) (fun y => -q.bob y)
        (buildNonAdaptiveQueries qs fun f => leafFn (Fin.cons false f))
        (buildNonAdaptiveQueries qs fun f => leafFn (Fin.cons true f))

private theorem depth_buildNonAdaptiveQueries {X Y Z : Type*} :
    ∀ (qs : List (RealTriangle X Y ℝ)) (leafFn : (Fin qs.length → Bool) → Z),
      (buildNonAdaptiveQueries qs leafFn).depth ≤ qs.length
  | [], _ => le_rfl
  | _ :: qs, leafFn => by
      dsimp only [buildNonAdaptiveQueries, StabbingPlanes.RealProtocol.depth, List.length_cons]
      have h1 := depth_buildNonAdaptiveQueries qs (fun f => leafFn (Fin.cons false f))
      have h2 := depth_buildNonAdaptiveQueries qs (fun f => leafFn (Fin.cons true f))
      omega

private theorem run_buildNonAdaptiveQueries {X Y Z : Type*} :
    ∀ (qs : List (RealTriangle X Y ℝ)) (leafFn : (Fin qs.length → Bool) → Z) (x : X) (y : Y),
      (buildNonAdaptiveQueries qs leafFn).run x y =
        leafFn (fun idx => @decide ((qs[idx.val]).alice x ≤ (qs[idx.val]).bob y)
          (Classical.propDecidable _))
  | [], leafFn, _, _ => congrArg leafFn (funext fun idx => Fin.elim0 idx)
  | q :: qs, leafFn, x, y => by
      dsimp only [buildNonAdaptiveQueries, StabbingPlanes.RealProtocol.run]
      by_cases hlt : -q.alice x < -q.bob y
      · rw [ite_eq_left hlt, run_buildNonAdaptiveQueries]
        congr 1
        funext idx
        refine Fin.cases ?_ (fun j => ?_) idx
        · have hnotle : ¬ (q.alice x ≤ q.bob y) := by linarith
          simp only [Fin.cons_zero, Fin.val_zero, List.getElem_cons_zero]
          exact (decide_eq_false hnotle).symm
        · simp only [Fin.cons_succ, Fin.val_succ, List.getElem_cons_succ]
      · rw [ite_eq_right hlt, run_buildNonAdaptiveQueries]
        congr 1
        funext idx
        refine Fin.cases ?_ (fun j => ?_) idx
        · have hle : q.alice x ≤ q.bob y := by linarith
          simp only [Fin.cons_zero, Fin.val_zero, List.getElem_cons_zero]
          exact (decide_eq_true hle).symm
        · simp only [Fin.cons_succ, Fin.val_succ, List.getElem_cons_succ]

private def compactAnswersCert {X Y V : Type*} [Preorder V] {m : ℕ}
    (pairs : List (TrianglePair X Y V)) (hm : m = 2 * pairs.length)
    (ans : Fin m → Bool) (x : X) :
    Fin (PairCertificate.compactSize (pairs.map fun p => p.fiberPair x)) → Bool :=
  have hfx : (pairs.map fun p => p.fiberPair x).length = pairs.length := List.length_map _
  Fin.append
    (fun i => ans ⟨i.val, by
      have hi : i.val < pairs.length := hfx ▸ i.isLt
      omega⟩)
    (fun i => ans ⟨pairs.length + i.val, by
      have hi : i.val < pairs.length := hfx ▸ i.isLt
      omega⟩)

/-- **Alice-local `RealProtocol` extraction from `TrianglePairCover`** (original extension of
`PairCertificate` [Cavalar and Oliveira][CavalarOliveira2025]): for `1 ≤ n`, `2 * c.pairs.length`
non-adaptive real comparisons determine an Alice-local coordinate map `BitString n → Fin n` solving
`ExceedsAt` on `target × targetᶜ`. -/
theorem TrianglePairCover.exists_realProtocol_local_exceedsAt {n : ℕ} (hn : 1 ≤ n)
    {target : Set (BitString n)}
    (c : TrianglePairCover target (fun i => {x : BitString n | x i = true}) ℝ Semifilter.IsUltra) :
    ∃ P : StabbingPlanes.RealProtocol (BitString n) (BitString n) (BitString n → Fin n),
      P.depth ≤ 2 * c.pairs.length ∧
      ∀ x ∈ target, ∀ y ∈ targetᶜ, ExceedsAt x y (P.run x y x) := by
  classical
  let extendTri (T : RealTriangle target ↥(targetᶜ) ℝ) :
      RealTriangle (BitString n) (BitString n) ℝ :=
    ⟨fun x => if hx : x ∈ target then T.alice ⟨x, hx⟩ else 0,
     fun y => if hy : y ∈ targetᶜ then T.bob ⟨y, hy⟩ else 0⟩
  let qsL : List (RealTriangle (BitString n) (BitString n) ℝ) :=
    c.pairs.map fun p => extendTri p.leftTri
  let qsR : List (RealTriangle (BitString n) (BitString n) ℝ) :=
    c.pairs.map fun p => extendTri p.rightTri
  let qs := qsL ++ qsR
  have hqs_len : qs.length = 2 * c.pairs.length := by
    simp only [qs, qsL, qsR, List.length_append, List.length_map]
    omega
  let leafFn (ans : Fin qs.length → Bool) (x : BitString n) : Fin n :=
    if hx : x ∈ target then
      let fx := c.pairs.map fun p => p.fiberPair ⟨x, hx⟩
      let yCert := compactAnswersCert c.pairs hqs_len ans ⟨x, hx⟩
      if hex' : ∃ l : Fin n, ∀ u : ↥(targetᶜ),
          yCert = PairCertificate.compactPointLabels fx u → ExceedsAt x u.val l then
        hex'.choose
      else ⟨0, hn⟩
    else ⟨0, hn⟩
  refine ⟨buildNonAdaptiveQueries qs leafFn,
    (depth_buildNonAdaptiveQueries qs leafFn).trans (le_of_eq hqs_len), ?_⟩
  intro x hx y hy
  rw [run_buildNonAdaptiveQueries]
  let ans : Fin qs.length → Bool := fun idx =>
    decide ((qs[idx.val]).alice x ≤ (qs[idx.val]).bob y)
  change ExceedsAt x y (leafFn ans x)
  dsimp only [leafFn]
  rw [dite_eq_left hx]
  let xSub : target := ⟨x, hx⟩
  let uSub : ↥(targetᶜ) := ⟨y, hy⟩
  let fx := c.pairs.map fun p => p.fiberPair xSub
  let yCert := compactAnswersCert c.pairs hqs_len ans xSub
  have hyCert_eq : yCert = PairCertificate.compactPointLabels fx uSub := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · dsimp only [yCert, compactAnswersCert, PairCertificate.compactPointLabels,
        PairCertificate.pointLabels]
      simp only [fx, Fin.append_left, PairCertificate.sets_left]
      have hiLt : i.val < c.pairs.length := by simpa only [List.length_map] using i.isLt
      have hltL : i.val < qsL.length := by
        simp only [qsL, List.length_map]
        exact hiLt
      have hq_get : qs[i.val]'(by omega) = extendTri (c.pairs[i.val]'hiLt).leftTri := by
        dsimp only [qs]
        rw [List.getElem_append_left hltL]
        simp only [qsL, List.getElem_map]
      have hfx_get : (fx.get i).fst = (c.pairs[i.val]'hiLt).leftTri.fiber xSub := by
        dsimp only [fx]
        rw [List.get_eq_getElem, List.getElem_map]
        rfl
      dsimp only [ans]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hq_get, hfx_get]
      dsimp only [extendTri, RealTriangle.fiber]
      rw [dite_eq_left hx, dite_eq_left hy]
      rfl
    · dsimp only [yCert, compactAnswersCert, PairCertificate.compactPointLabels,
        PairCertificate.pointLabels]
      simp only [fx, Fin.append_right, PairCertificate.sets_right]
      have hiLt : i.val < c.pairs.length := by simpa only [List.length_map] using i.isLt
      have hlenL : qsL.length = c.pairs.length := List.length_map _
      have hq_get : qs[c.pairs.length + i.val]'(by omega) =
          extendTri (c.pairs[i.val]'hiLt).rightTri := by
        dsimp only [qs]
        rw [List.getElem_append_right (hlenL ▸ Nat.le_add_right _ _)]
        simp only [hlenL, Nat.add_sub_cancel_left, qsR, List.getElem_map]
      have hfx_get : (fx.get i).snd = (c.pairs[i.val]'hiLt).rightTri.fiber xSub := by
        dsimp only [fx]
        rw [List.get_eq_getElem, List.getElem_map]
        rfl
      dsimp only [ans]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hq_get, hfx_get]
      dsimp only [extendTri, RealTriangle.fiber]
      rw [dite_eq_left hx, dite_eq_left hy]
      rfl
  have hInvX := trianglePairCover_compactInvalid c xSub yCert
  have hNotInvU : ¬ PairCertificate.compactInvalid fx
      (fun i => {z : ↥(targetᶜ) | z.val i = true}) uSub.val yCert := by
    rw [hyCert_eq, ← PairCertificate.invalid_expandLabels_iff,
      PairCertificate.expandLabels_compactPointLabels]
    exact PairCertificate.not_invalid_pointLabels fx _ uSub.val uSub (fun _ hl => hl)
  have hUnivL : ∃ l : Fin n, ∀ u' : ↥(targetᶜ),
      yCert = PairCertificate.compactPointLabels fx u' → ExceedsAt x u'.val l := by
    let sources : Fin n → Set ↥(targetᶜ) := fun i => {z | z.val i = true}
    let yExp := PairCertificate.expandLabels fx yCert
    have hNotInSet : ∀ {s : Set ↥(targetᶜ)},
        (s = ∅ ∨ (∃ i, yCert (Fin.castAdd fx.length i) = false ∧ s = (fx.get i).fst) ∨
          (∃ i, yCert (Fin.natAdd fx.length i) = false ∧ s = (fx.get i).snd)) →
        PairCertificate.conflicts fx sources x yExp s →
        ∃ l : Fin n, ∀ u' : ↥(targetᶜ),
          yCert = PairCertificate.compactPointLabels fx u' → ExceedsAt x u'.val l := by
      intro s hs hcx
      have hu_notin_s : ∀ u' : ↥(targetᶜ),
          yCert = PairCertificate.compactPointLabels fx u' → u' ∉ s := by
        intro u' hu' hmem_s
        rcases hs with rfl | ⟨i, hyi, rfl⟩ | ⟨i, hyi, rfl⟩
        · exact hmem_s
        · rw [hu'] at hyi
          simp only [PairCertificate.compactPointLabels, Fin.append_left,
            PairCertificate.pointLabels, PairCertificate.sets_left] at hyi
          exact (of_decide_eq_false hyi) hmem_s
        · rw [hu'] at hyi
          simp only [PairCertificate.compactPointLabels, Fin.append_right,
            PairCertificate.pointLabels, PairCertificate.sets_right] at hyi
          exact (of_decide_eq_false hyi) hmem_s
      have hNotConfU : ¬ PairCertificate.conflicts fx sources uSub.val yExp s := by
        intro hc_u
        rcases hs with rfl | ⟨i, hyi, rfl⟩ | ⟨i, hyi, rfl⟩
        · exact hNotInvU (Or.inl hc_u)
        · exact hNotInvU (Or.inr (Or.inl ⟨i, hyi, hc_u⟩))
        · exact hNotInvU (Or.inr (Or.inr ⟨i, hyi, hc_u⟩))
      rcases hcx with h1 | h2 | ⟨l, hsub, hxl⟩
      · exact absurd (Or.inl h1) hNotConfU
      · exact absurd (Or.inr (Or.inl h2)) hNotConfU
      · refine ⟨l, fun u' hu' => ⟨hxl, ?_⟩⟩
        have hnot_src : u' ∉ sources l := fun hm => hu_notin_s u' hu' (hsub hm)
        cases hul : u'.val l
        · rfl
        · exact absurd hul hnot_src
    rcases hInvX with hc0 | ⟨i, hyi, hci⟩ | ⟨i, hyi, hci⟩
    · exact hNotInSet (Or.inl rfl) hc0
    · exact hNotInSet (Or.inr (Or.inl ⟨i, hyi, rfl⟩)) hci
    · exact hNotInSet (Or.inr (Or.inr ⟨i, hyi, rfl⟩)) hci
  rw [dite_eq_left hUnivL]
  exact hUnivL.choose_spec uSub hyCert_eq

private def protocolToReal {X Y Z : Type*} :
    Protocol X Y Z → StabbingPlanes.RealProtocol X Y Z
  | .output z => .output z
  | .alice send p₀ p₁ =>
      .query (fun x => if send x then (1 : ℝ) else (-1 : ℝ)) (fun _ => (0 : ℝ))
        (protocolToReal p₀) (protocolToReal p₁)
  | .bob send p₀ p₁ =>
      .query (fun _ => (0 : ℝ)) (fun y => if send y then (-1 : ℝ) else (1 : ℝ))
        (protocolToReal p₀) (protocolToReal p₁)

private theorem run_protocolToReal {X Y Z : Type*} (p : Protocol X Y Z) (x : X) (y : Y) :
    (protocolToReal p).run x y = p.run x y := by
  induction p with
  | output _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    dsimp only [protocolToReal, StabbingPlanes.RealProtocol.run, Protocol.run]
    by_cases hs : send x = true
    · have hq : ¬ ((if send x = true then (1 : ℝ) else (-1 : ℝ)) < 0) := by
        rw [ite_eq_left hs]
        norm_num
      rw [ite_eq_right hq, hs, Bool.cond_true, ih₁]
    · have hq : (if send x = true then (1 : ℝ) else (-1 : ℝ)) < 0 := by
        rw [ite_eq_right hs]
        norm_num
      rw [ite_eq_left hq, Bool.eq_false_iff.mpr hs, Bool.cond_false, ih₀]
  | bob send p₀ p₁ ih₀ ih₁ =>
    dsimp only [protocolToReal, StabbingPlanes.RealProtocol.run, Protocol.run]
    by_cases hs : send y = true
    · have hq : ¬ ((0 : ℝ) < (if send y = true then (-1 : ℝ) else (1 : ℝ))) := by
        rw [ite_eq_left hs]
        norm_num
      rw [ite_eq_right hq, hs, Bool.cond_true, ih₁]
    · have hq : (0 : ℝ) < (if send y = true then (-1 : ℝ) else (1 : ℝ)) := by
        rw [ite_eq_right hs]
        norm_num
      rw [ite_eq_left hq, Bool.eq_false_iff.mpr hs, Bool.cond_false, ih₀]

private theorem depth_protocolToReal {X Y Z : Type*} (p : Protocol X Y Z) :
    (protocolToReal p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    dsimp only [protocolToReal, StabbingPlanes.RealProtocol.depth, Protocol.depth]
    omega

private def bindRealProtocol {X Y Z W : Type*}
    (P : StabbingPlanes.RealProtocol X Y Z)
    (kFn : Z → StabbingPlanes.RealProtocol X Y W) :
    StabbingPlanes.RealProtocol X Y W :=
  match P with
  | .output z => kFn z
  | .query a b l r => .query a b (bindRealProtocol l kFn) (bindRealProtocol r kFn)

private theorem run_bindRealProtocol {X Y Z W : Type*}
    (P : StabbingPlanes.RealProtocol X Y Z)
    (kFn : Z → StabbingPlanes.RealProtocol X Y W) (x : X) (y : Y) :
    (bindRealProtocol P kFn).run x y = (kFn (P.run x y)).run x y := by
  induction P with
  | output z => rfl
  | query a b l r ihl ihr =>
    dsimp only [bindRealProtocol, StabbingPlanes.RealProtocol.run]
    split_ifs <;> [exact ihl; exact ihr]

private theorem depth_bindRealProtocol_le {X Y Z W : Type*}
    (P : StabbingPlanes.RealProtocol X Y Z)
    (kFn : Z → StabbingPlanes.RealProtocol X Y W) {d : ℕ}
    (hd : ∀ z, (kFn z).depth ≤ d) :
    (bindRealProtocol P kFn).depth ≤ P.depth + d := by
  induction P with
  | output z =>
    dsimp only [bindRealProtocol, StabbingPlanes.RealProtocol.depth]
    simpa only [zero_add] using hd z
  | query a b l r ihl ihr =>
    dsimp only [bindRealProtocol, StabbingPlanes.RealProtocol.depth]
    omega

/-- **Public-leaf `RealProtocol` extraction from `TrianglePairCover`**: for `1 ≤ n`, appending
Alice's `Nat.clog 2 n`-bit announcement (`Protocol.exists_run_eq_left`) announces Alice's witness
coordinate at a constant protocol leaf, solving `ExceedsAt` in total depth
`≤ 2 * c.pairs.length + Nat.clog 2 n`. -/
theorem TrianglePairCover.exists_realProtocol_exceedsAt {n : ℕ} (hn : 1 ≤ n)
    {target : Set (BitString n)}
    (c : TrianglePairCover target (fun i => {x : BitString n | x i = true}) ℝ Semifilter.IsUltra) :
    ∃ P : StabbingPlanes.RealProtocol (BitString n) (BitString n) (Fin n),
      P.depth ≤ 2 * c.pairs.length + Nat.clog 2 n ∧
      P.Solves ExceedsAt target targetᶜ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨Ploc, hdLoc, hLoc⟩ := c.exists_realProtocol_local_exceedsAt hn
  let ann (outFn : BitString n → Fin n) :=
    Protocol.exists_run_eq_left (Y := BitString n) outFn
  let kFn (outFn : BitString n → Fin n) :
      StabbingPlanes.RealProtocol (BitString n) (BitString n) (Fin n) :=
    protocolToReal (ann outFn).choose
  refine ⟨bindRealProtocol Ploc kFn, ?_, ?_⟩
  · refine (depth_bindRealProtocol_le Ploc kFn fun outFn => ?_).trans
      (Nat.add_le_add_right hdLoc _)
    rw [depth_protocolToReal]
    simpa only [Fintype.card_fin] using (ann outFn).choose_spec.1
  · intro x hx y hy
    rw [run_bindRealProtocol]
    dsimp only [kFn]
    rw [run_protocolToReal, (ann (Ploc.run x y)).choose_spec.2 x y]
    exact hLoc x hx y hy

/-- **Unconditional `t = 1` upper bound on `TH_2^n`**: for every `n : ℕ`, a single `TrianglePair`
over `ℤ` defeats every unrestricted semifilter witness on `TH_2^n` (for `n ≥ 3`, this strictly
separates unconstrained `TrianglePairCover` (`1`) from Boolean `PairCover` (`⌈log₂ n⌉`) and
`MonRealDAG.binCount` (`n - 1`)). -/
theorem exists_trianglePairCover_th2_length_one (n : ℕ) :
    ∃ c : TrianglePairCover {x : BitString n | 2 ≤ (univ.filter fun i => x i = true).card}
      (fun i => {x : BitString n | x i = true}) ℤ (fun _ => True),
      c.pairs.length = 1 := by
  classical
  let target : Set (BitString n) := {x | 2 ≤ (univ.filter fun i => x i = true).card}
  let leftA (x : target) : ℤ :=
    let S := univ.filter fun i : Fin n => x.val i = true
    have hx2 : 2 ≤ S.card := x.property
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    (n : ℤ) - ((S.min' hS).val : ℤ)
  let rightA (x : target) : ℤ :=
    let S := univ.filter fun i : Fin n => x.val i = true
    have hx2 : 2 ≤ S.card := x.property
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    ((S.max' hS).val : ℤ) + 1
  let leftB (y : ↥(targetᶜ)) : ℤ :=
    let S := univ.filter fun i : Fin n => y.val i = true
    if hS : S.Nonempty then (n : ℤ) - ((S.min' hS).val : ℤ) else 0
  let rightB (y : ↥(targetᶜ)) : ℤ :=
    let S := univ.filter fun i : Fin n => y.val i = true
    if hS : S.Nonempty then ((S.max' hS).val : ℤ) + 1 else 0
  let p : TrianglePair target ↥(targetᶜ) ℤ := ⟨⟨leftA, leftB⟩, ⟨rightA, rightB⟩⟩
  refine ⟨⟨[p], ?_⟩, rfl⟩
  intro w hp
  have hp0 := hp p (List.mem_singleton_self p)
  let Sx := univ.filter fun i : Fin n => w.point.val i = true
  have hSx_card : 2 ≤ Sx.card := w.point.property
  have hSx_ne : Sx.Nonempty := Finset.card_pos.mp (by omega)
  let i₀ := Sx.min' hSx_ne
  let j₀ := Sx.max' hSx_ne
  have hi₀_mem : i₀ ∈ Sx := Finset.min'_mem Sx hSx_ne
  have hj₀_mem : j₀ ∈ Sx := Finset.max'_mem Sx hSx_ne
  have hij_lt : i₀ < j₀ := by
    by_contra hnot
    have hge : j₀ ≤ i₀ := le_of_not_gt hnot
    have hsub : Sx ⊆ {i₀} := fun k hk =>
      Finset.mem_singleton.mpr (le_antisymm ((Finset.le_max' Sx k hk).trans hge)
        (Finset.min'_le Sx k hk))
    have hc1 : Sx.card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp only [card_singleton, le_rfl])
    omega
  have hUniqueY : ∀ (y : ↥(targetᶜ)) (k : Fin n),
      y.val k = true → (univ.filter fun i : Fin n => y.val i = true) = {k} := by
    intro y k hyk
    let Sy := univ.filter fun i : Fin n => y.val i = true
    have hy_lt : ¬ (2 ≤ Sy.card) := y.property
    have hk_mem : k ∈ Sy := mem_filter.mpr ⟨mem_univ k, hyk⟩
    have hcard1 : Sy.card ≤ 1 := by omega
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hk_mem, fun j hj =>
      Finset.card_le_one.mp hcard1 j hj k hk_mem⟩
  have hL_acc : w.filter (p.leftTri.fiber w.point) := by
    refine w.filter.monotone ?_ (w.above i₀ (mem_filter.mp hi₀_mem).right)
    intro y hy
    have hSy := hUniqueY y i₀ hy
    dsimp only [p, RealTriangle.fiber, leftA, leftB]
    change (n : ℤ) - (i₀.val : ℤ) ≤ _
    simp only [hSy, singleton_nonempty, ↓reduceDIte, min'_singleton, le_rfl]
  have hR_acc : w.filter (p.rightTri.fiber w.point) := by
    refine w.filter.monotone ?_ (w.above j₀ (mem_filter.mp hj₀_mem).right)
    intro y hy
    have hSy := hUniqueY y j₀ hy
    dsimp only [p, RealTriangle.fiber, rightA, rightB]
    change (j₀.val : ℤ) + 1 ≤ _
    simp only [hSy, singleton_nonempty, ↓reduceDIte, max'_singleton, le_rfl]
  have hInter : p.leftTri.fiber w.point ∩ p.rightTri.fiber w.point = ∅ := by
    ext y
    refine ⟨fun ⟨hL, hR⟩ => ?_, fun h => nomatch h⟩
    let Sy := univ.filter fun i : Fin n => y.val i = true
    by_cases hSy_ne : Sy.Nonempty
    · obtain ⟨k, hk⟩ := hSy_ne
      have hSy_eq : Sy = {k} := hUniqueY y k (mem_filter.mp hk).right
      dsimp only [p, RealTriangle.fiber, leftA, leftB, rightA, rightB] at hL hR
      change (n : ℤ) - (i₀.val : ℤ) ≤
        (if h : Sy.Nonempty then (n : ℤ) - ((Sy.min' h).val : ℤ) else 0) at hL
      change (j₀.val : ℤ) + 1 ≤
        (if h : Sy.Nonempty then ((Sy.max' h).val : ℤ) + 1 else 0) at hR
      simp only [hSy_eq, singleton_nonempty, ↓reduceDIte, min'_singleton, max'_singleton] at hL hR
      have : i₀.val < j₀.val := hij_lt
      omega
    · dsimp only [p, RealTriangle.fiber, leftA, leftB] at hL
      change (n : ℤ) - (i₀.val : ℤ) ≤
        (if h : Sy.Nonempty then (n : ℤ) - ((Sy.min' h).val : ℤ) else 0) at hL
      rw [dite_eq_right hSy_ne] at hL
      have := i₀.isLt
      omega
  have hInterAcc := hp0 hL_acc hR_acc
  change w.filter (p.leftTri.fiber w.point ∩ p.rightTri.fiber w.point) at hInterAcc
  rw [hInter] at hInterAcc
  exact w.filter.not_apply_empty hInterAcc

/-- **Tightness of the `+ Nat.clog 2 n` public-leaf overhead on `TH_2^5`**: `TH_2^5` admits a
`TrianglePairCover` over `ℝ` of length `1`, yet no constant-leaf `RealProtocol` of depth `≤ 2`
(`≤ 4` leaves) solves `ExceedsAt` on all `5` unique-witness coordinate pairs. -/
theorem not_exists_realProtocol_depth_le_two_mul_th2 :
    let target : Set (BitString 5) :=
      {x : BitString 5 | 2 ≤ (univ.filter fun i => x i = true).card}
    (∃ c : TrianglePairCover target (fun i => {x : BitString 5 | x i = true}) ℝ Semifilter.IsUltra,
      c.pairs.length = 1) ∧
    ¬ ∃ P : StabbingPlanes.RealProtocol (BitString 5) (BitString 5) (Fin 5),
      P.depth ≤ 2 ∧ P.Solves ExceedsAt target targetᶜ := by
  intro target
  constructor
  · obtain ⟨cZ, hcZ⟩ := exists_trianglePairCover_th2_length_one 5
    let mapTri (T : RealTriangle target ↥(targetᶜ) ℤ) : RealTriangle target ↥(targetᶜ) ℝ :=
      ⟨fun x => (T.alice x : ℝ), fun y => (T.bob y : ℝ)⟩
    let cR : TrianglePairCover target (fun i => {x : BitString 5 | x i = true}) ℝ
        Semifilter.IsUltra :=
      { pairs := cZ.pairs.map fun p => ⟨mapTri p.leftTri, mapTri p.rightTri⟩
        isCover := fun w hp =>
          cZ.isCover ⟨w.point, w.filter, trivial, w.above⟩ fun p hpZ => by
            let pR : TrianglePair target ↥(targetᶜ) ℝ := ⟨mapTri p.leftTri, mapTri p.rightTri⟩
            have hfp : pR.fiberPair w.point = p.fiberPair w.point :=
              Prod.ext (Set.ext fun _ => Int.cast_le) (Set.ext fun _ => Int.cast_le)
            exact hfp ▸ hp pR (List.mem_map.mpr ⟨p, hpZ, rfl⟩) }
    exact ⟨cR, (List.length_map _).trans hcZ⟩
  · rintro ⟨P, hd, hP⟩
    have hcard : P.leafSet.card ≤ 4 :=
      P.card_leafSet_le_two_pow_depth.trans (Nat.pow_le_pow_right (by omega) hd)
    have hlt5 : P.leafSet.card < (univ : Finset (Fin 5)).card := by
      simp only [card_univ, Fintype.card_fin]
      omega
    obtain ⟨i₀, _, hi₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt5
    let i₁ : Fin 5 := if i₀ = 0 then 1 else 0
    have hne : i₁ ≠ i₀ := by
      dsimp only [i₁]
      split_ifs with h0
      · subst h0
        decide
      · exact Ne.symm h0
    let x : BitString 5 := fun j => decide (j = i₀ ∨ j = i₁)
    let y : BitString 5 := fun j => decide (j = i₁)
    have hx_mem : x ∈ target := by
      change 2 ≤ (univ.filter fun j : Fin 5 => x j = true).card
      have hsub : ({i₀, i₁} : Finset (Fin 5)) ⊆ univ.filter (fun j => x j = true) := by
        intro j hj
        rcases mem_insert.mp hj with rfl | hj1
        · exact mem_filter.mpr ⟨mem_univ _, decide_eq_true (Or.inl rfl)⟩
        · have rfl1 := mem_singleton.mp hj1
          subst rfl1
          exact mem_filter.mpr ⟨mem_univ _, decide_eq_true (Or.inr rfl)⟩
      have hc2 : ({i₀, i₁} : Finset (Fin 5)).card = 2 := Finset.card_pair hne.symm
      rw [← hc2]
      exact Finset.card_le_card hsub
    have hy_mem : y ∈ targetᶜ := by
      change ¬ (2 ≤ (univ.filter fun j : Fin 5 => y j = true).card)
      have heq : (univ.filter fun j : Fin 5 => y j = true) = {i₁} := by
        ext j
        simp only [y, mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_singleton]
      rw [heq, card_singleton]
      omega
    have hex : ExceedsAt x y (P.run x y) := hP x hx_mem y hy_mem
    obtain ⟨hx_true, hy_false⟩ := hex
    have hor : P.run x y = i₀ ∨ P.run x y = i₁ := of_decide_eq_true hx_true
    have hnot1 : P.run x y ≠ i₁ := of_decide_eq_false hy_false
    have heq0 : P.run x y = i₀ := hor.resolve_right hnot1
    exact hi₀_not (heq0 ▸ P.run_mem_leafSet x y)

/-- **Disjoint-fiber necessary condition for `t = 1` covers**: if `c` has length `1` against
`Semifilter.IsUltra` and every input set containing `x` meets `targetᶜ`, then the single pair's
left and right fibers at `x` are disjoint. -/
theorem trianglePairCover_length_one_disjoint {U : Type*} {n : ℕ} {target : Set U}
    {input : Fin n → Set U} {V : Type*} [Preorder V]
    (c : TrianglePairCover target input V Semifilter.IsUltra)
    (h1 : c.pairs.length = 1) (p : TrianglePair target ↥(targetᶜ) V)
    (hp : p ∈ c.pairs) (x : target)
    (hne : ∀ i : Fin n, x.val ∈ input i → (Subtype.val ⁻¹' input i : Set ↥(targetᶜ)).Nonempty) :
    (p.fiberPair x).fst ∩ (p.fiberPair x).snd = ∅ := by
  by_contra hne_inter
  obtain ⟨y₀, hy₀⟩ := Set.ne_empty_iff_nonempty.mp hne_inter
  let F : Semifilter ↥(targetᶜ) :=
    { toFun := fun s => y₀ ∈ s ∨ ∃ i : Fin n, x.val ∈ input i ∧ Subtype.val ⁻¹' input i ⊆ s
      monotone' := fun s t hst hs => by
        rcases hs with hy | ⟨i, hxi, hsub⟩
        · exact Or.inl (hst hy)
        · exact Or.inr ⟨i, hxi, hsub.trans hst⟩
      map_top' := propext ⟨fun _ => trivial, fun _ => Or.inl (Set.mem_univ y₀)⟩
      map_bot' := propext ⟨fun h => by
        rcases h with hy | ⟨i, hxi, hsub⟩
        · exact hy
        · obtain ⟨z, hz⟩ := hne i hxi
          exact hsub hz, False.elim⟩ }
  have hUltra : F.IsUltra := fun s => by
    by_cases hy : y₀ ∈ s
    · exact Or.inl (Or.inl hy)
    · exact Or.inr (Or.inl hy)
  have hAbove : ∀ i : Fin n, x.val ∈ input i → F (Subtype.val ⁻¹' input i) :=
    fun i hxi => Or.inr ⟨i, hxi, Set.Subset.refl _⟩
  have hPairsEq : c.pairs = [p] := by
    cases hcp : c.pairs with
    | nil =>
      rw [hcp] at h1
      cases h1
    | cons q qs =>
      rw [hcp, List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at h1
      subst h1
      rw [hcp, List.mem_singleton] at hp
      subst hp
      rfl
  refine c.isCover ⟨x, F, hUltra, hAbove⟩ fun q hq => ?_
  rw [hPairsEq, List.mem_singleton] at hq
  subst hq
  exact fun _ _ => Or.inl hy₀

end Cslib.Circuits.Fusion
