/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import CslibFrontier.Foundations.GroupTheory.Perm.CycleSurgery
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Combinatorial Rotation Systems, Permutation Orbits, and Graph Invariants

Computable (`0` `noncomputable` public declarations), zero-`Real`, zero-`Complex`, and
zero-topology foundations for Heffter–Edmonds orientable rotation systems on polymorphic finite
simple graphs `SimpleGraph V`.

## Main definitions

* `Cslib.Combinatorics.PlanarAndRotationSystems.permOrbitFinset`,
  `Cslib.Combinatorics.PlanarAndRotationSystems.permOrbitCount`: computable cycle orbits and orbit
  count of a permutation on a finite decidable type.
* `Cslib.Combinatorics.PlanarAndRotationSystems.reachBall`,
  `Cslib.Combinatorics.PlanarAndRotationSystems.compFinset`,
  `Cslib.Combinatorics.PlanarAndRotationSystems.graphCompCount`,
  `Cslib.Combinatorics.PlanarAndRotationSystems.isoCount`: computable connected components,
  component count, and isolated-vertex count of a finite simple graph.
* `Cslib.Combinatorics.PlanarAndRotationSystems.GraphRotationSystem`: Heffter–Edmonds orientable
  rotation system over Mathlib's `SimpleGraph.Dart`.
* `Cslib.Combinatorics.PlanarAndRotationSystems.faceNext`,
  `Cslib.Combinatorics.PlanarAndRotationSystems.dartFaceSet`,
  `Cslib.Combinatorics.PlanarAndRotationSystems.faceCount`,
  `Cslib.Combinatorics.PlanarAndRotationSystems.eulerGenus`: face-boundary successor permutation,
  dart-face orbits, total face count (including isolated vertices), and orientable Euler genus.
* `Cslib.Combinatorics.PlanarAndRotationSystems.splicePerm`,
  `Cslib.Combinatorics.PlanarAndRotationSystems.spliceRestrict`,
  `Cslib.Combinatorics.PlanarAndRotationSystems.spliceTwoRestrict`: element-splicing operations on
  permutations used by edge deletion.

## Main results

* `Cslib.Combinatorics.PlanarAndRotationSystems.rotationSystem_basic_and_bridge_laws`: equivalence
  of `compFinset` with reachability, `graphCompCount G = 1 ↔ G.Connected`, dart-edge handshake
  identity `|Dart| = 2 E`, and the face-degree sum identity `∑ O ∈ dartFaceSet R, O.card = 2 E`.

## Implementation notes

All graph and permutation invariants are defined computably on `[Fintype]` / `[DecidableEq]` /
`[DecidableRel]` types without `Classical.dec`, enabling kernel `decide` certificates in downstream
modules while bridging cleanly to Mathlib's `Equiv.Perm.SameCycle` and `SimpleGraph.Connected`
APIs.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PlanarAndRotationSystems

open scoped BigOperators

universe u

/-- Computable decidability of adjacency in Mathlib's `completeBipartiteGraph`. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj {V W : Type*} :
    DecidableRel (completeBipartiteGraph V W).Adj :=
  fun v w => inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

/-! ### Core definitions -/

/-- Computable orbit of `x` under a permutation `σ : Equiv.Perm α` on a finite decidable type. -/
@[expose] def permOrbitFinset {α : Type u} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) : Finset α :=
  (Finset.univ : Finset (Fin (Fintype.card α))).image fun k => σ^[k.val] x

/-- Computable number of disjoint cycle orbits of `σ : Equiv.Perm α` (`0` when `α` is empty). -/
@[expose] def permOrbitCount {α : Type u} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : ℕ :=
  ((Finset.univ : Finset α).image (permOrbitFinset σ)).card

/-- Iterated closed neighborhood of `u` in `G` after `k` steps (`reachBall G u 0 = {u}`). -/
@[expose] def reachBall {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ → Finset V
  | 0 => {u}
  | k + 1 =>
      let S := reachBall G u k
      S ∪ Finset.univ.filter fun v => ∃ w ∈ S, G.Adj w v

/-- Computable connected component of `u` in a finite simple graph `G`. -/
@[expose] def compFinset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  reachBall G u (Fintype.card V)

/-- Computable connected-component count `graphCompCount G` (`0` on empty `V`, `1` iff
`G.Connected`). -/
@[expose] def graphCompCount {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ : Finset V).image (compFinset G)).card

/-- Computable count of isolated (degree-`0`) vertices of `G`. -/
@[expose] def isoCount {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun v : V => ∀ w : V, ¬ G.Adj v w).card

/-- Heffter–Edmonds orientable combinatorial rotation system on a finite simple graph `G`: a
tail-preserving permutation `rot` acting as a single cycle on the outgoing darts of every
non-isolated vertex. -/
structure GraphRotationSystem {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- Cyclic vertex rotation permutation acting on outgoing darts at each vertex. -/
  rot : Equiv.Perm G.Dart
  /-- Each dart retains its source vertex under `rot`. -/
  rot_fst : ∀ d : G.Dart, (rot d).fst = d.fst
  /-- All outgoing darts from the same vertex lie in a single `rot`-orbit. -/
  rot_single_orbit : ∀ d₁ d₂ : G.Dart,
    d₁.fst = d₂.fst → d₂ ∈ permOrbitFinset rot d₁

/-- Computable face-boundary successor permutation `faceNext R = R.rot ∘ SimpleGraph.Dart.symm`. -/
@[expose] def faceNext {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) : Equiv.Perm G.Dart :=
  (SimpleGraph.Dart.symm_involutive.toPerm _).trans R.rot

/-- Computable finset of dart-face boundary orbits of `R`. -/
@[expose] def dartFaceSet {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : GraphRotationSystem G) : Finset (Finset G.Dart) :=
  (Finset.univ : Finset G.Dart).image (permOrbitFinset (faceNext R))

/-- Computable total face count `faceCount R` across all connected components of `G`. -/
@[expose] def faceCount {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G) : ℕ :=
  permOrbitCount (faceNext R) + isoCount G

/-- Computable orientable Euler genus `eulerGenus R` satisfying
`V + F + 2 * eulerGenus R = E + 2 * c` identically on every finite simple graph. -/
@[expose] def eulerGenus {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G) : ℕ :=
  (G.edgeFinset.card + 2 * graphCompCount G - (Fintype.card V + faceCount R)) / 2

lemma faceNext_fst {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G) (d : G.Dart) :
    (faceNext R d).fst = d.snd :=
  R.rot_fst d.symm

/-! ### Permutation orbit algebra and splicing -/

section PermOrbits

variable {α β : Type u}

section FiniteOrbits

variable [Fintype α] [DecidableEq α]

lemma mem_permOrbitFinset_iff_sameCycle (σ : Equiv.Perm α) (x y : α) :
    y ∈ permOrbitFinset σ x ↔ σ.SameCycle x y := by
  rw [Equiv.Perm.sameCycle_iff_bounded]
  simp only [permOrbitFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ => ⟨k.val, k.isLt, hk⟩, fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩⟩

lemma mem_permOrbitFinset_iff (σ : Equiv.Perm α) (x y : α) :
    y ∈ permOrbitFinset σ x ↔ ∃ k : ℕ, σ^[k] x = y := by
  rw [mem_permOrbitFinset_iff_sameCycle]
  exact ⟨fun h => h.exists_nat_pow_eq.imp fun k hk => by rwa [Equiv.Perm.iterate_eq_pow],
    fun ⟨k, hk⟩ => ⟨k, by rwa [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩⟩

lemma mem_permOrbitFinset_self (σ : Equiv.Perm α) (x : α) : x ∈ permOrbitFinset σ x :=
  (mem_permOrbitFinset_iff_sameCycle σ x x).mpr .rfl

lemma permOrbitFinset_symm {σ : Equiv.Perm α} {x y : α} (h : y ∈ permOrbitFinset σ x) :
    x ∈ permOrbitFinset σ y :=
  (mem_permOrbitFinset_iff_sameCycle σ y x).mpr
    ((mem_permOrbitFinset_iff_sameCycle σ x y).mp h).symm

lemma permOrbitFinset_trans {σ : Equiv.Perm α} {x y z : α}
    (hxy : y ∈ permOrbitFinset σ x) (hyz : z ∈ permOrbitFinset σ y) :
    z ∈ permOrbitFinset σ x :=
  (mem_permOrbitFinset_iff_sameCycle σ x z).mpr
    (((mem_permOrbitFinset_iff_sameCycle σ x y).mp hxy).trans
      ((mem_permOrbitFinset_iff_sameCycle σ y z).mp hyz))

private lemma permOrbitFinset_eq_iff (σ : Equiv.Perm α) (x y : α) :
    permOrbitFinset σ x = permOrbitFinset σ y ↔ σ.SameCycle x y := by
  refine ⟨fun h => (mem_permOrbitFinset_iff_sameCycle σ x y).mp
    (h ▸ mem_permOrbitFinset_self σ y), fun h => Finset.ext fun z => ?_⟩
  simp only [mem_permOrbitFinset_iff_sameCycle]
  exact ⟨h.symm.trans, h.trans⟩

lemma permOrbitFinset_eq_of_mem {σ : Equiv.Perm α} {x y : α} (h : y ∈ permOrbitFinset σ x) :
    permOrbitFinset σ y = permOrbitFinset σ x :=
  ((permOrbitFinset_eq_iff σ x y).mpr ((mem_permOrbitFinset_iff_sameCycle σ x y).mp h)).symm

lemma permOrbitCount_eq_card_quotient (σ : Equiv.Perm α) :
    permOrbitCount σ = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  let f : Quotient (Equiv.Perm.SameCycle.setoid σ) →
      (Finset.univ : Finset α).image (permOrbitFinset σ) :=
    Quotient.lift (fun x => ⟨permOrbitFinset σ x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
      fun x y h => Subtype.ext ((permOrbitFinset_eq_iff σ x y).mpr h)
  have hf : Function.Bijective f :=
    ⟨Quotient.ind₂ fun x y h =>
       Quotient.sound ((permOrbitFinset_eq_iff σ x y).mp (congrArg Subtype.val h)),
     fun ⟨_, hO⟩ =>
       let ⟨x, _, hx⟩ := Finset.mem_image.mp hO
       ⟨Quotient.mk _ x, Subtype.ext hx⟩⟩
  simpa only [permOrbitCount, Nat.card_eq_fintype_card, Fintype.card_coe] using
    (Nat.card_congr (Equiv.ofBijective f hf)).symm

private lemma sum_card_permOrbitFinset_eq_card (σ : Equiv.Perm α) :
    ∑ O ∈ (Finset.univ : Finset α).image (permOrbitFinset σ), O.card = Fintype.card α := by
  have hdisj : ((Finset.univ : Finset α).image (permOrbitFinset σ) :
      Set (Finset α)).PairwiseDisjoint id := by
    rintro _ hO₁ _ hO₂ hne
    rcases Finset.mem_image.mp hO₁ with ⟨x₁, -, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨x₂, -, rfl⟩
    exact Finset.disjoint_left.mpr fun z hz₁ hz₂ =>
      hne ((permOrbitFinset_eq_of_mem hz₁).symm.trans (permOrbitFinset_eq_of_mem hz₂))
  refine (Finset.card_biUnion hdisj).symm.trans ?_
  rw [← Finset.card_univ]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
  exact ⟨permOrbitFinset σ x, ⟨x, rfl⟩, mem_permOrbitFinset_self σ x⟩

lemma permOrbitFinset_permCongr [Fintype β] [DecidableEq β]
    (e : α ≃ β) (σ : Equiv.Perm α) (x : α) :
    permOrbitFinset (e.permCongr σ) (e x) = (permOrbitFinset σ x).image e := by
  ext y
  obtain ⟨a, rfl⟩ := e.surjective y
  rw [mem_permOrbitFinset_iff_sameCycle, e.injective.mem_finset_image,
    mem_permOrbitFinset_iff_sameCycle]
  exact Equiv.Perm.sameCycle_equiv_iff e σ (e.permCongr σ)
    (fun _ => by simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]) x a

lemma permOrbitCount_permCongr [Fintype β] [DecidableEq β]
    (e : α ≃ β) (σ : Equiv.Perm α) :
    permOrbitCount (e.permCongr σ) = permOrbitCount σ := by
  simp only [permOrbitCount_eq_card_quotient]
  exact Equiv.Perm.CycleSurgery.card_orbits_permCongr e σ

lemma permOrbitFinset_mul_swap_eq_union (τ : Equiv.Perm α) {a b : α}
    (hnot : b ∉ permOrbitFinset τ a) :
    permOrbitFinset (τ * Equiv.swap a b) a = permOrbitFinset τ a ∪ permOrbitFinset τ b := by
  let τ' := τ * Equiv.swap a b
  have hns : ¬ τ.SameCycle a b := mt (mem_permOrbitFinset_iff_sameCycle τ a b).mpr hnot
  have hab : a ≠ b := fun h => hns (h ▸ .rfl)
  have hmul : τ' * Equiv.swap a b = τ := by simp [τ']
  have hsame : τ'.SameCycle a b := by
    by_contra hns'
    have h1 := (Equiv.Perm.CycleSurgery.card_orbits_mul_swap τ a b hab).2 hns
    have h2 := (Equiv.Perm.CycleSurgery.card_orbits_mul_swap τ' a b hab).2 hns'
    rw [hmul] at h2
    dsimp only [τ'] at h2
    omega
  have hsep := Equiv.Perm.CycleSurgery.sameCycle_mul_swap_iff_of_separating hsame
    (τ.SameCycle a) .rfl hns (hmul ▸ fun _ => Equiv.Perm.sameCycle_apply_right)
  simp only [hmul] at hsep
  ext y
  simp only [Finset.mem_union, mem_permOrbitFinset_iff_sameCycle]
  refine ⟨fun h => ?_, fun h => h.elim (fun ha => ((hsep a y).mp ha).1)
    (fun hb => hsame.trans ((hsep b y).mp hb).1)⟩
  exact (Classical.em (τ.SameCycle a y)).imp_right fun ha =>
    (hsep b y).mpr ⟨hsame.symm.trans h, iff_of_false hns ha⟩

lemma permOrbitFinset_mul_swap_of_notMem_both (τ : Equiv.Perm α) {a b z : α}
    (ha : z ∉ permOrbitFinset τ a) (hb : z ∉ permOrbitFinset τ b) :
    permOrbitFinset (τ * Equiv.swap a b) z = permOrbitFinset τ z := by
  have hiter : ∀ k : ℕ, (τ * Equiv.swap a b)^[k] z = τ^[k] z := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      have hna : τ^[k] z ≠ a := fun h =>
        ha (permOrbitFinset_symm ((mem_permOrbitFinset_iff τ z a).mpr ⟨k, h⟩))
      have hnb : τ^[k] z ≠ b := fun h =>
        hb (permOrbitFinset_symm ((mem_permOrbitFinset_iff τ z b).mpr ⟨k, h⟩))
      simp [Equiv.swap_apply_of_ne_of_ne hna hnb]
  ext w
  simp only [mem_permOrbitFinset_iff, hiter]

end FiniteOrbits

section Splicing

variable [DecidableEq α]

/-- Splicing a single element `x` out of a permutation `ψ`: fixes `x`, maps `ψ⁻¹ x ↦ ψ x`, and
leaves all other values unchanged. -/
@[expose] def splicePerm (ψ : Equiv.Perm α) (x : α) : Equiv.Perm α :=
  Equiv.swap x (ψ x) * ψ

lemma splicePerm_self (ψ : Equiv.Perm α) (x : α) :
    splicePerm ψ x x = x := by
  simp [splicePerm]

lemma splicePerm_apply_of_ne (ψ : Equiv.Perm α) {x y : α} (hy : y ≠ x) :
    splicePerm ψ x y = if ψ y = x then ψ x else ψ y := by
  by_cases hψy : ψ y = x
  · simp [splicePerm, hψy]
  · simp [splicePerm, hψy, Equiv.swap_apply_of_ne_of_ne hψy (ψ.injective.ne hy)]

/-- Restriction of `splicePerm ψ x` to the subtype `{y : α // y ≠ x}`. -/
@[expose] def spliceRestrict (ψ : Equiv.Perm α) (x : α) :
    Equiv.Perm {y : α // y ≠ x} where
  toFun y := ⟨splicePerm ψ x y.val, fun h =>
    y.property ((splicePerm ψ x).injective (h.trans (splicePerm_self ψ x).symm))⟩
  invFun y := ⟨(splicePerm ψ x).symm y.val, fun h => by
    have h1 := congrArg (splicePerm ψ x) h
    rw [Equiv.apply_symm_apply, splicePerm_self] at h1
    exact y.property h1⟩
  left_inv y := Subtype.ext ((splicePerm ψ x).symm_apply_apply y.val)
  right_inv y := Subtype.ext ((splicePerm ψ x).apply_symm_apply y.val)

/-- Two-step splice restriction removing distinct elements `a` and `b` in order. -/
@[expose] def spliceTwoRestrict (ψ : Equiv.Perm α) {a b : α} (hab : a ≠ b) :
    Equiv.Perm {w : {z : α // z ≠ a} // w ≠ ⟨b, hab.symm⟩} :=
  spliceRestrict (spliceRestrict ψ a) ⟨b, hab.symm⟩

private lemma spliceRestrict_eq_removeNone (ψ : Equiv.Perm α) (x : α) :
    spliceRestrict ψ x =
      Equiv.removeNone ((Equiv.optionSubtypeNe x).symm.permCongr ψ) := by
  let e := Equiv.optionSubtypeNe x
  apply Equiv.optionCongr_injective
  rw [map_equiv_removeNone]
  have hswap : Equiv.swap none (e.symm (ψ x)) = e.symm.permCongr (Equiv.swap x (ψ x)) := by
    rw [Equiv.permCongr_def, Equiv.symm_trans_swap_trans]
    simp [e]
  have hconj : e.symm.permCongr (splicePerm ψ x) =
      Equiv.swap none ((e.symm.permCongr ψ) none) * e.symm.permCongr ψ := by
    rw [splicePerm, Equiv.permCongr_mul, ← hswap]
    simp [e, Equiv.permCongr_apply]
  rw [← hconj]
  refine Equiv.ext fun z => e.injective ?_
  rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rcases z with _ | y
  · simp [e, splicePerm_self]
  · rfl

lemma permOrbitFinset_spliceRestrict [Fintype α] (ψ : Equiv.Perm α) (x : α)
    (z : {y : α // y ≠ x}) :
    (permOrbitFinset (spliceRestrict ψ x) z).image Subtype.val =
      (permOrbitFinset ψ z.val).erase x := by
  rw [spliceRestrict_eq_removeNone]
  let e := Equiv.optionSubtypeNe x
  have hconj : ∀ a b : {y : α // y ≠ x},
      (e.symm.permCongr ψ).SameCycle (some a) (some b) ↔ ψ.SameCycle a.val b.val := fun a b =>
    (Equiv.Perm.sameCycle_equiv_iff e (e.symm.permCongr ψ) ψ
      (fun _ => by simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply,
        Equiv.symm_symm]) (some a) (some b)).symm
  ext w
  simp only [Finset.mem_image, Finset.mem_erase, mem_permOrbitFinset_iff_sameCycle]
  exact ⟨fun ⟨u, hu, h⟩ => h ▸ ⟨u.property, (hconj z u).mp
      ((Equiv.Perm.CycleSurgery.sameCycle_removeNone _ z u).mp hu)⟩,
    fun ⟨hwx, hmem⟩ => ⟨⟨w, hwx⟩, (Equiv.Perm.CycleSurgery.sameCycle_removeNone _ z ⟨w, hwx⟩).mpr
      ((hconj z ⟨w, hwx⟩).mpr hmem), rfl⟩⟩

lemma permOrbitCount_spliceRestrict [Fintype α] (ψ : Equiv.Perm α) (x : α) :
    permOrbitCount (spliceRestrict ψ x) + (if ψ x = x then 1 else 0) = permOrbitCount ψ := by
  rw [spliceRestrict_eq_removeNone]
  simp only [permOrbitCount_eq_card_quotient]
  let e := Equiv.optionSubtypeNe x
  have hfix : (e.symm.permCongr ψ) none = none ↔ ψ x = x := by
    simp [e, Equiv.permCongr_apply]
  rw [← Equiv.Perm.CycleSurgery.card_orbits_permCongr e.symm ψ,
    Equiv.Perm.CycleSurgery.card_orbits_removeNone_add, if_congr hfix rfl rfl]

end Splicing

end PermOrbits

/-! ### Connected components, degrees, edges, and `rotationSystem_basic_and_bridge_laws` -/

section BasicGraphLaws

variable {V : Type u}

lemma deleteEdge_adj_iff {G : SimpleGraph V} {u v x y : V} :
    (G.deleteEdges {s(u, v)}).Adj x y ↔
      G.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]

section FiniteGraphs

variable [Fintype V]

lemma degree_eq_card_filter_adj (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = (Finset.univ.filter fun w : V => G.Adj v w).card := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

lemma isoCount_eq_zero_of_forall_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ u : V, ∃ w : V, G.Adj u w) :
    isoCount G = 0 := by
  rw [isoCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun u _ hu => (h u).elim fun w hw => hu w hw

lemma isoCount_eq_zero_of_pos_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    isoCount G = 0 :=
  isoCount_eq_zero_of_forall_adj G fun v =>
    let ⟨w, hw⟩ := Finset.card_pos.mp (degree_eq_card_filter_adj G v ▸ hdeg v)
    ⟨w, (Finset.mem_filter.mp hw).2⟩

variable [DecidableEq V]

private lemma reachBall_mono (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) : reachBall G u k₁ ⊆ reachBall G u k₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

private lemma mem_reachBall_of_walk {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V} {k : ℕ}
    (hv : v ∈ reachBall G u k) (p : G.Walk v w) : w ∈ reachBall G u (k + p.length) := by
  induction p generalizing k with
  | nil => exact hv
  | @cons a b _ hab p ih =>
    exact (show k + 1 + p.length = k + (p.length + 1) by omega) ▸
      ih (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hv, hab⟩))

private lemma reachable_of_mem_reachBall {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {k : ℕ} (hv : v ∈ reachBall G u k) : G.Reachable u v := by
  induction k generalizing v with
  | zero =>
    rw [reachBall, Finset.mem_singleton] at hv
    exact hv ▸ .refl _
  | succ k ih =>
    rcases Finset.mem_union.mp hv with hv_old | hv_new
    · exact ih hv_old
    · rcases Finset.mem_filter.mp hv_new with ⟨-, w, hw, hwv⟩
      exact (ih hw).trans hwv.reachable

lemma mem_compFinset_iff_reachable (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    v ∈ compFinset G u ↔ G.Reachable u v := by
  refine ⟨reachable_of_mem_reachBall, fun ⟨p⟩ => ?_⟩
  let q := p.toPath
  have hlen : q.val.length ≤ Fintype.card V := by
    have hcard : q.val.support.length ≤ Fintype.card V := q.property.support_nodup.length_le_card
    have hsup := q.val.length_support
    omega
  exact reachBall_mono G u hlen
    (by
      simpa only [Nat.zero_add] using
        mem_reachBall_of_walk (k := 0) (Finset.mem_singleton_self u) q.val)

lemma compFinset_eq_of_reachable {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.Reachable u v) : compFinset G u = compFinset G v := by
  ext w
  rw [mem_compFinset_iff_reachable, mem_compFinset_iff_reachable]
  exact ⟨fun huw => h.symm.trans huw, fun hvw => h.trans hvw⟩

private lemma graphCompCount_eq_one_iff_connected (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphCompCount G = 1 ↔ G.Connected := by
  unfold graphCompCount
  constructor
  · intro h1
    obtain ⟨C, hC⟩ := Finset.card_eq_one.mp h1
    obtain ⟨v₀, -, -⟩ := Finset.mem_image.mp (hC ▸ Finset.mem_singleton_self C)
    have : Nonempty V := ⟨v₀⟩
    refine ⟨fun u v => (mem_compFinset_iff_reachable G u v).mp ?_⟩
    have hcomp (x : V) : compFinset G x = C :=
      Finset.mem_singleton.mp (hC ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x))
    rw [hcomp u, ← hcomp v, mem_compFinset_iff_reachable]
  · intro hconn
    obtain ⟨v₀⟩ := hconn.nonempty
    have himg : (Finset.univ : Finset V).image (compFinset G) = {compFinset G v₀} := by
      ext C
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨u, hu⟩ => hu ▸ compFinset_eq_of_reachable (hconn u v₀), fun h => ⟨v₀, h.symm⟩⟩
    rw [himg, Finset.card_singleton]

/-- Fundamental properties of `compFinset`, `graphCompCount`, dart cardinality, and face-length
sum `∑ O ∈ dartFaceSet R, O.card = 2 * G.edgeFinset.card`. -/
theorem rotationSystem_basic_and_bridge_laws (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ u v : V, v ∈ compFinset G u ↔ G.Reachable u v) ∧
    (graphCompCount G = 1 ↔ G.Connected) ∧
    Fintype.card G.Dart = 2 * G.edgeFinset.card ∧
    (∀ R : GraphRotationSystem G,
      ∑ O ∈ dartFaceSet R, O.card = 2 * G.edgeFinset.card ∧
      (isoCount G = 0 → faceCount R = permOrbitCount (faceNext R))) := by
  have hcard_eq : Fintype.card G.Dart = 2 * G.edgeFinset.card :=
    G.dart_card_eq_sum_degrees.trans G.sum_degrees_eq_twice_card_edges
  exact ⟨mem_compFinset_iff_reachable G, graphCompCount_eq_one_iff_connected G, hcard_eq,
    fun R => ⟨by rw [dartFaceSet, sum_card_permOrbitFinset_eq_card, hcard_eq],
      fun hiso => by rw [faceCount, hiso, Nat.add_zero]⟩⟩

end FiniteGraphs

end BasicGraphLaws

end Cslib.Combinatorics.PlanarAndRotationSystems
