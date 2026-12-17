/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Separable Ancestor-Rewiring Colored Pointer Forests

This module defines the separable colored parent-pointer forest model underlying the
inverse-Ackermann lower bound for disjoint-set forests ([Tarjan1977]; [Tarjan1979];
[TarjanVanLeeuwen1984]), together with the three standard path-compression rules (full path
compression, path halving, and path splitting) and the pointwise coarsened-coloring star-lift
inequality.

## Main definitions

* `Cslib.DataStructure.DisjointSet.LowerBound.ColoredPointerForest`: separable colored
  parent-pointer forest on physical nodes `Fin V` colored by `Fin K`.
* `Cslib.DataStructure.DisjointSet.LowerBound.rootChain`: fuel-bounded root-directed parent chain
  from a query node.
* `Cslib.DataStructure.DisjointSet.LowerBound.colorCrossings`: count of color-changing parent edges
  along a node chain.
* `Cslib.DataStructure.DisjointSet.LowerBound.coarseColor`: projection of fine colors in
  `Fin (numBlocks * blockSize)` to coarse block colors in `Fin numBlocks`.
* `Cslib.DataStructure.DisjointSet.LowerBound.IsValidRewireParent`: parent-only validity invariant
  for strict-ancestor rewiring along `rootChain F V v`.
* `Cslib.DataStructure.DisjointSet.LowerBound.IsValidPathRewire`: valid strict-ancestor rewiring
  relation between colored pointer forests along a find chain.
* `Cslib.DataStructure.DisjointSet.LowerBound.fullCompressParent`: computable parent map produced
  by full path compression.
* `Cslib.DataStructure.DisjointSet.LowerBound.pathHalveChain`: computable parent map produced by
  single-pass path halving.
* `Cslib.DataStructure.DisjointSet.LowerBound.pathSplitParent`: computable parent map produced by
  single-pass path splitting.

## Main results

* `Cslib.DataStructure.DisjointSet.LowerBound.fullCompressParent_valid`,
  `Cslib.DataStructure.DisjointSet.LowerBound.pathHalveChain_valid`,
  `Cslib.DataStructure.DisjointSet.LowerBound.pathSplitParent_valid`: full compression, path
  halving, and path splitting satisfy `IsValidRewireParent` and preserve acyclicity.
* `Cslib.DataStructure.DisjointSet.LowerBound.colorCrossings_coarse_chain_le`: general pointwise
  coarsened-coloring star-lift inequality for an arbitrary coarsening map `g : Fin K₁ → Fin K₂`.

## Implementation notes

`IsValidPathRewire` is structured as a `Prop`-valued record with named fields (`col_eq`,
`parent_root`, `parent_eq_of_notMem`, `reparent_strict_ancestor`), paired with the parent-only
record `IsValidRewireParent` so that acyclicity (`IsValidRewireParent.acyclic`) and forest
construction (`IsValidRewireParent.toForest`) are proved once and shared across full compression,
path halving, path splitting, and multi-token policy patching. All definitions are strictly
computable and zero-`Real` / zero-`Complex`.

## References

* [Tarjan1977]
* [Tarjan1979]
* [TarjanVanLeeuwen1984]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.DisjointSet.LowerBound

/-! ### Core definitions -/

/-- Separable colored parent-pointer forest on physical nodes `Fin V` colored by `Fin K`. -/
@[ext]
structure ColoredPointerForest (K V : ℕ) where
  /-- Parent pointer array on physical nodes `Fin V`. -/
  parent : Fin V → Fin V
  /-- Color assignment mapping each physical node to an abstract element of `Fin K`. -/
  col : Fin V → Fin K
  /-- Acyclicity: iterating `parent` `V` times reaches a fixed-point root from every node. -/
  acyclic : ∀ v : Fin V, parent (parent^[V] v) = parent^[V] v

/-- The discrete singleton colored pointer forest on `Fin N` where every node is its own root and
carries its own color. -/
abbrev ColoredPointerForest.discrete (N : ℕ) : ColoredPointerForest N N :=
  ⟨id, id, fun _ => rfl⟩

/-- Root-directed chain starting at `v` (with fuel `f`), ending at the reached root. -/
@[expose] def rootChain {K V : ℕ} (F : ColoredPointerForest K V) : ℕ → Fin V → List (Fin V)
  | 0, v => [v]
  | f + 1, v => if F.parent v = v then [v] else v :: rootChain F f (F.parent v)

/-- Count of color-changing parent edges `col u ≠ col w` along a node chain. -/
@[expose] def colorCrossings {K V : ℕ} (col : Fin V → Fin K) : List (Fin V) → ℕ
  | [] => 0
  | [_] => 0
  | u :: (w :: rest) => (if col u = col w then 0 else 1) + colorCrossings col (w :: rest)

/-- Coarsen a fine color in `Fin (numBlocks * blockSize)` to its block index in `Fin numBlocks`. -/
@[expose] def coarseColor {numBlocks blockSize : ℕ}
    (c : Fin (numBlocks * blockSize)) : Fin numBlocks :=
  ⟨c.val / blockSize, Nat.div_lt_of_lt_mul (Nat.mul_comm numBlocks blockSize ▸ c.isLt)⟩

/-- Parent-only specification for strict-ancestor rewiring along `rootChain F V v`: the root
`F.parent^[V] v` stays fixed, nodes outside the chain keep their parent, and every non-root chain
node re-parents to a strict chain ancestor. -/
structure IsValidRewireParent {K V : ℕ} (F : ColoredPointerForest K V) (v : Fin V)
    (p : Fin V → Fin V) : Prop where
  /-- The reached root remains a fixed point under `p`. -/
  parent_root : p (F.parent^[V] v) = F.parent^[V] v
  /-- Nodes outside `rootChain F V v` keep their original parent pointer. -/
  parent_eq_of_notMem : ∀ u : Fin V, u ∉ rootChain F V v → p u = F.parent u
  /-- Every non-root node on `rootChain F V v` re-parents to a strictly later chain node. -/
  reparent_strict_ancestor : ∀ (i : ℕ) (hi : i + 1 < (rootChain F V v).length),
    ∃ (j : ℕ) (hj : j < (rootChain F V v).length), i < j ∧
      p ((rootChain F V v)[i]'(Nat.lt_of_succ_lt hi)) = (rootChain F V v)[j]'hj

/-- `F'` arises from `F` by valid ancestor rewiring along `rootChain F V v`: colors are unchanged,
nodes outside the chain keep their parent, the root `F.parent^[V] v` remains fixed, and every
non-root chain node re-parents to a strict chain ancestor. -/
structure IsValidPathRewire {K V : ℕ} (F F' : ColoredPointerForest K V) (v : Fin V) : Prop where
  /-- Rewiring leaves node colors unchanged. -/
  col_eq : F'.col = F.col
  /-- The reached root remains a fixed point. -/
  parent_root : F'.parent (F.parent^[V] v) = F.parent^[V] v
  /-- Nodes outside `rootChain F V v` keep their parent pointer. -/
  parent_eq_of_notMem : ∀ u : Fin V, u ∉ rootChain F V v → F'.parent u = F.parent u
  /-- Every non-root node on `rootChain F V v` re-parents to a strict chain ancestor. -/
  reparent_strict_ancestor : ∀ (i : ℕ) (hi : i + 1 < (rootChain F V v).length),
    ∃ (j : ℕ) (hj : j < (rootChain F V v).length), i < j ∧
      F'.parent ((rootChain F V v)[i]'(Nat.lt_of_succ_lt hi)) = (rootChain F V v)[j]'hj

/-- Computable parent array produced by full path compression on `rootChain F V v`. -/
@[expose] def fullCompressParent {K V : ℕ} (F : ColoredPointerForest K V)
    (v u : Fin V) : Fin V :=
  if u ∈ rootChain F V v then F.parent^[V] v else F.parent u

/-- Computable parent array of Tarjan–van Leeuwen single-pass path halving along a node chain. -/
@[expose] def pathHalveChain {V : ℕ} (parent : Fin V → Fin V) :
    List (Fin V) → (Fin V → Fin V)
  | u :: _ :: z :: rest => Function.update (pathHalveChain parent (z :: rest)) u z
  | _ => parent

/-- Computable parent array produced by Tarjan–van Leeuwen single-pass path splitting on `v`. -/
@[expose] def pathSplitParent {K V : ℕ} (F : ColoredPointerForest K V)
    (v u : Fin V) : Fin V :=
  if u ∈ rootChain F V v then F.parent (F.parent u) else F.parent u

/-! ### Acyclicity and root-chain lemmas -/

/-- Once `p^[a] v` is fixed by `p`, every iterate `p^[t] v` with `a ≤ t` equals `p^[a] v`. -/
theorem iterate_eq_of_fixed_le {α : Type*} {p : α → α} {v : α} {a t : ℕ}
    (hfix : p (p^[a] v) = p^[a] v) (hle : a ≤ t) :
    p^[t] v = p^[a] v := by
  calc p^[t] v = p^[(t - a) + a] v := congrArg (fun n => p^[n] v) (Nat.sub_add_cancel hle).symm
    _ = p^[t - a] (p^[a] v) := Function.iterate_add_apply p (t - a) a v
    _ = p^[a] v := Function.iterate_fixed hfix (t - a)

private theorem measure_iterate_lt {V : ℕ} {p : Fin V → Fin V} {μ : Fin V → ℕ}
    (hstep : ∀ u, p u = u ∨ μ (p u) < μ u) {w : Fin V} (hpw : p w ≠ w) :
    ∀ {k : ℕ}, 1 ≤ k → μ (p^[k] w) < μ w
  | 0, hk => absurd hk (by decide)
  | 1, _ => (hstep w).resolve_left hpw
  | k + 2, _ => by
    have ih := measure_iterate_lt hstep hpw (Nat.succ_pos k)
    rw [Function.iterate_succ_apply']
    rcases hstep (p^[k + 1] w) with hfix | hlt
    · rwa [hfix]
    · exact hlt.trans ih

/-- A parent map on `Fin V` that strictly decreases a measure `μ` on every non-root node reaches a
fixed point within `V` steps from every node. -/
theorem acyclic_of_measure {V : ℕ} (p : Fin V → Fin V) (μ : Fin V → ℕ)
    (hstep : ∀ u, p u = u ∨ μ (p u) < μ u) (v : Fin V) :
    p (p^[V] v) = p^[V] v := by
  -- Pigeonhole on the first `V + 1` iterates yields a repeat `p^[a] v = p^[b] v` with `a < b ≤ V`.
  have hcard : Fintype.card (Fin V) < Fintype.card (Fin (V + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (V + 1) => p^[t.val] v) hcard
  have hex : ∃ a b : ℕ, a < b ∧ b ≤ V ∧ p^[a] v = p^[b] v := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i.val, j.val, hlt, Nat.le_of_lt_succ j.isLt, heq⟩
    · exact ⟨j.val, i.val, hgt, Nat.le_of_lt_succ i.isLt, heq.symm⟩
  obtain ⟨a, b, hab, hbV, hab_eq⟩ := hex
  have hiter : p^[b - a] (p^[a] v) = p^[a] v := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hab)]
    exact hab_eq.symm
  -- Strict decrease of `μ` rules out a non-trivial cycle, so `p^[a] v` must already be a root.
  have hfix : p (p^[a] v) = p^[a] v := by
    by_contra hne
    have hlt := measure_iterate_lt hstep hne (Nat.sub_pos_of_lt hab)
    rw [hiter] at hlt
    exact Nat.lt_irrefl _ hlt
  have hV : p^[V] v = p^[a] v := iterate_eq_of_fixed_le hfix ((Nat.le_of_lt hab).trans hbV)
  rwa [hV]

section ForestProperties

variable {K V : ℕ}

private theorem eq_self_of_iterate_eq (F : ColoredPointerForest K V) {u : Fin V}
    {k : ℕ} (hk : 1 ≤ k) (h : F.parent^[k] u = u) : F.parent u = u := by
  have hmul : ∀ m : ℕ, F.parent^[m * k] u = u := by
    intro m
    induction m with
    | zero => simp only [Nat.zero_mul, Function.iterate_zero_apply]
    | succ m ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, h]
  have hu : u = F.parent^[V] u :=
    (hmul V).symm.trans (iterate_eq_of_fixed_le (F.acyclic u) (Nat.le_mul_of_pos_right V hk))
  exact hu.symm ▸ F.acyclic u

/-- Advancing one parent step preserves the reached root `F.parent^[V] u`. -/
theorem iterate_parent_step (F : ColoredPointerForest K V) (u : Fin V) :
    F.parent^[V] (F.parent u) = F.parent^[V] u := by
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', F.acyclic u]

/-- Every `rootChain` is nonempty. -/
theorem rootChain_length_pos (F : ColoredPointerForest K V) :
    ∀ (f : ℕ) (v : Fin V), 0 < (rootChain F f v).length
  | 0, _ => Nat.one_pos
  | _ + 1, v => by
    rw [rootChain]
    split
    · exact Nat.one_pos
    · exact Nat.succ_pos _

/-- A fuel-`f` root chain has length at most `f + 1`. -/
theorem rootChain_length_le (F : ColoredPointerForest K V) :
    ∀ (f : ℕ) (v : Fin V), (rootChain F f v).length ≤ f + 1
  | 0, _ => Nat.le_refl 1
  | f + 1, v => by
    rw [rootChain]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (rootChain_length_le F f (F.parent v))

/-- The `i`-th entry of `rootChain F f v` is `F.parent^[i] v`. -/
theorem rootChain_getElem_eq_iterate (F : ColoredPointerForest K V) :
    ∀ (f : ℕ) (v : Fin V) (i : ℕ) (hi : i < (rootChain F f v).length),
      (rootChain F f v)[i]'hi = F.parent^[i] v
  | 0, v, i, hi => by
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    rfl
  | f + 1, v, i, hi => by
    unfold rootChain at hi ⊢
    split
    · next hp =>
      rw [ite_eq_left hp] at hi
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      rfl
    · next hp =>
      rw [ite_eq_right hp] at hi
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.getElem_cons_succ, Function.iterate_succ_apply]
        exact rootChain_getElem_eq_iterate F f (F.parent v) i (Nat.lt_of_succ_lt_succ hi)

/-- Adjacent entries of `rootChain F f v` follow a non-fixed parent pointer. -/
private theorem rootChain_step (F : ColoredPointerForest K V) :
    ∀ (f : ℕ) (v : Fin V) (i : ℕ) (hi : i + 1 < (rootChain F f v).length),
      F.parent ((rootChain F f v)[i]'(Nat.lt_of_succ_lt hi)) = (rootChain F f v)[i + 1]'hi ∧
      F.parent ((rootChain F f v)[i]'(Nat.lt_of_succ_lt hi)) ≠
        (rootChain F f v)[i]'(Nat.lt_of_succ_lt hi)
  | 0, _, _, hi => by
    simp only [rootChain, List.length_singleton] at hi
    omega
  | f + 1, v, i, hi => by
    by_cases hp : F.parent v = v
    · simp only [rootChain, hp, ↓reduceIte, List.length_singleton] at hi
      omega
    · have hi' : i + 1 < (v :: rootChain F f (F.parent v)).length := by
        simpa only [rootChain, hp, ↓reduceIte] using hi
      simp only [rootChain, hp, ↓reduceIte]
      cases i with
      | zero =>
        have hpos := rootChain_length_pos F f (F.parent v)
        have h0 := rootChain_getElem_eq_iterate F f (F.parent v) 0 hpos
        exact ⟨h0.symm, hp⟩
      | succ i =>
        exact rootChain_step F f (F.parent v) i (Nat.lt_of_succ_lt_succ hi')

/-- When `F.parent^[f] v` is a root, the last element of `rootChain F f v` is `F.parent^[f] v`. -/
theorem rootChain_last_eq_iterate (F : ColoredPointerForest K V) :
    ∀ (f : ℕ) (v : Fin V), F.parent (F.parent^[f] v) = F.parent^[f] v →
      (rootChain F f v)[(rootChain F f v).length - 1]'(Nat.sub_lt
        (rootChain_length_pos F f v) Nat.one_pos) = F.parent^[f] v
  | 0, _, _ => rfl
  | f + 1, v, hfix => by
    by_cases hp : F.parent v = v
    · simp only [rootChain, hp, ↓reduceIte, List.length_singleton, Nat.sub_self,
        List.getElem_cons_zero]
      exact (Function.iterate_fixed hp (f + 1)).symm
    · simp only [rootChain, hp, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
      have hpos := rootChain_length_pos F f (F.parent v)
      have hfix' : F.parent (F.parent^[f] (F.parent v)) = F.parent^[f] (F.parent v) := by
        simpa only [← Function.iterate_succ_apply] using hfix
      have ih := rootChain_last_eq_iterate F f (F.parent v) hfix'
      have hget : ∀ (l : List (Fin V)) (hl : 0 < l.length),
          (v :: l)[l.length]'(Nat.lt_succ_self _) =
            l[l.length - 1]'(Nat.sub_lt hl Nat.one_pos) := by
        intro l hl
        obtain ⟨k, hk⟩ : ∃ k, l.length = k + 1 := ⟨l.length - 1, (Nat.sub_add_cancel hl).symm⟩
        simp only [hk, Nat.add_sub_cancel, List.getElem_cons_succ]
      rw [hget _ hpos, ih, ← Function.iterate_succ_apply]

/-- Every `rootChain` has no duplicate vertices. -/
theorem rootChain_nodup (F : ColoredPointerForest K V) :
    ∀ (f : ℕ) (v : Fin V), (rootChain F f v).Nodup
  | 0, _ => List.nodup_singleton _
  | f + 1, v => by
    rw [rootChain]
    split
    · exact List.nodup_singleton _
    · next hp =>
      refine List.nodup_cons.mpr ⟨fun hmem => hp ?_, rootChain_nodup F f (F.parent v)⟩
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      rw [rootChain_getElem_eq_iterate, ← Function.iterate_succ_apply] at hj_eq
      exact eq_self_of_iterate_eq F (Nat.succ_pos j) hj_eq

/-- Any two fuel values sufficient to reach a root from `v` produce the same `rootChain`. -/
theorem rootChain_indep (F : ColoredPointerForest K V) :
    ∀ (f₁ f₂ : ℕ) (v : Fin V),
      F.parent (F.parent^[f₁] v) = F.parent^[f₁] v →
      F.parent (F.parent^[f₂] v) = F.parent^[f₂] v →
      rootChain F f₁ v = rootChain F f₂ v
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, v, h₁, _ => by
    simp only [Function.iterate_zero_apply] at h₁
    simp only [rootChain, h₁, ↓reduceIte]
  | _ + 1, 0, v, _, h₂ => by
    simp only [Function.iterate_zero_apply] at h₂
    simp only [rootChain, h₂, ↓reduceIte]
  | f₁ + 1, f₂ + 1, v, h₁, h₂ => by
    by_cases hp : F.parent v = v
    · simp only [rootChain, hp, ↓reduceIte]
    · simp only [rootChain, hp, ↓reduceIte, List.cons.injEq, true_and]
      exact rootChain_indep F f₁ f₂ (F.parent v)
        (by simpa only [← Function.iterate_succ_apply] using h₁)
        (by simpa only [← Function.iterate_succ_apply] using h₂)

/-- The full root chain of a root node `v` is the singleton `[v]`. -/
theorem rootChain_eq_of_parent_eq (F : ColoredPointerForest K V)
    {v : Fin V} (hp : F.parent v = v) : rootChain F V v = [v] := by
  cases V with
  | zero => exact Fin.elim0 v
  | succ f => simp only [rootChain, hp, ↓reduceIte]

/-- The full root chain of a non-root node `v` prepends `v` to the chain of `F.parent v`. -/
theorem rootChain_eq_cons_of_ne (F : ColoredPointerForest K V)
    {v : Fin V} (hp : F.parent v ≠ v) :
    rootChain F V v = v :: rootChain F V (F.parent v) := by
  cases V with
  | zero => exact Fin.elim0 v
  | succ f =>
    have hfix : F.parent (F.parent^[f] (F.parent v)) = F.parent^[f] (F.parent v) := by
      simpa only [← Function.iterate_succ_apply] using F.acyclic v
    simp only [rootChain, hp, ↓reduceIte, List.cons.injEq, true_and]
    exact rootChain_indep F f (f + 1) (F.parent v) hfix (F.acyclic (F.parent v))

/-- Starting a root chain from the `i`-th entry of `rootChain F V v` drops the first `i` nodes. -/
private theorem rootChain_drop (F : ColoredPointerForest K V) (v : Fin V) :
    ∀ (i : ℕ) (hi : i < (rootChain F V v).length),
      rootChain F V ((rootChain F V v)[i]'hi) = (rootChain F V v).drop i
  | 0, hi => by
    rw [List.drop_zero, rootChain_getElem_eq_iterate F V v 0 hi, Function.iterate_zero_apply]
  | i + 1, hi => by
    obtain ⟨hpar, hne⟩ := rootChain_step F V v i hi
    have ih := rootChain_drop F v i (Nat.lt_of_succ_lt hi)
    rw [rootChain_eq_cons_of_ne F hne, hpar, List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hi)] at ih
    exact (List.cons.inj ih).2

/-- `rootChain` depends only on the `parent` pointer function, not on node colors. -/
theorem rootChain_parent_independent {K₁ K₂ V : ℕ}
    (F₁ : ColoredPointerForest K₁ V) (F₂ : ColoredPointerForest K₂ V)
    (hp : F₁.parent = F₂.parent) :
    ∀ (f : ℕ) (v : Fin V), rootChain F₁ f v = rootChain F₂ f v
  | 0, _ => rfl
  | f + 1, v => by
    simp only [rootChain, hp, rootChain_parent_independent F₁ F₂ hp f]

/-- Every node on `rootChain F V v` inherits any parent-closed predicate satisfied by `v`. -/
theorem mem_rootChain_closed (F : ColoredPointerForest K V) {S : Fin V → Prop}
    (hclosed : ∀ u, S u → S (F.parent u)) {v : Fin V} (hv : S v)
    {u : Fin V} (hu : u ∈ rootChain F V v) : S u := by
  have hiter : ∀ t : ℕ, S (F.parent^[t] v) := by
    intro t
    induction t with
    | zero => exact hv
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact hclosed _ ih
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  rw [rootChain_getElem_eq_iterate]
  exact hiter i

/-! ### Path rewiring invariants and standard compressions -/

/-- Any parent map satisfying `IsValidRewireParent F v p` is acyclic. -/
theorem IsValidRewireParent.acyclic {F : ColoredPointerForest K V} {v : Fin V}
    {p : Fin V → Fin V} (h : IsValidRewireParent F v p) :
    ∀ u : Fin V, p (p^[V] u) = p^[V] u := by
  refine acyclic_of_measure p (fun u => (rootChain F V u).length) fun u => ?_
  by_cases hu : u ∈ rootChain F V v
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    by_cases hi1 : i + 1 < (rootChain F V v).length
    · obtain ⟨j, hj, hij, hpij⟩ := h.reparent_strict_ancestor i hi1
      refine Or.inr ?_
      rw [hpij, rootChain_drop F v j hj, rootChain_drop F v i hi, List.length_drop,
        List.length_drop]
      omega
    · have hilast : i = (rootChain F V v).length - 1 := by omega
      subst hilast
      rw [rootChain_last_eq_iterate F V v (F.acyclic v)]
      exact Or.inl h.parent_root
  · rw [h.parent_eq_of_notMem u hu]
    by_cases hp : F.parent u = u
    · exact Or.inl hp
    · refine Or.inr ?_
      conv_rhs => rw [rootChain_eq_cons_of_ne F hp]
      exact Nat.lt_succ_self _

/-- Package a valid rewired parent map `p` with `F.col` as a `ColoredPointerForest`. -/
@[expose] def IsValidRewireParent.toForest {F : ColoredPointerForest K V} {v : Fin V}
    {p : Fin V → Fin V} (h : IsValidRewireParent F v p) : ColoredPointerForest K V :=
  ⟨p, F.col, h.acyclic⟩

/-- The forest built by `IsValidRewireParent.toForest` satisfies `IsValidPathRewire`. -/
theorem IsValidRewireParent.isValidPathRewire {F : ColoredPointerForest K V} {v : Fin V}
    {p : Fin V → Fin V} (h : IsValidRewireParent F v p) :
    IsValidPathRewire F h.toForest v :=
  ⟨rfl, h.parent_root, h.parent_eq_of_notMem, h.reparent_strict_ancestor⟩

/-- Reflexivity of `IsValidPathRewire`: leaving a forest unchanged is a valid path rewire. -/
theorem IsValidPathRewire.refl (F : ColoredPointerForest K V) (v : Fin V) :
    IsValidPathRewire F F v :=
  ⟨rfl, F.acyclic v, fun _ _ => rfl,
    fun i hi => ⟨i + 1, hi, Nat.lt_succ_self i, (rootChain_step F V v i hi).1⟩⟩

/-- Valid ancestor rewiring preserves the root `parent^[V] u` of every node `u`. -/
theorem IsValidPathRewire.iterate_root_eq {F F' : ColoredPointerForest K V} {v : Fin V}
    (hrw : IsValidPathRewire F F' v) :
    ∀ u : Fin V, F'.parent^[V] u = F.parent^[V] u := by
  suffices ∀ (m : ℕ) (u : Fin V), (rootChain F V u).length ≤ m →
      F'.parent^[V] u = F.parent^[V] u from fun u => this _ u (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro u hle
    exact absurd (rootChain_length_pos F V u) (Nat.not_lt_of_ge hle)
  | succ m ih =>
    intro u hle
    by_cases hu : u ∈ rootChain F V v
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      by_cases hi1 : i + 1 < (rootChain F V v).length
      · obtain ⟨j, hj, hij, hpij⟩ := hrw.reparent_strict_ancestor i hi1
        have hlen_i : (rootChain F V ((rootChain F V v)[i]'hi)).length =
            (rootChain F V v).length - i := by
          rw [rootChain_drop, List.length_drop]
        have hlen_j : (rootChain F V ((rootChain F V v)[j]'hj)).length ≤ m := by
          rw [rootChain_drop, List.length_drop]
          omega
        have hchain_rt : ∀ (t : ℕ) (ht : t < (rootChain F V v).length),
            F.parent^[V] ((rootChain F V v)[t]'ht) = F.parent^[V] v := by
          intro t ht
          rw [rootChain_getElem_eq_iterate, ← Function.iterate_add_apply, Nat.add_comm V t,
            Function.iterate_add_apply, Function.iterate_fixed (F.acyclic v)]
        rw [← iterate_parent_step F', hpij, ih _ hlen_j, hchain_rt j hj, hchain_rt i hi]
      · have hilast : i = (rootChain F V v).length - 1 := by omega
        subst hilast
        rw [rootChain_last_eq_iterate F V v (F.acyclic v),
          Function.iterate_fixed hrw.parent_root, Function.iterate_fixed (F.acyclic v)]
    · have hpu := hrw.parent_eq_of_notMem u hu
      by_cases hp : F.parent u = u
      · rw [Function.iterate_fixed (hpu.trans hp), Function.iterate_fixed hp]
      · have hlen' : (rootChain F V (F.parent u)).length ≤ m := by
          rw [rootChain_eq_cons_of_ne F hp, List.length_cons] at hle
          omega
        rw [← iterate_parent_step F', hpu, ih _ hlen', iterate_parent_step F]

/-- Valid ancestor rewiring from `v ∈ S` preserves any parent-closed set `S`. -/
theorem IsValidPathRewire.preserve {F F' : ColoredPointerForest K V} {v : Fin V}
    {S : Fin V → Prop} (hrw : IsValidPathRewire F F' v)
    (hcl : ∀ u, S u → S (F.parent u)) (hv : S v) :
    ∀ u, S u → S (F'.parent u) := by
  intro u hu
  by_cases hm : u ∈ rootChain F V v
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    by_cases hi1 : i + 1 < (rootChain F V v).length
    · obtain ⟨j, hj, _, hpij⟩ := hrw.reparent_strict_ancestor i hi1
      rw [hpij]
      exact mem_rootChain_closed F hcl hv (List.getElem_mem hj)
    · have hilast : i = (rootChain F V v).length - 1 := by omega
      subst hilast
      have heq := rootChain_last_eq_iterate F V v (F.acyclic v)
      rwa [heq, hrw.parent_root, ← heq]
  · rw [hrw.parent_eq_of_notMem u hm]
    exact hcl u hu

/-- Valid ancestor rewiring preserves the no-entry invariant into any projected color `c₀`. -/
theorem IsValidPathRewire.no_enter {α : Type} {F F' : ColoredPointerForest K V}
    {v : Fin V} (hrw : IsValidPathRewire F F' v) (f : Fin K → α) (c₀ : α)
    (hno : ∀ x : Fin V, f (F.col x) ≠ c₀ → f (F.col (F.parent x)) ≠ c₀) :
    ∀ x : Fin V, f (F'.col x) ≠ c₀ → f (F'.col (F'.parent x)) ≠ c₀ := by
  rw [hrw.col_eq]
  intro x hx
  by_cases hmem : x ∈ rootChain F V v
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    by_cases hi1 : i + 1 < (rootChain F V v).length
    · obtain ⟨j, hj, hij, hpij⟩ := hrw.reparent_strict_ancestor i hi1
      rw [hpij, rootChain_getElem_eq_iterate]
      have hiter : ∀ t : ℕ, f (F.col (F.parent^[i + t] v)) ≠ c₀ := by
        intro t
        induction t with
        | zero => simpa only [Nat.add_zero, ← rootChain_getElem_eq_iterate F V v i hi] using hx
        | succ t iht =>
          rw [Nat.add_succ, Function.iterate_succ_apply']
          exact hno _ iht
      have hji : i + (j - i) = j := Nat.add_sub_cancel' (Nat.le_of_lt hij)
      simpa only [hji] using hiter (j - i)
    · have hilast : i = (rootChain F V v).length - 1 := by omega
      subst hilast
      have heq := rootChain_last_eq_iterate F V v (F.acyclic v)
      rw [heq, hrw.parent_root, ← heq]
      exact hx
  · rw [hrw.parent_eq_of_notMem x hmem]
    exact hno x hx

private theorem pathHalveChain_of_notMem (parent : Fin V → Fin V) :
    ∀ (l : List (Fin V)) {u : Fin V}, u ∉ l → pathHalveChain parent l u = parent u
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | [_, _], _, _ => rfl
  | a :: b :: z :: rest, u, hu => by
    have hua : u ≠ a := fun h => hu (List.mem_cons.mpr (Or.inl h))
    have huz : u ∉ z :: rest := fun h =>
      hu (List.mem_cons_of_mem a (List.mem_cons_of_mem b h))
    rw [pathHalveChain, Function.update_of_ne hua]
    exact pathHalveChain_of_notMem parent (z :: rest) huz

private theorem pathHalveChain_last (parent : Fin V → Fin V) :
    ∀ (l : List (Fin V)) (hpos : 0 < l.length), l.Nodup →
      pathHalveChain parent l (l[l.length - 1]'(Nat.sub_lt hpos Nat.one_pos)) =
        parent (l[l.length - 1]'(Nat.sub_lt hpos Nat.one_pos))
  | [], hpos, _ => absurd hpos (Nat.lt_irrefl 0)
  | [_], _, _ => rfl
  | [_, _], _, _ => rfl
  | a :: b :: z :: rest, _, hnd => by
    have hnd_a : a ∉ b :: z :: rest := (List.nodup_cons.mp hnd).1
    have hnd_z : (z :: rest).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
    have hlast_eq : (a :: b :: z :: rest)[rest.length + 2] = (z :: rest)[rest.length] := rfl
    have hne : (z :: rest)[rest.length] ≠ a := fun heq =>
      hnd_a (List.mem_cons_of_mem b (heq ▸ List.getElem_mem _))
    change Function.update (pathHalveChain parent (z :: rest)) a z
        ((a :: b :: z :: rest)[rest.length + 2]) =
      parent ((a :: b :: z :: rest)[rest.length + 2])
    rw [hlast_eq, Function.update_of_ne hne]
    exact pathHalveChain_last parent (z :: rest) (Nat.succ_pos _) hnd_z

private theorem pathHalveChain_step (parent : Fin V → Fin V) :
    ∀ (l : List (Fin V)), l.Nodup →
      (∀ (k : ℕ) (hk : k + 1 < l.length), parent (l[k]'(Nat.lt_of_succ_lt hk)) = l[k + 1]'hk) →
      ∀ (i : ℕ) (hi : i + 1 < l.length),
        ∃ (j : ℕ) (hj : j < l.length), i < j ∧
          pathHalveChain parent l (l[i]'(Nat.lt_of_succ_lt hi)) = l[j]'hj
  | [], _, _, _, hi => by
    simp only [List.length_nil] at hi
    omega
  | [_], _, _, _, hi => by
    simp only [List.length_singleton] at hi
    omega
  | [a, b], _, hstep, i, hi => by
    have hi0 : i = 0 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    subst hi0
    exact ⟨1, Nat.lt_succ_self 1, Nat.one_pos, hstep 0 (Nat.lt_succ_self 1)⟩
  | a :: b :: z :: rest, hnd, hstep, i, hi => by
    obtain ⟨ha, hnd1⟩ := List.nodup_cons.mp hnd
    obtain ⟨hb, hnd2⟩ := List.nodup_cons.mp hnd1
    cases i with
    | zero =>
      exact ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _)), by decide, by
        simp only [List.getElem_cons_zero, pathHalveChain, Function.update_self,
          List.getElem_cons_succ]⟩
    | succ i =>
      cases i with
      | zero =>
        have hba : b ≠ a := fun h => ha (h ▸ List.mem_cons_self)
        refine ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _)), by decide, ?_⟩
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, pathHalveChain,
          Function.update_of_ne hba, pathHalveChain_of_notMem parent (z :: rest) hb]
        exact hstep 1 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _)))
      | succ k =>
        have hk : k + 1 < (z :: rest).length := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)
        have hstep' : ∀ (m : ℕ) (hm : m + 1 < (z :: rest).length),
            parent ((z :: rest)[m]'(Nat.lt_of_succ_lt hm)) = (z :: rest)[m + 1]'hm := fun m hm =>
          hstep (m + 2) (Nat.succ_lt_succ (Nat.succ_lt_succ hm))
        obtain ⟨j', hj', hkj', heq⟩ := pathHalveChain_step parent (z :: rest) hnd2 hstep' k hk
        have hne : (z :: rest)[k]'(Nat.lt_of_succ_lt hk) ≠ a := fun h =>
          ha (List.mem_cons_of_mem b (h ▸ List.getElem_mem _))
        refine ⟨j' + 2, Nat.succ_lt_succ (Nat.succ_lt_succ hj'),
          Nat.succ_lt_succ (Nat.succ_lt_succ hkj'), ?_⟩
        simp only [List.getElem_cons_succ, pathHalveChain, Function.update_of_ne hne, heq]

/-- Full path compression satisfies `IsValidRewireParent`. -/
theorem fullCompressParent_valid (F : ColoredPointerForest K V) (v : Fin V) :
    IsValidRewireParent F v (fullCompressParent F v) := by
  have hlast := rootChain_last_eq_iterate F V v (F.acyclic v)
  have hroot_mem : F.parent^[V] v ∈ rootChain F V v := hlast ▸ List.getElem_mem _
  refine ⟨by simp only [fullCompressParent, hroot_mem, ↓reduceIte],
    fun u hu => by simp only [fullCompressParent, hu, ↓reduceIte], fun i hi => ?_⟩
  have hmem : (rootChain F V v)[i]'(Nat.lt_of_succ_lt hi) ∈ rootChain F V v := List.getElem_mem _
  exact ⟨(rootChain F V v).length - 1, Nat.sub_lt (rootChain_length_pos F V v) Nat.one_pos,
    by omega, by simp only [fullCompressParent, hmem, ↓reduceIte, hlast]⟩

/-- Single-pass path halving satisfies `IsValidRewireParent`. -/
theorem pathHalveChain_valid (F : ColoredPointerForest K V) (v : Fin V) :
    IsValidRewireParent F v (pathHalveChain F.parent (rootChain F V v)) := by
  have hnd := rootChain_nodup F V v
  have hlast := rootChain_last_eq_iterate F V v (F.acyclic v)
  have hroot : pathHalveChain F.parent (rootChain F V v) (F.parent^[V] v) = F.parent^[V] v := by
    rw [← hlast, pathHalveChain_last F.parent (rootChain F V v) (rootChain_length_pos F V v) hnd,
      hlast]
    exact F.acyclic v
  exact ⟨hroot, fun u hu => pathHalveChain_of_notMem F.parent (rootChain F V v) hu,
    pathHalveChain_step F.parent (rootChain F V v) hnd fun k hk => (rootChain_step F V v k hk).1⟩

/-- Single-pass path splitting satisfies `IsValidRewireParent`. -/
theorem pathSplitParent_valid (F : ColoredPointerForest K V) (v : Fin V) :
    IsValidRewireParent F v (pathSplitParent F v) := by
  have hroot : pathSplitParent F v (F.parent^[V] v) = F.parent^[V] v := by
    simp only [pathSplitParent, F.acyclic v, ite_self]
  refine ⟨hroot, fun u hu => by simp only [pathSplitParent, hu, ↓reduceIte], fun i hi => ?_⟩
  have hmem : (rootChain F V v)[i]'(Nat.lt_of_succ_lt hi) ∈ rootChain F V v := List.getElem_mem _
  have h1 := (rootChain_step F V v i hi).1
  by_cases hi2 : i + 2 < (rootChain F V v).length
  · refine ⟨i + 2, hi2, by omega, ?_⟩
    simp only [pathSplitParent, hmem, ↓reduceIte, h1, (rootChain_step F V v (i + 1) hi2).1]
  · have hilast : i + 1 = (rootChain F V v).length - 1 := by omega
    refine ⟨i + 1, hi, Nat.lt_succ_self i, ?_⟩
    simp only [pathSplitParent, hmem, ↓reduceIte, h1]
    have heq : (rootChain F V v)[i + 1]'hi = F.parent^[V] v := by
      simpa only [← hilast] using rootChain_last_eq_iterate F V v (F.acyclic v)
    rw [heq]
    exact F.acyclic v

/-- Full path compression is idempotent on the same query vertex `v`. -/
theorem fullCompressParent_idempotent (F : ColoredPointerForest K V) (v u : Fin V) :
    fullCompressParent (fullCompressParent_valid F v).toForest v u =
      (fullCompressParent_valid F v).toForest.parent u := by
  set F' := (fullCompressParent_valid F v).toForest
  have hv_mem : v ∈ rootChain F V v :=
    List.mem_of_getElem (rootChain_getElem_eq_iterate F V v 0 (rootChain_length_pos F V v))
  have hrv : F'.parent v = F.parent^[V] v := by
    simp only [F', IsValidRewireParent.toForest, fullCompressParent, hv_mem, ↓reduceIte]
  have hrr : F'.parent (F.parent^[V] v) = F.parent^[V] v :=
    (fullCompressParent_valid F v).parent_root
  have hrt' : F'.parent^[V] v = F.parent^[V] v :=
    (fullCompressParent_valid F v).isValidPathRewire.iterate_root_eq v
  simp only [fullCompressParent, hrt']
  split
  · next hm =>
    have hch_sub : u = v ∨ u = F.parent^[V] v := by
      by_cases hvr : F'.parent v = v
      · rw [rootChain_eq_of_parent_eq F' hvr, List.mem_singleton] at hm
        exact Or.inl hm
      · rw [rootChain_eq_cons_of_ne F' hvr, hrv, rootChain_eq_of_parent_eq F' hrr,
          List.mem_cons, List.mem_singleton] at hm
        exact hm
    rcases hch_sub with rfl | rfl
    · exact hrv.symm
    · exact hrr.symm
  · rfl

/-! ### Color crossings and coarsened-coloring star-lift -/

/-- Merging colors along `g` does not increase `colorCrossings`. -/
theorem colorCrossings_map_le {K₁ K₂ : ℕ} (col : Fin V → Fin K₁) (g : Fin K₁ → Fin K₂) :
    ∀ l : List (Fin V), colorCrossings (g ∘ col) l ≤ colorCrossings col l
  | [] => Nat.le_refl 0
  | [_] => Nat.le_refl 0
  | u :: w :: rest => by
    simp only [colorCrossings, Function.comp_apply]
    have ih := colorCrossings_map_le col g (w :: rest)
    by_cases h : col u = col w
    · simp only [h, ↓reduceIte, Nat.zero_add, ih]
    · split <;> omega

/-- Two colorings with the same pairwise equality relation along `l` induce the same
`colorCrossings`. -/
theorem colorCrossings_congr_on {K₁ K₂ : ℕ} (c₁ : Fin V → Fin K₁) (c₂ : Fin V → Fin K₂) :
    ∀ {l : List (Fin V)},
      (∀ u ∈ l, ∀ w ∈ l, c₁ u = c₁ w ↔ c₂ u = c₂ w) →
      colorCrossings c₁ l = colorCrossings c₂ l
  | [], _ => rfl
  | [_], _ => rfl
  | u :: w :: rest, h => by
    have huw : c₁ u = c₁ w ↔ c₂ u = c₂ w :=
      h u List.mem_cons_self w (List.mem_cons_of_mem u List.mem_cons_self)
    have htail := colorCrossings_congr_on c₁ c₂ (l := w :: rest) fun a ha b hb =>
      h a (List.mem_cons_of_mem u ha) b (List.mem_cons_of_mem u hb)
    simp only [colorCrossings, huw, htail]

/-- A nonempty chain whose endpoints have distinct colors has at least one color crossing. -/
theorem colorCrossings_pos_of_ne (col : Fin V → Fin K) :
    ∀ (l : List (Fin V)) (hpos : 0 < l.length),
      col (l[0]'hpos) ≠ col (l[l.length - 1]'(Nat.sub_lt hpos Nat.one_pos)) →
      1 ≤ colorCrossings col l
  | [], hpos, _ => absurd hpos (Nat.lt_irrefl 0)
  | [_], _, hne => absurd rfl hne
  | u :: w :: rest, _, hne => by
    simp only [colorCrossings]
    by_cases huw : col u = col w
    · simp only [huw, ↓reduceIte, Nat.zero_add]
      refine colorCrossings_pos_of_ne col (w :: rest) (Nat.succ_pos _) ?_
      simpa only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ,
        List.getElem_cons_zero, ← huw] using hne
    · simp only [huw, ↓reduceIte]
      omega

/-- On a duplicate-free chain with identity coloring, every edge is a color crossing. -/
theorem colorCrossings_id_nodup {N : ℕ} :
    ∀ {l : List (Fin N)}, l.Nodup → colorCrossings id l + 1 = max 1 l.length
  | [], _ => rfl
  | [_], _ => rfl
  | u :: w :: rest, hnd => by
    obtain ⟨hu, hnd'⟩ := List.nodup_cons.mp hnd
    have huw : u ≠ w := fun h => hu (h ▸ List.mem_cons_self)
    have ih := colorCrossings_id_nodup hnd'
    simp only [colorCrossings, id_eq, huw, ↓reduceIte, List.length_cons] at ih ⊢
    omega

private theorem colorCrossings_coarse_chain_aux {K₁ K₂ : ℕ} (parent : Fin V → Fin V)
    (col : Fin V → Fin K₁) (g : Fin K₁ → Fin K₂) (c₀ : Fin K₁)
    (hlocal : ∀ u : Fin V, col u = c₀ → g (col (parent u)) = g c₀) :
    ∀ (l : List (Fin V)) (hpos : 0 < l.length),
      (∀ (k : ℕ) (hk : k + 1 < l.length), parent (l[k]'(Nat.lt_of_succ_lt hk)) = l[k + 1]'hk) →
      col (l[0]'hpos) = c₀ →
      col (l[l.length - 1]'(Nat.sub_lt hpos Nat.one_pos)) ≠ c₀ →
      colorCrossings (g ∘ col) l + 1 ≤ colorCrossings col l
  | [], hpos, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | [_], _, _, h0, hlast => absurd h0 hlast
  | u :: w :: rest, _, hstep, h0, hlast => by
    simp only [List.getElem_cons_zero] at h0
    have hw : parent u = w := hstep 0 (Nat.succ_lt_succ (Nat.succ_pos _))
    by_cases hcw : col w = c₀
    · have ih := colorCrossings_coarse_chain_aux parent col g c₀ hlocal (w :: rest)
        (Nat.succ_pos _) (fun k hk => hstep (k + 1) (Nat.succ_lt_succ hk)) hcw
        (by simpa only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ] using hlast)
      have heq : col u = col w := h0.trans hcw.symm
      simpa only [colorCrossings, Function.comp_apply, heq, ↓reduceIte, Nat.zero_add] using ih
    · have hne : col u ≠ col w := fun h => hcw (h.symm.trans h0)
      have hgeq : g (col u) = g (col w) := by
        rw [h0, ← hw, hlocal u h0]
      have hmono := colorCrossings_map_le col g (w :: rest)
      simp only [colorCrossings, Function.comp_apply, hgeq, hne, ↓reduceIte]
      omega

/-- **General Pointwise Coarsened-Coloring Star-Lift Lemma:** for any coarsening map
`g : Fin K₁ → Fin K₂`, when every node of fine color `F.col v` has its parent in the same `g`-fiber
while the root of `v` has a distinct fine color, fine color crossings exceed `g`-coarse crossings
by at least `1`. -/
theorem colorCrossings_coarse_chain_le {K₁ K₂ : ℕ}
    (F : ColoredPointerForest K₁ V) (g : Fin K₁ → Fin K₂) (v : Fin V)
    (hlocal : ∀ u : Fin V, F.col u = F.col v → g (F.col (F.parent u)) = g (F.col v))
    (hne_root : F.col (F.parent^[V] v) ≠ F.col v) :
    colorCrossings (g ∘ F.col) (rootChain F V v) + 1 ≤
      colorCrossings F.col (rootChain F V v) := by
  refine colorCrossings_coarse_chain_aux F.parent F.col g (F.col v) hlocal
    (rootChain F V v) (rootChain_length_pos F V v)
    (fun k hk => (rootChain_step F V v k hk).1) ?_ ?_
  · rw [rootChain_getElem_eq_iterate, Function.iterate_zero_apply]
  · rwa [rootChain_last_eq_iterate F V v (F.acyclic v)]

end ForestProperties

end Cslib.DataStructure.DisjointSet.LowerBound
