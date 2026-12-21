/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.SteinerTree.Metric
import CslibFrontier.Tactic.LinarithCast

/-!
# Zelikovsky's 11/6-approximation algorithm for metric Steiner tree

This module formalizes Zelikovsky's 11/6-approximation algorithm [Zelikovsky1993] for the metric
Steiner tree problem, strictly beating the classical factor-2 MST heuristic of
`CslibFrontier.Algorithms.Lean.SteinerTree.Metric`.

## Overview and proof structure

1. **3-stars and 3-restricted Steiner trees**:
   A `ThreeStar α` connects a triple of terminals `a, b, c : α` through a center `center : α` at
   cost `δ center a + δ center b + δ center c` (a 2-terminal edge `(u, v)` is represented as the
   degenerate 3-star `⟨u, u, v, u⟩` of cost `δ u v` when `δ u u = 0`). A 3-restricted Steiner tree
   is a list `Z : List (ThreeStar α)` connecting `R`, and `opt3Restricted δ R` is its least cost.
2. **The `5/3` structural bound (`three_mul_opt3Restricted_le_five_mul_steinerOpt`)**:
   Every metric Steiner tree connecting `R` converts into a full binary tree `B` whose leaves are
   `R` with `B.cost δ ≤ edgeCost δ T`. Defining `p B : ℚ` as the expected root-to-leaf path length
   under uniform left/right choices (so some leaf of `B` lies at distance `≤ p B` from the root),
   the 2-state potential inequality
   `2 · F_C B + F_E B + 4 · p B ≤ 5 · B.cost δ`
   together with `F_C B ≤ F_E B` yields `3 · opt3Restricted δ R ≤ 5 · steinerOpt δ R` directly by
   structural induction on `B`.
3. **Greedy 3-star contraction (`zelikovskySteiner`) and the `11/6` bound**:
   Tracking contracted terminal components by a `DisjointSet.Partition R.length` and the residual
   MST cost `mstCost δ R p := totalWeight (kruskalScan p (sortedTerminalEdges δ R))`, contracting
   a 3-star `s` yields `save p s := mstCost p - mstCost (contract p s)` and net gain
   `win p s := save p s - s.cost δ R`. The greedy algorithm `zelikovskySteiner δ V R` repeatedly
   contracts a candidate 3-star (with center in `V`) maximizing `win` while `win > 0`, and finishes
   with the remaining Kruskal MST edges.
   A single-edge Kruskal exchange lemma on `Partition R.length` shows that each greedy step
   preserves `2 · cost(ALG) ≤ mstCost(p) + cost(Z)` (`two_mul_edgeCost_zelikovskySteiner_le`).
   Combining `MST ≤ 2 · OPT` (`edgeCost_steinerMST_le_two_mul_of_diag`) with
   `3 · opt3 ≤ 5 · OPT` gives
   `6 · cost(zelikovskySteiner δ V R) ≤ 3 · MST + 3 · opt3 ≤ 6 · OPT + 5 · OPT = 11 · OPT`
   (`six_mul_edgeCost_zelikovskySteiner_le_steinerOpt`).

## Limitations

The algorithm is a pure computable Lean function parameterized by a finite candidate vertex list
`V : List α`; no machine-level running-time certificate is formalized here. Citations to
[Zelikovsky1993] rely on bibliographic metadata and standard presentations; the original paper was
not inspected firsthand.

## Main definitions

* `ThreeStar`, `ThreeStar.cost`, `ThreeStar.edges`, `threeRestrictedEdges`, `threeRestrictedCost`,
  `opt3Restricted`: 3-stars and 3-restricted Steiner trees.
* `ThreeStarIdx`, `contract`, `mstCost`, `save`, `win`: indexed 3-stars, contraction over
  `DisjointSet.Partition`, residual MST cost, save and win functions.
* `candidateThreeStars`, `bestThreeStar`, `zelikovskyLoop`, `zelikovskySteiner`: Zelikovsky's
  greedy 3-star contraction algorithm.

## Main results

* `three_mul_opt3Restricted_le_five_mul_steinerOpt`: `3 · opt3Restricted δ R ≤ 5 · steinerOpt δ R`.
* `connects_zelikovskySteiner`: `zelikovskySteiner δ V R` connects all terminals in `R`.
* `two_mul_edgeCost_zelikovskySteiner_le`: `2 · cost(ALG) ≤ cost(steinerMST) + cost(Z)` for every
  3-restricted Steiner tree `Z` with centers in `V`.
* `six_mul_edgeCost_zelikovskySteiner_le`, `six_mul_edgeCost_zelikovskySteiner_le_steinerOpt`:
  `6 · edgeCost δ (zelikovskySteiner δ V R) ≤ 11 · steinerOpt δ R`.

## References

* [A. Z. Zelikovsky, *An 11/6-Approximation Algorithm for the Network Steiner
  Problem*][Zelikovsky1993]
-/

public section

namespace Cslib.Algorithms.Lean.SteinerTree

open Cslib.DataStructure.DisjointSet Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.Lean.TSP

/-! ### 3-stars and 3-restricted Steiner trees -/

/-- A **3-star** (3-restricted full Steiner component): three terminals `a, b, c` connected through
a center vertex `center`. A 2-terminal edge `(u, v)` is represented as `⟨u, u, v, u⟩`. -/
structure ThreeStar (α : Type*) where
  /-- First terminal. -/
  a : α
  /-- Second terminal. -/
  b : α
  /-- Third terminal. -/
  c : α
  /-- Central Steiner (or terminal) vertex. -/
  center : α
  deriving DecidableEq, Repr

namespace ThreeStar

variable {α : Type*}

/-- The cost of a 3-star: `δ center a + δ center b + δ center c`. -/
@[expose] def cost (δ : α → α → ℕ) (s : ThreeStar α) : ℕ :=
  δ s.center s.a + δ s.center s.b + δ s.center s.c

/-- The three edges of a 3-star connecting `center` to `a`, `b`, and `c`. -/
@[expose] def edges (s : ThreeStar α) : List (α × α) :=
  [(s.center, s.a), (s.center, s.b), (s.center, s.c)]

/-- The terminal-spanning edges `[(s.a, s.b), (s.b, s.c)]` induced by a 3-star `s`. -/
@[expose] def terminalEdges (s : ThreeStar α) : List (α × α) :=
  [(s.a, s.b), (s.b, s.c)]

end ThreeStar

/-- The combined edge list of a list of 3-stars. -/
@[expose] def threeRestrictedEdges {α : Type*} (Z : List (ThreeStar α)) : List (α × α) :=
  Z.flatMap ThreeStar.edges

/-- The total cost of a list of 3-stars. -/
@[expose] def threeRestrictedCost {α : Type*} (δ : α → α → ℕ) (Z : List (ThreeStar α)) : ℕ :=
  (Z.map (ThreeStar.cost δ)).sum

theorem edgeCost_threeRestrictedEdges {α : Type*} (δ : α → α → ℕ) (Z : List (ThreeStar α)) :
    edgeCost δ (threeRestrictedEdges Z) = threeRestrictedCost δ Z := by
  simp only [threeRestrictedEdges, threeRestrictedCost, edgeCost, List.flatMap_def,
    List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def, ThreeStar.edges,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact congrArg List.sum (List.map_congr_left fun _ _ => (Nat.add_assoc _ _ _).symm)

/-- `Z` is a valid **3-restricted Steiner tree** for `R`: every star's terminals lie in `R` and
the stars connect `R` through shared terminals (full components intersecting only at terminals). -/
@[expose] def IsThreeRestricted {α : Type*} (R : List α) (Z : List (ThreeStar α)) : Prop :=
  (∀ s ∈ Z, s.a ∈ R ∧ s.b ∈ R ∧ s.c ∈ R) ∧ Connects (Z.flatMap ThreeStar.terminalEdges) R

/-- Every valid 3-restricted Steiner tree connects `R` via its underlying Steiner edges. -/
theorem IsThreeRestricted.connects {α : Type*} {R : List α} {Z : List (ThreeStar α)}
    (hZ : IsThreeRestricted R Z) : Connects (threeRestrictedEdges Z) R := by
  intro u hu v hv
  refine (Relation.EqvGen.equivalence _).eqvGen_iff.mp <| (hZ.2 u hu v hv).mono fun x y hxy => ?_
  obtain ⟨s, hsZ, hse⟩ := List.mem_flatMap.mp hxy
  have hstar {p} (hp : (s.center, p) ∈ s.edges) :
      Relation.EqvGen (fun a b => (a, b) ∈ threeRestrictedEdges Z) s.center p :=
    .rel _ _ (List.mem_flatMap.mpr ⟨s, hsZ, hp⟩)
  simp only [ThreeStar.terminalEdges, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hse
  rcases hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact .trans _ _ _ (.symm _ _ (hstar (by simp [ThreeStar.edges])))
      (hstar (by simp [ThreeStar.edges]))

/-- The optimum cost of a 3-restricted Steiner tree connecting `R`. -/
noncomputable def opt3Restricted {α : Type*} (δ : α → α → ℕ) (R : List α) : ℕ :=
  sInf {c | ∃ Z, IsThreeRestricted R Z ∧ threeRestrictedCost δ Z = c}

theorem opt3Restricted_le {α : Type*} {δ : α → α → ℕ} {R : List α} {Z : List (ThreeStar α)}
    (hZ : IsThreeRestricted R Z) : opt3Restricted δ R ≤ threeRestrictedCost δ Z :=
  Nat.sInf_le ⟨Z, hZ, rfl⟩

/-! ### Part 1: Full binary tree conversion and the `5/3` structural bound -/

section StructuralBound

variable {α : Type*}

/-- A full binary tree with vertex labels at leaves and internal nodes. -/
private inductive BinTree (α : Type*) where
  | leaf (x : α)
  | node (x : α) (l r : BinTree α)

private def BinTree.root : BinTree α → α
  | .leaf x => x
  | .node x _ _ => x

private def BinTree.cost (δ : α → α → ℕ) : BinTree α → ℕ
  | .leaf _ => 0
  | .node x l r => δ x l.root + δ x r.root + l.cost δ + r.cost δ

private def BinTree.leaves : BinTree α → List α
  | .leaf x => [x]
  | .node _ l r => l.leaves ++ r.leaves

private def BinTree.verts : BinTree α → List α
  | .leaf x => [x]
  | .node x l r => x :: (l.verts ++ r.verts)

private theorem BinTree.leaves_subset_verts : ∀ {B : BinTree α} {x : α}, x ∈ B.leaves → x ∈ B.verts
  | .leaf _, _, h => h
  | .node _ l r, _, h => by
    simp only [BinTree.leaves, BinTree.verts, List.mem_cons, List.mem_append] at h ⊢
    exact .inr (h.imp l.leaves_subset_verts r.leaves_subset_verts)

/-- Expected root-to-leaf path length under uniform left/right choices at every internal node. -/
private def BinTree.expectedDepth (δ : α → α → ℕ) : BinTree α → ℚ
  | .leaf _ => 0
  | .node x l r => ((δ x l.root + δ x r.root : ℚ) + l.expectedDepth δ + r.expectedDepth δ) / 2

private theorem BinTree.expectedDepth_nonneg (δ : α → α → ℕ) :
    ∀ B : BinTree α, 0 ≤ B.expectedDepth δ
  | .leaf _ => le_rfl
  | .node x l r => div_nonneg (by
      linarith [l.expectedDepth_nonneg δ, r.expectedDepth_nonneg δ,
        Nat.cast_nonneg (α := ℚ) (δ x l.root), Nat.cast_nonneg (α := ℚ) (δ x r.root)])
      (by norm_num)

/-- Every binary tree has a leaf whose distance from the root is at most `expectedDepth`. -/
private theorem BinTree.exists_leaf_dist_le {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) :
    ∀ B : BinTree α, ∃ u ∈ B.leaves, (δ B.root u : ℚ) ≤ B.expectedDepth δ
  | .leaf x => ⟨x, List.mem_cons_self, by simp [BinTree.root, BinTree.expectedDepth, hdiag x]⟩
  | .node x l r => by
    obtain ⟨ul, hul, hdl⟩ := l.exists_leaf_dist_le hdiag htri
    obtain ⟨ur, hur, hdr⟩ := r.exists_leaf_dist_le hdiag htri
    simp only [BinTree.leaves, BinTree.root.eq_2, BinTree.expectedDepth]
    rcases le_total (δ x ul) (δ x ur) with hcmp | hcmp
    · exact ⟨ul, List.mem_append_left _ hul, by
        cast_linarith only [hdl, hdr, hcmp, htri x l.root ul, htri x r.root ur]⟩
    · exact ⟨ur, List.mem_append_right _ hur, by
        cast_linarith only [hdl, hdr, hcmp, htri x l.root ul, htri x r.root ur]⟩

/-- Validity of a 3-restricted Steiner tree `Z` on the leaves of `B` using centers in `B.verts`. -/
private def IsBinTree3 (B : BinTree α) (Z : List (ThreeStar α)) : Prop :=
  (∀ s ∈ Z, s.a ∈ B.leaves ∧ s.b ∈ B.leaves ∧ s.c ∈ B.leaves ∧ s.center ∈ B.verts) ∧
    Connects (Z.flatMap ThreeStar.terminalEdges) B.leaves

/-- Helper: minimum cost of a 3-restricted tree for `B.leaves` using centers only in `B.verts`. -/
private noncomputable def binOpt3 (δ : α → α → ℕ) (B : BinTree α) : ℕ :=
  sInf {c | ∃ Z : List (ThreeStar α), IsBinTree3 B Z ∧ threeRestrictedCost δ Z = c}

private theorem binOpt3_leaf (δ : α → α → ℕ) (x : α) : binOpt3 δ (.leaf x) = 0 :=
  Nat.le_zero.mp <| Nat.sInf_le ⟨[], ⟨(fun _ h => nomatch h), fun a ha b hb => by
    rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
    exact .refl _⟩, rfl⟩

/-- Helper: lifting a connecting list `Z` into a larger list `Z'` preserves `EqvGen`. -/
private theorem eqvGen_terminalEdges_mono {Z Z' : List (ThreeStar α)} (hsub : Z ⊆ Z')
    {u v : α} (h : Relation.EqvGen (fun a b => (a, b) ∈ Z.flatMap ThreeStar.terminalEdges) u v) :
    Relation.EqvGen (fun a b => (a, b) ∈ Z'.flatMap ThreeStar.terminalEdges) u v :=
  h.mono fun _ _ hab => by
    obtain ⟨s, hs, hse⟩ := List.mem_flatMap.mp hab
    exact List.mem_flatMap.mpr ⟨s, hsub hs, hse⟩

/-- Helper: joining valid 3-restricted trees `Zl`, `Zr` for subtrees `l`, `r` via the 2-star
`⟨ul, ul, ur, ul⟩` yields a valid 3-restricted tree for `BinTree.node x l r`. -/
private theorem combine_node_threeRestricted {x ul ur : α} {l r : BinTree α}
    {Zl Zr : List (ThreeStar α)} (hul : ul ∈ l.leaves) (hur : ur ∈ r.leaves)
    (hZl : IsBinTree3 l Zl) (hZr : IsBinTree3 r Zr) :
    IsBinTree3 (.node x l r) ((⟨ul, ul, ur, ul⟩ : ThreeStar α) :: (Zl ++ Zr)) := by
  refine ⟨fun s hs => ?_, connects_of_forall_eqvGen (c := ur) fun w hw =>
    (List.mem_append.mp hw).elim
      (fun h => .trans _ _ _
        (eqvGen_terminalEdges_mono (fun _ hs => .tail _ (List.mem_append_left _ hs))
          (hZl.2 w h ul hul))
        (.rel _ _ (by simp [ThreeStar.terminalEdges])))
      (fun h => eqvGen_terminalEdges_mono (fun _ hs => .tail _ (List.mem_append_right _ hs))
        (hZr.2 w h ur hur))⟩
  simp only [BinTree.leaves, BinTree.verts, List.mem_cons, List.mem_append] at hs ⊢
  rcases hs with rfl | h | h
  · exact ⟨.inl hul, .inl hul, .inr hur, .inr (.inl (l.leaves_subset_verts hul))⟩
  · have := hZl.1 s h
    tauto
  · have := hZr.1 s h
    tauto

private theorem exists_binOpt3 {δ : α → α → ℕ} (B : BinTree α) :
    ∃ Z : List (ThreeStar α), IsBinTree3 B Z ∧ threeRestrictedCost δ Z = binOpt3 δ B := by
  refine Nat.sInf_mem (s := {c | ∃ Z, IsBinTree3 B Z ∧ threeRestrictedCost δ Z = c}) ?_
  suffices (∃ u, u ∈ B.leaves) ∧ ∃ Z, IsBinTree3 B Z from
    this.2.elim fun Z hZ => ⟨_, Z, hZ, rfl⟩
  induction B with
  | leaf x =>
    exact ⟨⟨x, List.mem_cons_self⟩, [], ⟨(fun _ h => nomatch h), fun a ha b hb =>
      (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm ▸ .refl _⟩⟩
  | node _ _ _ ihl ihr =>
    obtain ⟨⟨ul, hul⟩, Zl, hZl⟩ := ihl
    obtain ⟨⟨ur, hur⟩, Zr, hZr⟩ := ihr
    exact ⟨⟨ul, List.mem_append_left _ hul⟩, _, combine_node_threeRestricted hul hur hZl hZr⟩

/-- Expanded-child cost `F_E B` in the 2-state potential induction for `5/3`. -/
private noncomputable def binFE (δ : α → α → ℕ) : BinTree α → ℚ
  | .leaf _ => 0
  | .node x l r =>
      (δ x l.root + δ x r.root : ℚ) + l.expectedDepth δ + r.expectedDepth δ +
      (binOpt3 δ l : ℚ) + (binOpt3 δ r : ℚ)

/-- Combining a 3-star (or 2-star) with two optimal child solutions bounds `binOpt3` by `binFE`. -/
private theorem binOpt3_le_binFE {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) :
    ∀ B : BinTree α, (binOpt3 δ B : ℚ) ≤ binFE δ B
  | .leaf x => by simp [binOpt3_leaf, binFE]
  | .node x l r => by
    obtain ⟨Zl, hZl, hZl_cost⟩ := exists_binOpt3 (δ := δ) l
    obtain ⟨Zr, hZr, hZr_cost⟩ := exists_binOpt3 (δ := δ) r
    obtain ⟨ul, hul, hdl⟩ := l.exists_leaf_dist_le hdiag htri
    obtain ⟨ur, hur, hdr⟩ := r.exists_leaf_dist_le hdiag htri
    have hle : binOpt3 δ (.node x l r) ≤ threeRestrictedCost δ (⟨ul, ul, ur, ul⟩ :: (Zl ++ Zr)) :=
      Nat.sInf_le ⟨_, combine_node_threeRestricted hul hur hZl hZr, rfl⟩
    simp only [threeRestrictedCost, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, ThreeStar.cost, hdiag ul, Nat.zero_add] at hle hZl_cost hZr_cost
    simp only [binFE]
    cast_linarith only [hle, hZl_cost, hZr_cost, hdl, hdr, htri ul x ur, htri x l.root ul,
      htri x r.root ur, hsymm ul x]

/-- One-sided expansion step: expanding child `l` inside a 3-star centered at `l.root` (or a 2-star
when `l` is a leaf) gives
`binOpt3 (node x l r) ≤ δ x l.root + δ x r.root + p r + binOpt3 r + binFE l`. -/
private theorem binOpt3_node_le_expand_left {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (x : α) (l r : BinTree α) :
    (binOpt3 δ (.node x l r) : ℚ) ≤
      (δ x l.root + δ x r.root : ℚ) + r.expectedDepth δ + (binOpt3 δ r : ℚ) + binFE δ l := by
  cases l with
  | leaf a =>
    simpa [binFE, BinTree.expectedDepth, binOpt3_leaf] using
      binOpt3_le_binFE hdiag hsymm htri (.node x (.leaf a) r)
  | node u ll lr =>
    obtain ⟨Zll, hZll, hZll_c⟩ := exists_binOpt3 (δ := δ) ll
    obtain ⟨Zlr, hZlr, hZlr_c⟩ := exists_binOpt3 (δ := δ) lr
    obtain ⟨Zr, hZr, hZr_c⟩ := exists_binOpt3 (δ := δ) r
    obtain ⟨ull, hull, hdll⟩ := ll.exists_leaf_dist_le hdiag htri
    obtain ⟨ulr, hulr, hdlr⟩ := lr.exists_leaf_dist_le hdiag htri
    obtain ⟨ur, hur, hdr⟩ := r.exists_leaf_dist_le hdiag htri
    let Z : List (ThreeStar α) := ⟨ull, ulr, ur, u⟩ :: (Zll ++ Zlr ++ Zr)
    have hle : binOpt3 δ (.node x (.node u ll lr) r) ≤ threeRestrictedCost δ Z :=
      Nat.sInf_le ⟨Z, ⟨fun s hs => by
          simp only [Z, BinTree.leaves, BinTree.verts, List.mem_cons, List.mem_append] at hs ⊢
          rcases hs with rfl | ((h | h) | h) <;> grind [hZll.1, hZlr.1, hZr.1],
        connects_of_forall_eqvGen (c := ulr) fun w hw => by
          rcases List.mem_append.mp hw with h12 | hr
          · exact (List.mem_append.mp h12).elim
              (fun h1 => .trans _ _ _ (eqvGen_terminalEdges_mono (by grind) (hZll.2 w h1 ull hull))
                (.rel _ _ (by simp [Z, ThreeStar.terminalEdges])))
              (fun h2 => eqvGen_terminalEdges_mono (by grind) (hZlr.2 w h2 ulr hulr))
          · exact .trans _ _ _ (eqvGen_terminalEdges_mono (by grind) (hZr.2 w hr ur hur))
              (.symm _ _ (.rel _ _ (by simp [Z, ThreeStar.terminalEdges])))⟩, rfl⟩
    simp only [Z, threeRestrictedCost, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, ThreeStar.cost] at hle hZll_c hZlr_c hZr_c
    simp only [BinTree.root.eq_2, binFE]
    cast_linarith only [hle, hZll_c, hZlr_c, hZr_c, hdll, hdlr, hdr, htri u ll.root ull,
      htri u lr.root ulr, htri u x ur, htri x r.root ur, hsymm u x]

/-- Symmetric expansion step: expanding child `r`. -/
private theorem binOpt3_node_le_expand_right {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (x : α) (l r : BinTree α) :
    (binOpt3 δ (.node x l r) : ℚ) ≤
      (δ x l.root + δ x r.root : ℚ) + l.expectedDepth δ + (binOpt3 δ l : ℚ) + binFE δ r := by
  have hswap : binOpt3 δ (.node x l r) ≤ binOpt3 δ (.node x r l) := by
    obtain ⟨Z, hZ, hZc⟩ := exists_binOpt3 (δ := δ) (.node x r l)
    refine hZc ▸ Nat.sInf_le ⟨Z, ⟨fun s hs => ?_, fun a ha b hb => ?_⟩, rfl⟩
    · have := hZ.1 s hs
      simp only [BinTree.leaves, BinTree.verts, List.mem_cons, List.mem_append] at this ⊢
      tauto
    · simp only [BinTree.leaves, List.mem_append] at ha hb
      exact hZ.2 a (List.mem_append.mpr ha.symm) b (List.mem_append.mpr hb.symm)
  cast_linarith only [hswap, binOpt3_node_le_expand_left hdiag hsymm htri x r l]

/-- The 2-state potential inequality `2 · binOpt3 B + binFE B + 4 · p B ≤ 5 · B.cost δ`. -/
private theorem binTree_potential_le {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) :
    ∀ B : BinTree α,
      2 * (binOpt3 δ B : ℚ) + binFE δ B + 4 * B.expectedDepth δ ≤ 5 * (B.cost δ : ℚ)
  | .leaf x => by simp [binOpt3_leaf, binFE, BinTree.expectedDepth, BinTree.cost]
  | .node x l r => by
    simp only [binFE, BinTree.expectedDepth, BinTree.cost, Nat.cast_add]
    linarith [binTree_potential_le hdiag hsymm htri l, binTree_potential_le hdiag hsymm htri r,
      binOpt3_node_le_expand_left hdiag hsymm htri x l r,
      binOpt3_node_le_expand_right hdiag hsymm htri x l r]

/-- Structural `5/3` bound on any full binary tree `B`: `3 · binOpt3 δ B ≤ 5 · B.cost δ`. -/
private theorem three_mul_binOpt3_le {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) (B : BinTree α) :
    3 * binOpt3 δ B ≤ 5 * B.cost δ := by
  have hQ : (3 * binOpt3 δ B : ℚ) ≤ (5 * B.cost δ : ℚ) := by
    linarith [binTree_potential_le hdiag hsymm htri B,
      binOpt3_le_binFE hdiag hsymm htri B, B.expectedDepth_nonneg δ]
  exact_mod_cast hQ

/-- Convert any rooted connecting edge list `F` (with vertices in `S`) into a full binary tree `B`
whose leaves coincide with `R`, whose vertices lie in `S`, and satisfying
`δ r₀ B.root + B.cost δ ≤ edgeCost δ F`. -/
private theorem exists_binTree_of_connects {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) {S : α → Prop}
    (F : List (α × α)) (r₀ : α) (R : List α) (hr₀ : S r₀) (hFS : ∀ e ∈ F, S e.1 ∧ S e.2)
    (hRne : R ≠ []) (hconn : Connects F (r₀ :: R)) :
    ∃ B : BinTree α,
      (∀ x, x ∈ B.leaves ↔ x ∈ R) ∧ (∀ v ∈ B.verts, S v) ∧
      δ r₀ B.root + B.cost δ ≤ edgeCost δ F := by
  classical
  if hred : ∃ e ∈ F, Connects (F.erase e) (r₀ :: R) then
    obtain ⟨e, heF, hconn'⟩ := hred
    have : (F.erase e).length < F.length := List.length_erase_add_one heF ▸ Nat.lt_succ_self _
    obtain ⟨B, hBl, hBv, hBc⟩ := exists_binTree_of_connects hdiag hsymm htri (F.erase e) r₀ R hr₀
      (fun _ hg => hFS _ (List.mem_of_mem_erase hg)) hRne hconn'
    exact ⟨B, hBl, hBv, hBc.trans (List.Sublist.sum_le_sum (List.erase_sublist.map _)
      fun _ _ => Nat.zero_le _)⟩
  else if hall : ∀ x ∈ R, x = r₀ then
    exact ⟨.leaf r₀, fun _ => by grind [BinTree.leaves, List.exists_mem_of_ne_nil R hRne],
      fun _ h => by grind [BinTree.verts], by grind [BinTree.root, BinTree.cost, hdiag r₀]⟩
  else
    push Not at hred hall
    obtain ⟨e, heF, v, he⟩ : ∃ e ∈ F, ∃ v, e = (r₀, v) ∨ e = (v, r₀) := by
      obtain ⟨r₁, hr₁, hr₁_ne⟩ := hall
      have hp := hconn r₁ (.tail _ hr₁) r₀ List.mem_cons_self
      rw [← Relation.reflTransGen_symmGen] at hp
      rcases hp.cases_tail with h | ⟨c, -, h | h⟩
      exacts [absurd h.symm hr₁_ne, ⟨_, h, c, .inr rfl⟩, ⟨_, h, c, .inl rfl⟩]
    let F' := F.erase e
    have hF'_len : F'.length < F.length := List.length_erase_add_one heF ▸ Nat.lt_succ_self _
    let Eqv := Relation.EqvGen fun a b : α => (a, b) ∈ F'
    have hcomp {x y z} (h : Eqv x y) : Eqv x z ↔ Eqv y z := ⟨.trans _ _ _ h.symm, .trans _ _ _ h⟩
    have hsplit {a} (ha : a ∈ r₀ :: R) : Eqv a r₀ ∨ Eqv a v :=
      (congrArg (Quot.lift (fun x => Eqv x r₀ ∨ Eqv x v) fun x y hxy => propext <|
        if h : (x, y) = e then by grind [Relation.EqvGen.refl]
        else or_congr (hcomp (.rel _ _ ((List.mem_erase_of_ne h).mpr hxy)))
          (hcomp (.rel _ _ ((List.mem_erase_of_ne h).mpr hxy))))
        (Quot.eqvGen_sound (hconn a ha r₀ List.mem_cons_self))).mpr (.inl (.refl _))
    let p (x : α) : Bool := decide (Eqv x r₀)
    have hFS' {P} g (h : g ∈ F'.filter P) := hFS g (List.mem_of_mem_erase (List.mem_filter.mp h).1)
    have hF_cost : δ r₀ v + edgeCost δ (F'.filter (p ·.1)) + edgeCost δ (F'.filter (!p ·.1)) =
        edgeCost δ F := by
      have h := (((List.perm_cons_erase heF).trans
        ((List.filter_append_perm (p ·.1) F').cons e).symm).map fun g => δ g.1 g.2).sum_eq
      rcases he with rfl | rfl <;>
        simp [edgeCost, hsymm v r₀] at h ⊢ <;> omega
    have hR₂_ne : R.filter (!p ·) ≠ [] := fun h0 => hred e heF <| connects_of_forall_eqvGen
      (c := r₀) fun _ _ => by grind [List.filter_eq_nil_iff, Relation.EqvGen.refl]
    have := (List.length_filter_le (fun g => !p g.1) F').trans_lt hF'_len
    obtain ⟨B₂, hB₂l, hB₂v, hB₂c⟩ := exists_binTree_of_connects hdiag hsymm htri
      (F'.filter (!p ·.1)) v (R.filter (!p ·)) (by grind [hFS _ heF]) hFS' hR₂_ne <|
      connects_of_forall_eqvGen (c := v) <| List.forall_mem_cons.2 ⟨.refl _, fun a ha =>
        eqvGen_filter_of_invariant (P := (!p ·)) (fun _ hg => by simp [p, hcomp (.rel _ _ hg)])
          (by grind [hsplit (a := a)]) (List.mem_filter.mp ha).2⟩
    if hR₁0 : R.filter p = [] then
      exact ⟨B₂, fun _ => by grind [List.filter_eq_nil_iff], hB₂v,
        by grind [htri r₀ v B₂.root]⟩
    else
      have := (List.length_filter_le (fun g => p g.1) F').trans_lt hF'_len
      obtain ⟨B₁, hB₁l, hB₁v, hB₁c⟩ := exists_binTree_of_connects hdiag hsymm htri
        (F'.filter (p ·.1)) r₀ (R.filter p) hr₀ hFS' hR₁0 <| connects_of_forall_eqvGen (c := r₀)
          (List.forall_mem_cons.2 ⟨.refl _, fun _ ha =>
            (fun h => eqvGen_filter_component h h) (of_decide_eq_true (List.mem_filter.mp ha).2)⟩)
      exact ⟨.node r₀ B₁ B₂, fun x => by cases hx : p x <;> simp [BinTree.leaves, hB₁l, hB₂l, hx],
        fun w hw => by grind [BinTree.verts],
        by grind [BinTree.root, BinTree.cost, hdiag r₀, htri r₀ v B₂.root]⟩
termination_by F.length

/-- **Structural `5/3` lemma** (with center tracking): for every edge list `T` connecting `R`,
there exists a 3-restricted Steiner tree `Z` connecting `R` whose centers lie among `R` and the
endpoints of `T`, with `3 · threeRestrictedCost δ Z ≤ 5 · edgeCost δ T`. -/
theorem exists_threeRestricted_cost_le {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    {R : List α} {T : List (α × α)} (hT : Connects T R) :
    ∃ Z : List (ThreeStar α),
      IsThreeRestricted R Z ∧
      (∀ s ∈ Z, s.center ∈ R ∨ ∃ e ∈ T, s.center = e.1 ∨ s.center = e.2) ∧
      3 * threeRestrictedCost δ Z ≤ 5 * edgeCost δ T := by
  rcases R with _ | ⟨r₀, R'⟩
  · exact ⟨[], ⟨(fun _ h => nomatch h), (fun _ h _ _ => nomatch h)⟩, (fun _ h => nomatch h),
      by simp [threeRestrictedCost]⟩
  · obtain ⟨B, hBl, hBv, hBc⟩ := exists_binTree_of_connects hdiag hsymm htri
      (S := fun v => v ∈ r₀ :: R' ∨ ∃ e ∈ T, v = e.1 ∨ v = e.2) T r₀ (r₀ :: R')
      (.inl List.mem_cons_self) (fun e he => ⟨.inr ⟨e, he, .inl rfl⟩, .inr ⟨e, he, .inr rfl⟩⟩)
      (List.cons_ne_nil _ _) fun a ha b hb =>
        hT a ((List.mem_cons.mp ha).elim (· ▸ List.mem_cons_self) id)
          b ((List.mem_cons.mp hb).elim (· ▸ List.mem_cons_self) id)
    obtain ⟨Z, hZ, hZc⟩ := exists_binOpt3 (δ := δ) B
    have hbound := hZc ▸ three_mul_binOpt3_le hdiag hsymm htri B
    exact ⟨Z, ⟨fun s hs => by
        have := hZ.1 s hs
        grind,
      fun a ha b hb => hZ.2 a ((hBl a).mpr ha) b ((hBl b).mpr hb)⟩,
      fun s hs => hBv _ (hZ.1 s hs).2.2.2, by omega⟩

/-- **Zelikovsky's `5/3` structural theorem for 3-restricted Steiner trees** ([Zelikovsky1993]):
for any metric `δ` (`δ x x = 0`, symmetric, triangle inequality),
`3 · opt3Restricted δ R ≤ 5 · steinerOpt δ R`. -/
theorem three_mul_opt3Restricted_le_five_mul_steinerOpt {δ : α → α → ℕ}
    (hdiag : ∀ x, δ x x = 0) (hsymm : ∀ x y, δ x y = δ y x)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) (R : List α) :
    3 * opt3Restricted δ R ≤ 5 * steinerOpt δ R := by
  obtain ⟨T, hT, hTopt⟩ := exists_connects_edgeCost_eq_steinerOpt δ R
  obtain ⟨Z, hZ, _, hZcost⟩ := exists_threeRestricted_cost_le hdiag hsymm htri hT
  exact hTopt ▸ (Nat.mul_le_mul_left 3 (opt3Restricted_le hZ)).trans hZcost

end StructuralBound

/-! ### Part 2: Indexed 3-stars, partition contractions, and the Kruskal exchange lemma -/

/-- An indexed 3-star on terminal indices `Fin k` with Steiner center `center : α`. -/
structure ThreeStarIdx (k : ℕ) (α : Type*) where
  /-- First terminal index. -/
  a : Fin k
  /-- Second terminal index. -/
  b : Fin k
  /-- Third terminal index. -/
  c : Fin k
  /-- Central vertex in the metric space. -/
  center : α
  deriving DecidableEq, Repr

namespace ThreeStarIdx

variable {α : Type*}

/-- The cost of an indexed 3-star on terminal list `R`. -/
@[expose] def cost (δ : α → α → ℕ) (R : List α) (s : ThreeStarIdx R.length α) : ℕ :=
  δ s.center R[s.a] + δ s.center R[s.b] + δ s.center R[s.c]

/-- The three edges of an indexed 3-star on terminal list `R`. -/
@[expose] def edges (R : List α) (s : ThreeStarIdx R.length α) : List (α × α) :=
  [(s.center, R[s.a]), (s.center, R[s.b]), (s.center, R[s.c])]

/-- Contract the three terminals of `s` into a single supernode in `p`. -/
@[expose] def contract {k : ℕ} (p : Partition k) (s : ThreeStarIdx k α) : Partition k :=
  (p.merge s.a s.b).merge s.b s.c

/-- Contract a list of indexed 3-stars sequentially starting from `p`. -/
private def contractAll {k : ℕ} (p : Partition k) (Z : List (ThreeStarIdx k α)) : Partition k :=
  Z.foldl contract p

end ThreeStarIdx

section ContractionTheory

variable {α : Type*}

/-- The weight-sorted complete graph on the terminal indices `Fin R.length`. -/
@[expose] def sortedTerminalEdges (δ : α → α → ℕ) (R : List α) :
    List (WeightedEdge R.length ℕ) :=
  sortEdges (completeEdges (terminalCost δ R))

/-- The cost of a minimum spanning tree of the terminal graph contracted by `p`. -/
@[expose] def mstCost (δ : α → α → ℕ) (R : List α) (p : Partition R.length) : ℕ :=
  totalWeight (kruskalScan p (sortedTerminalEdges δ R))

/-- The MST cost reduction obtained by contracting 3-star `s` into `p`. -/
@[expose] def save (δ : α → α → ℕ) (R : List α) (p : Partition R.length)
    (s : ThreeStarIdx R.length α) : ℕ :=
  mstCost δ R p - mstCost δ R (ThreeStarIdx.contract p s)

/-- Zelikovsky's net gain `win(p, s) = save(p, s) - cost(s)` (truncated at `0` in `ℕ`). -/
@[expose] def win (δ : α → α → ℕ) (R : List α) (p : Partition R.length)
    (s : ThreeStarIdx R.length α) : ℕ :=
  save δ R p s - s.cost δ R

/-- Refinement order on partitions: `p` refines `q` when every `p`-related pair is `q`-related. -/
private def PartLe {k : ℕ} (p q : Partition k) : Prop :=
  ∀ x y : Fin k, p.rel x y = true → q.rel x y = true

private theorem partLe_trans {k : ℕ} {p q r : Partition k} (h1 : PartLe p q) (h2 : PartLe q r) :
    PartLe p r := fun x y h => h2 x y (h1 x y h)

private theorem partLe_antisymm {k : ℕ} {p q : Partition k} (h1 : PartLe p q) (h2 : PartLe q p) :
    p = q :=
  Partition.ext fun x y => Bool.eq_iff_iff.mpr ⟨h1 x y, h2 x y⟩

private theorem PartLe.rel_eq_false {k : ℕ} {p q : Partition k} (h : PartLe p q) {x y : Fin k}
    (hq : q.rel x y = false) : p.rel x y = false :=
  Bool.eq_false_iff.mpr fun hp => by simp [h x y hp] at hq

private theorem partLe_merge_right {k : ℕ} (p : Partition k) (x y : Fin k) :
    PartLe p (p.merge x y) :=
  fun _ _ h => Partition.rel_merge_eq_true.mpr (Or.inl h)

private theorem partLe_merge_mono {k : ℕ} {p q : Partition k} (h : PartLe p q) (x y : Fin k) :
    PartLe (p.merge x y) (q.merge x y) := fun _ _ hab => by
  simp only [Partition.rel_merge_eq_true] at hab ⊢
  rcases hab with hab | ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [.inl (h _ _ hab), .inr (.inl ⟨h _ _ h1, h _ _ h2⟩), .inr (.inr ⟨h _ _ h1, h _ _ h2⟩)]

private theorem merge_le_of_le_of_rel {k : ℕ} {p q : Partition k} (h : PartLe p q)
    {x y : Fin k} (hxy : q.rel x y = true) : PartLe (p.merge x y) q := by
  simpa [Partition.merge_of_rel hxy] using partLe_merge_mono h x y

private theorem merge_merge_comm {k : ℕ} (p : Partition k) (a b c d : Fin k) :
    (p.merge a b).merge c d = (p.merge c d).merge a b := by
  change edgePartitionFrom p [⟨a, b, ()⟩, ⟨c, d, ()⟩] = edgePartitionFrom p [⟨c, d, ()⟩, ⟨a, b, ()⟩]
  exact Perm.edgePartitionFrom_eq (List.Perm.swap _ _ []) p

private theorem partLe_edgePartitionFrom_mono {k : ℕ} {W : Type} {p q : Partition k}
    (h : PartLe p q) : ∀ es : List (WeightedEdge k W),
      PartLe (edgePartitionFrom p es) (edgePartitionFrom q es)
  | [] => h
  | e :: es => partLe_edgePartitionFrom_mono (partLe_merge_mono h e.u e.v) es

private theorem partLe_edgePartitionFrom_self {k : ℕ} {W : Type} :
    ∀ (p : Partition k) (es : List (WeightedEdge k W)), PartLe p (edgePartitionFrom p es)
  | _, [] => fun _ _ h => h
  | p, e :: es => partLe_trans (partLe_merge_right p e.u e.v) (partLe_edgePartitionFrom_self _ es)

private theorem partLe_edgePartitionFrom_of_forall {k : ℕ} {W : Type} {q : Partition k} :
    ∀ {p : Partition k} {es : List (WeightedEdge k W)},
      PartLe p q → (∀ e ∈ es, q.rel e.u e.v = true) → PartLe (edgePartitionFrom p es) q
  | _, [], hpq, _ => hpq
  | p, e :: es, hpq, hes => partLe_edgePartitionFrom_of_forall (p := p.merge e.u e.v) (es := es)
      (merge_le_of_le_of_rel hpq (hes e List.mem_cons_self))
      fun e' he' => hes e' (List.mem_cons_of_mem _ he')

private theorem rel_eq_true_of_numComponents_eq_one {k : ℕ} {p : Partition k}
    (h : p.numComponents = 1) (x y : Fin k) : p.rel x y = true :=
  Partition.classOf_eq_iff.mp (Finset.card_le_one.mp h.le _
    (p.classOf_mem_components x) _ (p.classOf_mem_components y))

private theorem numComponents_eq_one_of_forall_rel {k : ℕ} (hk : 0 < k) {p : Partition k}
    (h : ∀ x y : Fin k, p.rel x y = true) : p.numComponents = 1 := by
  have hcomp : p.components = {p.classOf ⟨0, hk⟩} := by
    ext c
    simp only [Partition.mem_components, Finset.mem_singleton]
    exact ⟨fun ⟨a, ha⟩ => ha.symm.trans (Partition.classOf_eq_iff.mpr (h a _)),
      fun hc => ⟨⟨0, hk⟩, hc.symm⟩⟩
  rw [Partition.numComponents, hcomp, Finset.card_singleton]

private theorem kruskalScan_eq_nil_of_numComponents_eq_one {k : ℕ} {W : Type}
    {p : Partition k} (h : p.numComponents = 1) :
    ∀ es : List (WeightedEdge k W), kruskalScan p es = []
  | [] => rfl
  | e :: es => by
    rw [kruskalScan_cons, rel_eq_true_of_numComponents_eq_one h e.u e.v]
    exact kruskalScan_eq_nil_of_numComponents_eq_one h es

/-- If `p ≤ q`, then `kruskalScan q es` is a sublist of `kruskalScan p es`. -/
private theorem kruskalScan_sublist_of_partLe {k : ℕ} {W : Type} :
    ∀ (es : List (WeightedEdge k W)) {p q : Partition k}, PartLe p q →
      (kruskalScan q es).Sublist (kruskalScan p es)
  | [], _, _, _ => .slnil
  | e :: es, p, q, hpq => by
    rw [kruskalScan_cons, kruskalScan_cons]
    cases hq : q.rel e.u e.v
    · simp only [hpq.rel_eq_false hq, Bool.not_false, ↓reduceIte]
      exact (kruskalScan_sublist_of_partLe es (partLe_merge_mono hpq e.u e.v)).cons_cons e
    · cases hp : p.rel e.u e.v <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      · exact (kruskalScan_sublist_of_partLe es (merge_le_of_le_of_rel hpq hq)).cons e
      · exact kruskalScan_sublist_of_partLe es hpq

/-- An acyclic edge list over `p` cannot contain an edge whose endpoints are already `p`-related. -/
private theorem not_mem_of_isAcyclicFrom_of_rel {k : ℕ} {W : Type} {p : Partition k}
    {L : List (WeightedEdge k W)} (hL : IsAcyclicFrom p L) {e : WeightedEdge k W}
    (hrel : p.rel e.u e.v = true) : e ∉ L := fun hmem => by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
  have hf := (isAcyclicFrom_cons.mp ((Perm.isAcyclicFrom_iff List.perm_middle).mp hL)).1
  simp [hrel] at hf

/-- Merging a pair `(x, y)` with `p.rel x y = false` deletes a single unique edge `f*` from
`kruskalScan p es` (provided `es` connects `x` and `y` over `p`). -/
private theorem kruskalScan_merge_split {k : ℕ} {W : Type} :
    ∀ (es : List (WeightedEdge k W)) {p : Partition k} {x y : Fin k},
      p.rel x y = false → (edgePartitionFrom p es).rel x y = true →
      ∃ L₁ f L₂,
        kruskalScan p es = L₁ ++ f :: L₂ ∧
        kruskalScan (p.merge x y) es = L₁ ++ L₂ ∧
        (edgePartitionFrom p L₁).rel x y = false ∧
        (edgePartitionFrom p (L₁ ++ [f])).rel x y = true ∧
        f ∉ L₁ ++ L₂
  | [], p, x, y, hxy, hconn => by simp [hxy] at hconn
  | e :: es, p, x, y, hxy, hconn => by
    rw [kruskalScan_cons, kruskalScan_cons]
    cases hp : p.rel e.u e.v
    · simp only [Bool.not_false, ↓reduceIte]
      have hsym : (p.merge e.u e.v).rel x y = (p.merge x y).rel e.u e.v := by
        simp only [Partition.rel_merge, hxy, hp, p.rel_comm x e.u, p.rel_comm e.v y,
          p.rel_comm x e.v, p.rel_comm e.u y]
        cases p.rel e.u x <;> cases p.rel y e.v <;> cases p.rel e.v x <;> cases p.rel y e.u <;> rfl
      cases hm : (p.merge x y).rel e.u e.v
      · simp only [Bool.not_false, ↓reduceIte]
        obtain ⟨L₁, f, L₂, h1, h2, h3, h4, h5⟩ := kruskalScan_merge_split es (hsym.trans hm) hconn
        rw [merge_merge_comm p x y e.u e.v]
        exact ⟨e :: L₁, f, L₂, by simp [h1], by simp [h2], h3, h4, fun hf =>
          (List.mem_cons.mp hf).elim (fun hfe =>
            not_mem_of_isAcyclicFrom_of_rel (kruskalScan_isAcyclicFrom (p.merge e.u e.v) es)
              (by simp) (hfe ▸ h1 ▸ List.mem_append_right _ List.mem_cons_self)) h5⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have heq : p.merge e.u e.v = p.merge x y := partLe_antisymm
          (merge_le_of_le_of_rel (partLe_merge_right p x y) hm)
          (merge_le_of_le_of_rel (partLe_merge_right p e.u e.v) (hsym.trans hm))
        exact ⟨[], e, kruskalScan (p.merge x y) es, by simp [heq], by simp, hxy, by simp [heq],
          not_mem_of_isAcyclicFrom_of_rel (kruskalScan_isAcyclicFrom (p.merge x y) es) hm⟩
    · simp only [partLe_merge_right p x y _ _ hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact kruskalScan_merge_split es hxy
        (by simpa [edgePartitionFrom_cons, Partition.merge_of_rel hp] using hconn)

/-- `kruskalScan_merge_split` on a weight-sorted list: the scan weight drops by exactly
`f.weight`, and every edge of the prefix `L₁ ++ [f]` is a scanned edge no heavier than `f`. -/
private theorem kruskalScan_merge_split_sorted {k : ℕ} {es : List (WeightedEdge k ℕ)}
    (hes : es.Pairwise (fun a b => a.weight ≤ b.weight)) {p : Partition k} {x y : Fin k}
    (hxy : p.rel x y = false) (hconn : (edgePartitionFrom p es).rel x y = true) :
    ∃ L₁ f L₂,
      kruskalScan p es = L₁ ++ f :: L₂ ∧
      kruskalScan (p.merge x y) es = L₁ ++ L₂ ∧
      (edgePartitionFrom p L₁).rel x y = false ∧
      (edgePartitionFrom p (L₁ ++ [f])).rel x y = true ∧
      totalWeight (kruskalScan p es) - totalWeight (kruskalScan (p.merge x y) es) = f.weight ∧
      ∀ e ∈ L₁ ++ [f], e ∈ kruskalScan p es ∧ e.weight ≤ f.weight := by
  obtain ⟨L₁, f, L₂, h1, h2, h3, h4, -⟩ := kruskalScan_merge_split es hxy hconn
  refine ⟨L₁, f, L₂, h1, h2, h3, h4, ?_, fun e he => ⟨?_, ?_⟩⟩
  · simp only [h1, h2, totalWeight_append, totalWeight_cons]
    omega
  · simp only [h1, List.mem_append, List.mem_cons] at he ⊢
    tauto
  · have hpw := List.pairwise_append.mp (h1 ▸ hes.sublist (kruskalScan_sublist p es))
    exact (List.mem_append.mp he).elim (fun h => hpw.2.2 e h f List.mem_cons_self)
      (fun h => (List.mem_singleton.mp h) ▸ le_rfl)

/-- Cycle property of a sorted Kruskal scan: every edge of `L` strictly lighter than a scanned
edge `f` is already spanned by the edges scanned before `f`. -/
private theorem rel_edgePartitionFrom_of_weight_lt {k : ℕ} :
    ∀ {L : List (WeightedEdge k ℕ)}, L.Pairwise (fun a b => a.weight ≤ b.weight) →
      ∀ {r : Partition k} {M₁ M₂ : List (WeightedEdge k ℕ)} {f g : WeightedEdge k ℕ},
        kruskalScan r L = M₁ ++ f :: M₂ → g ∈ L → g.weight < f.weight →
        (edgePartitionFrom r M₁).rel g.u g.v = true
  | [], _, _, _, _, _, _, _, hg, _ => nomatch hg
  | a :: as, hL, r, M₁, _, _, g, hscan, hg, hgw => by
    obtain ⟨ha_le, has_sort⟩ := List.pairwise_cons.mp hL
    rw [kruskalScan_cons] at hscan
    cases hra : r.rel a.u a.v
    · simp only [hra, Bool.not_false, ↓reduceIte] at hscan
      cases M₁ with
      | nil =>
        obtain ⟨rfl, -⟩ := List.cons.inj hscan
        exact absurd hgw ((List.mem_cons.mp hg).elim (· ▸ le_rfl) (ha_le g)).not_gt
      | cons m M₁ =>
        obtain ⟨rfl, hscan'⟩ := List.cons.inj hscan
        exact (List.mem_cons.mp hg).elim (· ▸ rel_edgePartitionFrom_of_mem r List.mem_cons_self)
          fun hg => rel_edgePartitionFrom_of_weight_lt has_sort (r := r.merge a.u a.v) hscan' hg hgw
    · simp only [hra, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hscan
      exact (List.mem_cons.mp hg).elim (· ▸ partLe_edgePartitionFrom_self r M₁ _ _ hra)
        fun hg => rel_edgePartitionFrom_of_weight_lt has_sort hscan hg hgw

/-- Submodularity of a single merge on any weight-sorted list `es`. -/
private theorem kruskalScan_merge_submodular {k : ℕ} (es : List (WeightedEdge k ℕ))
    (hsort : es.Pairwise (fun a b => a.weight ≤ b.weight)) {p q : Partition k} (x y : Fin k)
    (hpq : PartLe p q) (hconn : (edgePartitionFrom p es).rel x y = true) :
    totalWeight (kruskalScan q es) - totalWeight (kruskalScan (q.merge x y) es) ≤
      totalWeight (kruskalScan p es) - totalWeight (kruskalScan (p.merge x y) es) := by
  cases hq_xy : q.rel x y
  · obtain ⟨Lq1, fq, _, hq1, -, hq3, -, hq_diff, -⟩ :=
      kruskalScan_merge_split_sorted hsort hq_xy (partLe_edgePartitionFrom_mono hpq es _ _ hconn)
    obtain ⟨Lp1, fp, -, -, -, -, hp4, hp_diff, hp_le⟩ :=
      kruskalScan_merge_split_sorted hsort (hpq.rel_eq_false hq_xy) hconn
    rw [hq_diff, hp_diff]
    exact le_of_not_gt fun hlt => by
      simpa [hq3] using partLe_edgePartitionFrom_of_forall
        (partLe_trans hpq (partLe_edgePartitionFrom_self q Lq1))
        (fun g hg => rel_edgePartitionFrom_of_weight_lt hsort hq1
          ((kruskalScan_sublist p es).subset (hp_le g hg).1)
          (lt_of_le_of_lt (hp_le g hg).2 hlt)) x y hp4
  · rw [Partition.merge_of_rel hq_xy, Nat.sub_self]
    exact Nat.zero_le _

/-- `sortedTerminalEdges δ R` connects all terminal indices when `0 < R.length`. -/
private theorem rel_edgePartitionFrom_sortedTerminalEdges (δ : α → α → ℕ) (R : List α)
    (p : Partition R.length) (x y : Fin R.length) :
    (edgePartitionFrom p (sortedTerminalEdges δ R)).rel x y = true := by
  rw [sortedTerminalEdges, Perm.edgePartitionFrom_eq (sortEdges_perm _) p]
  exact rel_edgePartitionFrom_of_mem p
    (e := ⟨x, y, terminalCost δ R x y⟩) (mem_completeEdges.mpr rfl)

/-- Merging a separated pair `(u, v)` deletes one edge `f` of the terminal MST `T_p`, lowers
`mstCost` by `f.weight`, leaves `u, v` disconnected in `T_p - f`, and every edge of `T_p` up to `f`
is no heavier than `f`. -/
private theorem mstCost_merge_split (δ : α → α → ℕ) (R : List α) {p : Partition R.length}
    {u v : Fin R.length} (huv : p.rel u v = false) :
    ∃ L₁ f L₂,
      kruskalScan p (sortedTerminalEdges δ R) = L₁ ++ f :: L₂ ∧
      kruskalScan (p.merge u v) (sortedTerminalEdges δ R) = L₁ ++ L₂ ∧
      (edgePartitionFrom p (L₁ ++ [f])).rel u v = true ∧
      (edgePartitionFrom p (L₁ ++ L₂)).rel u v = false ∧
      ((edgePartitionFrom p (L₁ ++ L₂)).merge u v).numComponents = 1 ∧
      mstCost δ R p - mstCost δ R (p.merge u v) = f.weight ∧
      ∀ e ∈ L₁ ++ [f], e ∈ kruskalScan p (sortedTerminalEdges δ R) ∧ e.weight ≤ f.weight := by
  obtain ⟨L₁, f, L₂, h1, h2, -, h4, h5, h6⟩ :=
    kruskalScan_merge_split_sorted (es := sortedTerminalEdges δ R) (sortEdges_sorted _)
      huv (rel_edgePartitionFrom_sortedTerminalEdges δ R p u v)
  have h1c : ((edgePartitionFrom p (L₁ ++ L₂)).merge u v).numComponents = 1 := by
    rw [← edgePartitionFrom_merge, ← h2, edgePartitionFrom_kruskalScan]
    exact numComponents_eq_one_of_forall_rel u.pos (rel_edgePartitionFrom_sortedTerminalEdges δ R _)
  have hQ_uv : (edgePartitionFrom p (L₁ ++ L₂)).rel u v = false := Bool.eq_false_iff.mpr fun h => by
    have hacyc := kruskalScan_isAcyclicFrom p (sortedTerminalEdges δ R)
    rw [IsAcyclicFrom, edgePartitionFrom_kruskalScan, h1,
      numComponents_eq_one_of_forall_rel u.pos
        (rel_edgePartitionFrom_sortedTerminalEdges δ R p)] at hacyc
    have hle := numComponents_le_edgePartitionFrom_add_length p (L₁ ++ L₂)
    rw [← Partition.numComponents_merge_of_rel h, h1c] at hle
    simp only [List.length_append, List.length_cons] at hacyc hle
    omega
  exact ⟨L₁, f, L₂, h1, h2, h4, hQ_uv, h1c, h5, h6⟩

/-- Any 2-terminal merge `(u, v)` across a coarser cut `q` (`PartLe p q`, `q.rel u v = false`)
drops `mstCost` by at least the weight of some `T_p`-edge crossing `q`. -/
private theorem exists_mst_cross_edge_le (δ : α → α → ℕ) (R : List α)
    {p q : Partition R.length} (hpq : PartLe p q) {u v : Fin R.length} (huv : q.rel u v = false) :
    ∃ e ∈ kruskalScan p (sortedTerminalEdges δ R),
      q.rel e.u e.v = false ∧ e.weight ≤ mstCost δ R p - mstCost δ R (p.merge u v) ∧
      e.weight = δ R[e.u] R[e.v] := by
  obtain ⟨M₁, f, _, -, -, htrue, -, -, hdiff, hle⟩ := mstCost_merge_split δ R (hpq.rel_eq_false huv)
  have ⟨e, he, hqe⟩ : ∃ e ∈ M₁ ++ [f], q.rel e.u e.v = false := by
    by_contra! h
    simpa [huv] using partLe_edgePartitionFrom_of_forall hpq
      (fun e he => Bool.eq_true_of_not_eq_false (h e he)) u v htrue
  exact ⟨e, (hle e he).1, hqe, hdiff ▸ (hle e he).2, mem_completeEdges.mp
    ((sortEdges_perm _).mem_iff.mp ((kruskalScan_sublist p _).subset (hle e he).1))⟩

/-- `mstCost` is antitone in the partition refinement order. -/
private theorem mstCost_le_of_partLe (δ : α → α → ℕ) (R : List α) {p q : Partition R.length}
    (h : PartLe p q) : mstCost δ R q ≤ mstCost δ R p :=
  Sublist.totalWeight_le (kruskalScan_sublist_of_partLe _ h) fun _ _ => Nat.zero_le _

/-- Two-step decomposition of `save` along the two merges of a 3-star. -/
private theorem save_eq_add (δ : α → α → ℕ) (R : List α) (p : Partition R.length)
    (s : ThreeStarIdx R.length α) :
    save δ R p s = (mstCost δ R p - mstCost δ R (p.merge s.a s.b)) +
      (mstCost δ R (p.merge s.a s.b) - mstCost δ R (ThreeStarIdx.contract p s)) := by
  have := mstCost_le_of_partLe δ R (partLe_merge_right p s.a s.b)
  have := mstCost_le_of_partLe δ R (partLe_merge_right (p.merge s.a s.b) s.b s.c)
  simp only [save, ThreeStarIdx.contract]
  omega

/-- Submodularity of `save` for a 3-star under partition refinement. -/
theorem save_le_of_partLe (δ : α → α → ℕ) (R : List α) {p q : Partition R.length}
    (h : ∀ x y, p.rel x y = true → q.rel x y = true) (s : ThreeStarIdx R.length α) :
    save δ R q s ≤ save δ R p s := by
  rw [save_eq_add, save_eq_add]
  exact Nat.add_le_add
    (kruskalScan_merge_submodular _ (sortEdges_sorted _) s.a s.b h
      (rel_edgePartitionFrom_sortedTerminalEdges δ R p s.a s.b))
    (kruskalScan_merge_submodular _ (sortEdges_sorted _) s.b s.c (partLe_merge_mono h s.a s.b)
      (rel_edgePartitionFrom_sortedTerminalEdges δ R (p.merge s.a s.b) s.b s.c))

/-- Single-merge save is bounded by the direct edge weight `δ R[u] R[v]`. -/
private theorem mstCost_sub_merge_le (δ : α → α → ℕ) (R : List α) (p : Partition R.length)
    (u v : Fin R.length) :
    mstCost δ R p - mstCost δ R (p.merge u v) ≤ δ R[u] R[v] := by
  cases huv : p.rel u v
  · let e0 : WeightedEdge R.length ℕ := ⟨u, v, δ R[u] R[v]⟩
    have he0_not : e0 ∉ kruskalScan (p.merge u v) (sortedTerminalEdges δ R) :=
      not_mem_of_isAcyclicFrom_of_rel (kruskalScan_isAcyclicFrom (p.merge u v) _) (by simp [e0])
    obtain ⟨l', hp, hs⟩ := List.erase_of_not_mem he0_not ▸
      (kruskalScan_sublist (p.merge u v) (sortedTerminalEdges δ R)).subperm.erase e0
    have hsub : (e0 :: kruskalScan (p.merge u v) (sortedTerminalEdges δ R)).Subperm
        (sortedTerminalEdges δ R) :=
      List.Subperm.trans ⟨e0 :: l', hp.cons e0, hs.cons_cons e0⟩
        (List.perm_cons_erase
          ((sortEdges_perm _).mem_iff.mpr (mem_completeEdges.mpr rfl))).symm.subperm
    have hle := totalWeight_kruskalScan_le p
      (sorted := sortedTerminalEdges δ R) (sortEdges_sorted _)
      ⟨hsub, isAcyclicFrom_cons.mpr ⟨huv, kruskalScan_isAcyclicFrom (p.merge u v) _⟩,
        Partition.ext fun _ _ => by
          rw [edgePartitionFrom_cons, edgePartitionFrom_kruskalScan,
            rel_edgePartitionFrom_sortedTerminalEdges, rel_edgePartitionFrom_sortedTerminalEdges]⟩
    simp only [mstCost, totalWeight_cons, e0] at hle ⊢
    omega
  · rw [Partition.merge_of_rel huv, Nat.sub_self]
    exact Nat.zero_le _

/-- Every degenerate 3-star (with at least two equal terminal indices) has `win = 0`. -/
private theorem win_eq_zero_of_dup {δ : α → α → ℕ} (hsymm : ∀ x y, δ x y = δ y x)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) (R : List α) (p : Partition R.length)
    {s : ThreeStarIdx R.length α} (hdup : s.a = s.b ∨ s.b = s.c ∨ s.a = s.c) :
    win δ R p s = 0 := by
  have hbound (u v : Fin R.length) (hm : ThreeStarIdx.contract p s = p.merge u v)
      (hle : δ s.center R[u] + δ s.center R[v] ≤ s.cost δ R) : win δ R p s = 0 := by
    have := mstCost_sub_merge_le δ R p u v
    have := hsymm R[u] s.center ▸ htri R[u] s.center R[v]
    simp only [win, save, hm]
    omega
  rcases hdup with h | h | h
  · exact hbound s.b s.c (by simp [ThreeStarIdx.contract, h]) (by simp [ThreeStarIdx.cost])
  · exact hbound s.a s.b (by simp [ThreeStarIdx.contract, h]) (by simp [ThreeStarIdx.cost])
  · exact hbound s.a s.b (by
      simp only [ThreeStarIdx.contract, ← h]
      exact Partition.merge_of_rel (by simp)) (by simp [ThreeStarIdx.cost])

/-- A 2-star formed from two terminal indices `(u, v)`. -/
private def twoStarIdx (R : List α) (u v : Fin R.length) : ThreeStarIdx R.length α :=
  ⟨u, u, v, R[u]⟩

private theorem cost_twoStarIdx {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0) (R : List α)
    (u v : Fin R.length) : (twoStarIdx R u v).cost δ R = δ R[u] R[v] := by
  simp [twoStarIdx, ThreeStarIdx.cost, hdiag]

private theorem contract_twoStarIdx (R : List α) (p : Partition R.length) (u v : Fin R.length) :
    ThreeStarIdx.contract p (twoStarIdx R u v) = p.merge u v := by
  simp [twoStarIdx, ThreeStarIdx.contract]

private theorem contract_eq_of_subset {k : ℕ} (p : Partition k) {a₁ b₁ c₁ a₂ b₂ c₂ : Fin k}
    (h12 : ∀ x, (x = a₁ ∨ x = b₁ ∨ x = c₁) → (x = a₂ ∨ x = b₂ ∨ x = c₂))
    (h21 : ∀ x, (x = a₂ ∨ x = b₂ ∨ x = c₂) → (x = a₁ ∨ x = b₁ ∨ x = c₁)) :
    (p.merge a₁ b₁).merge b₁ c₁ = (p.merge a₂ b₂).merge b₂ c₂ := by
  have hle {u₁ v₁ w₁ u₂ v₂ w₂ : Fin k}
      (h : ∀ x, (x = u₁ ∨ x = v₁ ∨ x = w₁) → (x = u₂ ∨ x = v₂ ∨ x = w₂)) :
      PartLe ((p.merge u₁ v₁).merge v₁ w₁) ((p.merge u₂ v₂).merge v₂ w₂) := by
    have hr {x y} (hx : x = u₂ ∨ x = v₂ ∨ x = w₂) (hy : y = u₂ ∨ y = v₂ ∨ y = w₂) :
        ((p.merge u₂ v₂).merge v₂ w₂).rel x y = true := by
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp
    exact merge_le_of_le_of_rel (merge_le_of_le_of_rel
      (partLe_trans (partLe_merge_right p u₂ v₂) (partLe_merge_right _ v₂ w₂))
      (hr (h u₁ (.inl rfl)) (h v₁ (.inr (.inl rfl)))))
      (hr (h v₁ (.inr (.inl rfl))) (h w₁ (.inr (.inr rfl))))
  exact partLe_antisymm (hle h12) (hle h21)

private theorem contractAll_eq_edgePartitionFrom {k : ℕ} (p : Partition k)
    (Z : List (ThreeStarIdx k α)) :
    ThreeStarIdx.contractAll p Z =
      edgePartitionFrom p (Z.flatMap fun z => [⟨z.a, z.b, ()⟩, ⟨z.b, z.c, ()⟩]) := by
  induction Z generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Helper: `contractAll` commutes with `Partition.merge`. -/
private theorem contractAll_merge {k : ℕ} (p : Partition k) (x y : Fin k)
    (Z : List (ThreeStarIdx k α)) :
    ThreeStarIdx.contractAll (p.merge x y) Z = (ThreeStarIdx.contractAll p Z).merge x y := by
  simp only [contractAll_eq_edgePartitionFrom, edgePartitionFrom_merge]

private theorem partLe_contractAll_self {k : ℕ} (p : Partition k) (Z : List (ThreeStarIdx k α)) :
    PartLe p (ThreeStarIdx.contractAll p Z) :=
  contractAll_eq_edgePartitionFrom p Z ▸ partLe_edgePartitionFrom_self p _

private theorem partLe_contract_contractAll {k : ℕ} (p : Partition k) {z : ThreeStarIdx k α}
    {Z : List (ThreeStarIdx k α)} (hz : z ∈ Z) :
    PartLe (ThreeStarIdx.contract p z) (ThreeStarIdx.contractAll p Z) := by
  rw [contractAll_eq_edgePartitionFrom]
  exact merge_le_of_le_of_rel (merge_le_of_le_of_rel (partLe_edgePartitionFrom_self p _)
    (rel_edgePartitionFrom_of_mem p (e := ⟨z.a, z.b, ()⟩) (List.mem_flatMap.mpr ⟨z, hz, by simp⟩)))
    (rel_edgePartitionFrom_of_mem p (e := ⟨z.b, z.c, ()⟩) (List.mem_flatMap.mpr ⟨z, hz, by simp⟩))

/-- **Single-edge exchange lemma**: when merging `(x, y)` drops the MST cost by `Δ`, either
`Δ = 0` or some `z ∈ Z` can be deleted (and optionally replaced by a single 2-star from the MST,
which has `win = 0`) so that the new list `Z₁` still connects `p.merge x y`, uses only 3-stars
from `Z` plus at most one 2-star, and satisfies
`cost(Z₁) + Δ ≤ cost(Z) + win(p, z)`. -/
private theorem single_edge_exchange {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (R : List α) {p : Partition R.length} {Z : List (ThreeStarIdx R.length α)}
    (hZconn : (ThreeStarIdx.contractAll p Z).numComponents = 1) (x y : Fin R.length) :
    ∃ (Z₁ : List (ThreeStarIdx R.length α)),
      (ThreeStarIdx.contractAll (p.merge x y) Z₁).numComponents = 1 ∧
      (∀ z ∈ Z₁, z ∈ Z ∨ z.a = z.b) ∧
      ((Z₁.map (ThreeStarIdx.cost δ R)).sum + (mstCost δ R p - mstCost δ R (p.merge x y)) ≤
        (Z.map (ThreeStarIdx.cost δ R)).sum ∨
      ∃ z ∈ Z,
        (Z₁.map (ThreeStarIdx.cost δ R)).sum + (mstCost δ R p - mstCost δ R (p.merge x y)) ≤
          (Z.map (ThreeStarIdx.cost δ R)).sum + win δ R p z) := by
  classical
  cases hxy : p.rel x y
  · obtain ⟨L₁, f, L₂, hTp, -, -, hQ_xy, hQ1, hΔ, -⟩ := mstCost_merge_split δ R hxy
    let Q := edgePartitionFrom p (L₁ ++ L₂)
    let o (z : ThreeStarIdx R.length α) := if Q.rel z.a z.b then z
      else if Q.rel z.b z.c then ⟨z.b, z.c, z.a, z.center⟩ else ⟨z.a, z.c, z.b, z.center⟩
    have ho (z) : Q.rel (o z).a (o z).b = true ∧
        ∀ q, ThreeStarIdx.contract q z = ThreeStarIdx.contract q (o z) := by
      have h (a) := Partition.rel_merge_eq_true.mp (rel_eq_true_of_numComponents_eq_one hQ1 a x)
      dsimp only [o, ThreeStarIdx.contract]
      split_ifs <;> exact ⟨by grind [h z.a, h z.b, h z.c, Q.trans, Q.symm],
        fun q => contract_eq_of_subset q (fun _ => by tauto) (fun _ => by tauto)⟩
    let q (e : WeightedEdge R.length Unit) := Q.rel e.u e.v
    let E := (Z.map o).flatMap fun z => [WeightedEdge.mk z.a z.b (), ⟨z.b, z.c, ()⟩]
    have hZ_eq : edgePartitionFrom (edgePartitionFrom p (E.filter q)) (E.filter (!q ·)) =
        ThreeStarIdx.contractAll p Z := by
      rw [← edgePartitionFrom_append, Perm.edgePartitionFrom_eq (List.filter_append_perm q E) p,
        ← contractAll_eq_edgePartitionFrom, ThreeStarIdx.contractAll, List.foldl_map]
      exact congrArg (Z.foldl · p) (funext₂ fun q z => ((ho z).2 q).symm)
    obtain ⟨S₁, g, S₂, hS, hS', -, -, hg_not⟩ := kruskalScan_merge_split (E.filter (!q ·))
      ((partLe_edgePartitionFrom_of_forall (partLe_edgePartitionFrom_self p _)
        fun _ h => (List.mem_filter.mp h).2).rel_eq_false hQ_xy)
      (hZ_eq ▸ rel_eq_true_of_numComponents_eq_one hZconn x y)
    have hg := (kruskalScan_sublist _ _).subset (hS ▸ List.mem_append_right S₁ (.head S₂))
    obtain ⟨z, hzZ, rfl⟩ : ∃ z ∈ Z, g = ⟨(o z).b, (o z).c, ()⟩ := by grind
    obtain ⟨ef, hefM, hQ, hef_le, -⟩ := exists_mst_cross_edge_le δ R (u := (o z).b) (v := (o z).c)
      (merge_le_of_le_of_rel (partLe_edgePartitionFrom_self p _) (ho z).1) (by grind)
    obtain rfl : ef = f := by_contra fun hne => by
      have h := (kruskalScan_sublist_of_partLe _ (partLe_merge_right p _ _)).subset hefM
      exact nomatch hQ.symm.trans (rel_edgePartitionFrom_of_mem p (by simpa [hTp, hne] using h))
    let Rp := ThreeStarIdx.contractAll (p.merge x y) (Z.erase z)
    have hR1 : (Rp.merge (o z).a (o z).b).numComponents = 1 := by
      refine numComponents_eq_one_of_forall_rel x.pos fun a b => partLe_edgePartitionFrom_of_forall
        (es := E.filter q ++ (S₁ ++ S₂)) (partLe_trans (partLe_contractAll_self _ _)
          (partLe_merge_right _ _ _)) (fun e he => ?_) a b ?_
      · obtain ⟨z', hz, h⟩ : ∃ w ∈ Z, e = ⟨(o w).a, (o w).b, ()⟩ ∨ e = ⟨(o w).b, (o w).c, ()⟩ := by
          simpa [E] using (List.mem_append.mp he).elim (fun h => (List.mem_filter.mp h).1)
            fun h => (List.mem_filter.mp ((kruskalScan_sublist _ _).subset (hS' ▸ h))).1
        if hzz : z' = z then simp [(hzz ▸ h).resolve_right (by grind)]
        else rcases h with rfl | rfl <;> exact partLe_merge_right _ _ _ _ _
              (((ho z').2 _ ▸ partLe_contract_contractAll _ ((List.mem_erase_of_ne hzz).mpr hz))
                _ _ (by simp [ThreeStarIdx.contract]))
      · rw [edgePartitionFrom_append, edgePartitionFrom_merge, ← hS',
          edgePartitionFrom_kruskalScan, edgePartitionFrom_merge, hZ_eq]
        exact partLe_merge_right _ x y a b (rel_eq_true_of_numComponents_eq_one hZconn a b)
    have h1 := ((List.perm_cons_erase hzZ).map (ThreeStarIdx.cost δ R)).sum_eq
    have hs := (congrArg (mstCost δ R p - mstCost δ R ·) ((ho z).2 p)).trans (save_eq_add _ _ _ _)
    clear ho hZ_eq hS hS' hg hg_not hQ_xy hQ1 hTp
    cases hRuv : Rp.rel (o z).a (o z).b
    · obtain ⟨e, -, heR, he_le, he_wt⟩ := exists_mst_cross_edge_le δ R
        (partLe_trans (partLe_merge_right p x y) (partLe_contractAll_self _ _)) hRuv
      refine ⟨twoStarIdx R e.u e.v :: Z.erase z, ?_, fun _ h => by grind [twoStarIdx],
        .inr ⟨z, hzZ, by grind [cost_twoStarIdx hdiag, win, save, ThreeStarIdx.contract]⟩⟩
      exact (congrArg Partition.numComponents ((contract_twoStarIdx R (p.merge x y) e.u e.v).symm ▸
        contractAll_merge ..)).trans (by grind only [Partition.numComponents_merge_of_not_rel heR,
          Partition.numComponents_merge_of_not_rel hRuv])
    · exact ⟨Z.erase z, by rwa [Partition.merge_of_rel hRuv] at hR1, fun _ h => by grind,
        .inr ⟨z, hzZ, by grind [win, save, ThreeStarIdx.contract]⟩⟩
  · exact ⟨Z, by rwa [Partition.merge_of_rel hxy], fun _ => .inl,
      .inl (by simp [Partition.merge_of_rel hxy])⟩

/-- **Two-step 3-star exchange lemma**: contracting a 3-star `s` maximizing `win p ·` over `Z`
preserves connectivity of a modified 3-restricted solution `Z'` (using stars from `Z` and 2-stars)
while satisfying `cost(Z') + save(p, s) ≤ cost(Z) + 2 · win(p, s)`. -/
private theorem threeStar_exchange {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (R : List α) {p : Partition R.length} {Z : List (ThreeStarIdx R.length α)}
    (hZconn : (ThreeStarIdx.contractAll p Z).numComponents = 1)
    (s : ThreeStarIdx R.length α)
    (hbest : ∀ z ∈ Z, win δ R p z ≤ win δ R p s) :
    ∃ (Z' : List (ThreeStarIdx R.length α)),
      (ThreeStarIdx.contractAll (ThreeStarIdx.contract p s) Z').numComponents = 1 ∧
      (∀ z ∈ Z', z ∈ Z ∨ z.a = z.b) ∧
      (Z'.map (ThreeStarIdx.cost δ R)).sum + save δ R p s ≤
        (Z.map (ThreeStarIdx.cost δ R)).sum + 2 * win δ R p s := by
  obtain ⟨Z₁, hZ1_conn, hZ1_mem, hZ1_cost⟩ := single_edge_exchange hdiag R hZconn s.a s.b
  obtain ⟨Z₂, hZ2_conn, hZ2_mem, hZ2_cost⟩ := single_edge_exchange hdiag R hZ1_conn s.b s.c
  have h1 := hZ1_cost.elim (fun h => h.trans (Nat.le_add_right _ _))
    fun ⟨z, hz, h⟩ => h.trans (Nat.add_le_add_left (hbest z hz) _)
  have h2 := hZ2_cost.elim (fun h => h.trans (Nat.le_add_right _ _)) fun ⟨z, hz, h⟩ =>
    h.trans (Nat.add_le_add_left ((hZ1_mem z hz).elim
      (fun hzZ => (Nat.sub_le_sub_right
        (save_le_of_partLe δ R (partLe_merge_right p s.a s.b) z) _).trans (hbest z hzZ))
      fun hdup => (win_eq_zero_of_dup hsymm htri R (p.merge s.a s.b)
        (.inl hdup)).trans_le (Nat.zero_le _)) _)
  refine ⟨Z₂, hZ2_conn, fun z hz => (hZ2_mem z hz).elim (hZ1_mem z) .inr, ?_⟩
  rw [save_eq_add, ThreeStarIdx.contract]
  omega

end ContractionTheory

/-! ### Part 3: Zelikovsky's greedy `11/6`-approximation algorithm -/

section GreedyAlgorithm

variable {α : Type*}

/-- Candidate indexed 3-stars with strictly ordered terminal indices `a < b < c` and center in `V`.
Degenerate 3-stars always have `win = 0` (`win_eq_zero_of_dup`), and `win` is symmetric in
`(a, b, c)`, so this list captures the global maximum of `win` over all 3-stars with center in `V`.
-/
@[expose] def candidateThreeStars (V : List α) (k : ℕ) : List (ThreeStarIdx k α) :=
  (List.finRange k).flatMap fun a =>
    ((List.finRange k).filter fun b => a.val < b.val).flatMap fun b =>
      ((List.finRange k).filter fun c => b.val < c.val).flatMap fun c =>
        V.map fun v => ⟨a, b, c, v⟩

/-- Step function for selecting a 3-star with maximum strictly positive `win`. -/
@[expose] def pickBestThreeStar (δ : α → α → ℕ) (R : List α) (p : Partition R.length)
    (best : Option (ThreeStarIdx R.length α)) (s : ThreeStarIdx R.length α) :
    Option (ThreeStarIdx R.length α) :=
  let w := win δ R p s
  if 0 < w then
    match best with
    | none => some s
    | some b => if win δ R p b < w then some s else some b
  else best

/-- Pick a candidate 3-star with center in `V` maximizing `win δ R p s`, or `none` if none has
strictly positive `win`. -/
@[expose] def bestThreeStar (δ : α → α → ℕ) (V R : List α) (p : Partition R.length) :
    Option (ThreeStarIdx R.length α) :=
  (candidateThreeStars V R.length).foldl (pickBestThreeStar δ R p) none

/-- Greedy contraction loop for Zelikovsky's algorithm, bounded by `fuel` iterations. -/
@[expose] def zelikovskyLoop (δ : α → α → ℕ) (V R : List α) :
    ℕ → Partition R.length → List (ThreeStarIdx R.length α) →
    Partition R.length × List (ThreeStarIdx R.length α)
  | 0, p, acc => (p, acc)
  | fuel + 1, p, acc =>
    match bestThreeStar δ V R p with
    | none => (p, acc)
    | some s => zelikovskyLoop δ V R fuel (ThreeStarIdx.contract p s) (s :: acc)

/-- **Zelikovsky's `11/6`-approximation algorithm** ([Zelikovsky1993]) for metric Steiner tree:
repeatedly contracts a 3-star (with center in `V`) maximizing `win` while `win > 0`, and finishes
with the residual Kruskal MST on the remaining contracted terminal components. -/
@[expose] def zelikovskySteiner (δ : α → α → ℕ) (V R : List α) : List (α × α) :=
  let res := zelikovskyLoop δ V R R.length (Partition.discrete R.length) []
  let mstRem := kruskalScan res.1 (sortedTerminalEdges δ R)
  res.2.flatMap (ThreeStarIdx.edges R) ++ mstRem.map fun e => (R[e.u], R[e.v])

private theorem exists_candidate_win_eq {δ : α → α → ℕ} (hsymm : ∀ x y, δ x y = δ y x)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) (V R : List α) (p : Partition R.length)
    {z : ThreeStarIdx R.length α} (hzV : z.center ∈ V) (hpos : 0 < win δ R p z) :
    ∃ s ∈ candidateThreeStars V R.length, win δ R p s = win δ R p z := by
  have hne {u v : Fin R.length} (h : u = v → z.a = z.b ∨ z.b = z.c ∨ z.a = z.c) : u.val ≠ v.val :=
    fun huv => absurd (win_eq_zero_of_dup hsymm htri R p (h (Fin.ext huv))) hpos.ne'
  have hmk (i j l : Fin R.length) (hij : i.val < j.val) (hjl : j.val < l.val)
      (hiff : ∀ x, (x = i ∨ x = j ∨ x = l) ↔ (x = z.a ∨ x = z.b ∨ x = z.c))
      (hcost : δ z.center R[i] + δ z.center R[j] + δ z.center R[l] =
        δ z.center R[z.a] + δ z.center R[z.b] + δ z.center R[z.c]) :
      ∃ s ∈ candidateThreeStars V R.length, win δ R p s = win δ R p z :=
    ⟨⟨i, j, l, z.center⟩, by
      simp only [candidateThreeStars, List.mem_flatMap, List.mem_filter, List.mem_map,
        List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨i, j, hij, l, hjl, z.center, hzV, rfl⟩, by
      simp only [win, save, ThreeStarIdx.contract, ThreeStarIdx.cost,
        contract_eq_of_subset p (fun x => (hiff x).mp) (fun x => (hiff x).mpr), hcost]⟩
  rcases Nat.lt_or_gt_of_ne (hne .inl) with h1 | h1 <;>
    rcases Nat.lt_or_gt_of_ne (hne (.inr ∘ .inl)) with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne (hne (.inr ∘ .inr)) with h3 | h3
  · exact hmk z.a z.b z.c h1 h2 (fun _ => .rfl) rfl
  · omega
  · exact hmk z.a z.c z.b h3 h2 (fun _ => by tauto) (by ac_rfl)
  · exact hmk z.c z.a z.b h3 h1 (fun _ => by tauto) (by ac_rfl)
  · exact hmk z.b z.a z.c h1 h3 (fun _ => by tauto) (by ac_rfl)
  · exact hmk z.b z.c z.a h2 h3 (fun _ => by tauto) (by ac_rfl)
  · omega
  · exact hmk z.c z.b z.a h2 h1 (fun _ => by tauto) (by ac_rfl)

private theorem foldl_pickBestThreeStar_spec (δ : α → α → ℕ) (R : List α) (p : Partition R.length)
    (L : List (ThreeStarIdx R.length α)) :
    match L.foldl (pickBestThreeStar δ R p) none with
    | none => ∀ s ∈ L, win δ R p s = 0
    | some s => s ∈ L ∧ 0 < win δ R p s ∧ ∀ s' ∈ L, win δ R p s' ≤ win δ R p s := by
  let Inv (seen : List (ThreeStarIdx R.length α)) : Option (ThreeStarIdx R.length α) → Prop
    | none => ∀ x ∈ seen, win δ R p x = 0
    | some s => s ∈ seen ∧ 0 < win δ R p s ∧ ∀ x ∈ seen, win δ R p x ≤ win δ R p s
  have hstep (rem : List (ThreeStarIdx R.length α)) : ∀ seen acc,
      Inv seen acc → Inv (seen ++ rem) (rem.foldl (pickBestThreeStar δ R p) acc) := by
    induction rem with
    | nil => exact fun _ _ h => by simpa using h
    | cons a rem ih =>
      refine fun seen acc h => by
        simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using
          ih (seen ++ [a]) _ (by
            cases acc <;> simp only [pickBestThreeStar, Inv] at h ⊢ <;> split_ifs <;> grind)
  simpa [Inv] using hstep L [] none nofun

private theorem bestThreeStar_none_win_eq_zero {δ : α → α → ℕ}
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    {V R : List α} {p : Partition R.length} (h : bestThreeStar δ V R p = none)
    {z : ThreeStarIdx R.length α} (hz : z.center ∈ V ∨ z.a = z.b) :
    win δ R p z = 0 :=
  hz.elim (fun hzV => by_contra fun hne => by
    obtain ⟨s, hs, hsw⟩ := exists_candidate_win_eq hsymm htri V R p hzV (Nat.pos_of_ne_zero hne)
    have hspec := foldl_pickBestThreeStar_spec δ R p (candidateThreeStars V R.length)
    rw [show (candidateThreeStars V R.length).foldl (pickBestThreeStar δ R p) none = none
      from h] at hspec
    exact hne (hsw ▸ hspec s hs))
    (fun hdup => win_eq_zero_of_dup hsymm htri R p (.inl hdup))

private theorem bestThreeStar_some_spec {δ : α → α → ℕ}
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    {V R : List α} {p : Partition R.length} {s : ThreeStarIdx R.length α}
    (h : bestThreeStar δ V R p = some s) :
    0 < win δ R p s ∧
    ∀ z : ThreeStarIdx R.length α, (z.center ∈ V ∨ z.a = z.b) → win δ R p z ≤ win δ R p s := by
  have hspec := foldl_pickBestThreeStar_spec δ R p (candidateThreeStars V R.length)
  rw [show (candidateThreeStars V R.length).foldl (pickBestThreeStar δ R p) none = some s
    from h] at hspec
  refine ⟨hspec.2.1, fun z hz => hz.elim (fun hzV => ?_)
    fun hdup => (win_eq_zero_of_dup hsymm htri R p (.inl hdup)).symm ▸ Nat.zero_le _⟩
  by_cases hpos : 0 < win δ R p z
  · obtain ⟨s', hs', hsw⟩ := exists_candidate_win_eq hsymm htri V R p hzV hpos
    exact hsw ▸ hspec.2.2 s' hs'
  · omega

/-- Exact cost decomposition of `zelikovskySteiner`. -/
theorem edgeCost_zelikovskySteiner (δ : α → α → ℕ) (V R : List α) :
    let res := zelikovskyLoop δ V R R.length (Partition.discrete R.length) []
    edgeCost δ (zelikovskySteiner δ V R) =
      (res.2.map (ThreeStarIdx.cost δ R)).sum + mstCost δ R res.1 := by
  dsimp only [zelikovskySteiner]
  set res := zelikovskyLoop δ V R R.length (Partition.discrete R.length) []
  simp only [edgeCost, List.map_append, List.sum_append, mstCost, totalWeight, List.flatMap_def,
    List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def, ThreeStarIdx.edges,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  refine congrArg₂ (fun a b => a.sum + b.sum)
    (List.map_congr_left fun _ _ => (Nat.add_assoc _ _ _).symm)
    (List.map_congr_left fun e he =>
      (mem_completeEdges.mp ((sortEdges_perm _).mem_iff.mp
        ((kruskalScan_sublist res.1 (sortedTerminalEdges δ R)).subset he))).symm)

/-- **Connectivity of Zelikovsky's algorithm**: `zelikovskySteiner δ V R` connects all terminals
in `R`. -/
theorem connects_zelikovskySteiner (δ : α → α → ℕ) (V R : List α) :
    Connects (zelikovskySteiner δ V R) R := by
  have hloop (fuel : ℕ) : ∀ acc : List (ThreeStarIdx R.length α),
      let res := zelikovskyLoop δ V R fuel
        (ThreeStarIdx.contractAll (Partition.discrete R.length) acc.reverse) acc
      res.1 = ThreeStarIdx.contractAll (Partition.discrete R.length) res.2.reverse := by
    induction fuel with
    | zero => exact fun _ => rfl
    | succ fuel ih =>
      refine fun acc => ?_
      dsimp only [zelikovskyLoop]
      cases bestThreeStar δ V R _ with
      | none => rfl
      | some s =>
        simpa [ThreeStarIdx.contractAll, List.reverse_cons, List.foldl_append] using ih (s :: acc)
  set res := zelikovskyLoop δ V R R.length (Partition.discrete R.length) []
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hlift {r : Fin R.length → Fin R.length → Prop} {u v : Fin R.length}
      (hr : Relation.EqvGen r u v)
      (hm : ∀ x y, r x y →
        Relation.EqvGen (fun p q => (p, q) ∈ zelikovskySteiner δ V R) R[x] R[y]) :
      Relation.EqvGen (fun p q => (p, q) ∈ zelikovskySteiner δ V R) R[u] R[v] :=
    ((Relation.EqvGen.equivalence _).comap
      (fun k : Fin R.length => R[k])).eqvGen_iff.mp (hr.mono hm)
  refine hlift ((rel_edgePartitionFrom_iff_eqvGen res.1 _ ⟨i, hi⟩ ⟨j, hj⟩).mp
    (edgePartitionFrom_kruskalScan res.1 _ ▸
      rel_edgePartitionFrom_sortedTerminalEdges δ R res.1 ⟨i, hi⟩ ⟨j, hj⟩)) fun x y h => ?_
  rcases h with hxy | ⟨e, he, rfl, rfl⟩
  · have hres1 : res.1 = ThreeStarIdx.contractAll (Partition.discrete R.length) res.2.reverse :=
      hloop R.length []
    rw [hres1, contractAll_eq_edgePartitionFrom] at hxy
    refine hlift ((rel_edgePartition_iff_eqvGen _ x y).mp hxy) fun u v ⟨e, he, hu, hv⟩ => ?_
    subst hu hv
    simp only [List.mem_flatMap, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨s, hs, rfl | rfl⟩ <;>
      exact .trans _ s.center _
        (.symm _ _ (.rel _ _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨s, hs, by simp [ThreeStarIdx.edges]⟩))))
        (.rel _ _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨s, hs, by simp [ThreeStarIdx.edges]⟩)))
  · exact .rel _ _ (List.mem_append_right _ (List.mem_map_of_mem he))

private theorem mstCost_le_sum_cost_of_save_le (δ : α → α → ℕ) (R : List α) :
    ∀ (Z : List (ThreeStarIdx R.length α)) (p : Partition R.length),
      (ThreeStarIdx.contractAll p Z).numComponents = 1 →
      (∀ z ∈ Z, save δ R p z ≤ z.cost δ R) →
      mstCost δ R p ≤ (Z.map (ThreeStarIdx.cost δ R)).sum
  | [], p, hconn, _ => by
    rw [mstCost, kruskalScan_eq_nil_of_numComponents_eq_one (p := p) hconn, totalWeight_nil]
    exact Nat.zero_le _
  | z :: Z, p, hconn, hsave => by
    have hih := mstCost_le_sum_cost_of_save_le δ R Z (ThreeStarIdx.contract p z) hconn
      fun z' hz' => (save_le_of_partLe δ R
        (partLe_trans (partLe_merge_right p z.a z.b) (partLe_merge_right _ z.b z.c)) z').trans
        (hsave z' (List.mem_cons_of_mem _ hz'))
    have hz := hsave z List.mem_cons_self
    simp only [save, List.map_cons, List.sum_cons] at hz ⊢
    omega

private theorem numComponents_contract_lt_of_save_pos {δ : α → α → ℕ} {R : List α}
    {p : Partition R.length} {s : ThreeStarIdx R.length α} (h : 0 < save δ R p s) :
    (ThreeStarIdx.contract p s).numComponents < p.numComponents := by
  have hpos := Partition.numComponents_pos s.a.pos p
  dsimp only [save, ThreeStarIdx.contract] at h ⊢
  cases hab : p.rel s.a s.b <;> cases hbc : (p.merge s.a s.b).rel s.b s.c
  · have := Partition.numComponents_merge_of_not_rel hab
    have := Partition.numComponents_merge_of_not_rel hbc
    omega
  · have := Partition.numComponents_merge_of_not_rel hab
    rw [Partition.merge_of_rel hbc]
    omega
  · have := Partition.numComponents_merge_of_not_rel hbc
    rw [Partition.merge_of_rel hab] at this ⊢
    omega
  · rw [Partition.merge_of_rel hbc, Partition.merge_of_rel hab] at h
    omega

private theorem two_mul_zelikovskyLoop_le {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (V R : List α) (hR : 0 < R.length) :
    ∀ (fuel : ℕ) (p : Partition R.length) (acc : List (ThreeStarIdx R.length α))
      (Z : List (ThreeStarIdx R.length α)),
      p.numComponents ≤ fuel + 1 →
      (ThreeStarIdx.contractAll p Z).numComponents = 1 →
      (∀ z ∈ Z, z.center ∈ V ∨ z.a = z.b) →
      let res := zelikovskyLoop δ V R fuel p acc
      2 * ((res.2.map (ThreeStarIdx.cost δ R)).sum + mstCost δ R res.1) ≤
        2 * (acc.map (ThreeStarIdx.cost δ R)).sum + mstCost δ R p +
        (Z.map (ThreeStarIdx.cost δ R)).sum
  | 0, p, acc, Z, hfuel, _, _ => by
    have := Partition.numComponents_pos hR p
    have hm0 : mstCost δ R p = 0 := by
      simp [mstCost, kruskalScan_eq_nil_of_numComponents_eq_one (by omega : p.numComponents = 1)]
    simp only [zelikovskyLoop, hm0]
    omega
  | fuel + 1, p, acc, Z, hfuel, hZconn, hZV => by
    dsimp only [zelikovskyLoop]
    cases hbest : bestThreeStar δ V R p with
    | none =>
      have hmle := mstCost_le_sum_cost_of_save_le δ R Z p hZconn fun z hz =>
        Nat.sub_eq_zero_iff_le.mp (bestThreeStar_none_win_eq_zero hsymm htri hbest (hZV z hz))
      dsimp only
      omega
    | some s =>
      obtain ⟨hs_pos, hmax⟩ := bestThreeStar_some_spec hsymm htri hbest
      obtain ⟨Z', hZ'_conn, hZ'_mem, hZ'_cost⟩ :=
        threeStar_exchange hdiag hsymm htri R hZconn s (fun z hz => hmax z (hZV z hz))
      have hnc_lt :=
        numComponents_contract_lt_of_save_pos (Nat.lt_of_lt_of_le hs_pos (Nat.sub_le _ _))
      have hih := two_mul_zelikovskyLoop_le hdiag hsymm htri V R hR fuel
        (ThreeStarIdx.contract p s) (s :: acc) Z' (by omega) hZ'_conn
        (fun z hz => (hZ'_mem z hz).elim (hZV z) .inr)
      have hm_le := mstCost_le_of_partLe δ R
        (partLe_trans (partLe_merge_right p s.a s.b) (partLe_merge_right _ s.b s.c))
      simp only [List.map_cons, List.sum_cons] at hih
      simp only [win, save] at hs_pos hZ'_cost
      dsimp only
      omega

/-- **Zelikovsky's greedy potential bound**: for every 3-restricted Steiner tree `Z` connecting `R`
whose centers lie in `V`,
`2 · cost(zelikovskySteiner δ V R) ≤ cost(steinerMST δ R) + threeRestrictedCost δ Z`. -/
theorem two_mul_edgeCost_zelikovskySteiner_le {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    {V R : List α} {Z : List (ThreeStar α)} (hZ : IsThreeRestricted R Z)
    (hZV : ∀ s ∈ Z, s.center ∈ V) :
    2 * edgeCost δ (zelikovskySteiner δ V R) ≤
      edgeCost δ (steinerMST δ R) + threeRestrictedCost δ Z := by
  classical
  rw [edgeCost_zelikovskySteiner]
  rcases Nat.eq_zero_or_pos R.length with hR0 | hRpos
  · obtain rfl : R = [] := List.eq_nil_of_length_eq_zero hR0
    have hnil : sortedTerminalEdges δ [] = [] := List.perm_nil.mp (sortEdges_perm _)
    simp [zelikovskyLoop, mstCost, hnil]
  · have : Nonempty (Fin R.length) := ⟨⟨0, hRpos⟩⟩
    let index := Function.invFun R.get
    have hget {x : α} (hx : x ∈ R) : R[index x] = x := Function.invFun_eq (List.mem_iff_get.mp hx)
    let Z_all := ((List.finRange R.length).map fun j => twoStarIdx R j (index R[j])) ++
      Z.map fun s => ⟨index s.a, index s.b, index s.c, s.center⟩
    have hZall_cost : (Z_all.map (ThreeStarIdx.cost δ R)).sum = threeRestrictedCost δ Z := by
      rw [show Z_all = _ from rfl, List.map_append, List.sum_append,
        List.sum_eq_zero (fun c hc => by
          obtain ⟨_, ⟨j, rfl⟩, rfl⟩ : ∃ s, (∃ j : Fin R.length, twoStarIdx R j (index R[j]) = s) ∧
              s.cost δ R = c := by simpa using hc
          rw [cost_twoStarIdx hdiag, hget (x := R[j]) (List.getElem_mem _), hdiag]),
        Nat.zero_add, threeRestrictedCost, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun s hs => by
        obtain ⟨ha, hb, hc⟩ := hZ.1 s hs
        simp only [Function.comp_apply, ThreeStarIdx.cost, ThreeStar.cost,
          hget ha, hget hb, hget hc])
    have hZall_V : ∀ z ∈ Z_all, z.center ∈ V ∨ z.a = z.b := fun z hz => (List.mem_append.mp hz).elim
      (fun hd => (List.mem_map.mp hd).elim fun _ h => .inr (h.2 ▸ rfl))
      (fun hi => (List.mem_map.mp hi).elim fun s h => .inl (h.2 ▸ hZV s h.1))
    have hZall_conn :
        (ThreeStarIdx.contractAll (Partition.discrete R.length) Z_all).numComponents = 1 := by
      let P := ThreeStarIdx.contractAll (Partition.discrete R.length) Z_all
      have hrel {z} (hz : z ∈ Z_all) : P.rel z.a z.b = true ∧ P.rel z.b z.c = true :=
        ⟨partLe_contract_contractAll _ hz _ _ (by simp [ThreeStarIdx.contract]),
         partLe_contract_contractAll _ hz _ _ (by simp [ThreeStarIdx.contract])⟩
      have hdup (j : Fin R.length) : P.rel j (index R[j]) = true :=
        (hrel (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange j)))).2
      refine numComponents_eq_one_of_forall_rel hRpos fun i j =>
        P.trans (hdup i) (P.trans ?_ (P.symm (hdup j)))
      refine (P.toSetoid.iseqv.comap index).eqvGen_iff.mp <|
        (hZ.2 R[i] (List.getElem_mem _) R[j] (List.getElem_mem _)).mono fun u v huv => ?_
      obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp huv
      have hr := hrel (List.mem_append_right _ (List.mem_map_of_mem
        (f := fun s : ThreeStar α =>
          ThreeStarIdx.mk (index s.a) (index s.b) (index s.c) s.center) hs))
      simp only [ThreeStar.terminalEdges, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hr.1, hr.2]
    simpa only [List.map_nil, List.sum_nil, Nat.mul_zero, Nat.zero_add, hZall_cost,
      show mstCost δ R (Partition.discrete R.length) = edgeCost δ (steinerMST δ R) by
        rw [edgeCost_steinerMST, mstCost, sortedTerminalEdges, kruskalEdges]] using
      two_mul_zelikovskyLoop_le hdiag hsymm htri V R hRpos R.length
        (Partition.discrete R.length) [] Z_all (by simp) hZall_conn hZall_V

/-- **Zelikovsky's `11/6`-approximation theorem** ([Zelikovsky1993]): for any metric `δ` and any
Steiner tree `T` connecting `R` whose vertices and `R` lie in the candidate set `V`,
`6 · cost(zelikovskySteiner δ V R) ≤ 11 · cost(T)`. -/
theorem six_mul_edgeCost_zelikovskySteiner_le {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    {V R : List α} {T : List (α × α)} (hT : Connects T R)
    (hRV : ∀ r ∈ R, r ∈ V) (hTV : ∀ e ∈ T, e.1 ∈ V ∧ e.2 ∈ V) :
    6 * edgeCost δ (zelikovskySteiner δ V R) ≤ 11 * edgeCost δ T := by
  obtain ⟨Z, hZ, hZc, hZcost⟩ := exists_threeRestricted_cost_le hdiag hsymm htri hT
  have hZV : ∀ s ∈ Z, s.center ∈ V := fun s hs =>
    (hZc s hs).elim (hRV _) fun ⟨e, heT, h⟩ => h.elim (· ▸ (hTV e heT).1) (· ▸ (hTV e heT).2)
  have h2 := two_mul_edgeCost_zelikovskySteiner_le hdiag hsymm htri hZ hZV
  have hmst := edgeCost_steinerMST_le_two_mul_of_diag hdiag hsymm htri hT
  omega

/-- **Zelikovsky's `11/6`-approximation against `steinerOpt`** ([Zelikovsky1993]): when `V`
enumerates the vertex space (`∀ x, x ∈ V`),
`6 · cost(zelikovskySteiner δ V R) ≤ 11 · steinerOpt δ R`. -/
theorem six_mul_edgeCost_zelikovskySteiner_le_steinerOpt {δ : α → α → ℕ}
    (hdiag : ∀ x, δ x x = 0) (hsymm : ∀ x y, δ x y = δ y x)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) {V : List α} (hV : ∀ x : α, x ∈ V) (R : List α) :
    6 * edgeCost δ (zelikovskySteiner δ V R) ≤ 11 * steinerOpt δ R := by
  obtain ⟨T, hT, hTopt⟩ := exists_connects_edgeCost_eq_steinerOpt δ R
  exact hTopt ▸ six_mul_edgeCost_zelikovskySteiner_le hdiag hsymm htri hT
    (fun r _ => hV r) (fun e _ => ⟨hV e.1, hV e.2⟩)

end GreedyAlgorithm

end Cslib.Algorithms.Lean.SteinerTree
