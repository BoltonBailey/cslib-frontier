/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.SteinerTree.Metric
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
  induction Z with
  | nil => rfl
  | cons s Z ih =>
    simp only [threeRestrictedEdges, List.flatMap_cons, edgeCost, List.map_append, List.sum_append,
      ThreeStar.edges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      threeRestrictedCost, ThreeStar.cost] at ih ⊢
    omega

/-- `Z` is a valid **3-restricted Steiner tree** for `R`: every star's terminals lie in `R` and
the stars connect `R` through shared terminals (full components intersecting only at terminals). -/
@[expose] def IsThreeRestricted {α : Type*} (R : List α) (Z : List (ThreeStar α)) : Prop :=
  (∀ s ∈ Z, s.a ∈ R ∧ s.b ∈ R ∧ s.c ∈ R) ∧ Connects (Z.flatMap ThreeStar.terminalEdges) R

/-- Every valid 3-restricted Steiner tree connects `R` via its underlying Steiner edges. -/
theorem IsThreeRestricted.connects {α : Type*} {R : List α} {Z : List (ThreeStar α)}
    (hZ : IsThreeRestricted R Z) : Connects (threeRestrictedEdges Z) R := by
  intro u hu v hv
  refine (hZ.2 u hu v hv).rec
    (motive := fun x y _ => Relation.EqvGen (fun a b => (a, b) ∈ threeRestrictedEdges Z) x y)
    (fun x y hxy => ?_) (fun _ => .refl _) (fun _ _ _ ih => .symm _ _ ih)
    (fun _ _ _ _ _ ih1 ih2 => .trans _ _ _ ih1 ih2)
  obtain ⟨s, hsZ, hse⟩ := List.mem_flatMap.mp hxy
  have ha : Relation.EqvGen (fun a b => (a, b) ∈ threeRestrictedEdges Z) s.center s.a :=
    .rel _ _ (List.mem_flatMap.mpr ⟨s, hsZ, by simp [ThreeStar.edges]⟩)
  have hb : Relation.EqvGen (fun a b => (a, b) ∈ threeRestrictedEdges Z) s.center s.b :=
    .rel _ _ (List.mem_flatMap.mpr ⟨s, hsZ, by simp [ThreeStar.edges]⟩)
  have hc : Relation.EqvGen (fun a b => (a, b) ∈ threeRestrictedEdges Z) s.center s.c :=
    .rel _ _ (List.mem_flatMap.mpr ⟨s, hsZ, by simp [ThreeStar.edges]⟩)
  simp only [ThreeStar.terminalEdges, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hse
  rcases hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .trans _ _ _ (.symm _ _ ha) hb
  · exact .trans _ _ _ (.symm _ _ hb) hc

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

private theorem BinTree.root_mem_verts : ∀ B : BinTree α, B.root ∈ B.verts
  | .leaf _ => List.mem_cons_self
  | .node _ _ _ => List.mem_cons_self

private theorem BinTree.leaves_subset_verts : ∀ {B : BinTree α} {x : α}, x ∈ B.leaves → x ∈ B.verts
  | .leaf _, _, h => h
  | .node _ l r, _, h => by
    rcases List.mem_append.mp h with hl | hr
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (l.leaves_subset_verts hl))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (r.leaves_subset_verts hr))

/-- Expected root-to-leaf path length under uniform left/right choices at every internal node. -/
private def BinTree.expectedDepth (δ : α → α → ℕ) : BinTree α → ℚ
  | .leaf _ => 0
  | .node x l r => ((δ x l.root + δ x r.root : ℚ) + l.expectedDepth δ + r.expectedDepth δ) / 2

private theorem BinTree.expectedDepth_nonneg (δ : α → α → ℕ) :
    ∀ B : BinTree α, 0 ≤ B.expectedDepth δ
  | .leaf _ => le_rfl
  | .node x l r => by
    have hl := l.expectedDepth_nonneg δ
    have hr := r.expectedDepth_nonneg δ
    have h1 : (0 : ℚ) ≤ (δ x l.root : ℚ) := Nat.cast_nonneg _
    have h2 : (0 : ℚ) ≤ (δ x r.root : ℚ) := Nat.cast_nonneg _
    simp only [BinTree.expectedDepth]
    linarith

/-- Every binary tree has a leaf whose distance from the root is at most `expectedDepth`. -/
private theorem BinTree.exists_leaf_dist_le {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) :
    ∀ B : BinTree α, ∃ u ∈ B.leaves, (δ B.root u : ℚ) ≤ B.expectedDepth δ
  | .leaf x => ⟨x, List.mem_cons_self, by simp [BinTree.root, BinTree.expectedDepth, hdiag x]⟩
  | .node x l r => by
    obtain ⟨ul, hul, hdl⟩ := l.exists_leaf_dist_le hdiag htri
    obtain ⟨ur, hur, hdr⟩ := r.exists_leaf_dist_le hdiag htri
    have htl : (δ x ul : ℚ) ≤ (δ x l.root : ℚ) + (δ l.root ul : ℚ) := by
      exact_mod_cast htri x l.root ul
    have htr : (δ x ur : ℚ) ≤ (δ x r.root : ℚ) + (δ r.root ur : ℚ) := by
      exact_mod_cast htri x r.root ur
    by_cases hcmp : (δ x ul : ℚ) ≤ (δ x ur : ℚ)
    · refine ⟨ul, List.mem_append_left _ hul, ?_⟩
      change (δ x ul : ℚ) ≤
        ((δ x l.root + δ x r.root : ℚ) + l.expectedDepth δ + r.expectedDepth δ) / 2
      linarith
    · refine ⟨ur, List.mem_append_right _ hur, ?_⟩
      change (δ x ur : ℚ) ≤
        ((δ x l.root + δ x r.root : ℚ) + l.expectedDepth δ + r.expectedDepth δ) / 2
      linarith

/-- Helper: minimum cost of a 3-restricted tree for `B.leaves` using centers only in `B.verts`. -/
private noncomputable def binOpt3 (δ : α → α → ℕ) (B : BinTree α) : ℕ :=
  sInf {c | ∃ Z : List (ThreeStar α),
    (∀ s ∈ Z, s.a ∈ B.leaves ∧ s.b ∈ B.leaves ∧ s.c ∈ B.leaves ∧ s.center ∈ B.verts) ∧
    Connects (Z.flatMap ThreeStar.terminalEdges) B.leaves ∧
    threeRestrictedCost δ Z = c}

private theorem binOpt3_le {δ : α → α → ℕ} {B : BinTree α} {Z : List (ThreeStar α)}
    (hmem : ∀ s ∈ Z, s.a ∈ B.leaves ∧ s.b ∈ B.leaves ∧ s.c ∈ B.leaves ∧ s.center ∈ B.verts)
    (hconn : Connects (Z.flatMap ThreeStar.terminalEdges) B.leaves) :
    binOpt3 δ B ≤ threeRestrictedCost δ Z :=
  Nat.sInf_le ⟨Z, hmem, hconn, rfl⟩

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
    {Zl Zr : List (ThreeStar α)}
    (hul : ul ∈ l.leaves) (hur : ur ∈ r.leaves)
    (hZl_m : ∀ s ∈ Zl, s.a ∈ l.leaves ∧ s.b ∈ l.leaves ∧ s.c ∈ l.leaves ∧ s.center ∈ l.verts)
    (hZr_m : ∀ s ∈ Zr, s.a ∈ r.leaves ∧ s.b ∈ r.leaves ∧ s.c ∈ r.leaves ∧ s.center ∈ r.verts)
    (hZl_c : Connects (Zl.flatMap ThreeStar.terminalEdges) l.leaves)
    (hZr_c : Connects (Zr.flatMap ThreeStar.terminalEdges) r.leaves) :
    let Z := (⟨ul, ul, ur, ul⟩ : ThreeStar α) :: (Zl ++ Zr)
    (∀ s ∈ Z, s.a ∈ (BinTree.node x l r).leaves ∧ s.b ∈ (BinTree.node x l r).leaves ∧
      s.c ∈ (BinTree.node x l r).leaves ∧ s.center ∈ (BinTree.node x l r).verts) ∧
    Connects (Z.flatMap ThreeStar.terminalEdges) (BinTree.node x l r).leaves := by
  let s0 : ThreeStar α := ⟨ul, ul, ur, ul⟩
  let Z := s0 :: (Zl ++ Zr)
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact ⟨List.mem_append_left _ hul, List.mem_append_left _ hul,
        List.mem_append_right _ hur,
        List.mem_cons_of_mem _ (List.mem_append_left _ (l.leaves_subset_verts hul))⟩
    · rcases List.mem_append.mp hs' with h | h
      · obtain ⟨ha, hb, hc, hv⟩ := hZl_m s h
        exact ⟨List.mem_append_left _ ha, List.mem_append_left _ hb,
          List.mem_append_left _ hc, List.mem_cons_of_mem _ (List.mem_append_left _ hv)⟩
      · obtain ⟨ha, hb, hc, hv⟩ := hZr_m s h
        exact ⟨List.mem_append_right _ ha, List.mem_append_right _ hb,
          List.mem_append_right _ hc, List.mem_cons_of_mem _ (List.mem_append_right _ hv)⟩
  · have hsub_l : Zl ⊆ Z := fun s hs => List.mem_cons_of_mem _ (List.mem_append_left _ hs)
    have hsub_r : Zr ⊆ Z := fun s hs => List.mem_cons_of_mem _ (List.mem_append_right _ hs)
    have hulr : Relation.EqvGen (fun a b => (a, b) ∈ Z.flatMap ThreeStar.terminalEdges) ul ur :=
      .rel _ _ (by simp [Z, s0, ThreeStar.terminalEdges])
    intro a ha b hb
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · exact eqvGen_terminalEdges_mono hsub_l (hZl_c a ha b hb)
    · exact .trans _ _ _ (eqvGen_terminalEdges_mono hsub_l (hZl_c a ha ul hul))
        (.trans _ _ _ hulr (eqvGen_terminalEdges_mono hsub_r (hZr_c ur hur b hb)))
    · exact .trans _ _ _ (eqvGen_terminalEdges_mono hsub_r (hZr_c a ha ur hur))
        (.trans _ _ _ (.symm _ _ hulr) (eqvGen_terminalEdges_mono hsub_l (hZl_c ul hul b hb)))
    · exact eqvGen_terminalEdges_mono hsub_r (hZr_c a ha b hb)

private theorem exists_binOpt3 {δ : α → α → ℕ} (B : BinTree α) :
    ∃ Z : List (ThreeStar α),
      (∀ s ∈ Z, s.a ∈ B.leaves ∧ s.b ∈ B.leaves ∧ s.c ∈ B.leaves ∧ s.center ∈ B.verts) ∧
      Connects (Z.flatMap ThreeStar.terminalEdges) B.leaves ∧
      threeRestrictedCost δ Z = binOpt3 δ B := by
  have hnonempty : {c | ∃ Z : List (ThreeStar α),
      (∀ s ∈ Z, s.a ∈ B.leaves ∧ s.b ∈ B.leaves ∧ s.c ∈ B.leaves ∧ s.center ∈ B.verts) ∧
      Connects (Z.flatMap ThreeStar.terminalEdges) B.leaves ∧
      threeRestrictedCost δ Z = c}.Nonempty := by
    induction B with
    | leaf x =>
      refine ⟨0, [], (fun _ h => nomatch h), (fun a ha b hb => ?_), rfl⟩
      rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]; exact .refl _
    | node x l r ihl ihr =>
      obtain ⟨_, Zl, hZl_m, hZl_c, _⟩ := ihl
      obtain ⟨_, Zr, hZr_m, hZr_c, _⟩ := ihr
      have hne : ∀ T : BinTree α, T.leaves ≠ [] := fun T => by
        induction T with
        | leaf _ => simp [BinTree.leaves]
        | node _ tl _ ihtl _ => simp [BinTree.leaves, ihtl]
      obtain ⟨ul, hul⟩ := List.exists_mem_of_ne_nil l.leaves (hne l)
      obtain ⟨ur, hur⟩ := List.exists_mem_of_ne_nil r.leaves (hne r)
      obtain ⟨hm, hc⟩ := combine_node_threeRestricted (x := x) hul hur hZl_m hZr_m hZl_c hZr_c
      exact ⟨_, ⟨ul, ul, ur, ul⟩ :: (Zl ++ Zr), hm, hc, rfl⟩
  exact Nat.sInf_mem hnonempty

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
  | .leaf x => by
    have h0 : binOpt3 δ (.leaf x) ≤ 0 := binOpt3_le (Z := []) (fun _ h => nomatch h)
      (fun a ha b hb => by rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]; exact .refl _)
    simp only [binFE]
    exact_mod_cast h0
  | .node x l r => by
    obtain ⟨Zl, hZl_m, hZl_c, hZl_cost⟩ := exists_binOpt3 (δ := δ) l
    obtain ⟨Zr, hZr_m, hZr_c, hZr_cost⟩ := exists_binOpt3 (δ := δ) r
    obtain ⟨ul, hul, hdl⟩ := l.exists_leaf_dist_le hdiag htri
    obtain ⟨ur, hur, hdr⟩ := r.exists_leaf_dist_le hdiag htri
    let s0 : ThreeStar α := ⟨ul, ul, ur, ul⟩
    let Z := s0 :: (Zl ++ Zr)
    obtain ⟨hZ_m, hZ_c⟩ := combine_node_threeRestricted (x := x) hul hur hZl_m hZr_m hZl_c hZr_c
    have hle : binOpt3 δ (.node x l r) ≤ δ ul ur + binOpt3 δ l + binOpt3 δ r := by
      have h1 : binOpt3 δ (.node x l r) ≤ threeRestrictedCost δ Z :=
        binOpt3_le (δ := δ) hZ_m hZ_c
      have hc : threeRestrictedCost δ Z = δ ul ur + binOpt3 δ l + binOpt3 δ r := by
        simp only [Z, s0, threeRestrictedCost, List.map_cons, List.map_append, List.sum_cons,
          List.sum_append, ThreeStar.cost, hdiag ul, Nat.zero_add]
        change δ ul ur + (threeRestrictedCost δ Zl + threeRestrictedCost δ Zr) = _
        rw [hZl_cost, hZr_cost]
        omega
      omega
    have hdist : δ ul ur ≤ δ x l.root + δ l.root ul + (δ x r.root + δ r.root ur) := by
      have h1 := htri ul x ur
      have h2 := htri x l.root ul
      have h3 := htri x r.root ur
      rw [hsymm ul x] at h1
      omega
    have hleQ : (binOpt3 δ (.node x l r) : ℚ) ≤
        (δ ul ur : ℚ) + (binOpt3 δ l : ℚ) + (binOpt3 δ r : ℚ) := by exact_mod_cast hle
    have hdistQ : (δ ul ur : ℚ) ≤ (δ x l.root : ℚ) + (δ l.root ul : ℚ) +
        ((δ x r.root : ℚ) + (δ r.root ur : ℚ)) := by exact_mod_cast hdist
    simp only [binFE]
    linarith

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
    obtain ⟨Zr, hZr_m, hZr_c, hZr_cost⟩ := exists_binOpt3 (δ := δ) r
    obtain ⟨ur, hur, hdr⟩ := r.exists_leaf_dist_le hdiag htri
    let s0 : ThreeStar α := ⟨a, a, ur, a⟩
    let Z := s0 :: Zr
    have hZ_m : ∀ s ∈ Z, s.a ∈ (BinTree.node x (.leaf a) r).leaves ∧
        s.b ∈ (BinTree.node x (.leaf a) r).leaves ∧ s.c ∈ (BinTree.node x (.leaf a) r).leaves ∧
        s.center ∈ (BinTree.node x (.leaf a) r).verts := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨by simp [s0, BinTree.leaves], by simp [s0, BinTree.leaves],
          List.mem_append_right _ hur, by simp [s0, BinTree.verts]⟩
      · obtain ⟨ha, hb, hc, hv⟩ := hZr_m s hs'
        exact ⟨List.mem_append_right _ ha, List.mem_append_right _ hb,
          List.mem_append_right _ hc, List.mem_cons_of_mem _ (List.mem_append_right _ hv)⟩
    have hZ_c : Connects (Z.flatMap ThreeStar.terminalEdges)
        (BinTree.node x (.leaf a) r).leaves := by
      have hsub_r : Zr ⊆ Z := fun s hs => List.mem_cons_of_mem _ hs
      have har : Relation.EqvGen (fun u v => (u, v) ∈ Z.flatMap ThreeStar.terminalEdges) a ur :=
        .rel _ _ (by simp [Z, s0, ThreeStar.terminalEdges])
      intro u hu v hv
      simp only [BinTree.leaves, List.singleton_append, List.mem_cons] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact .refl _
      · exact .trans _ _ _ har (eqvGen_terminalEdges_mono hsub_r (hZr_c ur hur v hv))
      · exact .trans _ _ _ (eqvGen_terminalEdges_mono hsub_r (hZr_c u hu ur hur))
          (.symm _ _ har)
      · exact eqvGen_terminalEdges_mono hsub_r (hZr_c u hu v hv)
    have hle : binOpt3 δ (.node x (.leaf a) r) ≤ δ a ur + binOpt3 δ r := by
      have h1 := binOpt3_le (δ := δ) hZ_m hZ_c
      have hc : threeRestrictedCost δ Z = δ a ur + binOpt3 δ r := by
        simp only [Z, s0, threeRestrictedCost, List.map_cons, List.sum_cons, ThreeStar.cost,
          hdiag a, Nat.zero_add]
        change δ a ur + threeRestrictedCost δ Zr = _
        rw [hZr_cost]
      omega
    have hdist : δ a ur ≤ δ x a + (δ x r.root + δ r.root ur) := by
      have h1 := htri a x ur
      have h2 := htri x r.root ur
      rw [hsymm a x] at h1
      omega
    have hleQ : (binOpt3 δ (.node x (.leaf a) r) : ℚ) ≤ (δ a ur : ℚ) + (binOpt3 δ r : ℚ) := by
      exact_mod_cast hle
    have hdistQ : (δ a ur : ℚ) ≤ (δ x a : ℚ) + ((δ x r.root : ℚ) + (δ r.root ur : ℚ)) := by
      exact_mod_cast hdist
    change (binOpt3 δ (.node x (.leaf a) r) : ℚ) ≤
      (δ x a + δ x r.root : ℚ) + r.expectedDepth δ + (binOpt3 δ r : ℚ) + 0
    linarith
  | node u ll lr =>
    obtain ⟨Zll, hZll_m, hZll_c, hZll_cost⟩ := exists_binOpt3 (δ := δ) ll
    obtain ⟨Zlr, hZlr_m, hZlr_c, hZlr_cost⟩ := exists_binOpt3 (δ := δ) lr
    obtain ⟨Zr, hZr_m, hZr_c, hZr_cost⟩ := exists_binOpt3 (δ := δ) r
    obtain ⟨ull, hull, hdll⟩ := ll.exists_leaf_dist_le hdiag htri
    obtain ⟨ulr, hulr, hdlr⟩ := lr.exists_leaf_dist_le hdiag htri
    obtain ⟨ur, hur, hdr⟩ := r.exists_leaf_dist_le hdiag htri
    let s0 : ThreeStar α := ⟨ull, ulr, ur, u⟩
    let Z := s0 :: (Zll ++ Zlr ++ Zr)
    have hZ_m : ∀ s ∈ Z, s.a ∈ (BinTree.node x (.node u ll lr) r).leaves ∧
        s.b ∈ (BinTree.node x (.node u ll lr) r).leaves ∧
        s.c ∈ (BinTree.node x (.node u ll lr) r).leaves ∧
        s.center ∈ (BinTree.node x (.node u ll lr) r).verts := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨List.mem_append_left _ (List.mem_append_left _ hull),
          List.mem_append_left _ (List.mem_append_right _ hulr),
          List.mem_append_right _ hur,
          by simp [s0, BinTree.verts]⟩
      · rcases List.mem_append.mp hs' with h12 | hr
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨ha, hb, hc, hv⟩ := hZll_m s h1
            exact ⟨List.mem_append_left _ (List.mem_append_left _ ha),
              List.mem_append_left _ (List.mem_append_left _ hb),
              List.mem_append_left _ (List.mem_append_left _ hc),
              List.mem_cons_of_mem _ (List.mem_append_left _
                (List.mem_cons_of_mem _ (List.mem_append_left _ hv)))⟩
          · obtain ⟨ha, hb, hc, hv⟩ := hZlr_m s h2
            exact ⟨List.mem_append_left _ (List.mem_append_right _ ha),
              List.mem_append_left _ (List.mem_append_right _ hb),
              List.mem_append_left _ (List.mem_append_right _ hc),
              List.mem_cons_of_mem _ (List.mem_append_left _
                (List.mem_cons_of_mem _ (List.mem_append_right _ hv)))⟩
        · obtain ⟨ha, hb, hc, hv⟩ := hZr_m s hr
          exact ⟨List.mem_append_right _ ha, List.mem_append_right _ hb,
            List.mem_append_right _ hc, List.mem_cons_of_mem _ (List.mem_append_right _ hv)⟩
    have hZ_c : Connects (Z.flatMap ThreeStar.terminalEdges)
        (BinTree.node x (.node u ll lr) r).leaves := by
      have hsub_ll : Zll ⊆ Z := fun s hs =>
        List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hs))
      have hsub_lr : Zlr ⊆ Z := fun s hs =>
        List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hs))
      have hsub_r : Zr ⊆ Z := fun s hs =>
        List.mem_cons_of_mem _ (List.mem_append_right _ hs)
      have he1 : Relation.EqvGen (fun a b => (a, b) ∈ Z.flatMap ThreeStar.terminalEdges) ull ulr :=
        .rel _ _ (by simp [Z, s0, ThreeStar.terminalEdges])
      have he2 : Relation.EqvGen (fun a b => (a, b) ∈ Z.flatMap ThreeStar.terminalEdges) ulr ur :=
        .rel _ _ (by simp [Z, s0, ThreeStar.terminalEdges])
      have hto_ulr : ∀ w ∈ (BinTree.node x (.node u ll lr) r).leaves,
          Relation.EqvGen (fun a b => (a, b) ∈ Z.flatMap ThreeStar.terminalEdges) w ulr := by
        intro w hw
        rcases List.mem_append.mp hw with h12 | hr
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact .trans _ _ _ (eqvGen_terminalEdges_mono hsub_ll (hZll_c w h1 ull hull)) he1
          · exact eqvGen_terminalEdges_mono hsub_lr (hZlr_c w h2 ulr hulr)
        · exact .trans _ _ _ (eqvGen_terminalEdges_mono hsub_r (hZr_c w hr ur hur))
            (.symm _ _ he2)
      intro a ha b hb
      exact .trans _ _ _ (hto_ulr a ha) (.symm _ _ (hto_ulr b hb))
    have hle : binOpt3 δ (.node x (.node u ll lr) r) ≤
        (δ u ull + δ u ulr + δ u ur) + binOpt3 δ ll + binOpt3 δ lr + binOpt3 δ r := by
      have h1 := binOpt3_le (δ := δ) hZ_m hZ_c
      have hc : threeRestrictedCost δ Z =
          (δ u ull + δ u ulr + δ u ur) + binOpt3 δ ll + binOpt3 δ lr + binOpt3 δ r := by
        simp only [Z, s0, threeRestrictedCost, List.map_cons, List.map_append, List.sum_cons,
          List.sum_append, ThreeStar.cost]
        change (δ u ull + δ u ulr + δ u ur) +
          (threeRestrictedCost δ Zll + threeRestrictedCost δ Zlr + threeRestrictedCost δ Zr) = _
        rw [hZll_cost, hZlr_cost, hZr_cost]
        omega
      omega
    have hd1 : δ u ull ≤ δ u ll.root + δ ll.root ull := htri u ll.root ull
    have hd2 : δ u ulr ≤ δ u lr.root + δ lr.root ulr := htri u lr.root ulr
    have hd3 : δ u ur ≤ δ x u + δ x r.root + δ r.root ur := by
      have h1 := htri u x ur
      have h2 := htri x r.root ur
      rw [hsymm u x] at h1
      omega
    have hleQ : (binOpt3 δ (.node x (.node u ll lr) r) : ℚ) ≤
        ((δ u ull : ℚ) + (δ u ulr : ℚ) + (δ u ur : ℚ)) +
        (binOpt3 δ ll : ℚ) + (binOpt3 δ lr : ℚ) + (binOpt3 δ r : ℚ) := by exact_mod_cast hle
    have hd1Q : (δ u ull : ℚ) ≤ (δ u ll.root : ℚ) + (δ ll.root ull : ℚ) := by exact_mod_cast hd1
    have hd2Q : (δ u ulr : ℚ) ≤ (δ u lr.root : ℚ) + (δ lr.root ulr : ℚ) := by exact_mod_cast hd2
    have hd3Q : (δ u ur : ℚ) ≤ (δ x u : ℚ) + (δ x r.root : ℚ) + (δ r.root ur : ℚ) := by
      exact_mod_cast hd3
    change (binOpt3 δ (.node x (.node u ll lr) r) : ℚ) ≤
      (δ x u + δ x r.root : ℚ) + r.expectedDepth δ + (binOpt3 δ r : ℚ) +
      ((δ u ll.root + δ u lr.root : ℚ) + ll.expectedDepth δ + lr.expectedDepth δ +
        (binOpt3 δ ll : ℚ) + (binOpt3 δ lr : ℚ))
    linarith

/-- Symmetric expansion step: expanding child `r`. -/
private theorem binOpt3_node_le_expand_right {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (x : α) (l r : BinTree α) :
    (binOpt3 δ (.node x l r) : ℚ) ≤
      (δ x l.root + δ x r.root : ℚ) + l.expectedDepth δ + (binOpt3 δ l : ℚ) + binFE δ r := by
  have hswap : binOpt3 δ (.node x l r) ≤ binOpt3 δ (.node x r l) := by
    obtain ⟨Z, hZm, hZc, hZcost⟩ := exists_binOpt3 (δ := δ) (.node x r l)
    rw [← hZcost]
    refine binOpt3_le (fun s hs => ?_) (fun a ha b hb => ?_)
    · obtain ⟨ha, hb, hc, hv⟩ := hZm s hs
      have hmemL : ∀ w, w ∈ (BinTree.node x r l).leaves → w ∈ (BinTree.node x l r).leaves :=
        fun w hw => (List.mem_append.mp hw).elim (List.mem_append_right _) (List.mem_append_left _)
      have hmemV : ∀ w, w ∈ (BinTree.node x r l).verts → w ∈ (BinTree.node x l r).verts := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _
            ((List.mem_append.mp hw').elim (List.mem_append_right _) (List.mem_append_left _))
      exact ⟨hmemL _ ha, hmemL _ hb, hmemL _ hc, hmemV _ hv⟩
    · have hmemR : ∀ w, w ∈ (BinTree.node x l r).leaves → w ∈ (BinTree.node x r l).leaves :=
        fun w hw => (List.mem_append.mp hw).elim (List.mem_append_right _) (List.mem_append_left _)
      exact hZc a (hmemR a ha) b (hmemR b hb)
  have hswapQ : (binOpt3 δ (.node x l r) : ℚ) ≤ (binOpt3 δ (.node x r l) : ℚ) := by
    exact_mod_cast hswap
  have h := binOpt3_node_le_expand_left hdiag hsymm htri x r l
  linarith

/-- The 2-state potential inequality `2 · binOpt3 B + binFE B + 4 · p B ≤ 5 · B.cost δ`. -/
private theorem binTree_potential_le {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) :
    ∀ B : BinTree α,
      2 * (binOpt3 δ B : ℚ) + binFE δ B + 4 * B.expectedDepth δ ≤ 5 * (B.cost δ : ℚ)
  | .leaf x => by
    have h0 : binOpt3 δ (.leaf x) ≤ 0 := binOpt3_le (Z := []) (fun _ h => nomatch h)
      (fun a ha b hb => by rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]; exact .refl _)
    have h0Q : (binOpt3 δ (.leaf x) : ℚ) = 0 := by exact_mod_cast Nat.le_zero.mp h0
    simp [h0Q, binFE, BinTree.expectedDepth, BinTree.cost]
  | .node x l r => by
    have ihl := binTree_potential_le hdiag hsymm htri l
    have ihr := binTree_potential_le hdiag hsymm htri r
    have hL := binOpt3_node_le_expand_left hdiag hsymm htri x l r
    have hR := binOpt3_node_le_expand_right hdiag hsymm htri x l r
    simp only [binFE, BinTree.expectedDepth, BinTree.cost, Nat.cast_add]
    linarith

/-- Structural `5/3` bound on any full binary tree `B`: `3 · binOpt3 δ B ≤ 5 · B.cost δ`. -/
private theorem three_mul_binOpt3_le {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) (B : BinTree α) :
    3 * binOpt3 δ B ≤ 5 * B.cost δ := by
  have hpot := binTree_potential_le hdiag hsymm htri B
  have hfe := binOpt3_le_binFE hdiag hsymm htri B
  have hp := B.expectedDepth_nonneg δ
  have hQ : (3 * binOpt3 δ B : ℚ) ≤ (5 * B.cost δ : ℚ) := by
    linarith
  exact_mod_cast hQ

/-- Convert any rooted connecting edge list `F` into a full binary tree `B` whose leaves cover `R`
(and lie in `R`), whose vertices lie in `{r₀} ∪ R ∪ endpoints F`, and satisfying
`δ r₀ B.root + B.cost δ ≤ edgeCost δ F`. -/
private theorem exists_binTree_of_connects {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) :
    ∀ (F : List (α × α)) (r₀ : α) (R : List α), R ≠ [] → Connects F (r₀ :: R) →
      ∃ B : BinTree α,
        (∀ x ∈ B.leaves, x ∈ R) ∧
        (∀ x ∈ R, x ∈ B.leaves) ∧
        (∀ v ∈ B.verts, v = r₀ ∨ v ∈ R ∨ ∃ e ∈ F, v = e.1 ∨ v = e.2) ∧
        δ r₀ B.root + B.cost δ ≤ edgeCost δ F := by
  classical
  intro F
  induction hlen : F.length using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    intro r₀ R hRne hconn
    -- First check if some edge `e ∈ F` is redundant for `Connects F (r₀ :: R)`.
    by_cases hred : ∃ e ∈ F, Connects (F.erase e) (r₀ :: R)
    · obtain ⟨e, heF, hconn'⟩ := hred
      have hlt : (F.erase e).length < n := by
        rw [← hlen, List.length_erase_of_mem heF]
        exact Nat.sub_lt (List.length_pos_of_mem heF) Nat.one_pos
      obtain ⟨B, hBl, hRl, hBv, hBc⟩ := ih (F.erase e).length hlt (F.erase e) rfl r₀ R hRne hconn'
      have hcost_le : edgeCost δ (F.erase e) ≤ edgeCost δ F :=
        List.Sublist.sum_le_sum (List.erase_sublist.map _) fun _ _ => Nat.zero_le _
      exact ⟨B, hBl, hRl, fun v hv => (hBv v hv).imp id (fun h => h.imp id
        fun ⟨f, hf, hfv⟩ => ⟨f, List.mem_of_mem_erase hf, hfv⟩), hBc.trans hcost_le⟩
    · push Not at hred
      -- Check if every `x ∈ R` equals `r₀`.
      by_cases hall : ∀ x ∈ R, x = r₀
      · obtain ⟨r₁, hr₁⟩ := List.exists_mem_of_ne_nil R hRne
        have hr1_eq : r₁ = r₀ := hall r₁ hr₁
        refine ⟨.leaf r₀, fun x hx => ?_, fun x hx => ?_, fun v hv => ?_, ?_⟩
        · rw [List.mem_singleton.mp hx, ← hr1_eq]; exact hr₁
        · rw [hall x hx]; exact List.mem_cons_self
        · exact Or.inl (List.mem_singleton.mp hv)
        · simp [BinTree.root, BinTree.cost, hdiag r₀]
      · -- Some `x ∈ R` differs from `r₀`, so some edge `e ∈ F` touches `r₀`.
        push Not at hall
        obtain ⟨r₁, hr₁, hr₁_ne⟩ := hall
        have htouch : ∃ e ∈ F, e.1 = r₀ ∨ e.2 = r₀ := by
          have hrel := hconn r₁ (List.mem_cons_of_mem _ hr₁) r₀ List.mem_cons_self
          have hboth : ∀ s t, Relation.EqvGen (fun p q => (p, q) ∈ F) s t →
              s ≠ t → (∃ e ∈ F, e.1 = s ∨ e.2 = s) ∧ (∃ e ∈ F, e.1 = t ∨ e.2 = t) := by
            intro s t hst
            induction hst with
            | rel p q hpq =>
              exact fun _ => ⟨⟨(p, q), hpq, Or.inl rfl⟩, ⟨(p, q), hpq, Or.inr rfl⟩⟩
            | refl => intro h; exact absurd rfl h
            | symm _ _ _ ih'' => intro h; exact (ih'' h.symm).symm
            | trans a' b' c' _ _ ih1 ih2 =>
              intro hac
              by_cases hab : a' = b'
              · exact hab ▸ ih2 (hab ▸ hac)
              · by_cases hbc : b' = c'
                · exact hbc ▸ ih1 (hbc ▸ hac)
                · exact ⟨(ih1 hab).1, (ih2 hbc).2⟩
          exact (hboth r₁ r₀ hrel hr₁_ne).2
        obtain ⟨e, heF, he_r₀⟩ := htouch
        let v : α := if e.1 = r₀ then e.2 else e.1
        have he_cost : δ r₀ v = δ e.1 e.2 := by
          rcases he_r₀ with h1 | h2
          · simp [v, h1]
          · by_cases h1 : e.1 = r₀
            · simp [v, h1]
            · simp [v, h1, h2, hsymm]
        have he_ends : (e.1 = r₀ ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = r₀) := by
          rcases he_r₀ with h1 | h2
          · exact Or.inl ⟨h1, by simp [v, h1]⟩
          · by_cases h1 : e.1 = r₀
            · exact Or.inl ⟨h1, by simp [v, h1]⟩
            · exact Or.inr ⟨by simp [v, h1], h2⟩
        let F' := F.erase e
        have hF'_len : F'.length < n := by
          rw [← hlen, List.length_erase_of_mem heF]
          exact Nat.sub_lt (List.length_pos_of_mem heF) Nat.one_pos
        -- `F'` disconnects `r₀` from `v` (otherwise `F'` would still connect `r₀ :: R`).
        have hdisc : ¬ Relation.EqvGen (fun x y => (x, y) ∈ F') r₀ v := by
          intro hrv
          apply hred e heF
          intro a ha b hb
          have hlift : ∀ x y, Relation.EqvGen (fun p q => (p, q) ∈ F) x y →
              Relation.EqvGen (fun p q => (p, q) ∈ F') x y := by
            intro x y hxy
            induction hxy with
            | rel p q hpq =>
              by_cases hpqe : (p, q) = e
              · rcases he_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have hp : p = r₀ := (congrArg Prod.fst hpqe).trans h1
                  have hq : q = v := (congrArg Prod.snd hpqe).trans h2
                  rw [hp, hq]; exact hrv
                · have hp : p = v := (congrArg Prod.fst hpqe).trans h1
                  have hq : q = r₀ := (congrArg Prod.snd hpqe).trans h2
                  rw [hp, hq]; exact .symm _ _ hrv
              · exact .rel _ _ ((List.mem_erase_of_ne hpqe).mpr hpq)
            | refl => exact .refl _
            | symm _ _ _ ih' => exact .symm _ _ ih'
            | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
          exact hlift a b (hconn a ha b hb)
        -- Every vertex connected to `r₀` in `F` is connected in `F'` to either `r₀` or `v`.
        have hsplit_comp : ∀ x, Relation.EqvGen (fun p q => (p, q) ∈ F) x r₀ →
            Relation.EqvGen (fun p q => (p, q) ∈ F') x r₀ ∨
            Relation.EqvGen (fun p q => (p, q) ∈ F') x v := by
          have hinv : ∀ x y, Relation.EqvGen (fun p q => (p, q) ∈ F) x y →
              ((Relation.EqvGen (fun p q => (p, q) ∈ F') x r₀ ∨
                Relation.EqvGen (fun p q => (p, q) ∈ F') x v) ↔
               (Relation.EqvGen (fun p q => (p, q) ∈ F') y r₀ ∨
                Relation.EqvGen (fun p q => (p, q) ∈ F') y v)) := by
            intro x y hxy
            induction hxy with
            | rel p q hpq =>
              by_cases hpqe : (p, q) = e
              · rcases he_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have hp : p = r₀ := (congrArg Prod.fst hpqe).trans h1
                  have hq : q = v := (congrArg Prod.snd hpqe).trans h2
                  rw [hp, hq]; exact iff_of_true (Or.inl (.refl _)) (Or.inr (.refl _))
                · have hp : p = v := (congrArg Prod.fst hpqe).trans h1
                  have hq : q = r₀ := (congrArg Prod.snd hpqe).trans h2
                  rw [hp, hq]; exact iff_of_true (Or.inr (.refl _)) (Or.inl (.refl _))
              · have hpq' : (p, q) ∈ F' := (List.mem_erase_of_ne hpqe).mpr hpq
                constructor
                · rintro (h | h)
                  · exact Or.inl (.trans _ _ _ (.symm _ _ (.rel _ _ hpq')) h)
                  · exact Or.inr (.trans _ _ _ (.symm _ _ (.rel _ _ hpq')) h)
                · rintro (h | h)
                  · exact Or.inl (.trans _ _ _ (.rel _ _ hpq') h)
                  · exact Or.inr (.trans _ _ _ (.rel _ _ hpq') h)
            | refl => exact Iff.rfl
            | symm _ _ _ ih' => exact ih'.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          intro x hx
          exact (hinv x r₀ hx).mpr (Or.inl (.refl _))
        -- Split `F'` into `F₁` (`r₀`'s component) and `F₂` (the rest, containing `v`'s component).
        let pComp : α → Bool := fun x => decide (Relation.EqvGen (fun a b => (a, b) ∈ F') x r₀)
        let F₁ := F'.filter fun g => pComp g.1
        let F₂ := F'.filter fun g => !pComp g.1
        let R₁ := R.filter pComp
        let R₂ := R.filter fun x => !pComp x
        have hF_cost : δ r₀ v + edgeCost δ F₁ + edgeCost δ F₂ = edgeCost δ F := by
          have hperm : F.Perm (e :: F') := List.perm_cons_erase heF
          have hcostF : edgeCost δ F = δ r₀ v + edgeCost δ F' := by
            have := (hperm.map fun g => δ g.1 g.2).sum_eq
            simpa [edgeCost, he_cost] using this
          have hcostF' : edgeCost δ F₁ + edgeCost δ F₂ = edgeCost δ F' := by
            have hfilt : ∀ L : List (α × α),
                edgeCost δ (L.filter fun g => pComp g.1) +
                edgeCost δ (L.filter fun g => !pComp g.1) = edgeCost δ L := by
              intro L
              induction L with
              | nil => simp [edgeCost]
              | cons g gs ihg =>
                cases hpg : pComp g.1 <;>
                  simp only [List.filter_cons, hpg, Bool.not_false, Bool.not_true,
                    ↓reduceIte, Bool.false_eq_true, edgeCost, List.map_cons,
                    List.sum_cons] at ihg ⊢ <;>
                  omega
            exact hfilt F'
          omega
        have hlift_F₁ : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ F') a b →
            Relation.EqvGen (fun x y => (x, y) ∈ F') a r₀ →
            Relation.EqvGen (fun x y => (x, y) ∈ F₁) a b :=
          fun _ _ hab ha => eqvGen_filter_component hab ha
        have hlift_F₂ : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ F') a b →
            Relation.EqvGen (fun x y => (x, y) ∈ F') a v →
            Relation.EqvGen (fun x y => (x, y) ∈ F₂) a b := by
          intro a b hab ha
          have hnot : ¬ Relation.EqvGen (fun p q => (p, q) ∈ F') a r₀ := fun har =>
            hdisc (.trans _ _ _ (.symm _ _ har) ha)
          exact eqvGen_filter_of_invariant (P := fun x => !pComp x)
            (fun _ hg => congrArg (!·) (decide_eq_decide.mpr
              ⟨fun h => .trans _ _ _ (.symm _ _ (.rel _ _ hg)) h,
               fun h => .trans _ _ _ (.rel _ _ hg) h⟩))
            hab (by simp [pComp, hnot])
        have hconn₁ : Connects F₁ (r₀ :: R₁) := by
          have hto : ∀ a ∈ r₀ :: R₁, Relation.EqvGen (fun x y => (x, y) ∈ F₁) a r₀ := by
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact .refl _
            · have ha_rel := of_decide_eq_true (List.mem_filter.mp ha').2
              exact hlift_F₁ a r₀ ha_rel ha_rel
          intro a ha b hb
          exact .trans _ _ _ (hto a ha) (.symm _ _ (hto b hb))
        have hconn₂ : Connects F₂ (v :: R₂) := by
          have hto : ∀ a ∈ v :: R₂, Relation.EqvGen (fun x y => (x, y) ∈ F₂) a v := by
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact .refl _
            · have haR : a ∈ R := (List.mem_filter.mp ha').1
              have hnot : ¬ Relation.EqvGen (fun p q => (p, q) ∈ F') a r₀ := by
                have h := (List.mem_filter.mp ha').2
                simpa [pComp] using h
              have hav := (hsplit_comp a (hconn a (List.mem_cons_of_mem _ haR) r₀
                List.mem_cons_self)).resolve_left hnot
              exact hlift_F₂ a v hav hav
          intro a ha b hb
          exact .trans _ _ _ (hto a ha) (.symm _ _ (hto b hb))
        have hR₂_ne : R₂ ≠ [] := by
          intro hR₂0
          apply hred e heF
          have hto : ∀ a ∈ r₀ :: R, Relation.EqvGen (fun x y => (x, y) ∈ F') a r₀ := by
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact .refl _
            · by_contra hnot
              have hmem : a ∈ R₂ := List.mem_filter.mpr ⟨ha', by simp [pComp, hnot]⟩
              rw [hR₂0] at hmem
              cases hmem
          intro a ha b hb
          exact .trans _ _ _ (hto a ha) (.symm _ _ (hto b hb))
        have hF₁_lt : F₁.length < n :=
          (List.length_filter_le _ F').trans_lt hF'_len
        have hF₂_lt : F₂.length < n :=
          (List.length_filter_le _ F').trans_lt hF'_len
        have hv_memF : ∃ f ∈ F, v = f.1 ∨ v = f.2 :=
          ⟨e, heF, he_ends.elim (fun h => Or.inr h.2.symm) (fun h => Or.inl h.1.symm)⟩
        by_cases hR₁0 : R₁ = []
        · -- Subcase 1: all terminals lie in `R₂`.
          obtain ⟨B₂, hB₂l, hR₂l, hB₂v, hB₂c⟩ := ih F₂.length hF₂_lt F₂ rfl v R₂ hR₂_ne hconn₂
          refine ⟨B₂, fun x hx => (List.mem_filter.mp (hB₂l x hx)).1, fun x hx => ?_,
            fun w hw => ?_, ?_⟩
          · refine hR₂l x (List.mem_filter.mpr ⟨hx, ?_⟩)
            cases hpx : pComp x with
            | false => rfl
            | true =>
              have hmem : x ∈ R₁ := List.mem_filter.mpr ⟨hx, hpx⟩
              rw [hR₁0] at hmem; cases hmem
          · rcases hB₂v w hw with rfl | hwR | ⟨g, hg, hgw⟩
            · exact Or.inr (Or.inr hv_memF)
            · exact Or.inr (Or.inl (List.mem_filter.mp hwR).1)
            · exact Or.inr (Or.inr ⟨g, List.mem_of_mem_erase (List.mem_filter.mp hg).1, hgw⟩)
          · have htr := htri r₀ v B₂.root
            omega
        · -- Subcase 2: both `R₁` and `R₂` are nonempty; combine at root `r₀`.
          obtain ⟨B₁, hB₁l, hR₁l, hB₁v, hB₁c⟩ := ih F₁.length hF₁_lt F₁ rfl r₀ R₁ hR₁0 hconn₁
          obtain ⟨B₂, hB₂l, hR₂l, hB₂v, hB₂c⟩ := ih F₂.length hF₂_lt F₂ rfl v R₂ hR₂_ne hconn₂
          refine ⟨.node r₀ B₁ B₂, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact (List.mem_filter.mp (hB₁l x h1)).1
            · exact (List.mem_filter.mp (hB₂l x h2)).1
          · intro x hx
            cases hpx : pComp x with
            | true => exact List.mem_append_left _ (hR₁l x (List.mem_filter.mpr ⟨hx, hpx⟩))
            | false =>
              exact List.mem_append_right _ (hR₂l x (List.mem_filter.mpr ⟨hx, by simp [hpx]⟩))
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact Or.inl rfl
            · rcases List.mem_append.mp hw' with h1 | h2
              · rcases hB₁v w h1 with rfl | hwR | ⟨g, hg, hgw⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl (List.mem_filter.mp hwR).1)
                · exact Or.inr (Or.inr ⟨g, List.mem_of_mem_erase (List.mem_filter.mp hg).1, hgw⟩)
              · rcases hB₂v w h2 with rfl | hwR | ⟨g, hg, hgw⟩
                · exact Or.inr (Or.inr hv_memF)
                · exact Or.inr (Or.inl (List.mem_filter.mp hwR).1)
                · exact Or.inr (Or.inr ⟨g, List.mem_of_mem_erase (List.mem_filter.mp hg).1, hgw⟩)
          · have htr := htri r₀ v B₂.root
            change δ r₀ r₀ + (δ r₀ B₁.root + δ r₀ B₂.root + B₁.cost δ + B₂.cost δ) ≤ edgeCost δ F
            rw [hdiag r₀]
            omega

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
  · exact ⟨[], ⟨(fun _ h => nomatch h), (fun _ h _ _ => nomatch h)⟩,
      (fun _ h => nomatch h), by simp [threeRestrictedCost]⟩
  · have hconn' : Connects T (r₀ :: r₀ :: R') := by
      intro a ha b hb
      have ha' : a ∈ r₀ :: R' :=
        (List.mem_cons.mp ha).elim (fun h => h ▸ List.mem_cons_self) id
      have hb' : b ∈ r₀ :: R' :=
        (List.mem_cons.mp hb).elim (fun h => h ▸ List.mem_cons_self) id
      exact hT a ha' b hb'
    obtain ⟨B, hBl, hRl, hBv, hBc⟩ :=
      exists_binTree_of_connects hdiag hsymm htri T r₀ (r₀ :: R') (List.cons_ne_nil _ _) hconn'
    obtain ⟨Z, hZm, hZc, hZcost⟩ := exists_binOpt3 (δ := δ) B
    have hbound := three_mul_binOpt3_le hdiag hsymm htri B
    rw [← hZcost] at hbound
    refine ⟨Z, ⟨fun s hs => ?_, fun a ha b hb => hZc a (hRl a ha) b (hRl b hb)⟩, fun s hs => ?_, ?_⟩
    · obtain ⟨ha, hb, hc, _⟩ := hZm s hs
      exact ⟨hBl _ ha, hBl _ hb, hBl _ hc⟩
    · obtain ⟨_, _, _, hv⟩ := hZm s hs
      rcases hBv _ hv with rfl | hR | hT'
      · exact Or.inl List.mem_cons_self
      · exact Or.inl hR
      · exact Or.inr hT'
    · omega

/-- **Zelikovsky's `5/3` structural theorem for 3-restricted Steiner trees** ([Zelikovsky1993]):
for any metric `δ` (`δ x x = 0`, symmetric, triangle inequality),
`3 · opt3Restricted δ R ≤ 5 · steinerOpt δ R`. -/
theorem three_mul_opt3Restricted_le_five_mul_steinerOpt {δ : α → α → ℕ}
    (hdiag : ∀ x, δ x x = 0) (hsymm : ∀ x y, δ x y = δ y x)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) (R : List α) :
    3 * opt3Restricted δ R ≤ 5 * steinerOpt δ R := by
  obtain ⟨T, hT, hTopt⟩ := exists_connects_edgeCost_eq_steinerOpt δ R
  obtain ⟨Z, hZ, _, hZcost⟩ := exists_threeRestricted_cost_le hdiag hsymm htri hT
  rw [← hTopt]
  exact (Nat.mul_le_mul_left 3 (opt3Restricted_le hZ)).trans hZcost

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

private theorem partLe_refl {k : ℕ} (p : Partition k) : PartLe p p := fun _ _ h => h

private theorem partLe_trans {k : ℕ} {p q r : Partition k} (h1 : PartLe p q) (h2 : PartLe q r) :
    PartLe p r := fun x y h => h2 x y (h1 x y h)

private theorem partLe_antisymm {k : ℕ} {p q : Partition k} (h1 : PartLe p q) (h2 : PartLe q p) :
    p = q :=
  Partition.ext fun x y => Bool.eq_iff_iff.mpr ⟨h1 x y, h2 x y⟩

private theorem partLe_merge_right {k : ℕ} (p : Partition k) (x y : Fin k) :
    PartLe p (p.merge x y) :=
  fun _ _ h => Partition.rel_merge_eq_true.mpr (Or.inl h)

private theorem partLe_merge_mono {k : ℕ} {p q : Partition k} (h : PartLe p q) (x y : Fin k) :
    PartLe (p.merge x y) (q.merge x y) := by
  intro a b hab
  rcases Partition.rel_merge_eq_true.mp hab with hab | ⟨hax, hyb⟩ | ⟨hay, hxb⟩
  · exact Partition.rel_merge_eq_true.mpr (Or.inl (h _ _ hab))
  · exact Partition.rel_merge_eq_true.mpr (Or.inr (Or.inl ⟨h _ _ hax, h _ _ hyb⟩))
  · exact Partition.rel_merge_eq_true.mpr (Or.inr (Or.inr ⟨h _ _ hay, h _ _ hxb⟩))

private theorem merge_le_of_le_of_rel {k : ℕ} {p q : Partition k} (h : PartLe p q)
    {x y : Fin k} (hxy : q.rel x y = true) : PartLe (p.merge x y) q := by
  simpa [Partition.merge_of_rel hxy] using partLe_merge_mono h x y

private theorem merge_merge_comm {k : ℕ} (p : Partition k) (a b c d : Fin k) :
    (p.merge a b).merge c d = (p.merge c d).merge a b := by
  have h1 : (p.merge a b).merge c d = edgePartitionFrom p [⟨a, b, ()⟩, ⟨c, d, ()⟩] := rfl
  have h2 : (p.merge c d).merge a b = edgePartitionFrom p [⟨c, d, ()⟩, ⟨a, b, ()⟩] := rfl
  rw [h1, h2]
  exact Perm.edgePartitionFrom_eq (List.Perm.swap _ _ []) p

private theorem partLe_edgePartitionFrom_mono {k : ℕ} {W : Type} {p q : Partition k}
    (h : PartLe p q) (es : List (WeightedEdge k W)) :
    PartLe (edgePartitionFrom p es) (edgePartitionFrom q es) := by
  induction es generalizing p q with
  | nil => exact h
  | cons e es ih => exact ih (partLe_merge_mono h e.u e.v)

private theorem partLe_edgePartitionFrom_self {k : ℕ} {W : Type} (p : Partition k)
    (es : List (WeightedEdge k W)) : PartLe p (edgePartitionFrom p es) := by
  induction es generalizing p with
  | nil => exact partLe_refl p
  | cons e es ih => exact partLe_trans (partLe_merge_right p e.u e.v) (ih (p.merge e.u e.v))

private theorem partLe_edgePartitionFrom_of_forall {k : ℕ} {W : Type}
    {p q : Partition k} (hpq : PartLe p q) {es : List (WeightedEdge k W)}
    (hes : ∀ e ∈ es, q.rel e.u e.v = true) :
    PartLe (edgePartitionFrom p es) q := by
  induction es generalizing p with
  | nil => exact hpq
  | cons e es ih =>
    exact ih (merge_le_of_le_of_rel hpq (hes e List.mem_cons_self))
      (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))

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
    {p : Partition k} (h : p.numComponents = 1) (es : List (WeightedEdge k W)) :
    kruskalScan p es = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [kruskalScan_cons, rel_eq_true_of_numComponents_eq_one h e.u e.v]
    exact ih

/-- If `p ≤ q`, then `kruskalScan q es` is a sublist of `kruskalScan p es`. -/
private theorem kruskalScan_sublist_of_partLe {k : ℕ} {W : Type} :
    ∀ (es : List (WeightedEdge k W)) {p q : Partition k}, PartLe p q →
      (kruskalScan q es).Sublist (kruskalScan p es)
  | [], _, _, _ => List.Sublist.slnil
  | e :: es, p, q, hpq => by
    rw [kruskalScan_cons, kruskalScan_cons]
    cases hq : q.rel e.u e.v
    · have hp : p.rel e.u e.v = false :=
        Bool.eq_false_iff.mpr fun h => by rw [hpq _ _ h] at hq; cases hq
      simp only [hp, Bool.not_false, ↓reduceIte]
      exact (kruskalScan_sublist_of_partLe es (partLe_merge_mono hpq e.u e.v)).cons_cons e
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hp : p.rel e.u e.v
      · simp only [Bool.not_false, ↓reduceIte]
        exact (kruskalScan_sublist_of_partLe es (merge_le_of_le_of_rel hpq hq)).cons e
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact kruskalScan_sublist_of_partLe es hpq

private theorem totalWeight_kruskalScan_le_of_partLe {k : ℕ} (es : List (WeightedEdge k ℕ))
    {p q : Partition k} (h : PartLe p q) :
    totalWeight (kruskalScan q es) ≤ totalWeight (kruskalScan p es) :=
  Sublist.totalWeight_le (kruskalScan_sublist_of_partLe es h) fun _ _ => Nat.zero_le _

/-- Merging a pair `(x, y)` with `p.rel x y = false` deletes a single unique edge `f*` from
`kruskalScan p es` (provided `es` connects `x` and `y` over `p`). -/
private theorem kruskalScan_merge_split {k : ℕ} {W : Type} :
    ∀ (es : List (WeightedEdge k W)) {p : Partition k} {x y : Fin k},
      p.rel x y = false → (edgePartitionFrom p es).rel x y = true →
      ∃ L₁ f L₂,
        kruskalScan p es = L₁ ++ f :: L₂ ∧
        kruskalScan (p.merge x y) es = L₁ ++ L₂ ∧
        (edgePartitionFrom p L₁).rel x y = false ∧
        (edgePartitionFrom p (L₁ ++ [f])).rel x y = true
  | [], p, x, y, hxy, hconn => by simp [hxy] at hconn
  | e :: es, p, x, y, hxy, hconn => by
    rw [kruskalScan_cons, kruskalScan_cons]
    cases hp : p.rel e.u e.v
    · simp only [Bool.not_false, ↓reduceIte]
      cases hm : (p.merge x y).rel e.u e.v
      · simp only [Bool.not_false, ↓reduceIte]
        have hp'_xy : (p.merge e.u e.v).rel x y = false := by
          refine Bool.eq_false_iff.mpr fun h => ?_
          rcases Partition.rel_merge_eq_true.mp h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hxy] at h1; cases h1
          · have : (p.merge x y).rel e.u e.v = true :=
              Partition.rel_merge_eq_true.mpr (Or.inr (Or.inl ⟨p.symm h1, p.symm h2⟩))
            rw [hm] at this; cases this
          · have : (p.merge x y).rel e.u e.v = true :=
              Partition.rel_merge_eq_true.mpr (Or.inr (Or.inr ⟨h2, h1⟩))
            rw [hm] at this; cases this
        obtain ⟨L₁, f, L₂, h1, h2, h3, h4⟩ :=
          kruskalScan_merge_split es hp'_xy hconn
        rw [merge_merge_comm p x y e.u e.v]
        refine ⟨e :: L₁, f, L₂, by simp [h1], by simp [h2], h3, h4⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have heq_part : p.merge e.u e.v = p.merge x y := by
          rcases Partition.rel_merge_eq_true.mp hm with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hp] at h1; cases h1
          · refine partLe_antisymm (merge_le_of_le_of_rel (partLe_merge_right p x y) hm) ?_
            refine merge_le_of_le_of_rel (partLe_merge_right p e.u e.v) ?_
            exact Partition.rel_merge_eq_true.mpr (Or.inr (Or.inl ⟨p.symm h1, p.symm h2⟩))
          · refine partLe_antisymm (merge_le_of_le_of_rel (partLe_merge_right p x y) hm) ?_
            refine merge_le_of_le_of_rel (partLe_merge_right p e.u e.v) ?_
            exact Partition.rel_merge_eq_true.mpr (Or.inr (Or.inr ⟨h2, h1⟩))
        refine ⟨[], e, kruskalScan (p.merge x y) es, by simp [heq_part], by simp, hxy, ?_⟩
        simp only [List.nil_append, edgePartitionFrom_cons, edgePartitionFrom_nil, heq_part]
        exact Partition.rel_merge_eq_true.mpr (Or.inr (Or.inl ⟨p.refl x, p.refl y⟩))
    · have hm : (p.merge x y).rel e.u e.v = true := partLe_merge_right p x y _ _ hp
      simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hconn' : (edgePartitionFrom p es).rel x y = true := by
        simpa [edgePartitionFrom_cons, Partition.merge_of_rel hp] using hconn
      exact kruskalScan_merge_split es hxy hconn'

/-- Submodularity of a single merge on any weight-sorted list `es`. -/
private theorem kruskalScan_merge_submodular {k : ℕ} :
    ∀ (es : List (WeightedEdge k ℕ)), es.Pairwise (fun a b => a.weight ≤ b.weight) →
      ∀ {p q : Partition k} (x y : Fin k), PartLe p q →
        (edgePartitionFrom p es).rel x y = true →
        totalWeight (kruskalScan q es) - totalWeight (kruskalScan (q.merge x y) es) ≤
          totalWeight (kruskalScan p es) - totalWeight (kruskalScan (p.merge x y) es)
  | [], _, p, q, x, y, hpq, hconn => by simp
  | e :: es, hsort, p, q, x, y, hpq, hconn => by
    obtain ⟨he_le, hes_sort⟩ := List.pairwise_cons.mp hsort
    cases hq_xy : q.rel x y
    · have hp_xy : p.rel x y = false :=
        Bool.eq_false_iff.mpr fun h => by rw [hpq _ _ h] at hq_xy; cases hq_xy
      have hconn_q : (edgePartitionFrom q (e :: es)).rel x y = true :=
        partLe_edgePartitionFrom_mono hpq (e :: es) _ _ hconn
      obtain ⟨Lq1, fq, Lq2, hq1, hq2, hq3, hq4⟩ := kruskalScan_merge_split (e :: es) hq_xy hconn_q
      obtain ⟨Lp1, fp, Lp2, hp1, hp2, hp3, hp4⟩ := kruskalScan_merge_split (e :: es) hp_xy hconn
      have hq_diff : totalWeight (kruskalScan q (e :: es)) -
          totalWeight (kruskalScan (q.merge x y) (e :: es)) = fq.weight := by
        rw [hq1, hq2, totalWeight_append, totalWeight_cons, totalWeight_append]; omega
      have hp_diff : totalWeight (kruskalScan p (e :: es)) -
          totalWeight (kruskalScan (p.merge x y) (e :: es)) = fp.weight := by
        rw [hp1, hp2, totalWeight_append, totalWeight_cons, totalWeight_append]; omega
      rw [hq_diff, hp_diff]
      -- Show `fq.weight ≤ fp.weight`: every edge of `Lp1 ++ [fp]` has weight `≤ fp.weight`,
      -- and `Lp1 ++ [fp]` connects `x, y` over `p`, hence over `q`.
      -- Since `kruskalScan q (e :: es)` is sorted and `Lq1` does NOT connect `x, y` over `q`,
      -- `fq` cannot be strictly heavier than `fp`!
      by_contra hlt
      push Not at hlt
      -- Every edge `g ∈ Lp1 ++ [fp]` has `g.weight ≤ fp.weight < fq.weight`, so `g` appears
      -- before `fq` in `e :: es`, hence in `q`'s prefix before `fq` (`edgePartitionFrom q Lq1`)!
      have hsub_p : (Lp1 ++ [fp]).Sublist (e :: es) :=
        ((List.sublist_append_left (Lp1 ++ [fp]) Lp2).trans (by simp [List.append_assoc])).trans
          (hp1 ▸ kruskalScan_sublist p (e :: es))
      -- Split `e :: es` at `fq` using `kruskalScan_sublist q`:
      have hbefore : ∀ L : List (WeightedEdge k ℕ),
          L.Pairwise (fun a b => a.weight ≤ b.weight) →
          ∀ (r : Partition k), r.rel x y = false →
          (edgePartitionFrom r L).rel x y = true →
          ∀ {M₁ f M₂}, kruskalScan r L = M₁ ++ f :: M₂ →
          (edgePartitionFrom r M₁).rel x y = false →
          ∀ (g : WeightedEdge k ℕ), g ∈ L → g.weight < f.weight →
            (edgePartitionFrom r M₁).rel g.u g.v = true := by
        intro L
        induction L with
        | nil => intro _ _ _ _ _ _ _ _ _ _ hg; cases hg
        | cons a as ihL =>
          intro hLs r hr_xy hr_conn M₁ f M₂ hscan hM₁ g hg hgw
          obtain ⟨ha_le, has_sort⟩ := List.pairwise_cons.mp hLs
          rw [kruskalScan_cons] at hscan
          cases hra : r.rel a.u a.v
          · simp only [hra, Bool.not_false, ↓reduceIte] at hscan
            cases M₁ with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at hscan
              obtain ⟨rfl, _⟩ := hscan
              rcases List.mem_cons.mp hg with rfl | hg'
              · omega
              · have := ha_le g hg'; omega
            | cons m M₁' =>
              simp only [List.cons_append, List.cons.injEq] at hscan
              obtain ⟨rfl, hscan'⟩ := hscan
              rcases List.mem_cons.mp hg with rfl | hg'
              · exact rel_edgePartitionFrom_of_mem r List.mem_cons_self
              · exact ihL has_sort (r.merge a.u a.v)
                  (by
                    refine Bool.eq_false_iff.mpr fun h => ?_
                    have := partLe_edgePartitionFrom_self (r.merge a.u a.v) M₁' x y h
                    rw [← edgePartitionFrom_cons] at this
                    rw [hM₁] at this; cases this)
                  hr_conn hscan' hM₁ g hg' hgw
          · simp only [hra, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hscan
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact partLe_edgePartitionFrom_self r M₁ _ _ hra
            · have hr_conn' : (edgePartitionFrom r as).rel x y = true := by
                simpa [edgePartitionFrom_cons, Partition.merge_of_rel hra] using hr_conn
              exact ihL has_sort r hr_xy hr_conn' hscan hM₁ g hg' hgw
      have hfp_sorted : (Lp1 ++ fp :: Lp2).Pairwise (fun a b => a.weight ≤ b.weight) :=
        hp1 ▸ hsort.sublist (kruskalScan_sublist p (e :: es))
      have hLp_lt : ∀ g ∈ Lp1 ++ [fp], g.weight < fq.weight := by
        intro g hg
        rcases List.mem_append.mp hg with hg1 | hg2
        · have hle_g : g.weight ≤ fp.weight := by
            have := List.pairwise_append.mp hfp_sorted
            exact this.2.2 g hg1 fp List.mem_cons_self
          omega
        · rw [List.mem_singleton.mp hg2]; exact hlt
      have hLp_rel_q : ∀ g ∈ Lp1 ++ [fp], (edgePartitionFrom q Lq1).rel g.u g.v = true :=
        fun g hg => hbefore (e :: es) hsort q hq_xy hconn_q hq1 hq3 g (hsub_p.subset hg)
          (hLp_lt g hg)
      have hfold_le : PartLe (edgePartitionFrom p (Lp1 ++ [fp])) (edgePartitionFrom q Lq1) :=
        partLe_edgePartitionFrom_of_forall
          (partLe_trans hpq (partLe_edgePartitionFrom_self q Lq1)) hLp_rel_q
      have hxy_true := hfold_le x y hp4
      rw [hq3] at hxy_true
      cases hxy_true
    · rw [Partition.merge_of_rel hq_xy, Nat.sub_self]
      exact Nat.zero_le _

/-- `sortedTerminalEdges δ R` connects all terminal indices when `0 < R.length`. -/
private theorem rel_edgePartitionFrom_sortedTerminalEdges (δ : α → α → ℕ) (R : List α)
    (p : Partition R.length) (x y : Fin R.length) :
    (edgePartitionFrom p (sortedTerminalEdges δ R)).rel x y = true := by
  rw [sortedTerminalEdges, Perm.edgePartitionFrom_eq (sortEdges_perm _) p]
  exact rel_edgePartitionFrom_of_mem p
    (e := ⟨x, y, terminalCost δ R x y⟩) (mem_completeEdges.mpr rfl)

/-- `mstCost` is antitone in the partition refinement order. -/
private theorem mstCost_le_of_partLe (δ : α → α → ℕ) (R : List α) {p q : Partition R.length}
    (h : PartLe p q) : mstCost δ R q ≤ mstCost δ R p :=
  totalWeight_kruskalScan_le_of_partLe (sortedTerminalEdges δ R) h

/-- Submodularity of `save` for a 3-star under partition refinement. -/
theorem save_le_of_partLe (δ : α → α → ℕ) (R : List α) {p q : Partition R.length}
    (h : ∀ x y, p.rel x y = true → q.rel x y = true) (s : ThreeStarIdx R.length α) :
    save δ R q s ≤ save δ R p s := by
  have h1 := kruskalScan_merge_submodular (sortedTerminalEdges δ R) (sortEdges_sorted _) s.a s.b h
    (rel_edgePartitionFrom_sortedTerminalEdges δ R p s.a s.b)
  have h2 := kruskalScan_merge_submodular (sortedTerminalEdges δ R) (sortEdges_sorted _) s.b s.c
    (partLe_merge_mono h s.a s.b)
    (rel_edgePartitionFrom_sortedTerminalEdges δ R (p.merge s.a s.b) s.b s.c)
  have hm1 := mstCost_le_of_partLe δ R (partLe_merge_right p s.a s.b)
  have hm2 := mstCost_le_of_partLe δ R (partLe_merge_right (p.merge s.a s.b) s.b s.c)
  have hq1 := mstCost_le_of_partLe δ R (partLe_merge_right q s.a s.b)
  have hq2 := mstCost_le_of_partLe δ R (partLe_merge_right (q.merge s.a s.b) s.b s.c)
  change mstCost δ R q - mstCost δ R (q.merge s.a s.b) ≤
    mstCost δ R p - mstCost δ R (p.merge s.a s.b) at h1
  change mstCost δ R (q.merge s.a s.b) - mstCost δ R ((q.merge s.a s.b).merge s.b s.c) ≤
    mstCost δ R (p.merge s.a s.b) - mstCost δ R ((p.merge s.a s.b).merge s.b s.c) at h2
  simp only [save, ThreeStarIdx.contract]
  omega

/-- Single-merge save is bounded by the direct edge weight `δ R[u] R[v]`. -/
private theorem mstCost_sub_merge_le (δ : α → α → ℕ) (R : List α) (p : Partition R.length)
    (u v : Fin R.length) :
    mstCost δ R p - mstCost δ R (p.merge u v) ≤ δ R[u] R[v] := by
  cases huv : p.rel u v
  · let T' := kruskalScan (p.merge u v) (sortedTerminalEdges δ R)
    let e0 : WeightedEdge R.length ℕ := ⟨u, v, δ R[u] R[v]⟩
    have he0_sorted : e0 ∈ sortedTerminalEdges δ R :=
      (sortEdges_perm _).mem_iff.mpr (mem_completeEdges.mpr rfl)
    have he0_not_T' : e0 ∉ T' := by
      intro hmem
      have hacyc := kruskalScan_isAcyclicFrom (p.merge u v) (sortedTerminalEdges δ R)
      have hperm := List.perm_cons_erase hmem
      have hfalse := (isAcyclicFrom_cons.mp ((Perm.isAcyclicFrom_iff hperm).mp hacyc)).1
      have htrue : (p.merge u v).rel u v = true :=
        Partition.rel_merge_eq_true.mpr (Or.inr (Or.inl ⟨p.refl u, p.refl v⟩))
      rw [htrue] at hfalse; cases hfalse
    have hsub : (e0 :: T').Subperm (sortedTerminalEdges δ R) := by
      have hT'_sub := kruskalScan_sublist (p.merge u v) (sortedTerminalEdges δ R)
      have hperm_s : (sortedTerminalEdges δ R).Perm (e0 :: (sortedTerminalEdges δ R).erase e0) :=
        List.perm_cons_erase he0_sorted
      obtain ⟨l, hl_perm, hl_sub⟩ := hT'_sub.subperm.trans hperm_s.subperm
      have he0_not_l : e0 ∉ l := fun h => he0_not_T' (hl_perm.mem_iff.mp h)
      have hl_sub' : l.Sublist ((sortedTerminalEdges δ R).erase e0) := by
        cases hl_sub with
        | cons _ hs => exact hs
        | cons_cons _ _ => exact absurd List.mem_cons_self he0_not_l
      exact List.Subperm.trans ⟨e0 :: l, hl_perm.cons e0, hl_sub'.cons_cons e0⟩
        hperm_s.symm.subperm
    have hacyc : IsAcyclicFrom p (e0 :: T') :=
      isAcyclicFrom_cons.mpr ⟨huv, kruskalScan_isAcyclicFrom (p.merge u v) _⟩
    have hpart : edgePartitionFrom p (e0 :: T') =
        edgePartitionFrom p (sortedTerminalEdges δ R) := by
      ext a b
      rw [edgePartitionFrom_cons, edgePartitionFrom_kruskalScan,
        rel_edgePartitionFrom_sortedTerminalEdges, rel_edgePartitionFrom_sortedTerminalEdges]
    have hle := totalWeight_kruskalScan_le p (sortEdges_sorted _) ⟨hsub, hacyc, hpart⟩
    simp only [mstCost, totalWeight_cons] at hle ⊢
    change totalWeight (kruskalScan p (sortedTerminalEdges δ R)) ≤
      δ R[u] R[v] + totalWeight (kruskalScan (p.merge u v) (sortedTerminalEdges δ R)) at hle
    omega
  · rw [Partition.merge_of_rel huv, Nat.sub_self]; exact Nat.zero_le _

/-- Every degenerate 3-star (with at least two equal terminal indices) has `win = 0`. -/
private theorem win_eq_zero_of_dup {δ : α → α → ℕ} (hsymm : ∀ x y, δ x y = δ y x)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) (R : List α) (p : Partition R.length)
    {s : ThreeStarIdx R.length α} (hdup : s.a = s.b ∨ s.b = s.c ∨ s.a = s.c) :
    win δ R p s = 0 := by
  have hbound : ∀ u v : Fin R.length,
      mstCost δ R p - mstCost δ R (p.merge u v) ≤ δ s.center R[u] + δ s.center R[v] := by
    intro u v
    have h1 := mstCost_sub_merge_le δ R p u v
    have h2 := htri R[u] s.center R[v]
    rw [hsymm R[u] s.center] at h2
    omega
  have hsave_le : save δ R p s ≤ s.cost δ R := by
    simp only [save, ThreeStarIdx.contract, ThreeStarIdx.cost]
    rcases hdup with hab | hbc | hac
    · have hmerge : (p.merge s.a s.b).merge s.b s.c = p.merge s.b s.c := by
        rw [hab, Partition.merge_self]
      rw [hmerge]; have := hbound s.b s.c; omega
    · have hmerge : (p.merge s.a s.b).merge s.b s.c = p.merge s.a s.b := by
        rw [hbc, Partition.merge_self]
      rw [hmerge]; have := hbound s.a s.b; omega
    · have hcomm : (p.merge s.a s.b).merge s.b s.c = p.merge s.a s.b := by
        rw [← hac]
        exact Partition.merge_of_rel (Partition.rel_merge_eq_true.mpr
          (Or.inr (Or.inr ⟨p.refl _, p.refl _⟩)))
      rw [hcomm]; have := hbound s.a s.b; omega
  simp only [win]
  omega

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
  have hrel : ∀ (a b c x y : Fin k),
      (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      ((p.merge a b).merge b c).rel x y = true := by
    intro a b c x y hx hy
    let q := (p.merge a b).merge b c
    have hab : q.rel a b = true :=
      Partition.rel_merge_eq_true.mpr (Or.inl
        (Partition.rel_merge_eq_true.mpr (Or.inr (Or.inl ⟨p.refl a, p.refl b⟩))))
    have hbc : q.rel b c = true :=
      Partition.rel_merge_eq_true.mpr (Or.inr (Or.inl ⟨Partition.refl _ b, Partition.refl _ c⟩))
    have hto : ∀ z, (z = a ∨ z = b ∨ z = c) → q.rel z b = true := by
      rintro z (rfl | rfl | rfl)
      · exact hab
      · exact q.refl z
      · exact q.symm hbc
    exact q.trans (hto x hx) (q.symm (hto y hy))
  have hle : ∀ (u₁ v₁ w₁ u₂ v₂ w₂ : Fin k),
      (∀ x, (x = u₁ ∨ x = v₁ ∨ x = w₁) → (x = u₂ ∨ x = v₂ ∨ x = w₂)) →
      PartLe ((p.merge u₁ v₁).merge v₁ w₁) ((p.merge u₂ v₂).merge v₂ w₂) := by
    intro u₁ v₁ w₁ u₂ v₂ w₂ h
    exact merge_le_of_le_of_rel (merge_le_of_le_of_rel
      (partLe_trans (partLe_merge_right p u₂ v₂) (partLe_merge_right _ v₂ w₂))
      (hrel u₂ v₂ w₂ u₁ v₁ (h u₁ (Or.inl rfl)) (h v₁ (Or.inr (Or.inl rfl)))))
      (hrel u₂ v₂ w₂ v₁ w₁ (h v₁ (Or.inr (Or.inl rfl))) (h w₁ (Or.inr (Or.inr rfl))))
  exact partLe_antisymm (hle a₁ b₁ c₁ a₂ b₂ c₂ h12) (hle a₂ b₂ c₂ a₁ b₁ c₁ h21)

/-- Contracting a 3-star depends only on the unordered set of its three indices. -/
private theorem contract_perm_abc {k : ℕ} (p : Partition k) (a b c : Fin k) :
    (p.merge a b).merge b c = (p.merge a c).merge c b ∧
    (p.merge a b).merge b c = (p.merge b c).merge c a :=
  ⟨contract_eq_of_subset p (fun _ => by tauto) (fun _ => by tauto),
   contract_eq_of_subset p (fun _ => by tauto) (fun _ => by tauto)⟩

/-- Helper: `contractAll` commutes with `Partition.merge`. -/
private theorem contractAll_merge {k : ℕ} (p : Partition k) (x y : Fin k)
    (Z : List (ThreeStarIdx k α)) :
    ThreeStarIdx.contractAll (p.merge x y) Z = (ThreeStarIdx.contractAll p Z).merge x y := by
  induction Z generalizing p with
  | nil => rfl
  | cons z Z ih =>
    simp only [ThreeStarIdx.contractAll, List.foldl_cons, ThreeStarIdx.contract]
    rw [merge_merge_comm p x y z.a z.b, merge_merge_comm (p.merge z.a z.b) x y z.b z.c]
    exact ih _

private theorem contractAll_perm {k : ℕ} {Z₁ Z₂ : List (ThreeStarIdx k α)} (h : Z₁.Perm Z₂)
    (p : Partition k) : ThreeStarIdx.contractAll p Z₁ = ThreeStarIdx.contractAll p Z₂ := by
  induction h generalizing p with
  | nil => rfl
  | cons z _ ih => exact ih _
  | swap z₁ z₂ Z =>
    simp only [ThreeStarIdx.contractAll, List.foldl_cons, ThreeStarIdx.contract]
    have hc : (((p.merge z₂.a z₂.b).merge z₂.b z₂.c).merge z₁.a z₁.b).merge z₁.b z₁.c =
        (((p.merge z₁.a z₁.b).merge z₁.b z₁.c).merge z₂.a z₂.b).merge z₂.b z₂.c := by
      rw [merge_merge_comm ((p.merge z₂.a z₂.b).merge z₂.b z₂.c) z₁.a z₁.b z₁.b z₁.c]
      rw [merge_merge_comm (p.merge z₂.a z₂.b) z₂.b z₂.c z₁.b z₁.c]
      rw [merge_merge_comm p z₂.a z₂.b z₁.b z₁.c]
      rw [merge_merge_comm ((p.merge z₁.b z₁.c).merge z₂.a z₂.b) z₂.b z₂.c z₁.a z₁.b]
      rw [merge_merge_comm (p.merge z₁.b z₁.c) z₂.a z₂.b z₁.a z₁.b]
      rw [merge_merge_comm p z₁.b z₁.c z₁.a z₁.b]
    rw [hc]
  | trans _ _ ih1 ih2 => exact (ih1 p).trans (ih2 p)

private theorem partLe_contractAll_self {k : ℕ} (p : Partition k) (Z : List (ThreeStarIdx k α)) :
    PartLe p (ThreeStarIdx.contractAll p Z) := by
  induction Z generalizing p with
  | nil => exact partLe_refl p
  | cons z Z ih =>
    exact partLe_trans (partLe_trans (partLe_merge_right p z.a z.b) (partLe_merge_right _ z.b z.c))
      (ih _)

private theorem partLe_contractAll_mono {k : ℕ} {p q : Partition k} (h : PartLe p q)
    (Z : List (ThreeStarIdx k α)) :
    PartLe (ThreeStarIdx.contractAll p Z) (ThreeStarIdx.contractAll q Z) := by
  induction Z generalizing p q with
  | nil => exact h
  | cons z Z ih => exact ih (partLe_merge_mono (partLe_merge_mono h z.a z.b) z.b z.c)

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
  · -- `p.rel x y = false`, so merging `(x, y)` deletes a unique edge `f*` from `T_p`.
    have hconn_xy := rel_edgePartitionFrom_sortedTerminalEdges δ R p x y
    obtain ⟨L₁, f, L₂, hTp, hTp', hL1_false, hL1f_true⟩ :=
      kruskalScan_merge_split (sortedTerminalEdges δ R) hxy hconn_xy
    have hΔ : mstCost δ R p - mstCost δ R (p.merge x y) = f.weight := by
      simp only [mstCost, hTp, hTp', totalWeight_append, totalWeight_cons]; omega
    -- Define the 2-component cut partition `Q := edgePartitionFrom p (L₁ ++ L₂)`.
    let Q := edgePartitionFrom p (L₁ ++ L₂)
    have hQ_merge_one : (Q.merge x y).numComponents = 1 := by
      have hqm : Q.merge x y = edgePartitionFrom (p.merge x y) (L₁ ++ L₂) :=
        (edgePartitionFrom_merge p x y (L₁ ++ L₂)).symm
      rw [hqm, ← hTp', edgePartitionFrom_kruskalScan]
      have hpos : 0 < R.length := x.pos
      have hall : ∀ a b : Fin R.length,
          (edgePartitionFrom (p.merge x y) (sortedTerminalEdges δ R)).rel a b = true :=
        rel_edgePartitionFrom_sortedTerminalEdges δ R (p.merge x y)
      have hcomp : (edgePartitionFrom (p.merge x y) (sortedTerminalEdges δ R)).components =
          {(edgePartitionFrom (p.merge x y) (sortedTerminalEdges δ R)).classOf ⟨0, hpos⟩} := by
        ext c
        simp only [Partition.mem_components, Finset.mem_singleton]
        exact ⟨fun ⟨a, ha⟩ => ha.symm.trans (Partition.classOf_eq_iff.mpr (hall a _)),
          fun hc => ⟨⟨0, hpos⟩, hc.symm⟩⟩
      rw [Partition.numComponents, hcomp, Finset.card_singleton]
    have hQ_xy : Q.rel x y = false := by
      refine Bool.eq_false_iff.mpr fun h => ?_
      have hacyc_p := kruskalScan_isAcyclicFrom p (sortedTerminalEdges δ R)
      rw [IsAcyclicFrom, edgePartitionFrom_kruskalScan, hTp] at hacyc_p
      have hpart_one : (edgePartitionFrom p (sortedTerminalEdges δ R)).numComponents = 1 :=
        numComponents_eq_one_of_forall_rel x.pos (rel_edgePartitionFrom_sortedTerminalEdges δ R p)
      have hQ_eq : (edgePartitionFrom p (L₁ ++ L₂)).numComponents = 1 := by
        change Q.numComponents = 1
        rw [← Partition.numComponents_merge_of_rel h]
        exact hQ_merge_one
      have hle_Q := numComponents_le_edgePartitionFrom_add_length p (L₁ ++ L₂)
      simp only [List.length_append, List.length_cons, hpart_one, hQ_eq] at hacyc_p hle_Q
      omega
    have hQ_two : Q.numComponents = 2 := by
      have hm := Partition.numComponents_merge_of_not_rel hQ_xy
      omega
    have hQ_cover : ∀ a : Fin R.length, Q.rel a x = true ∨ Q.rel a y = true := by
      intro a
      have hall_m : ∀ b c : Fin R.length, (Q.merge x y).rel b c = true := fun b c =>
        Partition.classOf_eq_iff.mp (Finset.card_le_one.mp hQ_merge_one.le _
          ((Q.merge x y).classOf_mem_components b) _ ((Q.merge x y).classOf_mem_components c))
      have hax := hall_m a x
      rcases Partition.rel_merge_eq_true.mp hax with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inl h1
      · exact Or.inr h1
    -- For every 3-star `z`, orient its 3 indices as `(u, v, w)` with `Q.rel u v = true`.
    let orient (z : ThreeStarIdx R.length α) : Fin R.length × Fin R.length × Fin R.length :=
      if Q.rel z.a z.b then (z.a, z.b, z.c)
      else if Q.rel z.b z.c then (z.b, z.c, z.a)
      else (z.a, z.c, z.b)
    have horient_same : ∀ z : ThreeStarIdx R.length α,
        Q.rel (orient z).1 (orient z).2.1 = true := by
      intro z
      simp only [orient]
      split_ifs with h1 h2
      · exact h1
      · exact h2
      · rcases hQ_cover z.a with hax | hay <;> rcases hQ_cover z.b with hbx | hby <;>
          rcases hQ_cover z.c with hcx | hcy
        · exact absurd (Q.trans hax (Q.symm hbx)) h1
        · exact absurd (Q.trans hax (Q.symm hbx)) h1
        · exact Q.trans hax (Q.symm hcx)
        · exact absurd (Q.trans hby (Q.symm hcy)) h2
        · exact absurd (Q.trans hbx (Q.symm hcx)) h2
        · exact Q.trans hay (Q.symm hcy)
        · exact absurd (Q.trans hay (Q.symm hby)) h1
        · exact absurd (Q.trans hay (Q.symm hby)) h1
    have horient_contract : ∀ (q : Partition R.length) (z : ThreeStarIdx R.length α),
        ThreeStarIdx.contract q z = (q.merge (orient z).1 (orient z).2.1).merge
          (orient z).2.1 (orient z).2.2 := by
      intro q z
      simp only [orient, ThreeStarIdx.contract]
      split_ifs with h1 h2
      · rfl
      · exact (contract_perm_abc q z.a z.b z.c).2
      · exact (contract_perm_abc q z.a z.b z.c).1
    -- Build `sameEdges` (all `Q`-internal edges of `Z`, weight `0`) and `crossEdges` (only edges
    -- of `Z` crossing the 2-component cut `Q`, weight `1`), then scan `sameEdges ++ crossEdges`.
    let f1 (z : ThreeStarIdx R.length α) : WeightedEdge R.length ℕ :=
      ⟨(orient z).1, (orient z).2.1, 0⟩
    let f2 (z : ThreeStarIdx R.length α) : WeightedEdge R.length ℕ :=
      ⟨(orient z).2.1, (orient z).2.2, 0⟩
    let f3 (z : ThreeStarIdx R.length α) : WeightedEdge R.length ℕ :=
      ⟨(orient z).2.1, (orient z).2.2, 1⟩
    let isSame2 (z : ThreeStarIdx R.length α) : Bool := Q.rel (orient z).2.1 (orient z).2.2
    let sameEdges : List (WeightedEdge R.length ℕ) :=
      Z.map f1 ++ (Z.filter isSame2).map f2
    let crossEdges : List (WeightedEdge R.length ℕ) :=
      (Z.filter fun z => !isSame2 z).map f3
    have hZ_eq_edges : edgePartitionFrom p (sameEdges ++ crossEdges) =
        ThreeStarIdx.contractAll p Z := by
      have hpull : ∀ (r : Partition R.length) (A B : List (WeightedEdge R.length ℕ))
          (e : WeightedEdge R.length ℕ),
          edgePartitionFrom r (A ++ e :: B) = edgePartitionFrom (r.merge e.u e.v) (A ++ B) := by
        intro r A B e
        rw [edgePartitionFrom_append, edgePartitionFrom_cons, ← edgePartitionFrom_merge,
          ← edgePartitionFrom_append]
      have haux : ∀ (L : List (ThreeStarIdx R.length α)) (q : Partition R.length),
          edgePartitionFrom q
            ((L.map f1 ++ (L.filter isSame2).map f2) ++ (L.filter fun z => !isSame2 z).map f3) =
          ThreeStarIdx.contractAll q L := by
        intro L
        induction L with
        | nil => intro q; rfl
        | cons z L ihL =>
          intro q
          cases hP : isSame2 z
          · simp only [List.map_cons, List.filter_cons, hP, Bool.not_false, Bool.false_eq_true,
              ↓reduceIte, List.cons_append, edgePartitionFrom_cons,
              ThreeStarIdx.contractAll, List.foldl_cons]
            rw [hpull, ← horient_contract q z]
            exact ihL _
          · simp only [List.map_cons, List.filter_cons, hP, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, List.cons_append, edgePartitionFrom_cons,
              ThreeStarIdx.contractAll, List.foldl_cons]
            rw [List.append_assoc, List.cons_append, hpull, ← List.append_assoc,
              ← horient_contract q z]
            exact ihL _
      exact haux Z p
    have hZ_xy : (edgePartitionFrom p (sameEdges ++ crossEdges)).rel x y = true := by
      rw [hZ_eq_edges]
      exact rel_eq_true_of_numComponents_eq_one hZconn x y
    obtain ⟨S₁, g, S₂, hS, hS', hS1_false, hS1g_true⟩ :=
      kruskalScan_merge_split (sameEdges ++ crossEdges) hxy hZ_xy
    have hsame_prop : ∀ e ∈ sameEdges, e.weight = 0 ∧ Q.rel e.u e.v = true := by
      intro e he
      rcases List.mem_append.mp he with h1 | h2
      · obtain ⟨z, _, rfl⟩ := List.mem_map.mp h1
        exact ⟨rfl, horient_same z⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h2
        exact ⟨rfl, (List.mem_filter.mp hz).2⟩
    have hcross_prop : ∀ e ∈ crossEdges,
        e.weight = 1 ∧ ∃ z ∈ Z, Q.rel (orient z).2.1 (orient z).2.2 = false ∧ f3 z = e := by
      intro e he
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
      obtain ⟨hzZ, hzP⟩ := List.mem_filter.mp hz
      exact ⟨rfl, z, hzZ, Bool.not_eq_true' _ |>.mp hzP, rfl⟩
    have hg_mem : g ∈ crossEdges := by
      have hg_in := (kruskalScan_sublist p (sameEdges ++ crossEdges)).subset
        (hS ▸ List.mem_append_right _ List.mem_cons_self)
      rcases List.mem_append.mp hg_in with hgs | hgc
      · have hS1g_le : PartLe (edgePartitionFrom p (S₁ ++ [g])) Q := by
          have hsub : (S₁ ++ [g]).Sublist (sameEdges ++ crossEdges) :=
            ((List.sublist_append_left (S₁ ++ [g]) S₂).trans (by simp [List.append_assoc])).trans
              (hS ▸ kruskalScan_sublist p _)
          have hgw : g.weight = 0 := (hsame_prop g hgs).1
          have hsort_sc : (sameEdges ++ crossEdges).Pairwise (fun a b => a.weight ≤ b.weight) := by
            refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
            · exact List.pairwise_iff_getElem.mpr fun i j hi hj _ => by
                have hi' := (hsame_prop _ (List.getElem_mem hi)).1
                have hj' := (hsame_prop _ (List.getElem_mem hj)).1
                omega
            · exact List.pairwise_iff_getElem.mpr fun i j hi hj _ => by
                have hi' := (hcross_prop _ (List.getElem_mem hi)).1
                have hj' := (hcross_prop _ (List.getElem_mem hj)).1
                omega
            · intro a ha b hb
              rw [(hsame_prop a ha).1, (hcross_prop b hb).1]
              exact Nat.zero_le 1
          have hS1g_pw := hsort_sc.sublist hsub
          have hall0 : ∀ e ∈ S₁ ++ [g], Q.rel e.u e.v = true := by
            intro e he
            have hew : e.weight = 0 := by
              rcases List.mem_append.mp he with he1 | he2
              · have := (List.pairwise_append.mp hS1g_pw).2.2 e he1 g List.mem_cons_self
                omega
              · rw [List.mem_singleton.mp he2]; exact hgw
            rcases List.mem_append.mp (hsub.subset he) with hs | hc
            · exact (hsame_prop e hs).2
            · have := (hcross_prop e hc).1; omega
          exact partLe_edgePartitionFrom_of_forall
            (partLe_edgePartitionFrom_self p (L₁ ++ L₂)) hall0
        have hfalse := hS1g_le x y hS1g_true
        rw [hQ_xy] at hfalse; cases hfalse
      · exact hgc
    obtain ⟨_, z, hzZ, hvw_Q, hzg⟩ := hcross_prop g hg_mem
    let u := (orient z).1
    let v := (orient z).2.1
    let w := (orient z).2.2
    have huv_Q : Q.rel u v = true := horient_same z
    -- Key MST weight bound: `f.weight ≤ mstCost (p.merge u v) - mstCost (contract p z)`.
    have hf_le : f.weight ≤
        mstCost δ R (p.merge u v) - mstCost δ R ((p.merge u v).merge v w) := by
      let p' := p.merge u v
      have hp'Q : PartLe p' Q :=
        merge_le_of_le_of_rel (partLe_edgePartitionFrom_self p (L₁ ++ L₂)) huv_Q
      have hp'_vw : p'.rel v w = false :=
        Bool.eq_false_iff.mpr fun h => by rw [hp'Q _ _ h] at hvw_Q; cases hvw_Q
      obtain ⟨M₁, e_vw, M₂, hTp'_scan, hTp''_scan, _, hM1e_true⟩ :=
        kruskalScan_merge_split (sortedTerminalEdges δ R) hp'_vw
          (rel_edgePartitionFrom_sortedTerminalEdges δ R p' v w)
      have hM_diff : mstCost δ R p' - mstCost δ R (p'.merge v w) = e_vw.weight := by
        simp only [mstCost, hTp'_scan, hTp''_scan, totalWeight_append, totalWeight_cons]; omega
      rw [hM_diff]
      have hM_sub_L : (M₁ ++ [e_vw]).Sublist (L₁ ++ f :: L₂) := by
        have h1 : (M₁ ++ [e_vw]).Sublist (M₁ ++ e_vw :: M₂) :=
          (List.sublist_append_left (M₁ ++ [e_vw]) M₂).trans (by simp [List.append_assoc])
        have h2 : (M₁ ++ e_vw :: M₂).Sublist (L₁ ++ f :: L₂) :=
          hTp'_scan ▸ hTp ▸ kruskalScan_sublist_of_partLe (sortedTerminalEdges δ R)
            (partLe_merge_right p u v)
        exact h1.trans h2
      have hf_in_M : f ∈ M₁ ++ [e_vw] := by
        by_contra hf_not
        have hall_Q : ∀ e' ∈ M₁ ++ [e_vw], Q.rel e'.u e'.v = true := by
          intro e' he'
          have hmem_L : e' ∈ L₁ ++ L₂ := by
            rcases List.mem_append.mp (hM_sub_L.subset he') with h1 | h2
            · exact List.mem_append_left _ h1
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact absurd he' hf_not
              · exact List.mem_append_right _ h2'
          exact rel_edgePartitionFrom_of_mem p hmem_L
        have hvw_true := partLe_edgePartitionFrom_of_forall hp'Q hall_Q v w hM1e_true
        rw [hvw_Q] at hvw_true; cases hvw_true
      have hM_pw : (M₁ ++ e_vw :: M₂).Pairwise (fun a b => a.weight ≤ b.weight) :=
        hTp'_scan ▸ (sortEdges_sorted _).sublist (kruskalScan_sublist p' _)
      rcases List.mem_append.mp hf_in_M with h1 | h2
      · exact (List.pairwise_append.mp hM_pw).2.2 f h1 e_vw List.mem_cons_self
      · rw [List.mem_singleton.mp h2]
    -- Deleting `z` from `Z` leaves `R_part := contractAll (p.merge x y) (Z.erase z)` whose merge
    -- with `(u, v)` has `1` component.
    let R_part := ThreeStarIdx.contractAll (p.merge x y) (Z.erase z)
    have hR_merge_one : (R_part.merge u v).numComponents = 1 := by
      have hg_not_S : g ∉ S₁ ++ S₂ := by
        intro hmem
        have hacyc := kruskalScan_isAcyclicFrom p (sameEdges ++ crossEdges)
        rw [hS] at hacyc
        have hperm1 : (S₁ ++ g :: S₂).Perm (g :: (S₁ ++ S₂)) := List.perm_middle
        have hperm2 : (S₁ ++ S₂).Perm (g :: (S₁ ++ S₂).erase g) := List.perm_cons_erase hmem
        have hacyc2 := (Perm.isAcyclicFrom_iff (hperm1.trans (hperm2.cons g))).mp hacyc
        have hfalse := (isAcyclicFrom_cons.mp (isAcyclicFrom_cons.mp hacyc2).2).1
        have htrue : (p.merge g.u g.v).rel g.u g.v = true :=
          Partition.rel_merge_eq_true.mpr (Or.inr (Or.inl ⟨p.refl _, p.refl _⟩))
        rw [htrue] at hfalse; cases hfalse
      have hrel_erase : ∀ z' ∈ Z.erase z,
          R_part.rel (orient z').1 (orient z').2.1 = true ∧
          R_part.rel (orient z').2.1 (orient z').2.2 = true := by
        intro z' hz'
        have hperm := List.perm_cons_erase hz'
        have heq : R_part =
            ThreeStarIdx.contractAll (ThreeStarIdx.contract (p.merge x y) z')
              ((Z.erase z).erase z') := by
          change ThreeStarIdx.contractAll (p.merge x y) (Z.erase z) = _
          rw [contractAll_perm hperm (p.merge x y)]
          rfl
        have hle := partLe_contractAll_self (ThreeStarIdx.contract (p.merge x y) z')
          ((Z.erase z).erase z')
        rw [← heq] at hle
        rw [horient_contract] at hle
        refine ⟨hle _ _ ?_, hle _ _ ?_⟩
        · exact Partition.rel_merge_eq_true.mpr (Or.inl
            (Partition.rel_merge_eq_true.mpr (Or.inr (Or.inl
              ⟨Partition.refl _ _, Partition.refl _ _⟩))))
        · exact Partition.rel_merge_eq_true.mpr (Or.inr (Or.inl
            ⟨Partition.refl _ _, Partition.refl _ _⟩))
      have hall_S : ∀ e ∈ S₁ ++ S₂, (R_part.merge u v).rel e.u e.v = true := by
        intro e he
        have he_in : e ∈ sameEdges ++ crossEdges :=
          (kruskalScan_sublist (p.merge x y) (sameEdges ++ crossEdges)).subset (hS' ▸ he)
        rcases List.mem_append.mp he_in with hs | hc
        · rcases List.mem_append.mp hs with hs1 | hs2
          · obtain ⟨z', hz'Z, rfl⟩ := List.mem_map.mp hs1
            by_cases hzz' : z' = z
            · subst hzz'
              exact Partition.rel_merge_eq_true.mpr
                (Or.inr (Or.inl ⟨R_part.refl _, R_part.refl _⟩))
            · exact partLe_merge_right R_part u v _ _
                (hrel_erase z' ((List.mem_erase_of_ne hzz').mpr hz'Z)).1
          · obtain ⟨z', hz'f, rfl⟩ := List.mem_map.mp hs2
            obtain ⟨hz'Z, hz'Q⟩ := List.mem_filter.mp hz'f
            have hzz' : z' ≠ z := fun h => by
              subst h; simp only [isSame2] at hz'Q; rw [hvw_Q] at hz'Q; cases hz'Q
            exact partLe_merge_right R_part u v _ _
              (hrel_erase z' ((List.mem_erase_of_ne hzz').mpr hz'Z)).2
        · obtain ⟨_, z', hz'Z, _, hfz'⟩ := hcross_prop e hc
          have hzz' : z' ≠ z := fun h => by
            subst h; rw [← hfz', hzg] at he; exact hg_not_S he
          rw [← hfz']
          exact partLe_merge_right R_part u v _ _
            (hrel_erase z' ((List.mem_erase_of_ne hzz').mpr hz'Z)).2
      have hle_R : PartLe (edgePartitionFrom (p.merge x y) (S₁ ++ S₂)) (R_part.merge u v) :=
        partLe_edgePartitionFrom_of_forall
          (partLe_trans (partLe_contractAll_self (p.merge x y) (Z.erase z))
            (partLe_merge_right R_part u v))
          hall_S
      have hS_one : (edgePartitionFrom (p.merge x y) (S₁ ++ S₂)).numComponents = 1 := by
        rw [← hS', edgePartitionFrom_kruskalScan, edgePartitionFrom_merge, hZ_eq_edges]
        exact numComponents_eq_one_of_forall_rel x.pos fun a b =>
          partLe_merge_right _ x y a b (rel_eq_true_of_numComponents_eq_one hZconn a b)
      exact numComponents_eq_one_of_forall_rel x.pos fun a b =>
        hle_R a b (rel_eq_true_of_numComponents_eq_one hS_one a b)
    have hcost_Z : (Z.map (ThreeStarIdx.cost δ R)).sum =
        z.cost δ R + ((Z.erase z).map (ThreeStarIdx.cost δ R)).sum := by
      have hperm := (List.perm_cons_erase hzZ).map (ThreeStarIdx.cost δ R)
      simpa using hperm.sum_eq
    have hsave_split : save δ R p z =
        (mstCost δ R p - mstCost δ R (p.merge u v)) +
        (mstCost δ R (p.merge u v) - mstCost δ R ((p.merge u v).merge v w)) := by
      have hm1 := mstCost_le_of_partLe δ R (partLe_merge_right p u v)
      have hm2 := mstCost_le_of_partLe δ R (partLe_merge_right (p.merge u v) v w)
      simp only [save, horient_contract p z]
      change mstCost δ R p - mstCost δ R ((p.merge u v).merge v w) = _
      omega
    -- Split on whether `R_part` already merges `(u, v)`.
    cases hRuv : R_part.rel u v
    · -- `R_part` has 2 components separated by `(u, v)`: repair with a single 2-star from `T_p`.
      have hp_uv : p.rel u v = false := by
        refine Bool.eq_false_iff.mpr fun h => ?_
        have hpR : PartLe p R_part :=
          partLe_trans (partLe_merge_right p x y) (partLe_contractAll_self (p.merge x y) _)
        rw [hpR u v h] at hRuv; cases hRuv
      obtain ⟨K₁, e_uv, K₂, hTp_K, hTp'_K, _, hK1e_true⟩ :=
        kruskalScan_merge_split (sortedTerminalEdges δ R) hp_uv
          (rel_edgePartitionFrom_sortedTerminalEdges δ R p u v)
      have hK_diff : mstCost δ R p - mstCost δ R (p.merge u v) = e_uv.weight := by
        simp only [mstCost, hTp_K, hTp'_K, totalWeight_append, totalWeight_cons]; omega
      have hex_e : ∃ e ∈ K₁ ++ [e_uv], R_part.rel e.u e.v = false := by
        by_contra h
        push Not at h
        have hall : ∀ e ∈ K₁ ++ [e_uv], R_part.rel e.u e.v = true := fun e he =>
          Bool.eq_true_of_not_eq_false (h e he)
        have hpR : PartLe p R_part :=
          partLe_trans (partLe_merge_right p x y) (partLe_contractAll_self (p.merge x y) _)
        have htrue := partLe_edgePartitionFrom_of_forall hpR hall u v hK1e_true
        rw [hRuv] at htrue; cases htrue
      obtain ⟨e, heK, heR⟩ := hex_e
      let Z₁ := twoStarIdx R e.u e.v :: Z.erase z
      refine ⟨Z₁, ?_, ?_, Or.inr ⟨z, hzZ, ?_⟩⟩
      · change (ThreeStarIdx.contractAll
            (ThreeStarIdx.contract (p.merge x y) (twoStarIdx R e.u e.v))
            (Z.erase z)).numComponents = 1
        rw [contract_twoStarIdx, contractAll_merge]
        have hnc_R : R_part.numComponents = 2 := by
          have := Partition.numComponents_merge_of_not_rel hRuv
          omega
        have hnc_e := Partition.numComponents_merge_of_not_rel heR
        change (R_part.merge e.u e.v).numComponents = 1
        omega
      · intro z' hz'
        rcases List.mem_cons.mp hz' with rfl | hz'e
        · exact Or.inr rfl
        · exact Or.inl (List.mem_of_mem_erase hz'e)
      · have hK_sub : (K₁ ++ [e_uv]).Sublist (sortedTerminalEdges δ R) :=
          ((List.sublist_append_left (K₁ ++ [e_uv]) K₂).trans (by simp [List.append_assoc])).trans
            (hTp_K ▸ kruskalScan_sublist p _)
        have he_wt : e.weight = δ R[e.u] R[e.v] :=
          mem_completeEdges.mp ((sortEdges_perm _).mem_iff.mp (hK_sub.subset heK))
        have he_le : e.weight ≤ e_uv.weight := by
          have hK_pw : (K₁ ++ e_uv :: K₂).Pairwise (fun a b => a.weight ≤ b.weight) :=
            hTp_K ▸ (sortEdges_sorted _).sublist (kruskalScan_sublist p _)
          rcases List.mem_append.mp heK with h1 | h2
          · exact (List.pairwise_append.mp hK_pw).2.2 e h1 e_uv List.mem_cons_self
          · rw [List.mem_singleton.mp h2]
        have hZ1_cost : (Z₁.map (ThreeStarIdx.cost δ R)).sum =
            e.weight + ((Z.erase z).map (ThreeStarIdx.cost δ R)).sum := by
          simp only [Z₁, List.map_cons, List.sum_cons, cost_twoStarIdx hdiag, he_wt]
        simp only [hZ1_cost, hcost_Z, hΔ, win]
        omega
    · -- `R_part` already merges `(u, v)`, so `Z₁ := Z.erase z` already connects `p.merge x y`!
      refine ⟨Z.erase z, ?_, fun _ h => Or.inl (List.mem_of_mem_erase h), Or.inr ⟨z, hzZ, ?_⟩⟩
      · have heq : R_part = R_part.merge u v := (Partition.merge_of_rel hRuv).symm
        change R_part.numComponents = 1
        rw [heq]
        exact hR_merge_one
      · simp only [hcost_Z, hΔ, win]
        omega
  · -- `p.rel x y = true`: `Δ = 0`, keep `Z₁ = Z`.
    refine ⟨Z, ?_, fun _ h => Or.inl h, Or.inl ?_⟩
    · rwa [Partition.merge_of_rel hxy]
    · rw [Partition.merge_of_rel hxy, Nat.sub_self, Nat.add_zero]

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
  have hZ1_bound : (Z₁.map (ThreeStarIdx.cost δ R)).sum +
      (mstCost δ R p - mstCost δ R (p.merge s.a s.b)) ≤
      (Z.map (ThreeStarIdx.cost δ R)).sum + win δ R p s := by
    rcases hZ1_cost with h | ⟨z, hzZ, h⟩
    · omega
    · have := hbest z hzZ; omega
  obtain ⟨Z₂, hZ2_conn, hZ2_mem, hZ2_cost⟩ := single_edge_exchange hdiag R hZ1_conn s.b s.c
  have hZ2_bound : (Z₂.map (ThreeStarIdx.cost δ R)).sum +
      (mstCost δ R (p.merge s.a s.b) - mstCost δ R ((p.merge s.a s.b).merge s.b s.c)) ≤
      (Z₁.map (ThreeStarIdx.cost δ R)).sum + win δ R p s := by
    rcases hZ2_cost with h | ⟨z, hz1, h⟩
    · omega
    · have hwin_z : win δ R (p.merge s.a s.b) z ≤ win δ R p s := by
        rcases hZ1_mem z hz1 with hzZ | hdup
        · have hsub := save_le_of_partLe δ R (partLe_merge_right p s.a s.b) z
          have hb := hbest z hzZ
          simp only [win] at hb ⊢
          omega
        · rw [win_eq_zero_of_dup hsymm htri R (p.merge s.a s.b) (Or.inl hdup)]
          exact Nat.zero_le _
      omega
  have hm1 := mstCost_le_of_partLe δ R (partLe_merge_right p s.a s.b)
  have hm2 := mstCost_le_of_partLe δ R (partLe_merge_right (p.merge s.a s.b) s.b s.c)
  refine ⟨Z₂, hZ2_conn, fun z hz => ?_, ?_⟩
  · rcases hZ2_mem z hz with hz1 | hdup
    · exact hZ1_mem z hz1
    · exact Or.inr hdup
  · simp only [save, ThreeStarIdx.contract]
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

private theorem mem_candidateThreeStars {V : List α} {k : ℕ} {a b c : Fin k} {v : α}
    (hab : a.val < b.val) (hbc : b.val < c.val) (hv : v ∈ V) :
    (⟨a, b, c, v⟩ : ThreeStarIdx k α) ∈ candidateThreeStars V k := by
  simp only [candidateThreeStars, List.mem_flatMap, List.mem_filter, List.mem_map,
    List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨a, b, hab, c, hbc, v, hv, rfl⟩

private theorem exists_candidate_win_eq {δ : α → α → ℕ} (hsymm : ∀ x y, δ x y = δ y x)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) (V R : List α) (p : Partition R.length)
    {z : ThreeStarIdx R.length α} (hzV : z.center ∈ V) (hpos : 0 < win δ R p z) :
    ∃ s ∈ candidateThreeStars V R.length, win δ R p s = win δ R p z := by
  have hne : z.a ≠ z.b ∧ z.b ≠ z.c ∧ z.a ≠ z.c := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [win_eq_zero_of_dup hsymm htri R p (Or.inl h)] at hpos; omega
    · rw [win_eq_zero_of_dup hsymm htri R p (Or.inr (Or.inl h))] at hpos; omega
    · rw [win_eq_zero_of_dup hsymm htri R p (Or.inr (Or.inr h))] at hpos; omega
  have hmk : ∀ (i j l : Fin R.length), i.val < j.val → j.val < l.val →
      (∀ x, (x = i ∨ x = j ∨ x = l) ↔ (x = z.a ∨ x = z.b ∨ x = z.c)) →
      δ z.center R[i] + δ z.center R[j] + δ z.center R[l] = z.cost δ R →
      ∃ s ∈ candidateThreeStars V R.length, win δ R p s = win δ R p z := by
    intro i j l hij hjl hiff hcost
    refine ⟨⟨i, j, l, z.center⟩, mem_candidateThreeStars hij hjl hzV, ?_⟩
    have hc : ThreeStarIdx.contract p ⟨i, j, l, z.center⟩ = ThreeStarIdx.contract p z :=
      contract_eq_of_subset p (fun x hx => (hiff x).mp hx) (fun x hx => (hiff x).mpr hx)
    simp only [win, save, hc, ThreeStarIdx.cost, hcost]
  have hab : z.a.val ≠ z.b.val := fun h => hne.1 (Fin.ext h)
  have hbc : z.b.val ≠ z.c.val := fun h => hne.2.1 (Fin.ext h)
  have hac : z.a.val ≠ z.c.val := fun h => hne.2.2 (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases Nat.lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hac with h3 | h3
  · exact hmk z.a z.b z.c h1 h2 (fun _ => Iff.rfl) rfl
  · omega
  · exact hmk z.a z.c z.b h3 h2 (fun _ => by tauto) (by simp [ThreeStarIdx.cost]; omega)
  · exact hmk z.c z.a z.b h3 h1 (fun _ => by tauto) (by simp [ThreeStarIdx.cost]; omega)
  · exact hmk z.b z.a z.c h1 h3 (fun _ => by tauto) (by simp [ThreeStarIdx.cost]; omega)
  · exact hmk z.b z.c z.a h2 h3 (fun _ => by tauto) (by simp [ThreeStarIdx.cost]; omega)
  · omega
  · exact hmk z.c z.b z.a h2 h1 (fun _ => by tauto) (by simp [ThreeStarIdx.cost]; omega)

private theorem foldl_pickBestThreeStar_spec (δ : α → α → ℕ) (R : List α) (p : Partition R.length) :
    ∀ (L : List (ThreeStarIdx R.length α)) (acc : Option (ThreeStarIdx R.length α)),
      (∀ b, acc = some b → 0 < win δ R p b) →
      match L.foldl (pickBestThreeStar δ R p) acc with
      | none => acc = none ∧ ∀ s ∈ L, win δ R p s = 0
      | some s =>
        (acc = some s ∨ s ∈ L) ∧ 0 < win δ R p s ∧
        (∀ b, acc = some b → win δ R p b ≤ win δ R p s) ∧
        (∀ s' ∈ L, win δ R p s' ≤ win δ R p s)
  | [], acc, hacc => by
    cases acc with
    | none => exact ⟨rfl, fun _ h => nomatch h⟩
    | some b => exact ⟨Or.inl rfl, hacc b rfl, fun _ h => by cases h; exact le_rfl,
        fun _ h => nomatch h⟩
  | a :: L, acc, hacc => by
    simp only [List.foldl_cons]
    have hnext_pos : ∀ b, pickBestThreeStar δ R p acc a = some b → 0 < win δ R p b := by
      intro b hb
      simp only [pickBestThreeStar] at hb
      split_ifs at hb with hw
      · cases acc with
        | none => cases hb; exact hw
        | some c =>
          simp only at hb
          split_ifs at hb
          · cases hb; exact hw
          · cases hb; exact hacc b rfl
      · exact hacc b hb
    have hih := foldl_pickBestThreeStar_spec δ R p L (pickBestThreeStar δ R p acc a) hnext_pos
    cases hres : L.foldl (pickBestThreeStar δ R p) (pickBestThreeStar δ R p acc a) with
    | none =>
      rw [hres] at hih
      obtain ⟨hstep_none, hL0⟩ := hih
      simp only [pickBestThreeStar] at hstep_none
      split_ifs at hstep_none with hw
      · cases acc with
        | none => cases hstep_none
        | some c => simp only at hstep_none; split_ifs at hstep_none
      · refine ⟨hstep_none, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hs'
        · omega
        · exact hL0 s hs'
    | some s =>
      rw [hres] at hih
      obtain ⟨hmem_step, hs_pos, hstep_le, hL_le⟩ := hih
      have hacc_le : ∀ b, acc = some b → win δ R p b ≤ win δ R p s := by
        intro b hb
        simp only [pickBestThreeStar, hb] at hstep_le
        split_ifs at hstep_le with hw hlt
        · have := hstep_le a rfl; omega
        · exact hstep_le b rfl
        · exact hstep_le b rfl
      have ha_le : win δ R p a ≤ win δ R p s := by
        by_cases hw : 0 < win δ R p a
        · cases acc with
          | none =>
            have hstep : pickBestThreeStar δ R p none a = some a := by
              simp [pickBestThreeStar, hw]
            exact hstep_le a hstep
          | some c =>
            by_cases hlt : win δ R p c < win δ R p a
            · have hstep : pickBestThreeStar δ R p (some c) a = some a := by
                simp [pickBestThreeStar, hw, hlt]
              exact hstep_le a hstep
            · have hstep : pickBestThreeStar δ R p (some c) a = some c := by
                simp [pickBestThreeStar, hw, hlt]
              have := hstep_le c hstep
              omega
        · omega
      have hmem : acc = some s ∨ s ∈ a :: L := by
        rcases hmem_step with hstep | hsL
        · simp only [pickBestThreeStar] at hstep
          split_ifs at hstep with hw
          · cases acc with
            | none => cases hstep; exact Or.inr List.mem_cons_self
            | some c =>
              simp only at hstep
              split_ifs at hstep
              · cases hstep; exact Or.inr List.mem_cons_self
              · cases hstep; exact Or.inl rfl
          · exact Or.inl hstep
        · exact Or.inr (List.mem_cons_of_mem _ hsL)
      refine ⟨hmem, hs_pos, hacc_le, fun s' hs' => ?_⟩
      rcases List.mem_cons.mp hs' with rfl | hs'L
      · exact ha_le
      · exact hL_le s' hs'L

private theorem bestThreeStar_none_win_eq_zero {δ : α → α → ℕ}
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    {V R : List α} {p : Partition R.length} (h : bestThreeStar δ V R p = none)
    {z : ThreeStarIdx R.length α} (hz : z.center ∈ V ∨ z.a = z.b) :
    win δ R p z = 0 := by
  rcases hz with hzV | hdup
  · by_contra hne
    have hpos : 0 < win δ R p z := Nat.pos_of_ne_zero hne
    obtain ⟨s, hs, hsw⟩ := exists_candidate_win_eq hsymm htri V R p hzV hpos
    have hspec := foldl_pickBestThreeStar_spec δ R p (candidateThreeStars V R.length) none
      (fun _ hc => nomatch hc)
    change match bestThreeStar δ V R p with | none => _ | some _ => _ at hspec
    rw [h] at hspec
    have := hspec.2 s hs
    omega
  · exact win_eq_zero_of_dup hsymm htri R p (Or.inl hdup)

private theorem bestThreeStar_some_spec {δ : α → α → ℕ}
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    {V R : List α} {p : Partition R.length} {s : ThreeStarIdx R.length α}
    (h : bestThreeStar δ V R p = some s) :
    0 < win δ R p s ∧
    ∀ z : ThreeStarIdx R.length α, (z.center ∈ V ∨ z.a = z.b) → win δ R p z ≤ win δ R p s := by
  have hspec := foldl_pickBestThreeStar_spec δ R p (candidateThreeStars V R.length) none
    (fun _ hc => nomatch hc)
  change match bestThreeStar δ V R p with | none => _ | some _ => _ at hspec
  rw [h] at hspec
  refine ⟨hspec.2.1, fun z hz => ?_⟩
  rcases hz with hzV | hdup
  · by_cases hpos : 0 < win δ R p z
    · obtain ⟨s', hs', hsw⟩ := exists_candidate_win_eq hsymm htri V R p hzV hpos
      rw [← hsw]
      exact hspec.2.2.2 s' hs'
    · omega
  · rw [win_eq_zero_of_dup hsymm htri R p (Or.inl hdup)]
    exact Nat.zero_le _

/-- Exact cost decomposition of `zelikovskySteiner`. -/
theorem edgeCost_zelikovskySteiner (δ : α → α → ℕ) (V R : List α) :
    let res := zelikovskyLoop δ V R R.length (Partition.discrete R.length) []
    edgeCost δ (zelikovskySteiner δ V R) =
      (res.2.map (ThreeStarIdx.cost δ R)).sum + mstCost δ R res.1 := by
  dsimp only [zelikovskySteiner]
  set res := zelikovskyLoop δ V R R.length (Partition.discrete R.length) []
  set mstRem := kruskalScan res.1 (sortedTerminalEdges δ R)
  have h1 : edgeCost δ (res.2.flatMap (ThreeStarIdx.edges R)) =
      (res.2.map (ThreeStarIdx.cost δ R)).sum := by
    induction res.2 with
    | nil => rfl
    | cons s l ih =>
      simp only [List.flatMap_cons, edgeCost, List.map_append, List.sum_append,
        ThreeStarIdx.edges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ThreeStarIdx.cost] at ih ⊢
      omega
  have h2 : edgeCost δ (mstRem.map fun e => (R[e.u], R[e.v])) = mstCost δ R res.1 := by
    simp only [edgeCost, mstCost, totalWeight, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    have he_mem : e ∈ completeEdges (terminalCost δ R) :=
      (sortEdges_perm _).mem_iff.mp ((kruskalScan_sublist res.1 _).subset he)
    exact (mem_completeEdges.mp he_mem).symm
  simp only [edgeCost, List.map_append, List.sum_append] at h1 h2 ⊢
  omega

/-- **Connectivity of Zelikovsky's algorithm**: `zelikovskySteiner δ V R` connects all terminals
in `R`. -/
theorem connects_zelikovskySteiner (δ : α → α → ℕ) (V R : List α) :
    Connects (zelikovskySteiner δ V R) R := by
  have hloop : ∀ (fuel : ℕ) (p : Partition R.length) (acc : List (ThreeStarIdx R.length α)),
      (∀ i j : Fin R.length, p.rel i j = true →
        Relation.EqvGen (fun a b => (a, b) ∈ acc.flatMap (ThreeStarIdx.edges R)) R[i] R[j]) →
      let res := zelikovskyLoop δ V R fuel p acc
      ∀ i j : Fin R.length, res.1.rel i j = true →
        Relation.EqvGen (fun a b => (a, b) ∈ res.2.flatMap (ThreeStarIdx.edges R)) R[i] R[j] := by
    intro fuel
    induction fuel with
    | zero => intro p acc h; exact h
    | succ fuel ih =>
      intro p acc h
      dsimp only [zelikovskyLoop]
      cases hbest : bestThreeStar δ V R p with
      | none => exact h
      | some s =>
        refine ih (ThreeStarIdx.contract p s) (s :: acc) fun i j hij => ?_
        have hlift : ∀ {u v : α},
            Relation.EqvGen (fun a b => (a, b) ∈ acc.flatMap (ThreeStarIdx.edges R)) u v →
            Relation.EqvGen (fun a b => (a, b) ∈ (s :: acc).flatMap (ThreeStarIdx.edges R)) u v :=
          fun h' => h'.mono fun _ _ hab => by
            simp only [List.flatMap_cons]; exact List.mem_append_right _ hab
        have hca : Relation.EqvGen
            (fun a b => (a, b) ∈ (s :: acc).flatMap (ThreeStarIdx.edges R)) s.center R[s.a] :=
          .rel _ _ (by simp [ThreeStarIdx.edges])
        have hcb : Relation.EqvGen
            (fun a b => (a, b) ∈ (s :: acc).flatMap (ThreeStarIdx.edges R)) s.center R[s.b] :=
          .rel _ _ (by simp [ThreeStarIdx.edges])
        have hcc : Relation.EqvGen
            (fun a b => (a, b) ∈ (s :: acc).flatMap (ThreeStarIdx.edges R)) s.center R[s.c] :=
          .rel _ _ (by simp [ThreeStarIdx.edges])
        have hab : Relation.EqvGen
            (fun a b => (a, b) ∈ (s :: acc).flatMap (ThreeStarIdx.edges R)) R[s.a] R[s.b] :=
          .trans _ _ _ (.symm _ _ hca) hcb
        have hbc : Relation.EqvGen
            (fun a b => (a, b) ∈ (s :: acc).flatMap (ThreeStarIdx.edges R)) R[s.b] R[s.c] :=
          .trans _ _ _ (.symm _ _ hcb) hcc
        have hstep1 : ∀ x y : Fin R.length, (p.merge s.a s.b).rel x y = true →
            Relation.EqvGen
              (fun a b => (a, b) ∈ (s :: acc).flatMap (ThreeStarIdx.edges R)) R[x] R[y] := by
          intro x y hxy
          rcases Partition.rel_merge_eq_true.mp hxy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hlift (h x y h1)
          · exact .trans _ _ _ (hlift (h x s.a h1)) (.trans _ _ _ hab (hlift (h s.b y h2)))
          · exact .trans _ _ _ (hlift (h x s.b h1))
              (.trans _ _ _ (.symm _ _ hab) (hlift (h s.a y h2)))
        rcases Partition.rel_merge_eq_true.mp hij with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hstep1 i j h1
        · exact .trans _ _ _ (hstep1 i s.b h1) (.trans _ _ _ hbc (hstep1 s.c j h2))
        · exact .trans _ _ _ (hstep1 i s.c h1)
            (.trans _ _ _ (.symm _ _ hbc) (hstep1 s.b j h2))
  set res := zelikovskyLoop δ V R R.length (Partition.discrete R.length) []
  set mstRem := kruskalScan res.1 (sortedTerminalEdges δ R)
  have hres : ∀ i j : Fin R.length, res.1.rel i j = true →
      Relation.EqvGen (fun a b => (a, b) ∈ zelikovskySteiner δ V R) R[i] R[j] := by
    have h0 := hloop R.length (Partition.discrete R.length) [] fun i j hij => by
      have : i = j := by simpa [Partition.rel_discrete] using hij
      subst this; exact .refl _
    intro i j hij
    exact (h0 i j hij).mono fun _ _ hab => List.mem_append_left _ hab
  have hmst : ∀ (es : List (WeightedEdge R.length ℕ)) (q : Partition R.length),
      (∀ i j : Fin R.length, q.rel i j = true →
        Relation.EqvGen (fun a b => (a, b) ∈ zelikovskySteiner δ V R) R[i] R[j]) →
      (∀ e ∈ es, (R[e.u], R[e.v]) ∈ zelikovskySteiner δ V R) →
      ∀ i j : Fin R.length, (edgePartitionFrom q es).rel i j = true →
        Relation.EqvGen (fun a b => (a, b) ∈ zelikovskySteiner δ V R) R[i] R[j] := by
    intro es
    induction es with
    | nil => intro q hq _ i j hij; exact hq i j hij
    | cons e es ih =>
      intro q hq hes i j hij
      refine ih (q.merge e.u e.v) (fun x y hxy => ?_)
        (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) i j hij
      have he_rel : Relation.EqvGen (fun a b => (a, b) ∈ zelikovskySteiner δ V R) R[e.u] R[e.v] :=
        .rel _ _ (hes e List.mem_cons_self)
      rcases Partition.rel_merge_eq_true.mp hxy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hq x y h1
      · exact .trans _ _ _ (hq x e.u h1) (.trans _ _ _ he_rel (hq e.v y h2))
      · exact .trans _ _ _ (hq x e.v h1) (.trans _ _ _ (.symm _ _ he_rel) (hq e.u y h2))
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hall : (edgePartitionFrom res.1 mstRem).rel ⟨i, hi⟩ ⟨j, hj⟩ = true := by
    rw [edgePartitionFrom_kruskalScan]
    exact rel_edgePartitionFrom_sortedTerminalEdges δ R res.1 ⟨i, hi⟩ ⟨j, hj⟩
  exact hmst mstRem res.1 hres
    (fun e he => List.mem_append_right _ (List.mem_map_of_mem he)) ⟨i, hi⟩ ⟨j, hj⟩ hall

private theorem mstCost_le_sum_cost_of_save_le (δ : α → α → ℕ) (R : List α) :
    ∀ (Z : List (ThreeStarIdx R.length α)) (p : Partition R.length),
      (ThreeStarIdx.contractAll p Z).numComponents = 1 →
      (∀ z ∈ Z, save δ R p z ≤ z.cost δ R) →
      mstCost δ R p ≤ (Z.map (ThreeStarIdx.cost δ R)).sum
  | [], p, hconn, _ => by
    have hp1 : p.numComponents = 1 := hconn
    rw [mstCost, kruskalScan_eq_nil_of_numComponents_eq_one hp1, totalWeight_nil]
    exact Nat.zero_le _
  | z :: Z, p, hconn, hsave => by
    have hp_le : PartLe p (ThreeStarIdx.contract p z) :=
      partLe_trans (partLe_merge_right p z.a z.b) (partLe_merge_right _ z.b z.c)
    have hih := mstCost_le_sum_cost_of_save_le δ R Z (ThreeStarIdx.contract p z) hconn
      fun z' hz' => (save_le_of_partLe δ R hp_le z').trans (hsave z' (List.mem_cons_of_mem _ hz'))
    have hz := hsave z List.mem_cons_self
    simp only [save] at hz
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem numComponents_contract_lt_of_save_pos {δ : α → α → ℕ} {R : List α}
    {p : Partition R.length} {s : ThreeStarIdx R.length α} (h : 0 < save δ R p s) :
    (ThreeStarIdx.contract p s).numComponents < p.numComponents := by
  cases hab : p.rel s.a s.b
  · have h1 := Partition.numComponents_merge_of_not_rel hab
    have h2 : ((p.merge s.a s.b).merge s.b s.c).numComponents ≤
        (p.merge s.a s.b).numComponents := by
      cases hbc : (p.merge s.a s.b).rel s.b s.c
      · have := Partition.numComponents_merge_of_not_rel hbc; omega
      · rw [Partition.merge_of_rel hbc]
    have hpos : 0 < p.numComponents :=
      Finset.card_pos.mpr ⟨p.classOf s.a, p.classOf_mem_components s.a⟩
    change ((p.merge s.a s.b).merge s.b s.c).numComponents < p.numComponents
    omega
  · cases hbc : (p.merge s.a s.b).rel s.b s.c
    · have h1 := Partition.numComponents_merge_of_not_rel hbc
      have hpos : 0 < (p.merge s.a s.b).numComponents :=
        Finset.card_pos.mpr ⟨_, (p.merge s.a s.b).classOf_mem_components s.a⟩
      change ((p.merge s.a s.b).merge s.b s.c).numComponents < p.numComponents
      rw [Partition.merge_of_rel hab] at h1 hpos ⊢
      omega
    · exfalso
      have heq : ThreeStarIdx.contract p s = p := by
        simp only [ThreeStarIdx.contract, Partition.merge_of_rel hab] at hbc ⊢
        exact Partition.merge_of_rel hbc
      simp only [save, heq, Nat.sub_self] at h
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
    have hpos : 0 < p.numComponents :=
      Finset.card_pos.mpr ⟨p.classOf ⟨0, hR⟩, p.classOf_mem_components ⟨0, hR⟩⟩
    have hone : p.numComponents = 1 := by omega
    have hm0 : mstCost δ R p = 0 := by
      simp [mstCost, kruskalScan_eq_nil_of_numComponents_eq_one hone]
    simp only [zelikovskyLoop, hm0]
    omega
  | fuel + 1, p, acc, Z, hfuel, hZconn, hZV => by
    dsimp only [zelikovskyLoop]
    cases hbest : bestThreeStar δ V R p with
    | none =>
      dsimp only
      have hsave : ∀ z ∈ Z, save δ R p z ≤ z.cost δ R := by
        intro z hz
        have hw := bestThreeStar_none_win_eq_zero hsymm htri hbest (hZV z hz)
        simp only [win] at hw
        omega
      have hmle := mstCost_le_sum_cost_of_save_le δ R Z p hZconn hsave
      omega
    | some s =>
      dsimp only
      obtain ⟨hs_pos, hmax⟩ := bestThreeStar_some_spec hsymm htri hbest
      obtain ⟨Z', hZ'_conn, hZ'_mem, hZ'_cost⟩ :=
        threeStar_exchange hdiag hsymm htri R hZconn s (fun z hz => hmax z (hZV z hz))
      have hsave_pos : 0 < save δ R p s := by simp only [win] at hs_pos; omega
      have hnc_lt := numComponents_contract_lt_of_save_pos hsave_pos
      have hZ'V : ∀ z ∈ Z', z.center ∈ V ∨ z.a = z.b := fun z hz =>
        (hZ'_mem z hz).elim (hZV z) Or.inr
      have hih := two_mul_zelikovskyLoop_le hdiag hsymm htri V R hR fuel
        (ThreeStarIdx.contract p s) (s :: acc) Z' (by omega) hZ'_conn hZ'V
      have hm_le : mstCost δ R (ThreeStarIdx.contract p s) ≤ mstCost δ R p :=
        mstCost_le_of_partLe δ R
          (partLe_trans (partLe_merge_right p s.a s.b) (partLe_merge_right _ s.b s.c))
      simp only [List.map_cons, List.sum_cons] at hih
      simp only [win, save] at hs_pos hZ'_cost
      omega

private theorem mstCost_discrete (δ : α → α → ℕ) (R : List α) :
    mstCost δ R (Partition.discrete R.length) = edgeCost δ (steinerMST δ R) := by
  rw [edgeCost_steinerMST, mstCost, sortedTerminalEdges, kruskalEdges]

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
    have hloop0 : zelikovskyLoop δ V [] 0 (Partition.discrete 0) [] = (Partition.discrete 0, []) :=
      rfl
    have hscan0 : kruskalScan (Partition.discrete 0) (sortedTerminalEdges δ []) = [] := by
      have hle := kruskalScan_isAcyclicFrom (Partition.discrete 0) (sortedTerminalEdges δ [])
      rw [IsAcyclicFrom, Partition.numComponents_discrete] at hle
      exact List.eq_nil_of_length_eq_zero (by omega)
    simp only [List.length_nil, hloop0, mstCost, hscan0, totalWeight_nil, List.map_nil,
      List.sum_nil, Nat.add_zero, Nat.mul_zero]
    exact Nat.zero_le _
  · -- Pick a canonical index in `Fin R.length` for every terminal `x ∈ R`.
    have hidx : ∀ x, x ∈ R → ∃ i : Fin R.length, R[i] = x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨i, hi⟩, rfl⟩
    let idxOf (x : α) (hx : x ∈ R) : Fin R.length := Classical.choose (hidx x hx)
    have hidx_spec : ∀ (x : α) (hx : x ∈ R), R[idxOf x hx] = x :=
      fun x hx => Classical.choose_spec (hidx x hx)
    -- Duplicate-collapsing zero-cost 2-stars plus indexed copies of `Z`.
    let dupStars : List (ThreeStarIdx R.length α) :=
      (List.finRange R.length).map fun j => twoStarIdx R j (idxOf R[j] (List.getElem_mem j.isLt))
    let Z_idx : List (ThreeStarIdx R.length α) :=
      Z.attach.map fun ⟨s, hs⟩ =>
        ⟨idxOf s.a (hZ.1 s hs).1, idxOf s.b (hZ.1 s hs).2.1, idxOf s.c (hZ.1 s hs).2.2, s.center⟩
    let Z_all := dupStars ++ Z_idx
    have hdup_cost : (dupStars.map (ThreeStarIdx.cost δ R)).sum = 0 := by
      refine List.sum_eq_zero fun c hc => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
      rw [cost_twoStarIdx hdiag, hidx_spec R[j] (List.getElem_mem j.isLt), hdiag]
    have hZidx_cost : (Z_idx.map (ThreeStarIdx.cost δ R)).sum = threeRestrictedCost δ Z := by
      simp only [Z_idx, List.map_map, threeRestrictedCost]
      have heq : (Z.attach.map (ThreeStarIdx.cost δ R ∘ fun ⟨s, hs⟩ =>
          (⟨idxOf s.a (hZ.1 s hs).1, idxOf s.b (hZ.1 s hs).2.1,
            idxOf s.c (hZ.1 s hs).2.2, s.center⟩ : ThreeStarIdx R.length α))) =
          Z.map (ThreeStar.cost δ) := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        simp only [List.getElem_map, List.getElem_attach, Function.comp_apply,
          ThreeStarIdx.cost, ThreeStar.cost, hidx_spec]
      rw [heq]
    have hZall_cost : (Z_all.map (ThreeStarIdx.cost δ R)).sum = threeRestrictedCost δ Z := by
      simp only [Z_all, List.map_append, List.sum_append, hdup_cost, hZidx_cost, Nat.zero_add]
    have hZall_V : ∀ z ∈ Z_all, z.center ∈ V ∨ z.a = z.b := by
      intro z hz
      rcases List.mem_append.mp hz with hd | hi
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd
        exact Or.inr rfl
      · obtain ⟨⟨s, hs⟩, _, rfl⟩ := List.mem_map.mp hi
        exact Or.inl (hZV s hs)
    have hZall_conn : (ThreeStarIdx.contractAll (Partition.discrete R.length) Z_all).numComponents =
        1 := by
      let P := ThreeStarIdx.contractAll (Partition.discrete R.length) Z_all
      have hrel_star : ∀ z ∈ Z_all, P.rel z.a z.b = true ∧ P.rel z.b z.c = true := by
        intro z hz
        have hperm := List.perm_cons_erase hz
        have heq : P =
            ThreeStarIdx.contractAll (ThreeStarIdx.contract (Partition.discrete R.length) z)
              (Z_all.erase z) := by
          change ThreeStarIdx.contractAll (Partition.discrete R.length) Z_all = _
          rw [contractAll_perm hperm]
          rfl
        have hle := partLe_contractAll_self (ThreeStarIdx.contract (Partition.discrete R.length) z)
          (Z_all.erase z)
        rw [← heq] at hle
        refine ⟨hle _ _ ?_, hle _ _ ?_⟩
        · exact Partition.rel_merge_eq_true.mpr (Or.inl
            (Partition.rel_merge_eq_true.mpr (Or.inr (Or.inl
              ⟨Partition.refl _ _, Partition.refl _ _⟩))))
        · exact Partition.rel_merge_eq_true.mpr (Or.inr (Or.inl
            ⟨Partition.refl _ _, Partition.refl _ _⟩))
      have hrel_dup : ∀ j : Fin R.length,
          P.rel j (idxOf R[j] (List.getElem_mem j.isLt)) = true := by
        intro j
        have hmem : twoStarIdx R j (idxOf R[j] (List.getElem_mem j.isLt)) ∈ Z_all :=
          List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
        exact (hrel_star _ hmem).2
      have hrel_eqv : ∀ a b : α,
          Relation.EqvGen (fun u v => (u, v) ∈ Z.flatMap ThreeStar.terminalEdges) a b →
          ∀ (ha : a ∈ R) (hb : b ∈ R), P.rel (idxOf a ha) (idxOf b hb) = true := by
        intro a b hab
        induction hab with
        | rel u v huv =>
          intro hu hv
          obtain ⟨s, hsZ, hse⟩ := List.mem_flatMap.mp huv
          have hmem : (⟨idxOf s.a (hZ.1 s hsZ).1, idxOf s.b (hZ.1 s hsZ).2.1,
              idxOf s.c (hZ.1 s hsZ).2.2, s.center⟩ : ThreeStarIdx R.length α) ∈ Z_all :=
            List.mem_append_right _ (List.mem_map.mpr ⟨⟨s, hsZ⟩, List.mem_attach _ _, rfl⟩)
          have hr := hrel_star _ hmem
          simp only [ThreeStar.terminalEdges, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at hse
          rcases hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hr.1
          · exact hr.2
        | refl x => intro hx _; exact P.refl (idxOf x hx)
        | symm x y _ ih => intro hy hx; exact P.symm (ih hx hy)
        | trans x y z hxy _ ih1 ih2 =>
          intro hx hz
          have hy : y ∈ R := by
            have hboth : ∀ p' q',
                Relation.EqvGen
                  (fun a' b' => (a', b') ∈ Z.flatMap ThreeStar.terminalEdges) p' q' →
                (p' ∈ R ↔ q' ∈ R) := by
              intro p' q' h'
              induction h' with
              | rel a' b' hab' =>
                obtain ⟨s, hsZ, hse⟩ := List.mem_flatMap.mp hab'
                simp only [ThreeStar.terminalEdges, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at hse
                rcases hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact iff_of_true (hZ.1 s hsZ).1 (hZ.1 s hsZ).2.1
                · exact iff_of_true (hZ.1 s hsZ).2.1 (hZ.1 s hsZ).2.2
              | refl => exact Iff.rfl
              | symm _ _ _ ih' => exact ih'.symm
              | trans _ _ _ _ _ ih'1 ih'2 => exact ih'1.trans ih'2
            exact (hboth x y hxy).mp hx
          exact P.trans (ih1 hx hy) (ih2 hy hz)
      refine numComponents_eq_one_of_forall_rel hRpos fun i j => ?_
      have hi := List.getElem_mem i.isLt
      have hj := List.getElem_mem j.isLt
      exact P.trans (hrel_dup i)
        (P.trans (hrel_eqv R[i] R[j] (hZ.2 R[i] hi R[j] hj) hi hj) (P.symm (hrel_dup j)))
    have hfuel : (Partition.discrete R.length).numComponents ≤ R.length + 1 := by
      rw [Partition.numComponents_discrete]; omega
    have hmain := two_mul_zelikovskyLoop_le hdiag hsymm htri V R hRpos R.length
      (Partition.discrete R.length) [] Z_all hfuel hZall_conn hZall_V
    simp only [List.map_nil, List.sum_nil, Nat.mul_zero, Nat.zero_add,
      mstCost_discrete, hZall_cost] at hmain
    exact hmain

/-- **Zelikovsky's `11/6`-approximation theorem** ([Zelikovsky1993]): for any metric `δ` and any
Steiner tree `T` connecting `R` whose vertices and `R` lie in the candidate set `V`,
`6 · cost(zelikovskySteiner δ V R) ≤ 11 · cost(T)`. -/
theorem six_mul_edgeCost_zelikovskySteiner_le {δ : α → α → ℕ} (hdiag : ∀ x, δ x x = 0)
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    {V R : List α} {T : List (α × α)} (hT : Connects T R)
    (hRV : ∀ r ∈ R, r ∈ V) (hTV : ∀ e ∈ T, e.1 ∈ V ∧ e.2 ∈ V) :
    6 * edgeCost δ (zelikovskySteiner δ V R) ≤ 11 * edgeCost δ T := by
  obtain ⟨Z, hZ, hZc, hZcost⟩ := exists_threeRestricted_cost_le hdiag hsymm htri hT
  have hZV : ∀ s ∈ Z, s.center ∈ V := by
    intro s hs
    rcases hZc s hs with hr | ⟨e, heT, h1 | h2⟩
    · exact hRV _ hr
    · rw [h1]; exact (hTV e heT).1
    · rw [h2]; exact (hTV e heT).2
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
  rw [← hTopt]
  exact six_mul_edgeCost_zelikovskySteiner_le hdiag hsymm htri hT
    (fun r _ => hV r) (fun e _ => ⟨hV e.1, hV e.2⟩)

end GreedyAlgorithm

end Cslib.Algorithms.Lean.SteinerTree
