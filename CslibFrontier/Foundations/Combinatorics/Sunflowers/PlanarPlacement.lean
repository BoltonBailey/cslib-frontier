/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Sunflowers.WordTransfer
public import CslibFrontier.Foundations.Geometry.BehrendFreeMeanWidth
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two-anchor implication rules and planar mean-width placement

This module formalizes the two-anchor forcing rule system and planar geometric configuration of
[OpenAI, *An Exponential Bound for Sunflowers*][OpenAI2026Sunflowers], reusing
`Cslib.Geometry.planarMeanWidth` (module `CslibFrontier.Foundations.Geometry.BehrendFreeMeanWidth`)
for all planar mean-width computations:

* **Two-anchor rules (`Rule`, `IsAnchorRule`, `anchorRules`):** For two anchor groups `A ≠ B`, a
  symbol tuple satisfying every anchor rule is admissible (`admissible_of_isAnchorRule`). Thus any
  nonconstant tuple from a `WordFree` family violates some anchor rule at some coordinate
  (`exists_violated_anchorRule`).
* **Planar configuration (`PlacementSite`, `placementEmbedding`, `placementWidth`):** For `n + 2`
  groups, place two vertical anchor segments of height `1` at horizontal distance
  `spanX n = 1 + (offset n)^2 / 8` and `n` interior satellites at horizontal offset
  `offset n = 1 / (4 * (n + 1))`. Under `Cslib.Geometry.planarMeanWidth`, the global width
  `1 + spanX n` strictly exceeds the sum `2` of the group fiber widths (`placement_deficit_pos`),
  and every anchor rule admits locally readable site groups (`RuleSites`) satisfying either a
  strict diagonal gap or a width-preserving single-target copy (`exists_rule_sites`).

## Main definitions

* `Cslib.Combinatorics.Sunflowers.Rule`, `Rule.Holds`, `IsAnchorRule`, `anchorRules`.
* `Cslib.Combinatorics.Sunflowers.Plane`, `xy`, `rectangle`.
* `Cslib.Combinatorics.Sunflowers.PlacementSite`, `siteGroup`, `siteFiber`, `placementOffset`,
  `placementSpanX`, `placementHeight`, `placementPosition`, `placementEmbedding`, `placementWidth`.
* `Cslib.Combinatorics.Sunflowers.RuleSites`, `RuleSites.Works`.

## Main results

* `Cslib.Combinatorics.Sunflowers.admissible_of_isAnchorRule`, `exists_violated_anchorRule`.
* `Cslib.Combinatorics.Sunflowers.planarMeanWidth_rectangle`,
  `planarMeanWidth_triangle_vertical_lower`.
* `Cslib.Combinatorics.Sunflowers.placement_deficit_pos`, `placement_bracket_copy`,
  `placement_gap_left`, `placement_gap_right`, `placement_gap_satellites`, `exists_rule_sites`.

## References

* [OpenAI, *An Exponential Bound for Sunflowers*][OpenAI2026Sunflowers], source revision
  `d8a83e95f2784780115951f4e26343f0de305676` (`OAI.Combinatorics.Sunflower.{Rules,Planar,
  Placement.Sites,Placement,Placement.RuleSites,Placement.Rules}`)
-/

public section

namespace Cslib.Combinatorics.Sunflowers

open Finset Cslib.Geometry
open scoped BigOperators Pointwise

section Rules

variable {G I α : Type*}

/-- An implication rule: equality of symbols on `left` and `right` forces equality with `target`. -/
structure Rule (G : Type*) where
  /-- First antecedent group. -/
  left : G
  /-- Second antecedent group. -/
  right : G
  /-- Target group constrained when `left` and `right` agree. -/
  target : G
  deriving DecidableEq, Fintype

/-- A symbol assignment `f` satisfies rule `q` when `f q.left = f q.right` implies
`f q.left = f q.target`. -/
@[expose] def Rule.Holds (q : Rule G) (f : G → α) : Prop :=
  f q.left = f q.right → f q.left = f q.target

/-- Characterization of violating an implication rule. -/
theorem Rule.not_holds_iff (q : Rule G) (f : G → α) :
    ¬ q.Holds f ↔ f q.left = f q.right ∧ f q.left ≠ f q.target := by
  classical
  simp [Rule.Holds]

/-- The four families of two-anchor forcing rules for anchors `A` and `B`. -/
inductive IsAnchorRule [LT G] (A B : G) : Rule G → Prop where
  /-- Matching anchors force every satellite `i`. -/
  | anchors (i : G) (hiA : i ≠ A) (hiB : i ≠ B) : IsAnchorRule A B ⟨A, B, i⟩
  /-- Anchor `A` matching satellite `i` forces anchor `B`. -/
  | left (i : G) (hiA : i ≠ A) (hiB : i ≠ B) : IsAnchorRule A B ⟨A, i, B⟩
  /-- Anchor `B` matching satellite `i` forces anchor `A`. -/
  | right (i : G) (hiA : i ≠ A) (hiB : i ≠ B) : IsAnchorRule A B ⟨B, i, A⟩
  /-- Two matching satellites `i < j` force anchor `A`. -/
  | satellites (i j : G) (hiA : i ≠ A) (hiB : i ≠ B) (hjA : j ≠ A) (hjB : j ≠ B)
      (hij : i < j) : IsAnchorRule A B ⟨i, j, A⟩

/-- Every anchor rule with `A ≠ B` has three pairwise distinct group indices. -/
theorem IsAnchorRule.distinct [Preorder G] {A B : G} {q : Rule G}
    (hq : IsAnchorRule A B q) (hAB : A ≠ B) :
    q.left ≠ q.right ∧ q.left ≠ q.target ∧ q.right ≠ q.target := by
  cases hq with
  | anchors i hiA hiB => exact ⟨hAB, hiA.symm, hiB.symm⟩
  | left i hiA hiB => exact ⟨hiA.symm, hAB, hiB⟩
  | right i hiA hiB => exact ⟨hiB.symm, hAB.symm, hiA⟩
  | satellites i j hiA _ hjA _ hij => exact ⟨ne_of_lt hij, hiA, hjA⟩

/-- The finite set of all anchor rules for anchors `A` and `B`. -/
@[expose] noncomputable def anchorRules [Fintype G] [LT G] (A B : G) : Finset (Rule G) :=
  open Classical in Finset.univ.filter (IsAnchorRule A B)

/-- Membership in `anchorRules A B` is equivalent to `IsAnchorRule A B`. -/
@[simp, scoped grind =] theorem mem_anchorRules [Fintype G] [LT G] {A B : G} {q : Rule G} :
    q ∈ anchorRules A B ↔ IsAnchorRule A B q := by
  classical
  simp [anchorRules]

private theorem anchorRules_fin_cases {n : ℕ} {P : Rule (Fin (n + 2)) → Prop}
    (ab : ∀ i : Fin n, P ⟨0, 1, i.succ.succ⟩)
    (az : ∀ i : Fin n, P ⟨0, i.succ.succ, 1⟩)
    (bz : ∀ i : Fin n, P ⟨1, i.succ.succ, 0⟩)
    (zz : ∀ i j : Fin n, i < j → P ⟨i.succ.succ, j.succ.succ, 0⟩)
    {q : Rule (Fin (n + 2))} (hq : q ∈ anchorRules 0 1) : P q := by
  have satellite (i : Fin (n + 2)) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
      ∃ j : Fin n, j.succ.succ = i := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi0
    have hj : j ≠ 0 := fun h => hi1 (h ▸ Fin.succ_zero_eq_one)
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    exact ⟨j', rfl⟩
  cases mem_anchorRules.mp hq with
  | anchors i hiA hiB =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    exact ab i
  | left i hiA hiB =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    exact az i
  | right i hiA hiB =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    exact bz i
  | satellites i j hiA hiB hjA hjB hij =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    obtain ⟨j, rfl⟩ := satellite j hjA hjB
    exact zz i j (by simpa using hij)

/-- Any symbol tuple satisfying every two-anchor rule is admissible (constant or injective). -/
theorem admissible_of_isAnchorRule [LinearOrder G] {A B : G} (f : G → α)
    (hr : ∀ q, IsAnchorRule A B q → q.Holds f) : Admissible f := by
  classical
  by_cases hab : f A = f B
  · left
    have hall (i : G) : f A = f i := by
      by_cases hiA : i = A
      · rw [hiA]
      by_cases hiB : i = B
      · simpa only [hiB] using hab
      exact hr _ (.anchors i hiA hiB) hab
    exact fun i j => (hall i).symm.trans (hall j)
  · right
    have left_ne {i : G} (hiA : i ≠ A) : f A ≠ f i := by
      by_cases hiB : i = B
      · simpa only [hiB] using hab
      exact fun h => hab (hr _ (.left i hiA hiB) h)
    have right_ne {i : G} (hiB : i ≠ B) : f B ≠ f i := by
      by_cases hiA : i = A
      · simpa only [hiA] using Ne.symm hab
      exact fun h => hab (hr _ (.right i hiA hiB) h).symm
    intro i j hij
    by_contra hne
    by_cases hiA : i = A
    · subst i; exact left_ne (Ne.symm hne) hij
    by_cases hjA : j = A
    · subst j; exact left_ne hne hij.symm
    by_cases hiB : i = B
    · subst i; exact right_ne (Ne.symm hne) hij
    by_cases hjB : j = B
    · subst j; exact right_ne hne hij.symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact left_ne hiA (hr _ (.satellites i j hiA hiB hjA hjB hlt) hij).symm
    · exact left_ne hjA (hr _ (.satellites j i hjA hjB hiA hiB hgt) hij.symm).symm

private theorem admissible_of_anchorRules [Fintype G] [LinearOrder G] {A B : G}
    (f : G → α) (h : ∀ q ∈ anchorRules A B, q.Holds f) : Admissible f :=
  admissible_of_isAnchorRule f fun q hq => h q (mem_anchorRules.mpr hq)

/-- A nonconstant tuple of words from a `WordFree` family must violate some anchor rule at some
coordinate. -/
theorem exists_violated_anchorRule {r : ℕ} {W : Finset (I → α)} (hfree : WordFree r W)
    {A B : Fin r} (w : Fin r → I → α) (hmem : ∀ i, w i ∈ W) (h : ¬ IsConstant w) :
    ∃ c q, q ∈ anchorRules A B ∧ ¬ q.Holds (fun i => w i c) := by
  classical
  by_contra hn
  refine h (hfree w hmem fun c => admissible_of_anchorRules (A := A) (B := B) _ fun q hq => ?_)
  by_contra hv
  exact hn ⟨c, q, hq, hv⟩

end Rules

noncomputable section PlanarGeometry

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The point `(x, y)` in `Plane`. -/
@[expose] def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

/-- First coordinate of `xy x y`. -/
@[simp, scoped grind =] theorem xy_zero (x y : ℝ) : xy x y 0 = x := rfl

/-- Second coordinate of `xy x y`. -/
@[simp, scoped grind =] theorem xy_one (x y : ℝ) : xy x y 1 = y := rfl

/-- Equality of planar points by coordinates. -/
@[simp, scoped grind =] theorem xy_eq_iff {x y x' y' : ℝ} :
    xy x y = xy x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨congrArg (fun p : Plane => p 0) h, congrArg (fun p : Plane => p 1) h⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Coordinatewise addition in `Plane`. -/
theorem xy_add (x y u v : ℝ) : xy x y + xy u v = xy (x + u) (y + v) := by
  ext i
  fin_cases i <;> rfl

/-- Euclidean distance between two planar points. -/
theorem dist_xy (x y u v : ℝ) :
    dist (xy x y) (xy u v) = Real.sqrt ((x - u) ^ 2 + (y - v) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]

/-- Euclidean norm of a planar vector. -/
theorem norm_xy (x y : ℝ) : ‖xy x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  have h := dist_xy x y 0 0
  have h0 : xy 0 0 = (0 : Plane) := by ext i; fin_cases i <;> rfl
  simpa [h0, dist_zero_right] using h

/-- Horizontal distance between two planar points. -/
@[simp, scoped grind =] theorem dist_xy_horiz (x u y : ℝ) :
    dist (xy x y) (xy u y) = |x - u| := by
  simp [dist_xy, Real.sqrt_sq_eq_abs]

/-- Vertical distance between two planar points. -/
@[simp, scoped grind =] theorem dist_xy_vert (x y v : ℝ) :
    dist (xy x y) (xy x v) = |y - v| := by
  simp [dist_xy, Real.sqrt_sq_eq_abs]

/-- The four corners of the axis-aligned rectangle `[a, b] × [c, d]`. -/
@[expose] def rectangle [DecidableEq Plane] (a b c d : ℝ) : Finset Plane :=
  {xy a c, xy a d, xy b c, xy b d}

private theorem rectangle_nonempty [DecidableEq Plane] (a b c d : ℝ) :
    (rectangle a b c d).Nonempty :=
  Finset.insert_nonempty _ _

/-- The planar mean width of an axis-aligned rectangle is `|a - b| + |c - d|`, deduced directly
from `SymmetricSubmodularWidth.add_segment`. -/
theorem planarMeanWidth_rectangle [DecidableEq Plane] (a b c d : ℝ) :
    planarMeanWidth (rectangle a b c d) = |a - b| + |c - d| := by
  let S₀ : Finset Plane := {xy a c}
  let v₁ : Plane := xy (b - a) 0
  let v₂ : Plane := xy 0 (d - c)
  have hrect : rectangle a b c d = (S₀ + {0, v₁}) + {0, v₂} := by
    ext p
    have h0 : (0 : Plane) = xy 0 0 := by
      ext i
      fin_cases i <;> rfl
    simp only [rectangle, S₀, v₁, v₂, Finset.mem_add, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨xy a c, ⟨xy a c, rfl, 0, Or.inl rfl, add_zero _⟩, 0, Or.inl rfl, add_zero _⟩
      · exact ⟨xy a c, ⟨xy a c, rfl, 0, Or.inl rfl, add_zero _⟩, xy 0 (d - c), Or.inr rfl,
          by simp [xy_add]⟩
      · exact ⟨xy b c, ⟨xy a c, rfl, xy (b - a) 0, Or.inr rfl, by simp [xy_add]⟩,
          0, Or.inl rfl, add_zero _⟩
      · exact ⟨xy b c, ⟨xy a c, rfl, xy (b - a) 0, Or.inr rfl, by simp [xy_add]⟩,
          xy 0 (d - c), Or.inr rfl, by simp [xy_add]⟩
    · rintro ⟨_, ⟨_, rfl, _, (rfl | rfl), rfl⟩, _, (rfl | rfl), rfl⟩
      · simp
      · exact Or.inr (Or.inl (by simp [xy_add]))
      · exact Or.inr (Or.inr (Or.inl (by simp [xy_add])))
      · exact Or.inr (Or.inr (Or.inr (by simp [xy_add])))
  have hS₀ : S₀.Nonempty := Finset.singleton_nonempty _
  have hS₁ : (S₀ + ({0, v₁} : Finset Plane)).Nonempty := hS₀.add (Finset.insert_nonempty _ _)
  rw [hrect, planarMeanWidth.add_segment hS₁ v₂, planarMeanWidth.add_segment hS₀ v₁]
  have hzero : planarMeanWidth S₀ = 0 := by simp [S₀]
  rw [hzero, zero_add, norm_xy, norm_xy]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add,
    Real.sqrt_sq_eq_abs, abs_sub_comm]

private theorem coord_mem_of_convex {C : Set Plane} (hC : Convex ℝ C)
    {a x b : ℝ} (ha : a ≤ x) (hb : x ≤ b) {p : ℝ → Plane}
    (haff : ∀ s t : ℝ, s + t = 1 → s • p a + t • p b = p (s * a + t * b))
    (h1 : p a ∈ C) (h2 : p b ∈ C) : p x ∈ C := by
  have hseg : x ∈ segment ℝ a b := by rw [segment_eq_Icc (ha.trans hb)]; exact ⟨ha, hb⟩
  obtain ⟨s, t, hs, ht, hst, hx⟩ := hseg
  simp only [smul_eq_mul] at hx
  have h := hC h1 h2 hs ht hst
  rwa [haff s t hst, hx] at h

private theorem vertical_mem_of_convex {C : Set Plane} (hC : Convex ℝ C) {x a y b : ℝ}
    (ha : a ≤ y) (hb : y ≤ b) (h1 : xy x a ∈ C) (h2 : xy x b ∈ C) : xy x y ∈ C :=
  coord_mem_of_convex hC ha hb (p := xy x) (fun s t hst => by
    ext i; fin_cases i
    · change s * x + t * x = x; rw [← add_mul, hst, one_mul]
    · rfl) h1 h2

private theorem horizontal_mem_of_convex {C : Set Plane} (hC : Convex ℝ C) {a x b y : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (h1 : xy a y ∈ C) (h2 : xy b y ∈ C) : xy x y ∈ C :=
  coord_mem_of_convex hC ha hb (p := fun u => xy u y) (fun s t hst => by
    ext i; fin_cases i
    · rfl
    · change s * y + t * y = y; rw [← add_mul, hst, one_mul]) h1 h2

private theorem xy_mem_hull_vpair [DecidableEq Plane] (x : ℝ) {a y b : ℝ}
    (ha : a ≤ y) (hb : y ≤ b) :
    xy x y ∈ convexHull ℝ (↑({xy x a, xy x b} : Finset Plane) : Set Plane) :=
  vertical_mem_of_convex (convex_convexHull ℝ _) ha hb
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

private theorem xy_mem_hull_hpair [DecidableEq Plane] {a x b : ℝ} (y : ℝ)
    (ha : a ≤ x) (hb : x ≤ b) :
    xy x y ∈ convexHull ℝ (↑({xy a y, xy b y} : Finset Plane) : Set Plane) :=
  horizontal_mem_of_convex (convex_convexHull ℝ _) ha hb
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

private theorem xy_mem_hull_rectangle [DecidableEq Plane] {a x b c y d : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    xy x y ∈ convexHull ℝ (rectangle a b c d : Set Plane) := by
  apply horizontal_mem_of_convex (convex_convexHull ℝ _) ha hb
  all_goals
    apply vertical_mem_of_convex (convex_convexHull ℝ _) hc hd <;>
      apply subset_convexHull ℝ _ <;> simp [rectangle]

private theorem vertical_offset_cost {y t h : ℝ} (hy : y ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hh : t ≤ |h|) :
    y + t ^ 2 / 4 ≤ Real.sqrt (h ^ 2 + y ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have hth : t ^ 2 ≤ h ^ 2 := by simpa only [sq_abs] using (sq_le_sq₀ ht0 (abs_nonneg h)).2 hh
  have htt : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hy),
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr htt)]

/-- Quadratic excess of `planarMeanWidth` for a triangle formed by a unit vertical segment and a
horizontally displaced point. -/
theorem planarMeanWidth_triangle_vertical_lower [DecidableEq Plane] {a z y t : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz : t ≤ |a - z|) :
    1 + t ^ 2 / 4 ≤ planarMeanWidth ({xy a 0, xy a 1, xy z y} : Finset Plane) := by
  rw [planarMeanWidth.apply_triangle, dist_xy_vert, dist_xy, dist_comm (xy z y), dist_xy]
  have h₁ := vertical_offset_cost (h := a - z) (y := 1 - y) (by linarith) ht0 ht1 hz
  have h₂ := vertical_offset_cost (h := a - z) hy1 ht0 ht1 hz
  simp only [zero_sub, neg_sq, abs_neg, abs_one]
  linarith

end PlanarGeometry

section Placement

/-- The `3n + 4` sites of the planar configuration for `r = n + 2` petals: two anchor columns of
size `n + 2` and `n` interior satellite sites. -/
abbrev PlacementSite (n : ℕ) := Fin (n + 2) ⊕ (Fin (n + 2) ⊕ Fin n)

variable {n : ℕ}

/-- Left anchor site at height index `j`. -/
@[expose] def siteA (j : Fin (n + 2)) : PlacementSite n := Sum.inl j

/-- Right anchor site at height index `j`. -/
@[expose] def siteB (j : Fin (n + 2)) : PlacementSite n := Sum.inr (Sum.inl j)

/-- Satellite site `i`. -/
@[expose] def siteZ (i : Fin n) : PlacementSite n := Sum.inr (Sum.inr i)

/-- The interior height index `i + 1` in `Fin (n + 2)` matching satellite `i`. -/
@[expose] def siteInterior (i : Fin n) : Fin (n + 2) := i.succ.castSucc

/-- The underlying natural value of `siteInterior i` is `i.val + 1`. -/
@[simp, scoped grind =] theorem siteInterior_val (i : Fin n) :
    (siteInterior i).val = i.val + 1 := rfl

/-- Group index of each site: `0` for left anchor, `1` for right anchor, `i + 2` for satellite. -/
@[expose] def siteGroup : PlacementSite n → Fin (n + 2)
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr i) => i.succ.succ

/-- Left anchor sites belong to group `0`. -/
@[simp, scoped grind =] theorem siteGroup_a (j : Fin (n + 2)) : siteGroup (siteA j) = 0 := rfl

/-- Right anchor sites belong to group `1`. -/
@[simp, scoped grind =] theorem siteGroup_b (j : Fin (n + 2)) : siteGroup (siteB j) = 1 := rfl

/-- Satellite site `i` belongs to group `i.succ.succ`. -/
@[simp, scoped grind =] theorem siteGroup_z (i : Fin n) :
    siteGroup (siteZ i) = i.succ.succ := rfl

private theorem sat_ne_one (i : Fin n) : i.succ.succ ≠ (1 : Fin (n + 2)) :=
  fun h => Fin.succ_ne_zero i (Fin.succ_inj.mp (h.trans Fin.succ_zero_eq_one.symm))

/-- The sites belonging to group `g`. -/
@[expose] def siteFiber (g : Fin (n + 2)) : Finset (PlacementSite n) :=
  Finset.univ.filter fun s => siteGroup s = g

/-- Membership in `siteFiber g`. -/
@[simp, scoped grind =] theorem mem_siteFiber {s : PlacementSite n} {g : Fin (n + 2)} :
    s ∈ siteFiber g ↔ siteGroup s = g := by
  simp [siteFiber]

/-- Group `0` consists of all left anchor sites. -/
theorem siteFiber_zero : siteFiber (0 : Fin (n + 2)) = Finset.univ.image siteA := by
  ext s
  rcases s with j | (j | i)
  · exact iff_of_true (mem_siteFiber.mpr (siteGroup_a j))
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  · simp [siteGroup, siteA, (Fin.zero_ne_one (n := n)).symm]
  · simp [siteGroup, siteA]

/-- Group `1` consists of all right anchor sites. -/
theorem siteFiber_one : siteFiber (1 : Fin (n + 2)) = Finset.univ.image siteB := by
  ext s
  rcases s with j | (j | i)
  · simp [siteGroup, siteB]
  · exact iff_of_true (mem_siteFiber.mpr (siteGroup_b j))
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  · simp [siteGroup, siteB, sat_ne_one]

/-- Satellite group `i.succ.succ` is the singleton `{siteZ i}`. -/
@[simp, scoped grind =] theorem siteFiber_satellite (i : Fin n) :
    siteFiber i.succ.succ = {siteZ i} := by
  ext s
  rcases s with j | (j | k)
  · simp [siteGroup, siteZ, (Fin.succ_ne_zero _).symm]
  · simp [siteGroup, siteZ, (sat_ne_one i).symm]
  · simp [siteGroup, siteZ]

/-- Every group fiber is nonempty. -/
theorem siteFiber_nonempty (g : Fin (n + 2)) : (siteFiber g).Nonempty := by
  refine Fin.cases ⟨siteA 0, mem_siteFiber.mpr rfl⟩ (fun g' => ?_) g
  exact Fin.cases ⟨siteB 0, mem_siteFiber.mpr rfl⟩ (fun i => ⟨siteZ i, mem_siteFiber.mpr rfl⟩) g'

/-- `siteGroup` is surjective onto `Fin (n + 2)`. -/
theorem siteGroup_surjective : Function.Surjective (@siteGroup n) :=
  fun g => let ⟨s, hs⟩ := siteFiber_nonempty g; ⟨s, mem_siteFiber.mp hs⟩

/-- Horizontal offset `1 / (4 * (n + 1))` of the satellite column from the left anchor. -/
@[expose] noncomputable def placementOffset (n : ℕ) : ℝ := 1 / (4 * ((n : ℝ) + 1))

/-- Horizontal span `1 + (placementOffset n) ^ 2 / 8` between the two anchors. -/
@[expose] noncomputable def placementSpanX (n : ℕ) : ℝ := 1 + (placementOffset n) ^ 2 / 8

/-- Normalized height `j / (n + 1)` in `[0, 1]`. -/
@[expose] noncomputable def placementHeight (j : Fin (n + 2)) : ℝ := (j.val : ℝ) / ((n : ℝ) + 1)

/-- The lowest anchor height is `0`. -/
@[simp, scoped grind =] theorem placementHeight_zero :
    placementHeight (0 : Fin (n + 2)) = 0 := by simp [placementHeight]

/-- The highest anchor height is `1`. -/
@[simp, scoped grind =] theorem placementHeight_top :
    placementHeight (Fin.last (n + 1)) = 1 := by
  simp [placementHeight, show (n : ℝ) + 1 ≠ 0 by positivity]

/-- Anchor heights are nonnegative. -/
theorem placementHeight_nonneg (j : Fin (n + 2)) : 0 ≤ placementHeight j := by
  unfold placementHeight; positivity

/-- Anchor heights are at most `1`. -/
theorem placementHeight_le_one (j : Fin (n + 2)) : placementHeight j ≤ 1 := by
  rw [placementHeight, div_le_one (by positivity)]
  exact_mod_cast Nat.le_of_lt_succ j.isLt

private theorem placementHeight_injective : Function.Injective (@placementHeight n) := by
  intro i j h
  apply Fin.ext
  have h' := (div_left_inj₀ (by positivity : (n : ℝ) + 1 ≠ 0)).mp h
  exact_mod_cast h'

private theorem siteInterior_injective : Function.Injective (@siteInterior n) := by
  intro i j h
  apply Fin.ext
  simpa [siteInterior] using congrArg Fin.val h

private theorem placementOffset_pos (n : ℕ) : 0 < placementOffset n := by
  unfold placementOffset; positivity

private theorem placementOffset_le_quarter (n : ℕ) : placementOffset n ≤ 1 / 4 := by
  rw [placementOffset, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hn : (0 : ℝ) ≤ n := by positivity
  linarith

private theorem one_lt_placementSpanX (n : ℕ) : 1 < placementSpanX n := by
  have h := sq_pos_of_pos (placementOffset_pos n)
  unfold placementSpanX
  linarith

private theorem placementOffset_lt_spanX (n : ℕ) : placementOffset n < placementSpanX n := by
  linarith [placementOffset_le_quarter n, one_lt_placementSpanX n]

private theorem row_spacing {i j : Fin n} (hij : i < j) :
    placementOffset n < placementHeight (siteInterior j) - placementHeight (siteInterior i) := by
  have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  simp only [placementOffset, placementHeight, siteInterior, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_add, Nat.cast_one]
  have d : 0 < (n : ℝ) + 1 := by positivity
  field_simp
  linarith

/-- Planar coordinates of every site in `PlacementSite n`. -/
@[expose] noncomputable def placementPosition : PlacementSite n → Plane
  | .inl j => xy 0 (placementHeight j)
  | .inr (.inl j) => xy (placementSpanX n) (placementHeight j)
  | .inr (.inr i) => xy (placementOffset n) (placementHeight (siteInterior i))

/-- Position of a left anchor site. -/
@[simp, scoped grind =] theorem placementPosition_a (j : Fin (n + 2)) :
    placementPosition (siteA j) = xy 0 (placementHeight j) := rfl

/-- Position of a right anchor site. -/
@[simp, scoped grind =] theorem placementPosition_b (j : Fin (n + 2)) :
    placementPosition (siteB j) = xy (placementSpanX n) (placementHeight j) := rfl

/-- Position of a satellite site. -/
@[simp, scoped grind =] theorem placementPosition_z (i : Fin n) :
    placementPosition (siteZ i) = xy (placementOffset n) (placementHeight (siteInterior i)) := rfl

/-- Distinct sites map to distinct planar points. -/
theorem placementPosition_injective : Function.Injective (@placementPosition n) := by
  have hs : placementSpanX n ≠ 0 := ne_of_gt (by linarith [one_lt_placementSpanX n])
  have ht := (placementOffset_pos n).ne'
  have hts := (placementOffset_lt_spanX n).ne
  rintro (j | j | i) (k | k | l) h <;>
    simp only [placementPosition, xy_eq_iff] at h <;>
    first
      | exact congrArg _ (placementHeight_injective h.2)
      | exact congrArg (fun i => Sum.inr (Sum.inr i))
          (siteInterior_injective (placementHeight_injective h.2))
      | exact congrArg (fun j => Sum.inr (Sum.inl j)) (placementHeight_injective h.2)
      | exact (hs h.1).elim | exact (hs h.1.symm).elim
      | exact (ht h.1).elim | exact (ht h.1.symm).elim
      | exact (hts h.1).elim | exact (hts h.1.symm).elim

/-- Injective planar embedding of `PlacementSite n`. -/
@[expose] noncomputable def placementEmbedding (n : ℕ) : PlacementSite n ↪ Plane :=
  ⟨placementPosition, placementPosition_injective⟩

/-- Underlying function of `placementEmbedding`. -/
@[simp, scoped grind =] theorem coe_placementEmbedding (n : ℕ) :
    ⇑(placementEmbedding n) = placementPosition := rfl

/-- Planar mean width of a subset of `PlacementSite n`, using `Cslib.Geometry.planarMeanWidth`. -/
@[expose] noncomputable def placementWidth (S : Finset (PlacementSite n)) : ℝ :=
  open Classical in planarMeanWidth (S.map (placementEmbedding n))

private theorem placementWidth_of_hull {S : Finset (PlacementSite n)} {V : Finset Plane}
    (hV : V.Nonempty) (hVS : V ⊆ S.map (placementEmbedding n))
    (hh : (↑(S.map (placementEmbedding n)) : Set Plane) ⊆ convexHull ℝ (V : Set Plane)) :
    placementWidth S = open Classical in planarMeanWidth V := by
  classical
  have heq : V ∪ S.map (placementEmbedding n) = S.map (placementEmbedding n) := by
    ext p
    simp only [Finset.mem_union]
    exact ⟨fun hp => hp.elim (fun hv => hVS hv) id, Or.inr⟩
  change planarMeanWidth (S.map (placementEmbedding n)) = planarMeanWidth V
  rw [← heq]
  exact planarMeanWidth.union_eq_of_subset_convexHull hV hh

/-- Top and bottom endpoints of the left anchor column. -/
@[expose] def endsA (n : ℕ) : Finset (PlacementSite n) := {siteA 0, siteA (Fin.last (n + 1))}

/-- Top and bottom endpoints of the right anchor column. -/
@[expose] def endsB (n : ℕ) : Finset (PlacementSite n) := {siteB 0, siteB (Fin.last (n + 1))}

/-- Triangle formed by satellite `i` and the left anchor endpoints. -/
@[expose] def triA (i : Fin n) : Finset (PlacementSite n) := insert (siteZ i) (endsA n)

/-- Triangle formed by satellite `i` and the right anchor endpoints. -/
@[expose] def triB (i : Fin n) : Finset (PlacementSite n) := insert (siteZ i) (endsB n)

/-- Horizontal bracket of anchor sites at satellite `i`'s height. -/
@[expose] def bracket (i : Fin n) : Finset (PlacementSite n) :=
  {siteA (siteInterior i), siteB (siteInterior i)}

/-- Pair of satellites `{siteZ i, siteZ j}`. -/
@[expose] def satPair (i j : Fin n) : Finset (PlacementSite n) := {siteZ i, siteZ j}

/-- Matching pair of left anchor sites at satellite heights `i` and `j`. -/
@[expose] def matchPair (i j : Fin n) : Finset (PlacementSite n) :=
  {siteA (siteInterior i), siteA (siteInterior j)}

private theorem image_endsA (n : ℕ) :
    (endsA n).map (placementEmbedding n) = {xy 0 0, xy 0 1} := by simp [endsA]

private theorem image_endsB (n : ℕ) :
    (endsB n).map (placementEmbedding n) = {xy (placementSpanX n) 0, xy (placementSpanX n) 1} := by
  simp [endsB]

private theorem placementWidth_endsA (n : ℕ) : placementWidth (endsA n) = 1 := by
  classical
  change planarMeanWidth ((endsA n).map (placementEmbedding n)) = 1
  rw [image_endsA, planarMeanWidth.map_pair]
  simp

private theorem placementWidth_endsB (n : ℕ) : placementWidth (endsB n) = 1 := by
  classical
  change planarMeanWidth ((endsB n).map (placementEmbedding n)) = 1
  rw [image_endsB, planarMeanWidth.map_pair]
  simp

private theorem position_in_rect [DecidableEq Plane] (s : PlacementSite n) :
    placementPosition s ∈ convexHull ℝ (rectangle 0 (placementSpanX n) 0 1 : Set Plane) := by
  have h := (placementOffset_lt_spanX n).le
  have h' := (placementOffset_pos n).le
  rcases s with j | j | i <;> apply xy_mem_hull_rectangle <;>
    first | exact placementHeight_nonneg _ | exact placementHeight_le_one _ | linarith

private theorem rectangle_eq_ends [DecidableEq Plane] (n : ℕ) :
    rectangle 0 (placementSpanX n) 0 1 = (endsA n ∪ endsB n).map (placementEmbedding n) := by
  ext p
  simp only [rectangle, Finset.map_union, image_endsA, image_endsB, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_union]
  tauto

/-- Any site set containing all four corners has width `1 + placementSpanX n`. -/
theorem placementWidth_of_corners {S : Finset (PlacementSite n)} (h : endsA n ∪ endsB n ⊆ S) :
    placementWidth S = 1 + placementSpanX n := by
  classical
  have hsub : rectangle 0 (placementSpanX n) 0 1 ⊆ S.map (placementEmbedding n) := by
    rw [rectangle_eq_ends]
    exact Finset.map_subset_map.mpr h
  have hh : (↑(S.map (placementEmbedding n)) : Set Plane) ⊆
      convexHull ℝ (rectangle 0 (placementSpanX n) 0 1 : Set Plane) := by
    intro p hp
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hp
    exact position_in_rect s
  rw [placementWidth_of_hull (rectangle_nonempty ..) hsub hh]
  change planarMeanWidth (rectangle 0 (placementSpanX n) 0 1) = _
  rw [planarMeanWidth_rectangle]
  simp [abs_of_pos (by linarith [one_lt_placementSpanX n] : 0 < placementSpanX n), add_comm]

/-- The full site set has width `1 + placementSpanX n`. -/
@[simp, scoped grind =] theorem placementWidth_univ (n : ℕ) :
    placementWidth (Finset.univ : Finset (PlacementSite n)) = 1 + placementSpanX n :=
  placementWidth_of_corners (Finset.subset_univ _)

private theorem placementWidth_fiber_of_anchor (u : Fin (n + 2) → PlacementSite n) (x : ℝ)
    (hu : ∀ j, placementPosition (u j) = xy x (placementHeight j)) :
    placementWidth (Finset.univ.image u) = 1 := by
  classical
  have he (j : Fin (n + 2)) :
      xy x (placementHeight j) ∈ (Finset.univ.image u).map (placementEmbedding n) :=
    Finset.mem_map.mpr ⟨u j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hu _⟩
  have hsub : ({xy x 0, xy x 1} : Finset Plane) ⊆
      (Finset.univ.image u).map (placementEmbedding n) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa only [placementHeight_zero] using he 0
    · obtain rfl := Finset.mem_singleton.mp hp
      simpa only [placementHeight_top] using he (Fin.last (n + 1))
  have hh : (↑((Finset.univ.image u).map (placementEmbedding n)) : Set Plane) ⊆
      convexHull ℝ (↑({xy x 0, xy x 1} : Finset Plane) : Set Plane) := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hs
    change placementPosition (u j) ∈ _
    rw [hu]
    exact xy_mem_hull_vpair x (placementHeight_nonneg _) (placementHeight_le_one _)
  rw [placementWidth_of_hull (Finset.insert_nonempty _ _) hsub hh]
  change planarMeanWidth ({xy x 0, xy x 1} : Finset Plane) = 1
  rw [planarMeanWidth.map_pair]
  simp

/-- The left anchor fiber has width `1`. -/
@[simp, scoped grind =] theorem placementWidth_fiber_zero (n : ℕ) :
    placementWidth (siteFiber (0 : Fin (n + 2))) = 1 := by
  rw [siteFiber_zero]
  exact placementWidth_fiber_of_anchor siteA 0 placementPosition_a

/-- The right anchor fiber has width `1`. -/
@[simp, scoped grind =] theorem placementWidth_fiber_one (n : ℕ) :
    placementWidth (siteFiber (1 : Fin (n + 2))) = 1 := by
  rw [siteFiber_one]
  exact placementWidth_fiber_of_anchor siteB (placementSpanX n) placementPosition_b

/-- Every singleton site has width `0`. -/
@[simp, scoped grind =] theorem placementWidth_singleton (s : PlacementSite n) :
    placementWidth {s} = 0 := by
  classical
  change planarMeanWidth ({placementPosition s} : Finset Plane) = 0
  simp

/-- The sum of all group fiber widths equals `2`. -/
theorem placementWidth_groups_sum (n : ℕ) :
    ∑ g : Fin (n + 2), placementWidth (siteFiber g) = 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  norm_num

/-- Global comparison deficit: the ambient planar width strictly exceeds the sum of group fiber
widths. -/
theorem placement_deficit_pos (n : ℕ) :
    0 < placementWidth (Finset.univ : Finset (PlacementSite n)) -
      ∑ g : Fin (n + 2), placementWidth (siteFiber g) := by
  rw [placementWidth_univ, placementWidth_groups_sum]
  linarith [one_lt_placementSpanX n]

/-- Adjoining satellite `i` to its horizontal bracket preserves planar width. -/
theorem placement_bracket_copy (i : Fin n) :
    placementWidth (bracket i ∪ {siteZ i}) = placementWidth (bracket i) := by
  classical
  let V := (bracket i).map (placementEmbedding n)
  have hb : (bracket i).Nonempty := Finset.insert_nonempty _ _
  have hV : V.Nonempty := hb.map
  have hV' : V = {xy 0 (placementHeight (siteInterior i)),
      xy (placementSpanX n) (placementHeight (siteInterior i))} := by simp [V, bracket]
  have hh : (↑(({siteZ i} : Finset _).map (placementEmbedding n)) : Set Plane) ⊆
      convexHull ℝ (V : Set Plane) := by
    intro p hp
    have hp' : p = placementPosition (siteZ i) := by simpa using hp
    rw [hp', placementPosition_z, hV']
    exact xy_mem_hull_hpair _ (placementOffset_pos n).le (placementOffset_lt_spanX n).le
  change planarMeanWidth ((bracket i ∪ {siteZ i}).map (placementEmbedding n)) =
    planarMeanWidth V
  rw [Finset.map_union]
  exact planarMeanWidth.union_eq_of_subset_convexHull hV hh

private theorem placement_triangle_bound (u : Fin (n + 2) → PlacementSite n) (x : ℝ) (i : Fin n)
    (hu : ∀ j, placementPosition (u j) = xy x (placementHeight j))
    (hx : placementOffset n ≤ |x - placementOffset n|) :
    1 + (placementOffset n) ^ 2 / 4 ≤ placementWidth {siteZ i, u 0, u (Fin.last (n + 1))} := by
  classical
  have h := planarMeanWidth_triangle_vertical_lower (a := x) (z := placementOffset n)
    (placementHeight_nonneg (siteInterior i)) (placementHeight_le_one _)
    (placementOffset_pos n).le (by linarith [placementOffset_le_quarter n]) hx
  change _ ≤ planarMeanWidth
    (({siteZ i, u 0, u (Fin.last (n + 1))} : Finset (PlacementSite n)).map (placementEmbedding n))
  refine h.trans_eq (congrArg planarMeanWidth ?_)
  ext p
  simp only [Finset.map_insert, Finset.map_singleton, coe_placementEmbedding, hu,
    placementHeight_zero, placementHeight_top, placementPosition_z, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

/-- Strict width gap for the left-anchor-satellite rule. -/
theorem placement_gap_left (i : Fin n) :
    0 < placementWidth (triA i) + placementWidth (endsB n) -
      placementWidth (triA i ∪ endsB n) := by
  have hh : endsA n ∪ endsB n ⊆ triA i ∪ endsB n :=
    Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)
  rw [placementWidth_of_corners hh, placementWidth_endsB]
  have h := placement_triangle_bound siteA 0 i placementPosition_a
    (by simpa using le_abs_self (placementOffset n))
  change 1 + (placementOffset n) ^ 2 / 4 ≤ placementWidth (triA i) at h
  unfold placementSpanX
  nlinarith [sq_pos_of_pos (placementOffset_pos n)]

/-- Strict width gap for the right-anchor-satellite rule. -/
theorem placement_gap_right (i : Fin n) :
    0 < placementWidth (triB i) + placementWidth (endsA n) -
      placementWidth (triB i ∪ endsA n) := by
  have hh : endsA n ∪ endsB n ⊆ triB i ∪ endsA n := by
    rw [Finset.union_comm]
    exact Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)
  rw [placementWidth_of_corners hh, placementWidth_endsA]
  have hx : placementOffset n ≤ |placementSpanX n - placementOffset n| := by
    rw [abs_of_pos (sub_pos.mpr (placementOffset_lt_spanX n))]
    linarith [one_lt_placementSpanX n, placementOffset_le_quarter n]
  have h := placement_triangle_bound siteB (placementSpanX n) i placementPosition_b hx
  change 1 + (placementOffset n) ^ 2 / 4 ≤ placementWidth (triB i) at h
  unfold placementSpanX
  nlinarith [sq_pos_of_pos (placementOffset_pos n)]

/-- Strict width gap for every satellite-pair rule `i < j`. -/
theorem placement_gap_satellites {i j : Fin n} (hij : i < j) :
    0 < placementWidth (satPair i j) + placementWidth (matchPair i j) -
      placementWidth (satPair i j ∪ matchPair i j) := by
  classical
  have hrect : (satPair i j ∪ matchPair i j).map (placementEmbedding n) =
      rectangle (placementOffset n) 0
        (placementHeight (siteInterior i)) (placementHeight (siteInterior j)) := by
    ext p
    simp only [satPair, matchPair, rectangle, Finset.map_union, Finset.map_insert,
      Finset.map_singleton, coe_placementEmbedding, placementPosition_z, placementPosition_a,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  change 0 < planarMeanWidth ((satPair i j).map (placementEmbedding n)) +
      planarMeanWidth ((matchPair i j).map (placementEmbedding n)) -
      planarMeanWidth ((satPair i j ∪ matchPair i j).map (placementEmbedding n))
  rw [hrect, planarMeanWidth_rectangle]
  simp only [satPair, matchPair, Finset.map_insert, Finset.map_singleton, coe_placementEmbedding,
    placementPosition_z, placementPosition_a, planarMeanWidth.map_pair, dist_xy_vert, sub_zero,
    abs_of_pos (placementOffset_pos n)]
  rw [abs_of_neg (by linarith [row_spacing hij, placementOffset_pos n] :
    placementHeight (siteInterior i) - placementHeight (siteInterior j) < 0)]
  linarith [row_spacing hij]

/-- Three locally readable site groups for an ordered anchor rule `q`. -/
structure RuleSites {n : ℕ} (q : Rule (Fin (n + 2))) where
  /-- Sites chosen inside the left antecedent fiber. -/
  L : Finset (PlacementSite n)
  /-- Sites chosen inside the right antecedent fiber. -/
  R : Finset (PlacementSite n)
  /-- Sites chosen inside the target fiber. -/
  T : Finset (PlacementSite n)
  /-- Left antecedent sites are nonempty. -/
  hL : L.Nonempty
  /-- Right antecedent sites are nonempty. -/
  hR : R.Nonempty
  /-- Target sites are nonempty. -/
  hT : T.Nonempty
  /-- Left sites lie in `siteFiber q.left`. -/
  left_sub : L ⊆ siteFiber q.left
  /-- Right sites lie in `siteFiber q.right`. -/
  right_sub : R ⊆ siteFiber q.right
  /-- Target sites lie in `siteFiber q.target`. -/
  target_sub : T ⊆ siteFiber q.target

namespace RuleSites

variable {q : Rule (Fin (n + 2))} (d : RuleSites q)

/-- Geometric condition enabling either an equality filter (strict gap) or a width-preserving
single-target copy. -/
@[expose] def Works (w : Finset (PlacementSite n) → ℝ) : Prop :=
  0 < w (d.L ∪ d.R) + w d.T - w ((d.L ∪ d.R) ∪ d.T) ∨
    ∃ s, d.T = {s} ∧ w (insert s (d.L ∪ d.R)) = w (d.L ∪ d.R)

/-- When the target group differs from both antecedent groups, `d.L ∪ d.R` and `d.T` are
disjoint. -/
theorem disjoint (hlt : q.left ≠ q.target) (hrt : q.right ≠ q.target) :
    Disjoint (d.L ∪ d.R) d.T := by
  refine Finset.disjoint_left.mpr fun x hx ht => ?_
  have he := mem_siteFiber.mp (d.target_sub ht)
  rcases Finset.mem_union.mp hx with h | h
  · exact hlt ((mem_siteFiber.mp (d.left_sub h)).symm.trans he)
  · exact hrt ((mem_siteFiber.mp (d.right_sub h)).symm.trans he)

/-- When `f q.left = f q.right`, `f ∘ siteGroup` is constant on `d.L ∪ d.R`. -/
theorem antecedent_const {α : Type*} (f : Fin (n + 2) → α) (h : f q.left = f q.right) :
    ∀ s ∈ d.L ∪ d.R, f (siteGroup s) = f q.left := by
  intro s hs
  rcases Finset.mem_union.mp hs with hL | hR
  · rw [mem_siteFiber.mp (d.left_sub hL)]
  · rw [mem_siteFiber.mp (d.right_sub hR), h]

/-- `f ∘ siteGroup` is constant on `d.T`. -/
theorem target_const {α : Type*} (f : Fin (n + 2) → α) :
    ∀ s ∈ d.T, f (siteGroup s) = f q.target :=
  fun _ hs => congrArg f (mem_siteFiber.mp (d.target_sub hs))

/-- Positive rescaling preserves `RuleSites.Works`. -/
theorem works_normalize {w v : Finset (PlacementSite n) → ℝ} {D : ℝ} (hD : 0 < D)
    (h : ∀ s : Finset (PlacementSite n), s.Nonempty → v s = w s / D)
    (hw : d.Works w) : d.Works v := by
  have hp := d.hL.mono (Finset.subset_union_left (s₂ := d.R))
  rcases hw with hg | ⟨s, hs, he⟩
  · left
    rw [h _ hp, h _ d.hT, h _ (hp.mono Finset.subset_union_left), ← add_div, ← sub_div]
    exact div_pos hg hD
  · exact Or.inr ⟨s, hs, by rw [h _ (Finset.insert_nonempty ..), he, h _ hp]⟩

end RuleSites

private theorem endsA_subset_fiber (n : ℕ) : endsA n ⊆ siteFiber 0 := by
  simp [endsA, Finset.insert_subset_iff]

private theorem endsB_subset_fiber (n : ℕ) : endsB n ⊆ siteFiber 1 := by
  simp [endsB, Finset.insert_subset_iff]

/-- Every two-anchor rule admits locally readable `RuleSites` satisfying `RuleSites.Works` under
`placementWidth`. -/
theorem exists_rule_sites (q : Rule (Fin (n + 2))) (hq : q ∈ anchorRules 0 1) :
    ∃ d : RuleSites q, d.Works placementWidth := by
  refine anchorRules_fin_cases (P := fun q => ∃ d : RuleSites q, d.Works placementWidth)
    ?_ ?_ ?_ ?_ hq
  · intro i
    refine ⟨⟨{siteA (siteInterior i)}, {siteB (siteInterior i)}, {siteZ i},
        by simp, by simp, by simp, by simp, by simp, by simp⟩, Or.inr ⟨siteZ i, rfl, ?_⟩⟩
    change placementWidth (insert (siteZ i) ({siteA (siteInterior i)} ∪ {siteB (siteInterior i)})) =
      placementWidth ({siteA (siteInterior i)} ∪ {siteB (siteInterior i)})
    rw [Finset.singleton_union]
    simpa only [bracket, Finset.union_singleton] using placement_bracket_copy i
  · intro i
    refine ⟨⟨endsA n, {siteZ i}, endsB n, by simp [endsA], by simp, by simp [endsB],
        endsA_subset_fiber n, by simp, endsB_subset_fiber n⟩, Or.inl ?_⟩
    simpa [triA, Finset.union_singleton] using placement_gap_left i
  · intro i
    refine ⟨⟨endsB n, {siteZ i}, endsA n, by simp [endsB], by simp, by simp [endsA],
        endsB_subset_fiber n, by simp, endsA_subset_fiber n⟩, Or.inl ?_⟩
    simpa [triB, Finset.union_singleton] using placement_gap_right i
  · intro i j hij
    refine ⟨⟨{siteZ i}, {siteZ j}, matchPair i j, by simp, by simp, by simp [matchPair],
        by simp, by simp, by simp [matchPair, Finset.insert_subset_iff]⟩, Or.inl ?_⟩
    simpa [satPair] using placement_gap_satellites hij

end Placement

end Cslib.Combinatorics.Sunflowers
