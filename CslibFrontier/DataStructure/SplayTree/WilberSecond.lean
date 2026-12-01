/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.WilberFirst

/-!
# Arboral Satisfaction, Independent Rectangles, and Wilber's Second Lower Bound

This module proves Wilber's second lower bound (the **Funnel Bound**, [Wilber1989]) on the cost of
every binary search tree execution serving an access sequence `xs`, via the geometric
arboral-satisfaction and independent-rectangles framework of
[DemaineHarmonIaconoKanePatrascu2009].

## Proof architecture

1. **Arboral satisfaction of BST executions (`ArborallySatisfied`, `executionPoints`,
   `arborallySatisfied_executionPoints`):** Any `TouchedExecution` on `xs` induces the 2D execution
   point set `E = {(k, i) | k ∈ touchedAt i} ⊆ α × Fin xs.length` of size `|E| = e.cost`,
   containing all access points `X = {(xs[i], i)}`. Using `topNode` and `UntouchedPreserved`, every
   pair of points in `E` not sharing a row or column spans a closed axis-aligned box containing a
   third point of `E`.

2. **Independent rectangles lower bound (`Rect`, `IndependentRects`, `card_independentRects_le`):**
   A finite set `I` of non-degenerate rectangles is independent over `X` if every `R ∈ I` has both
   defining point-corners in `X`, contains no other point of `X`, and no two distinct rectangles
   in `I` have any of the four geometric corners of one in the strict open interior of the other.
   By induction on `|E \ X|` (inserting one extra point `r ∈ E \ X` at a time and splitting the
   rectangles containing `r` into quadrant sub-rectangles while bounding the killed rectangles via
   a non-crossing bipartite graph lemma and order-duality `αᵒᵈ`), every arborally satisfied
   superset `E ⊇ X` satisfies `I.card ≤ 12 * (E \ X).card`.

3. **Wilber's Second Lower Bound (`funnelScan`, `funnelOf`, `funnelAlter`, `wilberSecond`,
   `wilberSecond_le_twelve_mul_cost`, `wilberSecond_le_twelve_mul_stepCost`):** For each access
   `j`, `funnelOf xs j` scans backward from `j - 1` down to the previous access of `xs[j]`,
   recording keys that strictly tighten the open interval `(lo, hi)` around `xs[j]`, and
   `funnelAlter xs j` counts left/right alternations in this funnel. Each alternating pair
   maps injectively to an unsatisfied rectangle of `accessPoints xs`, and the resulting collection
   satisfies `IndependentRects`, yielding `wilberSecond xs ≤ 12 * (e.cost - xs.length)` and hence
   `wilberSecond xs ≤ 12 * e.touchedCost ≤ 12 * e.stepCost`.

## Main definitions

* `inBox`, `ArborallySatisfied`, `executionPoints`, `accessPoints`: 2D execution point sets and
  the arboral satisfaction predicate.
* `Rect`, `IndependentRects`: axis-aligned rectangles spanned by point pairs and the independent
  unsatisfied rectangles predicate.
* `funnelScan`, `funnelOf`, `funnelAlter`, `wilberSecond`: backward funnel scan, per-access
  funnel alternations, and Wilber's second lower bound.

## Main results

* `arborallySatisfied_executionPoints`: every `TouchedExecution` yields an arborally satisfied
  point set of size `e.cost` containing `accessPoints xs`.
* `card_independentRects_le`: `I.card ≤ 12 * (E \ X).card` for any arborally satisfied `E ⊇ X`
  and `IndependentRects X I`.
* `wilberSecond_le_twelve_mul_cost_sub`, `wilberSecond_le_twelve_mul_cost`,
  `wilberSecond_le_twelve_mul_touchedCost`, `wilberSecond_le_twelve_mul_stepCost`:
  **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]) for all touched-subtree and
  pointer-and-rotation BST executions.

## References

* [Wilber1989] Robert Wilber, *Lower Bounds for Accessing Binary Search Trees with Rotations*,
  SIAM Journal on Computing 18(1), 56–67, 1989 (cited at topic level; journal full text not
  inspected).
* [DemaineHarmonIaconoKanePatrascu2009] Erik D. Demaine, Dion Harmon, John Iacono, Daniel M.
  Kane, and Mihai Pătraşcu, *The Geometry of Binary Search Trees*, SODA 2009, pp. 496–505 (cited
  at topic level; proceedings full text not inspected).
-/

public section

namespace Cslib.DataStructure.SplayTree

open Cslib.DataStructure.SearchTree (elements Ordered)

/-! ### Arboral Satisfaction of BST Executions -/

section ArboralSatisfaction

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Point `r` lies in the closed axis-aligned bounding box of `p` and `q`. -/
@[expose] def inBox (p q r : α × β) : Prop :=
  min p.1 q.1 ≤ r.1 ∧ r.1 ≤ max p.1 q.1 ∧ min p.2 q.2 ≤ r.2 ∧ r.2 ≤ max p.2 q.2

private theorem inBox_comm (p q r : α × β) : inBox p q r ↔ inBox q p r := by
  simp only [inBox, min_comm, max_comm]

/-- A finite 2D point set `E` is **arborally satisfied** ([DemaineHarmonIaconoKanePatrascu2009])
if every pair of points in `E` with distinct `x`- and `y`-coordinates spans a closed bounding box
containing a third point of `E`. -/
@[expose] def ArborallySatisfied (E : Finset (α × β)) : Prop :=
  ∀ p ∈ E, ∀ q ∈ E, p.1 ≠ q.1 → p.2 ≠ q.2 → ∃ r ∈ E, inBox p q r ∧ r ≠ p ∧ r ≠ q

/-- The 2D access point set `{(xs[i], i) | i : Fin xs.length}`. -/
@[expose] def accessPoints (xs : List α) : Finset (α × Fin xs.length) :=
  Finset.univ.image fun i : Fin xs.length => (xs[i], i)

theorem card_accessPoints (xs : List α) : (accessPoints xs).card = xs.length := by
  rw [accessPoints, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    Finset.card_univ, Fintype.card_fin]

/-- The 2D execution point set `{(k, i) | k ∈ e.touchedAt i}` of a `TouchedExecution`. -/
@[expose] def executionPoints {t : BinaryTree α} {xs : List α}
    (e : TouchedExecution t xs) : Finset (α × Fin xs.length) :=
  Finset.univ.biUnion fun i : Fin xs.length => (e.touchedAt i).image (·, i)

theorem mem_executionPoints {t : BinaryTree α} {xs : List α} (e : TouchedExecution t xs)
    (k : α) (i : Fin xs.length) :
    (k, i) ∈ executionPoints e ↔ k ∈ e.touchedAt i := by
  simp only [executionPoints, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.mk.injEq]
  exact ⟨fun ⟨j, a, ha, hka, hji⟩ => hka ▸ hji ▸ ha, fun hk => ⟨i, k, hk, rfl, rfl⟩⟩

theorem accessPoints_subset_executionPoints {t : BinaryTree α} {xs : List α}
    (e : TouchedExecution t xs) :
    accessPoints xs ⊆ executionPoints e := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  exact (mem_executionPoints e xs[i] i).mpr (e.step_spec i).2

theorem card_executionPoints {t : BinaryTree α} {xs : List α} (e : TouchedExecution t xs) :
    (executionPoints e).card = e.cost := by
  rw [e.cost_eq_sum, executionPoints, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpi hpj
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpi
    obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hpj
    exact hij (Prod.mk.inj h2).2.symm

private theorem subtreeAt_treeAt_eq_of_not_touched {t : BinaryTree α} {xs : List α}
    (e : TouchedExecution t xs) {u : α} (hu : u ∈ elements t)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ xs.length)
    (hnot : ∀ j : Fin xs.length, a ≤ j.val → j.val < b → u ∉ e.touchedAt j) :
    subtreeAt u (e.treeAt ⟨b, Nat.lt_succ_of_le hb⟩) =
      subtreeAt u (e.treeAt ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hb' : b < xs.length := Nat.lt_of_succ_le hb
      let jb : Fin xs.length := ⟨b, hb'⟩
      have hpres := (e.step_spec jb).1
      have hu_b : u ∈ elements (e.treeAt jb.castSucc) := (e.elements_treeAt jb.castSucc).symm ▸ hu
      have hstep := hpres.subtree_eq u hu_b (hnot jb (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self b))
      have hrec := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt hb')
        (fun j hj1 hj2 => hnot j hj1 (Nat.lt_succ_of_lt hj2))
      exact hstep.trans hrec

/-- Every `TouchedExecution` starting from an `Ordered` BST yields an arborally satisfied 2D point
set `executionPoints e` ([DemaineHarmonIaconoKanePatrascu2009]). -/
theorem arborallySatisfied_executionPoints {t : BinaryTree α} (ht : Ordered t) {xs : List α}
    (e : TouchedExecution t xs) :
    ArborallySatisfied (executionPoints e) := by
  have haux : ∀ p ∈ executionPoints e, ∀ q ∈ executionPoints e,
      p.1 ≠ q.1 → p.2 < q.2 → ∃ r ∈ executionPoints e, inBox p q r ∧ r ≠ p ∧ r ≠ q := by
    intro p hp q hq hxne htlt
    rcases p with ⟨x₁, t₁⟩; rcases q with ⟨x₂, t₂⟩
    dsimp only at hxne htlt
    have hx₁_touch : x₁ ∈ e.touchedAt t₁ := (mem_executionPoints e x₁ t₁).mp hp
    have hx₂_touch : x₂ ∈ e.touchedAt t₂ := (mem_executionPoints e x₂ t₂).mp hq
    have hx₁_t : x₁ ∈ elements t :=
      e.elements_treeAt t₁.castSucc ▸ (e.step_spec t₁).1.touched_subset hx₁_touch
    have hx₂_t : x₂ ∈ elements t :=
      e.elements_treeAt t₂.castSucc ▸ (e.step_spec t₂).1.touched_subset hx₂_touch
    set a := min x₁ x₂
    set b := max x₁ x₂
    let A : Finset α := (elements t).filter fun z => a ≤ z ∧ z ≤ b
    have hx₁_A : x₁ ∈ A := Finset.mem_filter.mpr ⟨hx₁_t, min_le_left _ _, le_max_left _ _⟩
    have hx₂_A : x₂ ∈ A := Finset.mem_filter.mpr ⟨hx₂_t, min_le_right _ _, le_max_right _ _⟩
    have hT1 : Ordered (e.treeAt t₁.succ) := e.ordered_treeAt ht t₁.succ
    have hA_sub : A ⊆ elements (e.treeAt t₁.succ) := by
      rw [e.elements_treeAt t₁.succ]
      exact Finset.filter_subset _ _
    have hA_conv : OrderConvex (elements (e.treeAt t₁.succ)) A := by
      intro u hu v hv y hy huy hyv
      rw [e.elements_treeAt t₁.succ] at hy
      obtain ⟨_, hau, _⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, _, hvb⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hy, hau.trans huy.le, hyv.le.trans hvb⟩
    obtain ⟨w, hwA, _, hw_anc⟩ :=
      topNode_eq_some_of_orderConvex hT1 hA_sub ⟨x₁, hx₁_A⟩ hA_conv
    obtain ⟨_, haw, hwb⟩ := Finset.mem_filter.mp hwA
    by_cases hwx : w = x₁
    · subst hwx
      by_cases hmid : ∃ j : Fin xs.length, t₁.val + 1 ≤ j.val ∧ j.val < t₂.val ∧
          w ∈ e.touchedAt j
      · obtain ⟨j, hj1, hj2, hwj⟩ := hmid
        refine ⟨(w, j), (mem_executionPoints e w j).mpr hwj,
          ⟨haw, hwb, ?_, ?_⟩, fun h => ?_, fun h => ?_⟩
        · simp only [min_eq_left htlt.le]; exact Fin.le_def.mpr (by omega)
        · simp only [max_eq_right htlt.le]; exact Fin.le_def.mpr (by omega)
        · have := congrArg (fun p : α × Fin xs.length => p.2.val) h; dsimp at this; omega
        · have := congrArg (fun p : α × Fin xs.length => p.2.val) h; dsimp at this; omega
      · push Not at hmid
        have hsub_eq := subtreeAt_treeAt_eq_of_not_touched e hx₁_t
          (Nat.succ_le_of_lt htlt) (Nat.le_of_lt t₂.isLt) hmid
        have hanc_t2 : Ancestor (e.treeAt t₂.castSucc) w x₂ := by
          have h1 : Ancestor (e.treeAt t₁.succ) w x₂ := hw_anc x₂ hx₂_A
          rw [Ancestor] at h1 ⊢
          exact hsub_eq.symm ▸ h1
        have hw_t2 : w ∈ e.touchedAt t₂ := (e.step_spec t₂).1.upper_before w x₂ hanc_t2 hx₂_touch
        refine ⟨(w, t₂), (mem_executionPoints e w t₂).mpr hw_t2,
          ⟨haw, hwb, ?_, ?_⟩, fun h => ?_, fun h => ?_⟩
        · simp only [min_eq_left htlt.le]; exact htlt.le
        · simp only [max_eq_right htlt.le]; exact le_rfl
        · exact htlt.ne' (Prod.mk.inj h).2
        · exact hxne (Prod.mk.inj h).1
    · have hw_t1 : w ∈ e.touchedAt t₁ :=
        (e.step_spec t₁).1.upper_after w x₁ (hw_anc x₁ hx₁_A) hx₁_touch
      refine ⟨(w, t₁), (mem_executionPoints e w t₁).mpr hw_t1,
        ⟨haw, hwb, ?_, ?_⟩, fun h => hwx (Prod.mk.inj h).1, fun h => htlt.ne (Prod.mk.inj h).2⟩
      · simp only [min_eq_left htlt.le]; exact le_rfl
      · simp only [max_eq_right htlt.le]; exact htlt.le
  intro p hp q hq hxne htne
  rcases lt_or_gt_of_ne htne with hlt | hgt
  · exact haux p hp q hq hxne hlt
  · obtain ⟨r, hr, hbox, hrq, hrp⟩ := haux q hq p hp hxne.symm hgt
    exact ⟨r, hr, (inBox_comm p q r).mpr hbox, hrp, hrq⟩

end ArboralSatisfaction

/-! ### Independent Unsatisfied Rectangles Lower Bound -/

section IndependentRectangles

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- An axis-aligned rectangle spanned by a bottom point-corner `bot` and top point-corner `top`. -/
@[ext]
structure Rect (α β : Type*) where
  /-- Bottom point-corner `(x₁, t₁)`. -/
  bot : α × β
  /-- Top point-corner `(x₂, t₂)`. -/
  top : α × β
  deriving DecidableEq

/-- Left `x`-coordinate of `R`. -/
@[expose] def Rect.xLo (R : Rect α β) : α := min R.bot.1 R.top.1

/-- Right `x`-coordinate of `R`. -/
@[expose] def Rect.xHi (R : Rect α β) : α := max R.bot.1 R.top.1

/-- Bottom `t`-coordinate of `R`. -/
@[expose] def Rect.tLo (R : Rect α β) : β := R.bot.2

/-- Top `t`-coordinate of `R`. -/
@[expose] def Rect.tHi (R : Rect α β) : β := R.top.2

/-- Non-degeneracy of a rectangle (`bot.1 ≠ top.1` and `bot.2 < top.2`). -/
@[expose] def Rect.Valid (R : Rect α β) : Prop := R.bot.1 ≠ R.top.1 ∧ R.bot.2 < R.top.2

/-- Closed box membership in `R`. -/
@[expose] def Rect.Contains (R : Rect α β) (p : α × β) : Prop :=
  R.xLo ≤ p.1 ∧ p.1 ≤ R.xHi ∧ R.tLo ≤ p.2 ∧ p.2 ≤ R.tHi

/-- Strict open interior membership in `R`. -/
@[expose] def Rect.InInterior (R : Rect α β) (p : α × β) : Prop :=
  R.xLo < p.1 ∧ p.1 < R.xHi ∧ R.tLo < p.2 ∧ p.2 < R.tHi

/-- `R₁` has one of its four geometric corners strictly inside the open interior of `R₂`. -/
@[expose] def Rect.HasCornerInInterior (R₁ R₂ : Rect α β) : Prop :=
  R₂.InInterior (R₁.xLo, R₁.tLo) ∨ R₂.InInterior (R₁.xLo, R₁.tHi) ∨
    R₂.InInterior (R₁.xHi, R₁.tLo) ∨ R₂.InInterior (R₁.xHi, R₁.tHi)

/-- `R` is valid, has both point-corners in `X`, and contains no other point of `X`. -/
@[expose] def Rect.UnsatisfiedIn (R : Rect α β) (X : Finset (α × β)) : Prop :=
  R.Valid ∧ R.bot ∈ X ∧ R.top ∈ X ∧ ∀ u ∈ X, R.Contains u → u = R.bot ∨ u = R.top

/-- `I` is a finite set of **independent unsatisfied rectangles** over `X`
([DemaineHarmonIaconoKanePatrascu2009]): every `R ∈ I` is unsatisfied in `X`, and no two
distinct rectangles in `I` place a geometric corner of one in the strict interior of the other. -/
@[expose] def IndependentRects (X : Finset (α × β)) (I : Finset (Rect α β)) : Prop :=
  (∀ R ∈ I, R.UnsatisfiedIn X) ∧
    ∀ R₁ ∈ I, ∀ R₂ ∈ I, R₁ ≠ R₂ → ¬ R₁.HasCornerInInterior R₂

private theorem Rect.contains_bot {R : Rect α β} (h : R.Valid) : R.Contains R.bot :=
  ⟨min_le_left _ _, le_max_left _ _, le_rfl, h.2.le⟩

private theorem Rect.contains_top {R : Rect α β} (h : R.Valid) : R.Contains R.top :=
  ⟨min_le_right _ _, le_max_right _ _, h.2.le, le_rfl⟩

/-- Non-crossing bipartite graph bound: a bipartite edge set `G ⊆ A ×ˢ B` on linearly ordered
vertex sets with no crossing pair `e₁.1 < e₂.1 ∧ e₁.2 < e₂.2` has at most `A.card + B.card`
edges. -/
private theorem card_nonCrossing_le {ι₁ ι₂ : Type*} [LinearOrder ι₁] [LinearOrder ι₂]
    {A : Finset ι₁} {B : Finset ι₂} {G : Finset (ι₁ × ι₂)}
    (hsub : G ⊆ A ×ˢ B)
    (hnc : ∀ e₁ ∈ G, ∀ e₂ ∈ G, ¬ (e₁.1 < e₂.1 ∧ e₁.2 < e₂.2)) :
    G.card ≤ A.card + B.card := by
  classical
  have hgen : ∀ n : ℕ, ∀ {A : Finset ι₁} {B : Finset ι₂} {G : Finset (ι₁ × ι₂)},
      A.card + B.card = n → G ⊆ A ×ˢ B →
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, ¬ (e₁.1 < e₂.1 ∧ e₁.2 < e₂.2)) → G.card ≤ A.card + B.card := by
    intro n
    induction n with
    | zero =>
      intro A B G hsum hsub _
      have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
      have hG : G = ∅ := Finset.subset_empty.mp (by simpa [hA] using hsub)
      simp [hG]
    | succ n ih =>
      intro A B G hsum hsub hnc
      by_cases hGne : G.Nonempty
      · have hA_img : (G.image Prod.fst).Nonempty := hGne.image _
        let a₀ := (G.image Prod.fst).min' hA_img
        have ha₀_img : a₀ ∈ G.image Prod.fst := Finset.min'_mem _ hA_img
        let Ga := G.filter fun e => e.1 = a₀
        have hGa_ne : Ga.Nonempty := by
          obtain ⟨e, heG, hea⟩ := Finset.mem_image.mp ha₀_img
          exact ⟨e, Finset.mem_filter.mpr ⟨heG, hea⟩⟩
        let b₀ := (Ga.image Prod.snd).max' (hGa_ne.image _)
        have hb₀_img : b₀ ∈ Ga.image Prod.snd := Finset.max'_mem _ (hGa_ne.image _)
        have he₀G : (a₀, b₀) ∈ G := by
          obtain ⟨e, heGa, heb⟩ := Finset.mem_image.mp hb₀_img
          obtain ⟨heG, hea⟩ := Finset.mem_filter.mp heGa
          rcases e with ⟨a, b⟩; dsimp at hea heb; subst hea; subst heb; exact heG
        have ha₀A : a₀ ∈ A := (Finset.mem_product.mp (hsub he₀G)).1
        have hb₀B : b₀ ∈ B := (Finset.mem_product.mp (hsub he₀G)).2
        by_cases huniq : ∀ e ∈ Ga, e = (a₀, b₀)
        · let G' := G.erase (a₀, b₀)
          have hsub' : G' ⊆ (A.erase a₀) ×ˢ B := by
            intro e he
            obtain ⟨hne, heG⟩ := Finset.mem_erase.mp he
            obtain ⟨he1, he2⟩ := Finset.mem_product.mp (hsub heG)
            refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨?_, he1⟩, he2⟩
            intro hea
            exact hne (huniq e (Finset.mem_filter.mpr ⟨heG, hea⟩))
          have hsum' : (A.erase a₀).card + B.card = n := by
            rw [Finset.card_erase_of_mem ha₀A]
            have : 1 ≤ A.card := Finset.card_pos.mpr ⟨a₀, ha₀A⟩
            omega
          have hih := ih hsum' hsub' fun e₁ he₁ e₂ he₂ =>
            hnc e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂)
          have hcard : G.card = G'.card + 1 := (Finset.card_erase_add_one he₀G).symm
          omega
        · push Not at huniq
          obtain ⟨e₁, he₁Ga, he₁_ne⟩ := huniq
          obtain ⟨he₁G, he₁a⟩ := Finset.mem_filter.mp he₁Ga
          have hb₁_lt : e₁.2 < b₀ := by
            have hle : e₁.2 ≤ b₀ :=
              Finset.le_max' (Ga.image Prod.snd) e₁.2 (Finset.mem_image.mpr ⟨e₁, he₁Ga, rfl⟩)
            refine lt_of_le_of_ne hle fun hbe => he₁_ne (Prod.ext he₁a hbe)
          let G' := G.erase (a₀, b₀)
          have hsub' : G' ⊆ A ×ˢ (B.erase b₀) := by
            intro e he
            obtain ⟨hne, heG⟩ := Finset.mem_erase.mp he
            obtain ⟨he1, he2⟩ := Finset.mem_product.mp (hsub heG)
            refine Finset.mem_product.mpr ⟨he1, Finset.mem_erase.mpr ⟨?_, he2⟩⟩
            intro heb
            have ha_le : a₀ ≤ e.1 :=
              Finset.min'_le (G.image Prod.fst) e.1 (Finset.mem_image.mpr ⟨e, heG, rfl⟩)
            have ha_lt : a₀ < e.1 :=
              lt_of_le_of_ne ha_le fun hea => hne (Prod.ext hea.symm heb)
            exact hnc e₁ he₁G e heG ⟨he₁a.symm ▸ ha_lt, heb ▸ hb₁_lt⟩
          have hsum' : A.card + (B.erase b₀).card = n := by
            rw [Finset.card_erase_of_mem hb₀B]
            have : 1 ≤ B.card := Finset.card_pos.mpr ⟨b₀, hb₀B⟩
            omega
          have hih := ih hsum' hsub' fun e₁ he₁ e₂ he₂ =>
            hnc e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂)
          have hcard : G.card = G'.card + 1 := (Finset.card_erase_add_one he₀G).symm
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hGne]; simp
  exact hgen (A.card + B.card) rfl hsub hnc

/-- Two-interval overlap bound on a linear order. -/
private theorem card_add_card_le_union_add_one {ι : Type*} [LinearOrder ι]
    {A B : Finset ι} (hle : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) :
    A.card + B.card ≤ (A ∪ B).card + 1 := by
  classical
  have hinter : (A ∩ B).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
    obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyA, hyB⟩ := Finset.mem_inter.mp hy
    exact le_antisymm (hle x hxA y hyB) (hle y hyA x hxB)
  have h := Finset.card_union_add_card_inter A B
  omega

/-- Three-interval overlap bound: if `A ≤ B ≤ C` elementwise inside `U`, then
`A.card + B.card + C.card ≤ U.card + 2`. -/
private theorem card_three_ordered_subsets_le {ι : Type*} [LinearOrder ι]
    {U A B C : Finset ι} (hAU : A ⊆ U) (hBU : B ⊆ U) (hCU : C ⊆ U)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) (hBC : ∀ b ∈ B, ∀ c ∈ C, b ≤ c)
    (hAC : ∀ a ∈ A, ∀ c ∈ C, a ≤ c) :
    A.card + B.card + C.card ≤ U.card + 2 := by
  classical
  have h1 := card_add_card_le_union_add_one hAB
  have hAB_C : ∀ w ∈ A ∪ B, ∀ c ∈ C, w ≤ c := fun w hw c hc =>
    (Finset.mem_union.mp hw).elim (fun h => hAC w h c hc) (fun h => hBC w h c hc)
  have h2 := card_add_card_le_union_add_one hAB_C
  have hsub : (A ∪ B) ∪ C ⊆ U := Finset.union_subset (Finset.union_subset hAU hBU) hCU
  have hcard : ((A ∪ B) ∪ C).card ≤ U.card := Finset.card_le_card hsub
  omega

/-- Horizontal reflection `x ↦ OrderDual.toDual x` on 2D points. -/
private def flipXPt (p : α × β) : αᵒᵈ × β := (OrderDual.toDual p.1, p.2)

/-- Horizontal reflection on rectangles, exchanging up-left and up-right orientations. -/
private def flipXRect (R : Rect α β) : Rect αᵒᵈ β := ⟨flipXPt R.bot, flipXPt R.top⟩

omit [LinearOrder α] [LinearOrder β] in
private theorem flipXPt_inj : Function.Injective (flipXPt (α := α) (β := β)) := fun _ _ h =>
  Prod.ext (OrderDual.toDual.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

omit [LinearOrder α] [LinearOrder β] in
private theorem flipXRect_inj : Function.Injective (flipXRect (α := α) (β := β)) := fun _ _ h =>
  Rect.ext (flipXPt_inj (congrArg Rect.bot h)) (flipXPt_inj (congrArg Rect.top h))

omit [LinearOrder β] in
private theorem flipXRect_xLo (R : Rect α β) :
    (flipXRect R).xLo = OrderDual.toDual R.xHi := rfl

omit [LinearOrder β] in
private theorem flipXRect_xHi (R : Rect α β) :
    (flipXRect R).xHi = OrderDual.toDual R.xLo := rfl

private theorem flipXRect_contains (R : Rect α β) (p : α × β) :
    (flipXRect R).Contains (flipXPt p) ↔ R.Contains p := by
  simp only [Rect.Contains, flipXRect, flipXPt, Rect.tLo, Rect.tHi, Rect.xLo, Rect.xHi]
  change OrderDual.toDual (max R.bot.1 R.top.1) ≤ OrderDual.toDual p.1 ∧
      OrderDual.toDual p.1 ≤ OrderDual.toDual (min R.bot.1 R.top.1) ∧ _ ↔ _
  simp only [OrderDual.toDual_le_toDual]
  tauto

private theorem flipXRect_inInterior (R : Rect α β) (p : α × β) :
    (flipXRect R).InInterior (flipXPt p) ↔ R.InInterior p := by
  simp only [Rect.InInterior, flipXRect, flipXPt, Rect.tLo, Rect.tHi, Rect.xLo, Rect.xHi]
  change OrderDual.toDual (max R.bot.1 R.top.1) < OrderDual.toDual p.1 ∧
      OrderDual.toDual p.1 < OrderDual.toDual (min R.bot.1 R.top.1) ∧ _ ↔ _
  simp only [OrderDual.toDual_lt_toDual]
  tauto

private theorem flipXRect_hasCornerInInterior (R₁ R₂ : Rect α β) :
    (flipXRect R₁).HasCornerInInterior (flipXRect R₂) ↔ R₁.HasCornerInInterior R₂ := by
  simp only [Rect.HasCornerInInterior, flipXRect, Rect.tLo, Rect.tHi]
  change (flipXRect R₂).InInterior (flipXPt (R₁.xHi, R₁.tLo)) ∨
      (flipXRect R₂).InInterior (flipXPt (R₁.xHi, R₁.tHi)) ∨
      (flipXRect R₂).InInterior (flipXPt (R₁.xLo, R₁.tLo)) ∨
      (flipXRect R₂).InInterior (flipXPt (R₁.xLo, R₁.tHi)) ↔ _
  simp only [flipXRect_inInterior]
  tauto

private theorem independentRects_flipX {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) :
    IndependentRects (X.image flipXPt) (I.image flipXRect) := by
  refine ⟨fun R' hR' => ?_, fun R₁' hR₁' R₂' hR₂' hne => ?_⟩
  · obtain ⟨R, hRI, rfl⟩ := Finset.mem_image.mp hR'
    obtain ⟨⟨hx, ht⟩, hbot, htop, hunsat⟩ := hI.1 R hRI
    refine ⟨⟨fun h => hx (OrderDual.toDual.injective h), ht⟩,
      Finset.mem_image_of_mem _ hbot, Finset.mem_image_of_mem _ htop, fun u' hu' hcont => ?_⟩
    obtain ⟨u, huX, rfl⟩ := Finset.mem_image.mp hu'
    rcases hunsat u huX ((flipXRect_contains R u).mp hcont) with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp hR₁'
    obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp hR₂'
    have hne' : R₁ ≠ R₂ := fun h => hne (h ▸ rfl)
    rw [flipXRect_hasCornerInInterior]
    exact hI.2 R₁ hR₁ R₂ hR₂ hne'

/-- Strict anti-ordering from pairwise coordinate non-dominance. -/
private theorem anti_of_not_le {a b : α × β} (hne : a ≠ b)
    (h12 : ¬ (a.1 ≤ b.1 ∧ a.2 ≤ b.2)) (h21 : ¬ (b.1 ≤ a.1 ∧ b.2 ≤ a.2)) :
    (a.1 < b.1 ∧ b.2 < a.2) ∨ (b.1 < a.1 ∧ a.2 < b.2) := by
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact .inl ⟨hlt, lt_of_not_ge fun hle => h12 ⟨hlt.le, hle⟩⟩
  · rcases lt_trichotomy a.2 b.2 with hlt | heq2 | hgt
    · exact (h12 ⟨heq.le, hlt.le⟩).elim
    · exact (hne (Prod.ext heq heq2)).elim
    · exact (h21 ⟨heq.ge, hgt.le⟩).elim
  · exact .inr ⟨hgt, lt_of_not_ge fun hle => h21 ⟨hgt.le, hle⟩⟩

/-- Strict anti-ordering of bottom-left corners of up-right rectangles containing `r ∉ X`. -/
private theorem upRight_bot_anti {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X)
    {R₁ R₂ : Rect α β} (hR₁ : R₁ ∈ I) (hR₂ : R₂ ∈ I)
    (hc₁ : R₁.Contains r) (hc₂ : R₂.Contains r)
    (hu₁ : R₁.bot.1 < R₁.top.1) (hu₂ : R₂.bot.1 < R₂.top.1)
    (hne : R₁.bot ≠ R₂.bot) :
    (R₁.bot.1 < R₂.bot.1 ∧ R₂.bot.2 < R₁.bot.2) ∨
      (R₂.bot.1 < R₁.bot.1 ∧ R₁.bot.2 < R₂.bot.2) := by
  have h1 := hc₁; have h2 := hc₂
  simp only [Rect.Contains, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
    min_eq_left hu₁.le, max_eq_right hu₁.le] at h1
  simp only [Rect.Contains, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
    min_eq_left hu₂.le, max_eq_right hu₂.le] at h2
  have hnot : ∀ {A B : Rect α β}, A ∈ I → B ∈ I → A.bot.1 < A.top.1 →
      A.bot.1 ≤ r.1 → r.1 ≤ A.top.1 → A.bot.2 ≤ r.2 → r.2 ≤ A.top.2 →
      B.bot.1 ≤ r.1 → B.bot.2 ≤ r.2 → A.bot ≠ B.bot →
      ¬ (A.bot.1 ≤ B.bot.1 ∧ A.bot.2 ≤ B.bot.2) := by
    intro A B hAI hBI huA ha1 hb1 hc1 hd1 ha2 hc2 hneAB ⟨hx, ht⟩
    have hcont : A.Contains B.bot := by
      simp only [Rect.Contains, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
        min_eq_left huA.le, max_eq_right huA.le]
      exact ⟨hx, ha2.trans hb1, ht, hc2.trans hd1⟩
    rcases (hI.1 A hAI).2.2.2 B.bot (hI.1 B hBI).2.1 hcont with heq | heq
    · exact hneAB heq.symm
    · have hbr : B.bot = r := Prod.ext
        (le_antisymm ha2 (hb1.trans (heq ▸ le_rfl)))
        (le_antisymm hc2 (hd1.trans (heq ▸ le_rfl)))
      exact hr (hbr ▸ (hI.1 B hBI).2.1)
  exact anti_of_not_le hne (hnot hR₁ hR₂ hu₁ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 h2.1 h2.2.2.1 hne)
    (hnot hR₂ hR₁ hu₂ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 h1.1 h1.2.2.1 hne.symm)

/-- Strict anti-ordering of top-right corners of up-right rectangles containing `r ∉ X`. -/
private theorem upRight_top_anti {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X)
    {R₁ R₂ : Rect α β} (hR₁ : R₁ ∈ I) (hR₂ : R₂ ∈ I)
    (hc₁ : R₁.Contains r) (hc₂ : R₂.Contains r)
    (hu₁ : R₁.bot.1 < R₁.top.1) (hu₂ : R₂.bot.1 < R₂.top.1)
    (hne : R₁.top ≠ R₂.top) :
    (R₁.top.1 < R₂.top.1 ∧ R₂.top.2 < R₁.top.2) ∨
      (R₂.top.1 < R₁.top.1 ∧ R₁.top.2 < R₂.top.2) := by
  have h1 := hc₁; have h2 := hc₂
  simp only [Rect.Contains, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
    min_eq_left hu₁.le, max_eq_right hu₁.le] at h1
  simp only [Rect.Contains, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
    min_eq_left hu₂.le, max_eq_right hu₂.le] at h2
  have hnot : ∀ {A B : Rect α β}, A ∈ I → B ∈ I → B.bot.1 < B.top.1 →
      B.bot.1 ≤ r.1 → r.1 ≤ B.top.1 → B.bot.2 ≤ r.2 → r.2 ≤ B.top.2 →
      r.1 ≤ A.top.1 → r.2 ≤ A.top.2 → A.top ≠ B.top →
      ¬ (A.top.1 ≤ B.top.1 ∧ A.top.2 ≤ B.top.2) := by
    intro A B hAI hBI huB ha2 hb2 hc2 hd2 hb1 hd1 hneAB ⟨hx, ht⟩
    have hcont : B.Contains A.top := by
      simp only [Rect.Contains, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
        min_eq_left huB.le, max_eq_right huB.le]
      exact ⟨ha2.trans hb1, hx, hc2.trans hd1, ht⟩
    rcases (hI.1 B hBI).2.2.2 A.top (hI.1 A hAI).2.2.1 hcont with heq | heq
    · have har : A.top = r := Prod.ext
        (le_antisymm (heq ▸ ha2) hb1)
        (le_antisymm (heq ▸ hc2) hd1)
      exact hr (har ▸ (hI.1 A hAI).2.2.1)
    · exact hneAB heq
  exact anti_of_not_le hne (hnot hR₁ hR₂ hu₂ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 h1.2.1 h1.2.2.2 hne)
    (hnot hR₂ hR₁ hu₁ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 h2.2.1 h2.2.2.2 hne.symm)

open scoped Classical in
/-- Bound on the number of up-right (`bot.1 < top.1`) rectangles in `I` containing `r ∉ X`:
splitting them at `r` retains all but at most `6` rectangles. -/
private theorem card_upRight_hit_le {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X) :
    let S := I.filter fun R => R.Contains r ∧ R.bot.1 < R.top.1
    let PL := (S.image Rect.bot).filter fun p => p.1 < r.1 ∧ p.2 < r.2
    let PR := (S.image Rect.top).filter fun q => r.1 < q.1 ∧ r.2 < q.2
    S.card ≤ PL.card + PR.card + 6 := by
  intro S PL PR
  have hS : ∀ R ∈ S, R ∈ I ∧ R.Contains r ∧ R.bot.1 < R.top.1 ∧ R.bot.2 < R.top.2 ∧
      R.bot.1 ≤ r.1 ∧ r.1 ≤ R.top.1 ∧ R.bot.2 ≤ r.2 ∧ r.2 ≤ R.top.2 := by
    intro R hR
    obtain ⟨hRI, hc, hu⟩ := Finset.mem_filter.mp hR
    have hc' := hc
    simp only [Rect.Contains, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
      min_eq_left hu.le, max_eq_right hu.le] at hc'
    exact ⟨hRI, hc, hu, (hI.1 R hRI).1.2, hc'.1, hc'.2.1, hc'.2.2.1, hc'.2.2.2⟩
  have hbot_inj1 : ∀ R₁ ∈ S, ∀ R₂ ∈ S, R₁.bot.1 = R₂.bot.1 → R₁.bot = R₂.bot := by
    intro R₁ h1 R₂ h2 heq
    by_contra hne
    rcases upRight_bot_anti hI hr (hS R₁ h1).1 (hS R₂ h2).1 (hS R₁ h1).2.1 (hS R₂ h2).2.1
      (hS R₁ h1).2.2.1 (hS R₂ h2).2.2.1 hne with ⟨hlt, _⟩ | ⟨hlt, _⟩
    · exact hlt.ne heq
    · exact hlt.ne' heq
  have hbot_inj2 : ∀ R₁ ∈ S, ∀ R₂ ∈ S, R₁.bot.2 = R₂.bot.2 → R₁.bot = R₂.bot := by
    intro R₁ h1 R₂ h2 heq
    by_contra hne
    rcases upRight_bot_anti hI hr (hS R₁ h1).1 (hS R₂ h2).1 (hS R₁ h1).2.1 (hS R₂ h2).2.1
      (hS R₁ h1).2.2.1 (hS R₂ h2).2.2.1 hne with ⟨_, hlt⟩ | ⟨_, hlt⟩
    · exact hlt.ne' heq
    · exact hlt.ne heq
  have htop_inj1 : ∀ R₁ ∈ S, ∀ R₂ ∈ S, R₁.top.1 = R₂.top.1 → R₁.top = R₂.top := by
    intro R₁ h1 R₂ h2 heq
    by_contra hne
    rcases upRight_top_anti hI hr (hS R₁ h1).1 (hS R₂ h2).1 (hS R₁ h1).2.1 (hS R₂ h2).2.1
      (hS R₁ h1).2.2.1 (hS R₂ h2).2.2.1 hne with ⟨hlt, _⟩ | ⟨hlt, _⟩
    · exact hlt.ne heq
    · exact hlt.ne' heq
  have htop_inj2 : ∀ R₁ ∈ S, ∀ R₂ ∈ S, R₁.top.2 = R₂.top.2 → R₁.top = R₂.top := by
    intro R₁ h1 R₂ h2 heq
    by_contra hne
    rcases upRight_top_anti hI hr (hS R₁ h1).1 (hS R₂ h2).1 (hS R₁ h1).2.1 (hS R₂ h2).2.1
      (hS R₁ h1).2.2.1 (hS R₂ h2).2.2.1 hne with ⟨_, hlt⟩ | ⟨_, hlt⟩
    · exact hlt.ne' heq
    · exact hlt.ne heq
  have hno_cross_strict : ∀ R₁ ∈ S, ∀ R₂ ∈ S,
      R₁.bot.1 < R₂.bot.1 → R₁.top.1 < R₂.top.1 →
      (R₂.bot.1 < R₁.top.1 ∧ R₁.bot.2 < R₂.top.2) → False := by
    intro R₁ h1 R₂ h2 hb1 ht1 ⟨hx_mid, ht_mid⟩
    have hne : R₁ ≠ R₂ := fun h => hb1.ne (congrArg (fun R : Rect α β => R.bot.1) h)
    have hb2 : R₂.bot.2 < R₁.bot.2 := by
      rcases upRight_bot_anti hI hr (hS R₁ h1).1 (hS R₂ h2).1 (hS R₁ h1).2.1 (hS R₂ h2).2.1
        (hS R₁ h1).2.2.1 (hS R₂ h2).2.2.1 (fun h => hb1.ne (congrArg Prod.fst h)) with
        ⟨_, hlt⟩ | ⟨hlt, _⟩
      · exact hlt
      · exact (lt_asymm hb1 hlt).elim
    have ht2 : R₂.top.2 < R₁.top.2 := by
      rcases upRight_top_anti hI hr (hS R₁ h1).1 (hS R₂ h2).1 (hS R₁ h1).2.1 (hS R₂ h2).2.1
        (hS R₁ h1).2.2.1 (hS R₂ h2).2.2.1 (fun h => ht1.ne (congrArg Prod.fst h)) with
        ⟨_, hlt⟩ | ⟨hlt, _⟩
      · exact hlt
      · exact (lt_asymm ht1 hlt).elim
    have hcor : R₂.HasCornerInInterior R₁ := by
      right; left
      simp only [Rect.InInterior, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
        min_eq_left (hS R₁ h1).2.2.1.le, max_eq_right (hS R₁ h1).2.2.1.le,
        min_eq_left (hS R₂ h2).2.2.1.le]
      exact ⟨hb1, hx_mid, ht_mid, ht2⟩
    exact hI.2 R₂ (hS R₂ h2).1 R₁ (hS R₁ h1).1 hne.symm hcor
  let H₀ := S.filter fun R => R.bot ∈ PL ∧ R.top ∈ PR
  let HL := S.filter fun R => R.bot ∈ PL ∧ R.top.1 = r.1
  let HB := S.filter fun R => R.bot ∈ PL ∧ R.top.2 = r.2
  let HR := S.filter fun R => R.bot.1 = r.1 ∧ R.top ∈ PR
  let HT := S.filter fun R => R.bot.2 = r.2 ∧ R.top ∈ PR
  let Hbb := S.filter fun R => R.bot ∉ PL ∧ R.top ∉ PR
  have hcover : S ⊆ (((((H₀ ∪ HL) ∪ HB) ∪ HR) ∪ HT) ∪ Hbb) := by
    intro R hR
    have hspec := hS R hR
    by_cases hL : R.bot ∈ PL <;> by_cases hR' : R.top ∈ PR
    · simp [H₀, hR, hL, hR']
    · have htop_bd : R.top.1 = r.1 ∨ R.top.2 = r.2 := by
        by_contra h
        push Not at h
        exact hR' (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hR,
          lt_of_le_of_ne hspec.2.2.2.2.2.1 h.1.symm, lt_of_le_of_ne hspec.2.2.2.2.2.2.2 h.2.symm⟩)
      rcases htop_bd with h1 | h2
      · simp [HL, hR, hL, h1]
      · simp [HB, hR, hL, h2]
    · have hbot_bd : R.bot.1 = r.1 ∨ R.bot.2 = r.2 := by
        by_contra h
        push Not at h
        exact hL (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hR,
          lt_of_le_of_ne hspec.2.2.2.2.1 h.1, lt_of_le_of_ne hspec.2.2.2.2.2.2.1 h.2⟩)
      rcases hbot_bd with h1 | h2
      · simp [HR, hR, hR', h1]
      · simp [HT, hR, hR', h2]
    · simp [Hbb, hR, hL, hR']
  have hScard : S.card ≤ H₀.card + HL.card + HB.card + HR.card + HT.card + Hbb.card := by
    have hle := Finset.card_le_card hcover
    have h1 := Finset.card_union_le ((((H₀ ∪ HL) ∪ HB) ∪ HR) ∪ HT) Hbb
    have h2 := Finset.card_union_le (((H₀ ∪ HL) ∪ HB) ∪ HR) HT
    have h3 := Finset.card_union_le ((H₀ ∪ HL) ∪ HB) HR
    have h4 := Finset.card_union_le (H₀ ∪ HL) HB
    have h5 := Finset.card_union_le H₀ HL
    omega
  -- Bound `H₀.card` via non-crossing bipartite graph on `A₀ × B₀`.
  let A₀ := (H₀.image Rect.bot).image Prod.fst
  let B₀ := (H₀.image Rect.top).image Prod.fst
  let G₀ := H₀.image fun R => (R.bot.1, R.top.1)
  have hH₀_eq : H₀.card = G₀.card := by
    symm
    refine Finset.card_image_of_injOn fun R₁ h1 R₂ h2 heq => ?_
    simp only [Finset.mem_coe] at h1 h2
    have h1S := (Finset.mem_filter.mp h1).1
    have h2S := (Finset.mem_filter.mp h2).1
    exact Rect.ext (hbot_inj1 R₁ h1S R₂ h2S (Prod.mk.inj heq).1)
      (htop_inj1 R₁ h1S R₂ h2S (Prod.mk.inj heq).2)
  have hG₀_sub : G₀ ⊆ A₀ ×ˢ B₀ := by
    intro e he
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hR),
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hR)⟩
  have hH₀_le : H₀.card ≤ A₀.card + B₀.card := by
    rw [hH₀_eq]
    refine card_nonCrossing_le hG₀_sub fun e₁ he₁ e₂ he₂ ⟨hx1, hx2⟩ => ?_
    obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp he₂
    obtain ⟨h1S, h1L, h1R⟩ := Finset.mem_filter.mp hR₁
    obtain ⟨h2S, h2L, h2R⟩ := Finset.mem_filter.mp hR₂
    have h2L' := (Finset.mem_filter.mp h2L).2
    have h1L' := (Finset.mem_filter.mp h1L).2
    have h1R' := (Finset.mem_filter.mp h1R).2
    have h2R' := (Finset.mem_filter.mp h2R).2
    exact hno_cross_strict R₁ h1S R₂ h2S hx1 hx2
      ⟨lt_trans h2L'.1 h1R'.1, lt_trans h1L'.2 h2R'.2⟩
  -- Bound `HL, HB` by their bottom-x projections `AL, AB ⊆ PL.image Prod.fst`.
  let AL := (HL.image Rect.bot).image Prod.fst
  let AB := (HB.image Rect.bot).image Prod.fst
  have hHL_le : HL.card ≤ AL.card := by
    refine Finset.card_le_card_of_injOn (fun R => R.bot.1)
      (fun R hR => Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hR))
      fun R₁ h1 R₂ h2 heq => ?_
    simp only [Finset.mem_coe] at h1 h2
    obtain ⟨h1S, _, h1t⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, _, h2t⟩ := Finset.mem_filter.mp h2
    exact Rect.ext (hbot_inj1 R₁ h1S R₂ h2S heq) (htop_inj1 R₁ h1S R₂ h2S (h1t.trans h2t.symm))
  have hHB_le : HB.card ≤ AB.card := by
    refine Finset.card_le_card_of_injOn (fun R => R.bot.1)
      (fun R hR => Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hR))
      fun R₁ h1 R₂ h2 heq => ?_
    simp only [Finset.mem_coe] at h1 h2
    obtain ⟨h1S, _, h1t⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, _, h2t⟩ := Finset.mem_filter.mp h2
    exact Rect.ext (hbot_inj1 R₁ h1S R₂ h2S heq) (htop_inj2 R₁ h1S R₂ h2S (h1t.trans h2t.symm))
  -- Bound `HR, HT` by their top-x projections `BR, BT ⊆ PR.image Prod.fst`.
  let BR := (HR.image Rect.top).image Prod.fst
  let BT := (HT.image Rect.top).image Prod.fst
  have hHR_le : HR.card ≤ BR.card := by
    refine Finset.card_le_card_of_injOn (fun R => R.top.1)
      (fun R hR => Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hR))
      fun R₁ h1 R₂ h2 heq => ?_
    simp only [Finset.mem_coe] at h1 h2
    obtain ⟨h1S, h1b, _⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, h2b, _⟩ := Finset.mem_filter.mp h2
    exact Rect.ext (hbot_inj1 R₁ h1S R₂ h2S (h1b.trans h2b.symm)) (htop_inj1 R₁ h1S R₂ h2S heq)
  have hHT_le : HT.card ≤ BT.card := by
    refine Finset.card_le_card_of_injOn (fun R => R.top.1)
      (fun R hR => Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hR))
      fun R₁ h1 R₂ h2 heq => ?_
    simp only [Finset.mem_coe] at h1 h2
    obtain ⟨h1S, h1b, _⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, h2b, _⟩ := Finset.mem_filter.mp h2
    exact Rect.ext (hbot_inj2 R₁ h1S R₂ h2S (h1b.trans h2b.symm)) (htop_inj1 R₁ h1S R₂ h2S heq)
  -- Three-interval ordering `AB ≤ A₀ ≤ AL` inside `PL.image Prod.fst`.
  have hAB_A₀ : ∀ a ∈ AB, ∀ b ∈ A₀, a ≤ b := by
    intro a ha b hb
    obtain ⟨_, hp1, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨_, hp2, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp hp2
    obtain ⟨h1S, h1L, h1t2⟩ := Finset.mem_filter.mp hR₁
    obtain ⟨h2S, h2L, h2R⟩ := Finset.mem_filter.mp hR₂
    by_contra hlt; push Not at hlt
    have h1L' := (Finset.mem_filter.mp h1L).2
    have h2L' := (Finset.mem_filter.mp h2L).2
    have h2R' := (Finset.mem_filter.mp h2R).2
    have ht1 : R₂.top.1 < R₁.top.1 := by
      rcases upRight_top_anti hI hr (hS R₂ h2S).1 (hS R₁ h1S).1 (hS R₂ h2S).2.1 (hS R₁ h1S).2.1
        (hS R₂ h2S).2.2.1 (hS R₁ h1S).2.2.1
        (fun h => (h1t2 ▸ h2R'.2).ne' (congrArg Prod.snd h)) with ⟨hx, _⟩ | ⟨_, h2⟩
      · exact hx
      · exact (lt_asymm (h1t2 ▸ h2R'.2) h2).elim
    exact hno_cross_strict R₂ h2S R₁ h1S hlt ht1 ⟨lt_trans h1L'.1 h2R'.1, h1t2 ▸ h2L'.2⟩
  have hA₀_AL : ∀ b ∈ A₀, ∀ c ∈ AL, b ≤ c := by
    intro b hb c hc
    obtain ⟨_, hp1, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨_, hp2, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp hp2
    obtain ⟨h1S, h1L, h1R⟩ := Finset.mem_filter.mp hR₁
    obtain ⟨h2S, h2L, h2t1⟩ := Finset.mem_filter.mp hR₂
    by_contra hlt; push Not at hlt
    have h1L' := (Finset.mem_filter.mp h1L).2
    have h2L' := (Finset.mem_filter.mp h2L).2
    have h1R' := (Finset.mem_filter.mp h1R).2
    exact hno_cross_strict R₂ h2S R₁ h1S hlt (h2t1.symm ▸ h1R'.1)
      ⟨h2t1.symm ▸ h1L'.1, lt_trans h2L'.2 h1R'.2⟩
  have hAB_AL : ∀ a ∈ AB, ∀ c ∈ AL, a ≤ c := by
    intro a ha c hc
    obtain ⟨_, hp1, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨_, hp2, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp hp2
    obtain ⟨h1S, h1L, h1t2⟩ := Finset.mem_filter.mp hR₁
    obtain ⟨h2S, h2L, h2t1⟩ := Finset.mem_filter.mp hR₂
    by_contra hlt; push Not at hlt
    have h1L' := (Finset.mem_filter.mp h1L).2
    have h2L' := (Finset.mem_filter.mp h2L).2
    have h1t1_gt : r.1 < R₁.top.1 := by
      have hle := (hS R₁ h1S).2.2.2.2.2.1
      refine lt_of_le_of_ne hle fun heq => ?_
      exact hr (Prod.ext heq.symm h1t2 ▸ (hI.1 R₁ (hS R₁ h1S).1).2.2.1)
    exact hno_cross_strict R₂ h2S R₁ h1S hlt (h2t1.symm ▸ h1t1_gt)
      ⟨h2t1.symm ▸ h1L'.1, h1t2 ▸ h2L'.2⟩
  have hsub_x : ∀ {H : Finset (Rect α β)} {f : Rect α β → α × β} {P : Finset (α × β)},
      (∀ R ∈ H, f R ∈ P) → (H.image f).image Prod.fst ⊆ P.image Prod.fst := by
    intro H f P hHP a ha
    obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image_of_mem _ (hHP R hR)
  have hPL_bound : AB.card + A₀.card + AL.card ≤ PL.card + 2 := by
    have h1 : AB.card + A₀.card + AL.card ≤ (PL.image Prod.fst).card + 2 :=
      card_three_ordered_subsets_le (U := PL.image Prod.fst)
        (hsub_x fun R hR => (Finset.mem_filter.mp hR).2.1)
        (hsub_x fun R hR => (Finset.mem_filter.mp hR).2.1)
        (hsub_x fun R hR => (Finset.mem_filter.mp hR).2.1)
        hAB_A₀ hA₀_AL hAB_AL
    have h2 : (PL.image Prod.fst).card ≤ PL.card := Finset.card_image_le
    omega
  -- Three-interval ordering `BR ≤ B₀ ≤ BT` inside `PR.image Prod.fst`.
  have hBR_B₀ : ∀ a ∈ BR, ∀ b ∈ B₀, a ≤ b := by
    intro a ha b hb
    obtain ⟨_, hq1, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨_, hq2, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp hq2
    obtain ⟨h1S, h1b1, h1R⟩ := Finset.mem_filter.mp hR₁
    obtain ⟨h2S, h2L, h2R⟩ := Finset.mem_filter.mp hR₂
    by_contra hlt; push Not at hlt
    have h2L' := (Finset.mem_filter.mp h2L).2
    have h1R' := (Finset.mem_filter.mp h1R).2
    have h2R' := (Finset.mem_filter.mp h2R).2
    exact hno_cross_strict R₂ h2S R₁ h1S (h1b1.symm ▸ h2L'.1) hlt
      ⟨h1b1.symm ▸ h2R'.1, lt_trans h2L'.2 h1R'.2⟩
  have hbotRight_cor : ∀ {R₁ R₂ : Rect α β}, R₁ ∈ S → R₂ ∈ S →
      R₁.bot.1 < R₂.top.1 → R₂.top.1 < R₁.top.1 →
      R₁.bot.2 < R₂.bot.2 → R₂.bot.2 < R₁.top.2 → False := by
    intro R₁ R₂ h1S h2S hx1 hx2 ht1 ht2
    have hcor : R₂.HasCornerInInterior R₁ := by
      right; right; left
      simp only [Rect.InInterior, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
        min_eq_left (hS R₁ h1S).2.2.1.le, max_eq_right (hS R₁ h1S).2.2.1.le,
        max_eq_right (hS R₂ h2S).2.2.1.le]
      exact ⟨hx1, hx2, ht1, ht2⟩
    exact hI.2 R₂ (hS R₂ h2S).1 R₁ (hS R₁ h1S).1
      (fun h => hx2.ne (congrArg (fun R : Rect α β => R.top.1) h)) hcor
  have hB₀_BT : ∀ b ∈ B₀, ∀ c ∈ BT, b ≤ c := by
    intro b hb c hc
    obtain ⟨_, hq1, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨_, hq2, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp hq2
    obtain ⟨h1S, h1L, h1R⟩ := Finset.mem_filter.mp hR₁
    obtain ⟨h2S, h2b2, h2R⟩ := Finset.mem_filter.mp hR₂
    by_contra hlt; push Not at hlt
    have h1L' := (Finset.mem_filter.mp h1L).2
    have h1R' := (Finset.mem_filter.mp h1R).2
    have h2R' := (Finset.mem_filter.mp h2R).2
    exact hbotRight_cor h1S h2S (lt_trans h1L'.1 h2R'.1) hlt (h2b2 ▸ h1L'.2) (h2b2 ▸ h1R'.2)
  have hBR_BT : ∀ a ∈ BR, ∀ c ∈ BT, a ≤ c := by
    intro a ha c hc
    obtain ⟨_, hq1, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨_, hq2, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp hq2
    obtain ⟨h1S, h1b1, h1R⟩ := Finset.mem_filter.mp hR₁
    obtain ⟨h2S, h2b2, h2R⟩ := Finset.mem_filter.mp hR₂
    by_contra hlt; push Not at hlt
    have h1R' := (Finset.mem_filter.mp h1R).2
    have h2R' := (Finset.mem_filter.mp h2R).2
    have h1b2_lt : R₁.bot.2 < r.2 := lt_of_le_of_ne (hS R₁ h1S).2.2.2.2.2.2.1 fun heq =>
      hr (Prod.ext h1b1 heq ▸ (hI.1 R₁ (hS R₁ h1S).1).2.1)
    exact hbotRight_cor h1S h2S (h1b1.symm ▸ h2R'.1) hlt (h2b2 ▸ h1b2_lt) (h2b2 ▸ h1R'.2)
  have hPR_bound : BR.card + B₀.card + BT.card ≤ PR.card + 2 := by
    have h1 : BR.card + B₀.card + BT.card ≤ (PR.image Prod.fst).card + 2 :=
      card_three_ordered_subsets_le (U := PR.image Prod.fst)
        (hsub_x fun R hR => (Finset.mem_filter.mp hR).2.2)
        (hsub_x fun R hR => (Finset.mem_filter.mp hR).2.2)
        (hsub_x fun R hR => (Finset.mem_filter.mp hR).2.2)
        hBR_B₀ hB₀_BT hBR_BT
    have h2 : (PR.image Prod.fst).card ≤ PR.card := Finset.card_image_le
    omega
  -- Bound `Hbb.card ≤ 2`.
  let Hbb₁ := Hbb.filter fun R => R.bot.1 = r.1
  let Hbb₂ := Hbb.filter fun R => R.bot.2 = r.2
  have hHbb_sub : Hbb ⊆ Hbb₁ ∪ Hbb₂ := by
    intro R hR
    obtain ⟨hRS, hnotL, _⟩ := Finset.mem_filter.mp hR
    have hsp := hS R hRS
    by_cases h1 : R.bot.1 = r.1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hR, h1⟩)
    · have h2 : R.bot.2 = r.2 := by
        by_contra h2
        exact hnotL (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hRS,
          lt_of_le_of_ne hsp.2.2.2.2.1 h1, lt_of_le_of_ne hsp.2.2.2.2.2.2.1 h2⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hR, h2⟩)
  have hHbb₁ : Hbb₁.card ≤ 1 := Finset.card_le_one.mpr fun R₁ h1 R₂ h2 => by
    obtain ⟨h1bb, h1b1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2bb, h2b1⟩ := Finset.mem_filter.mp h2
    obtain ⟨h1S, _, h1notR⟩ := Finset.mem_filter.mp h1bb
    obtain ⟨h2S, _, h2notR⟩ := Finset.mem_filter.mp h2bb
    have h1t2 : R₁.top.2 = r.2 := by
      by_contra hne
      exact h1notR (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ h1S,
        h1b1 ▸ (hS R₁ h1S).2.2.1, lt_of_le_of_ne (hS R₁ h1S).2.2.2.2.2.2.2 (Ne.symm hne)⟩)
    have h2t2 : R₂.top.2 = r.2 := by
      by_contra hne
      exact h2notR (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ h2S,
        h2b1 ▸ (hS R₂ h2S).2.2.1, lt_of_le_of_ne (hS R₂ h2S).2.2.2.2.2.2.2 (Ne.symm hne)⟩)
    exact Rect.ext (hbot_inj1 R₁ h1S R₂ h2S (h1b1.trans h2b1.symm))
      (htop_inj2 R₁ h1S R₂ h2S (h1t2.trans h2t2.symm))
  have hHbb₂ : Hbb₂.card ≤ 1 := Finset.card_le_one.mpr fun R₁ h1 R₂ h2 => by
    obtain ⟨h1bb, h1b2⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2bb, h2b2⟩ := Finset.mem_filter.mp h2
    obtain ⟨h1S, _, h1notR⟩ := Finset.mem_filter.mp h1bb
    obtain ⟨h2S, _, h2notR⟩ := Finset.mem_filter.mp h2bb
    have h1t1 : R₁.top.1 = r.1 := by
      by_contra hne
      exact h1notR (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ h1S,
        lt_of_le_of_ne (hS R₁ h1S).2.2.2.2.2.1 (Ne.symm hne), h1b2 ▸ (hS R₁ h1S).2.2.2.1⟩)
    have h2t1 : R₂.top.1 = r.1 := by
      by_contra hne
      exact h2notR (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ h2S,
        lt_of_le_of_ne (hS R₂ h2S).2.2.2.2.2.1 (Ne.symm hne), h2b2 ▸ (hS R₂ h2S).2.2.2.1⟩)
    exact Rect.ext (hbot_inj2 R₁ h1S R₂ h2S (h1b2.trans h2b2.symm))
      (htop_inj1 R₁ h1S R₂ h2S (h1t1.trans h2t1.symm))
  have hHbb_le : Hbb.card ≤ 2 :=
    (Finset.card_le_card hHbb_sub).trans ((Finset.card_union_le _ _).trans (by omega))
  omega

open scoped Classical in
/-- Mirror bound on up-left (`top.1 < bot.1`) rectangles containing `r ∉ X`, deduced by
horizontal reflection `flipXRect` from `card_upRight_hit_le`. -/
private theorem card_upLeft_hit_le {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X) :
    let S := I.filter fun R => R.Contains r ∧ R.top.1 < R.bot.1
    let QR := (S.image Rect.bot).filter fun p => r.1 < p.1 ∧ p.2 < r.2
    let QL := (S.image Rect.top).filter fun q => q.1 < r.1 ∧ r.2 < q.2
    S.card ≤ QR.card + QL.card + 6 := by
  intro S QR QL
  have hr' : flipXPt r ∉ X.image flipXPt := fun h => by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h
    exact hr (flipXPt_inj heq ▸ hu)
  have hdual := card_upRight_hit_le (independentRects_flipX hI) hr'
  dsimp only at hdual
  let S' := (I.image flipXRect).filter fun R => R.Contains (flipXPt r) ∧ R.bot.1 < R.top.1
  let PL' := (S'.image Rect.bot).filter fun p => p.1 < (flipXPt r).1 ∧ p.2 < (flipXPt r).2
  let PR' := (S'.image Rect.top).filter fun q => (flipXPt r).1 < q.1 ∧ (flipXPt r).2 < q.2
  have hS_eq : S' = S.image flipXRect := by
    ext R'
    simp only [S', S, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨R, hRI, rfl⟩, hcont, hlt⟩
      refine ⟨R, ⟨hRI, (flipXRect_contains R r).mp hcont, ?_⟩, rfl⟩
      exact OrderDual.toDual_lt_toDual.mp hlt
    · rintro ⟨R, ⟨hRI, hcont, hlt⟩, rfl⟩
      refine ⟨⟨R, hRI, rfl⟩, (flipXRect_contains R r).mpr hcont, ?_⟩
      exact OrderDual.toDual_lt_toDual.mpr hlt
  have hPL_eq : PL' = QR.image flipXPt := by
    ext p'
    simp only [PL', QR, hS_eq, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, ⟨R, hRS, rfl⟩, rfl⟩, h1, h2⟩
      exact ⟨R.bot, ⟨⟨R, hRS, rfl⟩, OrderDual.toDual_lt_toDual.mp h1, h2⟩, rfl⟩
    · rintro ⟨p, ⟨⟨R, hRS, rfl⟩, h1, h2⟩, rfl⟩
      exact ⟨⟨flipXRect R, ⟨R, hRS, rfl⟩, rfl⟩, OrderDual.toDual_lt_toDual.mpr h1, h2⟩
  have hPR_eq : PR' = QL.image flipXPt := by
    ext q'
    simp only [PR', QL, hS_eq, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, ⟨R, hRS, rfl⟩, rfl⟩, h1, h2⟩
      exact ⟨R.top, ⟨⟨R, hRS, rfl⟩, OrderDual.toDual_lt_toDual.mp h1, h2⟩, rfl⟩
    · rintro ⟨q, ⟨⟨R, hRS, rfl⟩, h1, h2⟩, rfl⟩
      exact ⟨⟨flipXRect R, ⟨R, hRS, rfl⟩, rfl⟩, OrderDual.toDual_lt_toDual.mpr h1, h2⟩
  rw [show S.card = S'.card from (hS_eq ▸ Finset.card_image_of_injective S flipXRect_inj).symm,
    show QR.card = PL'.card from (hPL_eq ▸ Finset.card_image_of_injective QR flipXPt_inj).symm,
    show QL.card = PR'.card from (hPR_eq ▸ Finset.card_image_of_injective QL flipXPt_inj).symm]
  exact hdual

/-- Edge-splitting independence lemma: if `R₀, R₁ ∈ I` are independent unsatisfied rectangles over
`X`, `R₀.Contains r`, and `¬ R₁.Contains r`, then none of the four edge-split points
`(R₀.xLo, r.2)`, `(R₀.xHi, r.2)`, `(r.1, R₀.tLo)`, `(r.1, R₀.tHi)` can lie in `R₁.InInterior`. -/
private theorem not_edge_split_inInterior {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {R₀ R₁ : Rect α β} (h0 : R₀ ∈ I) (h1 : R₁ ∈ I)
    {r : α × β} (hr0 : R₀.Contains r) (hr1 : ¬ R₁.Contains r) :
    ¬ R₁.InInterior (R₀.xLo, r.2) ∧ ¬ R₁.InInterior (R₀.xHi, r.2) ∧
      ¬ R₁.InInterior (r.1, R₀.tLo) ∧ ¬ R₁.InInterior (r.1, R₀.tHi) := by
  have hne : R₀ ≠ R₁ := fun h => hr1 (h ▸ hr0)
  have h01 := hI.2 R₀ h0 R₁ h1 hne
  have h10 := hI.2 R₁ h1 R₀ h0 hne.symm
  have h0_unsat := hI.1 R₀ h0
  have h1_unsat := hI.1 R₁ h1
  have hnot_xmid : ∀ p : α × β, p = R₀.bot ∨ p = R₀.top → ¬ (R₀.xLo < p.1 ∧ p.1 < R₀.xHi) := by
    rintro p (rfl | rfl) ⟨h1, h2⟩
    · rcases le_total R₀.bot.1 R₀.top.1 with h | h
      · exact h1.ne (min_eq_left h)
      · exact h2.ne' (max_eq_left h)
    · rcases le_total R₀.bot.1 R₀.top.1 with h | h
      · exact h2.ne' (max_eq_right h)
      · exact h1.ne (min_eq_right h)
  have hside_xLo : ¬ R₁.InInterior (R₀.xLo, r.2) := by
    intro ⟨hx1, hx2, ht1, ht2⟩
    have hxhi : R₁.xHi < r.1 := by
      by_contra hle; push Not at hle
      exact hr1 ⟨hx1.le.trans hr0.1, hle, ht1.le, ht2.le⟩
    have hxhi_lt : R₁.xHi < R₀.xHi := lt_of_lt_of_le hxhi hr0.2.1
    have hxhi_gt : R₀.xLo < R₁.xHi := hx2
    by_cases htl1 : R₁.tLo < R₀.tLo
    · exact h01 (.inl ⟨hx1, hx2, htl1, lt_of_le_of_lt hr0.2.2.1 ht2⟩)
    by_cases hth1 : R₀.tHi < R₁.tHi
    · exact h01 (.inr (.inl ⟨hx1, hx2, lt_of_lt_of_le ht1 hr0.2.2.2, hth1⟩))
    by_cases htl0 : R₀.tLo < R₁.tLo
    · exact h10 (.inr (.inr (.inl ⟨hxhi_gt, hxhi_lt, htl0, lt_of_lt_of_le ht1 hr0.2.2.2⟩)))
    by_cases hth0 : R₁.tHi < R₀.tHi
    · exact h10 (.inr (.inr (.inr ⟨hxhi_gt, hxhi_lt, lt_of_le_of_lt hr0.2.2.1 ht2, hth0⟩)))
    have htl_eq : R₀.tLo = R₁.tLo := le_antisymm (le_of_not_gt htl1) (le_of_not_gt htl0)
    have hth_eq : R₀.tHi = R₁.tHi := le_antisymm (le_of_not_gt hth0) (le_of_not_gt hth1)
    rcases lt_or_gt_of_ne h1_unsat.1.1 with hlt1 | hgt1
    · have htop1_x : R₁.top.1 = R₁.xHi := (max_eq_right hlt1.le).symm
      have hcont0 : R₀.Contains R₁.top :=
        ⟨htop1_x ▸ hxhi_gt.le, htop1_x ▸ hxhi_lt.le, htl_eq ▸ h1_unsat.1.2.le, hth_eq ▸ le_rfl⟩
      exact hnot_xmid R₁.top (h0_unsat.2.2.2 R₁.top h1_unsat.2.2.1 hcont0)
        ⟨htop1_x ▸ hxhi_gt, htop1_x ▸ hxhi_lt⟩
    · have hbot1_x : R₁.bot.1 = R₁.xHi := (max_eq_left hgt1.le).symm
      have hcont0 : R₀.Contains R₁.bot :=
        ⟨hbot1_x ▸ hxhi_gt.le, hbot1_x ▸ hxhi_lt.le, htl_eq ▸ le_rfl, hth_eq ▸ h1_unsat.1.2.le⟩
      exact hnot_xmid R₁.bot (h0_unsat.2.2.2 R₁.bot h1_unsat.2.1 hcont0)
        ⟨hbot1_x ▸ hxhi_gt, hbot1_x ▸ hxhi_lt⟩
  have hside_xHi : ¬ R₁.InInterior (R₀.xHi, r.2) := by
    intro ⟨hx1, hx2, ht1, ht2⟩
    have hxlo : r.1 < R₁.xLo := by
      by_contra hle; push Not at hle
      exact hr1 ⟨hle, hr0.2.1.trans hx2.le, ht1.le, ht2.le⟩
    have hxlo_gt : R₀.xLo < R₁.xLo := lt_of_le_of_lt hr0.1 hxlo
    have hxlo_lt : R₁.xLo < R₀.xHi := hx1
    by_cases htl1 : R₁.tLo < R₀.tLo
    · exact h01 (.inr (.inr (.inl ⟨hx1, hx2, htl1, lt_of_le_of_lt hr0.2.2.1 ht2⟩)))
    by_cases hth1 : R₀.tHi < R₁.tHi
    · exact h01 (.inr (.inr (.inr ⟨hx1, hx2, lt_of_lt_of_le ht1 hr0.2.2.2, hth1⟩)))
    by_cases htl0 : R₀.tLo < R₁.tLo
    · exact h10 (.inl ⟨hxlo_gt, hxlo_lt, htl0, lt_of_lt_of_le ht1 hr0.2.2.2⟩)
    by_cases hth0 : R₁.tHi < R₀.tHi
    · exact h10 (.inr (.inl ⟨hxlo_gt, hxlo_lt, lt_of_le_of_lt hr0.2.2.1 ht2, hth0⟩))
    have htl_eq : R₀.tLo = R₁.tLo := le_antisymm (le_of_not_gt htl1) (le_of_not_gt htl0)
    have hth_eq : R₀.tHi = R₁.tHi := le_antisymm (le_of_not_gt hth0) (le_of_not_gt hth1)
    rcases lt_or_gt_of_ne h1_unsat.1.1 with hlt1 | hgt1
    · have hbot1_x : R₁.bot.1 = R₁.xLo := (min_eq_left hlt1.le).symm
      have hcont0 : R₀.Contains R₁.bot :=
        ⟨hbot1_x ▸ hxlo_gt.le, hbot1_x ▸ hxlo_lt.le, htl_eq ▸ le_rfl, hth_eq ▸ h1_unsat.1.2.le⟩
      exact hnot_xmid R₁.bot (h0_unsat.2.2.2 R₁.bot h1_unsat.2.1 hcont0)
        ⟨hbot1_x ▸ hxlo_gt, hbot1_x ▸ hxlo_lt⟩
    · have htop1_x : R₁.top.1 = R₁.xLo := (min_eq_right hgt1.le).symm
      have hcont0 : R₀.Contains R₁.top :=
        ⟨htop1_x ▸ hxlo_gt.le, htop1_x ▸ hxlo_lt.le, htl_eq ▸ h1_unsat.1.2.le, hth_eq ▸ le_rfl⟩
      exact hnot_xmid R₁.top (h0_unsat.2.2.2 R₁.top h1_unsat.2.2.1 hcont0)
        ⟨htop1_x ▸ hxlo_gt, htop1_x ▸ hxlo_lt⟩
  have hside_tLo : ¬ R₁.InInterior (r.1, R₀.tLo) := by
    intro ⟨hx1, hx2, ht1, ht2⟩
    have hthi : R₁.tHi < r.2 := by
      by_contra hle; push Not at hle
      exact hr1 ⟨hx1.le, hx2.le, ht1.le.trans hr0.2.2.1, hle⟩
    have hthi_lt : R₁.tHi < R₀.tHi := lt_of_lt_of_le hthi hr0.2.2.2
    have hthi_gt : R₀.tLo < R₁.tHi := ht2
    by_cases hxl1 : R₁.xLo < R₀.xLo
    · exact h01 (.inl ⟨hxl1, lt_of_le_of_lt hr0.1 hx2, ht1, ht2⟩)
    by_cases hxh1 : R₀.xHi < R₁.xHi
    · exact h01 (.inr (.inr (.inl ⟨lt_of_lt_of_le hx1 hr0.2.1, hxh1, ht1, ht2⟩)))
    by_cases hxl0 : R₀.xLo < R₁.xLo
    · exact h10 (.inr (.inl ⟨hxl0, lt_of_lt_of_le hx1 hr0.2.1, hthi_gt, hthi_lt⟩))
    by_cases hxh0 : R₁.xHi < R₀.xHi
    · exact h10 (.inr (.inr (.inr ⟨lt_of_le_of_lt hr0.1 hx2, hxh0, hthi_gt, hthi_lt⟩)))
    have hxl_eq : R₀.xLo = R₁.xLo := le_antisymm (le_of_not_gt hxl1) (le_of_not_gt hxl0)
    have hxh_eq : R₀.xHi = R₁.xHi := le_antisymm (le_of_not_gt hxh0) (le_of_not_gt hxh1)
    have hcont0 : R₀.Contains R₁.top :=
      ⟨hxl_eq ▸ min_le_right _ _, hxh_eq ▸ le_max_right _ _, hthi_gt.le, hthi_lt.le⟩
    rcases h0_unsat.2.2.2 R₁.top h1_unsat.2.2.1 hcont0 with heq | heq
    · exact hthi_gt.ne (congrArg Prod.snd heq).symm
    · exact hthi_lt.ne (congrArg Prod.snd heq)
  have hside_tHi : ¬ R₁.InInterior (r.1, R₀.tHi) := by
    intro ⟨hx1, hx2, ht1, ht2⟩
    have htlo : r.2 < R₁.tLo := by
      by_contra hle; push Not at hle
      exact hr1 ⟨hx1.le, hx2.le, hle, hr0.2.2.2.trans ht2.le⟩
    have htlo_gt : R₀.tLo < R₁.tLo := lt_of_le_of_lt hr0.2.2.1 htlo
    have htlo_lt : R₁.tLo < R₀.tHi := ht1
    by_cases hxl1 : R₁.xLo < R₀.xLo
    · exact h01 (.inr (.inl ⟨hxl1, lt_of_le_of_lt hr0.1 hx2, ht1, ht2⟩))
    by_cases hxh1 : R₀.xHi < R₁.xHi
    · exact h01 (.inr (.inr (.inr ⟨lt_of_lt_of_le hx1 hr0.2.1, hxh1, ht1, ht2⟩)))
    by_cases hxl0 : R₀.xLo < R₁.xLo
    · exact h10 (.inl ⟨hxl0, lt_of_lt_of_le hx1 hr0.2.1, htlo_gt, htlo_lt⟩)
    by_cases hxh0 : R₁.xHi < R₀.xHi
    · exact h10 (.inr (.inr (.inl ⟨lt_of_le_of_lt hr0.1 hx2, hxh0, htlo_gt, htlo_lt⟩)))
    have hxl_eq : R₀.xLo = R₁.xLo := le_antisymm (le_of_not_gt hxl1) (le_of_not_gt hxl0)
    have hxh_eq : R₀.xHi = R₁.xHi := le_antisymm (le_of_not_gt hxh0) (le_of_not_gt hxh1)
    have hcont0 : R₀.Contains R₁.bot :=
      ⟨hxl_eq ▸ min_le_left _ _, hxh_eq ▸ le_max_left _ _, htlo_gt.le, htlo_lt.le⟩
    rcases h0_unsat.2.2.2 R₁.bot h1_unsat.2.1 hcont0 with heq | heq
    · exact htlo_gt.ne (congrArg Prod.snd heq).symm
    · exact htlo_lt.ne (congrArg Prod.snd heq)
  exact ⟨hside_xLo, hside_xHi, hside_tLo, hside_tHi⟩

/-- **Independent Rectangles Lower Bound** (after [DemaineHarmonIaconoKanePatrascu2009]):
for any finite subset `X ⊆ E` with `E` arborally satisfied and any independent set `I` of
unsatisfied rectangles over `X`, `I.card ≤ 12 * (E \ X).card`. -/
theorem card_independentRects_le {X E : Finset (α × β)} (hsub : X ⊆ E)
    (hE : ArborallySatisfied E) {I : Finset (Rect α β)} (hI : IndependentRects X I) :
    I.card ≤ 12 * (E \ X).card := by
  classical
  have hgen : ∀ n : ℕ, ∀ {X : Finset (α × β)} {I : Finset (Rect α β)},
      (E \ X).card = n → X ⊆ E → IndependentRects X I → I.card ≤ 12 * n := by
    intro n
    induction n with
    | zero =>
      intro X I hn hXE hI
      have hEX : E \ X = ∅ := Finset.card_eq_zero.mp hn
      have hEq : E = X := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hEX) hXE
      have hIempty : I = ∅ := by
        by_contra hne
        obtain ⟨R, hRI⟩ := Finset.ne_empty_iff_nonempty.mp hne
        obtain ⟨⟨hx, ht⟩, hbot, htop, hunsat⟩ := hI.1 R hRI
        obtain ⟨u, huE, hbox, hub, hut⟩ := hE R.bot (hXE hbot) R.top (hXE htop) hx ht.ne
        have hcont : R.Contains u := by
          simp only [inBox, min_eq_left ht.le, max_eq_right ht.le] at hbox
          exact hbox
        rcases hunsat u (hEq ▸ huE) hcont with rfl | rfl
        · exact hub rfl
        · exact hut rfl
      simp [hIempty]
    | succ n ih =>
      intro X I hn hXE hI
      have hEX_ne : (E \ X).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨r, hrEX⟩ := hEX_ne
      obtain ⟨hrE, hrX⟩ := Finset.mem_sdiff.mp hrEX
      let X' := Insert.insert r X
      have hX'E : X' ⊆ E := Finset.insert_subset hrE hXE
      have hn' : (E \ X').card = n := by
        have h1 : E \ X' = (E \ X).erase r := by
          ext u; simp [X', Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [h1, Finset.card_erase_of_mem hrEX]; omega
      let S := I.filter fun R => R.Contains r
      let S_ur := I.filter fun R => R.Contains r ∧ R.bot.1 < R.top.1
      let S_ul := I.filter fun R => R.Contains r ∧ R.top.1 < R.bot.1
      let PL := (S_ur.image Rect.bot).filter fun p => p.1 < r.1 ∧ p.2 < r.2
      let PR := (S_ur.image Rect.top).filter fun q => r.1 < q.1 ∧ r.2 < q.2
      let QR := (S_ul.image Rect.bot).filter fun p => r.1 < p.1 ∧ p.2 < r.2
      let QL := (S_ul.image Rect.top).filter fun q => q.1 < r.1 ∧ r.2 < q.2
      let N3 := PL.image fun p => Rect.mk p r
      let N1 := PR.image fun q => Rect.mk r q
      let N4 := QR.image fun p => Rect.mk p r
      let N2 := QL.image fun q => Rect.mk r q
      let N := ((N3 ∪ N1) ∪ N4) ∪ N2
      let I' := (I \ S) ∪ N
      -- Each new rectangle comes from an enclosing rectangle in `S` and is unsatisfied in `X'`.
      have hN_parent : ∀ R ∈ N,
          R.Valid ∧ R.Contains r ∧
          (∃ R₀ ∈ S, (R.xLo = R₀.xLo ∨ R.xLo = r.1) ∧ (R.xHi = R₀.xHi ∨ R.xHi = r.1) ∧
            (R.tLo = R₀.tLo ∨ R.tLo = r.2) ∧ (R.tHi = R₀.tHi ∨ R.tHi = r.2) ∧
            R₀.xLo ≤ R.xLo ∧ R.xHi ≤ R₀.xHi ∧ R₀.tLo ≤ R.tLo ∧ R.tHi ≤ R₀.tHi) ∧
          R.UnsatisfiedIn X' := by
        have hmk : ∀ {R R₀ : Rect α β} (hR₀I : R₀ ∈ I) (hR₀r : R₀.Contains r) (hval : R.Valid)
            (hcr : R.Contains r) (hbX' : R.bot ∈ X') (htX' : R.top ∈ X')
            (hxb : R.xLo = R₀.xLo ∨ R.xLo = r.1) (hxh : R.xHi = R₀.xHi ∨ R.xHi = r.1)
            (htb : R.tLo = R₀.tLo ∨ R.tLo = r.2) (hth : R.tHi = R₀.tHi ∨ R.tHi = r.2)
            (hsub_box : R₀.xLo ≤ R.xLo ∧ R.xHi ≤ R₀.xHi ∧ R₀.tLo ≤ R.tLo ∧ R.tHi ≤ R₀.tHi)
            (hother : ∀ u ∈ X, R.Contains u → u = R₀.bot ∨ u = R₀.top → u = R.bot ∨ u = R.top)
            (hrr : r = R.bot ∨ r = R.top),
            R.Valid ∧ R.Contains r ∧
              (∃ R₀ ∈ S, (R.xLo = R₀.xLo ∨ R.xLo = r.1) ∧ (R.xHi = R₀.xHi ∨ R.xHi = r.1) ∧
                (R.tLo = R₀.tLo ∨ R.tLo = r.2) ∧ (R.tHi = R₀.tHi ∨ R.tHi = r.2) ∧
                R₀.xLo ≤ R.xLo ∧ R.xHi ≤ R₀.xHi ∧ R₀.tLo ≤ R.tLo ∧ R.tHi ≤ R₀.tHi) ∧
              R.UnsatisfiedIn X' := by
          intro R R₀ hR₀I hR₀r hval hcr hbX' htX' hxb hxh htb hth hsub_box hother hrr
          refine ⟨hval, hcr, ⟨R₀, Finset.mem_filter.mpr ⟨hR₀I, hR₀r⟩, hxb, hxh, htb, hth,
            hsub_box.1, hsub_box.2.1, hsub_box.2.2.1, hsub_box.2.2.2⟩,
            hval, hbX', htX', fun u hu hcu => ?_⟩
          rcases Finset.mem_insert.mp hu with rfl | huX
          · exact hrr
          · have hcu0 : R₀.Contains u :=
              ⟨hsub_box.1.trans hcu.1, hcu.2.1.trans hsub_box.2.1,
               hsub_box.2.2.1.trans hcu.2.2.1, hcu.2.2.2.trans hsub_box.2.2.2⟩
            exact hother u huX hcu ((hI.1 R₀ hR₀I).2.2.2 u huX hcu0)
        intro R hRN
        simp only [N, Finset.mem_union] at hRN
        rcases hRN with ((h3 | h1) | h4) | h2
        · obtain ⟨p, hpPL, rfl⟩ := Finset.mem_image.mp h3
          obtain ⟨hpImg, hp1, hp2⟩ := Finset.mem_filter.mp hpPL
          obtain ⟨R₀, hR₀ur, rfl⟩ := Finset.mem_image.mp hpImg
          obtain ⟨hR₀I, hR₀r, hR₀lt⟩ := Finset.mem_filter.mp hR₀ur
          have hxLo0 : R₀.xLo = R₀.bot.1 := min_eq_left hR₀lt.le
          have hxHi0 : R₀.xHi = R₀.top.1 := max_eq_right hR₀lt.le
          have hxLoR : (Rect.mk R₀.bot r).xLo = R₀.bot.1 := min_eq_left hp1.le
          have hxHiR : (Rect.mk R₀.bot r).xHi = r.1 := max_eq_right hp1.le
          refine hmk hR₀I hR₀r ⟨hp1.ne, hp2⟩ ⟨hxLoR ▸ hp1.le, hxHiR ▸ le_rfl, hp2.le, le_rfl⟩
            (Finset.mem_insert_of_mem (hI.1 R₀ hR₀I).2.1) (Finset.mem_insert_self _ _)
            (.inl (hxLoR.trans hxLo0.symm)) (.inr hxHiR) (.inl rfl) (.inr rfl)
            ⟨hxLo0 ▸ hxLoR ▸ le_rfl, hxHiR ▸ hR₀r.2.1, le_rfl, hR₀r.2.2.2⟩
            (fun u huX hcu hbt => hbt.elim (fun h => .inl h) fun h =>
              (hrX (Prod.ext (le_antisymm (hxHiR ▸ h ▸ hcu.2.1) (hxHi0 ▸ hR₀r.2.1))
                (le_antisymm (h ▸ hcu.2.2.2) hR₀r.2.2.2) ▸ h ▸ huX)).elim) (.inr rfl)
        · obtain ⟨q, hqPR, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨hqImg, hq1, hq2⟩ := Finset.mem_filter.mp hqPR
          obtain ⟨R₀, hR₀ur, rfl⟩ := Finset.mem_image.mp hqImg
          obtain ⟨hR₀I, hR₀r, hR₀lt⟩ := Finset.mem_filter.mp hR₀ur
          have hxLo0 : R₀.xLo = R₀.bot.1 := min_eq_left hR₀lt.le
          have hxHi0 : R₀.xHi = R₀.top.1 := max_eq_right hR₀lt.le
          have hxLoR : (Rect.mk r R₀.top).xLo = r.1 := min_eq_left hq1.le
          have hxHiR : (Rect.mk r R₀.top).xHi = R₀.top.1 := max_eq_right hq1.le
          refine hmk hR₀I hR₀r ⟨hq1.ne, hq2⟩ ⟨hxLoR ▸ le_rfl, hxHiR ▸ hq1.le, le_rfl, hq2.le⟩
            (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (hI.1 R₀ hR₀I).2.2.1)
            (.inr hxLoR) (.inl (hxHiR.trans hxHi0.symm)) (.inr rfl) (.inl rfl)
            ⟨hxLoR ▸ hR₀r.1, hxHi0 ▸ hxHiR ▸ le_rfl, hR₀r.2.2.1, le_rfl⟩
            (fun u huX hcu hbt => hbt.elim (fun h =>
              (hrX (Prod.ext (le_antisymm (hxLo0 ▸ hR₀r.1) (hxLoR ▸ h ▸ hcu.1))
                (le_antisymm hR₀r.2.2.1 (h ▸ hcu.2.2.1)) ▸ h ▸ huX)).elim) fun h => .inr h)
            (.inl rfl)
        · obtain ⟨p, hpQR, rfl⟩ := Finset.mem_image.mp h4
          obtain ⟨hpImg, hp1, hp2⟩ := Finset.mem_filter.mp hpQR
          obtain ⟨R₀, hR₀ul, rfl⟩ := Finset.mem_image.mp hpImg
          obtain ⟨hR₀I, hR₀r, hR₀gt⟩ := Finset.mem_filter.mp hR₀ul
          have hxLo0 : R₀.xLo = R₀.top.1 := min_eq_right hR₀gt.le
          have hxHi0 : R₀.xHi = R₀.bot.1 := max_eq_left hR₀gt.le
          have hxLoR : (Rect.mk R₀.bot r).xLo = r.1 := min_eq_right hp1.le
          have hxHiR : (Rect.mk R₀.bot r).xHi = R₀.bot.1 := max_eq_left hp1.le
          refine hmk hR₀I hR₀r ⟨hp1.ne', hp2⟩ ⟨hxLoR ▸ le_rfl, hxHiR ▸ hp1.le, hp2.le, le_rfl⟩
            (Finset.mem_insert_of_mem (hI.1 R₀ hR₀I).2.1) (Finset.mem_insert_self _ _)
            (.inr hxLoR) (.inl (hxHiR.trans hxHi0.symm)) (.inl rfl) (.inr rfl)
            ⟨hxLoR ▸ hR₀r.1, hxHi0 ▸ hxHiR ▸ le_rfl, le_rfl, hR₀r.2.2.2⟩
            (fun u huX hcu hbt => hbt.elim (fun h => .inl h) fun h =>
              (hrX (Prod.ext (le_antisymm (hxLo0 ▸ hR₀r.1) (hxLoR ▸ h ▸ hcu.1))
                (le_antisymm (h ▸ hcu.2.2.2) hR₀r.2.2.2) ▸ h ▸ huX)).elim) (.inr rfl)
        · obtain ⟨q, hqQL, rfl⟩ := Finset.mem_image.mp h2
          obtain ⟨hqImg, hq1, hq2⟩ := Finset.mem_filter.mp hqQL
          obtain ⟨R₀, hR₀ul, rfl⟩ := Finset.mem_image.mp hqImg
          obtain ⟨hR₀I, hR₀r, hR₀gt⟩ := Finset.mem_filter.mp hR₀ul
          have hxLo0 : R₀.xLo = R₀.top.1 := min_eq_right hR₀gt.le
          have hxHi0 : R₀.xHi = R₀.bot.1 := max_eq_left hR₀gt.le
          have hxLoR : (Rect.mk r R₀.top).xLo = R₀.top.1 := min_eq_right hq1.le
          have hxHiR : (Rect.mk r R₀.top).xHi = r.1 := max_eq_left hq1.le
          refine hmk hR₀I hR₀r ⟨hq1.ne', hq2⟩ ⟨hxLoR ▸ hq1.le, hxHiR ▸ le_rfl, le_rfl, hq2.le⟩
            (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (hI.1 R₀ hR₀I).2.2.1)
            (.inl (hxLoR.trans hxLo0.symm)) (.inr hxHiR) (.inr rfl) (.inl rfl)
            ⟨hxLo0 ▸ hxLoR ▸ le_rfl, hxHiR ▸ hR₀r.2.1, hR₀r.2.2.1, le_rfl⟩
            (fun u huX hcu hbt => hbt.elim (fun h =>
              (hrX (Prod.ext (le_antisymm (hxHiR ▸ h ▸ hcu.2.1) (hxHi0 ▸ hR₀r.2.1))
                (le_antisymm hR₀r.2.2.1 (h ▸ hcu.2.2.1)) ▸ h ▸ huX)).elim) fun h => .inr h)
            (.inl rfl)
      -- Verify `IndependentRects X' I'`.
      have hI' : IndependentRects X' I' := by
        refine ⟨fun R hR => ?_, fun R₁ hR₁ R₂ hR₂ hne => ?_⟩
        · rcases Finset.mem_union.mp hR with hOld | hNew
          · obtain ⟨hRI, hnotS⟩ := Finset.mem_sdiff.mp hOld
            have hnotr : ¬ R.Contains r := fun hc => hnotS (Finset.mem_filter.mpr ⟨hRI, hc⟩)
            obtain ⟨hval, hb, ht, hu⟩ := hI.1 R hRI
            refine ⟨hval, Finset.mem_insert_of_mem hb, Finset.mem_insert_of_mem ht,
              fun u huX' hc => ?_⟩
            rcases Finset.mem_insert.mp huX' with rfl | huX
            · exact (hnotr hc).elim
            · exact hu u huX hc
          · exact (hN_parent R hNew).2.2.2
        · -- No corner of `R₁` in interior of `R₂`: 4 cases.
          rcases Finset.mem_union.mp hR₁ with h1Old | h1New <;>
          rcases Finset.mem_union.mp hR₂ with h2Old | h2New
          · exact hI.2 R₁ (Finset.mem_sdiff.mp h1Old).1 R₂ (Finset.mem_sdiff.mp h2Old).1 hne
          · -- `R₁` old, `R₂` new (contained in some `R₀ ∈ S`): `R₂.InInterior ⊆ R₀.InInterior`.
            obtain ⟨h1I, h1notS⟩ := Finset.mem_sdiff.mp h1Old
            obtain ⟨_, _, ⟨R₀, hR₀S, _, _, _, _, hxL, hxH, htL, htH⟩, _⟩ := hN_parent R₂ h2New
            obtain ⟨h0I, h0r⟩ := Finset.mem_filter.mp hR₀S
            have h10_ne : R₁ ≠ R₀ := fun h => h1notS (h ▸ hR₀S)
            intro hcor
            have hmono : ∀ p, R₂.InInterior p → R₀.InInterior p := fun p hp =>
              ⟨lt_of_le_of_lt hxL hp.1, lt_of_lt_of_le hp.2.1 hxH,
                lt_of_le_of_lt htL hp.2.2.1, lt_of_lt_of_le hp.2.2.2 htH⟩
            exact hI.2 R₁ h1I R₀ h0I h10_ne
              (hcor.imp (hmono _) (·.imp (hmono _) (·.imp (hmono _) (hmono _))))
          · -- `R₁` new (from `R₀ ∈ S`), `R₂` old (`¬ R₂.Contains r`):
            obtain ⟨h2I, h2notS⟩ := Finset.mem_sdiff.mp h2Old
            have hr2 : ¬ R₂.Contains r := fun hc => h2notS (Finset.mem_filter.mpr ⟨h2I, hc⟩)
            obtain ⟨_, _, ⟨R₀, hR₀S, hxL, hxH, htL, htH, _, _, _, _⟩, _⟩ := hN_parent R₁ h1New
            obtain ⟨h0I, h0r⟩ := Finset.mem_filter.mp hR₀S
            have h02_ne : R₀ ≠ R₂ := fun h => hr2 (h ▸ h0r)
            have h02 := hI.2 R₀ h0I R₂ h2I h02_ne
            have hedge := not_edge_split_inInterior hI h0I h2I h0r hr2
            have hr_not_int : ¬ R₂.InInterior r := fun h =>
              hr2 ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
            intro hcor
            rcases hcor with hc | hc | hc | hc
            · rcases hxL with h | h <;> rcases htL with k | k
              · exact h02 (.inl (h ▸ k ▸ hc))
              · exact hedge.1 (h ▸ k ▸ hc)
              · exact hedge.2.2.1 (h ▸ k ▸ hc)
              · rw [h, k] at hc; exact hr_not_int hc
            · rcases hxL with h | h <;> rcases htH with k | k
              · exact h02 (.inr (.inl (h ▸ k ▸ hc)))
              · exact hedge.1 (h ▸ k ▸ hc)
              · exact hedge.2.2.2 (h ▸ k ▸ hc)
              · rw [h, k] at hc; exact hr_not_int hc
            · rcases hxH with h | h <;> rcases htL with k | k
              · exact h02 (.inr (.inr (.inl (h ▸ k ▸ hc))))
              · exact hedge.2.1 (h ▸ k ▸ hc)
              · exact hedge.2.2.1 (h ▸ k ▸ hc)
              · rw [h, k] at hc; exact hr_not_int hc
            · rcases hxH with h | h <;> rcases htH with k | k
              · exact h02 (.inr (.inr (.inr (h ▸ k ▸ hc))))
              · exact hedge.2.1 (h ▸ k ▸ hc)
              · exact hedge.2.2.2 (h ▸ k ▸ hc)
              · rw [h, k] at hc; exact hr_not_int hc
          · -- Both `R₁, R₂ ∈ N`: every `R ∈ N` has `r` as a corner, so its open interior avoids
            -- the axes `x = r.1` and `t = r.2` and lies in one strict quadrant around `r`.
            -- The ONLY corner of `R₁` not on `x = r.1` or `t = r.2` is its non-`r` point-corner
            -- `p₁ ∈ X`, which CANNOT lie in `R₂.InInterior` because `R₂` is unsatisfied in `X'`!
            have h1_unsat := (hN_parent R₁ h1New).2.2.2
            have h2_unsat := (hN_parent R₂ h2New).2.2.2
            have h2_axes : ∀ p : α × β, R₂.InInterior p → p.1 ≠ r.1 ∧ p.2 ≠ r.2 := by
              intro p hp
              simp only [N, Finset.mem_union] at h2New
              rcases h2New with ((h3 | h1) | h4) | h2
              · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h3
                obtain ⟨_, hq1, hq2⟩ := Finset.mem_filter.mp hq
                simp only [Rect.InInterior, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
                  min_eq_left hq1.le, max_eq_right hq1.le] at hp
                exact ⟨hp.2.1.ne, hp.2.2.2.ne⟩
              · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨_, hq1, hq2⟩ := Finset.mem_filter.mp hq
                simp only [Rect.InInterior, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
                  min_eq_left hq1.le, max_eq_right hq1.le] at hp
                exact ⟨hp.1.ne', hp.2.2.1.ne'⟩
              · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h4
                obtain ⟨_, hq1, hq2⟩ := Finset.mem_filter.mp hq
                simp only [Rect.InInterior, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
                  min_eq_right hq1.le, max_eq_left hq1.le] at hp
                exact ⟨hp.1.ne', hp.2.2.2.ne⟩
              · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
                obtain ⟨_, hq1, hq2⟩ := Finset.mem_filter.mp hq
                simp only [Rect.InInterior, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
                  min_eq_right hq1.le, max_eq_left hq1.le] at hp
                exact ⟨hp.2.1.ne, hp.2.2.1.ne'⟩
            have hpt_not_int : ∀ p ∈ X', ¬ R₂.InInterior p := by
              intro p hpX' hpint
              have hpc : R₂.Contains p := ⟨hpint.1.le, hpint.2.1.le, hpint.2.2.1.le, hpint.2.2.2.le⟩
              rcases h2_unsat.2.2.2 p hpX' hpc with rfl | rfl
              · exact hpint.2.2.1.ne rfl
              · exact hpint.2.2.2.ne rfl
            intro hcor
            simp only [N, Finset.mem_union] at h1New
            rcases h1New with ((h3 | h1) | h4) | h2
            · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h3
              obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hp
              simp only [Rect.HasCornerInInterior, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
                min_eq_left hp1.le, max_eq_right hp1.le] at hcor
              rcases hcor with hc | hc | hc | hc
              · exact hpt_not_int p h1_unsat.2.1 hc
              · exact (h2_axes _ hc).2 rfl
              · exact (h2_axes _ hc).1 rfl
              · exact (h2_axes _ hc).1 rfl
            · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨_, hq1, hq2⟩ := Finset.mem_filter.mp hq
              simp only [Rect.HasCornerInInterior, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
                min_eq_left hq1.le, max_eq_right hq1.le] at hcor
              rcases hcor with hc | hc | hc | hc
              · exact (h2_axes _ hc).1 rfl
              · exact (h2_axes _ hc).1 rfl
              · exact (h2_axes _ hc).2 rfl
              · exact hpt_not_int q h1_unsat.2.2.1 hc
            · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h4
              obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hp
              simp only [Rect.HasCornerInInterior, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
                min_eq_right hp1.le, max_eq_left hp1.le] at hcor
              rcases hcor with hc | hc | hc | hc
              · exact (h2_axes _ hc).1 rfl
              · exact (h2_axes _ hc).1 rfl
              · exact hpt_not_int p h1_unsat.2.1 hc
              · exact (h2_axes _ hc).2 rfl
            · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
              obtain ⟨_, hq1, hq2⟩ := Finset.mem_filter.mp hq
              simp only [Rect.HasCornerInInterior, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
                min_eq_right hq1.le, max_eq_left hq1.le] at hcor
              rcases hcor with hc | hc | hc | hc
              · exact (h2_axes _ hc).2 rfl
              · exact hpt_not_int q h1_unsat.2.2.1 hc
              · exact (h2_axes _ hc).1 rfl
              · exact (h2_axes _ hc).1 rfl
      -- Now compare `I.card` and `I'.card` using pairwise disjointness of `I \ S, N3, N1, N4, N2`.
      have hdisj_old : Disjoint (I \ S) N := Finset.disjoint_left.mpr fun R hOld hNew => by
        obtain ⟨hRI, hnotS⟩ := Finset.mem_sdiff.mp hOld
        exact hnotS (Finset.mem_filter.mpr ⟨hRI, (hN_parent R hNew).2.1⟩)
      have hN3_card : N3.card = PL.card :=
        Finset.card_image_of_injective _ fun _ _ h => congrArg Rect.bot h
      have hN1_card : N1.card = PR.card :=
        Finset.card_image_of_injective _ fun _ _ h => congrArg Rect.top h
      have hN4_card : N4.card = QR.card :=
        Finset.card_image_of_injective _ fun _ _ h => congrArg Rect.bot h
      have hN2_card : N2.card = QL.card :=
        Finset.card_image_of_injective _ fun _ _ h => congrArg Rect.top h
      have hdisj_31 : Disjoint N3 N1 := Finset.disjoint_left.mpr fun R h3 h1 => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h3
        obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp h1
        have hp2 := (Finset.mem_filter.mp hp).2.2
        have hpr : p = r := (congrArg Rect.bot heq).symm
        exact hp2.ne (congrArg Prod.snd hpr)
      have hdisj_31_4 : Disjoint (N3 ∪ N1) N4 := Finset.disjoint_left.mpr fun R h31 h4 => by
        obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp h4
        have hp'1 := (Finset.mem_filter.mp hp').2.1
        have hp'2 := (Finset.mem_filter.mp hp').2.2
        rcases Finset.mem_union.mp h31 with h3 | h1
        · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp h3
          have hp1 := (Finset.mem_filter.mp hp).2.1
          have hpeq : p = p' := congrArg Rect.bot heq
          exact lt_asymm hp1 (hpeq ▸ hp'1)
        · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp h1
          have hpr : p' = r := (congrArg Rect.bot heq).symm
          exact hp'2.ne (congrArg Prod.snd hpr)
      have hdisj_314_2 : Disjoint ((N3 ∪ N1) ∪ N4) N2 :=
        Finset.disjoint_left.mpr fun R h314 h2 => by
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp h2
        have hq'1 := (Finset.mem_filter.mp hq').2.1
        have hq'2 := (Finset.mem_filter.mp hq').2.2
        rcases Finset.mem_union.mp h314 with h31 | h4
        · rcases Finset.mem_union.mp h31 with h3 | h1
          · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp h3
            have hqr : q' = r := (congrArg Rect.top heq).symm
            exact hq'2.ne' (congrArg Prod.snd hqr)
          · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp h1
            have hq1 := (Finset.mem_filter.mp hq).2.1
            have hqeq : q = q' := congrArg Rect.top heq
            exact lt_asymm hq1 (hqeq ▸ hq'1)
        · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp h4
          have hqr : q' = r := (congrArg Rect.top heq).symm
          exact hq'2.ne' (congrArg Prod.snd hqr)
      have hN_card : N.card = PL.card + PR.card + QR.card + QL.card := by
        simp only [N, Finset.card_union_of_disjoint hdisj_314_2,
          Finset.card_union_of_disjoint hdisj_31_4, Finset.card_union_of_disjoint hdisj_31,
          hN3_card, hN1_card, hN4_card, hN2_card]
      have hI'_card : I'.card = (I \ S).card + (PL.card + PR.card + QR.card + QL.card) := by
        rw [Finset.card_union_of_disjoint hdisj_old, hN_card]
      have hS_sub : S ⊆ S_ur ∪ S_ul := by
        intro R hRS
        obtain ⟨hRI, hRr⟩ := Finset.mem_filter.mp hRS
        rcases lt_or_gt_of_ne (hI.1 R hRI).1.1 with hlt | hgt
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hRI, hRr, hlt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hRI, hRr, hgt⟩)
      have hS_le : S.card ≤ PL.card + PR.card + QR.card + QL.card + 12 := by
        have h1 : S_ur.card ≤ PL.card + PR.card + 6 := by
          convert card_upRight_hit_le hI hrX
        have h2 : S_ul.card ≤ QR.card + QL.card + 6 := by
          convert card_upLeft_hit_le hI hrX
        have h3 := (Finset.card_le_card hS_sub).trans (Finset.card_union_le S_ur S_ul)
        omega
      have hS_sub_I : S ⊆ I := Finset.filter_subset _ I
      have hI_split : (I \ S).card + S.card = I.card := Finset.card_sdiff_add_card_eq_card hS_sub_I
      have hih := ih hn' hX'E hI'
      omega
  exact hgen (E \ X).card rfl hsub hI

end IndependentRectangles

/-! ### Wilber's Second Lower Bound (Funnel Bound) -/

section WilberSecond

variable {α : Type*} [LinearOrder α]

/-- Backward funnel scan for target key `x` over reversed history entries `(key, idx)` strictly
before the previous access of `x`, recording `(key, idx, isRight)` whenever a key strictly
tightens the enclosing open interval `(lo, hi)` around `x`. -/
@[expose] def funnelScan (x : α) (lo hi : Option α) :
    List (α × ℕ) → List (α × ℕ × Bool)
  | [] => []
  | (y, idx) :: rest =>
      if y = x then []
      else if y < x then
        if lo.all (· < y) then (y, idx, false) :: funnelScan x (some y) hi rest
        else funnelScan x lo hi rest
      else
        if hi.all (y < ·) then (y, idx, true) :: funnelScan x lo (some y) rest
        else funnelScan x lo hi rest

/-- Backward funnel sequence of access `j` in `xs`, scanning `j - 1, j - 2, …` down to the
previous access of `xs[j]`. -/
@[expose] def funnelOf (xs : List α) (j : Fin xs.length) : List (α × ℕ × Bool) :=
  funnelScan xs[j] none none ((xs.take j.val).zipIdx.reverse)

/-- Number of left/right alternations in the funnel of access `j` ([Wilber1989]). -/
@[expose] def funnelAlter (xs : List α) (j : Fin xs.length) : ℕ :=
  alternations ((funnelOf xs j).map fun (_, _, isRight) => isRight)

/-- **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]): sum of `funnelAlter xs j`
across all accesses `j` in `xs`. -/
@[expose] def wilberSecond (xs : List α) : ℕ :=
  ∑ j : Fin xs.length, funnelAlter xs j

/-- Structural invariant characterizing every adjacent pair in `funnelScan`: given a suffix of
`((xs.take j).zipIdx.reverse)` covering indices `0, …, k - 1` (in reverse order), where `lo` is
the maximum key `< xs[j]` accessed in `[k, j)` (if any) and `hi` is the minimum key `> xs[j]`
accessed in `[k, j)` (if any), with no access to `xs[j]` in `[k, j)`. -/
private structure FunnelWindow (xs : List α) (j : Fin xs.length) (k : ℕ)
    (lo hi : Option α) : Prop where
  hk_le : k ≤ j.val
  no_eq : ∀ (t : ℕ), k ≤ t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) ≠ xs[j]
  lo_spec : (lo = none → ∀ (t : ℕ), k ≤ t → (ht : t < j.val) →
      ¬ xs[t]'(lt_trans ht j.isLt) < xs[j]) ∧
    ∀ a, lo = some a → a < xs[j] ∧
      (∃ (t : ℕ) (_ : k ≤ t) (ht : t < j.val), xs[t]'(lt_trans ht j.isLt) = a) ∧
      (∀ (t : ℕ), k ≤ t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) < xs[j] →
        xs[t]'(lt_trans ht j.isLt) ≤ a)
  hi_spec : (hi = none → ∀ (t : ℕ), k ≤ t → (ht : t < j.val) →
      ¬ xs[j] < xs[t]'(lt_trans ht j.isLt)) ∧
    ∀ b, hi = some b → xs[j] < b ∧
      (∃ (t : ℕ) (_ : k ≤ t) (ht : t < j.val), xs[t]'(lt_trans ht j.isLt) = b) ∧
      (∀ (t : ℕ), k ≤ t → (ht : t < j.val) → xs[j] < xs[t]'(lt_trans ht j.isLt) →
        b ≤ xs[t]'(lt_trans ht j.isLt))

/-- Every adjacent alternating pair `(y₁, s₁, b₁)` followed by `(y₂, s₂, b₂)` in `funnelScan`
satisfies the exact funnel window properties needed to construct an independent unsatisfied
rectangle. -/
private structure AltPairSpec (xs : List α) (j : Fin xs.length)
    (e₁ e₂ : α × ℕ × Bool) : Prop where
  hs₂_lt_s₁ : e₂.2.1 < e₁.2.1
  hs₁_lt_j : e₁.2.1 < j.val
  hy₁ : xs[e₁.2.1]'(lt_trans hs₁_lt_j j.isLt) = e₁.1
  hy₂ : xs[e₂.2.1]'(lt_trans (lt_trans hs₂_lt_s₁ hs₁_lt_j) j.isLt) = e₂.1
  hside_ne : e₁.2.2 ≠ e₂.2.2
  hside₁ : (e₁.2.2 = false → e₁.1 < xs[j]) ∧ (e₁.2.2 = true → xs[j] < e₁.1)
  hside₂ : (e₂.2.2 = false → e₂.1 < xs[j]) ∧ (e₂.2.2 = true → xs[j] < e₂.1)
  hno_eq : ∀ (t : ℕ), e₂.2.1 < t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) ≠ xs[j]
  hno_mid : ∀ (t : ℕ), e₂.2.1 < t → (ht : t < j.val) →
    ¬ (min e₁.1 e₂.1 < xs[t]'(lt_trans ht j.isLt) ∧
        xs[t]'(lt_trans ht j.isLt) < max e₁.1 e₂.1)
  hno_y₂ : ∀ (t : ℕ), e₂.2.1 < t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) ≠ e₂.1
  hskip_left : ∀ (t : ℕ), e₂.2.1 < t → (ht : t < e₁.2.1) →
    xs[t]'(lt_trans (lt_trans ht hs₁_lt_j) j.isLt) < xs[j] →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
      xs[t]'(lt_trans (lt_trans ht hs₁_lt_j) j.isLt) ≤ xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) < xs[j]
  hskip_right : ∀ (t : ℕ), e₂.2.1 < t → (ht : t < e₁.2.1) →
    xs[j] < xs[t]'(lt_trans (lt_trans ht hs₁_lt_j) j.isLt) →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
      xs[j] < xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) ≤ xs[t]'(lt_trans (lt_trans ht hs₁_lt_j) j.isLt)

omit [LinearOrder α] in
private theorem take_zipIdx_reverse_succ (xs : List α) {k : ℕ} (hk : k < xs.length) :
    ((xs.take (k + 1)).zipIdx).reverse = (xs[k], k) :: ((xs.take k).zipIdx).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.zipIdx_append,
    List.reverse_append]
  have hlen : (xs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  simp [hlen]

/-- Specification of the first entry emitted by `funnelScan` from a valid `FunnelWindow`. -/
private theorem funnelScan_head_spec (xs : List α) (j : Fin xs.length) :
    ∀ (k : ℕ) (lo hi : Option α) (hw : FunnelWindow xs j k lo hi)
      (e : α × ℕ × Bool) (rest : List (α × ℕ × Bool)),
      funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse) = e :: rest →
      ∃ (he_lt : e.2.1 < k),
      xs[e.2.1]'(lt_of_lt_of_le he_lt (hw.hk_le.trans j.isLt.le)) = e.1 ∧
      (e.2.2 = false → e.1 < xs[j] ∧ (∀ a, lo = some a → a < e.1)) ∧
      (e.2.2 = true → xs[j] < e.1 ∧ (∀ b, hi = some b → e.1 < b)) ∧
      (∀ (t : ℕ), e.2.1 < t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) ≠ xs[j]) ∧
      (∀ (t : ℕ), e.2.1 < t → (ht : t < k) →
        xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le)) < xs[j] →
        ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
          xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le)) ≤ xs[t']'(lt_trans ht' j.isLt) ∧
          xs[t']'(lt_trans ht' j.isLt) < xs[j]) ∧
      (∀ (t : ℕ), e.2.1 < t → (ht : t < k) →
        xs[j] < xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le)) →
        ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val), xs[j] < xs[t']'(lt_trans ht' j.isLt) ∧
          xs[t']'(lt_trans ht' j.isLt) ≤ xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le))) ∧
      (∀ (t : ℕ), e.2.1 < t → (ht : t < j.val) →
        (e.2.2 = false → xs[t]'(lt_trans ht j.isLt) < xs[j] →
          xs[t]'(lt_trans ht j.isLt) < e.1) ∧
        (e.2.2 = true → xs[j] < xs[t]'(lt_trans ht j.isLt) →
          e.1 < xs[t]'(lt_trans ht j.isLt))) ∧
      (∀ (t : ℕ), e.2.1 < t → (ht : t < k) →
        (xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le)) < xs[j] →
          ∀ a, lo = some a → xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le)) ≤ a) ∧
        (xs[j] < xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le)) →
          ∀ b, hi = some b → b ≤ xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le)))) ∧
      (e.2.2 = false → FunnelWindow xs j e.2.1 (some e.1) hi ∧
        rest = funnelScan xs[j] (some e.1) hi ((xs.take e.2.1).zipIdx.reverse)) ∧
      (e.2.2 = true → FunnelWindow xs j e.2.1 lo (some e.1) ∧
        rest = funnelScan xs[j] lo (some e.1) ((xs.take e.2.1).zipIdx.reverse)) := by
  intro k
  induction k with
  | zero =>
    intro lo hi _ e rest h
    simp [funnelScan] at h
  | succ k ih =>
    intro lo hi hw e rest h
    have hk_lt : k < xs.length := lt_of_lt_of_le (Nat.lt_succ_self k) (hw.hk_le.trans j.isLt.le)
    rw [take_zipIdx_reverse_succ xs hk_lt, funnelScan] at h
    by_cases heq : xs[k] = xs[j]
    · simp [heq] at h
    · simp only [heq, ↓reduceIte] at h
      by_cases hlt : xs[k] < xs[j]
      · simp only [hlt, ↓reduceIte] at h
        by_cases hlo : lo.all (· < xs[k])
        · simp only [hlo, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := List.cons.inj h
          have hlo_lt : ∀ a, lo = some a → a < xs[k] := by
            intro a ha; subst ha; simpa using hlo
          have hprev_lt : ∀ (t : ℕ), k < t → (ht : t < j.val) →
              xs[t]'(lt_trans ht j.isLt) < xs[j] → xs[t]'(lt_trans ht j.isLt) < xs[k] := by
            intro t ht1 ht2 htx
            cases hlo_eq : lo with
            | none => exact (hw.lo_spec.1 hlo_eq t (by omega) ht2 htx).elim
            | some a =>
              exact lt_of_le_of_lt ((hw.lo_spec.2 a hlo_eq).2.2 t (by omega) ht2 htx)
                (hlo_lt a hlo_eq)
          have hw_next : FunnelWindow xs j k (some xs[k]) hi := by
            refine ⟨by have := hw.hk_le; omega, fun t ht1 ht2 => ?_,
              ⟨by simp, fun a ha => ?_⟩, ⟨fun hhi_n t ht1 ht2 => ?_, fun b hb => ?_⟩⟩
            · rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact heq
              · exact hw.no_eq t (by omega) ht2
            · obtain rfl := Option.some.inj ha
              refine ⟨hlt, ⟨k, le_rfl, by have := hw.hk_le; omega, rfl⟩, fun t ht1 ht2 htx => ?_⟩
              rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact le_rfl
              · exact (hprev_lt t hlt_t ht2 htx).le
            · rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact not_lt_of_gt hlt
              · exact hw.hi_spec.1 hhi_n t (by omega) ht2
            · obtain ⟨hb_gt, ⟨tb, htb1, htb2, htb_eq⟩, hb_min⟩ := hw.hi_spec.2 b hb
              refine ⟨hb_gt, ⟨tb, by omega, htb2, htb_eq⟩, fun t ht1 ht2 htx => ?_⟩
              rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact (lt_asymm hlt htx).elim
              · exact hb_min t (by omega) ht2 htx
          refine ⟨Nat.lt_succ_self k, rfl, fun _ => ⟨hlt, hlo_lt⟩, fun hf => Bool.noConfusion hf,
            fun t ht1 ht2 => hw.no_eq t (Nat.succ_le_of_lt ht1) ht2,
            fun t ht1 ht2 _ => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim,
            fun t ht1 ht2 _ => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim,
            fun t ht1 ht2 => ⟨fun _ htx => hprev_lt t ht1 ht2 htx, fun hf => Bool.noConfusion hf⟩,
            fun t ht1 ht2 => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim,
            fun _ => ⟨hw_next, rfl⟩, fun hf => Bool.noConfusion hf⟩
        · simp only [hlo, Bool.false_eq_true, ↓reduceIte] at h
          have hlo_some : ∃ a, lo = some a ∧ xs[k] ≤ a := by
            cases hlo_eq : lo with
            | none => simp [hlo_eq] at hlo
            | some a =>
              simp only [hlo_eq, Option.all_some, decide_eq_true_eq, not_lt] at hlo
              exact ⟨a, rfl, hlo⟩
          obtain ⟨a, ha_eq, hka⟩ := hlo_some
          obtain ⟨ha_lt, ⟨ta, hta1, hta2, hta_eq⟩, ha_max⟩ := hw.lo_spec.2 a ha_eq
          have hw_next : FunnelWindow xs j k lo hi := by
            refine ⟨by have := hw.hk_le; omega, fun t ht1 ht2 => ?_,
              ⟨fun h' => by simp [ha_eq] at h', fun a' ha' => ?_⟩,
              ⟨fun hhi_n t ht1 ht2 => ?_, fun b hb => ?_⟩⟩
            · rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact heq
              · exact hw.no_eq t (by omega) ht2
            · rw [ha_eq] at ha'; obtain rfl := Option.some.inj ha'
              refine ⟨ha_lt, ⟨ta, by omega, hta2, hta_eq⟩, fun t ht1 ht2 htx => ?_⟩
              rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact hka
              · exact ha_max t (by omega) ht2 htx
            · rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact not_lt_of_gt hlt
              · exact hw.hi_spec.1 hhi_n t (by omega) ht2
            · obtain ⟨hb_gt, ⟨tb, htb1, htb2, htb_eq⟩, hb_min⟩ := hw.hi_spec.2 b hb
              refine ⟨hb_gt, ⟨tb, by omega, htb2, htb_eq⟩, fun t ht1 ht2 htx => ?_⟩
              rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact (lt_asymm hlt htx).elim
              · exact hb_min t (by omega) ht2 htx
          obtain ⟨he_lt, he_val, hsF, hsT, hno, hskL, hskR, hstrict, hskipB, hwF, hwT⟩ :=
            ih lo hi hw_next e rest h
          refine ⟨Nat.lt_succ_of_lt he_lt, he_val, hsF, hsT, hno, fun t ht1 ht2 htx => ?_,
            fun t ht1 ht2 htx => ?_, hstrict, fun t ht1 ht2 => ?_, hwF, hwT⟩
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt_t
            · exact ⟨ta, by omega, hta2, hta_eq.symm ▸ hka, hta_eq.symm ▸ ha_lt⟩
            · exact hskL t ht1 hlt_t htx
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt_t
            · exact (lt_asymm hlt htx).elim
            · exact hskR t ht1 hlt_t htx
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt_t
            · exact ⟨fun _ a' ha' => by
                  rw [ha_eq] at ha'; obtain rfl := Option.some.inj ha'; exact hka,
                fun hgt _ _ => (lt_asymm hlt hgt).elim⟩
            · exact hskipB t ht1 hlt_t
      · simp only [hlt, ↓reduceIte] at h
        have hgt : xs[j] < xs[k] := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        by_cases hhi : hi.all (xs[k] < ·)
        · simp only [hhi, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := List.cons.inj h
          have hhi_gt : ∀ b, hi = some b → xs[k] < b := by
            intro b hb; subst hb; simpa using hhi
          have hprev_gt : ∀ (t : ℕ), k < t → (ht : t < j.val) →
              xs[j] < xs[t]'(lt_trans ht j.isLt) → xs[k] < xs[t]'(lt_trans ht j.isLt) := by
            intro t ht1 ht2 htx
            cases hhi_eq : hi with
            | none => exact (hw.hi_spec.1 hhi_eq t (by omega) ht2 htx).elim
            | some b =>
              exact lt_of_lt_of_le (hhi_gt b hhi_eq)
                ((hw.hi_spec.2 b hhi_eq).2.2 t (by omega) ht2 htx)
          have hw_next : FunnelWindow xs j k lo (some xs[k]) := by
            refine ⟨by have := hw.hk_le; omega, fun t ht1 ht2 => ?_,
              ⟨fun hlo_n t ht1 ht2 => ?_, fun a ha => ?_⟩, ⟨by simp, fun b hb => ?_⟩⟩
            · rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact heq
              · exact hw.no_eq t (by omega) ht2
            · rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact hlt
              · exact hw.lo_spec.1 hlo_n t (by omega) ht2
            · obtain ⟨ha_lt, ⟨ta, hta1, hta2, hta_eq⟩, ha_max⟩ := hw.lo_spec.2 a ha
              refine ⟨ha_lt, ⟨ta, by omega, hta2, hta_eq⟩, fun t ht1 ht2 htx => ?_⟩
              rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact (hlt htx).elim
              · exact ha_max t (by omega) ht2 htx
            · obtain rfl := Option.some.inj hb
              refine ⟨hgt, ⟨k, le_rfl, by have := hw.hk_le; omega, rfl⟩, fun t ht1 ht2 htx => ?_⟩
              rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact le_rfl
              · exact (hprev_gt t hlt_t ht2 htx).le
          refine ⟨Nat.lt_succ_self k, rfl, fun hf => Bool.noConfusion hf, fun _ => ⟨hgt, hhi_gt⟩,
            fun t ht1 ht2 => hw.no_eq t (Nat.succ_le_of_lt ht1) ht2,
            fun t ht1 ht2 _ => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim,
            fun t ht1 ht2 _ => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim,
            fun t ht1 ht2 => ⟨fun hf => Bool.noConfusion hf, fun _ htx => hprev_gt t ht1 ht2 htx⟩,
            fun t ht1 ht2 => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim,
            fun hf => Bool.noConfusion hf, fun _ => ⟨hw_next, rfl⟩⟩
        · simp only [hhi, Bool.false_eq_true, ↓reduceIte] at h
          have hhi_some : ∃ b, hi = some b ∧ b ≤ xs[k] := by
            cases hhi_eq : hi with
            | none => simp [hhi_eq] at hhi
            | some b =>
              simp only [hhi_eq, Option.all_some, decide_eq_true_eq, not_lt] at hhi
              exact ⟨b, rfl, hhi⟩
          obtain ⟨b, hb_eq, hbk⟩ := hhi_some
          obtain ⟨hb_gt, ⟨tb, htb1, htb2, htb_eq⟩, hb_min⟩ := hw.hi_spec.2 b hb_eq
          have hw_next : FunnelWindow xs j k lo hi := by
            refine ⟨by have := hw.hk_le; omega, fun t ht1 ht2 => ?_,
              ⟨fun hlo_n t ht1 ht2 => ?_, fun a ha => ?_⟩,
              ⟨fun h' => by simp [hb_eq] at h', fun b' hb' => ?_⟩⟩
            · rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact heq
              · exact hw.no_eq t (by omega) ht2
            · rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact hlt
              · exact hw.lo_spec.1 hlo_n t (by omega) ht2
            · obtain ⟨ha_lt, ⟨ta, hta1, hta2, hta_eq⟩, ha_max⟩ := hw.lo_spec.2 a ha
              refine ⟨ha_lt, ⟨ta, by omega, hta2, hta_eq⟩, fun t ht1 ht2 htx => ?_⟩
              rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact (hlt htx).elim
              · exact ha_max t (by omega) ht2 htx
            · rw [hb_eq] at hb'; obtain rfl := Option.some.inj hb'
              refine ⟨hb_gt, ⟨tb, by omega, htb2, htb_eq⟩, fun t ht1 ht2 htx => ?_⟩
              rcases eq_or_lt_of_le ht1 with rfl | hlt_t
              · exact hbk
              · exact hb_min t (by omega) ht2 htx
          obtain ⟨he_lt, he_val, hsF, hsT, hno, hskL, hskR, hstrict, hskipB, hwF, hwT⟩ :=
            ih lo hi hw_next e rest h
          refine ⟨Nat.lt_succ_of_lt he_lt, he_val, hsF, hsT, hno, fun t ht1 ht2 htx => ?_,
            fun t ht1 ht2 htx => ?_, hstrict, fun t ht1 ht2 => ?_, hwF, hwT⟩
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt_t
            · exact (hlt htx).elim
            · exact hskL t ht1 hlt_t htx
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt_t
            · exact ⟨tb, by omega, htb2, htb_eq.symm ▸ hb_gt, htb_eq.symm ▸ hbk⟩
            · exact hskR t ht1 hlt_t htx
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt_t
            · exact ⟨fun hlt' _ _ => (hlt hlt').elim,
                fun _ b' hb' => by rw [hb_eq] at hb'; obtain rfl := Option.some.inj hb'; exact hbk⟩
            · exact hskipB t ht1 hlt_t

/-- Every adjacent alternating pair in `funnelScan` from a valid `FunnelWindow` satisfies
`AltPairSpec`. -/
private theorem funnelScan_adj_altPairSpec (xs : List α) (j : Fin xs.length) :
    ∀ (k : ℕ) (lo hi : Option α) (_hw : FunnelWindow xs j k lo hi)
      (i : ℕ) (hi1 : i + 1 < (funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse)).length),
      ((funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse))[i]'(by omega)).2.2 ≠
        (funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse))[i + 1].2.2 →
      AltPairSpec xs j
        ((funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse))[i]'(by omega))
        (funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse))[i + 1] := by
  have haux : ∀ (i k : ℕ) (lo hi : Option α) (_hw : FunnelWindow xs j k lo hi)
      (L : List (α × ℕ × Bool)) (_hL : funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse) = L)
      (hi1 : i + 1 < L.length),
      (L[i]'(by omega)).2.2 ≠ L[i + 1].2.2 → AltPairSpec xs j (L[i]'(by omega)) L[i + 1] := by
    intro i
    induction i with
    | zero =>
      intro k lo hi hw L hL hi1 hne
      cases L with
      | nil => simp at hi1
      | cons e₁ rest =>
        cases rest with
        | nil => simp at hi1
        | cons e₂ rest' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hne ⊢
          obtain ⟨hs1_lt, hy1, hs1F, hs1T, hno1, _, _, hstr1, _, hw1F, hw1T⟩ :=
            funnelScan_head_spec xs j k lo hi hw e₁ (e₂ :: rest') hL
          cases hb1 : e₁.2.2 with
          | false =>
            have hb2 : e₂.2.2 = true := by
              cases hb2' : e₂.2.2
              · exact (hne (hb1.trans hb2'.symm)).elim
              · rfl
            obtain ⟨hw1, hrest⟩ := hw1F hb1
            obtain ⟨hs2_lt, hy2, _, hs2T, hno2, hskL, hskR, hstr2, hskipB2, _, _⟩ :=
              funnelScan_head_spec xs j e₁.2.1 (some e₁.1) hi hw1 e₂ rest' hrest.symm
            have h1lt : e₁.1 < xs[j] := (hs1F hb1).1
            have h2gt : xs[j] < e₂.1 := (hs2T hb2).1
            have hmin : min e₁.1 e₂.1 = e₁.1 := min_eq_left (lt_trans h1lt h2gt).le
            have hmax : max e₁.1 e₂.1 = e₂.1 := max_eq_right (lt_trans h1lt h2gt).le
            refine ⟨hs2_lt, lt_of_lt_of_le hs1_lt hw.hk_le, hy1, hy2, hne,
              ⟨fun _ => h1lt, fun h => Bool.noConfusion (hb1.symm.trans h)⟩,
              ⟨fun h => Bool.noConfusion (hb2.symm.trans h), fun _ => h2gt⟩, hno2,
              fun t ht1 ht2 ⟨hlo_t, hhi_t⟩ => ?_, fun t ht1 ht2 heq2 => ?_, hskL, hskR⟩
            · rw [hmin] at hlo_t; rw [hmax] at hhi_t
              rcases lt_trichotomy (xs[t]'(lt_trans ht2 j.isLt)) xs[j] with htx | heq | hxt
              · rcases lt_trichotomy t e₁.2.1 with hts | rfl | hst
                · exact not_le_of_gt hlo_t ((hskipB2 t ht1 hts).1 htx e₁.1 rfl)
                · exact hlo_t.ne hy1.symm
                · exact not_le_of_gt hlo_t ((hstr1 t hst ht2).1 hb1 htx).le
              · exact hno2 t ht1 ht2 heq
              · exact not_lt_of_gt hhi_t ((hstr2 t ht1 ht2).2 hb2 hxt)
            · have hxt : xs[j] < xs[t]'(lt_trans ht2 j.isLt) := heq2.symm ▸ h2gt
              exact (heq2 ▸ (hstr2 t ht1 ht2).2 hb2 hxt).ne rfl
          | true =>
            have hb2 : e₂.2.2 = false := by
              cases hb2' : e₂.2.2
              · rfl
              · exact (hne (hb1.trans hb2'.symm)).elim
            obtain ⟨hw1, hrest⟩ := hw1T hb1
            obtain ⟨hs2_lt, hy2, hs2F, _, hno2, hskL, hskR, hstr2, hskipB2, _, _⟩ :=
              funnelScan_head_spec xs j e₁.2.1 lo (some e₁.1) hw1 e₂ rest' hrest.symm
            have h1gt : xs[j] < e₁.1 := (hs1T hb1).1
            have h2lt : e₂.1 < xs[j] := (hs2F hb2).1
            have hmin : min e₁.1 e₂.1 = e₂.1 := min_eq_right (lt_trans h2lt h1gt).le
            have hmax : max e₁.1 e₂.1 = e₁.1 := max_eq_left (lt_trans h2lt h1gt).le
            refine ⟨hs2_lt, lt_of_lt_of_le hs1_lt hw.hk_le, hy1, hy2, hne,
              ⟨fun h => Bool.noConfusion (hb1.symm.trans h), fun _ => h1gt⟩,
              ⟨fun _ => h2lt, fun h => Bool.noConfusion (hb2.symm.trans h)⟩, hno2,
              fun t ht1 ht2 ⟨hlo_t, hhi_t⟩ => ?_, fun t ht1 ht2 heq2 => ?_, hskL, hskR⟩
            · rw [hmin] at hlo_t; rw [hmax] at hhi_t
              rcases lt_trichotomy (xs[t]'(lt_trans ht2 j.isLt)) xs[j] with htx | heq | hxt
              · exact not_lt_of_gt hlo_t ((hstr2 t ht1 ht2).1 hb2 htx)
              · exact hno2 t ht1 ht2 heq
              · rcases lt_trichotomy t e₁.2.1 with hts | rfl | hst
                · exact not_le_of_gt hhi_t ((hskipB2 t ht1 hts).2 hxt e₁.1 rfl)
                · exact hhi_t.ne hy1
                · exact not_le_of_gt hhi_t ((hstr1 t hst ht2).2 hb1 hxt).le
            · have htx : xs[t]'(lt_trans ht2 j.isLt) < xs[j] := heq2.symm ▸ h2lt
              exact (heq2 ▸ (hstr2 t ht1 ht2).1 hb2 htx).ne rfl
    | succ i ih =>
      intro k lo hi hw L hL hi1 hne
      cases L with
      | nil => simp at hi1
      | cons e₀ rest =>
        obtain ⟨_, _, _, _, _, _, _, _, _, hwF, hwT⟩ :=
          funnelScan_head_spec xs j k lo hi hw e₀ rest hL
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi1
        simp only [List.getElem_cons_succ] at hne ⊢
        cases hb0 : e₀.2.2 with
        | false =>
          obtain ⟨hw0, hrest⟩ := hwF hb0
          exact ih e₀.2.1 (some e₀.1) hi hw0 rest hrest.symm hi1 hne
        | true =>
          obtain ⟨hw0, hrest⟩ := hwT hb0
          exact ih e₀.2.1 lo (some e₀.1) hw0 rest hrest.symm hi1 hne
  exact fun k lo hi hw i hi1 hne => haux i k lo hi hw _ rfl hi1 hne

/-- Refined alternating-pair rectangle where the upper time `v` is the earliest occurrence of
`y₁` in `(u, s₁]`, guaranteeing no point of `accessPoints xs` lies anywhere in `□(R)` except its
two point-corners. -/
private structure FunnelRectWitness (xs : List α) (j : Fin xs.length)
    (R : Rect α (Fin xs.length)) : Prop where
  hv_lt_j : R.top.2.val < j.val
  hvalid : R.Valid
  hbot_eq : xs[R.bot.2] = R.bot.1
  htop_eq : xs[R.top.2] = R.top.1
  hxj_mid : R.xLo < xs[j] ∧ xs[j] < R.xHi
  hunsat : R.UnsatisfiedIn (accessPoints xs)
  hchimney : ∀ (t : ℕ), R.bot.2.val < t → (ht : t < j.val) →
    ¬ (R.xLo < xs[t]'(lt_trans ht j.isLt) ∧ xs[t]'(lt_trans ht j.isLt) < R.xHi)
  hno_bot_later : ∀ (t : ℕ), R.bot.2.val < t → (ht : t < j.val) →
    xs[t]'(lt_trans ht j.isLt) ≠ R.bot.1
  hskip_left : ∀ (t : ℕ), R.bot.2.val < t → (ht : t < R.top.2.val) →
    xs[t]'(lt_trans ht R.top.2.isLt) < xs[j] →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
      xs[t]'(lt_trans ht R.top.2.isLt) ≤ xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) < xs[j]
  hskip_right : ∀ (t : ℕ), R.bot.2.val < t → (ht : t < R.top.2.val) →
    xs[j] < xs[t]'(lt_trans ht R.top.2.isLt) →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
      xs[j] < xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) ≤ xs[t]'(lt_trans ht R.top.2.isLt)

/-- Build the refined rectangle from any `AltPairSpec`. -/
private theorem exists_funnelRectWitness {xs : List α} {j : Fin xs.length}
    {e₁ e₂ : α × ℕ × Bool} (h : AltPairSpec xs j e₁ e₂) :
    ∃ R : Rect α (Fin xs.length), FunnelRectWitness xs j R ∧
      R.bot = (e₂.1, ⟨e₂.2.1, by have := h.hs₂_lt_s₁; have := h.hs₁_lt_j; omega⟩) := by
  classical
  let cands : Finset (Fin xs.length) := Finset.univ.filter fun t =>
    e₂.2.1 < t.val ∧ t.val ≤ e₁.2.1 ∧ xs[t] = e₁.1
  have hcands_ne : cands.Nonempty :=
    ⟨⟨e₁.2.1, by have := h.hs₁_lt_j; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.hs₂_lt_s₁, le_rfl, h.hy₁⟩⟩
  let v := cands.min' hcands_ne
  have hv_mem := Finset.mem_filter.mp (Finset.min'_mem cands hcands_ne)
  have hv_gt : e₂.2.1 < v.val := hv_mem.2.1
  have hv_le : v.val ≤ e₁.2.1 := hv_mem.2.2.1
  have hv_eq : xs[v] = e₁.1 := hv_mem.2.2.2
  let u : Fin xs.length := ⟨e₂.2.1, by have := h.hs₂_lt_s₁; have := h.hs₁_lt_j; omega⟩
  let R : Rect α (Fin xs.length) := ⟨(e₂.1, u), (e₁.1, v)⟩
  have hx_ne : e₂.1 ≠ e₁.1 := by
    cases hb1 : e₁.2.2
    · have hb2 : e₂.2.2 = true := by
        cases hb2' : e₂.2.2 <;> [exact (h.hside_ne (hb1.trans hb2'.symm)).elim; rfl]
      exact (lt_trans (h.hside₁.1 hb1) (h.hside₂.2 hb2)).ne'
    · have hb2 : e₂.2.2 = false := by
        cases hb2' : e₂.2.2 <;> [rfl; exact (h.hside_ne (hb1.trans hb2'.symm)).elim]
      exact (lt_trans (h.hside₂.1 hb2) (h.hside₁.2 hb1)).ne
  have hxj : R.xLo < xs[j] ∧ xs[j] < R.xHi := by
    simp only [R, Rect.xLo, Rect.xHi]
    cases hb1 : e₁.2.2
    · have hb2 : e₂.2.2 = true := by
        cases hb2' : e₂.2.2 <;> [exact (h.hside_ne (hb1.trans hb2'.symm)).elim; rfl]
      have h1 := h.hside₁.1 hb1; have h2 := h.hside₂.2 hb2
      rw [min_eq_right (lt_trans h1 h2).le, max_eq_left (lt_trans h1 h2).le]
      exact ⟨h1, h2⟩
    · have hb2 : e₂.2.2 = false := by
        cases hb2' : e₂.2.2 <;> [rfl; exact (h.hside_ne (hb1.trans hb2'.symm)).elim]
      have h1 := h.hside₁.2 hb1; have h2 := h.hside₂.1 hb2
      rw [min_eq_left (lt_trans h2 h1).le, max_eq_right (lt_trans h2 h1).le]
      exact ⟨h2, h1⟩
  have hv_min : ∀ (t : ℕ), e₂.2.1 < t → (ht2 : t < v.val) →
      xs[t]'(lt_trans ht2 v.isLt) ≠ e₁.1 := by
    intro t ht1 ht2 heqt
    let tf : Fin xs.length := ⟨t, lt_trans ht2 v.isLt⟩
    have htf : tf ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ht1, le_trans (Nat.le_of_lt ht2) hv_le, heqt⟩
    have hle := Finset.min'_le cands tf htf
    exact not_le_of_gt ht2 hle
  have hunsat : R.UnsatisfiedIn (accessPoints xs) := by
    refine ⟨⟨hx_ne, Fin.lt_def.mpr hv_gt⟩,
      Finset.mem_image.mpr ⟨u, Finset.mem_univ _, by simp [R, u, h.hy₂]⟩,
      Finset.mem_image.mpr ⟨v, Finset.mem_univ _, by simp [R, hv_eq]⟩,
      fun p hp hcp => ?_⟩
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    have ht_lo : u.val ≤ t.val := hcp.2.2.1
    have ht_hi : t.val ≤ v.val := hcp.2.2.2
    rcases eq_or_lt_of_le ht_lo with htu | htu
    · left; have : t = u := Fin.ext htu.symm; subst this; exact Prod.ext h.hy₂ rfl
    rcases eq_or_lt_of_le ht_hi with htv | htv
    · right; have : t = v := Fin.ext htv; subst this; exact Prod.ext hv_eq rfl
    have ht_j : t.val < j.val := lt_of_lt_of_le htv (hv_le.trans h.hs₁_lt_j.le)
    have h1 : R.xLo ≤ xs[t] := hcp.1
    have h2 : xs[t] ≤ R.xHi := hcp.2.1
    rcases eq_or_lt_of_le h1 with hlo_eq | hlo_lt
    · have : xs[t] = e₁.1 ∨ xs[t] = e₂.1 := by
        simp only [R, Rect.xLo, min_def] at hlo_eq
        split_ifs at hlo_eq <;> [exact .inr hlo_eq.symm; exact .inl hlo_eq.symm]
      rcases this with h_e1 | h_e2
      · exact (hv_min t.val htu htv h_e1).elim
      · exact (h.hno_y₂ t.val htu ht_j h_e2).elim
    rcases eq_or_lt_of_le h2 with hhi_eq | hhi_lt
    · have : xs[t] = e₁.1 ∨ xs[t] = e₂.1 := by
        simp only [R, Rect.xHi, max_def] at hhi_eq
        split_ifs at hhi_eq <;> [exact .inl hhi_eq; exact .inr hhi_eq]
      rcases this with h_e1 | h_e2
      · exact (hv_min t.val htu htv h_e1).elim
      · exact (h.hno_y₂ t.val htu ht_j h_e2).elim
    exact (h.hno_mid t.val htu ht_j
      ⟨by rw [min_comm]; exact hlo_lt, by rw [max_comm]; exact hhi_lt⟩).elim
  refine ⟨R, ⟨lt_of_le_of_lt hv_le h.hs₁_lt_j, ⟨hx_ne, Fin.lt_def.mpr hv_gt⟩, h.hy₂, hv_eq,
    hxj, hunsat, fun t ht1 ht2 ⟨h1, h2⟩ => h.hno_mid t ht1 ht2
      ⟨by rw [min_comm]; exact h1, by rw [max_comm]; exact h2⟩,
    h.hno_y₂, fun t ht1 ht2 htx => h.hskip_left t ht1 (lt_of_lt_of_le ht2 hv_le) htx,
    fun t ht1 ht2 hxt => h.hskip_right t ht1 (lt_of_lt_of_le ht2 hv_le) hxt⟩, rfl⟩

/-- Right-corner independence for `FunnelRectWitness`: neither `(A.xHi, A.tHi)` nor
`(A.xHi, A.tLo)` lies in `B.InInterior`. -/
private theorem funnelRectWitness_not_rightCorner_inInterior {xs : List α}
    {jA jB : Fin xs.length} {A B : Rect α (Fin xs.length)}
    (wA : FunnelRectWitness xs jA A) (wB : FunnelRectWitness xs jB B) :
    ¬ B.InInterior (A.xHi, A.tHi) ∧ ¬ B.InInterior (A.xHi, A.tLo) := by
  have hpt_not : ∀ p ∈ accessPoints xs, ¬ B.InInterior p := fun p hp hint => by
    have hc : B.Contains p := ⟨hint.1.le, hint.2.1.le, hint.2.2.1.le, hint.2.2.2.le⟩
    rcases wB.hunsat.2.2.2 p hp hc with rfl | rfl
    · exact hint.2.2.1.ne rfl
    · exact hint.2.2.2.ne rfl
  constructor
  · -- Case A: `(A.xHi, A.tHi) ∈ B.InInterior`.
    intro ⟨hx1, hx2, ht1, ht2⟩
    dsimp only at hx1 hx2 ht1 ht2
    rcases lt_or_gt_of_ne wA.hvalid.1 with hltA | hgtA
    · have heq : (A.xHi, A.tHi) = A.top := Prod.ext (max_eq_right hltA.le) rfl
      exact hpt_not A.top wA.hunsat.2.2.1 (heq ▸ ⟨hx1, hx2, ht1, ht2⟩)
    · have hAbot : A.bot.1 = A.xHi := (max_eq_left hgtA.le).symm
      have hAtop : A.top.1 = A.xLo := (min_eq_right hgtA.le).symm
      have hu1_lt_u2 : A.bot.2.val < B.bot.2.val := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hbu : A.bot.2 = B.bot.2 := Fin.ext heq.symm
          have hxeq : A.bot.1 = B.bot.1 :=
            wA.hbot_eq.symm.trans ((congrArg (fun k : Fin xs.length => xs[k]) hbu).trans wB.hbot_eq)
          rcases le_total B.bot.1 B.top.1 with hB | hB
          · exact not_lt_of_ge (by rw [← hAbot, hxeq]; exact (min_eq_left hB).ge) hx1
          · exact not_lt_of_ge (by rw [← hAbot, hxeq]; exact (max_eq_left hB).le) hx2
        · have : B.InInterior A.bot := ⟨hAbot ▸ hx1, hAbot ▸ hx2, hlt, lt_trans wA.hvalid.2 ht2⟩
          exact hpt_not A.bot wA.hunsat.2.1 this
      have hAlo_le : A.xLo ≤ B.xLo := by
        by_contra hgt; push Not at hgt
        have hv1_j2 : A.top.2.val < jB.val := lt_trans ht2 wB.hv_lt_j
        exact wB.hchimney A.top.2.val ht1 hv1_j2
          ⟨wA.htop_eq.symm ▸ hAtop.symm ▸ hgt,
           wA.htop_eq.symm ▸ hAtop.symm ▸ lt_trans (hAtop ▸ hAbot ▸ hgtA) hx2⟩
      have hAlo_lt : A.xLo < B.xLo := by
        refine lt_of_le_of_ne hAlo_le fun heq => ?_
        have htop_B' : B.Contains A.top :=
          ⟨hAtop ▸ heq.symm ▸ le_rfl, hAtop ▸ heq.symm ▸ (lt_trans hx1 hx2).le, ht1.le, ht2.le⟩
        rcases wB.hunsat.2.2.2 A.top wA.hunsat.2.2.1 htop_B' with h | h
        · exact ht1.ne' (congrArg Prod.snd h)
        · exact ht2.ne (congrArg Prod.snd h)
      by_cases hj12 : jA.val < jB.val
      · rcases lt_or_gt_of_ne wB.hvalid.1 with hltB | hgtB
        · have hBbot : B.bot.1 = B.xLo := (min_eq_left hltB.le).symm
          exact wA.hchimney B.bot.2.val hu1_lt_u2 (lt_trans ht1 wA.hv_lt_j)
            ⟨wB.hbot_eq.symm ▸ hBbot.symm ▸ hAlo_lt, wB.hbot_eq.symm ▸ hBbot.symm ▸ hx1⟩
        · have hBbot : B.bot.1 = B.xHi := (max_eq_left hgtB.le).symm
          have hgt_j1 : xs[jA] < xs[B.bot.2.val]'(B.bot.2.isLt) := by
            rw [show xs[B.bot.2.val]'(B.bot.2.isLt) = B.bot.1 from wB.hbot_eq, hBbot]
            exact lt_trans wA.hxj_mid.2 hx2
          obtain ⟨t', ht'1, ht'2, hxj_t', ht'_le⟩ :=
            wA.hskip_right B.bot.2.val hu1_lt_u2 ht1 hgt_j1
          have ht'_le_Bhi : xs[t']'(lt_trans ht'2 jA.isLt) ≤ B.xHi := by
            simpa only [show xs[B.bot.2.val]'(B.bot.2.isLt) = B.bot.1 from wB.hbot_eq,
              hBbot] using ht'_le
          have ht'_gt_Ahi : A.xHi < xs[t']'(lt_trans ht'2 jA.isLt) := by
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with heq | hlt
            · exact wA.hno_bot_later t' (lt_trans hu1_lt_u2 ht'1) ht'2 (heq.trans hAbot.symm)
            · exact wA.hchimney t' (lt_trans hu1_lt_u2 ht'1) ht'2
                ⟨lt_trans wA.hxj_mid.1 hxj_t', hlt⟩
          rcases eq_or_lt_of_le ht'_le_Bhi with heq | hlt
          · exact wB.hno_bot_later t' ht'1 (lt_trans ht'2 hj12) (heq.trans hBbot.symm)
          · exact wB.hchimney t' ht'1 (lt_trans ht'2 hj12) ⟨lt_trans hx1 ht'_gt_Ahi, hlt⟩
      · push Not at hj12
        rcases lt_or_gt_of_ne wB.hvalid.1 with hltB | hgtB
        · have hBbot : B.bot.1 = B.xLo := (min_eq_left hltB.le).symm
          exact wA.hchimney B.bot.2.val hu1_lt_u2 (lt_trans ht1 wA.hv_lt_j)
            ⟨wB.hbot_eq.symm ▸ hBbot.symm ▸ hAlo_lt, wB.hbot_eq.symm ▸ hBbot.symm ▸ hx1⟩
        · have hBtop : B.top.1 = B.xLo := (min_eq_right hgtB.le).symm
          exact wA.hchimney B.top.2.val (lt_trans hu1_lt_u2 wB.hvalid.2)
            (lt_of_lt_of_le wB.hv_lt_j hj12)
            ⟨wB.htop_eq.symm ▸ hBtop.symm ▸ hAlo_lt, wB.htop_eq.symm ▸ hBtop.symm ▸ hx1⟩
  · -- Case B: `(A.xHi, A.tLo) ∈ B.InInterior`.
    intro ⟨hx1, hx2, ht1, ht2⟩
    dsimp only at hx1 hx2 ht1 ht2
    rcases lt_or_gt_of_ne wA.hvalid.1 with hltA | hgtA
    · have hAbot : A.bot.1 = A.xLo := (min_eq_left hltA.le).symm
      have hAtop : A.top.1 = A.xHi := (max_eq_right hltA.le).symm
      have hv2_lt_v1 : B.top.2.val < A.top.2.val := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have htv : A.top.2 = B.top.2 := Fin.ext heq
          have hxeq : A.top.1 = B.top.1 :=
            wA.htop_eq.symm.trans ((congrArg (fun k : Fin xs.length => xs[k]) htv).trans wB.htop_eq)
          rcases le_total B.bot.1 B.top.1 with hB | hB
          · exact not_lt_of_ge (by rw [← hAtop, hxeq]; exact (max_eq_right hB).le) hx2
          · exact not_lt_of_ge (by rw [← hAtop, hxeq]; exact (min_eq_right hB).ge) hx1
        · have : B.InInterior A.top := ⟨hAtop ▸ hx1, hAtop ▸ hx2, lt_trans ht1 wA.hvalid.2, hlt⟩
          exact hpt_not A.top wA.hunsat.2.2.1 this
      have hAlo_le : A.xLo ≤ B.xLo := by
        by_contra hgt; push Not at hgt
        exact wB.hchimney A.bot.2.val ht1 (lt_trans ht2 wB.hv_lt_j)
          ⟨wA.hbot_eq.symm ▸ hAbot.symm ▸ hgt,
           wA.hbot_eq.symm ▸ hAbot.symm ▸ lt_trans (hAbot ▸ hAtop ▸ hltA) hx2⟩
      have hAlo_lt : A.xLo < B.xLo := by
        refine lt_of_le_of_ne hAlo_le fun heq => ?_
        have hbot_B : B.Contains A.bot :=
          ⟨hAbot ▸ heq.symm ▸ le_rfl, hAbot ▸ heq.symm ▸ (lt_trans hx1 hx2).le, ht1.le, ht2.le⟩
        rcases wB.hunsat.2.2.2 A.bot wA.hunsat.2.1 hbot_B with h | h
        · exact ht1.ne' (congrArg Prod.snd h)
        · exact ht2.ne (congrArg Prod.snd h)
      rcases lt_or_gt_of_ne wB.hvalid.1 with hltB | hgtB
      · have hBbot : B.bot.1 = B.xLo := (min_eq_left hltB.le).symm
        have hlt_j2 : xs[A.bot.2.val]'(A.bot.2.isLt) < xs[jB] := by
          rw [show xs[A.bot.2.val]'(A.bot.2.isLt) = A.bot.1 from wA.hbot_eq, hAbot]
          exact lt_trans hAlo_lt wB.hxj_mid.1
        obtain ⟨t', ht'1, ht'2, hAlo_le_t', ht'_lt_j2⟩ :=
          wB.hskip_left A.bot.2.val ht1 ht2 hlt_j2
        have hAlo_le_t'' : A.xLo ≤ xs[t']'(lt_trans ht'2 jB.isLt) := by
          simpa only [show xs[A.bot.2.val]'(A.bot.2.isLt) = A.bot.1 from wA.hbot_eq,
            hAbot] using hAlo_le_t'
        have ht'_lt_Blo : xs[t']'(lt_trans ht'2 jB.isLt) < B.xLo := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hgt
          · exact wB.hno_bot_later t' (lt_trans ht1 ht'1) ht'2 (heq.symm.trans hBbot.symm)
          · exact wB.hchimney t' (lt_trans ht1 ht'1) ht'2 ⟨hgt, lt_trans ht'_lt_j2 wB.hxj_mid.2⟩
        by_cases hj2_lt : jB.val ≤ A.top.2.val
        · rcases eq_or_lt_of_le hAlo_le_t'' with heq | hlt
          · exact wA.hno_bot_later t' ht'1
              (lt_of_lt_of_le (lt_of_lt_of_le ht'2 hj2_lt) wA.hv_lt_j.le)
              (heq.symm.trans hAbot.symm)
          · exact wA.hchimney t' ht'1
              (lt_of_lt_of_le (lt_of_lt_of_le ht'2 hj2_lt) wA.hv_lt_j.le)
              ⟨hlt, lt_trans ht'_lt_Blo hx1⟩
        · push Not at hj2_lt
          exact wB.hchimney A.top.2.val (lt_trans ht1 wA.hvalid.2) hj2_lt
            ⟨wA.htop_eq.symm ▸ hAtop.symm ▸ hx1, wA.htop_eq.symm ▸ hAtop.symm ▸ hx2⟩
      · have hBtop : B.top.1 = B.xLo := (min_eq_right hgtB.le).symm
        exact wA.hchimney B.top.2.val ht2 (lt_trans hv2_lt_v1 wA.hv_lt_j)
          ⟨wB.htop_eq.symm ▸ hBtop.symm ▸ hAlo_lt, wB.htop_eq.symm ▸ hBtop.symm ▸ hx1⟩
    · have heq : (A.xHi, A.tLo) = A.bot := Prod.ext (max_eq_left hgtA.le) rfl
      exact hpt_not A.bot wA.hunsat.2.1 (heq ▸ ⟨hx1, hx2, ht1, ht2⟩)

/-- Any two `FunnelRectWitness` rectangles are independent: no corner of `R₁` lies in the strict
open interior of `R₂`. -/
private theorem funnelRectWitness_not_corner_inInterior {xs : List α}
    {j₁ j₂ : Fin xs.length} {R₁ R₂ : Rect α (Fin xs.length)}
    (w₁ : FunnelRectWitness xs j₁ R₁) (w₂ : FunnelRectWitness xs j₂ R₂) :
    ¬ R₁.HasCornerInInterior R₂ := by
  have hdual_witness : ∀ {j : Fin xs.length} {R : Rect α (Fin xs.length)},
      FunnelRectWitness xs j R →
      FunnelRectWitness (xs.map OrderDual.toDual) (j.cast (List.length_map _).symm)
        ⟨(OrderDual.toDual R.bot.1, R.bot.2.cast (List.length_map _).symm),
         (OrderDual.toDual R.top.1, R.top.2.cast (List.length_map _).symm)⟩ := by
    intro j R w
    let j' : Fin (xs.map OrderDual.toDual).length := j.cast (List.length_map _).symm
    let R' : Rect αᵒᵈ (Fin (xs.map OrderDual.toDual).length) :=
      ⟨(OrderDual.toDual R.bot.1, R.bot.2.cast (List.length_map _).symm),
       (OrderDual.toDual R.top.1, R.top.2.cast (List.length_map _).symm)⟩
    have hxLo' : R'.xLo = OrderDual.toDual R.xHi := rfl
    have hxHi' : R'.xHi = OrderDual.toDual R.xLo := rfl
    have hunsat' : R'.UnsatisfiedIn (accessPoints (xs.map OrderDual.toDual)) := by
      refine ⟨⟨fun h => w.hvalid.1 (OrderDual.toDual.injective h), w.hvalid.2⟩,
        Finset.mem_image.mpr ⟨R.bot.2.cast _, Finset.mem_univ _,
          Prod.ext (by simpa [R'] using congrArg OrderDual.toDual w.hbot_eq) rfl⟩,
        Finset.mem_image.mpr ⟨R.top.2.cast _, Finset.mem_univ _,
          Prod.ext (by simpa [R'] using congrArg OrderDual.toDual w.htop_eq) rfl⟩,
        fun p hp hcp => ?_⟩
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
      let t₀ : Fin xs.length := t.cast (List.length_map _)
      have hcp₀ : R.Contains (xs[t₀], t₀) := by
        have h1 : OrderDual.toDual R.xHi ≤ OrderDual.toDual xs[t₀] := by
          simpa only [hxLo', R', t₀, Fin.getElem_fin, Fin.val_cast, List.getElem_map] using hcp.1
        have h2 : OrderDual.toDual xs[t₀] ≤ OrderDual.toDual R.xLo := by
          simpa only [hxHi', R', t₀, Fin.getElem_fin, Fin.val_cast, List.getElem_map] using hcp.2.1
        exact ⟨OrderDual.toDual_le_toDual.mp h2, OrderDual.toDual_le_toDual.mp h1,
          hcp.2.2.1, hcp.2.2.2⟩
      rcases w.hunsat.2.2.2 (xs[t₀], t₀) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hcp₀ with
        heq | heq
      · left
        refine Prod.ext ?_ (Fin.ext (by simpa [R', t₀] using congrArg Fin.val (Prod.mk.inj heq).2))
        simpa [R', t₀] using congrArg OrderDual.toDual (Prod.mk.inj heq).1
      · right
        refine Prod.ext ?_ (Fin.ext (by simpa [R', t₀] using congrArg Fin.val (Prod.mk.inj heq).2))
        simpa [R', t₀] using congrArg OrderDual.toDual (Prod.mk.inj heq).1
    refine ⟨w.hv_lt_j, ⟨fun h => w.hvalid.1 (OrderDual.toDual.injective h), w.hvalid.2⟩,
      by simpa [R'] using congrArg OrderDual.toDual w.hbot_eq,
      by simpa [R'] using congrArg OrderDual.toDual w.htop_eq,
      ⟨?_, ?_⟩, hunsat', fun t ht1 ht2 ⟨h1, h2⟩ => ?_, fun t ht1 ht2 heq => ?_,
      fun t ht1 ht2 htx => ?_, fun t ht1 ht2 hxt => ?_⟩
    · change R'.xLo < _
      rw [hxLo']; simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map]
      exact OrderDual.toDual_lt_toDual.mpr w.hxj_mid.2
    · change _ < R'.xHi
      rw [hxHi']; simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map]
      exact OrderDual.toDual_lt_toDual.mpr w.hxj_mid.1
    · change R'.xLo < _ at h1; change _ < R'.xHi at h2
      rw [hxLo'] at h1; rw [hxHi'] at h2; simp only [List.getElem_map] at h1 h2
      exact w.hchimney t ht1 ht2
        ⟨OrderDual.toDual_lt_toDual.mp h2, OrderDual.toDual_lt_toDual.mp h1⟩
    · simp only [List.getElem_map] at heq
      exact w.hno_bot_later t ht1 ht2 (OrderDual.toDual.injective heq)
    · simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map] at htx
      obtain ⟨t', ht'1, ht'2, h1, h2⟩ := w.hskip_right t ht1 ht2 (OrderDual.toDual_lt_toDual.mp htx)
      refine ⟨t', ht'1, ht'2, ?_, ?_⟩
      · simp only [List.getElem_map]; exact OrderDual.toDual_le_toDual.mpr h2
      · simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map]
        exact OrderDual.toDual_lt_toDual.mpr h1
    · simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map] at hxt
      obtain ⟨t', ht'1, ht'2, h1, h2⟩ := w.hskip_left t ht1 ht2 (OrderDual.toDual_lt_toDual.mp hxt)
      refine ⟨t', ht'1, ht'2, ?_, ?_⟩
      · simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map]
        exact OrderDual.toDual_lt_toDual.mpr h2
      · simp only [List.getElem_map]; exact OrderDual.toDual_le_toDual.mpr h1
  obtain ⟨hR_hi, hR_lo⟩ := funnelRectWitness_not_rightCorner_inInterior w₁ w₂
  obtain ⟨hL_hi, hL_lo⟩ :=
    funnelRectWitness_not_rightCorner_inInterior (hdual_witness w₁) (hdual_witness w₂)
  intro hcor
  rcases hcor with h | h | h | h
  · exact hL_lo (by
      change OrderDual.toDual R₂.xHi < OrderDual.toDual R₁.xLo ∧
        OrderDual.toDual R₁.xLo < OrderDual.toDual R₂.xLo ∧ _
      exact ⟨OrderDual.toDual_lt_toDual.mpr h.2.1, OrderDual.toDual_lt_toDual.mpr h.1,
        h.2.2.1, h.2.2.2⟩)
  · exact hL_hi (by
      change OrderDual.toDual R₂.xHi < OrderDual.toDual R₁.xLo ∧
        OrderDual.toDual R₁.xLo < OrderDual.toDual R₂.xLo ∧ _
      exact ⟨OrderDual.toDual_lt_toDual.mpr h.2.1, OrderDual.toDual_lt_toDual.mpr h.1,
        h.2.2.1, h.2.2.2⟩)
  · exact hR_lo h
  · exact hR_hi h

/-- Count of adjacent flips in `bs` equals the cardinality of the `Fin`-filtered index set. -/
private theorem alternations_eq_card_filter (bs : List Bool) :
    alternations bs =
      (Finset.univ.filter fun i : Fin bs.length =>
        ∃ h : i.val + 1 < bs.length, bs[i] ≠ bs[i.val + 1]).card := by
  induction bs with
  | nil => simp [alternations]
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [alternations_singleton]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; rintro ⟨h, _⟩; simp at h
    | cons b tail =>
      rw [alternations_cons_cons, ih, Finset.card_filter, Finset.card_filter]
      change _ = ∑ i : Fin ((b :: tail).length + 1), _
      rw [Fin.sum_univ_succ]
      congr 1
      · by_cases hab : a ≠ b <;> simp [hab]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp

/-- Initial `FunnelWindow` at `k = j` with `lo = none, hi = none`. -/
private theorem funnelWindow_init (xs : List α) (j : Fin xs.length) :
    FunnelWindow xs j j.val none none :=
  ⟨le_rfl, fun _ h1 h2 => by omega, ⟨fun _ _ h1 h2 => by omega, fun _ h => by simp at h⟩,
    ⟨fun _ _ h1 h2 => by omega, fun _ h => by simp at h⟩⟩

private theorem mem_funnelScan_snd_mem (x : α) (lo hi : Option α) (l : List (α × ℕ))
    {e : α × ℕ × Bool} (he : e ∈ funnelScan x lo hi l) :
    (e.1, e.2.1) ∈ l := by
  induction l generalizing lo hi with
  | nil => simp [funnelScan] at he
  | cons hd tl ih =>
    rcases hd with ⟨y, idx⟩
    simp only [funnelScan] at he
    split_ifs at he
    · simp at he
    · rcases List.mem_cons.mp he with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ _ h)
    · exact List.mem_cons_of_mem _ (ih _ _ he)
    · rcases List.mem_cons.mp he with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ _ h)
    · exact List.mem_cons_of_mem _ (ih _ _ he)

private theorem pairwise_funnelScan (x : α) (lo hi : Option α) (l : List (α × ℕ))
    (hl : l.Pairwise fun a b => b.2 < a.2) :
    (funnelScan x lo hi l).Pairwise fun a b => b.2.1 < a.2.1 := by
  induction l generalizing lo hi with
  | nil => simp [funnelScan]
  | cons hd tl ih =>
    rcases hd with ⟨y, idx⟩
    obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hl
    simp only [funnelScan]
    split_ifs
    · exact List.Pairwise.nil
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => hhd (b.1, b.2.1) (mem_funnelScan_snd_mem x _ _ tl hb), ih _ _ htl⟩
    · exact ih _ _ htl
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => hhd (b.1, b.2.1) (mem_funnelScan_snd_mem x _ _ tl hb), ih _ _ htl⟩
    · exact ih _ _ htl

omit [LinearOrder α] in
private theorem mem_take_zipIdx_reverse_lt (xs : List α) {k : ℕ} (hk : k ≤ xs.length)
    {b : α × ℕ} (hb : b ∈ ((xs.take k).zipIdx).reverse) :
    b.2 < k := by
  induction k with
  | zero => simp at hb
  | succ k ih =>
    rw [take_zipIdx_reverse_succ xs (Nat.lt_of_succ_le hk)] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.lt_succ_self k
    · exact Nat.lt_succ_of_lt (ih (Nat.le_of_succ_le hk) hb)

omit [LinearOrder α] in
private theorem pairwise_take_zipIdx_reverse (xs : List α) (k : ℕ) (hk : k ≤ xs.length) :
    (((xs.take k).zipIdx).reverse).Pairwise fun a b => b.2 < a.2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [take_zipIdx_reverse_succ xs (Nat.lt_of_succ_le hk), List.pairwise_cons]
    exact ⟨fun b hb => mem_take_zipIdx_reverse_lt xs (Nat.le_of_succ_le hk) hb,
      ih (Nat.le_of_succ_le hk)⟩

/-- **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]) in sharp extra-touch form:
for any ordered BST `T₀` and any `TouchedExecution` serving `xs` from `T₀`,
`wilberSecond xs ≤ 12 * (e.cost - xs.length)`. -/
theorem wilberSecond_le_twelve_mul_cost_sub {T₀ : BinaryTree α} (hT₀ : Ordered T₀) {xs : List α}
    (e : TouchedExecution T₀ xs) :
    wilberSecond xs ≤ 12 * (e.cost - xs.length) := by
  classical
  let altIdx (j : Fin xs.length) : Finset (Fin (funnelOf xs j).length) :=
    Finset.univ.filter fun i =>
      ∃ h : i.val + 1 < (funnelOf xs j).length,
        ((funnelOf xs j)[i]).2.2 ≠ ((funnelOf xs j)[i.val + 1]).2.2
  have hcard_alt : ∀ j : Fin xs.length, (altIdx j).card = funnelAlter xs j := by
    intro j
    rw [funnelAlter, alternations_eq_card_filter]
    refine Finset.card_bij (fun i _ => ⟨i.val, by simp [i.isLt]⟩) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, h, hne⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h], by simpa using hne⟩
    · intro i₁ _ i₂ _ heq
      have hval := congrArg Fin.val heq
      exact Fin.ext hval
    · intro k hk
      obtain ⟨_, h, hne⟩ := Finset.mem_filter.mp hk
      simp only [List.length_map] at h
      refine ⟨⟨k.val, by simpa using k.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, by simpa using hne⟩, Fin.ext rfl⟩
  let pairs : Finset (Σ j : Fin xs.length, Fin (funnelOf xs j).length) :=
    Finset.univ.sigma altIdx
  have hcard_pairs : pairs.card = wilberSecond xs := by
    rw [Finset.card_sigma, wilberSecond]
    exact Finset.sum_congr rfl fun j _ => hcard_alt j
  have hex_rect : ∀ (p : Σ j : Fin xs.length, Fin (funnelOf xs j).length) (hp : p ∈ pairs),
      ∃ R : Rect α (Fin xs.length), FunnelRectWitness xs p.1 R ∧
      R.bot.2.val = ((funnelOf xs p.1)[p.2.val + 1]'(
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1)).2.1 := by
    intro p hp
    obtain ⟨_, hi⟩ := Finset.mem_sigma.mp hp
    obtain ⟨_, hlt, hne⟩ := Finset.mem_filter.mp hi
    have hspec := funnelScan_adj_altPairSpec xs p.1 p.1.val none none (funnelWindow_init xs p.1)
      p.2.val hlt hne
    obtain ⟨R, hwR, hbot⟩ := exists_funnelRectWitness hspec
    exact ⟨R, hwR, by rw [hbot]; rfl⟩
  choose rectF hwF hbotF using hex_rect
  let I : Finset (Rect α (Fin xs.length)) := pairs.attach.image fun p => rectF p.val p.property
  have hinj : Function.Injective (fun p : { p // p ∈ pairs } => rectF p.val p.property) := by
    rintro ⟨⟨j₁, i₁⟩, hp₁⟩ ⟨⟨j₂, i₂⟩, hp₂⟩ heq
    dsimp only at heq
    have hw₁ := hwF ⟨j₁, i₁⟩ hp₁
    have hw₂ : FunnelRectWitness xs j₂ (rectF ⟨j₁, i₁⟩ hp₁) := heq ▸ hwF ⟨j₂, i₂⟩ hp₂
    have hj_eq : j₁ = j₂ := by
      rcases lt_trichotomy j₁.val j₂.val with hlt | heqj | hgt
      · exact (hw₂.hchimney j₁.val (lt_trans hw₁.hvalid.2 hw₁.hv_lt_j) hlt hw₁.hxj_mid).elim
      · exact Fin.ext heqj
      · exact (hw₁.hchimney j₂.val (lt_trans hw₂.hvalid.2 hw₂.hv_lt_j) hgt hw₂.hxj_mid).elim
    subst hj_eq
    have hpw : (funnelOf xs j₁).Pairwise fun a b => b.2.1 < a.2.1 :=
      pairwise_funnelScan xs[j₁] none none _
        (pairwise_take_zipIdx_reverse xs j₁.val (Nat.le_of_lt j₁.isLt))
    have hbot1 := hbotF ⟨j₁, i₁⟩ hp₁
    have hbot2 := hbotF ⟨j₁, i₂⟩ hp₂
    have heq_idx :
        ((funnelOf xs j₁)[i₁.val + 1]'(
          Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2.1).2.1 =
        ((funnelOf xs j₁)[i₂.val + 1]'(
          Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2.1).2.1 := by
      rw [← hbot1, ← hbot2, heq]
    have hi_eq : i₁ = i₂ := by
      rcases lt_trichotomy i₁.val i₂.val with hlt | heqi | hgt
      · have hlt' := (List.pairwise_iff_getElem.mp hpw) (i₁.val + 1) (i₂.val + 1)
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2.1
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2.1 (by omega)
        exact (hlt'.ne heq_idx.symm).elim
      · exact Fin.ext heqi
      · have hlt' := (List.pairwise_iff_getElem.mp hpw) (i₂.val + 1) (i₁.val + 1)
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2.1
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2.1 (by omega)
        exact (hlt'.ne heq_idx).elim
    subst hi_eq
    rfl
  have hI_card : I.card = wilberSecond xs := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hcard_pairs]
  have hI_indep : IndependentRects (accessPoints xs) I := by
    refine ⟨fun R hR => ?_, fun R₁ hR₁ R₂ hR₂ _ => ?_⟩
    · obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hR
      exact (hwF p hp).hunsat
    · obtain ⟨⟨p₁, hp₁⟩, _, rfl⟩ := Finset.mem_image.mp hR₁
      obtain ⟨⟨p₂, hp₂⟩, _, rfl⟩ := Finset.mem_image.mp hR₂
      exact funnelRectWitness_not_corner_inInterior (hwF p₁ hp₁) (hwF p₂ hp₂)
  have hbound := card_independentRects_le (accessPoints_subset_executionPoints e)
    (arborallySatisfied_executionPoints hT₀ e) hI_indep
  rw [hI_card, Finset.card_sdiff, Finset.inter_eq_left.mpr (accessPoints_subset_executionPoints e),
    card_executionPoints, card_accessPoints] at hbound
  exact hbound

/-- **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]) for any `TouchedExecution`:
`wilberSecond xs ≤ 12 * e.cost`. -/
theorem wilberSecond_le_twelve_mul_cost {T₀ : BinaryTree α} (hT₀ : Ordered T₀) {xs : List α}
    (e : TouchedExecution T₀ xs) :
    wilberSecond xs ≤ 12 * e.cost :=
  (wilberSecond_le_twelve_mul_cost_sub hT₀ e).trans (Nat.mul_le_mul_left 12 (Nat.sub_le _ _))

/-- **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]) for the touched-node cost of any
pointer-and-rotation `BSTExecution`. -/
theorem wilberSecond_le_twelve_mul_touchedCost {T₀ : BinaryTree α} (hT₀ : Ordered T₀)
    {xs : List α} (e : BSTExecution T₀ xs) :
    wilberSecond xs ≤ 12 * e.touchedCost := by
  simpa only [BSTExecution.cost_toTouchedExecution] using
    wilberSecond_le_twelve_mul_cost hT₀ (e.toTouchedExecution hT₀)

/-- **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]) for the atomic
pointer-and-rotation step cost of any `BSTExecution`. -/
theorem wilberSecond_le_twelve_mul_stepCost {T₀ : BinaryTree α} (hT₀ : Ordered T₀)
    {xs : List α} (e : BSTExecution T₀ xs) :
    wilberSecond xs ≤ 12 * e.stepCost :=
  (wilberSecond_le_twelve_mul_touchedCost hT₀ e).trans
    (Nat.mul_le_mul_left 12 e.touchedCost_le_stepCost)

end WilberSecond

end Cslib.DataStructure.SplayTree
