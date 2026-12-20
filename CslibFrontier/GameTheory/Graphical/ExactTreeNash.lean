/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Graphical.TreeNash
import CslibFrontier.Foundations.Analysis.Convex.BoxVertices
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rectangular tables and equilibrium selection for `ExactTreeNash`

This module proves the finite table representation and equilibrium correctness steps for
**`ExactTreeNash`** on binary-action tree graphical games ([Kearns2007], §7.3.2, pp. 167–168,
and Theorem 7.6, p. 168). The construction uses noncomputable operations on real-valued payoffs
and probabilities. An executable realization and the exponential machine running-time claim
remain open under #7789.

## Rectangular representation of `TreeNash` tables

In a binary-action graphical game `M : GraphicalGame ι (fun _ => Bool)` whose interaction graph
`M.graph` is a tree (`hT : M.graph.IsTree`) rooted at `r : ι`, parameterize each player's binary
mixed strategy by `p ∈ [0, 1]` via `boolMixed p : Bool → ℝ` (`boolMixed p false = p`,
`boolMixed p true = 1 - p`, matching [Kearns2007], §7.2, p. 162).

For each non-root vertex `v ≠ r`, the exact downstream table `treePassTable` of [Kearns2007], §7.3
is proved equal to a finite union of nonempty axis-aligned closed rectangles
`[wLo, wHi] × [vLo, vHi] ⊆ [0, 1]²` (`UnitClosedRect`) given by the bottom-up recurrence
`exactTreeNashTable`:

* **Multiaffine box principle (`IsMultiaffine`):** player `v`'s payoff difference
  `binaryPayoffDiff M v q = localDeviationPayoff v false q - localDeviationPayoff v true q` is
  affine in each neighbor's probability separately. On any hypercube box `∏_c [lo c, hi c]`, its
  extrema are attained at the `2 ^ k` corners, and whenever two corners have opposite signs,
  walking along hypercube edges (`edgeWalkZero`) locates an exact zero by single-variable linear
  interpolation.
* **Uniform `≤ 8` branching factor:** for each tuple of upstream rectangles, the `w`-projections of
  `∃ u ∈ B, Δ_v(w, u) ≥ 0` and `∃ u ∈ B, Δ_v(w, u) ≤ 0` are each unions of at most `2` closed
  subintervals of `[0, 1]`, and their intersection has at most `4` subintervals, contributing at
  most `2 + 2 + 4 = 8` axis-aligned rectangles regardless of the number of upstream neighbors.
  Induction on subtree size yields
  `(exactTreeNashTable M hT r v).length ≤ 8 ^ subtreeCard hT r v ≤ 8 ^ Fintype.card ι`.
* **Exact upstream witness selection and rationality:** the noncomputable upstream pass
  (`exactTreeNash`) selects a mixed Nash equilibrium via finite list search and `edgeWalkZero`
  over the reals. When all local payoffs are rational, the rectangle endpoints and the selected
  equilibrium coordinates are rational (`exactTreeNashTable_rational`,
  `exactTreeNashRootTable_rational`, and `exactTreeNash_rational`).

## Main definitions

* `Cslib.GameTheory.UnitClosedInterval`, `Cslib.GameTheory.UnitClosedRect`: nonempty closed
  subintervals of `[0, 1]` and axis-aligned closed rectangles in `[0, 1]²`.
* `Cslib.GameTheory.GraphicalGame.exactTreeNashTable`,
  `Cslib.GameTheory.GraphicalGame.exactTreeNashRootTable`: bottom-up rectangular-union tables of
  `ExactTreeNash` ([Kearns2007], §7.3.2, p. 168).
* `Cslib.GameTheory.GraphicalGame.exactTreeNash`: noncomputable mixed strategy profile selected
  using the two-pass rectangular tables.

## Main results

* `Cslib.GameTheory.GraphicalGame.mem_exactTreeNashTable_iff_treePassTable`,
  `Cslib.GameTheory.GraphicalGame.mem_exactTreeNashRootTable_iff_rootPassTable`: the finite
  rectangular tables exactly coincide with the continuous `TreeNash` tables of [Kearns2007], §7.3.
* `Cslib.GameTheory.GraphicalGame.mem_exactTreeNashTable_iff_exists_subtreeEquilibrium`,
  `Cslib.GameTheory.GraphicalGame.mem_exactTreeNashRootTable_iff_exists_isMixedNash`,
  `Cslib.GameTheory.GraphicalGame.mem_exactTreeNashTable_and_symm_iff_exists_isMixedNash`:
  exact equilibrium characterizations of the finite rectangular tables (root interval union equals
  all root Nash equilibrium probabilities, downstream rectangular union equals all upstream
  subtree-equilibrium edge pairs, and bidirectional edge-table membership equals extension to a
  global mixed Nash equilibrium; steps underlying [Kearns2007], Theorem 7.6, p. 168).
* `Cslib.GameTheory.GraphicalGame.exactTreeNashTable_length_le`,
  `Cslib.GameTheory.GraphicalGame.exactTreeNashRootTable_length_le`: exponential upper bound
  `≤ 8 ^ Fintype.card ι` on the number of rectangles in every table.
* `Cslib.GameTheory.GraphicalGame.exactTreeNash_isMixedNash`: exact Nash soundness of the
  noncomputable equilibrium selection `exactTreeNash` (step underlying [Kearns2007], Theorem 7.6,
  p. 168).
* `Cslib.GameTheory.GraphicalGame.exactTreeNashTable_rational`,
  `Cslib.GameTheory.GraphicalGame.exactTreeNashRootTable_rational`,
  `Cslib.GameTheory.GraphicalGame.exactTreeNash_rational`: every binary tree graphical game with
  rational payoffs has rational rectangle/interval table endpoints and rational coordinates in the
  equilibrium selected by `exactTreeNash`.

## References

* [M. Kearns, *Graphical Games*, Chapter 7, §7.3.2 and Theorem 7.6, p. 168][Kearns2007]
-/

public section

open Finset Function Set

namespace Cslib.GameTheory

/-! ### Closed intervals and axis-aligned rectangles in `[0, 1]` -/

/-- A nonempty closed subinterval `[lo, hi] ⊆ [0, 1]` ([Kearns2007], §7.3.2, p. 168). -/
structure UnitClosedInterval where
  /-- Lower endpoint in `[0, 1]`. -/
  lo : ℝ
  /-- Upper endpoint in `[0, 1]`. -/
  hi : ℝ
  /-- The lower endpoint is nonnegative. -/
  lo_nonneg : 0 ≤ lo
  /-- The interval is nonempty (`lo ≤ hi`). -/
  lo_le_hi : lo ≤ hi
  /-- The upper endpoint is at most `1`. -/
  hi_le_one : hi ≤ 1

namespace UnitClosedInterval

/-- Membership in a closed subinterval `[lo, hi]`. -/
@[expose, scoped grind =] def mem (I : UnitClosedInterval) (x : ℝ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

scoped grind_pattern UnitClosedInterval.lo_nonneg => self.lo
scoped grind_pattern UnitClosedInterval.hi_le_one => self.hi
scoped grind_pattern UnitClosedInterval.lo_le_hi => self.lo, self.hi

theorem mem_lo (I : UnitClosedInterval) : I.mem I.lo := ⟨le_rfl, I.lo_le_hi⟩

theorem mem_hi (I : UnitClosedInterval) : I.mem I.hi := ⟨I.lo_le_hi, le_rfl⟩

theorem mem_nonneg {I : UnitClosedInterval} {x : ℝ} (hx : I.mem x) : 0 ≤ x :=
  I.lo_nonneg.trans hx.1

theorem mem_le_one {I : UnitClosedInterval} {x : ℝ} (hx : I.mem x) : x ≤ 1 :=
  hx.2.trans I.hi_le_one

/-- The full unit interval `[0, 1]`. -/
@[expose] def full : UnitClosedInterval :=
  ⟨0, 1, le_rfl, zero_le_one, le_rfl⟩

scoped grind_pattern mem_nonneg => I.mem x
scoped grind_pattern mem_le_one => I.mem x

@[simp, scoped grind =] theorem mem_full {x : ℝ} : full.mem x ↔ 0 ≤ x ∧ x ≤ 1 := Iff.rfl

/-- A singleton closed interval `[p, p]` for `p ∈ [0, 1]`. -/
@[expose] def singleton (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : UnitClosedInterval :=
  ⟨p, p, hp0, le_rfl, hp1⟩

@[simp, scoped grind =] theorem mem_singleton {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} {x : ℝ} :
    (singleton p hp0 hp1).mem x ↔ x = p := by
  grind [singleton]

/-- Closed intersection of two unit intervals, or `none` if disjoint. -/
noncomputable def inter (I J : UnitClosedInterval) : Option UnitClosedInterval :=
  open Classical in
  if h : max I.lo J.lo ≤ min I.hi J.hi then
    some ⟨max I.lo J.lo, min I.hi J.hi, le_max_of_le_left I.lo_nonneg, h,
      min_le_of_left_le I.hi_le_one⟩
  else
    none

theorem mem_inter_iff {I J : UnitClosedInterval} {x : ℝ} :
    (∃ K ∈ I.inter J, K.mem x) ↔ I.mem x ∧ J.mem x := by
  classical
  unfold inter
  split_ifs with h
  · simp only [Option.mem_def, Option.some.injEq, exists_eq_left', mem, max_le_iff, le_min_iff]
    grind only
  · simp only [Option.mem_def, reduceCtorEq, false_and, exists_false, false_iff]
    rintro ⟨hI, hJ⟩
    exact h ((max_le hI.1 hJ.1).trans (le_min hI.2 hJ.2))

/-- Intersection of a finite list of `UnitClosedInterval`s, starting from `[0, 1]`. -/
private noncomputable def interList : List UnitClosedInterval → Option UnitClosedInterval
  | [] => some full
  | I :: rest => (interList rest).bind fun J => I.inter J

private theorem mem_interList_iff {L : List UnitClosedInterval} {x : ℝ} :
    (∃ K ∈ interList L, K.mem x) ↔ (0 ≤ x ∧ x ≤ 1) ∧ ∀ I ∈ L, I.mem x := by
  induction L with
  | nil => simp [interList]
  | cons I rest ih =>
    have hbind : (∃ K ∈ interList (I :: rest), K.mem x) ↔
        ∃ J ∈ interList rest, ∃ K ∈ I.inter J, K.mem x := by
      simp only [interList, Option.mem_bind_iff]
      grind only
    simp only [hbind, mem_inter_iff, List.mem_cons, forall_eq_or_imp]
    grind only

/-- Pairwise intersection of two finite unions of `UnitClosedInterval`s. -/
private noncomputable def interUnions (L₁ L₂ : List UnitClosedInterval) : List UnitClosedInterval :=
  L₁.flatMap fun I => L₂.filterMap fun J => I.inter J

private theorem mem_interUnions_iff {L₁ L₂ : List UnitClosedInterval} {x : ℝ} :
    (∃ K ∈ interUnions L₁ L₂, K.mem x) ↔
      (∃ I ∈ L₁, I.mem x) ∧ (∃ J ∈ L₂, J.mem x) := by
  have hre : (∃ K ∈ interUnions L₁ L₂, K.mem x) ↔
      ∃ I ∈ L₁, ∃ J ∈ L₂, ∃ K ∈ I.inter J, K.mem x := by
    simp only [interUnions, List.mem_flatMap, List.mem_filterMap, Option.mem_def]
    grind only
  simp only [hre, mem_inter_iff]
  grind only

end UnitClosedInterval

/-- A nonempty axis-aligned closed rectangle `[wLo, wHi] × [vLo, vHi] ⊆ [0, 1]²`
([Kearns2007], §7.3.2, p. 168). -/
structure UnitClosedRect where
  /-- Interval for the downstream neighbor's probability `w ∈ [0, 1]`. -/
  wInt : UnitClosedInterval
  /-- Interval for the vertex's probability `v ∈ [0, 1]`. -/
  vInt : UnitClosedInterval

namespace UnitClosedRect

/-- Membership of `(w, v)` in an axis-aligned rectangle. -/
@[expose] def mem (R : UnitClosedRect) (w v : ℝ) : Prop :=
  R.wInt.mem w ∧ R.vInt.mem v

end UnitClosedRect

open scoped UnitClosedInterval

private theorem mem_ite_nil {α : Type*} (p : Prop) [Decidable p] (L : List α) (x : α) :
    x ∈ (if p then L else []) ↔ p ∧ x ∈ L := by
  split_ifs with hp <;> simp [hp]

private theorem mem_dite_nil {α : Type*} (p : Prop) [Decidable p] (L : p → List α) (x : α) :
    x ∈ (if hp : p then L hp else []) ↔ ∃ hp : p, x ∈ L hp := by
  split_ifs with hp <;> simp [hp]

private theorem exists_mem_ite_singleton {α : Type*} (q : Prop) [Decidable q] (a : α)
    (P : α → Prop) : (∃ x ∈ (if q then [a] else []), P x) ↔ q ∧ P a := by
  split_ifs with hq <;> simp [hq]

private theorem mem_three_cases_iff {α : Type*} {I : UnitClosedInterval} {p : ℝ}
    {B Q₁ Q₂ Q₃ : α → Prop} :
    (((I.mem 1 ∧ ∃ u, B u ∧ Q₁ u) ∧ p = 1 ∨ (I.mem 0 ∧ ∃ u, B u ∧ Q₂ u) ∧ p = 0) ∨
      (∃ u, B u ∧ Q₃ u) ∧ I.mem p) ↔
      I.mem p ∧ ∃ u, B u ∧ ((p = 1 ∧ Q₁ u) ∨ (p = 0 ∧ Q₂ u) ∨ Q₃ u) := by
  constructor
  · rintro ((⟨⟨hI, u, hu, h1⟩, rfl⟩ | ⟨⟨hI, u, hu, h2⟩, rfl⟩) | ⟨⟨u, hu, h3⟩, hI⟩)
    · exact ⟨hI, u, hu, Or.inl ⟨rfl, h1⟩⟩
    · exact ⟨hI, u, hu, Or.inr (Or.inl ⟨rfl, h2⟩)⟩
    · exact ⟨hI, u, hu, Or.inr (Or.inr h3)⟩
  · rintro ⟨hI, u, hu, (⟨rfl, h1⟩ | ⟨rfl, h2⟩ | h3)⟩
    · exact Or.inl (Or.inl ⟨⟨hI, u, hu, h1⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨⟨hI, u, hu, h2⟩, rfl⟩)
    · exact Or.inr ⟨⟨u, hu, h3⟩, hI⟩

/-! ### Multiaffine functions on hypercube boxes and edge-walk zero extraction -/

private theorem _root_.IsMultiaffine.sub {α : Type*} [DecidableEq α] {g₁ g₂ : (α → ℝ) → ℝ}
    (h₁ : IsMultiaffine g₁) (h₂ : IsMultiaffine g₂) :
    IsMultiaffine (fun q => g₁ q - g₂ q) := fun q i t => by
  simp only [h₁ q i t, h₂ q i t]
  ring

private theorem _root_.IsMultiaffine.sum {α β : Type*} [DecidableEq α] (s : Finset β)
    (f : β → (α → ℝ) → ℝ) (hf : ∀ b ∈ s, IsMultiaffine (f b)) :
    IsMultiaffine (fun q => ∑ b ∈ s, f b q) := fun q i t => by
  simp only [Finset.sum_congr rfl fun b hb => hf b hb q i t, Finset.sum_add_distrib,
    ← Finset.mul_sum]

private theorem _root_.IsMultiaffine.mul_const {α : Type*} [DecidableEq α] {g : (α → ℝ) → ℝ}
    (hg : IsMultiaffine g) (c : ℝ) : IsMultiaffine (fun q => g q * c) := fun q i t => by
  simp only [hg q i t]
  ring

private theorem isMultiaffine_prod_boolMixed {α : Type*} [Fintype α] [DecidableEq α]
    (u : α → Bool) :
    IsMultiaffine (fun q : α → ℝ => ∏ j : α, boolMixed (q j) (u j)) := fun q i t => by
  have hsplit (r : ℝ) :
      ∏ j : α, boolMixed (update q i r j) (u j) =
        boolMixed r (u i) * ∏ j ∈ Finset.univ.erase i, boolMixed (q j) (u j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => by
      rw [update_of_ne (Finset.ne_of_mem_erase hj)])
  simp only [hsplit t, hsplit 0, hsplit 1]
  cases u i <;> simp only [boolMixed_false, boolMixed_true] <;> ring

private theorem _root_.IsMultiaffine.exists_nonneg_iff_corner
    {α : Type*} [Finite α] [DecidableEq α]
    {g : (α → ℝ) → ℝ} (hg : IsMultiaffine g) {lo hi : α → ℝ} (hle : ∀ i, lo i ≤ hi i) :
    (∃ u : α → ℝ, (∀ i, lo i ≤ u i ∧ u i ≤ hi i) ∧ 0 ≤ g u) ↔
      ∃ e : α → Bool, 0 ≤ g (boxCorner lo hi e) :=
  ⟨fun ⟨_, hu, hgu⟩ =>
    let ⟨e, he⟩ := hg.exists_corner_ge hu
    ⟨e, hgu.trans he⟩,
   fun ⟨e, he⟩ => ⟨boxCorner lo hi e, boxCorner_mem hle e, he⟩⟩

private theorem _root_.IsMultiaffine.exists_nonpos_iff_corner
    {α : Type*} [Finite α] [DecidableEq α]
    {g : (α → ℝ) → ℝ} (hg : IsMultiaffine g) {lo hi : α → ℝ} (hle : ∀ i, lo i ≤ hi i) :
    (∃ u : α → ℝ, (∀ i, lo i ≤ u i ∧ u i ≤ hi i) ∧ g u ≤ 0) ↔
      ∃ e : α → Bool, g (boxCorner lo hi e) ≤ 0 := by
  simpa only [Left.nonneg_neg_iff] using hg.neg.exists_nonneg_iff_corner hle

/-- Constructive hypercube edge-walk zero finder: given a list of coordinates `coords` along which
`cur` and `target` may differ, with `g cur ≤ 0` and `0 ≤ g target`, walks one coordinate at a time
to the first sign-crossing edge and solves the resulting linear equation exactly. -/
private noncomputable def edgeWalkZeroAux {α : Type*} [DecidableEq α] (g : (α → ℝ) → ℝ) :
    List α → (α → ℝ) → (α → ℝ) → (α → ℝ)
  | [], cur, _ => cur
  | i :: rest, cur, target =>
    open Classical in
    let nxt := update cur i (target i)
    if 0 ≤ g nxt then
      if g nxt = g cur then cur
      else
        let t := -g cur / (g nxt - g cur)
        update cur i ((1 - t) * cur i + t * target i)
    else
      edgeWalkZeroAux g rest nxt target

private theorem edgeWalkZeroAux_spec {α : Type*} [DecidableEq α] {g : (α → ℝ) → ℝ}
    (hg : IsMultiaffine g) {lo hi : α → ℝ} (coords : List α) {cur target : α → ℝ}
    (hcur_box : ∀ j, lo j ≤ cur j ∧ cur j ≤ hi j)
    (htgt_box : ∀ j, lo j ≤ target j ∧ target j ≤ hi j)
    (hagree : ∀ j, j ∉ coords → cur j = target j)
    (hcur_le : g cur ≤ 0) (htgt_ge : 0 ≤ g target) :
    (∀ j, lo j ≤ edgeWalkZeroAux g coords cur target j ∧
      edgeWalkZeroAux g coords cur target j ≤ hi j) ∧
      g (edgeWalkZeroAux g coords cur target) = 0 := by
  induction coords generalizing cur with
  | nil =>
    have heq : cur = target := funext fun j => hagree j List.not_mem_nil
    exact ⟨hcur_box, le_antisymm hcur_le (heq ▸ htgt_ge)⟩
  | cons i rest ih =>
    classical
    set nxt := update cur i (target i)
    simp only [edgeWalkZeroAux]
    split_ifs with hnxt heq
    · exact ⟨hcur_box, by linarith⟩
    · have hden : 0 < g nxt - g cur := by grind
      let t : ℝ := -g cur / (g nxt - g cur)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      refine ⟨fun j => ?_, ?_⟩
      · simp only [update_apply]
        split_ifs with hji
        · subst hji
          exact ⟨by nlinarith [(hcur_box j).1, (htgt_box j).1],
            by nlinarith [(hcur_box j).2, (htgt_box j).2]⟩
        · exact hcur_box j
      · rw [show g (update cur i ((1 - t) * cur i + t * target i)) =
            (1 - t) * g cur + t * g nxt from by
              simpa only [update_eq_self] using hg.update_convex cur i (cur i) (target i) t]
        dsimp only [t]
        field_simp [hden.ne']
        ring
    · refine ih (fun j => ?_) (fun j hj => ?_) (le_of_not_ge hnxt)
      · simp only [update_apply]
        split_ifs <;> grind
      · simp only [update_apply]
        split_ifs <;> grind

/-- Constructive exact zero of a multiaffine function on a box given opposite-sign corners. -/
private noncomputable def edgeWalkZero {α : Type*} [Fintype α] [DecidableEq α] (g : (α → ℝ) → ℝ)
    (lo hi : α → ℝ) (e₁ e₂ : α → Bool) : α → ℝ :=
  edgeWalkZeroAux g Finset.univ.toList (boxCorner lo hi e₁) (boxCorner lo hi e₂)

private theorem edgeWalkZero_spec {α : Type*} [Fintype α] [DecidableEq α] {g : (α → ℝ) → ℝ}
    (hg : IsMultiaffine g) {lo hi : α → ℝ} (hle : ∀ i, lo i ≤ hi i) {e₁ e₂ : α → Bool}
    (h₁ : g (boxCorner lo hi e₁) ≤ 0) (h₂ : 0 ≤ g (boxCorner lo hi e₂)) :
    (∀ j, lo j ≤ edgeWalkZero g lo hi e₁ e₂ j ∧ edgeWalkZero g lo hi e₁ e₂ j ≤ hi j) ∧
      g (edgeWalkZero g lo hi e₁ e₂) = 0 :=
  edgeWalkZeroAux_spec hg Finset.univ.toList (boxCorner_mem hle e₁) (boxCorner_mem hle e₂)
    (fun j hj => absurd (Finset.mem_toList.mpr (Finset.mem_univ j)) hj) h₁ h₂

private theorem _root_.IsMultiaffine.exists_eq_zero_iff_corners
    {α : Type*} [Finite α] [DecidableEq α]
    {g : (α → ℝ) → ℝ} (hg : IsMultiaffine g) {lo hi : α → ℝ} (hle : ∀ i, lo i ≤ hi i) :
    (∃ u : α → ℝ, (∀ i, lo i ≤ u i ∧ u i ≤ hi i) ∧ g u = 0) ↔
      (∃ e₁ : α → Bool, g (boxCorner lo hi e₁) ≤ 0) ∧
        (∃ e₂ : α → Bool, 0 ≤ g (boxCorner lo hi e₂)) := by
  let _ : Fintype α := Fintype.ofFinite α
  exact ⟨fun ⟨u, hu, hgu⟩ =>
    ⟨(hg.exists_nonpos_iff_corner hle).mp ⟨u, hu, hgu.le⟩,
     (hg.exists_nonneg_iff_corner hle).mp ⟨u, hu, hgu.ge⟩⟩,
   fun ⟨⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩ =>
    ⟨edgeWalkZero g lo hi e₁ e₂, edgeWalkZero_spec hg hle h₁ h₂⟩⟩

/-! ### Finite unions of affine half-lines on `[0, 1]` (at most 2 intervals) -/

private noncomputable def affineRightEnd (a b : ℝ) : ℝ :=
  open Classical in if 0 ≤ b then 1 else a / (a - b)

private theorem affineRightEnd_mem_Icc {a b : ℝ} (ha : 0 ≤ a) :
    0 ≤ affineRightEnd a b ∧ affineRightEnd a b ≤ 1 := by
  unfold affineRightEnd
  split_ifs with hb
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨div_nonneg ha (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private theorem le_affineRightEnd_iff {a b x : ℝ} (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ affineRightEnd a b ↔ 0 ≤ (1 - x) * a + x * b := by
  unfold affineRightEnd
  split_ifs with hb
  · exact ⟨fun _ => by nlinarith, fun _ => hx1⟩
  · rw [le_div_iff₀ (by linarith)]
    constructor <;> intro h <;> nlinarith

/-- Given values `a e = h e 0` and `b e = h e 1` of affine functions `h e w = (1 - w) * a e +
w * b e` indexed by a finite type `E`, returns a list of **at most 2** nonempty closed subintervals
of `[0, 1]` whose union equals `{w ∈ [0, 1] | ∃ e : E, 0 ≤ (1 - w) * a e + w * b e}`. -/
private noncomputable def affineUnionNonneg {E : Type*} [Fintype E] (a b : E → ℝ) :
    List UnitClosedInterval :=
  open Classical in
  let L : Finset E := Finset.univ.filter fun e => 0 ≤ a e
  let R : Finset E := Finset.univ.filter fun e => 0 ≤ b e
  (if hL : L.Nonempty then
    [⟨0, L.sup' hL fun e => affineRightEnd (a e) (b e), le_rfl,
      let ⟨_, he₀⟩ := hL
      (affineRightEnd_mem_Icc (Finset.mem_filter.mp he₀).2).1.trans
        (Finset.le_sup' (fun e => affineRightEnd (a e) (b e)) he₀),
      Finset.sup'_le hL _ fun _ he => (affineRightEnd_mem_Icc (Finset.mem_filter.mp he).2).2⟩]
  else []) ++
  (if hR : R.Nonempty then
    [⟨R.inf' hR fun e => 1 - affineRightEnd (b e) (a e), 1,
      Finset.le_inf' hR _ fun _ he =>
        sub_nonneg.mpr (affineRightEnd_mem_Icc (Finset.mem_filter.mp he).2).2,
      let ⟨_, he₀⟩ := hR
      (Finset.inf'_le (fun e => 1 - affineRightEnd (b e) (a e)) he₀).trans
        (sub_le_self _ (affineRightEnd_mem_Icc (Finset.mem_filter.mp he₀).2).1),
      le_rfl⟩]
  else [])

private theorem affineUnionNonneg_length_le {E : Type*} [Fintype E] (a b : E → ℝ) :
    (affineUnionNonneg a b).length ≤ 2 := by
  classical
  simp only [affineUnionNonneg]
  split_ifs <;> simp

local grind_pattern affineUnionNonneg_length_le => (affineUnionNonneg a b).length

private theorem mem_affineUnionNonneg_iff {E : Type*} [Fintype E] (a b : E → ℝ) {w : ℝ} :
    (∃ I ∈ affineUnionNonneg a b, I.mem w) ↔
      (0 ≤ w ∧ w ≤ 1) ∧ ∃ e : E, 0 ≤ (1 - w) * a e + w * b e := by
  open Classical in
  have hleft {e : E} (hb : 0 ≤ b e) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
      1 - affineRightEnd (b e) (a e) ≤ x ↔ 0 ≤ (1 - x) * a e + x * b e := by
    rw [sub_le_comm, le_affineRightEnd_iff hb (by linarith) (by linarith)]
    constructor <;> intro h <;> linarith
  simp only [affineUnionNonneg, List.mem_append, mem_dite_nil, List.mem_singleton,
    or_and_right, exists_or]
  constructor
  · rintro (⟨I, ⟨hL, rfl⟩, hIw⟩ | ⟨I, ⟨hR, rfl⟩, hIw⟩)
    · have hw01 : 0 ≤ w ∧ w ≤ 1 := by grind
      obtain ⟨e, heL, hmax⟩ := Finset.exists_mem_eq_sup' hL (fun e => affineRightEnd (a e) (b e))
      exact ⟨hw01, e,
        (le_affineRightEnd_iff (Finset.mem_filter.mp heL).2 hw01.1 hw01.2).mp (hIw.2.trans hmax.le)⟩
    · have hw01 : 0 ≤ w ∧ w ≤ 1 := by grind
      obtain ⟨e, heR, hmin⟩ := Finset.exists_mem_eq_inf' hR fun e => 1 - affineRightEnd (b e) (a e)
      exact ⟨hw01, e, (hleft (Finset.mem_filter.mp heR).2 hw01.1 hw01.2).mp (hmin.ge.trans hIw.1)⟩
  · rintro ⟨⟨hw0, hw1⟩, e, he⟩
    by_cases ha : 0 ≤ a e
    · have heL : e ∈ Finset.univ.filter fun e => 0 ≤ a e :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, ha⟩
      exact Or.inl ⟨_, ⟨⟨e, heL⟩, rfl⟩, hw0,
        ((le_affineRightEnd_iff ha hw0 hw1).mpr he).trans
          (Finset.le_sup' (fun e => affineRightEnd (a e) (b e)) heL)⟩
    · have hb : 0 ≤ b e := by
        by_contra hnb
        have h1 := mul_le_mul_of_nonneg_left (le_max_left (a e) (b e)) (sub_nonneg.mpr hw1)
        have h2 := mul_le_mul_of_nonneg_left (le_max_right (a e) (b e)) hw0
        linarith [max_lt (lt_of_not_ge ha) (lt_of_not_ge hnb)]
      have heR : e ∈ Finset.univ.filter fun e => 0 ≤ b e :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, hb⟩
      exact Or.inr ⟨_, ⟨⟨e, heR⟩, rfl⟩,
        (Finset.inf'_le (fun e => 1 - affineRightEnd (b e) (a e)) heR).trans
          ((hleft hb hw0 hw1).mpr he), hw1⟩

/-- Analogous `≤ 2`-interval union for `{w ∈ [0, 1] | ∃ e : E, (1 - w) * a e + w * b e ≤ 0}`. -/
private noncomputable def affineUnionNonpos {E : Type*} [Fintype E] (a b : E → ℝ) :
    List UnitClosedInterval :=
  affineUnionNonneg (fun e => -a e) (fun e => -b e)

private theorem affineUnionNonpos_length_le {E : Type*} [Fintype E] (a b : E → ℝ) :
    (affineUnionNonpos a b).length ≤ 2 :=
  affineUnionNonneg_length_le _ _

local grind_pattern affineUnionNonpos_length_le => (affineUnionNonpos a b).length

private theorem mem_affineUnionNonpos_iff {E : Type*} [Fintype E] (a b : E → ℝ) {w : ℝ} :
    (∃ I ∈ affineUnionNonpos a b, I.mem w) ↔
      (0 ≤ w ∧ w ≤ 1) ∧ ∃ e : E, (1 - w) * a e + w * b e ≤ 0 := by
  refine (mem_affineUnionNonneg_iff (fun e => -a e) (fun e => -b e)).trans
    (and_congr_right fun _ => exists_congr fun e => ?_)
  constructor <;> intro h' <;> linarith

/-! ### Finite Cartesian product of lists over a `Fintype` -/

/-- Cartesian product of `k` lists `L : Fin k → List β`. -/
private def finPiList {β : Type*} : ∀ {k : ℕ}, (Fin k → List β) → List (Fin k → β)
  | 0, _ => [Fin.elim0]
  | _ + 1, L =>
    (L 0).flatMap fun x => (finPiList (fun i => L i.succ)).map fun f => Fin.cons x f

private theorem mem_finPiList_iff {β : Type*} :
    ∀ {k : ℕ} (L : Fin k → List β) (f : Fin k → β),
      f ∈ finPiList L ↔ ∀ i : Fin k, f i ∈ L i
  | 0, _, _ => by
    simp only [finPiList, List.mem_singleton]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | _ + 1, L, f => by
    simp only [finPiList, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, g, hg, rfl⟩ i
      exact Fin.cases hx (fun j => (mem_finPiList_iff _ _).mp hg j) i
    · intro hf
      exact ⟨f 0, hf 0, fun j => f j.succ, (mem_finPiList_iff _ _).mpr fun j => hf j.succ,
        funext fun i => Fin.cases rfl (fun _ => rfl) i⟩

private theorem finPiList_length {β : Type*} :
    ∀ {k : ℕ} (L : Fin k → List β), (finPiList L).length = ∏ i : Fin k, (L i).length
  | 0, _ => by simp [finPiList]
  | _ + 1, L => by
    simp only [finPiList, Fin.prod_univ_succ, List.length_flatMap, List.length_map,
      finPiList_length, List.map_const', List.sum_replicate, smul_eq_mul]

/-- Cartesian product of lists indexed by an arbitrary `Fintype α`. -/
private noncomputable def fintypePiList {α β : Type*} [Fintype α] (L : α → List β) :
    List (α → β) :=
  let e := Fintype.equivFin α
  (finPiList (fun i => L (e.symm i))).map fun f a => f (e a)

private theorem mem_fintypePiList_iff {α β : Type*} [Fintype α] (L : α → List β) (f : α → β) :
    f ∈ fintypePiList L ↔ ∀ a : α, f a ∈ L a := by
  simp only [fintypePiList, List.mem_map, mem_finPiList_iff]
  refine ⟨fun ⟨g, hg, hgf⟩ a => hgf ▸ by simpa using hg (Fintype.equivFin α a),
    fun hf => ⟨fun i => f ((Fintype.equivFin α).symm i), fun i => hf _, funext fun a => by simp⟩⟩

private theorem fintypePiList_length {α β : Type*} [Fintype α] (L : α → List β) :
    (fintypePiList L).length = ∏ a : α, (L a).length := by
  simp only [fintypePiList, List.length_map, finPiList_length]
  exact Fintype.prod_equiv (Fintype.equivFin α).symm _ _ fun _ => rfl

private theorem UnitClosedInterval.interUnions_length_le (L₁ L₂ : List UnitClosedInterval) :
    (interUnions L₁ L₂).length ≤ L₁.length * L₂.length := by
  rw [interUnions, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ L₂.length fun _ h => ?_).trans_eq ?_
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact List.length_filterMap_le _ _
  · rw [List.length_map, smul_eq_mul]

local grind_pattern UnitClosedInterval.interUnions_length_le =>
  (UnitClosedInterval.interUnions L₁ L₂).length

/-! ### Binary graphical-game payoff difference and exact rectangular `TreeNash` -/

namespace GraphicalGame

section ExactTreeNash

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Payoff advantage `M_v(false, q) - M_v(true, q)` of pure action `false` over `true` for player
`v` in a binary graphical game when neighbors play `boolMixed (q j)`. -/
private noncomputable def binaryPayoffDiff (M : GraphicalGame ι (fun _ => Bool)) (v : ι)
    (q : M.graph.neighborSet v → ℝ) : ℝ :=
  M.localDeviationPayoff v false (fun j => boolMixed (q j)) -
    M.localDeviationPayoff v true (fun j => boolMixed (q j))

private theorem isBestResponse_boolMixed_iff (M : GraphicalGame ι (fun _ => Bool)) (v : ι)
    {pv : ℝ} (hp0 : 0 ≤ pv) (hp1 : pv ≤ 1) (q : M.graph.neighborSet v → ℝ) :
    M.IsBestResponse v (boolMixed pv) (fun j => boolMixed (q j)) ↔
      (pv = 1 ∧ 0 ≤ M.binaryPayoffDiff v q) ∨
        (pv = 0 ∧ M.binaryPayoffDiff v q ≤ 0) ∨
        M.binaryPayoffDiff v q = 0 := by
  simp only [IsBestResponse, IsApproxBestResponse, add_zero, isMixedStrategy_boolMixed_iff,
    hp0, hp1, and_self, true_and, Bool.forall_bool, Fintype.sum_bool, boolMixed_true,
    boolMixed_false, binaryPayoffDiff]
  constructor
  · rintro ⟨ht_le, hf_le⟩
    rcases lt_trichotomy (M.localDeviationPayoff v false (fun j => boolMixed (q j)))
        (M.localDeviationPayoff v true (fun j => boolMixed (q j))) with hlt | heq | hgt
    · exact Or.inr (Or.inl ⟨by nlinarith, by linarith⟩)
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inl ⟨by nlinarith, by linarith⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | h) <;> constructor <;> nlinarith

private theorem isMultiaffine_binaryPayoffDiff (M : GraphicalGame ι (fun _ => Bool)) (v : ι) :
    IsMultiaffine (M.binaryPayoffDiff v) := by
  classical
  have hdev (a : Bool) :
      IsMultiaffine (fun q : M.graph.neighborSet v → ℝ =>
        M.localDeviationPayoff v a (fun j => boolMixed (q j))) := by
    simp_rw [M.localDeviationPayoff_def]
    exact IsMultiaffine.sum Finset.univ _ fun u _ =>
      (isMultiaffine_prod_boolMixed u).mul_const _
  exact (hdev false).sub (hdev true)

/-- Scalar neighbor-profile assembly at a non-root vertex `v ≠ r` from downstream scalar `w` and
upstream scalars `u`. -/
private noncomputable def assembleScalarNeighbors {G : SimpleGraph ι} (hT : G.IsTree) (r : ι)
    {v : ι} (_hv : v ≠ r) (w : ℝ) (u : UpstreamNeighbors hT r v → ℝ) : G.neighborSet v → ℝ :=
  fun j =>
    if hj : j.val = hT.parent r v then w
    else u ⟨j.val, ((hT.adj_iff_parent r).mp j.property).resolve_left fun h => hj h.2.symm⟩

omit [Fintype ι] in
private theorem boolMixed_assembleScalarNeighbors {G : SimpleGraph ι} (hT : G.IsTree) (r : ι)
    {v : ι} (hv : v ≠ r) (w : ℝ) (u : UpstreamNeighbors hT r v → ℝ) :
    (fun j : G.neighborSet v => boolMixed (assembleScalarNeighbors hT r hv w u j)) =
      assembleNeighbors (S := fun _ => Bool) hT r hv (boolMixed w) (fun c => boolMixed (u c)) := by
  let p : ι → Bool → ℝ := fun k =>
    if k = hT.parent r v then boolMixed w
    else if hcu : k ≠ r ∧ hT.parent r k = v then boolMixed (u ⟨k, hcu⟩)
    else boolMixed 0
  have hp : p (hT.parent r v) = boolMixed w ∧
      (fun c : UpstreamNeighbors hT r v => p c.val) = fun c => boolMixed (u c) :=
    ⟨by simp [p], funext fun c => by
      simp [p, ((upstream_neighbor_iff hT r hv).mpr c.property).2, c.property]⟩
  rw [← hp.1, ← hp.2, assembleNeighbors_restrict]
  funext ⟨j, hj⟩
  by_cases hjp : j = hT.parent r v
  · simp [p, hjp, assembleScalarNeighbors]
  · have hcu := ((hT.adj_iff_parent r).mp hj).resolve_left fun h => hjp h.2.symm
    simp [p, hjp, hcu, assembleScalarNeighbors]

private theorem isMultiaffine_binaryPayoffDiff_upstream (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r) (w : ℝ) :
    IsMultiaffine (fun u : UpstreamNeighbors hT r v → ℝ =>
      M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv w u)) := fun u c t => by
  have hcp : c.val ≠ hT.parent r v := ((upstream_neighbor_iff hT r hv).mpr c.property).2
  have hupd (x : ℝ) :
      assembleScalarNeighbors hT r hv w (update u c x) =
        update (assembleScalarNeighbors hT r hv w u) ⟨c.val, c.adj.symm⟩ x := by
    funext ⟨j, hj⟩
    simp only [assembleScalarNeighbors, update_apply]
    split_ifs <;> grind
  simp only [hupd t, hupd 0, hupd 1]
  exact isMultiaffine_binaryPayoffDiff M v _ _ t

private theorem binaryPayoffDiff_affine_w (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r) (u : UpstreamNeighbors hT r v → ℝ) (w : ℝ) :
    M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv w u) =
      (1 - w) * M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv 0 u) +
        w * M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv 1 u) := by
  have hupd (x : ℝ) :
      assembleScalarNeighbors hT r hv x u =
        update (assembleScalarNeighbors hT r hv 0 u) ⟨hT.parent r v, hT.adj_parent r hv⟩ x := by
    funext ⟨j, hj⟩
    simp only [assembleScalarNeighbors, update_apply]
    split_ifs <;> grind
  have h0 := isMultiaffine_binaryPayoffDiff M v (assembleScalarNeighbors hT r hv 0 u)
    ⟨hT.parent r v, hT.adj_parent r hv⟩ w
  rwa [← hupd w, ← hupd 0, ← hupd 1] at h0

/-- Scalar neighbor-profile assembly at the root `r` from upstream scalars `u`. -/
private def assembleRootScalarNeighbors {G : SimpleGraph ι} (hT : G.IsTree) (r : ι)
    (u : UpstreamNeighbors hT r r → ℝ) : G.neighborSet r → ℝ :=
  fun j => u ⟨j.val, ((hT.adj_iff_parent r).mp j.property).resolve_left fun h => h.1 rfl⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem boolMixed_assembleRootScalarNeighbors {G : SimpleGraph ι} (hT : G.IsTree) (r : ι)
    (u : UpstreamNeighbors hT r r → ℝ) :
    (fun j : G.neighborSet r => boolMixed (assembleRootScalarNeighbors hT r u j)) =
      assembleRootNeighbors (S := fun _ => Bool) hT r (fun c => boolMixed (u c)) := by
  classical
  let p : ι → Bool → ℝ := fun k =>
    if hcu : k ≠ r ∧ hT.parent r k = r then boolMixed (u ⟨k, hcu⟩) else boolMixed 0
  have hp : (fun c : UpstreamNeighbors hT r r => p c.val) = fun c => boolMixed (u c) :=
    funext fun c => by simp [p, c.property]
  rw [← hp, assembleRootNeighbors_restrict]
  funext ⟨j, hj⟩
  have hcu := ((hT.adj_iff_parent r).mp hj).resolve_left fun h => h.1 rfl
  simp [p, hcu, assembleRootScalarNeighbors]

private theorem isMultiaffine_binaryPayoffDiff_root (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) :
    IsMultiaffine (fun u : UpstreamNeighbors hT r r → ℝ =>
      M.binaryPayoffDiff r (assembleRootScalarNeighbors hT r u)) := fun u c t => by
  have hupd (x : ℝ) :
      assembleRootScalarNeighbors hT r (update u c x) =
        update (assembleRootScalarNeighbors hT r u) ⟨c.val, c.adj.symm⟩ x := by
    funext ⟨j, hj⟩
    simp only [assembleRootScalarNeighbors, update_apply]
    split_ifs <;> grind
  simp only [hupd t, hupd 0, hupd 1]
  exact isMultiaffine_binaryPayoffDiff M r _ _ t

/-- Local rectangle step at a non-root vertex `v ≠ r` for a single tuple `τ` of upstream rectangles:
intersects the upstream `w`-intervals into `I_v` and produces at most `8` axis-aligned closed
rectangles covering all `(w, v)` with `v ∈ I_v` for which `v` is a best response to `(w, u)` for
some `u` in the upstream box `∏ c, (τ c).vInt`. -/
private noncomputable def stepRectsForTuple (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r)
    (τ : UpstreamNeighbors hT r v → UnitClosedRect) : List UnitClosedRect :=
  open Classical in
  match UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
  | none => []
  | some Iv =>
    let a (e : UpstreamNeighbors hT r v → Bool) :=
      M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv 0
        (boxCorner (fun c => (τ c).vInt.lo) (fun c => (τ c).vInt.hi) e))
    let b (e : UpstreamNeighbors hT r v → Bool) :=
      M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv 1
        (boxCorner (fun c => (τ c).vInt.lo) (fun c => (τ c).vInt.hi) e))
    let wGe := affineUnionNonneg a b
    let wLe := affineUnionNonpos a b
    (if Iv.mem 1 then
        wGe.map fun W => ⟨W, UnitClosedInterval.singleton 1 zero_le_one le_rfl⟩ else []) ++
      (if Iv.mem 0 then
        wLe.map fun W => ⟨W, UnitClosedInterval.singleton 0 le_rfl zero_le_one⟩ else []) ++
      (UnitClosedInterval.interUnions wLe wGe).map fun W => ⟨W, Iv⟩

private theorem stepRectsForTuple_length_le (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r)
    (τ : UpstreamNeighbors hT r v → UnitClosedRect) :
    (stepRectsForTuple M hT r hv τ).length ≤ 8 := by
  classical
  have hmul {x y : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) : x * y ≤ 4 := Nat.mul_le_mul hx hy
  unfold stepRectsForTuple
  cases UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
  | none => simp
  | some _ =>
    simp only [List.length_append]
    split_ifs <;> simp only [List.length_map, List.length_nil] <;> grind

/-- Membership characterization for intersecting upstream `w`-intervals across a `Fintype`. -/
private theorem mem_interList_wInt_iff {α : Type*} [Fintype α] (τ : α → UnitClosedRect) (x : ℝ) :
    (∃ I ∈ UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt), I.mem x) ↔
      (0 ≤ x ∧ x ≤ 1) ∧ ∀ c, (τ c).wInt.mem x := by
  rw [UnitClosedInterval.mem_interList_iff]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]

private theorem mem_stepRectsForTuple_iff (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r)
    (τ : UpstreamNeighbors hT r v → UnitClosedRect) {w pv : ℝ} :
    (∃ R ∈ stepRectsForTuple M hT r hv τ, R.mem w pv) ↔
      (0 ≤ w ∧ w ≤ 1) ∧ (0 ≤ pv ∧ pv ≤ 1) ∧
        (∀ c, (τ c).wInt.mem pv) ∧
        ∃ u : UpstreamNeighbors hT r v → ℝ,
          (∀ c, (τ c).vInt.mem (u c)) ∧
          M.IsBestResponse v (boolMixed pv)
            (assembleNeighbors (S := fun _ => Bool) hT r hv (boolMixed w)
              (fun c => boolMixed (u c))) := by
  classical
  have hinter_iff := mem_interList_wInt_iff τ pv
  have hle : ∀ c, (τ c).vInt.lo ≤ (τ c).vInt.hi := fun c => (τ c).vInt.lo_le_hi
  let Δ (x : ℝ) (u : UpstreamNeighbors hT r v → ℝ) :=
    M.binaryPayoffDiff v (assembleScalarNeighbors hT r hv x u)
  let a (e : UpstreamNeighbors hT r v → Bool) :=
    Δ 0 (boxCorner (fun c => (τ c).vInt.lo) (fun c => (τ c).vInt.hi) e)
  let b (e : UpstreamNeighbors hT r v → Bool) :=
    Δ 1 (boxCorner (fun c => (τ c).vInt.lo) (fun c => (τ c).vInt.hi) e)
  have haff (e) : (1 - w) * a e + w * b e =
      Δ w (boxCorner (fun c => (τ c).vInt.lo) (fun c => (τ c).vInt.hi) e) :=
    (binaryPayoffDiff_affine_w M hT r hv _ w).symm
  have hma : IsMultiaffine (Δ w) := isMultiaffine_binaryPayoffDiff_upstream M hT r hv w
  unfold stepRectsForTuple
  cases hIv : UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
  | none =>
    simp only [List.not_mem_nil, false_and, exists_false, false_iff]
    rintro ⟨-, hpv, hall, -⟩
    exact absurd (hinter_iff.mpr ⟨hpv, hall⟩) (by simp [hIv])
  | some Iv =>
    have hIv_iff : Iv.mem pv ↔ (0 ≤ pv ∧ pv ≤ 1) ∧ ∀ c, (τ c).wInt.mem pv := by
      simpa [hIv] using hinter_iff
    have hge_iff : (∃ W ∈ affineUnionNonneg a b, W.mem w) ↔
        (0 ≤ w ∧ w ≤ 1) ∧ ∃ u, (∀ c, (τ c).vInt.mem (u c)) ∧ 0 ≤ Δ w u := by
      simpa only [haff, ← hma.exists_nonneg_iff_corner hle, UnitClosedInterval.mem] using
        mem_affineUnionNonneg_iff a b (w := w)
    have hle_iff : (∃ W ∈ affineUnionNonpos a b, W.mem w) ↔
        (0 ≤ w ∧ w ≤ 1) ∧ ∃ u, (∀ c, (τ c).vInt.mem (u c)) ∧ Δ w u ≤ 0 := by
      simpa only [haff, ← hma.exists_nonpos_iff_corner hle, UnitClosedInterval.mem] using
        mem_affineUnionNonpos_iff a b (w := w)
    have heq_iff :
        (∃ W ∈ UnitClosedInterval.interUnions (affineUnionNonpos a b) (affineUnionNonneg a b),
          W.mem w) ↔
          (0 ≤ w ∧ w ≤ 1) ∧ ∃ u, (∀ c, (τ c).vInt.mem (u c)) ∧ Δ w u = 0 := by
      rw [UnitClosedInterval.mem_interUnions_iff, mem_affineUnionNonpos_iff,
        mem_affineUnionNonneg_iff]
      simp_rw [haff]
      have hzero := hma.exists_eq_zero_iff_corners hle
      exact ⟨fun ⟨⟨hw, h1⟩, ⟨_, h2⟩⟩ => ⟨hw, hzero.mpr ⟨h1, h2⟩⟩,
        fun ⟨hw, h0⟩ => let ⟨h1, h2⟩ := hzero.mp h0; ⟨⟨hw, h1⟩, ⟨hw, h2⟩⟩⟩
    conv_lhs =>
      simp only [List.mem_append, or_and_right, exists_or, mem_ite_nil, and_assoc,
        exists_and_left, List.mem_map, exists_exists_and_eq_and, UnitClosedRect.mem,
        UnitClosedInterval.mem_singleton]
      simp only [← and_assoc, exists_and_right]
      rw [hge_iff, hle_iff, heq_iff]
    by_cases hw01 : 0 ≤ w ∧ w ≤ 1
    · simp only [hw01, true_and]
      rw [mem_three_cases_iff, hIv_iff, and_assoc]
      by_cases hp01 : 0 ≤ pv ∧ pv ≤ 1
      · simp only [hp01, true_and, ← boolMixed_assembleScalarNeighbors,
          isBestResponse_boolMixed_iff M v hp01.1 hp01.2, Δ]
      · simp only [hp01, false_and]
    · simp only [hw01, false_and, and_false, or_self]

/-- **Downstream rectangular table of `ExactTreeNash`** ([Kearns2007], §7.3.2, pp. 167–168):
a recursively defined list of axis-aligned closed rectangles in `[0, 1]²` representing the
exact `TreeNash` table `T(w, v)` passed from non-root vertex `v ≠ r` to `hT.parent r v`. -/
noncomputable def exactTreeNashTable (M : GraphicalGame ι (fun _ => Bool)) (hT : M.graph.IsTree)
    (r v : ι) : List UnitClosedRect :=
  if hv : v = r then
    []
  else
    let tuples := fintypePiList fun c : UpstreamNeighbors hT r v => exactTreeNashTable M hT r c.val
    tuples.flatMap fun τ => stepRectsForTuple M hT r hv τ
termination_by Fintype.card ι - (hT.pathTo r v).length
decreasing_by
  exact c.card_sub_length_pathTo_lt

/-- At the root vertex `r`, the downstream table `exactTreeNashTable M hT r r` is empty. -/
@[simp]
theorem exactTreeNashTable_self (M : GraphicalGame ι (fun _ => Bool)) (hT : M.graph.IsTree)
    (r : ι) : exactTreeNashTable M hT r r = [] := by
  rw [exactTreeNashTable, dite_eq_left rfl]

private theorem exists_upstreamTuple_of_treePassTable {M : GraphicalGame ι (fun _ => Bool)}
    {hT : M.graph.IsTree} {r v : ι} {pv : ℝ} {uMix : UpstreamNeighbors hT r v → Bool → ℝ}
    (hchild : ∀ c : UpstreamNeighbors hT r v,
      M.treePassTable hT r (fun _ => {x | IsMixedStrategy x}) 0 c.val (boolMixed pv) (uMix c))
    (hih : ∀ c : UpstreamNeighbors hT r v,
      (∃ R ∈ exactTreeNashTable M hT r c.val, R.mem pv (uMix c false)) ↔
        M.treePassTable hT r (fun _ => {x | IsMixedStrategy x}) 0 c.val
          (boolMixed pv) (boolMixed (uMix c false))) :
    (uMix = fun c => boolMixed (uMix c false)) ∧
      ∃ τ : UpstreamNeighbors hT r v → UnitClosedRect,
        (∀ c, τ c ∈ exactTreeNashTable M hT r c.val) ∧
        (∀ c, (τ c).wInt.mem pv ∧ (τ c).vInt.mem (uMix c false)) := by
  have hu_eq : ∀ c, uMix c = boolMixed (uMix c false) := fun c =>
    eq_boolMixed_of_isMixedStrategy
      (((treePassTable_iff_exists_witness c.property.1).mp (hchild c)).choose_spec.2.1)
  have hu_ex : ∀ c : UpstreamNeighbors hT r v,
      ∃ Rc ∈ exactTreeNashTable M hT r c.val, Rc.mem pv (uMix c false) := fun c =>
    (hih c).mpr (by simpa only [← hu_eq c] using hchild c)
  classical
  choose τ hτ hτ_mem using hu_ex
  exact ⟨funext hu_eq, τ, hτ, hτ_mem⟩

/-- **Exactness of `exactTreeNashTable`** ([Kearns2007], §7.3.2, p. 168): the finite union of
rectangles in `exactTreeNashTable M hT r v` coincides with the continuous `TreeNash` downstream
table `treePassTable` for exact mixed Nash equilibria. -/
theorem mem_exactTreeNashTable_iff_treePassTable (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r) (w pv : ℝ) :
    (∃ R ∈ exactTreeNashTable M hT r v, R.mem w pv) ↔
      M.treePassTable hT r (fun _ => {x | IsMixedStrategy x}) 0 v (boolMixed w) (boolMixed pv) := by
  induction v using (_root_.measure fun z => Fintype.card ι - (hT.pathTo r z).length).wf.induction
      generalizing w pv with
  | h v ih =>
    rw [exactTreeNashTable, treePassTable_iff_exists_witness hv]
    simp only [hv, ↓reduceDIte, List.mem_flatMap, mem_fintypePiList_iff, IsTreePassWitness,
      Set.mem_ofPred_eq, isMixedStrategy_boolMixed_iff, eq_rec_constant]
    constructor
    · rintro ⟨R, ⟨τ, hτ, hR⟩, hRmem⟩
      obtain ⟨hw01, hp01, hall, u, hu, hbr⟩ :=
        (mem_stepRectsForTuple_iff M hT r hv τ).mp ⟨R, hR, hRmem⟩
      exact ⟨fun c => boolMixed (u c), hw01, hp01, fun c =>
        (ih c.val c.card_sub_length_pathTo_lt c.property.1 pv (u c)).mp ⟨τ c, hτ c, hall c, hu c⟩,
        hbr⟩
    · rintro ⟨uMix, hw01, hp01, hchild, hbr⟩
      obtain ⟨hu_eq, τ, hτ, hτ_mem⟩ := exists_upstreamTuple_of_treePassTable hchild fun c =>
        ih c.val c.card_sub_length_pathTo_lt c.property.1 pv (uMix c false)
      obtain ⟨R, hR, hRmem⟩ := (mem_stepRectsForTuple_iff M hT r hv τ).mpr
        ⟨hw01, hp01, fun c => (hτ_mem c).1, fun c => uMix c false, fun c => (hτ_mem c).2,
          hu_eq ▸ hbr⟩
      exact ⟨R, ⟨τ, hτ, hR⟩, hRmem⟩

/-- Step underlying [Kearns2007], §7.3.2 and Theorem 7.6 (p. 168) (noncomputable table semantics,
not the executable theorem; #7789): for `v ≠ r`, a pair `(w, pv)` belongs to the finite
rectangular union `exactTreeNashTable M hT r v` if and only if `w ∈ [0, 1]` and
`(boolMixed w, boolMixed pv)` extends to an exact equilibrium on the upstream subtree
`hT.treeSide v (hT.parent r v)`. -/
theorem mem_exactTreeNashTable_iff_exists_subtreeEquilibrium (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r) (w pv : ℝ) :
    (∃ R ∈ exactTreeNashTable M hT r v, R.mem w pv) ↔
      (0 ≤ w ∧ w ≤ 1) ∧
        ∃ q : ι → Bool → ℝ,
          q (hT.parent r v) = boolMixed w ∧
          q v = boolMixed pv ∧
          ∀ z ∈ hT.treeSide v (hT.parent r v), M.IsBestResponse z (q z) (fun j => q j.val) := by
  rw [mem_exactTreeNashTable_iff_treePassTable M hT r hv,
    treePassTable_iff_exists_subtreeEquilibrium hv]
  simp only [Set.mem_ofPred_eq, isMixedStrategy_boolMixed_iff]
  exact and_congr_right fun _ => exists_congr fun q =>
    and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun ⟨_, hbr⟩ => hbr, fun hbr => ⟨fun z hz => (hbr z hz).1, hbr⟩⟩

/-- Step underlying [Kearns2007], §7.3.2 and Theorem 7.6 (p. 168) (noncomputable table semantics,
not the executable theorem; #7789): on any edge `hadj : M.graph.Adj v w` of the tree, `(pw, pv)`
belongs to `exactTreeNashTable M hT w v` and `(pv, pw)` belongs to `exactTreeNashTable M hT v w`
if and only if `(boolMixed pw, boolMixed pv)` extends to a global mixed Nash equilibrium of
`M.toCostGame`. -/
theorem mem_exactTreeNashTable_and_symm_iff_exists_isMixedNash (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) {v w : ι} (hadj : M.graph.Adj v w) (pw pv : ℝ) :
    (∃ R₁ ∈ exactTreeNashTable M hT w v, R₁.mem pw pv) ∧
      (∃ R₂ ∈ exactTreeNashTable M hT v w, R₂.mem pv pw) ↔
      ∃ p : ι → Bool → ℝ, M.toCostGame.IsMixedNash p ∧
        p w = boolMixed pw ∧ p v = boolMixed pv := by
  rw [mem_exactTreeNashTable_iff_exists_subtreeEquilibrium M hT w hadj.ne,
    mem_exactTreeNashTable_iff_exists_subtreeEquilibrium M hT v hadj.ne',
    hT.parent_eq_of_adj hadj, hT.parent_eq_of_adj hadj.symm]
  constructor
  · rintro ⟨⟨_, qv, hqv_w, hqv_v, hqv_br⟩, ⟨_, qw, hqw_v, hqw_w, hqw_br⟩⟩
    obtain ⟨p, hpw, hpv, _, hp_approx⟩ :=
      exists_isApproxNash_of_subtreeEquilibria (allowed := fun _ => Set.univ) hadj
        hqv_w hqv_v (fun _ _ => Set.mem_univ _) hqv_br
        hqw_v hqw_w (fun _ _ => Set.mem_univ _) hqw_br
    exact ⟨p, M.isApproxNash_zero_iff.mp hp_approx, hpw, hpv⟩
  · rintro ⟨p, hp, hpw, hpv⟩
    have hloc := M.isMixedNash_toCostGame_iff_local.mp hp
    exact ⟨⟨isMixedStrategy_boolMixed_iff.mp (hpw ▸ hp.1 w), p, hpw, hpv, fun z _ => hloc z⟩,
      ⟨isMixedStrategy_boolMixed_iff.mp (hpv ▸ hp.1 v), p, hpv, hpw, fun z _ => hloc z⟩⟩

/-- Number of vertices in the upstream subtree `UP_G(v) = hT.treeSide v (hT.parent r v)` for
`v ≠ r`. -/
@[expose] noncomputable def subtreeCard {G : SimpleGraph ι} (hT : G.IsTree) (r v : ι) : ℕ :=
  open Classical in
  (Finset.univ.filter fun z : ι => z ∈ hT.treeSide v (hT.parent r v)).card

omit [DecidableEq ι] in
/-- Distinct upstream neighbors of any vertex `v` in a rooted tree have pairwise disjoint
upstream subtrees `treeSide c.val (hT.parent r c.val)`. -/
private theorem pairwiseDisjoint_upstream_treeSide {G : SimpleGraph ι} (hT : G.IsTree) (r v : ι)
    [Fintype (UpstreamNeighbors hT r v)]
    [∀ c : UpstreamNeighbors hT r v, DecidablePred (· ∈ hT.treeSide c.val (hT.parent r c.val))] :
    Set.PairwiseDisjoint ((Finset.univ : Finset (UpstreamNeighbors hT r v)) :
      Set (UpstreamNeighbors hT r v)) fun c =>
      Finset.univ.filter fun z : ι => z ∈ hT.treeSide c.val (hT.parent r c.val) := by
  intro c₁ _ c₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro z hz₁ hz₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, UpstreamNeighbors.parent_eq] at hz₁ hz₂
  exact hne (upstream_unique_of_mem_treeSide hz₁ hz₂)

private theorem subtreeCard_eq_one_add_sum {G : SimpleGraph ι} (hT : G.IsTree) (r : ι)
    {v : ι} (hv : v ≠ r) :
    subtreeCard hT r v = 1 + ∑ c : UpstreamNeighbors hT r v, subtreeCard hT r c.val := by
  classical
  unfold subtreeCard
  have hdecomp :
      (Finset.univ.filter fun z : ι => z ∈ hT.treeSide v (hT.parent r v)) =
        insert v (Finset.univ.biUnion fun c : UpstreamNeighbors hT r v =>
          Finset.univ.filter fun z : ι => z ∈ hT.treeSide c.val (hT.parent r c.val)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion, mem_treeSide_parent_iff hT hv, UpstreamNeighbors.parent_eq]
  have hv_notMem : v ∉ Finset.univ.biUnion fun c : UpstreamNeighbors hT r v =>
      Finset.univ.filter fun z : ι => z ∈ hT.treeSide c.val (hT.parent r c.val) := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
      UpstreamNeighbors.parent_eq, not_exists]
    exact fun c hc => hT.not_mem_treeSide_other c.adj hc
  rw [hdecomp, Finset.card_insert_of_notMem hv_notMem,
    Finset.card_biUnion (pairwiseDisjoint_upstream_treeSide hT r v), add_comm]

/-- **Exponential rectangle-count bound for `ExactTreeNash`** ([Kearns2007], §7.3.2, p. 168):
the downstream rectangular table at `v ≠ r` contains at most `8 ^ subtreeCard hT r v` rectangles
(and hence at most `8 ^ Fintype.card ι` rectangles). -/
theorem exactTreeNashTable_length_le_subtree (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {v : ι} (hv : v ≠ r) :
    (exactTreeNashTable M hT r v).length ≤ 8 ^ subtreeCard hT r v := by
  induction v using (_root_.measure fun z => Fintype.card ι - (hT.pathTo r z).length).wf.induction
      with
  | h v ih =>
    rw [exactTreeNashTable]
    simp only [hv, ↓reduceDIte]
    calc _ ≤ 8 * ∏ c : UpstreamNeighbors hT r v, (exactTreeNashTable M hT r c.val).length := by
            rw [← fintypePiList_length, List.length_flatMap]
            refine (List.sum_le_length_nsmul _ 8 fun _ h => ?_).trans_eq ?_
            · obtain ⟨τ, _, rfl⟩ := List.mem_map.mp h
              exact stepRectsForTuple_length_le M hT r hv τ
            · rw [List.length_map, smul_eq_mul, Nat.mul_comm]
      _ ≤ 8 * ∏ c : UpstreamNeighbors hT r v, 8 ^ subtreeCard hT r c.val :=
            Nat.mul_le_mul_left 8 (Finset.prod_le_prod fun c _ =>
              ih c.val c.card_sub_length_pathTo_lt c.property.1)
      _ = 8 ^ subtreeCard hT r v := by
            rw [Finset.prod_pow_eq_pow_sum, ← pow_succ', Nat.add_comm _ 1,
              ← subtreeCard_eq_one_add_sum hT r hv]

/-- Global exponential bound `(exactTreeNashTable M hT r v).length ≤ 8 ^ Fintype.card ι`. -/
theorem exactTreeNashTable_length_le (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r v : ι) :
    (exactTreeNashTable M hT r v).length ≤ 8 ^ Fintype.card ι := by
  rcases eq_or_ne v r with rfl | hv
  · simp
  · refine (exactTreeNashTable_length_le_subtree M hT r hv).trans
      (Nat.pow_le_pow_right (by norm_num) ?_)
    classical
    simpa [subtreeCard] using Finset.card_filter_le (Finset.univ : Finset ι) _

/-! ### Root interval table of `ExactTreeNash` -/

/-- Root-interval step at the root `r` for a single tuple `τ` of upstream rectangles:
produces at most `3` closed subintervals of `[0, 1]` (`{1}`, `{0}`, and `I_r`). -/
private noncomputable def rootIntervalsForTuple (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι)
    (τ : UpstreamNeighbors hT r r → UnitClosedRect) : List UnitClosedInterval :=
  open Classical in
  match UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
  | none => []
  | some Ir =>
    let val (e : UpstreamNeighbors hT r r → Bool) : ℝ :=
      M.binaryPayoffDiff r (assembleRootScalarNeighbors hT r
        (boxCorner (fun c => (τ c).vInt.lo) (fun c => (τ c).vInt.hi) e))
    let hasGe : Prop := ∃ e, 0 ≤ val e
    let hasLe : Prop := ∃ e, val e ≤ 0
    (if Ir.mem 1 ∧ hasGe then [UnitClosedInterval.singleton 1 zero_le_one le_rfl] else []) ++
      (if Ir.mem 0 ∧ hasLe then [UnitClosedInterval.singleton 0 le_rfl zero_le_one] else []) ++
      (if hasLe ∧ hasGe then [Ir] else [])

private theorem rootIntervalsForTuple_length_le (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι)
    (τ : UpstreamNeighbors hT r r → UnitClosedRect) :
    (rootIntervalsForTuple M hT r τ).length ≤ 3 := by
  classical
  unfold rootIntervalsForTuple
  cases UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
  | none => simp
  | some _ =>
    simp only [List.length_append]
    split_ifs <;> simp

private theorem mem_rootIntervalsForTuple_iff (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι)
    (τ : UpstreamNeighbors hT r r → UnitClosedRect) {pr : ℝ} :
    (∃ I ∈ rootIntervalsForTuple M hT r τ, I.mem pr) ↔
      (0 ≤ pr ∧ pr ≤ 1) ∧
        (∀ c, (τ c).wInt.mem pr) ∧
        ∃ u : UpstreamNeighbors hT r r → ℝ,
          (∀ c, (τ c).vInt.mem (u c)) ∧
          M.IsBestResponse r (boolMixed pr)
            (assembleRootNeighbors (S := fun _ => Bool) hT r (fun c => boolMixed (u c))) := by
  classical
  have hinter_iff := mem_interList_wInt_iff τ pr
  have hle : ∀ c, (τ c).vInt.lo ≤ (τ c).vInt.hi := fun c => (τ c).vInt.lo_le_hi
  have hma := isMultiaffine_binaryPayoffDiff_root M hT r
  unfold rootIntervalsForTuple
  cases hIr : UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
  | none =>
    simp only [List.not_mem_nil, false_and, exists_false, false_iff]
    rintro ⟨hpr, hall, -⟩
    exact absurd (hinter_iff.mpr ⟨hpr, hall⟩) (by simp [hIr])
  | some Ir =>
    have hIr_mem_iff : Ir.mem pr ↔ (0 ≤ pr ∧ pr ≤ 1) ∧ ∀ c, (τ c).wInt.mem pr := by
      simpa [hIr] using hinter_iff
    conv_lhs =>
      simp only [List.mem_append, or_and_right, exists_or, exists_mem_ite_singleton,
        UnitClosedInterval.mem_singleton]
      rw [← hma.exists_eq_zero_iff_corners hle, ← hma.exists_nonneg_iff_corner hle,
        ← hma.exists_nonpos_iff_corner hle, mem_three_cases_iff, hIr_mem_iff, and_assoc]
    by_cases hpr01 : 0 ≤ pr ∧ pr ≤ 1
    · simp only [hpr01, true_and, ← boolMixed_assembleRootScalarNeighbors,
        isBestResponse_boolMixed_iff M r hpr01.1 hpr01.2, UnitClosedInterval.mem]
    · simp only [hpr01, false_and]

/-- **Root interval table of `ExactTreeNash`** ([Kearns2007], §7.3.2, p. 168):
a finite list of closed subintervals of `[0, 1]` whose union equals the set of all exact
mixed Nash equilibrium probabilities for the root `r`. -/
noncomputable def exactTreeNashRootTable (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) : List UnitClosedInterval :=
  let tuples := fintypePiList fun c : UpstreamNeighbors hT r r => exactTreeNashTable M hT r c.val
  tuples.flatMap fun τ => rootIntervalsForTuple M hT r τ

/-- **Exactness of `exactTreeNashRootTable`** ([Kearns2007], §7.3.2, p. 168): the finite union of
closed intervals in `exactTreeNashRootTable M hT r` coincides with `rootPassTable`. -/
theorem mem_exactTreeNashRootTable_iff_rootPassTable (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) (pr : ℝ) :
    (∃ I ∈ exactTreeNashRootTable M hT r, I.mem pr) ↔
      M.rootPassTable hT r (fun _ => {x | IsMixedStrategy x}) 0 (boolMixed pr) := by
  unfold exactTreeNashRootTable rootPassTable
  simp only [List.mem_flatMap, mem_fintypePiList_iff, IsRootPassWitness, Set.mem_ofPred_eq,
    isMixedStrategy_boolMixed_iff, eq_rec_constant]
  constructor
  · rintro ⟨I, ⟨τ, hτ, hI⟩, hIpr⟩
    obtain ⟨hpr01, hall, u, hu, hbr⟩ := (mem_rootIntervalsForTuple_iff M hT r τ).mp ⟨I, hI, hIpr⟩
    exact ⟨fun c => boolMixed (u c), hpr01, fun c =>
      (mem_exactTreeNashTable_iff_treePassTable M hT r c.property.1 pr (u c)).mp
        ⟨τ c, hτ c, hall c, hu c⟩, hbr⟩
  · rintro ⟨uMix, hpr01, hchild, hbr⟩
    obtain ⟨hu_eq, τ, hτ, hτ_mem⟩ := exists_upstreamTuple_of_treePassTable hchild fun c =>
      mem_exactTreeNashTable_iff_treePassTable M hT r c.property.1 pr (uMix c false)
    obtain ⟨I, hI, hIpr⟩ := (mem_rootIntervalsForTuple_iff M hT r τ).mpr
      ⟨hpr01, fun c => (hτ_mem c).1, fun c => uMix c false, fun c => (hτ_mem c).2,
        hu_eq ▸ hbr⟩
    exact ⟨I, ⟨τ, hτ, hI⟩, hIpr⟩

/-- Step underlying [Kearns2007], §7.3.2 and Theorem 7.6 (p. 168) (noncomputable table semantics,
not the executable theorem; #7789): `pr` belongs to the finite interval union
`exactTreeNashRootTable M hT r` if and only if `boolMixed pr` extends to a global mixed Nash
equilibrium of `M.toCostGame`. -/
theorem mem_exactTreeNashRootTable_iff_exists_isMixedNash (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) (pr : ℝ) :
    (∃ I ∈ exactTreeNashRootTable M hT r, I.mem pr) ↔
      ∃ p : ι → Bool → ℝ, M.toCostGame.IsMixedNash p ∧ p r = boolMixed pr := by
  rw [mem_exactTreeNashRootTable_iff_rootPassTable, rootPassTable_iff_exists_isApproxNash]
  exact ⟨fun ⟨p, hpr, _, hp⟩ => ⟨p, M.isApproxNash_zero_iff.mp hp, hpr⟩,
    fun ⟨p, hp, hpr⟩ => ⟨p, hpr, hp.1, M.isApproxNash_zero_iff.mpr hp⟩⟩

/-- Exponential upper bound on the number of closed intervals in `exactTreeNashRootTable`:
at most `3 * 8 ^ (Fintype.card ι - 1) ≤ 8 ^ Fintype.card ι`. -/
theorem exactTreeNashRootTable_length_le (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) :
    (exactTreeNashRootTable M hT r).length ≤ 8 ^ Fintype.card ι := by
  classical
  have hsum_sub : ∑ c : UpstreamNeighbors hT r r, subtreeCard hT r c.val = Fintype.card ι - 1 := by
    unfold subtreeCard
    rw [← Finset.card_biUnion (pairwiseDisjoint_upstream_treeSide hT r r),
      show (Finset.univ.biUnion fun c : UpstreamNeighbors hT r r =>
          Finset.univ.filter fun z : ι => z ∈ hT.treeSide c.val (hT.parent r c.val)) =
          Finset.univ.erase r by
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
          UpstreamNeighbors.parent_eq, Finset.mem_erase, and_true]
        exact ⟨fun ⟨c, hz⟩ hzr => hT.not_mem_treeSide_other c.adj (hzr ▸ hz),
          exists_upstream_mem_treeSide_root hT r⟩,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨r⟩
  calc (exactTreeNashRootTable M hT r).length
      ≤ 3 * ∏ c : UpstreamNeighbors hT r r, (exactTreeNashTable M hT r c.val).length := by
          rw [← fintypePiList_length, exactTreeNashRootTable, List.length_flatMap]
          refine (List.sum_le_length_nsmul _ 3 fun _ h => ?_).trans_eq ?_
          · obtain ⟨τ, _, rfl⟩ := List.mem_map.mp h
            exact rootIntervalsForTuple_length_le M hT r τ
          · rw [List.length_map, smul_eq_mul, Nat.mul_comm]
    _ ≤ 3 * ∏ c : UpstreamNeighbors hT r r, 8 ^ subtreeCard hT r c.val :=
          Nat.mul_le_mul_left 3 (Finset.prod_le_prod fun c _ =>
            exactTreeNashTable_length_le_subtree M hT r c.property.1)
    _ ≤ 8 * 8 ^ (Fintype.card ι - 1) := by
          rw [Finset.prod_pow_eq_pow_sum, hsum_sub]
          exact Nat.mul_le_mul_right _ (by norm_num)
    _ = 8 ^ Fintype.card ι := by
          rw [← pow_succ', Nat.sub_add_cancel hcard_pos]

/-- Nonemptiness of `exactTreeNashRootTable` (guaranteed by Nash's existence theorem). -/
theorem exactTreeNashRootTable_ne_nil (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) :
    exactTreeNashRootTable M hT r ≠ [] := by
  obtain ⟨p, hp⟩ := M.toCostGame.exists_isMixedNash
  obtain ⟨I, hI, _⟩ := (mem_exactTreeNashRootTable_iff_exists_isMixedNash M hT r (p r false)).mpr
    ⟨p, hp, eq_boolMixed_of_isMixedStrategy (hp.1 r)⟩
  exact List.ne_nil_of_mem hI

/-! ### Constructive upstream witness extraction and rationality -/

/-- Exact rational-preserving witness extraction on a hypercube box for a multiaffine payoff
difference `g`. -/
private noncomputable def extractBoxWitness {α : Type*} [Fintype α] [DecidableEq α]
    (g : (α → ℝ) → ℝ) (lo hi : α → ℝ) (pv : ℝ) : α → ℝ :=
  open Classical in
  let corners : List (α → Bool) := Finset.univ.toList
  if pv = 1 then
    match corners.find? fun e => decide (0 ≤ g (boxCorner lo hi e)) with
    | some e => boxCorner lo hi e
    | none => lo
  else if pv = 0 then
    match corners.find? fun e => decide (g (boxCorner lo hi e) ≤ 0) with
    | some e => boxCorner lo hi e
    | none => lo
  else
    match corners.find? fun e => decide (g (boxCorner lo hi e) ≤ 0),
        corners.find? fun e => decide (0 ≤ g (boxCorner lo hi e)) with
    | some e₁, some e₂ => edgeWalkZero g lo hi e₁ e₂
    | _, _ => lo

/-- Shared existence helper for `List.find?` on a list containing a satisfying witness. -/
private theorem exists_find?_decide {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P]
    (hex : ∃ x ∈ L, P x) : ∃ x, L.find? (fun a => decide (P a)) = some x ∧ x ∈ L ∧ P x := by
  cases hf : L.find? (fun a => decide (P a)) with
  | some x => exact ⟨x, rfl, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
  | none =>
    obtain ⟨x₀, hx₀, hp₀⟩ := hex
    exact absurd (decide_eq_true hp₀) (by simpa using List.find?_eq_none.mp hf x₀ hx₀)

private theorem extractBoxWitness_spec {α : Type*} [Fintype α] [DecidableEq α]
    {g : (α → ℝ) → ℝ} (hg : IsMultiaffine g) {lo hi : α → ℝ} (hle : ∀ i, lo i ≤ hi i)
    {pv : ℝ}
    (hex : ∃ u : α → ℝ, (∀ i, lo i ≤ u i ∧ u i ≤ hi i) ∧
      ((pv = 1 ∧ 0 ≤ g u) ∨ (pv = 0 ∧ g u ≤ 0) ∨ g u = 0)) :
    (∀ i, lo i ≤ extractBoxWitness g lo hi pv i ∧ extractBoxWitness g lo hi pv i ≤ hi i) ∧
      ((pv = 1 ∧ 0 ≤ g (extractBoxWitness g lo hi pv)) ∨
        (pv = 0 ∧ g (extractBoxWitness g lo hi pv) ≤ 0) ∨
        g (extractBoxWitness g lo hi pv) = 0) := by
  classical
  obtain ⟨u, hu, hcond⟩ := hex
  have hfind (P : (α → Bool) → Prop) (h : ∃ e, P e) :
      ∃ e, Finset.univ.toList.find? (fun a => decide (P a)) = some e ∧ P e := by
    obtain ⟨e, he, _, hp⟩ := exists_find?_decide Finset.univ.toList P <|
      let ⟨e₀, he₀⟩ := h; ⟨e₀, Finset.mem_toList.mpr (Finset.mem_univ e₀), he₀⟩
    exact ⟨e, he, hp⟩
  simp only [extractBoxWitness]
  split_ifs with hpv1 hpv0
  · obtain ⟨e, he, hge⟩ := hfind _ ((hg.exists_nonneg_iff_corner hle).mp ⟨u, hu, by grind⟩)
    rw [he]
    exact ⟨boxCorner_mem hle e, Or.inl ⟨hpv1, hge⟩⟩
  · obtain ⟨e, he, hle'⟩ := hfind _ ((hg.exists_nonpos_iff_corner hle).mp ⟨u, hu, by grind⟩)
    rw [he]
    exact ⟨boxCorner_mem hle e, Or.inr (Or.inl ⟨hpv0, hle'⟩)⟩
  · obtain ⟨h₁, h₂⟩ := (hg.exists_eq_zero_iff_corners hle).mp ⟨u, hu, by grind⟩
    obtain ⟨e₁, he₁, h₁'⟩ := hfind _ h₁
    obtain ⟨e₂, he₂, h₂'⟩ := hfind _ h₂
    rw [he₁, he₂]
    have hspec := edgeWalkZero_spec hg hle h₁' h₂'
    exact ⟨hspec.1, Or.inr (Or.inr hspec.2)⟩

/-- Node state carried during the upstream pass of `ExactTreeNash`. -/
private structure ExactNodeChoice (M : GraphicalGame ι (fun _ => Bool)) (hT : M.graph.IsTree)
    (r : ι) (i : ι) where
  prob : ℝ
  upstream : UpstreamNeighbors hT r i → ℝ

/-- Select the first matching upstream rectangle tuple and extract a witness in its box. -/
private noncomputable def pickUpstreamWitness {α : Type*} [Fintype α] [DecidableEq α]
    (tuples : List (α → UnitClosedRect)) (pred : (α → UnitClosedRect) → Prop)
    (g : (α → ℝ) → ℝ) (pv : ℝ) : α → ℝ :=
  open Classical in
  match tuples.find? fun τ => decide (pred τ) with
  | some τ => extractBoxWitness g (fun c => (τ c).vInt.lo) (fun c => (τ c).vInt.hi) pv
  | none => fun _ => 0

private theorem pickUpstreamWitness_spec {α : Type*} [Fintype α] [DecidableEq α]
    {tuples : List (α → UnitClosedRect)} {pred : (α → UnitClosedRect) → Prop}
    {g : (α → ℝ) → ℝ} (hg : IsMultiaffine g) {pv : ℝ}
    (hex : ∃ τ ∈ tuples, pred τ)
    (hpred : ∀ τ ∈ tuples, pred τ →
      ∃ u : α → ℝ, (∀ c, (τ c).vInt.mem (u c)) ∧
        ((pv = 1 ∧ 0 ≤ g u) ∨ (pv = 0 ∧ g u ≤ 0) ∨ g u = 0)) :
    ∃ τ ∈ tuples, pred τ ∧
      (∀ c, (τ c).vInt.mem (pickUpstreamWitness tuples pred g pv c)) ∧
      ((pv = 1 ∧ 0 ≤ g (pickUpstreamWitness tuples pred g pv)) ∨
        (pv = 0 ∧ g (pickUpstreamWitness tuples pred g pv) ≤ 0) ∨
        g (pickUpstreamWitness tuples pred g pv) = 0) := by
  classical
  obtain ⟨τ, hfind, hτ_mem, hτ_ok⟩ := exists_find?_decide tuples pred hex
  have hbox := extractBoxWitness_spec hg (fun c => (τ c).vInt.lo_le_hi) (hpred τ hτ_mem hτ_ok)
  exact ⟨τ, hτ_mem, hτ_ok, by
    simpa only [pickUpstreamWitness, hfind, UnitClosedInterval.mem] using hbox⟩

private theorem pickUpstreamWitness_bestResponse {M : GraphicalGame ι (fun _ => Bool)}
    {hT : M.graph.IsTree} {r v : ι}
    {pred : (UpstreamNeighbors hT r v → UnitClosedRect) → Prop}
    {asm : (UpstreamNeighbors hT r v → ℝ) → M.graph.neighborSet v → ℝ} {pv : ℝ}
    (hma : IsMultiaffine fun u => M.binaryPayoffDiff v (asm u))
    (hex : ∃ τ ∈ fintypePiList fun c : UpstreamNeighbors hT r v => exactTreeNashTable M hT r c.val,
      pred τ)
    (hpred : ∀ τ, pred τ →
      (0 ≤ pv ∧ pv ≤ 1) ∧ (∀ c, (τ c).wInt.mem pv) ∧
        ∃ u, (∀ c, (τ c).vInt.mem (u c)) ∧
          M.IsBestResponse v (boolMixed pv) (fun j => boolMixed (asm u j))) :
    let u := pickUpstreamWitness
      (fintypePiList fun c : UpstreamNeighbors hT r v => exactTreeNashTable M hT r c.val)
      pred (fun u => M.binaryPayoffDiff v (asm u)) pv
    (∀ c : UpstreamNeighbors hT r v, ∃ R ∈ exactTreeNashTable M hT r c.val, R.mem pv (u c)) ∧
      M.IsBestResponse v (boolMixed pv) (fun j => boolMixed (asm u j)) := by
  obtain ⟨τ, hτ_mem, hτ_ok, hu_box, hu_br⟩ := pickUpstreamWitness_spec hma hex fun τ _ hτ => by
    obtain ⟨hp01, -, u₀, hu₀, hbr₀⟩ := hpred τ hτ
    exact ⟨u₀, hu₀, (isBestResponse_boolMixed_iff M v hp01.1 hp01.2 _).mp hbr₀⟩
  obtain ⟨hp01, hall, -⟩ := hpred τ hτ_ok
  exact ⟨fun c => ⟨τ c, (mem_fintypePiList_iff _ _).mp hτ_mem c, hall c, hu_box c⟩,
    (isBestResponse_boolMixed_iff M v hp01.1 hp01.2 _).mpr hu_br⟩

/-- Root selection step for `ExactTreeNash`. -/
private noncomputable def exactRootChoice (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) : ExactNodeChoice M hT r r :=
  let pr : ℝ := match exactTreeNashRootTable M hT r with | I :: _ => I.lo | [] => 0
  ⟨pr, pickUpstreamWitness
    (fintypePiList fun c : UpstreamNeighbors hT r r => exactTreeNashTable M hT r c.val)
    (fun τ => ∃ I ∈ rootIntervalsForTuple M hT r τ, I.mem pr)
    (fun u => M.binaryPayoffDiff r (assembleRootScalarNeighbors hT r u)) pr⟩

private theorem exactRootChoice_spec (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) :
    (∀ c : UpstreamNeighbors hT r r,
      ∃ R ∈ exactTreeNashTable M hT r c.val,
        R.mem (exactRootChoice M hT r).prob ((exactRootChoice M hT r).upstream c)) ∧
    M.IsBestResponse r (boolMixed (exactRootChoice M hT r).prob)
      (assembleRootNeighbors (S := fun _ => Bool) hT r fun c =>
        boolMixed ((exactRootChoice M hT r).upstream c)) := by
  let pr := (exactRootChoice M hT r).prob
  obtain ⟨I, hI, hIpr⟩ : ∃ I ∈ exactTreeNashRootTable M hT r, I.mem pr := by
    cases htab : exactTreeNashRootTable M hT r with
    | nil => exact absurd htab (M.exactTreeNashRootTable_ne_nil hT r)
    | cons I _ =>
      exact ⟨I, List.mem_cons_self .., by simp only [pr, exactRootChoice, htab]; exact I.mem_lo⟩
  obtain ⟨τ₀, hτ₀, hIτ₀⟩ := List.mem_flatMap.mp hI
  rw [← boolMixed_assembleRootScalarNeighbors]
  exact pickUpstreamWitness_bestResponse (isMultiaffine_binaryPayoffDiff_root M hT r)
    ⟨τ₀, hτ₀, I, hIτ₀, hIpr⟩ fun τ hτ => by
      simpa only [← boolMixed_assembleRootScalarNeighbors, exactRootChoice] using
        (mem_rootIntervalsForTuple_iff M hT r τ).mp hτ

/-- Non-root selection step for `ExactTreeNash`. -/
private noncomputable def exactChildChoice (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {i : ι} (hi : i ≠ r) (pw pi : ℝ) :
    ExactNodeChoice M hT r i :=
  ⟨pi, pickUpstreamWitness
    (fintypePiList fun c : UpstreamNeighbors hT r i => exactTreeNashTable M hT r c.val)
    (fun τ => ∃ R ∈ stepRectsForTuple M hT r hi τ, R.mem pw pi)
    (fun u => M.binaryPayoffDiff i (assembleScalarNeighbors hT r hi pw u)) pi⟩

private theorem exactChildChoice_spec (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {i : ι} (hi : i ≠ r) {pw pi : ℝ}
    (htab_i : ∃ R ∈ exactTreeNashTable M hT r i, R.mem pw pi) :
    (∀ c : UpstreamNeighbors hT r i,
      ∃ R ∈ exactTreeNashTable M hT r c.val,
        R.mem pi ((exactChildChoice M hT r hi pw pi).upstream c)) ∧
    M.IsBestResponse i (boolMixed pi)
      (assembleNeighbors (S := fun _ => Bool) hT r hi (boolMixed pw) fun c =>
        boolMixed ((exactChildChoice M hT r hi pw pi).upstream c)) := by
  obtain ⟨R, hR, hRmem⟩ := htab_i
  rw [exactTreeNashTable] at hR
  simp only [hi, ↓reduceDIte, List.mem_flatMap] at hR
  obtain ⟨τ₀, hτ₀, hRτ₀⟩ := hR
  rw [← boolMixed_assembleScalarNeighbors]
  exact pickUpstreamWitness_bestResponse (isMultiaffine_binaryPayoffDiff_upstream M hT r hi pw)
    ⟨τ₀, hτ₀, R, hRτ₀, hRmem⟩ fun τ hτ => by
      simpa only [← boolMixed_assembleScalarNeighbors] using
        ((mem_stepRectsForTuple_iff M hT r hi τ).mp hτ).2

private noncomputable def exactTreeNashNode (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) (i : ι) : ExactNodeChoice M hT r i :=
  if hi : i = r then
    hi ▸ exactRootChoice M hT r
  else
    let par := exactTreeNashNode M hT r (hT.parent r i)
    exactChildChoice M hT r hi par.prob (par.upstream ⟨i, hi, rfl⟩)
termination_by (hT.pathTo r i).length
decreasing_by
  exact hT.length_pathTo_parent r hi ▸ Nat.lt_succ_self _

private theorem exactTreeNashNode_root (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) :
    exactTreeNashNode M hT r r = exactRootChoice M hT r := by
  rw [exactTreeNashNode, dite_eq_left rfl]

private theorem exactTreeNashNode_ne (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) {i : ι} (hi : i ≠ r) :
    exactTreeNashNode M hT r i =
      exactChildChoice M hT r hi (exactTreeNashNode M hT r (hT.parent r i)).prob
        ((exactTreeNashNode M hT r (hT.parent r i)).upstream ⟨i, hi, rfl⟩) := by
  conv_lhs => rw [exactTreeNashNode]
  simp only [hi, ↓reduceDIte]

/-- Probability of playing `false` assigned to player `i` by `ExactTreeNash`
([Kearns2007], §7.3.2 & Theorem 7.6, p. 168). -/
private noncomputable def exactTreeNashProb (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r i : ι) : ℝ :=
  (exactTreeNashNode M hT r i).prob

/-- Mixed strategy profile selected noncomputably using the finite rectangular tables of
**`ExactTreeNash`** ([Kearns2007], §7.3.2, pp. 167–168). -/
noncomputable def exactTreeNash (M : GraphicalGame ι (fun _ => Bool)) (hT : M.graph.IsTree)
    (r : ι) : ι → Bool → ℝ :=
  fun i => boolMixed (exactTreeNashProb M hT r i)

/-- Equilibrium correctness step underlying [Kearns2007], Theorem 7.6 (p. 168).
The profile selected by `exactTreeNash` is a mixed Nash equilibrium of the finite binary tree
graphical game. -/
theorem exactTreeNash_isMixedNash (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι) :
    M.toCostGame.IsMixedNash (M.exactTreeNash hT r) := by
  have hup_eq : ∀ (i : ι) (c : UpstreamNeighbors hT r i),
      (exactTreeNashNode M hT r c.val).prob = (exactTreeNashNode M hT r i).upstream c := by
    rintro i ⟨c, hc_ne, rfl⟩
    rw [exactTreeNashNode_ne M hT r hc_ne]
    rfl
  have hinv : ∀ i : ι,
      (∀ c : UpstreamNeighbors hT r i,
        ∃ R ∈ exactTreeNashTable M hT r c.val,
          R.mem (exactTreeNashNode M hT r i).prob ((exactTreeNashNode M hT r i).upstream c)) ∧
      M.IsBestResponse i (M.exactTreeNash hT r i)
        (fun j : M.graph.neighborSet i => M.exactTreeNash hT r j.val) := by
    intro i
    induction i using (_root_.measure fun z => (hT.pathTo r z).length).wf.induction with
    | h i ih =>
      rcases eq_or_ne i r with rfl | hir
      · rw [← assembleRootNeighbors_restrict (S := fun _ => Bool) hT i (M.exactTreeNash hT i)]
        simp only [exactTreeNash, exactTreeNashProb, hup_eq, exactTreeNashNode_root]
        exact exactRootChoice_spec M hT i
      · have hpar := (ih (hT.parent r i)
          (Nat.lt_of_succ_le (hT.length_pathTo_parent r hir).le)).1 ⟨i, hir, rfl⟩
        rw [← assembleNeighbors_restrict (S := fun _ => Bool) hT r hir (M.exactTreeNash hT r)]
        simp only [exactTreeNash, exactTreeNashProb, hup_eq, exactTreeNashNode_ne M hT r hir]
        exact exactChildChoice_spec M hT r hir hpar
  exact M.isMixedNash_toCostGame_iff_local.mpr fun i => (hinv i).2

/-! ### Exact rationality over rational payoff matrices -/

/-- Predicate expressing that a real number is rational (`∈ Set.range ((↑) : ℚ → ℝ)`). -/
private abbrev IsRat (x : ℝ) : Prop := x ∈ Set.range ((↑) : ℚ → ℝ)
private abbrev IsRatInt (I : UnitClosedInterval) : Prop := IsRat I.lo ∧ IsRat I.hi

private theorem isRat_zero : IsRat 0 := ⟨0, Rat.cast_zero⟩
private theorem isRat_one : IsRat 1 := ⟨1, Rat.cast_one⟩
private theorem isRat_neg {x : ℝ} (hx : IsRat x) : IsRat (-x) :=
  let ⟨q, hq⟩ := hx; ⟨-q, by rw [Rat.cast_neg, hq]⟩
private theorem isRat_add {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x + y) :=
  let ⟨p, hp⟩ := hx; let ⟨q, hq⟩ := hy; ⟨p + q, by rw [Rat.cast_add, hp, hq]⟩
private theorem isRat_sub {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x - y) :=
  let ⟨p, hp⟩ := hx; let ⟨q, hq⟩ := hy; ⟨p - q, by rw [Rat.cast_sub, hp, hq]⟩
private theorem isRat_mul {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x * y) :=
  let ⟨p, hp⟩ := hx; let ⟨q, hq⟩ := hy; ⟨p * q, by rw [Rat.cast_mul, hp, hq]⟩
private theorem isRat_div {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (x / y) :=
  let ⟨p, hp⟩ := hx; let ⟨q, hq⟩ := hy; ⟨p / q, by rw [Rat.cast_div, hp, hq]⟩

private theorem isRat_sum {α : Type*} (s : Finset α) {f : α → ℝ} (hf : ∀ a ∈ s, IsRat (f a)) :
    IsRat (∑ a ∈ s, f a) :=
  Finset.sum_induction f IsRat (fun _ _ => isRat_add) isRat_zero hf

private theorem isRat_prod {α : Type*} (s : Finset α) {f : α → ℝ} (hf : ∀ a ∈ s, IsRat (f a)) :
    IsRat (∏ a ∈ s, f a) :=
  Finset.prod_induction f IsRat (fun _ _ => isRat_mul) isRat_one hf

private theorem isRat_max {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (max x y) := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

private theorem isRat_min {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (min x y) := by
  rcases min_choice x y with h | h <;> rw [h] <;> assumption

private theorem isRat_inter {I J K : UnitClosedInterval}
    (hI : IsRatInt I) (hJ : IsRatInt J) (hK : K ∈ I.inter J) : IsRatInt K := by
  classical
  unfold UnitClosedInterval.inter at hK
  split_ifs at hK with h
  · obtain rfl := Option.some.inj (Option.mem_def.mp hK).symm
    exact ⟨isRat_max hI.1 hJ.1, isRat_min hI.2 hJ.2⟩
  · simp at hK

private theorem isRat_interList {L : List UnitClosedInterval} {K : UnitClosedInterval}
    (hL : ∀ I ∈ L, IsRatInt I) (hK : K ∈ UnitClosedInterval.interList L) : IsRatInt K := by
  induction L generalizing K with
  | nil =>
    obtain rfl := Option.some.inj (Option.mem_def.mp hK).symm
    exact ⟨isRat_zero, isRat_one⟩
  | cons I rest ih =>
    obtain ⟨J, hJ, hIJ⟩ := Option.mem_bind_iff.mp hK
    exact isRat_inter (hL I (List.mem_cons_self ..))
      (ih (fun X hX => hL X (List.mem_cons_of_mem I hX)) hJ) hIJ

private theorem isRat_interList_wInt {α : Type*} [Fintype α] {τ : α → UnitClosedRect}
    (hτ : ∀ c, IsRatInt (τ c).wInt) {I : UnitClosedInterval}
    (hI : I ∈ UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt)) :
    IsRatInt I :=
  isRat_interList (fun _ hJ => let ⟨c, _, hc⟩ := List.mem_map.mp hJ; hc ▸ hτ c) hI

private theorem isRat_affineUnionNonneg {E : Type*} [Fintype E] {a b : E → ℝ}
    (ha : ∀ e, IsRat (a e)) (hb : ∀ e, IsRat (b e)) {I : UnitClosedInterval}
    (hI : I ∈ affineUnionNonneg a b) : IsRatInt I := by
  classical
  have hrend {x y : ℝ} (hx : IsRat x) (hy : IsRat y) : IsRat (affineRightEnd x y) := by
    unfold affineRightEnd
    split_ifs
    exacts [isRat_one, isRat_div hx (isRat_sub hx hy)]
  simp only [affineUnionNonneg, List.mem_append, mem_dite_nil, List.mem_singleton] at hI
  rcases hI with ⟨hne, rfl⟩ | ⟨hne, rfl⟩
  · obtain ⟨e, _, heq⟩ := Finset.exists_mem_eq_sup' hne (fun e => affineRightEnd (a e) (b e))
    refine ⟨isRat_zero, ?_⟩
    dsimp only
    rw [heq]
    exact hrend (ha e) (hb e)
  · obtain ⟨e, _, heq⟩ := Finset.exists_mem_eq_inf' hne (fun e => 1 - affineRightEnd (b e) (a e))
    refine ⟨?_, isRat_one⟩
    dsimp only
    rw [heq]
    exact isRat_sub isRat_one (hrend (hb e) (ha e))

private theorem isRat_binaryPayoffDiff {M : GraphicalGame ι (fun _ => Bool)}
    (hrat : ∀ i u, IsRat (M.localPayoff i u)) (v : ι) {q : M.graph.neighborSet v → ℝ}
    (hq : ∀ j, IsRat (q j)) : IsRat (M.binaryPayoffDiff v q) := by
  classical
  have hdev (a : Bool) : IsRat (M.localDeviationPayoff v a (fun j => boolMixed (q j))) := by
    rw [M.localDeviationPayoff_def]
    refine isRat_sum Finset.univ fun u _ => isRat_mul (isRat_prod Finset.univ fun j _ => ?_) ?_
    · cases u j
      exacts [hq j, isRat_sub isRat_one (hq j)]
    · rw [M.localNeighborPayoff_def]
      exact hrat v _
  exact isRat_sub (hdev false) (hdev true)

/-- **Rationality of `exactTreeNashTable` over rational payoffs**: if every local payoff of a
finite binary tree graphical game `M` is rational, then every rectangle endpoint appearing in
`exactTreeNashTable M hT r v` is rational. -/
theorem exactTreeNashTable_rational (M : GraphicalGame ι (fun _ => Bool)) (hT : M.graph.IsTree)
    (r v : ι) (hrat : ∀ i u, M.localPayoff i u ∈ Set.range ((↑) : ℚ → ℝ))
    {R : UnitClosedRect} (hR : R ∈ exactTreeNashTable M hT r v) :
    (R.wInt.lo ∈ Set.range ((↑) : ℚ → ℝ) ∧ R.wInt.hi ∈ Set.range ((↑) : ℚ → ℝ)) ∧
      (R.vInt.lo ∈ Set.range ((↑) : ℚ → ℝ) ∧ R.vInt.hi ∈ Set.range ((↑) : ℚ → ℝ)) := by
  induction v using (_root_.measure fun z => Fintype.card ι - (hT.pathTo r z).length).wf.induction
      generalizing R with
  | h v ih =>
    rcases eq_or_ne v r with rfl | hv
    · simp at hR
    · rw [exactTreeNashTable] at hR
      simp only [hv, ↓reduceDIte, List.mem_flatMap] at hR
      obtain ⟨τ, hτ, hRτ⟩ := hR
      have hτ_rat (c : UpstreamNeighbors hT r v) :=
        ih c.val c.card_sub_length_pathTo_lt ((mem_fintypePiList_iff _ _).mp hτ c)
      classical
      unfold stepRectsForTuple at hRτ
      cases hIv : UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
      | none => simp [hIv] at hRτ
      | some Iv =>
        have hcorner_rat (w : ℝ) (hw : IsRat w) (e : UpstreamNeighbors hT r v → Bool) :=
          isRat_binaryPayoffDiff hrat v (q := assembleScalarNeighbors hT r hv w
            (boxCorner (fun c => (τ c).vInt.lo) (fun c => (τ c).vInt.hi) e)) fun j => by
              unfold assembleScalarNeighbors boxCorner
              split_ifs
              exacts [hw, (hτ_rat _).2.2, (hτ_rat _).2.1]
        have ha_rat := hcorner_rat 0 isRat_zero
        have hb_rat := hcorner_rat 1 isRat_one
        have hneg_rat {I : UnitClosedInterval} := isRat_affineUnionNonneg (I := I)
          (fun e => isRat_neg (ha_rat e)) (fun e => isRat_neg (hb_rat e))
        simp only [hIv, List.mem_append, mem_ite_nil, List.mem_map] at hRτ
        rcases hRτ with (⟨_, W, hW, rfl⟩ | ⟨_, W, hW, rfl⟩) | ⟨W, hW, rfl⟩
        · exact ⟨isRat_affineUnionNonneg ha_rat hb_rat hW, isRat_one, isRat_one⟩
        · exact ⟨hneg_rat hW, isRat_zero, isRat_zero⟩
        · simp only [UnitClosedInterval.interUnions, List.mem_flatMap, List.mem_filterMap] at hW
          obtain ⟨I₁, hI₁, I₂, hI₂, hWint⟩ := hW
          exact ⟨isRat_inter (hneg_rat hI₁) (isRat_affineUnionNonneg ha_rat hb_rat hI₂) hWint,
            isRat_interList_wInt (fun c => (hτ_rat c).1) (Option.mem_def.mpr hIv)⟩

private theorem isRat_edgeWalkZeroAux {α : Type*} [DecidableEq α] {g : (α → ℝ) → ℝ}
    (hg_rat : ∀ q, (∀ j, IsRat (q j)) → IsRat (g q)) :
    ∀ (coords : List α) {cur target : α → ℝ},
      (∀ j, IsRat (cur j)) → (∀ j, IsRat (target j)) →
      ∀ j, IsRat (edgeWalkZeroAux g coords cur target j)
  | [], _, _, hcur, _, j => hcur j
  | i :: rest, cur, target, hcur, htgt, j => by
    classical
    have hupd {f : α → ℝ} {x : ℝ} (hf : ∀ k, IsRat (f k)) (hx : IsRat x) (k : α) :
        IsRat (update f i x k) := by
      simp only [update_apply]
      split_ifs
      exacts [hx, hf k]
    have hnxt_rat := hupd hcur (htgt i)
    simp only [edgeWalkZeroAux]
    split_ifs
    · exact hcur j
    · have ht_rat := isRat_div (isRat_neg (hg_rat cur hcur))
        (isRat_sub (hg_rat _ hnxt_rat) (hg_rat cur hcur))
      exact hupd hcur (isRat_add (isRat_mul (isRat_sub isRat_one ht_rat) (hcur i))
        (isRat_mul ht_rat (htgt i))) j
    · exact isRat_edgeWalkZeroAux hg_rat rest hnxt_rat htgt j

private theorem isRat_extractBoxWitness {α : Type*} [Fintype α] [DecidableEq α] {g : (α → ℝ) → ℝ}
    (hg_rat : ∀ q, (∀ j, IsRat (q j)) → IsRat (g q)) {lo hi : α → ℝ}
    (hlo : ∀ j, IsRat (lo j)) (hhi : ∀ j, IsRat (hi j)) (pv : ℝ) (j : α) :
    IsRat (extractBoxWitness g lo hi pv j) := by
  classical
  have hcorner (e : α → Bool) (k : α) : IsRat (boxCorner lo hi e k) := by
    unfold boxCorner
    split_ifs
    exacts [hhi k, hlo k]
  have hfind (p : (α → Bool) → Bool) :
      IsRat ((match Finset.univ.toList.find? p with
        | some e => boxCorner lo hi e | none => lo) j) := by
    cases Finset.univ.toList.find? p
    exacts [hlo j, hcorner _ j]
  simp only [extractBoxWitness]
  split_ifs
  · exact hfind _
  · exact hfind _
  · cases Finset.univ.toList.find? fun e => decide (g (boxCorner lo hi e) ≤ 0)
    · exact hlo j
    · cases Finset.univ.toList.find? fun e => decide (0 ≤ g (boxCorner lo hi e))
      exacts [hlo j, isRat_edgeWalkZeroAux hg_rat _ (hcorner _) (hcorner _) j]

/-- **Rationality of `exactTreeNashRootTable` over rational payoffs**: if every local payoff of a
finite binary tree graphical game `M` is rational, then both endpoints of every interval in
`exactTreeNashRootTable M hT r` are rational. -/
theorem exactTreeNashRootTable_rational (M : GraphicalGame ι (fun _ => Bool))
    (hT : M.graph.IsTree) (r : ι)
    (hrat : ∀ i u, M.localPayoff i u ∈ Set.range ((↑) : ℚ → ℝ))
    {I : UnitClosedInterval} (hI : I ∈ exactTreeNashRootTable M hT r) :
    I.lo ∈ Set.range ((↑) : ℚ → ℝ) ∧ I.hi ∈ Set.range ((↑) : ℚ → ℝ) := by
  obtain ⟨τ, hτ, hIτ⟩ := List.mem_flatMap.mp hI
  classical
  unfold rootIntervalsForTuple at hIτ
  cases hIr : UnitClosedInterval.interList (Finset.univ.toList.map fun c => (τ c).wInt) with
  | none => simp [hIr] at hIτ
  | some Ir =>
    simp only [hIr, List.mem_append, mem_ite_nil, List.mem_singleton] at hIτ
    rcases hIτ with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact ⟨isRat_one, isRat_one⟩
    · exact ⟨isRat_zero, isRat_zero⟩
    · exact isRat_interList_wInt (fun c =>
        (exactTreeNashTable_rational M hT r c.val hrat ((mem_fintypePiList_iff _ _).mp hτ c)).1)
        (Option.mem_def.mpr hIr)

private theorem isRat_pickUpstreamWitness {α : Type*} [Fintype α] [DecidableEq α]
    {tuples : List (α → UnitClosedRect)} {pred : (α → UnitClosedRect) → Prop}
    {g : (α → ℝ) → ℝ} (hg_rat : ∀ q, (∀ j, IsRat (q j)) → IsRat (g q))
    (htuples : ∀ τ ∈ tuples, ∀ c, IsRatInt (τ c).vInt)
    (pv : ℝ) (c : α) : IsRat (pickUpstreamWitness tuples pred g pv c) := by
  classical
  unfold pickUpstreamWitness
  cases hfind : tuples.find? fun τ => decide (pred τ) with
  | none => exact isRat_zero
  | some τ =>
    have hτ := htuples τ (List.mem_of_find?_eq_some hfind)
    exact isRat_extractBoxWitness hg_rat (fun d => (hτ d).1) (fun d => (hτ d).2) pv c

/-- **Rationality of `ExactTreeNash` over rational payoffs**: if every local payoff of a finite
binary tree graphical game `M` is rational, then every strategy coordinate of `M.exactTreeNash`
is rational (yielding a rational exact mixed Nash equilibrium). -/
theorem exactTreeNash_rational (M : GraphicalGame ι (fun _ => Bool)) (hT : M.graph.IsTree) (r : ι)
    (hrat : ∀ i u, M.localPayoff i u ∈ Set.range ((↑) : ℚ → ℝ)) (i : ι) (b : Bool) :
    M.exactTreeNash hT r i b ∈ Set.range ((↑) : ℚ → ℝ) := by
  have htuples_rat (v : ι) (τ : UpstreamNeighbors hT r v → UnitClosedRect)
      (hτ : τ ∈ fintypePiList fun c : UpstreamNeighbors hT r v => exactTreeNashTable M hT r c.val)
      (c : UpstreamNeighbors hT r v) :=
    (exactTreeNashTable_rational M hT r c.val hrat ((mem_fintypePiList_iff _ _).mp hτ c)).2
  have hnode_rat : ∀ k : ι,
      IsRat (exactTreeNashNode M hT r k).prob ∧
        ∀ c : UpstreamNeighbors hT r k, IsRat ((exactTreeNashNode M hT r k).upstream c) := by
    intro k
    induction k using (_root_.measure fun z => (hT.pathTo r z).length).wf.induction with
    | h k ih =>
      rcases eq_or_ne k r with rfl | hkr
      · rw [exactTreeNashNode_root]
        refine ⟨?_, fun c => isRat_pickUpstreamWitness
          (fun q hq => isRat_binaryPayoffDiff hrat k fun j => hq _) (htuples_rat k) _ c⟩
        cases htab : exactTreeNashRootTable M hT k with
        | nil => simpa only [exactRootChoice, htab] using isRat_zero
        | cons I _ => simpa only [exactRootChoice, htab] using
            (exactTreeNashRootTable_rational M hT k hrat (htab ▸ List.mem_cons_self ..)).1
      · have hpar_rat := ih (hT.parent r k)
          (Nat.lt_of_succ_le (hT.length_pathTo_parent r hkr).le)
        rw [exactTreeNashNode_ne M hT r hkr]
        refine ⟨hpar_rat.2 ⟨k, hkr, rfl⟩, fun c => isRat_pickUpstreamWitness
          (fun q hq => isRat_binaryPayoffDiff hrat k fun j => by
            unfold assembleScalarNeighbors
            split_ifs
            exacts [hpar_rat.1, hq _])
          (htuples_rat k) _ c⟩
  cases b
  exacts [(hnode_rat i).1, isRat_sub isRat_one (hnode_rat i).1]

end ExactTreeNash

end GraphicalGame

end Cslib.GameTheory
