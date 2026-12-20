/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Multiset.Sort

import CslibFrontier.Foundations.Algebra.Polynomial.RealRootSign
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interlacing Families and the Fell–Chudnovsky–Seymour Theorem

This module develops the general theory of real-rooted monic polynomials, common interlacers, and
weighted interlacing families over `ℝ`:

1. **Ordered roots and divisibility**: `IsRealRooted`, `orderedRoots`, `orderedRoot`, `minRoot`,
   `maxRoot`, monotonicity and extremal membership, and real-rootedness of monic divisors
   (`isRealRooted_of_dvd`).
2. **Interlacing and 1D Helly criterion**: `Interlaces`, `HasCommonInterlacer`, and the pairwise
   root-ordering characterization `hasCommonInterlacer_iff_orderedRoot_le`
   ([ChudnovskySeymour2007], Theorem 3.6).
3. **Fell–Chudnovsky–Seymour theorem and convex root sandwich**: bidirectional equivalence
   `hasCommonInterlacer_iff_convex_isRealRooted` between existence of a common interlacer and
   real-rootedness of all positive-sum nonnegative combinations ([Fell1980];
   [ChudnovskySeymour2007], Theorem 3.6; [MarcusSpielmanSrivastava2015], Section 4, Lemma 4.2),
   proved via root counting, intermediate-value sign alternations, compactness continuity of
   ordered roots, and a Wronskian finiteness argument, together with the two-sided all-`k`-th-root
   convex sandwich `exists_orderedRoot_le_and_ge_of_hasCommonInterlacer`.
4. **Weighted product-tree interlacing families**: `prefixAvgPoly`, `extendPrefix`,
   `IsInterlacingFamily`, and `expectedPoly` ([MarcusSpielmanSrivastava2015], Section 4,
   Definition 4.3 and Theorem 4.4; [MarcusSpielmanSrivastava2015II], Section 4), establishing
   real-rootedness of `expectedPoly` (`IsInterlacingFamily.expectedPoly_isRealRooted`) and
   existence of leaves bounding every `k`-th root (and in particular `maxRoot` and `minRoot`) on
   both sides of `expectedPoly` (`IsInterlacingFamily.exists_leaf_orderedRoot_le_and_ge`,
   `IsInterlacingFamily.exists_leaf_maxRoot_le_and_minRoot_ge`).

## Main definitions

* `Cslib.InterlacingFamilies.IsRealRooted`, `orderedRoots`, `orderedRoot`, `minRoot`, `maxRoot`
* `Cslib.InterlacingFamilies.Interlaces`, `HasCommonInterlacer`
* `Cslib.InterlacingFamilies.prefixAvgPoly`, `extendPrefix`, `IsInterlacingFamily`, `expectedPoly`

## Main results

* `Cslib.InterlacingFamilies.hasCommonInterlacer_iff_orderedRoot_le`
* `Cslib.InterlacingFamilies.hasCommonInterlacer_iff_convex_isRealRooted`
* `Cslib.InterlacingFamilies.exists_orderedRoot_le_and_ge_of_hasCommonInterlacer`
* `Cslib.InterlacingFamilies.IsInterlacingFamily.expectedPoly_isRealRooted`
* `Cslib.InterlacingFamilies.IsInterlacingFamily.exists_leaf_orderedRoot_le_and_ge`
* `Cslib.InterlacingFamilies.IsInterlacingFamily.exists_leaf_maxRoot_le_and_minRoot_ge`

## Shared root-counting and interlacing helpers

* `Cslib.InterlacingFamilies.countRootsLe`, `countRootsLe_mul`,
  `le_countRootsLe_iff_orderedRoot_le`
* `Cslib.InterlacingFamilies.eval_sign_nonneg_of_orderedRoot`
* `Cslib.InterlacingFamilies.interlaces_iff_countRootsLe`, `interlaces_mul_X_sub_C`,
  `interlaces_of_mul_X_sub_C`

## References

* [H. J. Fell, *On the zeros of convex combinations of polynomials*][Fell1980]
* [M. Chudnovsky and P. Seymour, *The roots of the independence polynomial of a clawfree
  graph*][ChudnovskySeymour2007], Theorem 3.6
* [A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing Families I: Bipartite Ramanujan
  Graphs of All Degrees*][MarcusSpielmanSrivastava2015], Section 4 (Lemma 4.2, Definition 4.3,
  Theorem 4.4)
* [A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing Families II: Mixed Characteristic
  Polynomials and the Kadison–Singer Problem*][MarcusSpielmanSrivastava2015II], Section 4
-/

public section

namespace Cslib.InterlacingFamilies

open Finset Polynomial
open scoped BigOperators

/-! ### Section 1: Real-Rooted Polynomials and Ordered Roots -/

/-- Monic real polynomial splitting completely into `p.natDegree` real roots (with multiplicity). -/
@[expose] def IsRealRooted (p : Polynomial ℝ) : Prop :=
  p.Monic ∧ p.roots.card = p.natDegree

/-- Weakly increasing list of real roots of `p`, counted with multiplicity. -/
@[expose] noncomputable def orderedRoots (p : Polynomial ℝ) : List ℝ :=
  p.roots.sort (· ≤ ·)

/-- `k`-th smallest real root of `p` (`0`-indexed; `0` out of range). -/
@[expose] noncomputable def orderedRoot (p : Polynomial ℝ) (k : ℕ) : ℝ :=
  (orderedRoots p).getD k 0

/-- Smallest real root of `p` (`0` if `p.roots = 0`). -/
@[expose] noncomputable def minRoot (p : Polynomial ℝ) : ℝ :=
  (orderedRoots p).headD 0

/-- Largest real root of `p` (`0` if `p.roots = 0`). -/
@[expose] noncomputable def maxRoot (p : Polynomial ℝ) : ℝ :=
  (orderedRoots p).getLastD 0

/-- Length of `orderedRoots p` equals `p.natDegree` for real-rooted `p`. -/
theorem length_orderedRoots_of_isRealRooted {p : Polynomial ℝ} (hp : IsRealRooted p) :
    (orderedRoots p).length = p.natDegree := by
  rw [orderedRoots, Multiset.length_sort, hp.right]

private theorem list_getElem_le_of_pairwise {L : List ℝ} (hpair : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≤ j) : L[i] ≤ L[j] :=
  (eq_or_lt_of_le hij).elim (fun h => h ▸ le_rfl) (List.pairwise_iff_getElem.mp hpair i j hi hj)

private theorem minRoot_and_maxRoot_eq_getElem {p : Polynomial ℝ} (hne : orderedRoots p ≠ []) :
    minRoot p = (orderedRoots p)[0]'(List.length_pos_of_ne_nil hne) ∧
      maxRoot p = (orderedRoots p)[(orderedRoots p).length - 1]'(by
        have := List.length_pos_of_ne_nil hne; omega) := by
  refine ⟨?_, ?_⟩
  · rw [minRoot, List.headD_eq_head?, List.head?_eq_getElem?,
      List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne), Option.getD_some]
  · rw [maxRoot, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
      List.getLast_eq_getElem]

private theorem orderedRoot_eq_getElem {p : Polynomial ℝ} (hp : IsRealRooted p) {k : ℕ}
    (hk : k < p.natDegree) :
    orderedRoot p k = (orderedRoots p)[k]'(length_orderedRoots_of_isRealRooted hp ▸ hk) := by
  have hk' : k < (orderedRoots p).length := length_orderedRoots_of_isRealRooted hp ▸ hk
  simp only [orderedRoot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk',
    Option.getD_some]

private theorem orderedRoot_of_orderedRoots_eq_ofFn {p : Polynomial ℝ} {m : ℕ} {f : Fin m → ℝ}
    (hord : orderedRoots p = List.ofFn f) {k : ℕ} (hk : k < m) :
    orderedRoot p k = f ⟨k, hk⟩ := by
  rw [orderedRoot, hord, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hk, ↓reduceDIte, Option.getD_some]

/-- Monotonicity of `orderedRoot p` on `0 .. p.natDegree - 1`. -/
theorem orderedRoot_mono {p : Polynomial ℝ} (hp : IsRealRooted p) {i j : ℕ}
    (hij : i ≤ j) (hj : j < p.natDegree) :
    orderedRoot p i ≤ orderedRoot p j := by
  rw [orderedRoot_eq_getElem hp (lt_of_le_of_lt hij hj), orderedRoot_eq_getElem hp hj]
  exact list_getElem_le_of_pairwise (Multiset.pairwise_sort p.roots (· ≤ ·)) _ _ hij

/-- Membership `orderedRoot p k ∈ p.roots` for `k < p.natDegree`. -/
theorem mem_roots_orderedRoot {p : Polynomial ℝ} (hp : IsRealRooted p) {k : ℕ}
    (hk : k < p.natDegree) :
    orderedRoot p k ∈ p.roots := by
  rw [orderedRoot_eq_getElem hp hk]
  exact (Multiset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)

/-- Extremal root membership and index identities (`1 ≤ p.natDegree`). -/
theorem mem_roots_minRoot_and_maxRoot {p : Polynomial ℝ} (hp : IsRealRooted p)
    (hdeg : 1 ≤ p.natDegree) :
    minRoot p ∈ p.roots ∧ maxRoot p ∈ p.roots ∧
      minRoot p = orderedRoot p 0 ∧ maxRoot p = orderedRoot p (p.natDegree - 1) := by
  have hlen : (orderedRoots p).length = p.natDegree := length_orderedRoots_of_isRealRooted hp
  have hne : orderedRoots p ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hmin', hmax'⟩ := minRoot_and_maxRoot_eq_getElem hne
  have hmin : minRoot p = orderedRoot p 0 := hmin'.trans (orderedRoot_eq_getElem hp (by omega)).symm
  have hmax : maxRoot p = orderedRoot p (p.natDegree - 1) := by
    rw [hmax', orderedRoot_eq_getElem hp (by omega)]
    congr 1
    omega
  exact ⟨hmin ▸ mem_roots_orderedRoot hp (by omega),
    hmax ▸ mem_roots_orderedRoot hp (by omega), hmin, hmax⟩

/-- Two-sided enclosure `minRoot p ≤ r ≤ maxRoot p` for every root `r ∈ p.roots`. -/
theorem minRoot_le_and_le_maxRoot {p : Polynomial ℝ} {r : ℝ} (hr : r ∈ p.roots) :
    minRoot p ≤ r ∧ r ≤ maxRoot p := by
  have hpair : (orderedRoots p).Pairwise (· ≤ ·) := Multiset.pairwise_sort p.roots (· ≤ ·)
  have hrL : r ∈ orderedRoots p := (Multiset.mem_sort (r := (· ≤ ·))).mpr hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrL
  obtain ⟨hmin, hmax⟩ := minRoot_and_maxRoot_eq_getElem
    (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi))
  exact ⟨hmin ▸ list_getElem_le_of_pairwise hpair _ hi (Nat.zero_le i),
    hmax ▸ list_getElem_le_of_pairwise hpair hi _ (by omega)⟩

/-- Monic divisors of real-rooted polynomials are real-rooted with submultiset roots. -/
theorem isRealRooted_of_dvd {p q : Polynomial ℝ} (hq : IsRealRooted q)
    (hp : p.Monic) (hdvd : p ∣ q) :
    IsRealRooted p ∧ p.roots ≤ q.roots := by
  obtain ⟨r, hr_eq⟩ := hdvd
  have hr_monic : r.Monic := hp.of_mul_monic_left (hr_eq ▸ hq.left)
  have hroots : q.roots = p.roots + r.roots := by
    rw [hr_eq, Polynomial.roots_mul (hr_eq ▸ hq.left.ne_zero)]
  have hcard_p := Polynomial.card_roots' p
  have hcard_r := Polynomial.card_roots' r
  have hdeg : q.natDegree = p.natDegree + r.natDegree := by
    rw [hr_eq, Polynomial.natDegree_mul hp.ne_zero hr_monic.ne_zero]
  have hsum : p.roots.card + r.roots.card = p.natDegree + r.natDegree := by
    rw [← Multiset.card_add, ← hroots, hq.right, hdeg]
  exact ⟨⟨hp, by omega⟩, hroots ▸ Multiset.le_add_right p.roots r.roots⟩

private theorem isRealRooted_one : IsRealRooted (1 : Polynomial ℝ) :=
  ⟨Polynomial.monic_one, by simp⟩

private theorem isRealRooted_X_sub_C (a : ℝ) : IsRealRooted (Polynomial.X - Polynomial.C a) :=
  ⟨Polynomial.monic_X_sub_C a, by simp⟩

private theorem isRealRooted_mul {p q : Polynomial ℝ} (hp : IsRealRooted p) (hq : IsRealRooted q) :
    IsRealRooted (p * q) := by
  have hm : (p * q).Monic := hp.left.mul hq.left
  refine ⟨hm, ?_⟩
  rw [Polynomial.roots_mul hm.ne_zero, Multiset.card_add, hp.right, hq.right,
    Polynomial.natDegree_mul hp.left.ne_zero hq.left.ne_zero]

private theorem monic_eq_prod_orderedRoot {p : Polynomial ℝ} (hp : IsRealRooted p) :
    p = ∏ k : Fin p.natDegree, (Polynomial.X - Polynomial.C (orderedRoot p k.val)) := by
  have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp.left hp.right
  have hsort : (orderedRoots p : Multiset ℝ) = p.roots := Multiset.sort_eq p.roots (· ≤ ·)
  have hlist : List.ofFn (fun k : Fin p.natDegree => orderedRoot p k.val) = orderedRoots p := by
    apply List.ext_getElem
    · simp [length_orderedRoots_of_isRealRooted hp]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
      exact orderedRoot_eq_getElem hp (by simpa only [List.length_ofFn] using hi1)
  conv_lhs =>
    rw [← hfac, ← hsort, ← hlist, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn,
      List.ofFn_eq_map, ← Fin.prod_univ_def]
  rfl

private theorem list_eq_of_perm_pairwise {L₁ L₂ : List ℝ} (hperm : L₁.Perm L₂)
    (h₁ : L₁.Pairwise (· ≤ ·)) (h₂ : L₂.Pairwise (· ≤ ·)) : L₁ = L₂ :=
  hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) h₁ h₂

private theorem prod_X_sub_C_isRealRooted : ∀ {m : ℕ} (f : Fin m → ℝ),
    IsRealRooted (∏ k : Fin m, (Polynomial.X - Polynomial.C (f k))) ∧
    (∏ k : Fin m, (Polynomial.X - Polynomial.C (f k))).natDegree = m ∧
    (∏ k : Fin m, (Polynomial.X - Polynomial.C (f k))).roots = Multiset.ofList (List.ofFn f)
  | 0, f => by
    simp [isRealRooted_one]
  | m + 1, f => by
    obtain ⟨hrest, hdeg_rest, hroots_rest⟩ := prod_X_sub_C_isRealRooted (fun k : Fin m => f k.succ)
    have hlin := isRealRooted_X_sub_C (f 0)
    rw [Fin.prod_univ_succ]
    have hmul := isRealRooted_mul hlin hrest
    refine ⟨hmul, ?_, ?_⟩
    · rw [Polynomial.natDegree_mul hlin.left.ne_zero hrest.left.ne_zero,
        Polynomial.natDegree_X_sub_C, hdeg_rest, add_comm]
    · rw [Polynomial.roots_mul hmul.left.ne_zero, Polynomial.roots_X_sub_C, hroots_rest,
        List.ofFn_succ, ← Multiset.cons_coe, Multiset.singleton_add]

private theorem orderedRoots_prod_X_sub_C_of_monotone {m : ℕ} {f : Fin m → ℝ}
    (hf : Monotone f) :
    orderedRoots (∏ k : Fin m, (Polynomial.X - Polynomial.C (f k))) = List.ofFn f := by
  obtain ⟨_, _, hroots⟩ := prod_X_sub_C_isRealRooted f
  have hperm : (orderedRoots (∏ k : Fin m, (Polynomial.X - Polynomial.C (f k)))).Perm
      (List.ofFn f) := by
    rw [← Multiset.coe_eq_coe, orderedRoots, Multiset.sort_eq, hroots]
  have hpair_f : (List.ofFn f).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hf (Fin.mk_le_mk.mpr hij.le)
  exact list_eq_of_perm_pairwise hperm (Multiset.pairwise_sort _ _) hpair_f

/-! ### Section 2: Root-Counting Characterization, Interlacing, and 1D Helly Criterion -/

/-- Number of roots (counted with multiplicity) of `p : Polynomial ℝ` that are `≤ x`. -/
@[expose] noncomputable def countRootsLe (p : Polynomial ℝ) (x : ℝ) : ℕ :=
  (p.roots.filter (· ≤ x)).card

/-- Root counts `≤ x` add under multiplication of polynomials whose product is nonzero. -/
theorem countRootsLe_mul {p q : Polynomial ℝ} (hpq : p * q ≠ 0) (x : ℝ) :
    countRootsLe (p * q) x = countRootsLe p x + countRootsLe q x := by
  simp only [countRootsLe, Polynomial.roots_mul hpq, Multiset.filter_add, Multiset.card_add]

private theorem countRootsLe_eq_countP {p : Polynomial ℝ} (x : ℝ) :
    countRootsLe p x = (orderedRoots p).countP (fun r => decide (r ≤ x)) := by
  have hsort : (orderedRoots p : Multiset ℝ) = p.roots := Multiset.sort_eq p.roots (· ≤ ·)
  rw [countRootsLe, ← hsort, Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]

private theorem list_countP_eq_card_fin {α : Type*} (p : α → Bool) :
    ∀ (L : List α), L.countP p = (Finset.univ.filter fun i : Fin L.length => p L[i.val] = true).card
  | [] => by simp
  | a :: l => by
    rw [List.countP_cons, list_countP_eq_card_fin p l, Finset.card_filter, Finset.card_filter]
    have hsum : (∑ i : Fin (a :: l).length, if p (a :: l)[i.val] = true then 1 else 0) =
        (if p a = true then 1 else 0) + ∑ i : Fin l.length, if p l[i.val] = true then 1 else 0 :=
      Fin.sum_univ_succ (fun i : Fin (l.length + 1) => if p (a :: l)[i.val] = true then 1 else 0)
    rw [hsum, add_comm]

/-- For a real-rooted polynomial `p`, there are at least `k + 1` roots `≤ x` iff the `k`-th
ordered root satisfies `orderedRoot p k ≤ x`. -/
theorem le_countRootsLe_iff_orderedRoot_le {p : Polynomial ℝ} (hp : IsRealRooted p)
    {k : ℕ} (hk : k < p.natDegree) (x : ℝ) :
    k + 1 ≤ countRootsLe p x ↔ orderedRoot p k ≤ x := by
  rw [countRootsLe_eq_countP, orderedRoot_eq_getElem hp hk]
  set L := orderedRoots p
  rw [list_countP_eq_card_fin]
  simp only [decide_eq_true_eq]
  have hlen : L.length = p.natDegree := length_orderedRoots_of_isRealRooted hp
  have hpair : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort p.roots (· ≤ ·)
  constructor
  · intro hge
    by_contra hnot
    push Not at hnot
    have hsub : (Finset.univ.filter fun i : Fin L.length => L[i.val] ≤ x) ⊆
        Finset.univ.filter fun i : Fin L.length => (i : ℕ) < k := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hge_i
      push Not at hge_i
      linarith [list_getElem_le_of_pairwise hpair (by omega) i.isLt hge_i]
    have hcard : (Finset.univ.filter fun i : Fin L.length => L[i.val] ≤ x).card ≤ k :=
      (Finset.card_le_card hsub).trans_eq
        (Fin.card_filter_val_lt_of_le (show k ≤ L.length by omega))
    have hge' : k + 1 ≤ (Finset.univ.filter fun i : Fin L.length => L[i.val] ≤ x).card := by
      simpa only [L, Finset.filter_congr_decidable] using hge
    omega
  · intro hle
    have hsub : (Finset.univ.filter fun i : Fin L.length => (i : ℕ) < k + 1) ⊆
        Finset.univ.filter fun i : Fin L.length => L[i.val] ≤ x := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (list_getElem_le_of_pairwise hpair i.isLt (by omega) (Nat.le_of_lt_succ hi)).trans hle
    have hcard : k + 1 ≤ (Finset.univ.filter fun i : Fin L.length => L[i.val] ≤ x).card :=
      (Fin.card_filter_val_lt_of_le (show k + 1 ≤ L.length by omega)).symm.trans_le
        (Finset.card_le_card hsub)
    simpa only [Finset.filter_congr_decidable] using hcard

private theorem countRootsLe_le_natDegree {p : Polynomial ℝ} (hp : IsRealRooted p) (x : ℝ) :
    countRootsLe p x ≤ p.natDegree := by
  calc countRootsLe p x ≤ p.roots.card := Multiset.card_le_card (Multiset.filter_le _ _)
    _ = p.natDegree := hp.right

/-- Galois-connection bridge between shifted ordered-root comparison and `countRootsLe`. -/
private theorem forall_orderedRoot_le_iff_countRootsLe_le_add {p q : Polynomial ℝ}
    (hp : IsRealRooted p) (hq : IsRealRooted q) (s : ℕ) (hdeg : q.natDegree ≤ p.natDegree + s) :
    (∀ k : ℕ, k + s < q.natDegree → orderedRoot p k ≤ orderedRoot q (k + s)) ↔
      ∀ x : ℝ, countRootsLe q x ≤ countRootsLe p x + s := by
  constructor
  · intro hord x
    set c := countRootsLe q x
    by_cases hc : c ≤ s
    · omega
    · have hc_le := countRootsLe_le_natDegree hq x
      have hqx : orderedRoot q (c - 1) ≤ x :=
        (le_countRootsLe_iff_orderedRoot_le hq (by omega) x).mp (by omega)
      have hpx : orderedRoot p (c - 1 - s) ≤ x := by
        have hstep := hord (c - 1 - s) (by omega)
        rw [show c - 1 - s + s = c - 1 by omega] at hstep
        exact hstep.trans hqx
      have := (le_countRootsLe_iff_orderedRoot_le hp (by omega) x).mpr hpx
      omega
  · intro hcnt k hk
    have hqk := (le_countRootsLe_iff_orderedRoot_le hq hk _).mpr le_rfl
    have := hcnt (orderedRoot q (k + s))
    exact (le_countRootsLe_iff_orderedRoot_le hp (by omega) _).mp (by omega)

private theorem forall_orderedRoot_le_succ_iff_countRootsLe {p q : Polynomial ℝ} {n : ℕ}
    (hp : IsRealRooted p) (hq : IsRealRooted q) (hdp : p.natDegree = n) (hdq : q.natDegree = n) :
    (∀ k : ℕ, k + 1 < n → orderedRoot p k ≤ orderedRoot q (k + 1)) ↔
      ∀ x : ℝ, countRootsLe q x ≤ countRootsLe p x + 1 :=
  hdq ▸ forall_orderedRoot_le_iff_countRootsLe_le_add hp hq 1 (by omega)

/-- Degree-`(n - 1)` interlacing `r_k(p) ≤ r_k(q) ≤ r_{k+1}(p)`. -/
@[expose] def Interlaces (q p : Polynomial ℝ) : Prop :=
  IsRealRooted q ∧ IsRealRooted p ∧ q.natDegree + 1 = p.natDegree ∧
    ∀ k : ℕ, k < q.natDegree →
      orderedRoot p k ≤ orderedRoot q k ∧ orderedRoot q k ≤ orderedRoot p (k + 1)

/-- Root-counting characterization of `Interlaces q p`: for every real `x`,
`countRootsLe q x ≤ countRootsLe p x ≤ countRootsLe q x + 1`. -/
theorem interlaces_iff_countRootsLe {q p : Polynomial ℝ}
    (hq : IsRealRooted q) (hp : IsRealRooted p) (hdeg : q.natDegree + 1 = p.natDegree) :
    Interlaces q p ↔
      ∀ x : ℝ, countRootsLe q x ≤ countRootsLe p x ∧
        countRootsLe p x ≤ countRootsLe q x + 1 := by
  have h1 := forall_orderedRoot_le_iff_countRootsLe_le_add hp hq 0 (by omega)
  have h2 := forall_orderedRoot_le_iff_countRootsLe_le_add hq hp 1 (by omega)
  simp only [add_zero] at h1
  rw [Interlaces, ← hdeg]
  simp only [hq, hp, true_and, forall_and, ← h1, ← h2]
  exact and_congr_right fun _ =>
    forall_congr' fun k => ⟨fun h hk => h (by omega), fun h hk => h (by omega)⟩

/-- Multiplying an interlacing pair `(q, p)` by a common linear factor `(X - C a)` preserves
interlacing. -/
theorem interlaces_mul_X_sub_C {q p : Polynomial ℝ} (h : Interlaces q p) (a : ℝ) :
    Interlaces ((Polynomial.X - Polynomial.C a) * q) ((Polynomial.X - Polynomial.C a) * p) := by
  have hlin := isRealRooted_X_sub_C a
  have hq' := isRealRooted_mul hlin h.left
  have hp' := isRealRooted_mul hlin h.right.left
  have hdeg' : ((Polynomial.X - Polynomial.C a) * q).natDegree + 1 =
      ((Polynomial.X - Polynomial.C a) * p).natDegree := by
    rw [Polynomial.natDegree_mul hlin.left.ne_zero h.left.left.ne_zero,
      Polynomial.natDegree_mul hlin.left.ne_zero h.right.left.left.ne_zero]
    have := h.right.right.left
    omega
  rw [interlaces_iff_countRootsLe hq' hp' hdeg']
  have hcnt := (interlaces_iff_countRootsLe h.left h.right.left h.right.right.left).mp h
  intro x
  rw [countRootsLe_mul hq'.left.ne_zero x, countRootsLe_mul hp'.left.ne_zero x]
  have hx := hcnt x
  omega

/-- Cancelling a common linear factor `(X - C a)` preserves interlacing. -/
theorem interlaces_of_mul_X_sub_C {q p : Polynomial ℝ} (a : ℝ)
    (h : Interlaces ((Polynomial.X - Polynomial.C a) * q) ((Polynomial.X - Polynomial.C a) * p)) :
    Interlaces q p := by
  have hq : q.Monic := (Polynomial.monic_X_sub_C a).of_mul_monic_left h.left.left
  have hp : p.Monic := (Polynomial.monic_X_sub_C a).of_mul_monic_left h.right.left.left
  have hq_real := (isRealRooted_of_dvd h.left hq (dvd_mul_left q _)).left
  have hp_real := (isRealRooted_of_dvd h.right.left hp (dvd_mul_left p _)).left
  have hlin := isRealRooted_X_sub_C a
  have hdeg : q.natDegree + 1 = p.natDegree := by
    have hd := h.right.right.left
    rw [Polynomial.natDegree_mul hlin.left.ne_zero hq.ne_zero,
      Polynomial.natDegree_mul hlin.left.ne_zero hp.ne_zero] at hd
    omega
  rw [interlaces_iff_countRootsLe hq_real hp_real hdeg]
  have hcnt := (interlaces_iff_countRootsLe h.left h.right.left h.right.right.left).mp h
  intro x
  have hx := hcnt x
  rw [countRootsLe_mul h.left.left.ne_zero x, countRootsLe_mul h.right.left.left.ne_zero x] at hx
  omega

/-- Common-degree real-rooted family admitting a single degree-`(n - 1)` interlacer `q`. -/
@[expose] def HasCommonInterlacer {ι : Type*} (ps : ι → Polynomial ℝ) : Prop :=
  ∃ n : ℕ, (∀ i, IsRealRooted (ps i) ∧ (ps i).natDegree = n) ∧
    (1 ≤ n → ∃ q : Polynomial ℝ, ∀ i, Interlaces q (ps i))

/-- 1D Helly criterion for `HasCommonInterlacer` ([ChudnovskySeymour2007], Theorem 3.6). -/
theorem hasCommonInterlacer_iff_orderedRoot_le {ι : Type*} [Finite ι]
    {n : ℕ} (ps : ι → Polynomial ℝ)
    (hreal : ∀ i, IsRealRooted (ps i)) (hdeg : ∀ i, (ps i).natDegree = n) :
    HasCommonInterlacer ps ↔
      ∀ (i j : ι) (k : ℕ), k + 1 < n → orderedRoot (ps i) k ≤ orderedRoot (ps j) (k + 1) := by
  rcases isEmpty_or_nonempty ι with hE | hne
  · exact ⟨fun _ i => hE.elim i, fun _ => ⟨0, fun i => hE.elim i, by omega⟩⟩
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · rintro ⟨m, hmd, hq_ex⟩ i j k hk
    have hmn : m = n := by
      obtain ⟨i₀⟩ := hne
      exact (hmd i₀).right.symm.trans (hdeg i₀)
    subst hmn
    obtain ⟨q, hq⟩ := hq_ex (by omega)
    have hqd : q.natDegree = m - 1 := by
      have := (hq i).right.right.left
      rw [hdeg i] at this
      omega
    exact ((hq i).right.right.right k (by omega)).left.trans
      ((hq j).right.right.right k (by omega)).right
  · intro hord
    refine ⟨n, fun i => ⟨hreal i, hdeg i⟩, fun hn => ?_⟩
    let c : Fin (n - 1) → ℝ := fun k =>
      Finset.univ.sup' Finset.univ_nonempty fun i => orderedRoot (ps i) k.val
    have hc_mono : Monotone c := fun k₁ k₂ hk => Finset.sup'_le _ _ fun i _ =>
      (orderedRoot_mono (hreal i) hk (by rw [hdeg i]; omega)).trans
        (Finset.le_sup' (f := fun i => orderedRoot (ps i) k₂.val) (Finset.mem_univ i))
    let q : Polynomial ℝ := ∏ k : Fin (n - 1), (Polynomial.X - Polynomial.C (c k))
    obtain ⟨hq_real, hq_deg, _⟩ := prod_X_sub_C_isRealRooted c
    have hq_ord : orderedRoots q = List.ofFn c := orderedRoots_prod_X_sub_C_of_monotone hc_mono
    refine ⟨q, fun i => ⟨hq_real, hreal i, by rw [hq_deg, hdeg i]; omega, fun k hk => ?_⟩⟩
    have hk' : k < n - 1 := hq_deg ▸ hk
    rw [orderedRoot_of_orderedRoots_eq_ofFn hq_ord hk']
    exact ⟨Finset.le_sup' (f := fun j => orderedRoot (ps j) k) (Finset.mem_univ i),
      Finset.sup'_le _ _ fun j _ => hord j i k (by omega)⟩

/-! ### Section 3: Fell–Chudnovsky–Seymour Theorem and Convex Root Sandwich -/

private theorem convex_monic_and_natDegree {ι : Type*} [Fintype ι] {n : ℕ}
    {ps : ι → Polynomial ℝ} (hm : ∀ i, (ps i).Monic) (hd : ∀ i, (ps i).natDegree = n)
    {α : ι → ℝ} (hsum : ∑ i, α i = 1) :
    (∑ i, Polynomial.C (α i) * ps i).Monic ∧
    (∑ i, Polynomial.C (α i) * ps i).natDegree = n := by
  have hdeg_le : (∑ i, Polynomial.C (α i) * ps i).natDegree ≤ n := by nat_degree
  have hcoeff : (∑ i, Polynomial.C (α i) * ps i).coeff n = 1 := by
    change (Polynomial.lcoeff ℝ n) (∑ i, Polynomial.C (α i) * ps i) = 1
    rw [map_sum]
    have hterm : ∀ i, (Polynomial.lcoeff ℝ n) (Polynomial.C (α i) * ps i) = α i := fun i => by
      change (Polynomial.C (α i) * ps i).coeff n = α i
      rw [Polynomial.coeff_C_mul, ← hd i, (hm i).coeff_natDegree, mul_one]
    simp only [hterm, hsum]
  have hdeg_ge : n ≤ (∑ i, Polynomial.C (α i) * ps i).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (hcoeff.symm ▸ one_ne_zero)
  have hdeg : (∑ i, Polynomial.C (α i) * ps i).natDegree = n := le_antisymm hdeg_le hdeg_ge
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff]

/-- Sign alternation for a real-rooted monic polynomial `p` of degree `n`: if `x` lies between the
first `k` ordered roots and the remaining `n - k` ordered roots, then `(-1)^(n - k) * p.eval x ≥ 0`.
-/
theorem eval_sign_nonneg_of_orderedRoot {p : Polynomial ℝ} {n k : ℕ}
    (hp : IsRealRooted p) (hdeg : p.natDegree = n) {x : ℝ}
    (hlo : ∀ j < k, orderedRoot p j ≤ x)
    (hhi : ∀ j, k ≤ j → j < n → x ≤ orderedRoot p j) :
    0 ≤ (-1 : ℝ) ^ (n - k) * p.eval x := by
  have hprod : p.eval x = ∏ j : Fin n, (x - orderedRoot p j.val) := by
    conv_lhs => rw [monic_eq_prod_orderedRoot hp]
    rw [Polynomial.eval_prod]
    subst hdeg
    simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [hprod, Polynomial.neg_one_pow_mul_prod_sub (fun j : Fin n => orderedRoot p j.val) x k]
  refine mul_nonneg (Finset.prod_nonneg fun j hj => ?_) (Finset.prod_nonneg fun j hj => ?_)
  · linarith [hlo j.val (Finset.mem_filter.mp hj).2]
  · linarith [hhi j.val (Finset.mem_filter.mp hj).2 j.isLt]

private theorem eval_sign_pos_of_orderedRoot {p : Polynomial ℝ} {n k : ℕ}
    (hp : IsRealRooted p) (hdeg : p.natDegree = n) {x : ℝ}
    (hlo : ∀ j < k, orderedRoot p j < x)
    (hhi : ∀ j, k ≤ j → j < n → x < orderedRoot p j) :
    0 < (-1 : ℝ) ^ (n - k) * p.eval x := by
  have hge := eval_sign_nonneg_of_orderedRoot hp hdeg
    (fun j hj => (hlo j hj).le) (fun j hj1 hj2 => (hhi j hj1 hj2).le)
  refine lt_of_le_of_ne hge (Ne.symm fun h0 => ?_)
  have heval0 : p.eval x = 0 := by
    rcases mul_eq_zero.mp h0 with hpow | hp0
    · exact absurd hpow (pow_ne_zero _ (by norm_num))
    · exact hp0
  have hmem : x ∈ p.roots := (Polynomial.mem_roots hp.left.ne_zero).mpr heval0
  have hmemL : x ∈ orderedRoots p := (Multiset.mem_sort (r := (· ≤ ·))).mpr hmem
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmemL
  have hlen : (orderedRoots p).length = p.natDegree := length_orderedRoots_of_isRealRooted hp
  have hj' : j < n := by omega
  have hord : orderedRoot p j = x := by
    rw [orderedRoot_eq_getElem hp (by omega)]
    exact hjeq
  by_cases hjk : j < k
  · linarith [hlo j hjk]
  · linarith [hhi j (by omega) hj']

private theorem abs_tail_le_of_monic {P : Polynomial ℝ} {n : ℕ}
    (hmonic : P.Monic) (hdeg : P.natDegree = n) {x : ℝ} (hx : 1 ≤ |x|) :
    P.eval x = x ^ n + ∑ i ∈ Finset.range n, P.coeff i * x ^ i ∧
      |∑ i ∈ Finset.range n, P.coeff i * x ^ i| ≤
        (∑ i ∈ Finset.range n, |P.coeff i|) * |x| ^ (n - 1) := by
  refine ⟨?_, ?_⟩
  · rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, ← hdeg,
      hmonic.coeff_natDegree, one_mul, hdeg, add_comm]
  · calc |∑ i ∈ Finset.range n, P.coeff i * x ^ i|
        ≤ ∑ i ∈ Finset.range n, |P.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, |P.coeff i| * |x| ^ (n - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_pow]
          have hi' : i ≤ n - 1 := by
            have := Finset.mem_range.mp hi
            omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hi') (abs_nonneg _)
      _ = (∑ i ∈ Finset.range n, |P.coeff i|) * |x| ^ (n - 1) := (Finset.sum_mul _ _ _).symm

private theorem exists_monic_eval_sign_large {P : Polynomial ℝ} {n : ℕ}
    (hmonic : P.Monic) (hdeg : P.natDegree = n) (B : ℝ) :
    (∃ U : ℝ, B < U ∧ 0 < P.eval U) ∧
    (∃ L : ℝ, L < B ∧ 0 < (-1 : ℝ) ^ n * P.eval L) := by
  let S : ℝ := ∑ i ∈ Finset.range n, |P.coeff i|
  have hmain : ∀ (s : ℝ), s * s = 1 → |s| = 1 → ∀ b : ℝ,
      ∃ M : ℝ, b < M ∧ 0 < s ^ n * P.eval (s * M) := fun s hs2 hsabs b => by
    let M := max (max (b + 1) 1) (S + 2)
    have hMb : b + 1 ≤ M := (le_max_left (b + 1) 1).trans (le_max_left _ _)
    have hM1 : 1 ≤ M := (le_max_right (b + 1) 1).trans (le_max_left _ _)
    have hMS : S + 2 ≤ M := le_max_right _ _
    have hMpos : 0 < M := by linarith
    refine ⟨M, by linarith, ?_⟩
    have habs : |s * M| = M := by rw [abs_mul, hsabs, one_mul, abs_of_nonneg hMpos.le]
    obtain ⟨heval, hbd⟩ := abs_tail_le_of_monic hmonic hdeg (habs.symm ▸ hM1)
    rw [habs] at hbd
    by_cases hn : n = 0
    · subst hn
      simp [heval]
    · have hpow : M ^ n = M * M ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
      have hlt : S * M ^ (n - 1) < M ^ n :=
        hpow.symm ▸ mul_lt_mul_of_pos_right (by linarith) (pow_pos hMpos _)
      have h1 : s ^ n * (s * M) ^ n = M ^ n := by
        rw [mul_pow, ← mul_assoc, ← mul_pow, hs2, one_pow, one_mul]
      have h2 : |s ^ n * ∑ i ∈ Finset.range n, P.coeff i * (s * M) ^ i| ≤ S * M ^ (n - 1) := by
        rwa [abs_mul, abs_pow, hsabs, one_pow, one_mul]
      rw [heval, mul_add, h1]
      linarith [(abs_le.mp h2).left]
  obtain ⟨U, hU1, hU2⟩ := hmain 1 (by norm_num) (by norm_num) B
  obtain ⟨M, hM1, hM2⟩ := hmain (-1) (by norm_num) (by norm_num) (-B)
  exact ⟨⟨U, hU1, by simpa only [one_pow, one_mul] using hU2⟩,
    ⟨-M, by linarith, by simpa only [neg_one_mul] using hM2⟩⟩

private theorem isRealRooted_of_monic_natDegree_one {P : Polynomial ℝ}
    (hmonic : P.Monic) (hdeg : P.natDegree = 1) : IsRealRooted P := by
  have hP_lin : P = Polynomial.X - Polynomial.C (-P.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · have hc1 : P.coeff 1 = 1 := by
        simpa [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] using hmonic
      simp [hc1]
    · have hlt : P.natDegree < k + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_X]
  exact hP_lin ▸ isRealRooted_X_sub_C (-P.coeff 0)

private theorem eval_sign_pos_sum_at_interlacer_root {ι : Type*} [Fintype ι] {n : ℕ}
    {ps : ι → Polynomial ℝ} {α : ι → ℝ} {q : Polynomial ℝ}
    (hα_pos : ∀ i, 0 < α i)
    (hps : ∀ i, IsRealRooted (ps i) ∧ (ps i).natDegree = n)
    (hq : ∀ i, Interlaces q (ps i))
    (hno_shared : ∀ k < q.natDegree, ∃ i, ¬ (ps i).IsRoot (orderedRoot q k))
    {k : ℕ} (hk : k < q.natDegree) (hkn : k + 1 < n) :
    0 < (-1 : ℝ) ^ (n - 1 - k) * (∑ i, Polynomial.C (α i) * ps i).eval (orderedRoot q k) := by
  obtain ⟨iw, hiw⟩ := hno_shared k hk
  have hterm_ge : ∀ i,
      0 ≤ α i * ((-1 : ℝ) ^ (n - 1 - k) * (ps i).eval (orderedRoot q k)) := by
    intro i
    refine mul_nonneg (hα_pos i).le ?_
    have hsign := eval_sign_nonneg_of_orderedRoot (hps i).left (hps i).right (k := k + 1)
      (fun j hj => (orderedRoot_mono (hps i).left (by omega)
        (by rw [(hps i).right]; omega)).trans ((hq i).right.right.right k hk).left)
      (fun j hj1 hj2 => ((hq i).right.right.right k hk).right.trans
        (orderedRoot_mono (hps i).left hj1 (by rw [(hps i).right]; exact hj2)))
    simpa only [show n - (k + 1) = n - 1 - k by omega] using hsign
  have hterm_pos :
      0 < α iw * ((-1 : ℝ) ^ (n - 1 - k) * (ps iw).eval (orderedRoot q k)) := by
    refine lt_of_le_of_ne (hterm_ge iw) (Ne.symm fun h0 => ?_)
    rcases mul_eq_zero.mp h0 with hα0 | hmul0
    · linarith [hα_pos iw]
    · rcases mul_eq_zero.mp hmul0 with hpow0 | hev0
      · exact pow_ne_zero _ (by norm_num) hpow0
      · exact hiw hev0
  have heval_sum : (-1 : ℝ) ^ (n - 1 - k) *
      (∑ i, Polynomial.C (α i) * ps i).eval (orderedRoot q k) =
      ∑ i, α i * ((-1 : ℝ) ^ (n - 1 - k) * (ps i).eval (orderedRoot q k)) := by
    rw [Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    ring
  rw [heval_sum]
  exact Finset.sum_pos' (fun i _ => hterm_ge i) ⟨iw, Finset.mem_univ iw, hterm_pos⟩

/-- If a monic degree-`n` polynomial `P` alternates strictly in sign across `n + 1` strictly
increasing points whose interior `n - 1` points are the ordered roots of a real-rooted polynomial
`q` of degree `n - 1`, then `P` is real-rooted and `q` interlaces `P`. -/
private theorem isRealRooted_and_interlaces_of_sign_alternation {P q : Polynomial ℝ} {n : ℕ}
    (hP_monic : P.Monic) (hP_deg : P.natDegree = n)
    (hq_real : IsRealRooted q) (hq_deg : q.natDegree + 1 = n)
    {pts : Fin (n + 1) → ℝ} (hpts_strict : StrictMono pts)
    (hpts_mid : ∀ k (hk : k < q.natDegree), pts ⟨k + 1, by omega⟩ = orderedRoot q k)
    (hpts_sign : ∀ m : Fin (n + 1), 0 < (-1 : ℝ) ^ (n - m.val) * P.eval (pts m)) :
    IsRealRooted P ∧ Interlaces q P := by
  have hex_root : ∀ j : Fin n, ∃ ξ ∈ Set.Ioo (pts j.castSucc) (pts j.succ), P.eval ξ = 0 := by
    intro j
    have hs1 := hpts_sign j.castSucc
    have hs2 := hpts_sign j.succ
    rw [show n - j.castSucc.val = (n - j.succ.val) + 1 by fin_index, pow_succ, mul_assoc] at hs1
    have hprod_neg : P.eval (pts j.castSucc) * P.eval (pts j.succ) < 0 := by
      have hsq : ((-1 : ℝ) ^ (n - j.succ.val)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hmul := mul_pos hs1 hs2
      rw [show ((-1 : ℝ) ^ (n - j.succ.val) * (-1 * P.eval (pts j.castSucc))) *
          ((-1 : ℝ) ^ (n - j.succ.val) * P.eval (pts j.succ)) =
          ((-1 : ℝ) ^ (n - j.succ.val)) ^ 2 * -(P.eval (pts j.castSucc) * P.eval (pts j.succ))
          by ring, hsq, one_mul] at hmul
      linarith
    exact Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg
      (hpts_strict Fin.castSucc_lt_succ) hprod_neg
  choose ξ hξ_mem hξ_zero using hex_root
  have hξ_strict : StrictMono ξ := fun i j hij =>
    (hξ_mem i).right.trans
      (lt_of_le_of_lt (hpts_strict.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hij)))
        (hξ_mem j).left)
  have hP_roots_eq : P.roots = Multiset.ofList (List.ofFn ξ) := by
    have hnd : (List.ofFn ξ).Nodup := List.nodup_ofFn.mpr hξ_strict.injective
    have hsub : Multiset.ofList (List.ofFn ξ) ≤ P.roots := (Multiset.le_iff_count).mpr fun a => by
      by_cases ha : a ∈ List.ofFn ξ
      · rw [Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr hnd) (Multiset.mem_coe.mpr ha)]
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact Multiset.one_le_count_iff_mem.mpr
          ((Polynomial.mem_roots hP_monic.ne_zero).mpr (hξ_zero j))
      · rw [Multiset.count_eq_zero.mpr (by simpa using ha)]
        exact Nat.zero_le _
    have hcard_le : P.roots.card ≤ n := hP_deg ▸ Polynomial.card_roots' P
    exact (Multiset.eq_of_le_of_card_le hsub (by simp [List.length_ofFn, hcard_le])).symm
  have hP_real : IsRealRooted P := ⟨hP_monic, by
    rw [hP_roots_eq, Multiset.coe_card, List.length_ofFn, hP_deg]⟩
  have hP_ord : orderedRoots P = List.ofFn ξ := by
    have hperm : (orderedRoots P).Perm (List.ofFn ξ) := by
      rw [← Multiset.coe_eq_coe, orderedRoots, Multiset.sort_eq, hP_roots_eq]
    have hpair : (List.ofFn ξ).Pairwise (· ≤ ·) := List.pairwise_iff_getElem.mpr fun i j _ _ hij =>
      by simpa only [List.getElem_ofFn] using (hξ_strict (Fin.mk_lt_mk.mpr hij)).le
    exact list_eq_of_perm_pairwise hperm (Multiset.pairwise_sort _ _) hpair
  refine ⟨hP_real, hq_real, hP_real, by omega, fun k hk => ?_⟩
  rw [orderedRoot_of_orderedRoots_eq_ofFn hP_ord (by omega),
    orderedRoot_of_orderedRoots_eq_ofFn hP_ord (by omega), ← hpts_mid k hk]
  exact ⟨(hξ_mem ⟨k, by omega⟩).right.le, (hξ_mem ⟨k + 1, by omega⟩).left.le⟩

/-- If a monic degree-`n` polynomial `P` strictly alternates sign
(`0 < (-1) ^ (q.natDegree - k) * P.eval (orderedRoot q k)`) at the ordered roots of a
real-rooted degree-`(n - 1)` polynomial `q`, then `P` is real-rooted and `q` interlaces `P`. -/
theorem isRealRooted_and_interlaces_of_root_sign_alternation {P q : Polynomial ℝ} {n : ℕ}
    (hP_monic : P.Monic) (hP_deg : P.natDegree = n)
    (hq_real : IsRealRooted q) (hq_deg : q.natDegree + 1 = n)
    (hsign : ∀ k < q.natDegree,
      0 < (-1 : ℝ) ^ (q.natDegree - k) * P.eval (orderedRoot q k)) :
    IsRealRooted P ∧ Interlaces q P := by
  have hstrict : ∀ k, k + 1 < q.natDegree → orderedRoot q k < orderedRoot q (k + 1) := by
    intro k hk
    refine lt_of_le_of_ne (orderedRoot_mono hq_real (Nat.le_succ k) hk) fun heq => ?_
    have h1 := hsign k (by omega)
    have h2 := hsign (k + 1) hk
    rw [heq, show q.natDegree - k = (q.natDegree - (k + 1)) + 1 by omega, pow_succ,
      mul_neg_one, neg_mul] at h1
    linarith
  by_cases hq0 : q.natDegree = 0
  · have hP_real := isRealRooted_of_monic_natDegree_one hP_monic (by omega)
    exact ⟨hP_real, hq_real, hP_real, hq_deg.trans hP_deg.symm, fun k hk => by omega⟩
  · obtain ⟨U, hU_gt, hU_pos⟩ :=
      (exists_monic_eval_sign_large hP_monic hP_deg (orderedRoot q (q.natDegree - 1))).left
    obtain ⟨L₀, hL₀_lt, hL₀_pos⟩ :=
      (exists_monic_eval_sign_large hP_monic hP_deg (orderedRoot q 0)).right
    let pts : Fin (n + 1) → ℝ := fun m =>
      if m.val = 0 then L₀ else if m.val < n then orderedRoot q (m.val - 1) else U
    have hpts_strict : StrictMono pts := Fin.strictMono_iff_lt_succ.mpr fun m => by
      simp only [pts, Fin.val_castSucc, Fin.val_succ, m.isLt, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      split_ifs with hm0 hm1
      · simpa only [hm0, Nat.zero_add, Nat.sub_self] using hL₀_lt
      · omega
      · simpa only [show m.val + 1 - 1 = (m.val - 1) + 1 by omega] using
          hstrict (m.val - 1) (by omega)
      · simpa only [show m.val - 1 = q.natDegree - 1 by omega] using hU_gt
    have hpts_sign : ∀ m : Fin (n + 1), 0 < (-1 : ℝ) ^ (n - m.val) * P.eval (pts m) := fun m => by
      dsimp only [pts]
      split_ifs with hm0 hmn
      · simpa only [hm0, Nat.sub_zero] using hL₀_pos
      · simpa only [show n - m.val = q.natDegree - (m.val - 1) by omega] using
          hsign (m.val - 1) (by omega)
      · simpa only [show n - m.val = 0 by omega, pow_zero, one_mul] using hU_pos
    exact isRealRooted_and_interlaces_of_sign_alternation hP_monic hP_deg hq_real hq_deg
      hpts_strict (fun k hk => by simp [pts, show k + 1 < n by omega]) hpts_sign

private theorem isRealRooted_and_interlaces_sum_pos_shared_root {ι : Type*} [Fintype ι] {n : ℕ}
    {ps : ι → Polynomial ℝ} {α : ι → ℝ} {q : Polynomial ℝ}
    (hq_real : IsRealRooted q)
    (hps : ∀ i, IsRealRooted (ps i) ∧ (ps i).natDegree = n)
    (hq : ∀ i, Interlaces q (ps i))
    {k₀ : ℕ} (hk₀ : k₀ < q.natDegree) (hroots_all : ∀ i, (ps i).IsRoot (orderedRoot q k₀))
    (ih_step : ∀ {ps' : ι → Polynomial ℝ} {q' : Polynomial ℝ},
      (∀ i, IsRealRooted (ps' i) ∧ (ps' i).natDegree = n - 1) →
      (∀ i, Interlaces q' (ps' i)) →
      IsRealRooted (∑ i, Polynomial.C (α i) * ps' i) ∧
        Interlaces q' (∑ i, Polynomial.C (α i) * ps' i)) :
    IsRealRooted (∑ i, Polynomial.C (α i) * ps i) ∧
      Interlaces q (∑ i, Polynomial.C (α i) * ps i) := by
  set r := orderedRoot q k₀
  have hr_q : q.IsRoot r :=
    (Polynomial.mem_roots hq_real.left.ne_zero).mp (mem_roots_orderedRoot hq_real hk₀)
  obtain ⟨q', hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr_q
  have hps_dvd : ∀ i, ∃ p', ps i = (Polynomial.X - Polynomial.C r) * p' ∧ p'.Monic := fun i => by
    obtain ⟨p', hp'_eq⟩ := Polynomial.dvd_iff_isRoot.mpr (hroots_all i)
    exact ⟨p', hp'_eq, (Polynomial.monic_X_sub_C r).of_mul_monic_left (hp'_eq ▸ (hps i).left.left)⟩
  choose ps' hps'_eq hps'_monic using hps_dvd
  have hps'_real : ∀ i, IsRealRooted (ps' i) ∧ (ps' i).natDegree = n - 1 := fun i => by
    have hreal' := (isRealRooted_of_dvd (hps i).left (hps'_monic i)
      ⟨Polynomial.X - Polynomial.C r, by rw [mul_comm, ← hps'_eq i]⟩).left
    have hdeg' : (ps' i).natDegree = n - 1 := by
      have hd := (hps i).right
      rw [hps'_eq i, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r).ne_zero
        (hps'_monic i).ne_zero, Polynomial.natDegree_X_sub_C] at hd
      omega
    exact ⟨hreal', hdeg'⟩
  have hq'_inter : ∀ i, Interlaces q' (ps' i) := fun i =>
    interlaces_of_mul_X_sub_C r (by rw [← hq_eq, ← hps'_eq i]; exact hq i)
  obtain ⟨hP'_real, hq'_P'⟩ := ih_step hps'_real hq'_inter
  have hP_eq : ∑ i, Polynomial.C (α i) * ps i =
      (Polynomial.X - Polynomial.C r) * ∑ i, Polynomial.C (α i) * ps' i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hps'_eq i]
    ring
  rw [hP_eq]
  refine ⟨isRealRooted_mul (isRealRooted_X_sub_C r) hP'_real, ?_⟩
  rw [hq_eq]
  exact interlaces_mul_X_sub_C hq'_P' r

private theorem isRealRooted_and_interlaces_sum_pos :
    ∀ n : ℕ, ∀ {ι : Type*} [Fintype ι] {ps : ι → Polynomial ℝ} {α : ι → ℝ},
      (∀ i, 0 < α i) → ∑ i, α i = 1 →
      (∀ i, IsRealRooted (ps i) ∧ (ps i).natDegree = n) →
      (∀ q : Polynomial ℝ, (∀ i, Interlaces q (ps i)) →
        IsRealRooted (∑ i, Polynomial.C (α i) * ps i) ∧
        Interlaces q (∑ i, Polynomial.C (α i) * ps i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ ps α hα_pos hα_sum hps q hq
    set P : Polynomial ℝ := ∑ i, Polynomial.C (α i) * ps i
    obtain ⟨hP_monic, hP_deg⟩ := convex_monic_and_natDegree
      (fun i => (hps i).left.left) (fun i => (hps i).right) hα_sum
    have hnonempty : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at hα_sum
    obtain ⟨i₀⟩ := hnonempty
    have hq_real : IsRealRooted q := (hq i₀).left
    have hq_deg : q.natDegree + 1 = n := (hps i₀).right ▸ (hq i₀).right.right.left
    by_cases hn1 : n = 1
    · have hP_real := isRealRooted_of_monic_natDegree_one hP_monic (hP_deg.trans hn1)
      exact ⟨hP_real, hq_real, hP_real, hq_deg.trans hP_deg.symm, fun k hk => by exfalso; omega⟩
    · by_cases hshared : ∃ k < q.natDegree, ∀ i, (ps i).IsRoot (orderedRoot q k)
      · obtain ⟨k₀, hk₀, hroots_all⟩ := hshared
        exact isRealRooted_and_interlaces_sum_pos_shared_root hq_real hps hq hk₀ hroots_all
          fun hps' hq' => ih (n - 1) (by omega) hα_pos hα_sum hps' _ hq'
      · push Not at hshared
        exact isRealRooted_and_interlaces_of_root_sign_alternation hP_monic hP_deg hq_real hq_deg
          (fun k hk => by
            rw [show q.natDegree - k = n - 1 - k by omega]
            exact eval_sign_pos_sum_at_interlacer_root hα_pos hps hq hshared (by omega) (by omega))

private theorem isRealRooted_and_interlaces_convex {ι : Type*} [Fintype ι] {n : ℕ}
    {ps : ι → Polynomial ℝ} (hci : HasCommonInterlacer ps)
    (hdeg : ∀ i, (ps i).natDegree = n)
    {α : ι → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1) :
    IsRealRooted (∑ i, Polynomial.C (α i) * ps i) ∧
    (∀ q : Polynomial ℝ, (∀ i, Interlaces q (ps i)) →
      Interlaces q (∑ i, Polynomial.C (α i) * ps i)) := by
  let S : Finset ι := Finset.univ.filter fun i => 0 < α i
  have hS_sum : ∑ i : S, α i.val = 1 :=
    (Finset.sum_coe_sort S α).trans <|
      (Finset.sum_filter_of_ne fun i _ hi => (hα_nonneg i).lt_of_ne' hi).trans hα_sum
  have hP_eq : ∑ i, Polynomial.C (α i) * ps i = ∑ i : S, Polynomial.C (α i.val) * ps i.val :=
    (Finset.sum_coe_sort S fun i => Polynomial.C (α i) * ps i).symm ▸
      (Finset.sum_filter_of_ne fun i _ hi =>
        (hα_nonneg i).lt_of_ne' fun h0 => hi (by simp [h0])).symm
  have hS_pos : ∀ i : S, 0 < α i.val := fun i => (Finset.mem_filter.mp i.property).right
  have hnonempty_S : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hS_sum
  obtain ⟨m, hmd, hq_ex⟩ := hci
  have hmn : m = n := by
    obtain ⟨i₀⟩ := hnonempty_S
    exact (hmd i₀.val).right.symm.trans (hdeg i₀.val)
  subst hmn
  by_cases hn0 : m = 0
  · subst hn0
    have hps1 : ∀ i, ps i = 1 := fun i =>
      Polynomial.eq_one_of_monic_natDegree_zero (hmd i).left.left (hdeg i)
    have hP1 : ∑ i, Polynomial.C (α i) * ps i = 1 := by
      simp [hps1, ← map_sum, hα_sum]
    rw [hP1]
    refine ⟨isRealRooted_one, fun q hq => ?_⟩
    obtain ⟨i₀⟩ := hnonempty_S
    have := (hq i₀.val).right.right.left
    rw [hdeg i₀.val] at this
    omega
  · obtain ⟨q₀, hq₀⟩ := hq_ex (by omega)
    have hbase := isRealRooted_and_interlaces_sum_pos m hS_pos hS_sum
      (fun i : S => ⟨(hmd i.val).left, hdeg i.val⟩)
    rw [hP_eq]
    exact ⟨(hbase q₀ fun i => hq₀ i.val).left, fun q hq => (hbase q fun i => hq i.val).right⟩

private theorem tendsto_eval_prod_X_sub_C {n : ℕ}
    {f : ℕ → Fin n → ℝ} {g : Fin n → ℝ}
    (htend : Filter.Tendsto f Filter.atTop (nhds g)) (x : ℝ) :
    Filter.Tendsto (fun k => (∏ i : Fin n, (Polynomial.X - Polynomial.C (f k i))).eval x)
      Filter.atTop (nhds ((∏ i : Fin n, (Polynomial.X - Polynomial.C (g i))).eval x)) := by
  simpa [Polynomial.eval_prod] using
    tendsto_finsetProd Finset.univ fun i _ => tendsto_const_nhds.sub ((tendsto_pi_nhds.mp htend) i)

private theorem convex_pair_monic_and_natDegree {p₀ p₁ : Polynomial ℝ} {n : ℕ}
    (hm₀ : p₀.Monic) (hm₁ : p₁.Monic) (hd₀ : p₀.natDegree = n) (hd₁ : p₁.natDegree = n) (t : ℝ) :
    (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).Monic ∧
    (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).natDegree = n := by
  have hpair := convex_monic_and_natDegree (ι := Bool) (n := n)
    (ps := fun b => if b then p₁ else p₀)
    (fun b => by cases b <;> assumption)
    (fun b => by cases b <;> assumption)
    (α := fun b => if b then t else 1 - t)
    (by simp)
  simpa [Fintype.sum_bool, add_comm] using hpair

private theorem abs_root_le_of_convex_pair {p₀ p₁ : Polynomial ℝ} {n : ℕ}
    (hm₀ : p₀.Monic) (hm₁ : p₁.Monic) (hd₀ : p₀.natDegree = n) (hd₁ : p₁.natDegree = n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots) :
    |r| ≤ 1 + ∑ i ∈ Finset.range n, (|p₀.coeff i| + |p₁.coeff i|) := by
  obtain ⟨hmt, hdt⟩ := convex_pair_monic_and_natDegree hm₀ hm₁ hd₀ hd₁ t
  have hcb : |r| < ((Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).cauchyBound : ℝ) :=
    Real.norm_eq_abs r ▸ ((Polynomial.mem_roots hmt.ne_zero).mp hr).norm_lt_cauchyBound hmt.ne_zero
  refine hcb.le.trans ?_
  rw [Polynomial.cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnNorm,
    hmt.leadingCoeff, norm_one, div_one, hdt, add_comm]
  refine add_le_add_right ?_ 1
  have hsup_le : (Finset.range n).sup (fun i =>
      ‖(Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).coeff i‖₊) ≤
      ⟨∑ i ∈ Finset.range n, (|p₀.coeff i| + |p₁.coeff i|),
        Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)⟩ :=
    Finset.sup_le fun i hi => by
      change |(Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).coeff i| ≤ _
      have hterm : |(Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).coeff i| ≤
          |p₀.coeff i| + |p₁.coeff i| := by
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        have h1 := abs_add_le ((1 - t) * p₀.coeff i) (t * p₁.coeff i)
        rw [abs_mul (1 - t), abs_mul t, abs_of_nonneg (sub_nonneg.mpr ht.right),
          abs_of_nonneg ht.left] at h1
        nlinarith [abs_nonneg (p₀.coeff i), abs_nonneg (p₁.coeff i), ht.left, ht.right]
      exact hterm.trans (Finset.single_le_sum (f := fun j => |p₀.coeff j| + |p₁.coeff j|)
        (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hi)
  exact_mod_cast hsup_le

private theorem orderedRoot_eq_of_tendsto_convex_pair {p₀ p₁ : Polynomial ℝ} {n : ℕ}
    {s : ℕ → ℝ} {t : ℝ} {f : ℕ → Fin n → ℝ} {g : Fin n → ℝ}
    (hs_tend : Filter.Tendsto s Filter.atTop (nhds t))
    (hf_tend : Filter.Tendsto f Filter.atTop (nhds g))
    (hf_mono : ∀ m, Monotone (f m))
    (hf_prod : ∀ m, Polynomial.C (1 - s m) * p₀ + Polynomial.C (s m) * p₁ =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (f m j)))
    {k : ℕ} (hk : k < n) :
    orderedRoot (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁) k = g ⟨k, hk⟩ := by
  have hg_mono : Monotone g := fun i j hij =>
    le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp hf_tend) i) ((tendsto_pi_nhds.mp hf_tend) j)
      (Filter.Eventually.of_forall fun m => hf_mono m hij)
  have hpoly_eq : Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁ =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (g j)) := by
    apply Polynomial.funext
    intro x
    have hlhs : Filter.Tendsto
        (fun m => (Polynomial.C (1 - s m) * p₀ + Polynomial.C (s m) * p₁).eval x)
        Filter.atTop (nhds ((Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).eval x)) := by
      have h1 : Filter.Tendsto (fun m => (1 - s m) * p₀.eval x + s m * p₁.eval x)
          Filter.atTop (nhds ((1 - t) * p₀.eval x + t * p₁.eval x)) :=
        ((tendsto_const_nhds.sub hs_tend).mul tendsto_const_nhds).add
          (hs_tend.mul tendsto_const_nhds)
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using h1
    have hrhs := tendsto_eval_prod_X_sub_C hf_tend x
    have heq_fn :
        (fun m => (Polynomial.C (1 - s m) * p₀ + Polynomial.C (s m) * p₁).eval x) =
        (fun m => (∏ j : Fin n, (Polynomial.X - Polynomial.C (f m j))).eval x) :=
      funext fun m => by rw [hf_prod m]
    rw [heq_fn] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  exact orderedRoot_of_orderedRoots_eq_ofFn
    (hpoly_eq ▸ orderedRoots_prod_X_sub_C_of_monotone hg_mono) hk

private theorem continuousOn_orderedRoot_convex {p₀ p₁ : Polynomial ℝ} {n : ℕ}
    (hm₀ : p₀.Monic) (hm₁ : p₁.Monic) (hd₀ : p₀.natDegree = n) (hd₁ : p₁.natDegree = n)
    (hreal : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsRealRooted (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁))
    {k : ℕ} (hk : k < n) :
    ContinuousOn (fun t => orderedRoot (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁) k)
      (Set.Icc (0 : ℝ) 1) := by
  let R : ℝ := 1 + ∑ i ∈ Finset.range n, (|p₀.coeff i| + |p₁.coeff i|)
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  by_contra hnot
  push Not at hnot
  have hseq : ∀ m : ℕ, ∃ s ∈ Set.Icc (0 : ℝ) 1,
      dist s t < 1 / ((m : ℝ) + 1) ∧
      ε ≤ dist (orderedRoot (Polynomial.C (1 - s) * p₀ + Polynomial.C s * p₁) k)
        (orderedRoot (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁) k) := fun m =>
    hnot (1 / ((m : ℝ) + 1)) (by positivity)
  choose s hs_mem hs_dist hs_far using hseq
  have hs_tend : Filter.Tendsto s Filter.atTop (nhds t) := Metric.tendsto_atTop.mpr fun δ hδ => by
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
    refine ⟨K, fun m hm => (hs_dist m).trans ((div_lt_iff₀ (by positivity)).mpr ?_)⟩
    have hK' : 1 / δ < (m : ℝ) + 1 :=
      lt_of_lt_of_le hK (by exact_mod_cast (by omega : K ≤ m + 1))
    linarith [(div_lt_iff₀ hδ).mp hK']
  let f : ℕ → Fin n → ℝ := fun m j =>
    orderedRoot (Polynomial.C (1 - s m) * p₀ + Polynomial.C (s m) * p₁) j.val
  have hf_mono : ∀ m, Monotone (f m) := fun m i j hij =>
    orderedRoot_mono (hreal (s m) (hs_mem m)) hij
      (by rw [(convex_pair_monic_and_natDegree hm₀ hm₁ hd₀ hd₁ (s m)).right]; exact j.isLt)
  have hf_prod : ∀ m, Polynomial.C (1 - s m) * p₀ + Polynomial.C (s m) * p₁ =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (f m j)) := fun m => by
    have hdm := (convex_pair_monic_and_natDegree hm₀ hm₁ hd₀ hd₁ (s m)).right
    conv_lhs => rw [monic_eq_prod_orderedRoot (hreal (s m) (hs_mem m))]
    exact Finset.prod_equiv (finCongr hdm) (fun _ => by simp) (fun _ _ => rfl)
  have hf_mem : ∀ m : ℕ, f m ∈ Set.pi Set.univ fun _ : Fin n => Set.Icc (-R) R := fun m j _ =>
    abs_le.mp (abs_root_le_of_convex_pair hm₀ hm₁ hd₀ hd₁ (hs_mem m)
      (mem_roots_orderedRoot (hreal (s m) (hs_mem m))
        (by rw [(convex_pair_monic_and_natDegree hm₀ hm₁ hd₀ hd₁ (s m)).right]; exact j.isLt)))
  obtain ⟨g, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := -R) (b := R)).tendsto_subseq hf_mem
  have hord_t : orderedRoot (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁) k = g ⟨k, hk⟩ :=
    orderedRoot_eq_of_tendsto_convex_pair (hs_tend.comp hφ_mono.tendsto_atTop) hφ_tend
      (fun m => hf_mono (φ m)) (fun m => hf_prod (φ m)) hk
  have hk_tend : Filter.Tendsto
      (fun m => orderedRoot (Polynomial.C (1 - s (φ m)) * p₀ + Polynomial.C (s (φ m)) * p₁) k)
      Filter.atTop (nhds (orderedRoot (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁) k)) :=
    hord_t.symm ▸ (tendsto_pi_nhds.mp hφ_tend) ⟨k, hk⟩
  rw [Metric.tendsto_atTop] at hk_tend
  obtain ⟨K, hK⟩ := hk_tend ε hε
  linarith [hK K le_rfl, hs_far (φ K)]

private theorem wronskian_ne_zero_of_isCoprime {p₀ p₁ : Polynomial ℝ} {m : ℕ}
    (hm₀ : p₀.Monic) (hd₀ : p₀.natDegree = m) (hm_pos : 1 ≤ m) (hcop : IsCoprime p₀ p₁) :
    p₀ * Polynomial.derivative p₁ - Polynomial.derivative p₀ * p₁ ≠ 0 := by
  intro hW0
  have heq : p₀ * Polynomial.derivative p₁ = Polynomial.derivative p₀ * p₁ := sub_eq_zero.mp hW0
  have hdvd : p₀ ∣ Polynomial.derivative p₀ :=
    hcop.dvd_of_dvd_mul_right ⟨Polynomial.derivative p₁, by rw [← heq]⟩
  have hderiv_ne : Polynomial.derivative p₀ ≠ 0 := fun hd0 => by
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff (m - 1)) hd0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, show m - 1 + 1 = m by omega,
      ← hd₀, hm₀.coeff_natDegree, one_mul, ← Nat.cast_add_one,
      show p₀.natDegree - 1 + 1 = m by omega] at hc
    exact Nat.cast_ne_zero.mpr (by omega) hc
  have hle := Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
  have hlt : (Polynomial.derivative p₀).natDegree < p₀.natDegree :=
    Polynomial.natDegree_derivative_lt (by omega)
  omega

private theorem wronskian_eval_eq_zero_of_double_root_convex {p₀ p₁ : Polynomial ℝ} {m k : ℕ}
    {t c : ℝ} (hrt : IsRealRooted (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁))
    (hdt : (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).natDegree = m)
    (hk : k + 1 < m)
    (h1 : orderedRoot (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁) k = c)
    (h2 : orderedRoot (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁) (k + 1) = c) :
    (p₀ * Polynomial.derivative p₁ - Polynomial.derivative p₀ * p₁).eval c = 0 := by
  set P := Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁
  let i₁ : Fin P.natDegree := ⟨k, by rw [hdt]; omega⟩
  let i₂ : Fin P.natDegree := ⟨k + 1, by rw [hdt]; exact hk⟩
  have hi_ne : i₁ ≠ i₂ := by fin_index [i₁, i₂]
  have hsq_dvd : (Polynomial.X - Polynomial.C c) ^ 2 ∣ P := by
    refine ⟨∏ j ∈ (Finset.univ : Finset (Fin P.natDegree)) \ {i₁, i₂},
      (Polynomial.X - Polynomial.C (orderedRoot P j.val)), ?_⟩
    conv_lhs => rw [monic_eq_prod_orderedRoot hrt]
    rw [← Finset.prod_sdiff (Finset.subset_univ {i₁, i₂}), Finset.prod_pair hi_ne, mul_comm, sq]
    have hi1 : orderedRoot P i₁.val = c := h1
    have hi2 : orderedRoot P i₂.val = c := h2
    rw [hi1, hi2]
  obtain ⟨hrem, hrem_eq⟩ := hsq_dvd
  have hP_zero : P.eval c = 0 := by simp [hrem_eq]
  have hderiv_zero : (Polynomial.derivative P).eval c = 0 := by
    simp [hrem_eq, sq, mul_assoc, Polynomial.derivative_mul]
  have he1 : (1 - t) * p₀.eval c + t * p₁.eval c = 0 := by simpa [P] using hP_zero
  have he2 : (1 - t) * (Polynomial.derivative p₀).eval c +
      t * (Polynomial.derivative p₁).eval c = 0 := by
    have hdP : Polynomial.derivative P =
        Polynomial.C (1 - t) * Polynomial.derivative p₀ +
        Polynomial.C t * Polynomial.derivative p₁ := by simp [P]
    simpa [hdP] using hderiv_zero
  have hW_eval : (p₀ * Polynomial.derivative p₁ - Polynomial.derivative p₀ * p₁).eval c =
      ((Polynomial.derivative p₁).eval c - (Polynomial.derivative p₀).eval c) *
        ((1 - t) * p₀.eval c + t * p₁.eval c) +
      (p₀.eval c - p₁.eval c) *
        ((1 - t) * (Polynomial.derivative p₀).eval c + t * (Polynomial.derivative p₁).eval c) := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]
    ring
  rw [hW_eval, he1, he2]
  ring

private theorem not_coprime_of_distinct_convex_root {p₀ p₁ : Polynomial ℝ} {t₁ t₂ c : ℝ}
    (hne : t₁ ≠ t₂)
    (h1 : (Polynomial.C (1 - t₁) * p₀ + Polynomial.C t₁ * p₁).eval c = 0)
    (h2 : (Polynomial.C (1 - t₂) * p₀ + Polynomial.C t₂ * p₁).eval c = 0)
    (hcop : IsCoprime p₀ p₁) : False := by
  have he1 : (1 - t₁) * p₀.eval c + t₁ * p₁.eval c = 0 := by simpa using h1
  have he2 : (1 - t₂) * p₀.eval c + t₂ * p₁.eval c = 0 := by simpa using h2
  have hdiff : (t₁ - t₂) * (p₁.eval c - p₀.eval c) = 0 := by
    rw [show (t₁ - t₂) * (p₁.eval c - p₀.eval c) =
        ((1 - t₁) * p₀.eval c + t₁ * p₁.eval c) - ((1 - t₂) * p₀.eval c + t₂ * p₁.eval c) by ring,
      he1, he2, sub_self]
  have hp01 : p₁.eval c = p₀.eval c :=
    (mul_eq_zero.mp hdiff).elim (fun h => absurd (sub_eq_zero.mp h) hne) fun h => by linarith
  have hp₀_zero : p₀.eval c = 0 := by
    rw [hp01] at he1
    linarith
  have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit
    (hcop.isUnit_of_dvd' (Polynomial.dvd_iff_isRoot.mpr hp₀_zero)
      (Polynomial.dvd_iff_isRoot.mpr (hp01.trans hp₀_zero)))
  rw [Polynomial.natDegree_X_sub_C] at hdeg0
  omega

private theorem orderedRoot_le_succ_of_convex_coprime {p₀ p₁ : Polynomial ℝ} {m : ℕ}
    (h₀ : IsRealRooted p₀) (h₁ : IsRealRooted p₁) (hd₀ : p₀.natDegree = m) (hd₁ : p₁.natDegree = m)
    (hcop : IsCoprime p₀ p₁)
    (hconv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsRealRooted (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁))
    {k : ℕ} (hk : k + 1 < m) :
    orderedRoot p₀ k ≤ orderedRoot p₁ (k + 1) := by
  by_contra hnot
  push Not at hnot
  let W : Polynomial ℝ := p₀ * Polynomial.derivative p₁ - Polynomial.derivative p₀ * p₁
  have hW_ne : W ≠ 0 := wronskian_ne_zero_of_isCoprime h₀.left hd₀ (by omega) hcop
  obtain ⟨c, hc_mem, hc_not_root⟩ :=
    ((Set.Ioo_infinite hnot).sdiff (Finset.finite_toSet W.roots.toFinset)).nonempty
  have hWc : W.eval c ≠ 0 := fun h0 =>
    hc_not_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hW_ne).mpr h0))
  let pt : ℝ → Polynomial ℝ := fun t => Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁
  have hcont_k : ContinuousOn (fun t => orderedRoot (pt t) k) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_orderedRoot_convex h₀.left h₁.left hd₀ hd₁ hconv (by omega)
  have hcont_k1 : ContinuousOn (fun t => orderedRoot (pt t) (k + 1)) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_orderedRoot_convex h₀.left h₁.left hd₀ hd₁ hconv hk
  have hc_k : c ∈ Set.Icc (orderedRoot (pt 1) k) (orderedRoot (pt 0) k) := by
    simp only [pt, sub_zero, sub_self, map_zero, map_one, one_mul, zero_mul, add_zero, zero_add]
    exact ⟨(orderedRoot_mono h₁ (Nat.le_succ k) (by omega)).trans hc_mem.left.le, hc_mem.right.le⟩
  have hc_k1 : c ∈ Set.Icc (orderedRoot (pt 1) (k + 1)) (orderedRoot (pt 0) (k + 1)) := by
    simp only [pt, sub_zero, sub_self, map_zero, map_one, one_mul, zero_mul, add_zero, zero_add]
    exact ⟨hc_mem.left.le, hc_mem.right.le.trans (orderedRoot_mono h₀ (Nat.le_succ k) (by omega))⟩
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont_k hc_k
  obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont_k1 hc_k1
  dsimp only at ht₁_eq ht₂_eq
  by_cases ht_eq : t₁ = t₂
  · subst ht_eq
    exact hWc (wronskian_eval_eq_zero_of_double_root_convex (hconv t₁ ht₁_mem)
      (convex_pair_monic_and_natDegree h₀.left h₁.left hd₀ hd₁ t₁).right hk ht₁_eq ht₂_eq)
  · have hzero : ∀ {t : ℝ} (_ : t ∈ Set.Icc (0 : ℝ) 1) {j : ℕ} (_ : j < m),
        orderedRoot (pt t) j = c → (pt t).eval c = 0 := by
      intro t ht j hj heq
      have hrt := hconv t ht
      have hdt := (convex_pair_monic_and_natDegree h₀.left h₁.left hd₀ hd₁ t).right
      have hmem := mem_roots_orderedRoot hrt (k := j) (by rw [hdt]; exact hj)
      rw [heq] at hmem
      exact (Polynomial.mem_roots hrt.left.ne_zero).mp hmem
    exact not_coprime_of_distinct_convex_root ht_eq
      (hzero ht₁_mem (by omega) ht₁_eq) (hzero ht₂_mem hk ht₂_eq) hcop

private theorem exists_monic_gcd_coprime_factorization {p₀ p₁ : Polynomial ℝ}
    (hm₀ : p₀.Monic) (hm₁ : p₁.Monic) :
    ∃ g q₀ q₁ : Polynomial ℝ,
      g.Monic ∧ q₀.Monic ∧ q₁.Monic ∧ p₀ = g * q₀ ∧ p₁ = g * q₁ ∧ IsCoprime q₀ q₁ := by
  set g₀ := EuclideanDomain.gcd p₀ p₁ with hg₀_def
  have hg₀_ne : g₀ ≠ 0 := fun h0 =>
    hm₀.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left p₀ p₁))
  let g : Polynomial ℝ := Polynomial.C g₀.leadingCoeff⁻¹ * g₀
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne)]
  have hg_scale : g * Polynomial.C g₀.leadingCoeff = g₀ := by
    dsimp only [g]
    rw [mul_right_comm, ← map_mul,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne), map_one, one_mul]
  obtain ⟨r₀, hr₀⟩ := EuclideanDomain.gcd_dvd_left p₀ p₁
  obtain ⟨r₁, hr₁⟩ := EuclideanDomain.gcd_dvd_right p₀ p₁
  set q₀ := Polynomial.C g₀.leadingCoeff * r₀
  set q₁ := Polynomial.C g₀.leadingCoeff * r₁
  have hq₀_eq : p₀ = g * q₀ := by rw [hr₀, ← hg₀_def, ← hg_scale, mul_assoc]
  have hq₁_eq : p₁ = g * q₁ := by rw [hr₁, ← hg₀_def, ← hg_scale, mul_assoc]
  refine ⟨g, q₀, q₁, hg_monic, hg_monic.of_mul_monic_left (hq₀_eq ▸ hm₀),
    hg_monic.of_mul_monic_left (hq₁_eq ▸ hm₁), hq₀_eq, hq₁_eq,
    Polynomial.C g₀.leadingCoeff⁻¹ * EuclideanDomain.gcdA p₀ p₁,
    Polynomial.C g₀.leadingCoeff⁻¹ * EuclideanDomain.gcdB p₀ p₁,
    mul_left_cancel₀ hg_monic.ne_zero ?_⟩
  have hbez : g₀ = g * q₀ * EuclideanDomain.gcdA p₀ p₁ + g * q₁ * EuclideanDomain.gcdB p₀ p₁ := by
    rw [← hq₀_eq, ← hq₁_eq]
    exact EuclideanDomain.gcd_eq_gcd_ab p₀ p₁
  rw [mul_one]
  change g * (Polynomial.C g₀.leadingCoeff⁻¹ * EuclideanDomain.gcdA p₀ p₁ * q₀ +
      Polynomial.C g₀.leadingCoeff⁻¹ * EuclideanDomain.gcdB p₀ p₁ * q₁) =
    Polynomial.C g₀.leadingCoeff⁻¹ * g₀
  rw [hbez]
  ring

private theorem orderedRoot_le_succ_of_convex_pair {p₀ p₁ : Polynomial ℝ} {n : ℕ}
    (h₀ : IsRealRooted p₀) (h₁ : IsRealRooted p₁) (hd₀ : p₀.natDegree = n) (hd₁ : p₁.natDegree = n)
    (hconv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsRealRooted (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁)) :
    ∀ k : ℕ, k + 1 < n → orderedRoot p₀ k ≤ orderedRoot p₁ (k + 1) := by
  obtain ⟨g, q₀, q₁, hg_monic, hq₀_monic, hq₁_monic, hq₀_eq, hq₁_eq, hcop⟩ :=
    exists_monic_gcd_coprime_factorization h₀.left h₁.left
  have hq₀_real := (isRealRooted_of_dvd h₀ hq₀_monic ⟨g, by rw [mul_comm, ← hq₀_eq]⟩).left
  have hq₁_real := (isRealRooted_of_dvd h₁ hq₁_monic ⟨g, by rw [mul_comm, ← hq₁_eq]⟩).left
  have hqd₀ : q₀.natDegree = n - g.natDegree := by
    have := hd₀
    rw [hq₀_eq, Polynomial.natDegree_mul hg_monic.ne_zero hq₀_monic.ne_zero] at this
    omega
  have hqd₁ : q₁.natDegree = n - g.natDegree := by
    have := hd₁
    rw [hq₁_eq, Polynomial.natDegree_mul hg_monic.ne_zero hq₁_monic.ne_zero] at this
    omega
  have hconv_q : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsRealRooted (Polynomial.C (1 - t) * q₀ + Polynomial.C t * q₁) := fun t ht => by
    obtain ⟨hm_qt, _⟩ := convex_pair_monic_and_natDegree hq₀_monic hq₁_monic hqd₀ hqd₁ t
    have hdvd_t : Polynomial.C (1 - t) * q₀ + Polynomial.C t * q₁ ∣
        Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁ :=
      ⟨g, by rw [hq₀_eq, hq₁_eq]; ring⟩
    exact (isRealRooted_of_dvd (hconv t ht) hm_qt hdvd_t).left
  have hord_q : ∀ k, k + 1 < n - g.natDegree → orderedRoot q₀ k ≤ orderedRoot q₁ (k + 1) :=
    fun k hk => orderedRoot_le_succ_of_convex_coprime hq₀_real hq₁_real hqd₀ hqd₁ hcop hconv_q hk
  have hcnt_q := (forall_orderedRoot_le_succ_iff_countRootsLe hq₀_real hq₁_real hqd₀ hqd₁).mp hord_q
  rw [forall_orderedRoot_le_succ_iff_countRootsLe h₀ h₁ hd₀ hd₁]
  intro x
  have hc0 : countRootsLe p₀ x = countRootsLe g x + countRootsLe q₀ x := by
    rw [hq₀_eq, countRootsLe_mul (hq₀_eq ▸ h₀.left.ne_zero) x]
  have hc1 : countRootsLe p₁ x = countRootsLe g x + countRootsLe q₁ x := by
    rw [hq₁_eq, countRootsLe_mul (hq₁_eq ▸ h₁.left.ne_zero) x]
  have := hcnt_q x
  omega

/-- Common interlacing holds iff every positive nonnegative-weight combination is real-rooted
([Fell1980]; [ChudnovskySeymour2007], Theorem 3.6; [MarcusSpielmanSrivastava2015], Section 4,
Lemma 4.2). -/
theorem hasCommonInterlacer_iff_convex_isRealRooted {ι : Type*} [Fintype ι]
    {n : ℕ} (ps : ι → Polynomial ℝ) (hdeg : ∀ i, (ps i).natDegree = n) :
    HasCommonInterlacer ps ↔
      ∀ α : ι → ℝ, (∀ i, 0 ≤ α i) → 0 < ∑ i, α i →
        IsRealRooted (Polynomial.C (∑ i, α i)⁻¹ * ∑ i, Polynomial.C (α i) * ps i) := by
  constructor
  · intro hci α hα_nonneg hα_pos
    let β : ι → ℝ := fun i => (∑ j, α j)⁻¹ * α i
    have hβ_nonneg : ∀ i, 0 ≤ β i := fun i => mul_nonneg (inv_nonneg.mpr hα_pos.le) (hα_nonneg i)
    have hβ_sum : ∑ i, β i = 1 := by
      simp only [β, ← Finset.mul_sum, inv_mul_cancel₀ hα_pos.ne']
    have heq : Polynomial.C (∑ i, α i)⁻¹ * ∑ i, Polynomial.C (α i) * ps i =
        ∑ i, Polynomial.C (β i) * ps i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [β, map_mul, mul_assoc]
    rw [heq]
    exact (isRealRooted_and_interlaces_convex hci hdeg hβ_nonneg hβ_sum).left
  · intro hconv
    have hreal : ∀ i, IsRealRooted (ps i) := fun i => by
      classical
      let α : ι → ℝ := fun u => if u = i then 1 else 0
      have hα_sum : ∑ u, α u = 1 := by simp [α]
      have hpoly : Polynomial.C (∑ u, α u)⁻¹ * ∑ u, Polynomial.C (α u) * ps u = ps i := by
        simp [α, hα_sum]
      exact hpoly ▸ hconv α (fun u => by simp only [α]; split_ifs <;> norm_num) (by linarith)
    rw [hasCommonInterlacer_iff_orderedRoot_le ps hreal hdeg]
    intro i j k hk
    by_cases hij : i = j
    · subst hij
      exact orderedRoot_mono (hreal i) (Nat.le_succ k) (by rw [hdeg i]; exact hk)
    · refine orderedRoot_le_succ_of_convex_pair (hreal i) (hreal j) (hdeg i) (hdeg j) ?_ k hk
      intro t ht
      classical
      let α : ι → ℝ := fun u => if u = i then 1 - t else if u = j then t else 0
      have hα_sum : ∑ u, α u = 1 := by
        rw [Fintype.sum_eq_add i j hij fun u h => by simp [α, h.left, h.right]]
        simp [α, Ne.symm hij]
      have hpoly : Polynomial.C (∑ u, α u)⁻¹ * ∑ u, Polynomial.C (α u) * ps u =
          Polynomial.C (1 - t) * ps i + Polynomial.C t * ps j := by
        rw [hα_sum, inv_one, map_one, one_mul,
          Fintype.sum_eq_add i j hij fun u h => by simp [α, h.left, h.right]]
        simp [α, Ne.symm hij]
      exact hpoly ▸ hconv α (fun u => by simp only [α]; split_ifs <;> linarith [ht.left, ht.right])
        (by linarith)

private theorem eval_convex_eq_sum_pos_support {ι : Type*} [Fintype ι]
    {ps : ι → Polynomial ℝ} {α : ι → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i) (x : ℝ) :
    (∑ j, Polynomial.C (α j) * ps j).eval x =
      ∑ i ∈ Finset.univ.filter (fun i => 0 < α i), α i * (ps i).eval x := by
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  exact (Finset.sum_filter_of_ne fun i _ hi =>
    (hα_nonneg i).lt_of_ne' fun h0 => hi (by rw [h0, zero_mul])).symm

private theorem eval_sign_pair_of_interlaces {m k : ℕ} {p r q : Polynomial ℝ} {x : ℝ}
    (hp : IsRealRooted p) (hdp : p.natDegree = m)
    (hr : IsRealRooted r) (hdr : r.natDegree = m)
    (hqp : Interlaces q p) (hqr : Interlaces q r) (hk : k < m)
    (hpx : orderedRoot p k < x) (hxr : x < orderedRoot r k) :
    0 < (-1 : ℝ) ^ (m - (k + 1)) * p.eval x ∧ 0 < (-1 : ℝ) ^ (m - k) * r.eval x := by
  have hq_deg : q.natDegree = m - 1 := by
    have := hqp.right.right.left
    omega
  refine ⟨eval_sign_pos_of_orderedRoot hp hdp (fun j hj => ?_) (fun j hj1 hj2 => ?_),
    eval_sign_pos_of_orderedRoot hr hdr (fun j hj => ?_) (fun j hj1 hj2 => ?_)⟩
  · exact (orderedRoot_mono hp (by omega) (by rw [hdp]; exact hk)).trans_lt hpx
  · have h1 := hqr.right.right.right k (by omega)
    have h2 := hqp.right.right.right k (by omega)
    have h3 := orderedRoot_mono hp hj1 (by rw [hdp]; exact hj2)
    linarith
  · have h1 := hqr.right.right.right (k - 1) (by omega)
    have h2 := hqp.right.right.right (k - 1) (by omega)
    have h3 := orderedRoot_mono hr (by omega : j ≤ k - 1) (by rw [hdr]; omega)
    rw [show k - 1 + 1 = k by omega] at h2
    linarith
  · exact hxr.trans_le (orderedRoot_mono hr hj1 (by rw [hdr]; exact hj2))

private theorem eval_convex_sign_pos {ι : Type*} [Fintype ι] {ps : ι → Polynomial ℝ} {α : ι → ℝ}
    {x : ℝ} {e : ℕ} (hα_nonneg : ∀ i, 0 ≤ α i)
    (hS_ne : (Finset.univ.filter fun i => 0 < α i).Nonempty)
    (hps : ∀ i ∈ Finset.univ.filter fun i => 0 < α i, 0 < (-1 : ℝ) ^ e * (ps i).eval x) :
    0 < (-1 : ℝ) ^ e * (∑ j, Polynomial.C (α j) * ps j).eval x := by
  rw [eval_convex_eq_sum_pos_support hα_nonneg, Finset.mul_sum]
  refine Finset.sum_pos (fun i hi => ?_) hS_ne
  have hαi : 0 < α i := (Finset.mem_filter.mp hi).right
  calc 0 < α i * ((-1 : ℝ) ^ e * (ps i).eval x) := mul_pos hαi (hps i hi)
    _ = (-1 : ℝ) ^ e * (α i * (ps i).eval x) := by ring

private theorem exists_orderedRoot_le_of_interlaced_sum {ι : Type*} [Fintype ι] {m k : ℕ}
    {ps : ι → Polynomial ℝ} {q : Polynomial ℝ} {α : ι → ℝ}
    (hmd : ∀ i, IsRealRooted (ps i) ∧ (ps i).natDegree = m)
    (hq : ∀ i, Interlaces q (ps i)) (hα_nonneg : ∀ i, 0 ≤ α i)
    (hP_real : IsRealRooted (∑ j, Polynomial.C (α j) * ps j))
    (hP_deg : (∑ j, Polynomial.C (α j) * ps j).natDegree = m)
    (hq_P : Interlaces q (∑ j, Polynomial.C (α j) * ps j))
    (hS_ne : (Finset.univ.filter fun i => 0 < α i).Nonempty) (hk : k < m) :
    ∃ i : ι, 0 < α i ∧
      orderedRoot (ps i) k ≤ orderedRoot (∑ j, Polynomial.C (α j) * ps j) k := by
  obtain ⟨i_min, hi_min_mem, hi_min_le⟩ :=
    (Finset.univ.filter fun i => 0 < α i).exists_min_image (fun i => orderedRoot (ps i) k) hS_ne
  refine ⟨i_min, (Finset.mem_filter.mp hi_min_mem).right, le_of_not_gt fun hnot => ?_⟩
  set x := (orderedRoot (∑ j, Polynomial.C (α j) * ps j) k + orderedRoot (ps i_min) k) / 2 with hx
  have hP := (eval_sign_pair_of_interlaces (x := x) hP_real hP_deg (hmd i_min).left
    (hmd i_min).right hq_P (hq i_min) hk (by linarith) (by linarith)).left
  have hsum := eval_convex_sign_pos (x := x) hα_nonneg hS_ne fun i hi =>
    (eval_sign_pair_of_interlaces (x := x) hP_real hP_deg (hmd i).left (hmd i).right hq_P (hq i) hk
      (by linarith) (by linarith [hi_min_le i hi])).right
  rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ] at hsum
  linarith

private theorem exists_orderedRoot_ge_of_interlaced_sum {ι : Type*} [Fintype ι] {m k : ℕ}
    {ps : ι → Polynomial ℝ} {q : Polynomial ℝ} {α : ι → ℝ}
    (hmd : ∀ i, IsRealRooted (ps i) ∧ (ps i).natDegree = m)
    (hq : ∀ i, Interlaces q (ps i)) (hα_nonneg : ∀ i, 0 ≤ α i)
    (hP_real : IsRealRooted (∑ j, Polynomial.C (α j) * ps j))
    (hP_deg : (∑ j, Polynomial.C (α j) * ps j).natDegree = m)
    (hq_P : Interlaces q (∑ j, Polynomial.C (α j) * ps j))
    (hS_ne : (Finset.univ.filter fun i => 0 < α i).Nonempty) (hk : k < m) :
    ∃ i : ι, 0 < α i ∧
      orderedRoot (∑ j, Polynomial.C (α j) * ps j) k ≤ orderedRoot (ps i) k := by
  obtain ⟨i_max, hi_max_mem, hi_max_ge⟩ :=
    (Finset.univ.filter fun i => 0 < α i).exists_max_image (fun i => orderedRoot (ps i) k) hS_ne
  refine ⟨i_max, (Finset.mem_filter.mp hi_max_mem).right, le_of_not_gt fun hnot => ?_⟩
  set x := (orderedRoot (ps i_max) k + orderedRoot (∑ j, Polynomial.C (α j) * ps j) k) / 2 with hx
  have hP := (eval_sign_pair_of_interlaces (x := x) (hmd i_max).left (hmd i_max).right hP_real
    hP_deg (hq i_max) hq_P hk (by linarith) (by linarith)).right
  have hsum := eval_convex_sign_pos (x := x) hα_nonneg hS_ne fun i hi =>
    (eval_sign_pair_of_interlaces (x := x) (hmd i).left (hmd i).right hP_real hP_deg (hq i) hq_P hk
      (by linarith [hi_max_ge i hi]) (by linarith)).left
  rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ] at hP
  linarith

/-- Two-sided all-`k`-th-root convex sandwich for a family with a common interlacer
([MarcusSpielmanSrivastava2015], Section 4, Lemma 4.2). -/
theorem exists_orderedRoot_le_and_ge_of_hasCommonInterlacer {ι : Type*} [Fintype ι]
    {n : ℕ} {ps : ι → Polynomial ℝ} (hci : HasCommonInterlacer ps)
    (hdeg : ∀ i, (ps i).natDegree = n)
    {α : ι → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    {k : ℕ} (hk : k < n) :
    (∃ i : ι, 0 < α i ∧
      orderedRoot (ps i) k ≤ orderedRoot (∑ j, Polynomial.C (α j) * ps j) k) ∧
    (∃ i : ι, 0 < α i ∧
      orderedRoot (∑ j, Polynomial.C (α j) * ps j) k ≤ orderedRoot (ps i) k) := by
  have hS_ne : (Finset.univ.filter fun i => 0 < α i).Nonempty := by
    by_contra h
    have h0 : ∑ i, α i = 0 :=
      (Finset.sum_filter_of_ne fun i _ hi => (hα_nonneg i).lt_of_ne' hi).symm.trans (by
        rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty])
    linarith
  obtain ⟨m, hmd, hq_ex⟩ := hci
  have hmn : m = n := by
    obtain ⟨i₀, _⟩ := hS_ne
    exact (hmd i₀).right.symm.trans (hdeg i₀)
  subst hmn
  obtain ⟨q, hq⟩ := hq_ex (by omega)
  obtain ⟨hP_real, hq_P_fn⟩ :=
    isRealRooted_and_interlaces_convex ⟨m, hmd, hq_ex⟩ hdeg hα_nonneg hα_sum
  have hP_deg : (∑ j, Polynomial.C (α j) * ps j).natDegree = m :=
    (convex_monic_and_natDegree (fun i => (hmd i).left.left) hdeg hα_sum).right
  exact ⟨exists_orderedRoot_le_of_interlaced_sum hmd hq hα_nonneg hP_real hP_deg (hq_P_fn q hq)
      hS_ne hk,
    exists_orderedRoot_ge_of_interlaced_sum hmd hq hα_nonneg hP_real hP_deg (hq_P_fn q hq)
      hS_ne hk⟩

/-! ### Section 4: Weighted Product-Tree Interlacing Families -/

/-- Conditional expectation polynomial at prefix `τ` of length `r ≤ m` under product weights `w`. -/
@[expose] noncomputable def prefixAvgPoly {m : ℕ} (S : Fin m → Type*)
    [∀ j, Fintype (S j)] (w : (j : Fin m) → S j → ℝ)
    (f : ((j : Fin m) → S j) → Polynomial ℝ)
    {r : ℕ} (hr : r ≤ m) (τ : (j : Fin r) → S ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩) :
    Polynomial ℝ :=
  ∑ rest : (j : {j : Fin m // r ≤ j.val}) → S j.val,
    Polynomial.C (∏ j : {j : Fin m // r ≤ j.val}, w j.val (rest j)) *
      f (fun j => if h : j.val < r then τ ⟨j.val, h⟩ else rest ⟨j, Nat.le_of_not_lt h⟩)

/-- One-step dependent prefix extension `snoc τ a` along `Fin m`. -/
@[expose] def extendPrefix {m : ℕ} {S : Fin m → Type*} {r : ℕ} (hr : r < m)
    (τ : (j : Fin r) → S ⟨j.val, Nat.lt_trans j.isLt hr⟩) (a : S ⟨r, hr⟩) :
    (j : Fin (r + 1)) → S ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hr)⟩ :=
  fun j =>
    if hlt : j.val < r then τ ⟨j.val, hlt⟩
    else
      have heq :
          (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hr)⟩ : Fin m) = ⟨r, hr⟩ :=
        Fin.ext (by
          dsimp only
          have := j.isLt
          omega)
      heq.symm ▸ a

/-- Weighted product-tree interlacing family of common degree `n`
([MarcusSpielmanSrivastava2015], Section 4, Definition 4.3;
[MarcusSpielmanSrivastava2015II], Section 4). -/
@[expose] def IsInterlacingFamily {m : ℕ} (S : Fin m → Type*)
    [∀ j, Fintype (S j)]
    (w : (j : Fin m) → S j → ℝ) (f : ((j : Fin m) → S j) → Polynomial ℝ) (n : ℕ) : Prop :=
  (∀ (j : Fin m) (a : S j), 0 < w j a) ∧
  (∀ j : Fin m, ∑ a : S j, w j a = 1) ∧
  (∀ σ, IsRealRooted (f σ) ∧ (f σ).natDegree = n) ∧
  ∀ (r : ℕ) (hr : r < m) (τ : (j : Fin r) → S ⟨j.val, Nat.lt_trans j.isLt hr⟩),
    HasCommonInterlacer fun a : S ⟨r, hr⟩ =>
      prefixAvgPoly S w f (Nat.succ_le_of_lt hr) (extendPrefix hr τ a)

/-- Root expectation polynomial `∑_σ (∏_j w_j(σ_j)) f(σ)`. -/
@[expose] noncomputable def expectedPoly {m : ℕ} (S : Fin m → Type*)
    [∀ j, Fintype (S j)] (w : (j : Fin m) → S j → ℝ)
    (f : ((j : Fin m) → S j) → Polynomial ℝ) : Polynomial ℝ :=
  ∑ σ : (j : Fin m) → S j, Polynomial.C (∏ j : Fin m, w j (σ j)) * f σ

private theorem prefixAvgPoly_zero_eq_expectedPoly {m : ℕ} {S : Fin m → Type*}
    [∀ j, Fintype (S j)] (w : (j : Fin m) → S j → ℝ)
    (f : ((j : Fin m) → S j) → Polynomial ℝ)
    (τ : (j : Fin 0) → S ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.zero_le m)⟩) :
    prefixAvgPoly S w f (Nat.zero_le m) τ = expectedPoly S w f := by
  let e : ((j : {j : Fin m // 0 ≤ j.val}) → S j.val) ≃ ((j : Fin m) → S j) :=
    { toFun := fun rest j => rest ⟨j, Nat.zero_le j.val⟩
      invFun := fun σ j => σ j.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun rest => ?_
  congr 1
  · congr 1
    let eIdx : {j : Fin m // 0 ≤ j.val} ≃ Fin m :=
      { toFun := Subtype.val
        invFun := fun j => ⟨j, Nat.zero_le j.val⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.prod_equiv eIdx _ _ fun _ => rfl

private theorem prefixAvgPoly_full_eq {m : ℕ} {S : Fin m → Type*}
    [∀ j, Fintype (S j)] (w : (j : Fin m) → S j → ℝ)
    (f : ((j : Fin m) → S j) → Polynomial ℝ)
    (τ : (j : Fin m) → S ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩) :
    prefixAvgPoly S w f le_rfl τ = f (fun j => τ j) := by
  have hempty : IsEmpty {j : Fin m // m ≤ j.val} := ⟨fun j => by omega⟩
  have huniq : Unique ((j : {j : Fin m // m ≤ j.val}) → S j.val) :=
    { default := fun j => IsEmpty.elim hempty j
      uniq := fun g => funext fun j => IsEmpty.elim hempty j }
  rw [prefixAvgPoly, Fintype.sum_unique]
  have hprod : (∏ j : {j : Fin m // m ≤ j.val}, w j.val (huniq.default j)) = 1 :=
    Fintype.prod_empty _
  rw [hprod, map_one, one_mul]
  congr 1
  funext j
  simp [j.isLt]

private def tailIndexEquiv {m r : ℕ} (hr : r < m) :
    {j : Fin m // r ≤ j.val} ≃ Unit ⊕ {j : Fin m // r + 1 ≤ j.val} where
  toFun j :=
    if h : j.val.val = r then Sum.inl ()
    else Sum.inr ⟨j.val, Nat.lt_of_le_of_ne j.property (Ne.symm h)⟩
  invFun
    | Sum.inl () => ⟨⟨r, hr⟩, le_rfl⟩
    | Sum.inr j => ⟨j.val, Nat.le_of_succ_le j.property⟩
  left_inv j := by
    by_cases h : j.val.val = r
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext (Fin.ext h.symm)
    · simp only [h, ↓reduceDIte]
  right_inv
    | Sum.inl () => by simp
    | Sum.inr j => by simp [Nat.ne_of_gt j.property]

private def tailPiEquiv {m r : ℕ} {S : Fin m → Type*} (hr : r < m) :
    ((j : {j : Fin m // r ≤ j.val}) → S j.val) ≃
      S ⟨r, hr⟩ × ((j : {j : Fin m // r + 1 ≤ j.val}) → S j.val) where
  toFun rest := (rest ⟨⟨r, hr⟩, le_rfl⟩, fun j => rest ⟨j.val, Nat.le_of_succ_le j.property⟩)
  invFun p j :=
    if h : j.val.val = r then (Fin.ext h : j.val = ⟨r, hr⟩).symm ▸ p.fst
    else p.snd ⟨j.val, Nat.lt_of_le_of_ne j.property (Ne.symm h)⟩
  left_inv rest := funext fun j => by
    by_cases h : j.val.val = r
    · simp only [h, ↓reduceDIte]
      have hsub : (⟨⟨r, hr⟩, le_rfl⟩ : {j : Fin m // r ≤ j.val}) = j :=
        Subtype.ext (Fin.ext h.symm)
      cases hsub
      rfl
    · simp only [h, ↓reduceDIte]
  right_inv p := by
    ext j
    · simp
    · simp [Nat.ne_of_gt j.property]

private theorem prefixAvgPoly_eq_sum_extendPrefix {m : ℕ} {S : Fin m → Type*}
    [∀ j, Fintype (S j)] (w : (j : Fin m) → S j → ℝ)
    (f : ((j : Fin m) → S j) → Polynomial ℝ)
    {r : ℕ} (hr : r < m) (τ : (j : Fin r) → S ⟨j.val, Nat.lt_trans j.isLt hr⟩) :
    prefixAvgPoly S w f (Nat.le_of_lt hr) τ =
      ∑ a : S ⟨r, hr⟩,
        Polynomial.C (w ⟨r, hr⟩ a) *
          prefixAvgPoly S w f (Nat.succ_le_of_lt hr) (extendPrefix hr τ a) := by
  let e := tailPiEquiv (S := S) hr
  rw [prefixAvgPoly, Fintype.sum_equiv e _ (fun p => Polynomial.C (w ⟨r, hr⟩ p.1 *
      ∏ j : {j : Fin m // r + 1 ≤ j.val}, w j.val (p.2 j)) *
      f (fun j => if h : j.val < r + 1 then extendPrefix hr τ p.1 ⟨j.val, h⟩
        else p.2 ⟨j, Nat.le_of_not_lt h⟩))]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [prefixAvgPoly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, mul_assoc]
  · intro rest
    congr 1
    · congr 1
      have hprod := Fintype.prod_equiv (tailIndexEquiv hr) (fun j => w j.val (rest j))
        (fun s => w ((tailIndexEquiv hr).symm s).val (rest ((tailIndexEquiv hr).symm s)))
        fun j => by rw [Equiv.symm_apply_apply]
      rw [hprod, Fintype.prod_sum_type]
      simp [e, tailIndexEquiv, tailPiEquiv]
    · congr 1
      funext j
      by_cases hlt : j.val < r
      · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceDIte, extendPrefix]
      · by_cases heq : j.val = r
        · simp only [hlt, show j.val < r + 1 by omega, ↓reduceDIte, extendPrefix, e, tailPiEquiv]
          cases (Fin.ext heq : j = ⟨r, hr⟩)
          rfl
        · simp only [hlt, show ¬ j.val < r + 1 by omega, ↓reduceDIte, e, tailPiEquiv]
          rfl

private theorem IsInterlacingFamily.prefixAvgPoly_isRealRooted {m n : ℕ} {S : Fin m → Type*}
    [∀ j, Fintype (S j)]
    {w : (j : Fin m) → S j → ℝ} {f : ((j : Fin m) → S j) → Polynomial ℝ}
    (hfam : IsInterlacingFamily S w f n) :
    ∀ (d r : ℕ), r + d = m → (hr : r ≤ m) →
      (τ : (j : Fin r) → S ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩) →
      IsRealRooted (prefixAvgPoly S w f hr τ) ∧ (prefixAvgPoly S w f hr τ).natDegree = n := by
  intro d
  induction d with
  | zero =>
    intro r hdr hr τ
    have hrm : r = m := by omega
    subst hrm
    rw [prefixAvgPoly_full_eq]
    exact hfam.right.right.left _
  | succ d ih =>
    intro r hdr hr τ
    have hlt : r < m := by omega
    rw [prefixAvgPoly_eq_sum_extendPrefix w f hlt τ]
    have hchild : ∀ a : S ⟨r, hlt⟩,
        IsRealRooted (prefixAvgPoly S w f (Nat.succ_le_of_lt hlt) (extendPrefix hlt τ a)) ∧
        (prefixAvgPoly S w f (Nat.succ_le_of_lt hlt) (extendPrefix hlt τ a)).natDegree = n :=
      fun a => ih (r + 1) (by omega) (Nat.succ_le_of_lt hlt) (extendPrefix hlt τ a)
    have hci := hfam.right.right.right r hlt τ
    have hreal := (isRealRooted_and_interlaces_convex hci (fun a => (hchild a).right)
      (fun a => (hfam.left ⟨r, hlt⟩ a).le) (hfam.right.left ⟨r, hlt⟩)).left
    have hdeg := (convex_monic_and_natDegree (fun a => (hchild a).left.left)
      (fun a => (hchild a).right) (hfam.right.left ⟨r, hlt⟩)).right
    exact ⟨hreal, hdeg⟩

/-- Real-rootedness and degree `n` of `expectedPoly` for any `IsInterlacingFamily`. -/
theorem IsInterlacingFamily.expectedPoly_isRealRooted {m n : ℕ} {S : Fin m → Type*}
    [∀ j, Fintype (S j)]
    {w : (j : Fin m) → S j → ℝ} {f : ((j : Fin m) → S j) → Polynomial ℝ}
    (hfam : IsInterlacingFamily S w f n) :
    IsRealRooted (expectedPoly S w f) ∧ (expectedPoly S w f).natDegree = n := by
  rw [← prefixAvgPoly_zero_eq_expectedPoly w f fun j => Fin.elim0 j]
  exact hfam.prefixAvgPoly_isRealRooted m 0 (by omega) (Nat.zero_le m) fun j => Fin.elim0 j

private theorem IsInterlacingFamily.exists_leaf_prefixAvgPoly_le_and_ge {m n : ℕ}
    {S : Fin m → Type*} [∀ j, Fintype (S j)]
    {w : (j : Fin m) → S j → ℝ} {f : ((j : Fin m) → S j) → Polynomial ℝ}
    (hfam : IsInterlacingFamily S w f n) {k : ℕ} (hk : k < n) :
    ∀ (d r : ℕ), r + d = m → (hr : r ≤ m) →
      (τ : (j : Fin r) → S ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩) →
      (∃ σ, orderedRoot (f σ) k ≤ orderedRoot (prefixAvgPoly S w f hr τ) k) ∧
      (∃ σ, orderedRoot (prefixAvgPoly S w f hr τ) k ≤ orderedRoot (f σ) k) := by
  intro d
  induction d with
  | zero =>
    intro r hdr hr τ
    have hrm : r = m := by omega
    subst hrm
    rw [prefixAvgPoly_full_eq]
    exact ⟨⟨fun j => τ j, le_rfl⟩, ⟨fun j => τ j, le_rfl⟩⟩
  | succ d ih =>
    intro r hdr hr τ
    have hlt : r < m := by omega
    rw [prefixAvgPoly_eq_sum_extendPrefix w f hlt τ]
    have hchild_deg : ∀ a : S ⟨r, hlt⟩,
        (prefixAvgPoly S w f (Nat.succ_le_of_lt hlt) (extendPrefix hlt τ a)).natDegree = n :=
      fun a => (hfam.prefixAvgPoly_isRealRooted d (r + 1) (by omega)
        (Nat.succ_le_of_lt hlt) (extendPrefix hlt τ a)).right
    have hsand := exists_orderedRoot_le_and_ge_of_hasCommonInterlacer
      (hfam.right.right.right r hlt τ) hchild_deg
      (fun a => (hfam.left ⟨r, hlt⟩ a).le) (hfam.right.left ⟨r, hlt⟩) hk
    constructor
    · obtain ⟨a, _, ha_le⟩ := hsand.left
      obtain ⟨σ, hσ⟩ := (ih (r + 1) (by omega) (Nat.succ_le_of_lt hlt) (extendPrefix hlt τ a)).left
      exact ⟨σ, hσ.trans ha_le⟩
    · obtain ⟨a, _, ha_ge⟩ := hsand.right
      obtain ⟨σ, hσ⟩ := (ih (r + 1) (by omega) (Nat.succ_le_of_lt hlt) (extendPrefix hlt τ a)).right
      exact ⟨σ, ha_ge.trans hσ⟩

/-- All-`k`-th-root upper and lower leaves for an interlacing family
([MarcusSpielmanSrivastava2015], Section 4, Theorem 4.4;
[MarcusSpielmanSrivastava2015II], Section 4). -/
theorem IsInterlacingFamily.exists_leaf_orderedRoot_le_and_ge {m n : ℕ} {S : Fin m → Type*}
    [∀ j, Fintype (S j)]
    {w : (j : Fin m) → S j → ℝ} {f : ((j : Fin m) → S j) → Polynomial ℝ}
    (hfam : IsInterlacingFamily S w f n) {k : ℕ} (hk : k < n) :
    (∃ σ, orderedRoot (f σ) k ≤ orderedRoot (expectedPoly S w f) k) ∧
    (∃ σ, orderedRoot (expectedPoly S w f) k ≤ orderedRoot (f σ) k) := by
  rw [← prefixAvgPoly_zero_eq_expectedPoly w f fun j => Fin.elim0 j]
  exact hfam.exists_leaf_prefixAvgPoly_le_and_ge hk m 0 (by omega) (Nat.zero_le m)
    fun j => Fin.elim0 j

/-- Extremal `maxRoot` and `minRoot` leaf specialization for an interlacing family
([MarcusSpielmanSrivastava2015], Section 4, Theorem 4.4). -/
theorem IsInterlacingFamily.exists_leaf_maxRoot_le_and_minRoot_ge {m n : ℕ} {S : Fin m → Type*}
    [∀ j, Fintype (S j)]
    {w : (j : Fin m) → S j → ℝ} {f : ((j : Fin m) → S j) → Polynomial ℝ}
    (hfam : IsInterlacingFamily S w f n) (hn : 1 ≤ n) :
    (∃ σ, maxRoot (f σ) ≤ maxRoot (expectedPoly S w f)) ∧
    (∃ σ, minRoot (expectedPoly S w f) ≤ minRoot (f σ)) := by
  obtain ⟨hexp_real, hexp_deg⟩ := hfam.expectedPoly_isRealRooted
  obtain ⟨_, _, hexp_min, hexp_max⟩ := mem_roots_minRoot_and_maxRoot hexp_real (by omega)
  constructor
  · obtain ⟨σ, hσ⟩ := (hfam.exists_leaf_orderedRoot_le_and_ge (k := n - 1) (by omega)).left
    obtain ⟨hσ_real, hσ_deg⟩ := hfam.right.right.left σ
    obtain ⟨_, _, _, hσ_max⟩ := mem_roots_minRoot_and_maxRoot hσ_real (by omega)
    exact ⟨σ, by rwa [hσ_max, hexp_max, hσ_deg, hexp_deg]⟩
  · obtain ⟨σ, hσ⟩ := (hfam.exists_leaf_orderedRoot_le_and_ge (k := 0) (by omega)).right
    obtain ⟨hσ_real, hσ_deg⟩ := hfam.right.right.left σ
    obtain ⟨_, _, hσ_min, _⟩ := mem_roots_minRoot_and_maxRoot hσ_real (by omega)
    exact ⟨σ, by rwa [hσ_min, hexp_min]⟩

end Cslib.InterlacingFamilies
