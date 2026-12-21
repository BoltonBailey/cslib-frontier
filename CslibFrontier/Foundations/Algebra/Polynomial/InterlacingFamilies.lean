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
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Tactic.Positivity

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
open Cslib.ForMathlib.Polynomial (neg_one_pow_mul_prod_sub)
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
  simp [minRoot, maxRoot, List.head?_eq_getElem?, List.getLastD_eq_getLast?,
    List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem,
    List.length_pos_of_ne_nil hne]

private theorem orderedRoot_eq_getElem {p : Polynomial ℝ} (hp : IsRealRooted p) {k : ℕ}
    (hk : k < p.natDegree) :
    orderedRoot p k = (orderedRoots p)[k]'(length_orderedRoots_of_isRealRooted hp ▸ hk) := by
  simp [orderedRoot, List.getD_eq_getElem?_getD, length_orderedRoots_of_isRealRooted hp ▸ hk]

private theorem orderedRoot_of_orderedRoots_eq_ofFn {p : Polynomial ℝ} {m : ℕ} {f : Fin m → ℝ}
    (hord : orderedRoots p = List.ofFn f) {k : ℕ} (hk : k < m) :
    orderedRoot p k = f ⟨k, hk⟩ := by
  simp [orderedRoot, hord, List.getD_eq_getElem?_getD, hk]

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
  obtain ⟨hmin', hmax'⟩ := minRoot_and_maxRoot_eq_getElem (p := p)
    (List.ne_nil_of_length_pos (by omega))
  have hmin : minRoot p = orderedRoot p 0 := hmin'.trans (orderedRoot_eq_getElem hp (by omega)).symm
  have hmax : maxRoot p = orderedRoot p (p.natDegree - 1) :=
    hmax'.trans ((getElem_congr_idx (by omega)).trans (orderedRoot_eq_getElem hp (by omega)).symm)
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
  obtain ⟨r, rfl⟩ := hdvd
  have hr : r.Monic := hp.of_mul_monic_left hq.1
  have hroots : (p * r).roots = p.roots + r.roots := Polynomial.roots_mul hq.1.ne_zero
  have hsum : p.roots.card + r.roots.card = p.natDegree + r.natDegree := by
    rw [← Multiset.card_add, ← hroots, hq.2, Polynomial.natDegree_mul hp.ne_zero hr.ne_zero]
  exact ⟨⟨hp, by linarith [Polynomial.card_roots' p, Polynomial.card_roots' r]⟩,
    hroots ▸ Multiset.le_add_right p.roots r.roots⟩

private theorem isRealRooted_one : IsRealRooted (1 : Polynomial ℝ) :=
  ⟨Polynomial.monic_one, by simp⟩

private theorem isRealRooted_X_sub_C (a : ℝ) : IsRealRooted (Polynomial.X - Polynomial.C a) :=
  ⟨Polynomial.monic_X_sub_C a, by simp⟩

private theorem isRealRooted_mul {p q : Polynomial ℝ} (hp : IsRealRooted p) (hq : IsRealRooted q) :
    IsRealRooted (p * q) :=
  ⟨hp.1.mul hq.1, by
    rw [Polynomial.roots_mul (hp.1.mul hq.1).ne_zero, Multiset.card_add, hp.2, hq.2,
      Polynomial.natDegree_mul hp.1.ne_zero hq.1.ne_zero]⟩

private theorem monic_eq_prod_orderedRoot {p : Polynomial ℝ} (hp : IsRealRooted p) :
    p = ∏ k : Fin p.natDegree, (Polynomial.X - Polynomial.C (orderedRoot p k.val)) := by
  have hlist : List.ofFn (fun k : Fin p.natDegree => orderedRoot p k.val) = orderedRoots p :=
    List.ext_getElem (by simp [length_orderedRoots_of_isRealRooted hp]) fun i hi _ => by
      simpa only [List.getElem_ofFn] using orderedRoot_eq_getElem hp (by simpa using hi)
  have h := (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp.1 hp.2).symm
  rw [← Multiset.sort_eq p.roots (· ≤ ·), ← orderedRoots, ← hlist, Multiset.map_coe,
    Multiset.prod_coe, List.map_ofFn, List.ofFn_eq_map, ← Fin.prod_univ_def] at h
  exact h

private theorem orderedRoots_eq_ofFn_of_roots_eq {p : Polynomial ℝ} {m : ℕ} {f : Fin m → ℝ}
    (hroots : p.roots = Multiset.ofList (List.ofFn f)) (hf : Monotone f) :
    orderedRoots p = List.ofFn f :=
  (Multiset.coe_eq_coe.mp (by rw [orderedRoots, Multiset.sort_eq, hroots])).eq_of_pairwise
    (fun _ _ _ _ => le_antisymm) (Multiset.pairwise_sort _ _)
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ hij => by
      simpa only [List.getElem_ofFn] using hf (Fin.mk_le_mk.mpr hij.le))

private theorem prod_X_sub_C_isRealRooted {m : ℕ} (f : Fin m → ℝ) :
    IsRealRooted (∏ k : Fin m, (Polynomial.X - Polynomial.C (f k))) ∧
    (∏ k : Fin m, (Polynomial.X - Polynomial.C (f k))).natDegree = m ∧
    (∏ k : Fin m, (Polynomial.X - Polynomial.C (f k))).roots = Multiset.ofList (List.ofFn f) := by
  have hm : (∏ k : Fin m, (Polynomial.X - Polynomial.C (f k))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (f k)
  have hroots : (∏ k : Fin m, (Polynomial.X - Polynomial.C (f k))).roots =
      Multiset.ofList (List.ofFn f) := by
    simpa [List.ofFn_eq_map] using Polynomial.roots_prod _ _ hm.ne_zero
  exact ⟨⟨hm, by simp [hroots]⟩, by simp, hroots⟩

/-! ### Section 2: Root-Counting Characterization, Interlacing, and 1D Helly Criterion -/

/-- Number of roots (counted with multiplicity) of `p : Polynomial ℝ` that are `≤ x`. -/
@[expose] noncomputable def countRootsLe (p : Polynomial ℝ) (x : ℝ) : ℕ :=
  (p.roots.filter (· ≤ x)).card

/-- Root counts `≤ x` add under multiplication of polynomials whose product is nonzero. -/
theorem countRootsLe_mul {p q : Polynomial ℝ} (hpq : p * q ≠ 0) (x : ℝ) :
    countRootsLe (p * q) x = countRootsLe p x + countRootsLe q x := by
  simp only [countRootsLe, Polynomial.roots_mul hpq, Multiset.filter_add, Multiset.card_add]

/-- For a real-rooted polynomial `p`, there are at least `k + 1` roots `≤ x` iff the `k`-th
ordered root satisfies `orderedRoot p k ≤ x`. -/
theorem le_countRootsLe_iff_orderedRoot_le {p : Polynomial ℝ} (hp : IsRealRooted p)
    {k : ℕ} (hk : k < p.natDegree) (x : ℝ) :
    k + 1 ≤ countRootsLe p x ↔ orderedRoot p k ≤ x := by
  rw [countRootsLe, ← Multiset.sort_eq p.roots (· ≤ ·), ← orderedRoots, Multiset.filter_coe,
    Multiset.coe_card, ← List.countP_eq_length_filter, orderedRoot_eq_getElem hp hk]
  have hgo : ∀ {L : List ℝ}, L.Pairwise (· ≤ ·) → ∀ {k : ℕ} (hk' : k < L.length),
      k + 1 ≤ L.countP (fun r => decide (r ≤ x)) ↔ L[k] ≤ x := fun {L} hpair => by
    induction L with
    | nil => exact fun hk' => by simp at hk'
    | cons a l ih =>
      intro k hk'
      obtain ⟨ha_le, htl⟩ := List.pairwise_cons.mp hpair
      by_cases ha : a ≤ x
      · cases k with
        | zero => simp [ha]
        | succ k => simpa [ha] using ih htl (Nat.lt_of_succ_lt_succ hk')
      · have h0 : l.countP (fun r => decide (r ≤ x)) = 0 := List.countP_eq_zero.mpr fun b hb => by
          simp [not_le.mpr ((lt_of_not_ge ha).trans_le (ha_le b hb))]
        simp [ha, h0, show ¬ (a :: l)[k] ≤ x from fun h =>
          ha ((list_getElem_le_of_pairwise hpair (Nat.zero_lt_succ _) hk' (Nat.zero_le _)).trans h)]
  exact hgo (Multiset.pairwise_sort p.roots (· ≤ ·)) _

/-- Galois-connection bridge between shifted ordered-root comparison and `countRootsLe`. -/
private theorem forall_orderedRoot_le_iff_countRootsLe_le_add {p q : Polynomial ℝ}
    (hp : IsRealRooted p) (hq : IsRealRooted q) (s : ℕ) (hdeg : q.natDegree ≤ p.natDegree + s) :
    (∀ k : ℕ, k + s < q.natDegree → orderedRoot p k ≤ orderedRoot q (k + s)) ↔
      ∀ x : ℝ, countRootsLe q x ≤ countRootsLe p x + s := by
  refine ⟨fun hord x => by_contra fun hlt => ?_, fun hcnt k hk => ?_⟩
  · have hc_le : countRootsLe q x ≤ q.natDegree :=
      hq.2 ▸ Multiset.card_le_card (Multiset.filter_le _ _)
    have hqx := (le_countRootsLe_iff_orderedRoot_le hq (k := countRootsLe q x - 1) (by omega) x).mp
      (by omega)
    have hstep := hord (countRootsLe q x - 1 - s) (by omega)
    rw [show countRootsLe q x - 1 - s + s = countRootsLe q x - 1 by omega] at hstep
    have := (le_countRootsLe_iff_orderedRoot_le hp (by omega) x).mpr (hstep.trans hqx)
    omega
  · have := hcnt (orderedRoot q (k + s))
    have := (le_countRootsLe_iff_orderedRoot_le hq hk _).mpr le_rfl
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
  simp only [Interlaces, ← hdeg, hq, hp, true_and, forall_and, ← h1, ← h2]
  exact and_congr_right fun _ =>
    forall_congr' fun _ => ⟨fun h hk => h (by omega), fun h hk => h (by omega)⟩

/-- Multiplying an interlacing pair `(q, p)` by a common linear factor `(X - C a)` preserves
interlacing. -/
theorem interlaces_mul_X_sub_C {q p : Polynomial ℝ} (h : Interlaces q p) (a : ℝ) :
    Interlaces ((Polynomial.X - Polynomial.C a) * q) ((Polynomial.X - Polynomial.C a) * p) := by
  have hlin := isRealRooted_X_sub_C a
  have hq' := isRealRooted_mul hlin h.1
  have hp' := isRealRooted_mul hlin h.2.1
  refine (interlaces_iff_countRootsLe hq' hp' (by
    rw [Polynomial.natDegree_mul hlin.1.ne_zero h.1.1.ne_zero,
      Polynomial.natDegree_mul hlin.1.ne_zero h.2.1.1.ne_zero, ← h.2.2.1]
    omega)).mpr fun x => ?_
  rw [countRootsLe_mul hq'.1.ne_zero, countRootsLe_mul hp'.1.ne_zero]
  have := (interlaces_iff_countRootsLe h.1 h.2.1 h.2.2.1).mp h x
  omega

/-- Cancelling a common linear factor `(X - C a)` preserves interlacing. -/
theorem interlaces_of_mul_X_sub_C {q p : Polynomial ℝ} (a : ℝ)
    (h : Interlaces ((Polynomial.X - Polynomial.C a) * q) ((Polynomial.X - Polynomial.C a) * p)) :
    Interlaces q p := by
  have hq := (isRealRooted_of_dvd h.1 ((Polynomial.monic_X_sub_C a).of_mul_monic_left h.1.1)
    (dvd_mul_left q _)).1
  have hp := (isRealRooted_of_dvd h.2.1 ((Polynomial.monic_X_sub_C a).of_mul_monic_left h.2.1.1)
    (dvd_mul_left p _)).1
  have hd := h.2.2.1
  rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero hq.1.ne_zero,
    Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero hp.1.ne_zero] at hd
  refine (interlaces_iff_countRootsLe hq hp (by omega)).mpr fun x => ?_
  have hx := (interlaces_iff_countRootsLe h.1 h.2.1 h.2.2.1).mp h x
  rw [countRootsLe_mul h.1.1.ne_zero, countRootsLe_mul h.2.1.1.ne_zero] at hx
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
    obtain rfl : m = n := (hmd i).2.symm.trans (hdeg i)
    obtain ⟨q, hq⟩ := hq_ex (by omega)
    have hqd := hdeg i ▸ (hq i).2.2.1
    exact ((hq i).2.2.2 k (by omega)).1.trans ((hq j).2.2.2 k (by omega)).2
  · intro hord
    refine ⟨n, fun i => ⟨hreal i, hdeg i⟩, fun hn => ?_⟩
    let c : Fin (n - 1) → ℝ := fun k =>
      Finset.univ.sup' Finset.univ_nonempty fun i => orderedRoot (ps i) k.val
    have hc_mono : Monotone c := fun k₁ k₂ hk => Finset.sup'_le _ _ fun i _ =>
      (orderedRoot_mono (hreal i) hk (by rw [hdeg i]; omega)).trans
        (Finset.le_sup' (f := fun i => orderedRoot (ps i) k₂.val) (Finset.mem_univ i))
    obtain ⟨hq_real, hq_deg, hq_roots⟩ := prod_X_sub_C_isRealRooted c
    refine ⟨_, fun i => ⟨hq_real, hreal i, by rw [hq_deg, hdeg i]; omega, fun k hk => ?_⟩⟩
    rw [orderedRoot_of_orderedRoots_eq_ofFn (orderedRoots_eq_ofFn_of_roots_eq hq_roots hc_mono)
      (hq_deg ▸ hk)]
    exact ⟨Finset.le_sup' (f := fun j => orderedRoot (ps j) k) (Finset.mem_univ i),
      Finset.sup'_le _ _ fun j _ => hord j i k (by omega)⟩

/-! ### Section 3: Fell–Chudnovsky–Seymour Theorem and Convex Root Sandwich -/

private theorem convex_monic_and_natDegree {ι : Type*} [Fintype ι] {n : ℕ}
    {ps : ι → Polynomial ℝ} (hm : ∀ i, (ps i).Monic) (hd : ∀ i, (ps i).natDegree = n)
    {α : ι → ℝ} (hsum : ∑ i, α i = 1) :
    (∑ i, Polynomial.C (α i) * ps i).Monic ∧
    (∑ i, Polynomial.C (α i) * ps i).natDegree = n := by
  have hcoeff : (∑ i, Polynomial.C (α i) * ps i).coeff n = 1 := by
    rw [Polynomial.finsetSum_coeff]
    exact (Finset.sum_congr rfl fun i _ => by
      rw [Polynomial.coeff_C_mul, ← hd i, (hm i).coeff_natDegree, mul_one]).trans hsum
  have hdeg : (∑ i, Polynomial.C (α i) * ps i).natDegree = n :=
    le_antisymm (by nat_degree) (Polynomial.le_natDegree_of_ne_zero (hcoeff.symm ▸ one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff], hdeg⟩

private theorem neg_one_pow_mul_eval_eq_prod {p : Polynomial ℝ} {n : ℕ}
    (hp : IsRealRooted p) (hdeg : p.natDegree = n) (x : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ (n - k) * p.eval x =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), (x - orderedRoot p j.val)) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val), (orderedRoot p j.val - x)) := by
  subst hdeg
  conv_lhs =>
    arg 2
    rw [monic_eq_prod_orderedRoot hp]
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact neg_one_pow_mul_prod_sub (fun j : Fin p.natDegree => orderedRoot p j.val) x k

/-- Sign alternation for a real-rooted monic polynomial `p` of degree `n`: if `x` lies between the
first `k` ordered roots and the remaining `n - k` ordered roots, then `(-1)^(n - k) * p.eval x ≥ 0`.
-/
theorem eval_sign_nonneg_of_orderedRoot {p : Polynomial ℝ} {n k : ℕ}
    (hp : IsRealRooted p) (hdeg : p.natDegree = n) {x : ℝ}
    (hlo : ∀ j < k, orderedRoot p j ≤ x)
    (hhi : ∀ j, k ≤ j → j < n → x ≤ orderedRoot p j) :
    0 ≤ (-1 : ℝ) ^ (n - k) * p.eval x := by
  rw [neg_one_pow_mul_eval_eq_prod hp hdeg x k]
  exact mul_nonneg
    (Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hlo j.val (Finset.mem_filter.mp hj).2))
    (Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hhi j.val (Finset.mem_filter.mp hj).2 j.isLt))

private theorem eval_sign_pos_of_orderedRoot {p : Polynomial ℝ} {n k : ℕ}
    (hp : IsRealRooted p) (hdeg : p.natDegree = n) {x : ℝ}
    (hlo : ∀ j < k, orderedRoot p j < x)
    (hhi : ∀ j, k ≤ j → j < n → x < orderedRoot p j) :
    0 < (-1 : ℝ) ^ (n - k) * p.eval x := by
  rw [neg_one_pow_mul_eval_eq_prod hp hdeg x k]
  exact mul_pos
    (Finset.prod_pos fun j hj => sub_pos.mpr (hlo j.val (Finset.mem_filter.mp hj).2))
    (Finset.prod_pos fun j hj => sub_pos.mpr (hhi j.val (Finset.mem_filter.mp hj).2 j.isLt))

private theorem exists_monic_eval_sign_large {P : Polynomial ℝ} {n : ℕ}
    (hmonic : P.Monic) (hdeg : P.natDegree = n) (Lo Hi : ℝ) :
    (∃ U : ℝ, Hi < U ∧ 0 < P.eval U) ∧
    (∃ L : ℝ, L < Lo ∧ 0 < (-1 : ℝ) ^ n * P.eval L) := by
  have hcb (y : ℝ) (hy : P.IsRoot y) : |y| < (P.cauchyBound : ℝ) :=
    Real.norm_eq_abs y ▸ hy.norm_lt_cauchyBound hmonic.ne_zero
  have hlc : 0 ≤ P.leadingCoeff := hmonic.leadingCoeff.symm ▸ zero_le_one
  refine ⟨⟨max (Hi + 1) P.cauchyBound, lt_of_lt_of_le (by linarith) (le_max_left _ _),
    Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (fun y hy => (le_abs_self y).trans_lt ((hcb y hy).trans_le (le_max_right _ _))) hlc⟩,
    ⟨min (Lo - 1) (-P.cauchyBound), lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩⟩
  have hL := Polynomial.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
    (x := min (Lo - 1) (-P.cauchyBound))
    (fun y hy => lt_of_le_of_lt (min_le_right _ _) (by linarith [neg_abs_le y, hcb y hy])) hlc
  simpa only [hdeg, Int.cast_negOnePow_natCast] using hL

private theorem eval_sign_pos_sum_at_interlacer_root {ι : Type*} [Fintype ι] {n : ℕ}
    {ps : ι → Polynomial ℝ} {α : ι → ℝ} {q : Polynomial ℝ}
    (hα_pos : ∀ i, 0 < α i)
    (hps : ∀ i, IsRealRooted (ps i) ∧ (ps i).natDegree = n)
    (hq : ∀ i, Interlaces q (ps i))
    (hno_shared : ∀ k < q.natDegree, ∃ i, ¬ (ps i).IsRoot (orderedRoot q k))
    {k : ℕ} (hk : k < q.natDegree) (hkn : k + 1 < n) :
    0 < (-1 : ℝ) ^ (n - 1 - k) * (∑ i, Polynomial.C (α i) * ps i).eval (orderedRoot q k) := by
  obtain ⟨iw, hiw⟩ := hno_shared k hk
  have hterm_ge (i : ι) :
      0 ≤ (-1 : ℝ) ^ (n - 1 - k) * (Polynomial.C (α i) * ps i).eval (orderedRoot q k) := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, mul_left_comm]
    exact mul_nonneg (hα_pos i).le <| by
      simpa only [show n - (k + 1) = n - 1 - k by omega] using
        eval_sign_nonneg_of_orderedRoot (hps i).1 (hps i).2 (k := k + 1)
          (fun j hj => (orderedRoot_mono (hps i).1 (by omega)
            ((hps i).2.symm ▸ Nat.lt_trans (Nat.lt_succ_self k) hkn)).trans ((hq i).2.2.2 k hk).1)
          (fun j hj1 hj2 => ((hq i).2.2.2 k hk).2.trans
            (orderedRoot_mono (hps i).1 hj1 ((hps i).2.symm ▸ hj2)))
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  exact Finset.sum_pos' (fun i _ => hterm_ge i) ⟨iw, Finset.mem_univ iw,
    lt_of_le_of_ne (hterm_ge iw) (ne_comm.mp
      (by simp [show (ps iw).eval (orderedRoot q k) ≠ 0 from hiw, (hα_pos iw).ne']))⟩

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
  have hex_root (j : Fin n) : ∃ ξ ∈ Set.Ioo (pts j.castSucc) (pts j.succ), P.eval ξ = 0 := by
    have hs1 := hpts_sign j.castSucc
    rw [show n - j.castSucc.val = (n - j.succ.val) + 1 by fin_index, pow_succ, mul_neg_one,
      neg_mul] at hs1
    have hneg := mul_neg_of_neg_of_pos (neg_pos.mp hs1) (hpts_sign j.succ)
    simp only [mul_mul_mul_comm, ← mul_pow, neg_mul, one_mul, neg_neg, one_pow] at hneg
    exact Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg
      (hpts_strict Fin.castSucc_lt_succ) hneg
  choose ξ hξ_mem hξ_zero using hex_root
  have hξ_strict : StrictMono ξ := fun i j hij =>
    (hξ_mem i).2.trans (lt_of_le_of_lt
      (hpts_strict.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hij))) (hξ_mem j).1)
  have hP_roots_eq : P.roots = Multiset.ofList (List.ofFn ξ) :=
    (Multiset.eq_of_le_of_card_le
      ((Multiset.le_iff_subset
        (Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr hξ_strict.injective))).mpr
        fun a ha => by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha)
          exact (Polynomial.mem_roots hP_monic.ne_zero).mpr (hξ_zero j))
      (by simp [hP_deg ▸ Polynomial.card_roots' P])).symm
  have hP_real : IsRealRooted P := ⟨hP_monic, by simp [hP_roots_eq, hP_deg]⟩
  have hP_ord := orderedRoots_eq_ofFn_of_roots_eq hP_roots_eq hξ_strict.monotone
  refine ⟨hP_real, hq_real, hP_real, by omega, fun k hk => ?_⟩
  rw [orderedRoot_of_orderedRoots_eq_ofFn hP_ord (by omega),
    orderedRoot_of_orderedRoots_eq_ofFn hP_ord (by omega), ← hpts_mid k hk]
  exact ⟨(hξ_mem ⟨k, by omega⟩).2.le, (hξ_mem ⟨k + 1, by omega⟩).1.le⟩

/-- If a monic degree-`n` polynomial `P` strictly alternates sign
(`0 < (-1) ^ (q.natDegree - k) * P.eval (orderedRoot q k)`) at the ordered roots of a
real-rooted degree-`(n - 1)` polynomial `q`, then `P` is real-rooted and `q` interlaces `P`. -/
theorem isRealRooted_and_interlaces_of_root_sign_alternation {P q : Polynomial ℝ} {n : ℕ}
    (hP_monic : P.Monic) (hP_deg : P.natDegree = n)
    (hq_real : IsRealRooted q) (hq_deg : q.natDegree + 1 = n)
    (hsign : ∀ k < q.natDegree,
      0 < (-1 : ℝ) ^ (q.natDegree - k) * P.eval (orderedRoot q k)) :
    IsRealRooted P ∧ Interlaces q P := by
  have hstrict (k : ℕ) (hk : k + 1 < q.natDegree) : orderedRoot q k < orderedRoot q (k + 1) :=
    lt_of_le_of_ne (orderedRoot_mono hq_real (Nat.le_succ k) hk) fun heq => by
      have h1 := hsign k (by omega)
      rw [heq, show q.natDegree - k = (q.natDegree - (k + 1)) + 1 by omega, pow_succ] at h1
      linarith [hsign (k + 1) hk]
  obtain ⟨⟨U, hU_gt, hU_pos⟩, ⟨L₀, hL₀_lt, hL₀_pos⟩⟩ :=
    exists_monic_eval_sign_large hP_monic hP_deg (orderedRoot q 0) (orderedRoot q (q.natDegree - 1))
  let pts : Fin (n + 1) → ℝ := fun m =>
    if m.val = 0 then L₀ else if m.val < n then orderedRoot q (m.val - 1) else U
  refine isRealRooted_and_interlaces_of_sign_alternation (pts := pts) hP_monic hP_deg hq_real hq_deg
    (Fin.strictMono_iff_lt_succ.mpr fun m => by
      simp only [pts, Fin.val_castSucc, Fin.val_succ, m.isLt, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      split_ifs with hm0 hm1
      · simpa only [hm0, Nat.zero_add, Nat.sub_self] using hL₀_lt
      · exact hL₀_lt.trans (by simpa only [show q.natDegree - 1 = 0 by omega] using hU_gt)
      · simpa only [show m.val + 1 - 1 = (m.val - 1) + 1 by omega] using
          hstrict (m.val - 1) (by omega)
      · simpa only [show m.val - 1 = q.natDegree - 1 by omega] using hU_gt)
    (fun k hk => by simp [pts, show k + 1 < n by omega])
    (fun m => by
      dsimp only [pts]
      split_ifs with hm0 hmn
      · simpa only [hm0, Nat.sub_zero] using hL₀_pos
      · simpa only [show n - m.val = q.natDegree - (m.val - 1) by omega] using
          hsign (m.val - 1) (by omega)
      · simpa only [show n - m.val = 0 by omega, pow_zero, one_mul] using hU_pos)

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
  obtain ⟨q', hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr
    ((Polynomial.mem_roots hq_real.1.ne_zero).mp (mem_roots_orderedRoot hq_real hk₀))
  choose ps' hps'_eq using fun i => Polynomial.dvd_iff_isRoot.mpr (hroots_all i)
  have hps'_real (i : ι) : IsRealRooted (ps' i) ∧ (ps' i).natDegree = n - 1 := by
    have hm' := (Polynomial.monic_X_sub_C r).of_mul_monic_left (hps'_eq i ▸ (hps i).1.1)
    exact ⟨(isRealRooted_of_dvd (hps i).1 hm' (hps'_eq i ▸ dvd_mul_left _ _)).1,
      Nat.eq_sub_of_add_eq' <| by
        rw [← Polynomial.natDegree_X_sub_C r,
          ← Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r).ne_zero hm'.ne_zero,
          ← hps'_eq i, (hps i).2]⟩
  obtain ⟨hP'_real, hq'_P'⟩ := ih_step hps'_real fun i =>
    interlaces_of_mul_X_sub_C r (hq_eq ▸ hps'_eq i ▸ hq i)
  have hP_eq : ∑ i, Polynomial.C (α i) * ps i =
      (Polynomial.X - Polynomial.C r) * ∑ i, Polynomial.C (α i) * ps' i := by
    simp only [Finset.mul_sum, mul_left_comm (Polynomial.X - Polynomial.C r), ← hps'_eq]
  rw [hP_eq, hq_eq]
  exact ⟨isRealRooted_mul (isRealRooted_X_sub_C r) hP'_real, interlaces_mul_X_sub_C hq'_P' r⟩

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
    obtain ⟨hP_monic, hP_deg⟩ := convex_monic_and_natDegree
      (fun i => (hps i).1.1) (fun i => (hps i).2) hα_sum
    obtain ⟨i₀, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hα_sum.symm ▸ one_ne_zero)
    have hq_real : IsRealRooted q := (hq i₀).1
    have hq_deg : q.natDegree + 1 = n := (hps i₀).2 ▸ (hq i₀).2.2.1
    by_cases hshared : ∃ k < q.natDegree, ∀ i, (ps i).IsRoot (orderedRoot q k)
    · obtain ⟨k₀, hk₀, hroots_all⟩ := hshared
      exact isRealRooted_and_interlaces_sum_pos_shared_root hq_real hps hq hk₀ hroots_all
        fun hps' hq' => ih (n - 1) (by omega) hα_pos hα_sum hps' _ hq'
    · push Not at hshared
      exact isRealRooted_and_interlaces_of_root_sign_alternation hP_monic hP_deg hq_real hq_deg
        fun k hk => by
          rw [show q.natDegree - k = n - 1 - k by omega]
          exact eval_sign_pos_sum_at_interlacer_root hα_pos hps hq hshared hk (by omega)

private theorem isRealRooted_and_interlaces_convex {ι : Type*} [Fintype ι] {n : ℕ}
    {ps : ι → Polynomial ℝ} (hci : HasCommonInterlacer ps)
    (hdeg : ∀ i, (ps i).natDegree = n)
    {α : ι → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1) :
    IsRealRooted (∑ i, Polynomial.C (α i) * ps i) ∧
    (∀ q : Polynomial ℝ, (∀ i, Interlaces q (ps i)) →
      Interlaces q (∑ i, Polynomial.C (α i) * ps i)) := by
  let S : Finset ι := Finset.univ.filter fun i => 0 < α i
  have hS_sum : ∑ i : S, α i.val = 1 := (Finset.sum_coe_sort S α).trans <|
    (Finset.sum_filter_of_ne fun i _ hi => (hα_nonneg i).lt_of_ne' hi).trans hα_sum
  have hP_eq : ∑ i, Polynomial.C (α i) * ps i = ∑ i : S, Polynomial.C (α i.val) * ps i.val :=
    (Finset.sum_coe_sort S fun i => Polynomial.C (α i) * ps i).symm ▸
      (Finset.sum_filter_of_ne fun i _ hi =>
        (hα_nonneg i).lt_of_ne' fun h0 => hi (by simp [h0])).symm
  obtain ⟨i₀, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hα_sum.symm ▸ one_ne_zero)
  obtain ⟨m, hmd, hq_ex⟩ := hci
  obtain rfl : m = n := (hmd i₀).2.symm.trans (hdeg i₀)
  by_cases hn0 : m = 0
  · subst hn0
    exact ⟨by simpa [fun i => Polynomial.eq_one_of_monic_natDegree_zero (hmd i).1.1 (hdeg i),
        ← map_sum, hα_sum] using isRealRooted_one,
      fun q hq => absurd ((hq i₀).2.2.1.trans (hdeg i₀)) (Nat.succ_ne_zero _)⟩
  · obtain ⟨q₀, hq₀⟩ := hq_ex (by omega)
    have hbase := isRealRooted_and_interlaces_sum_pos m
      (fun i : S => (Finset.mem_filter.mp i.property).2) hS_sum
      (fun i : S => ⟨(hmd i.val).1, hdeg i.val⟩)
    rw [hP_eq]
    exact ⟨(hbase q₀ fun i => hq₀ i.val).1, fun q hq => (hbase q fun i => hq i.val).2⟩

private theorem convex_pair_monic_and_natDegree {p₀ p₁ : Polynomial ℝ} {n : ℕ}
    (hm₀ : p₀.Monic) (hm₁ : p₁.Monic) (hd₀ : p₀.natDegree = n) (hd₁ : p₁.natDegree = n) (t : ℝ) :
    (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).Monic ∧
    (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).natDegree = n := by
  simpa [Fintype.sum_bool, add_comm] using convex_monic_and_natDegree (ι := Bool) (n := n)
    (ps := fun b => if b then p₁ else p₀) (fun b => by cases b <;> assumption)
    (fun b => by cases b <;> assumption) (α := fun b => if b then t else 1 - t) (by simp)

private theorem abs_root_le_of_convex_pair {p₀ p₁ : Polynomial ℝ} {n : ℕ}
    (hm₀ : p₀.Monic) (hm₁ : p₁.Monic) (hd₀ : p₀.natDegree = n) (hd₁ : p₁.natDegree = n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots) :
    |r| ≤ 1 + ∑ i ∈ Finset.range n, (|p₀.coeff i| + |p₁.coeff i|) := by
  set P := Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁
  obtain ⟨hmt, hdt⟩ := convex_pair_monic_and_natDegree hm₀ hm₁ hd₀ hd₁ t
  have hcb : |r| < (P.cauchyBound : ℝ) :=
    Real.norm_eq_abs r ▸ ((Polynomial.mem_roots hmt.ne_zero).mp hr).norm_lt_cauchyBound hmt.ne_zero
  refine hcb.le.trans ?_
  rw [Polynomial.cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnNorm,
    hmt.leadingCoeff, norm_one, div_one, hdt, add_comm]
  gcongr
  exact_mod_cast (Finset.sup_le fun i hi => by
    change |P.coeff i| ≤ _
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    exact (by nlinarith [abs_nonneg (p₀.coeff i), abs_nonneg (p₁.coeff i), ht.1, ht.2] :
      (1 - t) * |p₀.coeff i| + t * |p₁.coeff i| ≤ |p₀.coeff i| + |p₁.coeff i|).trans
      (Finset.single_le_sum (f := fun j => |p₀.coeff j| + |p₁.coeff j|)
        (fun _ _ => by positivity) hi) :
    (Finset.range n).sup (fun i => ‖P.coeff i‖₊) ≤
      (⟨∑ i ∈ Finset.range n, (|p₀.coeff i| + |p₁.coeff i|),
        Finset.sum_nonneg fun _ _ => by positivity⟩ : NNReal))

private theorem continuousOn_orderedRoot_convex {p₀ p₁ : Polynomial ℝ} {n : ℕ}
    (hm₀ : p₀.Monic) (hm₁ : p₁.Monic) (hd₀ : p₀.natDegree = n) (hd₁ : p₁.natDegree = n)
    (hreal : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsRealRooted (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁))
    {k : ℕ} (hk : k < n) :
    ContinuousOn (fun t => orderedRoot (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁) k)
      (Set.Icc (0 : ℝ) 1) := by
  let pt : ℝ → Polynomial ℝ := fun t => Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁
  let f : ℝ → Fin n → ℝ := fun t j => orderedRoot (pt t) j.val
  let R : ℝ := 1 + ∑ i ∈ Finset.range n, (|p₀.coeff i| + |p₁.coeff i|)
  have hdeg (s : ℝ) : (pt s).natDegree = n := (convex_pair_monic_and_natDegree hm₀ hm₁ hd₀ hd₁ s).2
  refine (continuous_apply ⟨k, hk⟩).comp_continuousOn (f := f) fun t _ =>
    (isCompact_univ_pi fun _ : Fin n =>
        isCompact_Icc (a := -R) (b := R)).tendsto_nhds_of_unique_mapClusterPt
      (Filter.Eventually.mono self_mem_nhdsWithin fun s hs j _ =>
        abs_le.mp (abs_root_le_of_convex_pair hm₀ hm₁ hd₀ hd₁ hs
          (mem_roots_orderedRoot (hreal s hs) (hdeg s ▸ j.isLt))))
      fun g _ hcl => ?_
  set l := nhdsWithin t (Set.Icc (0 : ℝ) 1) ⊓ Filter.comap f (nhds g)
  have : l.NeBot := (Filter.map_neBot_iff f).mp (by rw [Filter.push_pull, inf_comm]; exact hcl)
  have hl_t : Filter.Tendsto (fun s => s) l (nhds t) :=
    Filter.tendsto_id.mono_left (inf_le_left.trans nhdsWithin_le_nhds)
  have hl_g : Filter.Tendsto f l (nhds g) := Filter.tendsto_comap.mono_left inf_le_right
  have hl_mem : ∀ᶠ s in l, s ∈ Set.Icc (0 : ℝ) 1 := Filter.mem_inf_of_left self_mem_nhdsWithin
  have hg_mono : Monotone g := fun i j hij =>
    le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp hl_g) i) ((tendsto_pi_nhds.mp hl_g) j)
      (hl_mem.mono fun s hs => orderedRoot_mono (hreal s hs) hij (hdeg s ▸ j.isLt))
  have hpoly : pt t = ∏ j : Fin n, (Polynomial.X - Polynomial.C (g j)) := Polynomial.funext fun x =>
    tendsto_nhds_unique (f := fun s => ∏ j : Fin n, (x - f s j))
      ((by simpa only [pt, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using
        ((tendsto_const_nhds.sub hl_t).mul tendsto_const_nhds).add (hl_t.mul tendsto_const_nhds) :
          Filter.Tendsto (fun s => (pt s).eval x) l (nhds ((pt t).eval x))).congr'
        (hl_mem.mono fun s hs => by
          have hpe := congrArg (Polynomial.eval x) (monic_eq_prod_orderedRoot (hreal s hs))
          rw [hpe, Polynomial.eval_prod]
          simpa only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using
            Fintype.prod_equiv (finCongr (hdeg s))
              (fun j : Fin (pt s).natDegree => x - orderedRoot (pt s) j.val)
              (fun j : Fin n => x - f s j) fun _ => rfl))
      (by simpa [Polynomial.eval_prod] using
        tendsto_finsetProd Finset.univ fun i _ =>
          tendsto_const_nhds.sub ((tendsto_pi_nhds.mp hl_g) i))
  exact funext fun j => (orderedRoot_of_orderedRoots_eq_ofFn
    (orderedRoots_eq_ofFn_of_roots_eq (hpoly ▸ (prod_X_sub_C_isRealRooted g).2.2) hg_mono)
    j.isLt).symm

private theorem wronskian_ne_zero_of_isCoprime {p₀ p₁ : Polynomial ℝ} {m : ℕ}
    (hd₀ : p₀.natDegree = m) (hm_pos : 1 ≤ m) (hcop : IsCoprime p₀ p₁) :
    p₀ * Polynomial.derivative p₁ - Polynomial.derivative p₀ * p₁ ≠ 0 := fun hW0 => by
  have hdvd : p₀ ∣ Polynomial.derivative p₀ :=
    hcop.dvd_of_dvd_mul_right ⟨Polynomial.derivative p₁, (sub_eq_zero.mp hW0).symm⟩
  have := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.derivative_ne_zero.mpr (by omega))
  have := Polynomial.natDegree_derivative_lt (by omega : p₀.natDegree ≠ 0)
  omega

private theorem wronskian_eval_eq_zero_of_double_root_convex {p₀ p₁ : Polynomial ℝ} {m k : ℕ}
    {t c : ℝ} (hrt : IsRealRooted (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁))
    (hdt : (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).natDegree = m)
    (hk : k + 1 < m)
    (h1 : orderedRoot (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁) k = c)
    (h2 : orderedRoot (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁) (k + 1) = c) :
    (p₀ * Polynomial.derivative p₁ - Polynomial.derivative p₀ * p₁).eval c = 0 := by
  set P := Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁
  let i₁ : Fin P.natDegree := ⟨k, by omega⟩
  let i₂ : Fin P.natDegree := ⟨k + 1, by omega⟩
  have hrem_eq : P = (Polynomial.X - Polynomial.C c) ^ 2 *
      ∏ j ∈ Finset.univ \ {i₁, i₂}, (Polynomial.X - Polynomial.C (orderedRoot P j.val)) := by
    conv_lhs => rw [monic_eq_prod_orderedRoot hrt]
    rw [← Finset.prod_sdiff (Finset.subset_univ {i₁, i₂}), Finset.prod_pair (by fin_index [i₁, i₂]),
      mul_comm, sq, show orderedRoot P i₁.val = c from h1, show orderedRoot P i₂.val = c from h2]
  have he1 : (1 - t) * p₀.eval c + t * p₁.eval c = 0 := by
    simpa [P] using congrArg (Polynomial.eval c) hrem_eq
  have he2 : (1 - t) * (Polynomial.derivative p₀).eval c +
      t * (Polynomial.derivative p₁).eval c = 0 := by
    simpa [P, sq, mul_assoc, Polynomial.derivative_mul] using
      congrArg (fun q => (Polynomial.derivative q).eval c) hrem_eq
  simp only [Polynomial.eval_sub, Polynomial.eval_mul]
  linear_combination ((Polynomial.derivative p₁).eval c - (Polynomial.derivative p₀).eval c) * he1 +
    (p₀.eval c - p₁.eval c) * he2

private theorem not_coprime_of_distinct_convex_root {p₀ p₁ : Polynomial ℝ} {t₁ t₂ c : ℝ}
    (hne : t₁ ≠ t₂)
    (h1 : (Polynomial.C (1 - t₁) * p₀ + Polynomial.C t₁ * p₁).eval c = 0)
    (h2 : (Polynomial.C (1 - t₂) * p₀ + Polynomial.C t₂ * p₁).eval c = 0)
    (hcop : IsCoprime p₀ p₁) : False := by
  have he1 : (1 - t₁) * p₀.eval c + t₁ * p₁.eval c = 0 := by simpa using h1
  have he2 : (1 - t₂) * p₀.eval c + t₂ * p₁.eval c = 0 := by simpa using h2
  have hp01 : p₁.eval c = p₀.eval c := sub_eq_zero.mp <|
    (mul_eq_zero.mp
      (by linear_combination he1 - he2 : (t₁ - t₂) * (p₁.eval c - p₀.eval c) = 0)).resolve_left
      (sub_ne_zero.mpr hne)
  have hp₀_zero : p₀.eval c = 0 := by linear_combination he1 - t₁ * hp01
  exact absurd (Polynomial.natDegree_eq_zero_of_isUnit (hcop.isUnit_of_dvd'
    (Polynomial.dvd_iff_isRoot.mpr hp₀_zero) (Polynomial.dvd_iff_isRoot.mpr (hp01.trans hp₀_zero))))
    (by simp)

private theorem orderedRoot_le_succ_of_convex_coprime {p₀ p₁ : Polynomial ℝ} {m : ℕ}
    (h₀ : IsRealRooted p₀) (h₁ : IsRealRooted p₁) (hd₀ : p₀.natDegree = m) (hd₁ : p₁.natDegree = m)
    (hcop : IsCoprime p₀ p₁)
    (hconv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsRealRooted (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁))
    {k : ℕ} (hk : k + 1 < m) :
    orderedRoot p₀ k ≤ orderedRoot p₁ (k + 1) := by
  by_contra hnot
  push Not at hnot
  let W := p₀ * Polynomial.derivative p₁ - Polynomial.derivative p₀ * p₁
  obtain ⟨c, hc_mem, hc_not_root⟩ :=
    ((Set.Ioo_infinite hnot).sdiff (Finset.finite_toSet W.roots.toFinset)).nonempty
  have hWc : W.eval c ≠ 0 := fun h0 => hc_not_root (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (wronskian_ne_zero_of_isCoprime hd₀ (by omega) hcop)).mpr h0))
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    (continuousOn_orderedRoot_convex h₀.1 h₁.1 hd₀ hd₁ hconv (k := k) (by omega))
    ⟨by simpa using (orderedRoot_mono h₁ (Nat.le_succ k) (by omega)).trans hc_mem.1.le,
      by simpa using hc_mem.2.le⟩
  obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    (continuousOn_orderedRoot_convex h₀.1 h₁.1 hd₀ hd₁ hconv (k := k + 1) hk)
    ⟨by simpa using hc_mem.1.le,
      by simpa using hc_mem.2.le.trans (orderedRoot_mono h₀ (Nat.le_succ k) (by omega))⟩
  rcases eq_or_ne t₁ t₂ with rfl | ht_ne
  · exact hWc (wronskian_eval_eq_zero_of_double_root_convex (hconv t₁ ht₁_mem)
      (convex_pair_monic_and_natDegree h₀.1 h₁.1 hd₀ hd₁ t₁).2 hk ht₁_eq ht₂_eq)
  · have hzero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {j : ℕ} (hj : j < m)
        (heq : orderedRoot (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁) j = c) :
        (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).eval c = 0 :=
      (Polynomial.mem_roots (hconv t ht).1.ne_zero).mp (heq ▸ mem_roots_orderedRoot (hconv t ht)
        ((convex_pair_monic_and_natDegree h₀.1 h₁.1 hd₀ hd₁ t).2.symm ▸ hj))
    exact not_coprime_of_distinct_convex_root ht_ne
      (hzero ht₁_mem (by omega) ht₁_eq) (hzero ht₂_mem hk ht₂_eq) hcop

private theorem exists_monic_gcd_coprime_factorization {p₀ p₁ : Polynomial ℝ}
    (hm₀ : p₀.Monic) (hm₁ : p₁.Monic) :
    ∃ g q₀ q₁ : Polynomial ℝ,
      g.Monic ∧ q₀.Monic ∧ q₁.Monic ∧ p₀ = g * q₀ ∧ p₁ = g * q₁ ∧ IsCoprime q₀ q₁ := by
  classical
  have hg0 : EuclideanDomain.gcd p₀ p₁ ≠ 0 := fun h0 =>
    hm₀.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left p₀ p₁))
  set g := normalize (EuclideanDomain.gcd p₀ p₁)
  have hg : g.Monic := Polynomial.monic_normalize hg0
  obtain ⟨q₀, hq₀⟩ := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left p₀ p₁)
  obtain ⟨q₁, hq₁⟩ := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right p₀ p₁)
  have hq₀m : q₀.Monic := hg.of_mul_monic_left (hq₀ ▸ hm₀)
  refine ⟨g, q₀, q₁, hg, hq₀m, hg.of_mul_monic_left (hq₁ ▸ hm₁), hq₀, hq₁,
    EuclideanDomain.isCoprime_of_dvd (fun h => hq₀m.ne_zero h.1) fun d hd _ h0 h1 =>
      hd (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg.ne_zero).mp <| (mul_one g).symm ▸
        dvd_normalize_iff.mpr (EuclideanDomain.dvd_gcd (hq₀ ▸ mul_dvd_mul_left g h0)
          (hq₁ ▸ mul_dvd_mul_left g h1))))⟩

private theorem orderedRoot_le_succ_of_convex_pair {p₀ p₁ : Polynomial ℝ} {n : ℕ}
    (h₀ : IsRealRooted p₀) (h₁ : IsRealRooted p₁) (hd₀ : p₀.natDegree = n) (hd₁ : p₁.natDegree = n)
    (hconv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsRealRooted (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁)) :
    ∀ k : ℕ, k + 1 < n → orderedRoot p₀ k ≤ orderedRoot p₁ (k + 1) := by
  obtain ⟨g, q₀, q₁, hg, hq₀, hq₁, hq₀_eq, hq₁_eq, hcop⟩ :=
    exists_monic_gcd_coprime_factorization h₀.1 h₁.1
  have hq₀_real := (isRealRooted_of_dvd h₀ hq₀ (hq₀_eq ▸ dvd_mul_left _ _)).1
  have hq₁_real := (isRealRooted_of_dvd h₁ hq₁ (hq₁_eq ▸ dvd_mul_left _ _)).1
  have hqd₀ : q₀.natDegree = n - g.natDegree := Nat.eq_sub_of_add_eq'
    ((Polynomial.natDegree_mul hg.ne_zero hq₀.ne_zero).symm.trans (hq₀_eq ▸ hd₀))
  have hqd₁ : q₁.natDegree = n - g.natDegree := Nat.eq_sub_of_add_eq'
    ((Polynomial.natDegree_mul hg.ne_zero hq₁.ne_zero).symm.trans (hq₁_eq ▸ hd₁))
  have hcnt_q := (forall_orderedRoot_le_succ_iff_countRootsLe hq₀_real hq₁_real hqd₀ hqd₁).mp
    fun k hk => orderedRoot_le_succ_of_convex_coprime hq₀_real hq₁_real hqd₀ hqd₁ hcop
      (fun t ht => (isRealRooted_of_dvd (hconv t ht)
        (convex_pair_monic_and_natDegree hq₀ hq₁ hqd₀ hqd₁ t).1
        ⟨g, by linear_combination Polynomial.C (1 - t) * hq₀_eq + Polynomial.C t * hq₁_eq⟩).1) hk
  refine (forall_orderedRoot_le_succ_iff_countRootsLe h₀ h₁ hd₀ hd₁).mpr fun x => ?_
  have := hcnt_q x
  rw [hq₀_eq, countRootsLe_mul (hq₀_eq ▸ h₀.1.ne_zero),
    hq₁_eq, countRootsLe_mul (hq₁_eq ▸ h₁.1.ne_zero)]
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
    rw [show Polynomial.C (∑ i, α i)⁻¹ * ∑ i, Polynomial.C (α i) * ps i =
        ∑ i, Polynomial.C ((∑ j, α j)⁻¹ * α i) * ps i by
      simp only [Finset.mul_sum, map_mul, mul_assoc]]
    exact (isRealRooted_and_interlaces_convex hci hdeg
      (fun i => mul_nonneg (inv_nonneg.mpr hα_pos.le) (hα_nonneg i))
      (by simp only [← Finset.mul_sum, inv_mul_cancel₀ hα_pos.ne'])).1
  · intro hconv
    classical
    have hreal (i : ι) : IsRealRooted (ps i) := by
      simpa [apply_ite Polynomial.C] using
        hconv (fun u => if u = i then 1 else 0) (fun _ => ite_nonneg zero_le_one le_rfl) (by simp)
    refine (hasCommonInterlacer_iff_orderedRoot_le ps hreal hdeg).mpr fun i j k hk =>
      orderedRoot_le_succ_of_convex_pair (hreal i) (hreal j) (hdeg i) (hdeg j) (fun t ht => ?_) k hk
    simpa [Finset.sum_add_distrib, add_mul, map_add, apply_ite Polynomial.C] using
      hconv (fun u => (if u = i then 1 - t else 0) + (if u = j then t else 0))
        (fun _ => add_nonneg (ite_nonneg (sub_nonneg.mpr ht.2) le_rfl) (ite_nonneg ht.1 le_rfl))
        (by simp [Finset.sum_add_distrib])

private theorem eval_sign_pair_of_interlaces {m k : ℕ} {p r q : Polynomial ℝ} {x : ℝ}
    (hqp : Interlaces q p) (hqr : Interlaces q r) (hdp : p.natDegree = m) (hk : k < m)
    (hpx : orderedRoot p k < x) (hxr : x < orderedRoot r k) :
    0 < (-1 : ℝ) ^ (m - (k + 1)) * p.eval x ∧ 0 < (-1 : ℝ) ^ (m - k) * r.eval x := by
  have hq_deg := hdp ▸ hqp.2.2.1
  have hdr : r.natDegree = m := hqr.2.2.1.symm.trans (hqp.2.2.1.trans hdp)
  refine ⟨eval_sign_pos_of_orderedRoot hqp.2.1 hdp
      (fun j hj => (orderedRoot_mono hqp.2.1 (by omega) (hdp.symm ▸ hk)).trans_lt hpx)
      (fun j hj1 hj2 => by
        linarith [hqr.2.2.2 k (by omega), hqp.2.2.2 k (by omega),
          orderedRoot_mono hqp.2.1 hj1 (hdp.symm ▸ hj2)]),
    eval_sign_pos_of_orderedRoot hqr.2.1 hdr
      (fun j hj => by
        have h2 := hqp.2.2.2 (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at h2
        linarith [hqr.2.2.2 (k - 1) (by omega),
          orderedRoot_mono hqr.2.1 (by omega : j ≤ k - 1) (hdr.symm ▸ by omega)])
      (fun j hj1 hj2 => hxr.trans_le (orderedRoot_mono hqr.2.1 hj1 (hdr.symm ▸ hj2)))⟩

private theorem eval_convex_sign_pos {ι : Type*} [Fintype ι] {ps : ι → Polynomial ℝ} {α : ι → ℝ}
    {x : ℝ} {e : ℕ} (hα_nonneg : ∀ i, 0 ≤ α i)
    (hS_ne : (Finset.univ.filter fun i => 0 < α i).Nonempty)
    (hps : ∀ i ∈ Finset.univ.filter fun i => 0 < α i, 0 < (-1 : ℝ) ^ e * (ps i).eval x) :
    0 < (-1 : ℝ) ^ e * (∑ j, Polynomial.C (α j) * ps j).eval x := by
  rw [Polynomial.eval_finsetSum, ← Finset.sum_filter_of_ne (p := fun i => 0 < α i) fun i _ hi =>
    (hα_nonneg i).lt_of_ne' fun h0 => hi (by simp [h0]), Finset.mul_sum]
  refine Finset.sum_pos (fun i hi => ?_) hS_ne
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, mul_left_comm] using
    mul_pos (Finset.mem_filter.mp hi).2 (hps i hi)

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
  set S := Finset.univ.filter fun i => 0 < α i
  set P := ∑ j, Polynomial.C (α j) * ps j
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hα_sum.symm ▸ one_ne_zero)
  have hS_ne : S.Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hα_nonneg i₀).lt_of_ne' hi₀⟩⟩
  obtain ⟨m, hmd, hq_ex⟩ := hci
  obtain rfl : m = n := (hmd i₀).2.symm.trans (hdeg i₀)
  obtain ⟨q, hq⟩ := hq_ex (by omega)
  have hq_P := (isRealRooted_and_interlaces_convex ⟨m, hmd, hq_ex⟩ hdeg hα_nonneg hα_sum).2 q hq
  have hP_deg : P.natDegree = m := hq_P.2.2.1.symm.trans ((hq i₀).2.2.1.trans (hdeg i₀))
  have hcontra {x : ℝ} (h1 : 0 < (-1 : ℝ) ^ (m - (k + 1)) * P.eval x)
      (h2 : 0 < (-1 : ℝ) ^ (m - k) * P.eval x) : False := by
    rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ] at h2
    linarith
  constructor
  · obtain ⟨i_min, hi_mem, hi_le⟩ := S.exists_min_image (fun i => orderedRoot (ps i) k) hS_ne
    refine ⟨i_min, (Finset.mem_filter.mp hi_mem).2, le_of_not_gt fun hnot => ?_⟩
    set x := (orderedRoot P k + orderedRoot (ps i_min) k) / 2 with hx
    exact hcontra (eval_sign_pair_of_interlaces (x := x) hq_P (hq i_min) hP_deg hk
        (by linarith) (by linarith)).1
      (eval_convex_sign_pos (x := x) hα_nonneg hS_ne fun i hi =>
        (eval_sign_pair_of_interlaces (x := x) hq_P (hq i) hP_deg hk
          (by linarith) (by linarith [hi_le i hi])).2)
  · obtain ⟨i_max, hi_mem, hi_ge⟩ := S.exists_max_image (fun i => orderedRoot (ps i) k) hS_ne
    refine ⟨i_max, (Finset.mem_filter.mp hi_mem).2, le_of_not_gt fun hnot => ?_⟩
    set x := (orderedRoot (ps i_max) k + orderedRoot P k) / 2 with hx
    exact hcontra (eval_convex_sign_pos (x := x) hα_nonneg hS_ne fun i hi =>
        (eval_sign_pair_of_interlaces (x := x) (hq i) hq_P (hdeg i) hk
          (by linarith [hi_ge i hi]) (by linarith)).1)
      (eval_sign_pair_of_interlaces (x := x) (hq i_max) hq_P (hdeg i_max) hk
        (by linarith) (by linarith)).2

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
  refine Fintype.sum_equiv ⟨fun rest j => rest ⟨j, Nat.zero_le _⟩,
    fun σ (j : {j : Fin m // 0 ≤ j.val}) => σ j.val, fun _ => rfl, fun _ => rfl⟩ _ _ fun rest => ?_
  congr 2
  exact Fintype.prod_equiv ⟨Subtype.val, fun j => ⟨j, Nat.zero_le _⟩, fun _ => rfl, fun _ => rfl⟩
    _ _ fun _ => rfl

private theorem prefixAvgPoly_full_eq {m : ℕ} {S : Fin m → Type*}
    [∀ j, Fintype (S j)] (w : (j : Fin m) → S j → ℝ)
    (f : ((j : Fin m) → S j) → Polynomial ℝ)
    (τ : (j : Fin m) → S ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩) :
    prefixAvgPoly S w f le_rfl τ = f (fun j => τ j) := by
  have : IsEmpty {j : Fin m // m ≤ j.val} := ⟨fun j => by omega⟩
  rw [prefixAvgPoly, Fintype.sum_unique, Fintype.prod_empty, map_one, one_mul]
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
      cases (Subtype.ext (Fin.ext h.symm) : (⟨⟨r, hr⟩, le_rfl⟩ : {j : Fin m // r ≤ j.val}) = j)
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
  rw [prefixAvgPoly, Fintype.sum_equiv (tailPiEquiv (S := S) hr) _
      (fun p => Polynomial.C (w ⟨r, hr⟩ p.1 *
        ∏ j : {j : Fin m // r + 1 ≤ j.val}, w j.val (p.2 j)) *
        f (fun j => if h : j.val < r + 1 then extendPrefix hr τ p.1 ⟨j.val, h⟩
          else p.2 ⟨j, Nat.le_of_not_lt h⟩))]
  · simp only [Fintype.sum_prod_type, prefixAvgPoly, Finset.mul_sum, map_mul, mul_assoc]
  · intro rest
    congr 1
    · congr 1
      rw [Fintype.prod_equiv (tailIndexEquiv hr) _
        (fun s => w ((tailIndexEquiv hr).symm s).val (rest ((tailIndexEquiv hr).symm s)))
        (fun _ => by rw [Equiv.symm_apply_apply]), Fintype.prod_sum_type]
      simp [tailIndexEquiv, tailPiEquiv]
    · congr 1
      funext j
      rcases lt_trichotomy j.val r with hlt | heq | hgt
      · simp [hlt, Nat.lt_succ_of_lt hlt, extendPrefix]
      · simp only [not_lt_of_ge heq.ge, show j.val < r + 1 by omega, ↓reduceDIte, extendPrefix,
          tailPiEquiv]
        cases (Fin.ext heq : j = ⟨r, hr⟩)
        rfl
      · simp [not_lt_of_gt hgt, show ¬ j.val < r + 1 by omega, tailPiEquiv]

private theorem IsInterlacingFamily.prefixAvgPoly_isRealRooted {m n : ℕ} {S : Fin m → Type*}
    [∀ j, Fintype (S j)]
    {w : (j : Fin m) → S j → ℝ} {f : ((j : Fin m) → S j) → Polynomial ℝ}
    (hfam : IsInterlacingFamily S w f n) :
    ∀ (d r : ℕ), r + d = m → (hr : r ≤ m) →
      (τ : (j : Fin r) → S ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩) →
      IsRealRooted (prefixAvgPoly S w f hr τ) ∧ (prefixAvgPoly S w f hr τ).natDegree = n
  | 0, r, hdr, hr, τ => by
    obtain rfl : r = m := by omega
    simpa only [prefixAvgPoly_full_eq] using hfam.2.2.1 _
  | d + 1, r, hdr, hr, τ => by
    have hlt : r < m := by omega
    have hchild (a : S ⟨r, hlt⟩) :=
      hfam.prefixAvgPoly_isRealRooted d (r + 1) (by omega) (Nat.succ_le_of_lt hlt)
        (extendPrefix hlt τ a)
    rw [prefixAvgPoly_eq_sum_extendPrefix w f hlt τ]
    exact ⟨(isRealRooted_and_interlaces_convex (hfam.2.2.2 r hlt τ) (fun a => (hchild a).2)
      (fun a => (hfam.1 ⟨r, hlt⟩ a).le) (hfam.2.1 ⟨r, hlt⟩)).1,
      (convex_monic_and_natDegree (fun a => (hchild a).1.1) (fun a => (hchild a).2)
        (hfam.2.1 ⟨r, hlt⟩)).2⟩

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
      (∃ σ, orderedRoot (prefixAvgPoly S w f hr τ) k ≤ orderedRoot (f σ) k)
  | 0, r, hdr, hr, τ => by
    obtain rfl : r = m := by omega
    rw [prefixAvgPoly_full_eq]
    exact ⟨⟨_, le_rfl⟩, ⟨_, le_rfl⟩⟩
  | d + 1, r, hdr, hr, τ => by
    have hlt : r < m := by omega
    rw [prefixAvgPoly_eq_sum_extendPrefix w f hlt τ]
    obtain ⟨⟨a₁, _, ha₁⟩, ⟨a₂, _, ha₂⟩⟩ := exists_orderedRoot_le_and_ge_of_hasCommonInterlacer
      (hfam.2.2.2 r hlt τ)
      (fun a => (hfam.prefixAvgPoly_isRealRooted d (r + 1) (by omega)
        (Nat.succ_le_of_lt hlt) (extendPrefix hlt τ a)).2)
      (fun a => (hfam.1 ⟨r, hlt⟩ a).le) (hfam.2.1 ⟨r, hlt⟩) hk
    have ih a := hfam.exists_leaf_prefixAvgPoly_le_and_ge hk d (r + 1) (by omega)
      (Nat.succ_le_of_lt hlt) (extendPrefix hlt τ a)
    exact ⟨(ih a₁).1.imp fun _ h => h.trans ha₁, (ih a₂).2.imp fun _ h => ha₂.trans h⟩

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
  exact ⟨(hfam.exists_leaf_orderedRoot_le_and_ge (k := n - 1) (by omega)).1.imp fun σ hσ => by
      rwa [(mem_roots_minRoot_and_maxRoot (hfam.2.2.1 σ).1 ((hfam.2.2.1 σ).2.symm ▸ hn)).2.2.2,
        hexp_max, (hfam.2.2.1 σ).2, hexp_deg],
    (hfam.exists_leaf_orderedRoot_le_and_ge (k := 0) (by omega)).2.imp fun σ hσ => by
      rwa [(mem_roots_minRoot_and_maxRoot (hfam.2.2.1 σ).1 ((hfam.2.2.1 σ).2.symm ▸ hn)).2.2.1,
        hexp_min]⟩

end Cslib.InterlacingFamilies
