/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, beside Mathlib/Analysis/Convex/Birkhoff.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.Rearrangement

/-!
# Majorization, Karamata, Schur Convexity, Muirhead, and AM–GM over Ordered Rings and Fields

Topology-free majorization and classical symmetric-inequality theory over arbitrary linearly
ordered commutative semirings, rings, and fields `F`, built directly on Mathlib's
`Tuple.sortDesc`, `doublyStochastic`, `Equiv.Perm.permMatrix`, and `ConvexOn`:

1. **Hardy–Littlewood–Pólya Three-Way Majorization Equivalence** ([HardyLittlewoodPolya1929];
   [HardyLittlewoodPolya1934], Section 2.19, Theorem 46; [MarshallOlkinArnold2011], Chapters 2
   and 4): over every linearly ordered field `F`, equivalence between partial-sum majorization
   `VecMajorizes x y`, representation `y = M *ᵥ x` by a doubly stochastic matrix
   `M ∈ doublyStochastic F (Fin n)`, and reachability via finite chains of elementary
   `2`-coordinate pinching `T`-transforms `IsTTransformChain x y`.
2. **Karamata / Hardy–Littlewood–Pólya Convex Majorization & Schur Convexity**
   ([HardyLittlewoodPolya1929]; [Karamata1932]; [HardyLittlewoodPolya1934], Section 3.17,
   Theorem 108; [Schur1923]; [MarshallOlkinArnold2011], Chapter 3): forward Karamata inequality
   `karamata_sum_le_of_convexOn` for any convex domain `s : Set F` (`ConvexOn F s φ` with
   `∀ i, x i ∈ s`, covering e.g. `-Real.log`, `t * Real.log t`, and `t⁻¹` on `(0, ∞)` or
   `[0, ∞)`), the Hardy–Littlewood–Pólya two-way characterization `karamata_majorization_iff` over
   `ConvexOn F Set.univ` functions, and the algebraic Schur-convexity criterion
   `isSchurConvexFn_iff_symm_pinch` for functions `(Fin n → F) → β` into any partial order `β`.
3. **Muirhead's Theorem & Ordered-Ring AM–GM** ([Muirhead1903]; [HardyLittlewoodPolya1934],
   Section 2.18, Theorem 45): exact two-way Muirhead symmetric-sum inequality
   `muirhead_symmetric_ineq_iff` for nonnegative integer exponent tuples `Fin n → ℕ` over every
   linearly ordered field `F` (formalizing Muirhead's original 1903 integer-exponent theorem
   rather than [HardyLittlewoodPolya1934], Theorem 45's real-exponent extension), together with
   the nonnegative forward inequality `muirhead_symmetric_ineq_of_nonneg` over linearly ordered
   commutative semirings with `ExistsAddOfLE` (covering `ℕ`, `ℤ`, `ℚ`, `ℝ≥0`, `ℝ`) and
   `n`-variable AM–GM with equality characterization (`ordered_ring_am_gm`,
   `ordered_ring_am_gm_eq_iff`) over every linearly ordered commutative ring.

## Main definitions

* `Cslib.LinearAlgebra.Majorization.VecMajorizes`: partial-sum majorization via `Tuple.sortDesc`.
* `Cslib.LinearAlgebra.Majorization.tTransformMat`: elementary `2`-coordinate pinching matrix.
* `Cslib.LinearAlgebra.Majorization.IsTTransformChain`: reachability by finite `T`-transform chains.
* `Cslib.LinearAlgebra.Majorization.IsSchurConvexFn`: Schur convexity (`Φ y ≤ Φ x`).
* `Cslib.LinearAlgebra.Majorization.muirheadSymSum`: Muirhead symmetric monomial sum.

## Main results

* `Cslib.LinearAlgebra.Majorization.vecMajorizes_iff_exists_doublyStochastic`
* `Cslib.LinearAlgebra.Majorization.vecMajorizes_iff_isTTransformChain`
* `Cslib.LinearAlgebra.Majorization.karamata_sum_le_of_convexOn`
* `Cslib.LinearAlgebra.Majorization.karamata_majorization_iff`
* `Cslib.LinearAlgebra.Majorization.isSchurConvexFn_iff_symm_pinch`
* `Cslib.LinearAlgebra.Majorization.muirhead_symmetric_ineq_iff`
* `Cslib.LinearAlgebra.Majorization.muirhead_symmetric_ineq_of_nonneg`
* `Cslib.LinearAlgebra.Majorization.ordered_ring_am_gm`
* `Cslib.LinearAlgebra.Majorization.ordered_ring_am_gm_eq_iff`

## References

* [G. H. Hardy, J. E. Littlewood, and G. Pólya, *Some simple inequalities satisfied by convex
  functions*][HardyLittlewoodPolya1929]
* [G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*][HardyLittlewoodPolya1934]
* [J. Karamata, *Sur une inégalité relative aux fonctions convexes*][Karamata1932]
* [A. W. Marshall, I. Olkin, and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications* (2nd ed.)][MarshallOlkinArnold2011]
* [R. F. Muirhead, *Some Methods applicable to Identities and Inequalities of Symmetric Algebraic
  Functions of n Letters*][Muirhead1903]
* [I. Schur, *Über eine Klasse von Mittelbildungen mit Anwendungen auf die
  Determinantentheorie*][Schur1923]
-/

public section

namespace Cslib.LinearAlgebra.Majorization

open scoped BigOperators Matrix

universe u v

private abbrev vecSortDesc {α : Type v} [LinearOrder α] {n : ℕ} (x : Fin n → α) : Fin n → α :=
  x ∘ Tuple.sortDesc x

/-- `x` majorizes `y` (`VecMajorizes x y`) if every leading partial sum of `y ∘ Tuple.sortDesc y`
is at most that of `x ∘ Tuple.sortDesc x`, and the total sums coincide. -/
@[expose] def VecMajorizes {F : Type u} [AddCommMonoid F] [LinearOrder F] {n : ℕ}
    (x y : Fin n → F) : Prop :=
  (∀ k : Fin n,
    ∑ i ∈ Finset.Iic k, (y ∘ Tuple.sortDesc y) i ≤
      ∑ i ∈ Finset.Iic k, (x ∘ Tuple.sortDesc x) i) ∧
    ∑ i : Fin n, y i = ∑ i : Fin n, x i

/-- Elementary Robin Hood / pinching `T`-transform matrix `(1 - t) • 1 + t • P_{swap i j}`. -/
@[expose] def tTransformMat {F : Type u} [Ring F] {n : ℕ}
    (i j : Fin n) (t : F) : Matrix (Fin n) (Fin n) F :=
  (1 - t) • (1 : Matrix (Fin n) (Fin n) F) + t • (Equiv.swap i j).permMatrix F

/-- `y` is obtained from `x` by applying a finite sequence of `T`-transforms with parameters
`0 ≤ t_r ≤ 1` (including transpositions at `t_r = 1` and the empty product `1` at `m = 0`). -/
@[expose] def IsTTransformChain {F : Type u} [Ring F] [PartialOrder F] {n : ℕ}
    (x y : Fin n → F) : Prop :=
  ∃ (m : ℕ) (is js : Fin m → Fin n) (ts : Fin m → F),
    (∀ r : Fin m, 0 ≤ ts r ∧ ts r ≤ 1) ∧
    y = (List.ofFn fun r : Fin m => tTransformMat (is r) (js r) (ts r)).prod *ᵥ x

/-- Schur convexity of `Φ : (Fin n → F) → β`: `VecMajorizes x y → Φ y ≤ Φ x`. -/
@[expose] def IsSchurConvexFn {F : Type u} {β : Type v} [AddCommMonoid F] [LinearOrder F]
    [Preorder β] {n : ℕ} (Φ : (Fin n → F) → β) : Prop :=
  ∀ x y : Fin n → F, VecMajorizes x y → Φ y ≤ Φ x

/-- R. F. Muirhead's symmetric monomial sum `∑_{σ : Perm (Fin n)} ∏_{i : Fin n} x (σ i) ^ a i`. -/
@[expose] def muirheadSymSum {F : Type u} [CommSemiring F] {n : ℕ}
    (a : Fin n → ℕ) (x : Fin n → F) : F :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, x (σ i) ^ a i

/-! ### Shared sorting, two-coordinate update, and single-step pinching machinery -/

private theorem vecSortDesc_eq_self_of_antitone {α : Type v} [LinearOrder α] {n : ℕ}
    {x : Fin n → α} (hx : Antitone x) : x ∘ Tuple.sortDesc x = x :=
  (Tuple.unique_antitone (σ := 1) hx (Tuple.antitone_sortDesc x)).symm

private theorem vecMajorizes_sortDesc {G : Type u} [AddCommMonoid G] [LinearOrder G] {n : ℕ}
    {x y : Fin n → G} (hmaj : VecMajorizes x y) :
    VecMajorizes (vecSortDesc x) (vecSortDesc y) := by
  refine ⟨?_, ?_⟩
  · simpa only [vecSortDesc_eq_self_of_antitone (Tuple.antitone_sortDesc _)] using hmaj.1
  · simp only [vecSortDesc, Function.comp_apply, Equiv.sum_comp]
    exact hmaj.2

private theorem sum_two_ite {G : Type*} [AddCommGroup G] {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (s : Finset (Fin n)) (x : Fin n → G) (a b : G) :
    ∑ i ∈ s, (if i = p then a else if i = q then b else x i) =
      (∑ i ∈ s, x i) + (if p ∈ s then a - x p else 0) + (if q ∈ s then b - x q else 0) := by
  have hterm (i : Fin n) :
      (if i = p then a else if i = q then b else x i) =
        x i + (if i = p then a - x p else 0) + (if i = q then b - x q else 0) := by
    split_ifs <;> simp_all
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']

private theorem prod_eq_mul_mul_erase {M : Type*} [CommMonoid M] {n : ℕ}
    {p q : Fin n} (hpq : p ≠ q) (f : Fin n → M) :
    ∏ i : Fin n, f i = f p * f q * ∏ i ∈ (Finset.univ.erase p).erase q, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ p),
    ← Finset.mul_prod_erase (Finset.univ.erase p) f
      (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩), ← mul_assoc]

private theorem card_filter_two_ite_lt {α : Type*} [DecidableEq α] {n : ℕ}
    {p q : Fin n} (hpq : p ≠ q) {x y : Fin n → α} {a b : α}
    (hp : x p ≠ y p) (hq : x q ≠ y q) (heq : a = y p ∨ b = y q) :
    (Finset.univ.filter fun r : Fin n =>
      (if r = p then a else if r = q then b else x r) ≠ y r).card <
      (Finset.univ.filter fun r : Fin n => x r ≠ y r).card := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun r hr =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, by
      by_cases hrp : r = p
      · exact hrp ▸ hp
      · by_cases hrq : r = q
        · exact hrq ▸ hq
        · simpa only [hrp, hrq, ↓reduceIte] using (Finset.mem_filter.mp hr).2⟩).mpr ?_)
  rcases heq with h | h
  · exact ⟨p, by simp [hp], by simp [h]⟩
  · exact ⟨q, by simp [hq], by simp [hpq.symm, h]⟩

private theorem antitone_majorization_pinch_step {G : Type u} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {n : ℕ} {x y : Fin n → G}
    (hx : Antitone x) (hy : Antitone y) (hmaj : VecMajorizes x y) (hxy : x ≠ y) :
    ∃ (p q : Fin n) (δ : G), p < q ∧ 0 < δ ∧
      y p ≤ x p - δ ∧ x q + δ ≤ y q ∧
      let x' : Fin n → G := fun i => if i = p then x p - δ else if i = q then x q + δ else x i
      Antitone x' ∧ VecMajorizes x' y ∧
        (Finset.univ.filter fun r : Fin n => x' r ≠ y r).card <
          (Finset.univ.filter fun r : Fin n => x r ≠ y r).card := by
  obtain ⟨hmaj_le, hmaj_sum⟩ : (∀ k, ∑ i ∈ Finset.Iic k, y i ≤ ∑ i ∈ Finset.Iic k, x i) ∧
      ∑ i, y i = ∑ i, x i := by
    simpa only [VecMajorizes, vecSortDesc_eq_self_of_antitone hx,
      vecSortDesc_eq_self_of_antitone hy] using hmaj
  have hlt_ne : (Finset.univ.filter fun r : Fin n => x r < y r).Nonempty := by
    by_contra hemp
    have hle : ∀ r, y r ≤ x r := fun r => not_lt.mp fun h => hemp ⟨r, by simp [h]⟩
    exact hxy (funext fun r =>
      ((Finset.sum_eq_sum_iff_of_le fun i _ => hle i).mp hmaj_sum r (Finset.mem_univ r)).symm)
  let q := (Finset.univ.filter fun r : Fin n => x r < y r).min' hlt_ne
  have hxq_lt_yq : x q < y q := (Finset.mem_filter.mp (Finset.min'_mem _ hlt_ne)).2
  have hq_min : ∀ r < q, y r ≤ x r := fun r hr => not_lt.mp fun h =>
    not_le_of_gt hr (Finset.min'_le _ r (by simp [h]))
  have hgt_ne : (Finset.univ.filter fun r : Fin n => r < q ∧ y r < x r).Nonempty := by
    by_contra hemp
    exact not_le_of_gt (Finset.sum_lt_sum (fun i hi =>
      (eq_or_lt_of_le (Finset.mem_Iic.mp hi)).elim (· ▸ hxq_lt_yq.le) fun hlt =>
        not_lt.mp fun h => hemp ⟨i, by simp [hlt, h]⟩)
      ⟨q, Finset.mem_Iic.mpr le_rfl, hxq_lt_yq⟩) (hmaj_le q)
  let p := (Finset.univ.filter fun r : Fin n => r < q ∧ y r < x r).max' hgt_ne
  have hpq : p < q := (Finset.mem_filter.mp (Finset.max'_mem _ hgt_ne)).2.1
  have hyp_lt_xp : y p < x p := (Finset.mem_filter.mp (Finset.max'_mem _ hgt_ne)).2.2
  have hmid : ∀ r, p < r → r < q → x r = y r := fun r hpr hrq => le_antisymm
    (not_lt.mp fun h => not_le_of_gt hpr (Finset.le_max' _ r (by simp [hrq, h]))) (hq_min r hrq)
  let δ : G := min (x p - y p) (y q - x q)
  have hδpos : 0 < δ := lt_min (sub_pos.mpr hyp_lt_xp) (sub_pos.mpr hxq_lt_yq)
  have hbp : y p ≤ x p - δ := le_sub_comm.mp (min_le_left _ _)
  have hbq : x q + δ ≤ y q := add_le_of_le_sub_left (min_le_right _ _)
  let x' : Fin n → G := fun i => if i = p then x p - δ else if i = q then x q + δ else x i
  have hx'_anti : Antitone x' := fun i j hij => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · by_cases hip : i = p
      · subst hip
        rcases lt_trichotomy j q with hjq | rfl | hqj
        · simpa [x', hlt.ne', hjq.ne] using (hmid j hlt hjq).le.trans ((hy hij).trans hbp)
        · simpa [x', hpq.ne'] using hbq.trans ((hy hpq.le).trans hbp)
        · simpa [x', (hpq.trans hqj).ne', hqj.ne'] using
            (hx hqj.le).trans (hxq_lt_yq.le.trans ((hy hpq.le).trans hbp))
      · by_cases hjq : j = q
        · subst hjq
          rcases lt_or_gt_of_ne hip with hi | hi
          · simpa [x', hi.ne, hpq.ne', hlt.ne] using
              hbq.trans ((hy hpq.le).trans (hyp_lt_xp.le.trans (hx hi.le)))
          · simpa [x', hip, hlt.ne, hpq.ne'] using
              hbq.trans ((hy hij).trans (hmid i hi hlt).symm.le)
        · refine le_trans ((eq_or_ne j p).elim
              (fun h => by simpa [x', h] using sub_le_self (x p) hδpos.le)
              (fun h => by simp [x', h, hjq])) (le_trans (hx hij) ?_)
          exact (eq_or_ne i q).elim
            (fun h => by simpa [x', h, hpq.ne'] using le_add_of_nonneg_right (a := x q) hδpos.le)
            (fun h => by simp [x', hip, h])
  have hdiff_sum (s : Finset (Fin n)) :
      ∑ i ∈ s, x' i = (∑ i ∈ s, x i) - (if p ∈ s then δ else 0) + (if q ∈ s then δ else 0) := by
    rw [sum_two_ite hpq.ne s x (x p - δ) (x q + δ)]
    split_ifs <;> abel
  have hx'_maj : VecMajorizes x' y := by
    refine ⟨fun k => ?_, by simpa [hdiff_sum] using hmaj_sum⟩
    rw [vecSortDesc_eq_self_of_antitone hx'_anti, vecSortDesc_eq_self_of_antitone hy]
    by_cases hmidk : p ≤ k ∧ k < q
    · rcases le_total (x p - y p) (y q - x q) with hcase | hcase
      · refine Finset.sum_le_sum fun i hi => (eq_or_ne i p).elim
          (fun h => by simp [x', h, δ, min_eq_left hcase])
          (fun h => by
            have hiq := (Finset.mem_Iic.mp hi).trans_lt hmidk.2
            simpa [x', h, hiq.ne] using hq_min i hiq)
      · have htail : ∑ i ∈ Finset.Ioc k q, y i = (∑ i ∈ Finset.Ioc k q, x i) + δ := by
          rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
            Finset.sum_eq_single_of_mem q (Finset.mem_Ioc.mpr ⟨hmidk.2, le_rfl⟩) fun i hi hiq =>
              sub_eq_zero.mpr (hmid i (hmidk.1.trans_lt (Finset.mem_Ioc.mp hi).1)
                (lt_of_le_of_ne (Finset.mem_Ioc.mp hi).2 hiq)).symm]
          exact (min_eq_right hcase).symm
        have hqle := hmaj_le q
        simp_rw [← Finset.Iic_union_Ioc_eq_Iic hmidk.2.le,
          Finset.sum_union (Finset.Iic_disjoint_Ioc le_rfl)] at hqle
        simp only [hdiff_sum, Finset.mem_Iic, hmidk.1, hmidk.2.not_ge, ↓reduceIte, add_zero]
        exact le_sub_iff_add_le.mpr (le_of_add_le_add_right (a := ∑ i ∈ Finset.Ioc k q, x i)
          (by simpa only [htail, add_assoc, add_comm δ] using hqle))
    · have hiff : p ≤ k ↔ q ≤ k :=
        ⟨fun hp => not_lt.mp fun hk => hmidk ⟨hp, hk⟩, fun hq => hpq.le.trans hq⟩
      simpa [hdiff_sum, hiff] using hmaj_le k
  exact ⟨p, q, δ, hpq, hδpos, hbp, hbq, hx'_anti, hx'_maj,
    card_filter_two_ite_lt hpq.ne hyp_lt_xp.ne' hxq_lt_yq.ne
      ((le_total (x p - y p) (y q - x q)).imp
        (fun h => by simp [δ, min_eq_left h]) (fun h => by simp [δ, min_eq_right h]))⟩

/-! ### 1. Hardy–Littlewood–Pólya three-way majorization equivalence -/

private theorem tTransformMat_isDoublyStochastic {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (i j : Fin n) {t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tTransformMat i j t ∈ doublyStochastic F (Fin n) :=
  convex_doublyStochastic (one_mem _) permMatrix_mem_doublyStochastic
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

private theorem tTransformMat_mulVec_apply {F : Type u} [CommRing F] {n : ℕ}
    (i j : Fin n) (t : F) (x : Fin n → F) (r : Fin n) :
    (tTransformMat i j t *ᵥ x) r = (1 - t) * x r + t * x (Equiv.swap i j r) := by
  simp only [tTransformMat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.permMatrix_mulVec, Function.comp_apply]

private theorem isTTransformChain_refl {F : Type u} [Ring F] [PartialOrder F] {n : ℕ}
    (x : Fin n → F) : IsTTransformChain x x :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, by
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_mulVec]⟩

private theorem isTTransformChain_trans {F : Type u} [Ring F] [PartialOrder F] {n : ℕ}
    {x y z : Fin n → F} (hxy : IsTTransformChain x y) (hyz : IsTTransformChain y z) :
    IsTTransformChain x z := by
  rcases hxy with ⟨m₁, is₁, js₁, ts₁, hts₁, hy⟩
  rcases hyz with ⟨m₂, is₂, js₂, ts₂, hts₂, hz⟩
  refine ⟨m₂ + m₁, Fin.append is₂ is₁, Fin.append js₂ js₁, Fin.append ts₂ ts₁,
    Fin.addCases (fun a => by simpa only [Fin.append_left] using hts₂ a)
      (fun b => by simpa only [Fin.append_right] using hts₁ b), ?_⟩
  rw [List.ofFn_add]
  simp only [Fin.append_left', Fin.append_right, List.prod_append, ← Matrix.mulVec_mulVec, ← hy, hz]

private theorem isTTransformChain_step {F : Type u} [Ring F] [PartialOrder F] {n : ℕ}
    (x : Fin n → F) (i j : Fin n) {t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTTransformChain x (tTransformMat i j t *ᵥ x) :=
  ⟨1, fun _ => i, fun _ => j, fun _ => t, fun _ => ⟨ht0, ht1⟩, by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]⟩

private theorem tTransformMat_one_mulVec {F : Type u} [CommRing F] {n : ℕ}
    (i j : Fin n) (x : Fin n → F) :
    tTransformMat i j 1 *ᵥ x = fun r => x (Equiv.swap i j r) :=
  funext fun r => by simp [tTransformMat_mulVec_apply]

private theorem isTTransformChain_of_perm {F : Type u} [CommRing F] [PartialOrder F]
    [IsOrderedRing F] {n : ℕ} (x : Fin n → F) (σ : Equiv.Perm (Fin n)) :
    IsTTransformChain x (fun i => x (σ i)) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing x with
  | one => exact isTTransformChain_refl x
  | swap_mul τ a b _ ih =>
    exact isTTransformChain_trans
      (tTransformMat_one_mulVec a b x ▸ isTTransformChain_step x a b zero_le_one le_rfl)
      (ih fun i => x (Equiv.swap a b i))

private theorem doublyStochastic_implies_vecMajorizes {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {x y : Fin n → F} {M : Matrix (Fin n) (Fin n) F}
    (hM : M ∈ doublyStochastic F (Fin n)) (hy : y = M *ᵥ x) : VecMajorizes x y := by
  refine ⟨fun k => ?_, hy ▸ sum_mulVec_of_mem_doublyStochastic hM⟩
  let N : Matrix (Fin n) (Fin n) F :=
    (Tuple.sortDesc y).permMatrix F * M * (Tuple.sortDesc x)⁻¹.permMatrix F
  have hN : N ∈ doublyStochastic F (Fin n) :=
    mul_mem (mul_mem permMatrix_mem_doublyStochastic hM) permMatrix_mem_doublyStochastic
  have hNy : vecSortDesc y = N *ᵥ vecSortDesc x := by
    have h2 : (Tuple.sortDesc x)⁻¹.permMatrix F *ᵥ vecSortDesc x = x :=
      funext fun i => by simp [Matrix.permMatrix_mulVec, vecSortDesc]
    simp only [N, ← Matrix.mulVec_mulVec, h2, ← hy]
    exact funext fun i => by simp [Matrix.permMatrix_mulVec, vecSortDesc]
  let c : Fin n → F := fun j => ∑ i ∈ Finset.Iic k, N i j
  have hcsum : ∑ j, c j = ∑ _j ∈ Finset.Iic k, (1 : F) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => sum_row_of_mem_doublyStochastic hN i)
  have hdiff : (∑ i ∈ Finset.Iic k, vecSortDesc y i) - (∑ j ∈ Finset.Iic k, vecSortDesc x j) =
      ∑ j, (c j - if j ≤ k then 1 else 0) * (vecSortDesc x j - vecSortDesc x k) := by
    have hy_part : ∑ i ∈ Finset.Iic k, vecSortDesc y i = ∑ j, c j * vecSortDesc x j := by
      simp only [hNy, Matrix.mulVec, dotProduct, c, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hsplit : ∑ j ∈ Finset.Iic k, vecSortDesc x j =
        ∑ j, (if j ≤ k then (1 : F) else 0) * vecSortDesc x j := by
      simp [ite_mul, ← Finset.sum_filter, Finset.filter_ge_eq_Iic]
    simp only [hy_part, hsplit, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_ge_eq_Iic, hcsum,
      sub_self, sub_zero]
  have hle0 : ∑ j, (c j - if j ≤ k then 1 else 0) * (vecSortDesc x j - vecSortDesc x k) ≤ 0 :=
    Finset.sum_nonpos fun j _ => by
      split_ifs with hjk
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr <|
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hN.1 i j
            ).trans_eq (sum_col_of_mem_doublyStochastic hN j))
          (sub_nonneg.mpr (Tuple.antitone_sortDesc x hjk))
      · rw [sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg fun i _ => hN.1 i j)
          (sub_nonpos.mpr (Tuple.antitone_sortDesc x (le_of_not_ge hjk)))
  linarith

private theorem vecMajorizes_antitone_to_tTransformChain {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {x y : Fin n → F}
    (hx : Antitone x) (hy : Antitone y) (hmaj : VecMajorizes x y) :
    IsTTransformChain x y := by
  by_cases hxy : x = y
  · exact hxy ▸ isTTransformChain_refl y
  · obtain ⟨p, q, δ, hpq, hδpos, hbp, hbq, hx'_anti, hx'_maj, hlt⟩ :=
      antitone_majorization_pinch_step hx hy hmaj hxy
    have hdiff_pos : 0 < x p - x q := by have := hy hpq.le; linarith
    let t : F := δ / (x p - x q)
    have hx'_eq : tTransformMat p q t *ᵥ x =
        fun i => if i = p then x p - δ else if i = q then x q + δ else x i := funext fun i => by
      have hmul : t * (x p - x q) = δ := div_mul_cancel₀ δ hdiff_pos.ne'
      rw [tTransformMat_mulVec_apply]
      split_ifs with h1 h2
      · subst h1; simp only [Equiv.swap_apply_left]; linarith
      · subst h2; simp only [Equiv.swap_apply_right]; linarith
      · simp only [Equiv.swap_apply_of_ne_of_ne h1 h2]; ring
    exact isTTransformChain_trans
      (isTTransformChain_step x p q (div_pos hδpos hdiff_pos).le
        ((div_le_one hdiff_pos).mpr (by have := hy hpq.le; linarith)))
      (hx'_eq ▸ vecMajorizes_antitone_to_tTransformChain hx'_anti hy hx'_maj)
termination_by (Finset.univ.filter fun r : Fin n => x r ≠ y r).card

private theorem isTTransformChain_implies_exists_doublyStochastic {F : Type u} [Field F]
    [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ} {x y : Fin n → F}
    (h : IsTTransformChain x y) :
    ∃ M : Matrix (Fin n) (Fin n) F, M ∈ doublyStochastic F (Fin n) ∧ y = M *ᵥ x := by
  rcases h with ⟨m, is, js, ts, hts, hy⟩
  refine ⟨_, Submonoid.list_prod_mem _ fun A hA => ?_, hy⟩
  rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩
  exact tTransformMat_isDoublyStochastic (is r) (js r) (hts r).1 (hts r).2

/-- **Hardy–Littlewood–Pólya Majorization Theorem (`T`-Transform Form):** over every linearly
ordered field `F`, `VecMajorizes x y` iff `y` is obtained from `x` by a finite chain of elementary
pinching `T`-transforms ([HardyLittlewoodPolya1934], Section 2.19, Theorem 46;
[MarshallOlkinArnold2011], Chapter 2). -/
theorem vecMajorizes_iff_isTTransformChain {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (x y : Fin n → F) :
    VecMajorizes x y ↔ IsTTransformChain x y :=
  ⟨fun hmaj => isTTransformChain_trans
      (isTTransformChain_trans (isTTransformChain_of_perm x (Tuple.sortDesc x))
        (vecMajorizes_antitone_to_tTransformChain (Tuple.antitone_sortDesc x)
          (Tuple.antitone_sortDesc y) (vecMajorizes_sortDesc hmaj)))
      (by
        convert isTTransformChain_of_perm (vecSortDesc y) (Tuple.sortDesc y)⁻¹
        simp [vecSortDesc]),
    fun h =>
      let ⟨_, hM, hy⟩ := isTTransformChain_implies_exists_doublyStochastic h
      doublyStochastic_implies_vecMajorizes hM hy⟩

/-- **Hardy–Littlewood–Pólya Majorization Theorem (Doubly Stochastic Form):** over every linearly
ordered field `F`, `VecMajorizes x y` iff `y = M *ᵥ x` for a doubly stochastic matrix
`M ∈ doublyStochastic F (Fin n)` ([HardyLittlewoodPolya1934], Section 2.19, Theorem 46;
[MarshallOlkinArnold2011], Chapters 2 and 4). -/
theorem vecMajorizes_iff_exists_doublyStochastic {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (x y : Fin n → F) :
    VecMajorizes x y ↔
      ∃ M : Matrix (Fin n) (Fin n) F, M ∈ doublyStochastic F (Fin n) ∧ y = M *ᵥ x :=
  ⟨fun h => isTTransformChain_implies_exists_doublyStochastic
      ((vecMajorizes_iff_isTTransformChain x y).mp h),
    fun ⟨_, hM, hy⟩ => doublyStochastic_implies_vecMajorizes hM hy⟩

/-! ### 2. Karamata / Hardy–Littlewood–Pólya convex inequality and Schur convexity -/

/-- **Karamata's Convex Majorization Inequality (Convex Domain Form):** over every linearly ordered
field `F`, if `φ : F → F` is convex on a convex set `s : Set F` containing all coordinates of `x`
and `VecMajorizes x y`, then `∑ i, φ (y i) ≤ ∑ i, φ (x i)` ([HardyLittlewoodPolya1929];
[Karamata1932]; [HardyLittlewoodPolya1934], Section 3.17, Theorem 108;
[MarshallOlkinArnold2011], Chapter 3). -/
theorem karamata_sum_le_of_convexOn {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {s : Set F} {φ : F → F}
    (hφ : ConvexOn F s φ) {x y : Fin n → F} (hx : ∀ i : Fin n, x i ∈ s)
    (hmaj : VecMajorizes x y) :
    ∑ i : Fin n, φ (y i) ≤ ∑ i : Fin n, φ (x i) := by
  rcases (vecMajorizes_iff_exists_doublyStochastic x y).mp hmaj with ⟨M, hM, rfl⟩
  exact (Finset.sum_le_sum fun i _ =>
    hφ.map_sum_le (fun j _ => hM.1 i j) (sum_row_of_mem_doublyStochastic hM i)
      (fun j _ => hx j)).trans_eq <| Finset.sum_comm.trans <| Finset.sum_congr rfl fun j _ => by
        rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hM j, one_smul]

/-- **Hardy–Littlewood–Pólya / Karamata Two-Way Convex Majorization Characterization:** over every
linearly ordered field `F`, `VecMajorizes x y` iff `∑ i, φ (y i) ≤ ∑ i, φ (x i)` for every
`ConvexOn F Set.univ` function `φ : F → F`. The two-way characterization is due to
[HardyLittlewoodPolya1929] and [HardyLittlewoodPolya1934] (Section 3.17, Theorem 108), with
[Karamata1932] proving the forward inequality directly via Abel summation without continuity; see
also [MarshallOlkinArnold2011], Chapter 4. -/
theorem karamata_majorization_iff {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (x y : Fin n → F) :
    VecMajorizes x y ↔
      ∀ φ : F → F, ConvexOn F Set.univ φ → ∑ i : Fin n, φ (y i) ≤ ∑ i : Fin n, φ (x i) := by
  refine ⟨fun hmaj φ hφ => karamata_sum_le_of_convexOn hφ (fun _ => Set.mem_univ _) hmaj,
    fun hall => ⟨fun k => ?_, le_antisymm (hall id (convexOn_id convex_univ))
      (by simpa [Finset.sum_neg_distrib] using hall (-id) (concaveOn_id convex_univ).neg)⟩⟩
  let c : F := vecSortDesc x k
  let φk : F → F := fun u => max (u - c) 0
  have hineq : ∑ i, φk (vecSortDesc y i) ≤ ∑ i, φk (vecSortDesc x i) := by
    simpa only [vecSortDesc, Function.comp_apply,
      Equiv.sum_comp (Tuple.sortDesc y) (fun i => φk (y i)),
      Equiv.sum_comp (Tuple.sortDesc x) (fun i => φk (x i))] using
      hall φk (((convexOn_id convex_univ).sub (concaveOn_const c convex_univ)).sup
        (convexOn_const 0 convex_univ))
  have hx_eval : ∑ i, φk (vecSortDesc x i) = ∑ i ∈ Finset.Iic k, (vecSortDesc x i - c) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i ≤ k),
      Finset.filter_ge_eq_Iic, Finset.sum_eq_zero fun i hi => max_eq_right
        (sub_nonpos.mpr (Tuple.antitone_sortDesc x (le_of_not_ge (Finset.mem_filter.mp hi).2))),
      add_zero]
    exact Finset.sum_congr rfl fun i hi =>
      max_eq_left (sub_nonneg.mpr (Tuple.antitone_sortDesc x (Finset.mem_Iic.mp hi)))
  have hle : ∑ i ∈ Finset.Iic k, (vecSortDesc y i - c) ≤
      ∑ i ∈ Finset.Iic k, (vecSortDesc x i - c) :=
    ((Finset.sum_le_sum fun _ _ => le_max_left _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        le_max_right _ _)).trans (hineq.trans_eq hx_eval)
  simp only [Finset.sum_sub_distrib] at hle
  linarith

/-- Algebraic Schur criterion ([Schur1923]; [MarshallOlkinArnold2011], Chapter 3):
`Φ : (Fin n → F) → β` into any partial order `β` is Schur-convex iff it is permutation-symmetric
and nonincreasing under every elementary `2`-coordinate pinching `T`-transform with `0 ≤ t < 1`. -/
theorem isSchurConvexFn_iff_symm_pinch {F : Type u} {β : Type v} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [PartialOrder β] {n : ℕ} (Φ : (Fin n → F) → β) :
    IsSchurConvexFn Φ ↔
      (∀ (x : Fin n → F) (σ : Equiv.Perm (Fin n)), Φ (fun i => x (σ i)) = Φ x) ∧
      ∀ (x : Fin n → F) (i j : Fin n) (t : F),
        0 ≤ t → t < 1 → Φ (tTransformMat i j t *ᵥ x) ≤ Φ x :=
  ⟨fun hS => ⟨fun x σ => le_antisymm
      (hS _ _ ((vecMajorizes_iff_isTTransformChain _ _).mpr (isTTransformChain_of_perm x σ)))
      (hS _ _ ((vecMajorizes_iff_isTTransformChain _ _).mpr <| by
        convert isTTransformChain_of_perm (fun j => x (σ j)) σ⁻¹
        simp)),
      fun x i j t ht0 ht1 => hS _ _ ((vecMajorizes_iff_isTTransformChain _ _).mpr
        (isTTransformChain_step x i j ht0 ht1.le))⟩,
    fun ⟨hsymm, hpinch⟩ x y hmaj => by
      rcases (vecMajorizes_iff_isTTransformChain x y).mp hmaj with ⟨m, is, js, ts, hts, rfl⟩
      clear hmaj
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec]
        exact ((eq_or_lt_of_le (hts 0).2).elim
          (fun ht1 => by rw [ht1, tTransformMat_one_mulVec, hsymm])
          (hpinch _ (is 0) (js 0) (ts 0) (hts 0).1)).trans (ih _ _ _ (fun r => hts r.succ))⟩

/-! ### 3. Muirhead's symmetric mean theorem and ordered-ring AM–GM -/

private theorem muirhead_pinch_le {F : Type u} [CommSemiring F] [LinearOrder F]
    [IsStrictOrderedRing F] [ExistsAddOfLE F] {n : ℕ} {a : Fin n → ℕ} {p q : Fin n} (hpq : p ≠ q)
    {δ : ℕ} (hδ : a q + δ ≤ a p - δ) (hδp : δ ≤ a p) {x : Fin n → F} (hx : ∀ i : Fin n, 0 ≤ x i) :
    let a' : Fin n → ℕ := fun i => if i = p then a p - δ else if i = q then a q + δ else a i
    muirheadSymSum a' x ≤ muirheadSymSum a x := by
  intro a'
  have hswap (σ : Equiv.Perm (Fin n)) :
      (∏ i, x (σ i) ^ a' i) + (∏ i, x ((σ * Equiv.swap p q) i) ^ a' i) ≤
      (∏ i, x (σ i) ^ a i) + (∏ i, x ((σ * Equiv.swap p q) i) ^ a i) := by
    set u := x (σ p)
    set v := x (σ q)
    have htail (e : Fin n → ℕ) (τ : Equiv.Perm (Fin n))
        (h : ∀ i, i ≠ p → i ≠ q → x (τ i) ^ e i = x (σ i) ^ a i) :
        ∏ i, x (τ i) ^ e i =
          x (τ p) ^ e p * x (τ q) ^ e q * ∏ i ∈ (Finset.univ.erase p).erase q, x (σ i) ^ a i :=
      (prod_eq_mul_mul_erase hpq _).trans <| congrArg _ <| Finset.prod_congr rfl fun i hi =>
        h i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
    rw [htail a σ fun _ _ _ => rfl,
      htail a _ fun _ hp hq => by simp [Equiv.swap_apply_of_ne_of_ne hp hq],
      htail a' σ fun _ hp hq => by simp [a', hp, hq],
      htail a' _ fun _ hp hq => by simp [a', hp, hq, Equiv.swap_apply_of_ne_of_ne hp hq]]
    simp only [a', ↓reduceIte, hpq.symm, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => pow_nonneg (hx _) _)
    set d := a p - δ - a q
    have hrearr : u ^ d * v ^ δ + v ^ d * u ^ δ ≤ u ^ d * u ^ δ + v ^ d * v ^ δ :=
      (le_total u v).elim
        (fun h => mul_add_mul_le_mul_add_mul (pow_le_pow_left₀ (hx _) h _)
          (pow_le_pow_left₀ (hx _) h _))
        (fun h => mul_add_mul_le_mul_add_mul' (pow_le_pow_left₀ (hx _) h _)
          (pow_le_pow_left₀ (hx _) h _))
    rw [show a p - δ = a q + d by omega, show a p = a q + d + δ by omega]
    simp only [pow_add]
    calc u ^ a q * u ^ d * (v ^ a q * v ^ δ) + v ^ a q * v ^ d * (u ^ a q * u ^ δ)
        = u ^ a q * v ^ a q * (u ^ d * v ^ δ + v ^ d * u ^ δ) := by ring
      _ ≤ u ^ a q * v ^ a q * (u ^ d * u ^ δ + v ^ d * v ^ δ) :=
          mul_le_mul_of_nonneg_left hrearr (mul_nonneg (pow_nonneg (hx _) _) (pow_nonneg (hx _) _))
      _ = u ^ a q * u ^ d * u ^ δ * v ^ a q + v ^ a q * v ^ d * v ^ δ * u ^ a q := by ring
  have hd (e : Fin n → ℕ) : muirheadSymSum e x + muirheadSymSum e x =
      ∑ σ : Equiv.Perm (Fin n),
        ((∏ i, x (σ i) ^ e i) + ∏ i, x ((σ * Equiv.swap p q) i) ^ e i) := by
    rw [Finset.sum_add_distrib]
    exact congrArg (muirheadSymSum e x + ·)
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap p q)) (fun τ => ∏ i, x (τ i) ^ e i)).symm
  refine le_of_not_gt fun hgt => not_lt_of_ge ?_ (add_lt_add hgt hgt)
  rw [hd a', hd a]
  exact Finset.sum_le_sum fun σ _ => hswap σ

private theorem vecMajorizes_antitone_nat_iff_int {n : ℕ} {a b : Fin n → ℕ}
    (ha : Antitone a) (hb : Antitone b) :
    VecMajorizes a b ↔ VecMajorizes (fun i => (a i : ℤ)) (fun i => (b i : ℤ)) := by
  have haZ : Antitone (fun i => (a i : ℤ)) := fun _ _ h => Int.ofNat_le.mpr (ha h)
  have hbZ : Antitone (fun i => (b i : ℤ)) := fun _ _ h => Int.ofNat_le.mpr (hb h)
  simp only [VecMajorizes, vecSortDesc_eq_self_of_antitone ha, vecSortDesc_eq_self_of_antitone hb,
    vecSortDesc_eq_self_of_antitone haZ, vecSortDesc_eq_self_of_antitone hbZ, ← Nat.cast_sum,
    Nat.cast_le, Nat.cast_inj]

private theorem vecMajorizes_nat_antitone_muirhead_le {F : Type u} [CommSemiring F] [LinearOrder F]
    [IsStrictOrderedRing F] [ExistsAddOfLE F] {n : ℕ} {a b : Fin n → ℕ}
    (ha : Antitone a) (hb : Antitone b) (hmaj : VecMajorizes a b)
    {x : Fin n → F} (hx : ∀ i : Fin n, 0 ≤ x i) :
    muirheadSymSum b x ≤ muirheadSymSum a x := by
  by_cases hab : a = b
  · rw [hab]
  · obtain ⟨p, q, δ, hpq, hδpos, hbp, hbq, ha'Z_anti, ha'Z_maj, hltZ⟩ :=
      antitone_majorization_pinch_step (fun _ _ h => Int.ofNat_le.mpr (ha h))
        (fun _ _ h => Int.ofNat_le.mpr (hb h))
        ((vecMajorizes_antitone_nat_iff_int ha hb).mp hmaj)
        (fun h => hab (funext fun i => Int.ofNat.inj (congrFun h i)))
    let a' : Fin n → ℕ :=
      fun i => if i = p then a p - δ.toNat else if i = q then a q + δ.toNat else a i
    have ha'_cast (i : Fin n) : (a' i : ℤ) =
        if i = p then (a p : ℤ) - δ else if i = q then (a q : ℤ) + δ else (a i : ℤ) := by
      dsimp only [a']
      split_ifs <;> omega
    have ha'_anti : Antitone a' := fun _ _ h =>
      Int.ofNat_le.mp (by simpa only [ha'_cast] using ha'Z_anti h)
    have hcard : (Finset.univ.filter fun r => a' r ≠ b r).card <
        (Finset.univ.filter fun r => a r ≠ b r).card := by
      simpa only [show ∀ c : Fin n → ℕ, (Finset.univ.filter fun r => c r ≠ b r) =
          Finset.univ.filter fun r => (c r : ℤ) ≠ (b r : ℤ) from
        fun _ => Finset.filter_congr fun _ _ => by simp only [ne_eq, Int.ofNat_inj],
        ha'_cast] using hltZ
    exact (vecMajorizes_nat_antitone_muirhead_le ha'_anti hb
      ((vecMajorizes_antitone_nat_iff_int ha'_anti hb).mpr
        (by simpa only [show (fun i => (a' i : ℤ)) = _ from funext ha'_cast] using ha'Z_maj))
      hx).trans (muirhead_pinch_le hpq.ne (by have := hb hpq.le; omega) (by omega) hx)
termination_by (Finset.univ.filter fun r : Fin n => a r ≠ b r).card
decreasing_by exact hcard

private theorem muirheadSymSum_sortDesc {F : Type u} [CommSemiring F] {n : ℕ}
    (c : Fin n → ℕ) (x : Fin n → F) :
    muirheadSymSum (vecSortDesc c) x = muirheadSymSum c x := by
  let σ := Tuple.sortDesc c
  simp only [muirheadSymSum, vecSortDesc, Function.comp_apply]
  refine (Equiv.sum_comp (Equiv.mulRight σ) (fun τ => ∏ i, x (τ i) ^ c (σ i))).symm.trans ?_
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine (Equiv.prod_comp σ⁻¹ (fun i => x ((τ * σ) i) ^ c (σ i))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- Nonnegative Muirhead inequality ([Muirhead1903], integer exponents `Fin n → ℕ`): over every
linearly ordered commutative semiring `F` with `ExistsAddOfLE` (covering `ℕ`, `ℤ`, `ℚ`, `ℝ≥0`,
`ℝ`), if `a` majorizes `b` on `Fin n → ℕ`, then `muirheadSymSum b x ≤ muirheadSymSum a x` for
every nonnegative `x : Fin n → F`. -/
theorem muirhead_symmetric_ineq_of_nonneg {F : Type u} [CommSemiring F] [LinearOrder F]
    [IsStrictOrderedRing F] [ExistsAddOfLE F] {n : ℕ} {a b : Fin n → ℕ}
    (hmaj : VecMajorizes a b) {x : Fin n → F} (hx : ∀ i : Fin n, 0 ≤ x i) :
    muirheadSymSum b x ≤ muirheadSymSum a x := by
  rw [← muirheadSymSum_sortDesc a x, ← muirheadSymSum_sortDesc b x]
  exact vecMajorizes_nat_antitone_muirhead_le (Tuple.antitone_sortDesc a)
    (Tuple.antitone_sortDesc b) (vecMajorizes_sortDesc hmaj) hx

private theorem antitone_sum_perm_le {n : ℕ} {a : Fin n → ℕ} (ha : Antitone a)
    (k : Fin n) (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, if σ i ≤ k then a i else 0) ≤ ∑ i ∈ Finset.Iic k, a i := by
  have hf : Antitone (fun i : Fin n => if i ≤ k then (1 : ℕ) else 0) := fun i j hij => by
    dsimp only; split_ifs <;> grind
  simpa only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_ge_eq_Iic] using
    (hf.monovary ha).sum_comp_perm_mul_le_sum_mul (σ := σ)

/-- **R. F. Muirhead's Symmetric Mean Theorem ([Muirhead1903], Integer-Exponent Exact `iff`):**
over every linearly ordered field `F`, `muirheadSymSum b x ≤ muirheadSymSum a x` holds for all
strictly positive `x : Fin n → F` iff `VecMajorizes a b` on `Fin n → ℕ`. This formalizes
Muirhead's original nonnegative-integer-exponent theorem ([Muirhead1903]), rather than the
real-exponent extension in [HardyLittlewoodPolya1934] (Section 2.18, Theorem 45). -/
theorem muirhead_symmetric_ineq_iff {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (a b : Fin n → ℕ) :
    (∀ x : Fin n → F, (∀ i : Fin n, 0 < x i) → muirheadSymSum b x ≤ muirheadSymSum a x) ↔
      VecMajorizes a b := by
  refine ⟨fun hall => ?_, fun hmaj x hx =>
    muirhead_symmetric_ineq_of_nonneg hmaj fun i => (hx i).le⟩
  have hfact_pos : (0 : F) < (n.factorial : F) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow (r : F) (hr : 0 < r) : r ^ (∑ i, b i) ≤ r ^ (∑ i, a i) := by
    refine le_of_mul_le_mul_left ?_ hfact_pos
    simpa [muirheadSymSum, Finset.prod_pow_eq_pow_sum, Fintype.card_perm] using
      hall (fun _ => r) fun _ => hr
  have hsum_eq : ∑ i, b i = ∑ i, a i := le_antisymm
    ((pow_le_pow_iff_right₀ (by norm_num : (1 : F) < 2)).1 (hpow 2 (by norm_num)))
    ((pow_le_pow_iff_right₀ (by norm_num : (1 : F) < 2)).1 <| by
      have h := hpow 2⁻¹ (inv_pos.mpr (by norm_num))
      rwa [inv_pow, inv_pow, inv_le_inv₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)] at h)
  refine ⟨fun k => ?_, hsum_eq⟩
  let t : F := (n.factorial + 1 : F)
  have ht1 : (1 : F) < t := by linarith
  let x : Fin n → F := fun i => if i ≤ k then t else 1
  have hxpos : ∀ i, 0 < x i := fun i => by dsimp [x]; split_ifs <;> linarith
  have hterm (c : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
      ∏ i, x (σ i) ^ c i = t ^ (∑ i, if σ i ≤ k then c i else 0) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by dsimp [x]; split_ifs <;> simp
  have hlb : t ^ (∑ i ∈ Finset.Iic k, vecSortDesc b i) ≤ muirheadSymSum (vecSortDesc b) x := by
    refine le_trans (le_of_eq ?_) <| Finset.single_le_sum
      (f := fun σ : Equiv.Perm (Fin n) => ∏ i, x (σ i) ^ vecSortDesc b i)
      (fun _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg (hxpos _).le _) (Finset.mem_univ 1)
    rw [hterm, ← Finset.filter_ge_eq_Iic, Finset.sum_filter]
    simp only [Equiv.Perm.coe_one, id_eq]
    congr 1
  have hub : muirheadSymSum (vecSortDesc a) x ≤
      (n.factorial : F) * t ^ (∑ i ∈ Finset.Iic k, vecSortDesc a i) :=
    (Finset.sum_le_sum (g := fun _ => t ^ ∑ i ∈ Finset.Iic k, vecSortDesc a i) fun σ _ =>
      hterm _ σ ▸ pow_le_pow_right₀ ht1.le (antitone_sum_perm_le (Tuple.antitone_sortDesc a) k σ)
      ).trans_eq (by simp [Fintype.card_perm])
  by_contra hgt
  have hstrict := mul_lt_mul_of_pos_right (by linarith : (n.factorial : F) < t)
    (pow_pos (lt_trans zero_lt_one ht1) (∑ i ∈ Finset.Iic k, vecSortDesc a i))
  have hineq : muirheadSymSum (vecSortDesc b) x ≤ muirheadSymSum (vecSortDesc a) x := by
    rw [muirheadSymSum_sortDesc, muirheadSymSum_sortDesc]
    exact hall x hxpos
  linarith [hlb.trans (hineq.trans hub),
    pow_succ' t _ ▸ pow_le_pow_right₀ ht1.le (Nat.lt_of_not_ge hgt)]

private theorem prod_le_pow_of_sum_eq_mul {F : Type u} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {y : Fin n → F} {c : F}
    (hy : ∀ i, 0 ≤ y i) (hsum : ∑ i, y i = (n : F) * c) :
    ∏ i, y i ≤ c ^ n ∧ ((∃ i, y i ≠ c) → ∏ i, y i < c ^ n) := by
  by_cases hall : ∀ i, y i = c
  · simp [hall]
  · have hsum_c : ∑ _i : Fin n, c = ∑ i, y i := by simp [hsum]
    obtain ⟨j, hj⟩ := not_forall.mp hall
    obtain ⟨p, hp⟩ : ∃ p, y p < c := by
      by_contra! h
      exact (Finset.sum_lt_sum (fun i _ => h i)
        ⟨j, Finset.mem_univ j, lt_of_le_of_ne (h j) (Ne.symm hj)⟩).ne hsum_c
    obtain ⟨q, hq⟩ : ∃ q, c < y q := by
      by_contra! h
      exact (Finset.sum_lt_sum (fun i _ => h i)
        ⟨j, Finset.mem_univ j, lt_of_le_of_ne (h j) hj⟩).ne hsum_c.symm
    have hpq : p ≠ q := fun h => lt_asymm hp (h ▸ hq)
    let y' : Fin n → F := fun i => if i = p then c else if i = q then y p + y q - c else y i
    have hsum' : ∑ i, y' i = (n : F) * c := by
      rw [sum_two_ite hpq Finset.univ y c (y p + y q - c), hsum]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    have hcard : (Finset.univ.filter fun i => y' i ≠ c).card <
        (Finset.univ.filter fun i => y i ≠ c).card :=
      card_filter_two_ite_lt hpq hp.ne hq.ne' (Or.inl rfl)
    have hle' := (prod_le_pow_of_sum_eq_mul
      (fun i => by dsimp [y']; split_ifs <;> linarith [hy p, hy i]) hsum').1
    set R := ∏ i ∈ (Finset.univ.erase p).erase q, y i
    have hprod_y' : ∏ i, y' i = y' p * y' q * R := (prod_eq_mul_mul_erase hpq y').trans <|
      congrArg _ <| Finset.prod_congr rfl fun i hi => by
        simp [y', Finset.ne_of_mem_erase hi, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)]
    have hstrict : ∏ i, y i < c ^ n :=
      (eq_or_lt_of_le (show 0 ≤ R from Finset.prod_nonneg fun i _ => hy i)).elim
        (fun hR0 => by
          dsimp only [R] at hR0
          rw [prod_eq_mul_mul_erase hpq y, ← hR0, mul_zero]
          exact pow_pos (lt_of_le_of_lt (hy p) hp) n)
        (fun hRpos => (prod_eq_mul_mul_erase hpq y ▸ hprod_y' ▸ mul_lt_mul_of_pos_right
          (by simp only [y', ↓reduceIte, hpq.symm]; nlinarith : y p * y q < y' p * y' q)
          hRpos).trans_le hle')
    exact ⟨hstrict.le, fun _ => hstrict⟩
termination_by (Finset.univ.filter fun i : Fin n => y i ≠ c).card
decreasing_by exact hcard

/-- **Ordered-Ring `n`-Variable AM–GM Inequality:** over every linearly ordered commutative ring
`F` and for every `n : ℕ` and nonnegative `x : Fin n → F`,
`(∏ i, x i) * (n : F) ^ n ≤ (∑ i, x i) ^ n` (proved algebraically by finite coordinate pinching
without roots or division). -/
theorem ordered_ring_am_gm {F : Type u} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} {x : Fin n → F} (hx : ∀ i : Fin n, 0 ≤ x i) :
    (∏ i : Fin n, x i) * (n : F) ^ n ≤ (∑ i : Fin n, x i) ^ n := by
  have h := (prod_le_pow_of_sum_eq_mul (fun i => mul_nonneg (Nat.cast_nonneg n) (hx i))
    (by rw [← Finset.mul_sum] : ∑ i, (n : F) * x i = (n : F) * ∑ i, x i)).1
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_comm] using h

/-- **Exact Equality Characterization of AM–GM (All Linearly Ordered Commutative Rings):** for
nonnegative `x : Fin n → F`, `(∏ i, x i) * (n : F) ^ n = (∑ i, x i) ^ n` iff all coordinates of
`x` are equal (`∀ i j, x i = x j`). -/
theorem ordered_ring_am_gm_eq_iff {F : Type u} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} {x : Fin n → F} (hx : ∀ i : Fin n, 0 ≤ x i) :
    (∏ i : Fin n, x i) * (n : F) ^ n = (∑ i : Fin n, x i) ^ n ↔ ∀ i j : Fin n, x i = x j := by
  constructor
  · intro heq i j
    have hall : ∀ k, (n : F) * x k = ∑ r, x r := by
      by_contra! hne
      have hlt := (prod_le_pow_of_sum_eq_mul (fun k => mul_nonneg (Nat.cast_nonneg n) (hx k))
        (by rw [← Finset.mul_sum] : ∑ k, (n : F) * x k = (n : F) * ∑ k, x k)).2 hne
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_comm] at hlt
      exact hlt.ne heq
    exact mul_left_cancel₀ (Nat.cast_pos.mpr (Fin.pos i)).ne' ((hall i).trans (hall j).symm)
  · intro hall
    rcases n with _ | m
    · simp
    · simp [fun i : Fin (m + 1) => hall i 0, mul_pow, mul_comm]

end Cslib.LinearAlgebra.Majorization
