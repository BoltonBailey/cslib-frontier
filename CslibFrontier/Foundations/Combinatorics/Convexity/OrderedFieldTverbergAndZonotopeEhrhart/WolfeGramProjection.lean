/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Defs.LinearOrder

import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordered-Field Gram Projection, Wolfe Simplex, and Kirchberger Primitives

Purely algebraic, zero-`Real` (`assert_not_exists Real`) convex-geometry infrastructure over an
arbitrary linearly ordered field `K` (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`):
indexed convex hulls, rational Gram-matrix affine projection, the origin case of Wolfe's (1976)
minimum squared-distance simplex theorem, strict hyperplane separation via disjoint convex hulls,
and unit-sharpness of Kirchberger's `d + 1` threshold.

## Main definitions

* `Cslib.Combinatorics.OrderedFieldConvexity.InIndexedHull`: membership in the convex hull of an
  indexed finite family over `K^d`.
* `Cslib.Combinatorics.OrderedFieldConvexity.StrictlySeparated`: strict affine hyperplane
  separation between finite subsets of `K^d`.
* `Cslib.Combinatorics.OrderedFieldConvexity.sqNorm`: algebraic squared Euclidean norm
  `dotProduct x x` over `K^d` (requiring no square roots or completeness).

## Main results

* `Cslib.Combinatorics.OrderedFieldConvexity.exists_simplex_min_sqDist_origin`: origin case of
  Wolfe's minimum squared-distance simplex theorem over every ordered field `K`.
* `Cslib.Combinatorics.OrderedFieldConvexity.strictlySeparated_iff_disjoint_hull`: equivalence of
  disjoint convex hulls and strict hyperplane separation for finite subsets of `K^d`.
* `Cslib.Combinatorics.OrderedFieldConvexity.exists_not_strictlySeparated_with_all_sub_d_add_one`:
  unit-sharpness of Kirchberger's `d + 2` threshold at `d + 1` for every `d ≥ 1`.

## Implementation notes

All projection and optimization arguments stay strictly inside the base ordered field `K` by
minimizing `sqNorm x = dotProduct x x` over the finitely many affinely independent faces whose
orthogonal Gram-matrix projection weights are nonnegative (`IsFeasibleAffineProj`), avoiding
topological compactness, square roots, and `Real`.

## References

* C. Carathéodory, *Über den Variabilitätsbereich der Koeffizienten von Potenzreihen*, Math. Ann.
  64:95–115, 1907.
* P. Kirchberger, *Über Tschebyschefsche Annäherungsmethoden*, Math. Ann. 57:509–540, 1903
  [Kirchberger1903].
* P. Wolfe, *Finding the nearest point in a polytope*, Math. Programming 11:128–149, 1976
  [Wolfe1976].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.OrderedFieldConvexity

open Finset

universe u

section OrderedFieldBasics

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ}

/-- Membership in the convex hull of an indexed finite family `p : ι → Fin d → K` over `A`. -/
@[expose] def InIndexedHull {ι : Type*} (p : ι → Fin d → K) (A : Finset ι)
    (x : Fin d → K) : Prop :=
  ∃ w : ι → K, (∀ i ∈ A, 0 ≤ w i) ∧ (∑ i ∈ A, w i = 1) ∧ x = ∑ i ∈ A, w i • p i

/-- A convex combination of elements in `S` belongs to `convexHull K S`. -/
theorem sum_smul_mem_convexHull {ι : Type*} {S : Set (Fin d → K)}
    {t : Finset ι} {p : ι → Fin d → K} {w : ι → K}
    (hp : ∀ i ∈ t, p i ∈ S) (hw : ∀ i ∈ t, 0 ≤ w i) (hsum : ∑ i ∈ t, w i = 1) :
    (∑ i ∈ t, w i • p i) ∈ convexHull K S := by
  rw [← t.centerMass_eq_of_sum_1 p hsum]
  exact t.centerMass_mem_convexHull hw (hsum ▸ zero_lt_one) hp

/-- A convex combination of a hull point `q` and a vertex `v i₀` remains in the indexed hull. -/
theorem inIndexedHull_lineSegment {k : ℕ} {v : Fin k → Fin d → K} {q : Fin d → K}
    {i₀ : Fin k} {t : K} (hq : InIndexedHull v univ q) (ht_nn : 0 ≤ t) (ht_le : t ≤ 1) :
    InIndexedHull v univ ((1 - t) • q + t • v i₀) := by
  obtain ⟨w, hw_nn, hw_sum, rfl⟩ := hq
  refine ⟨fun i => (1 - t) * w i + if i = i₀ then t else 0, fun i _ => ?_, ?_, ?_⟩
  · have h1 : 0 ≤ (1 - t) * w i := mul_nonneg (sub_nonneg.2 ht_le) (hw_nn i (mem_univ i))
    dsimp only
    split_ifs <;> linarith
  · rw [sum_add_distrib, ← mul_sum, hw_sum, sum_ite_eq' univ i₀]
    simp only [mem_univ, ↓reduceIte, mul_one, sub_add_cancel]
  · simp_rw [add_smul, sum_add_distrib, mul_smul, ← smul_sum, ite_smul, zero_smul, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]

end OrderedFieldBasics

section SqNormAndDotProduct

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ}

/-- Algebraic squared Euclidean norm `⟨x, x⟩` over an arbitrary ordered field `K`. -/
@[expose] def sqNorm (x : Fin d → K) : K := dotProduct x x

/-- The squared norm `sqNorm x` is nonnegative over any ordered field. -/
private theorem sqNorm_nonneg (x : Fin d → K) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg (s := univ) fun j _ => mul_self_nonneg (x j)

/-- A vector has zero squared norm if and only if it is the zero vector. -/
private theorem sqNorm_eq_zero_iff {x : Fin d → K} : sqNorm x = 0 ↔ x = 0 :=
  ⟨fun h => funext fun j => mul_self_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg (s := univ) fun i _ => mul_self_nonneg (x i)).1 h j (mem_univ j)),
    fun h => by simp only [h, sqNorm, dotProduct_zero]⟩

/-- Every nonzero vector has strictly positive squared norm. -/
theorem sqNorm_pos_of_ne_zero {x : Fin d → K} (hx : x ≠ 0) : 0 < sqNorm x :=
  lt_of_le_of_ne (sqNorm_nonneg x) (fun h => hx (sqNorm_eq_zero_iff.mp h.symm))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Quadratic expansion of `sqNorm (q + t • u)`. -/
private theorem sqNorm_add_smul (q u : Fin d → K) (t : K) :
    sqNorm (q + t • u) = sqNorm q + 2 * t * dotProduct q u + t * t * sqNorm u := by
  sum_ring [sqNorm, dotProduct, Pi.add_apply, Pi.smul_apply]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Quadratic expansion of `sqNorm (a + b)`. -/
private theorem sqNorm_add_eq (a b : Fin d → K) :
    sqNorm (a + b) = sqNorm a + 2 * dotProduct a b + sqNorm b := by
  simpa only [one_smul, mul_one, one_mul] using sqNorm_add_smul a b 1

end SqNormAndDotProduct

/-! ### Wolfe's Rational Gram-Matrix Affine Projection and Minimum-Norm Simplex -/

section WolfeGramProjection

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ}

private def AffIndep {k : ℕ} (v : Fin k → Fin d → K) (S : Finset (Fin k)) : Prop :=
  ∀ c : Fin k → K, (∑ i ∈ S, c i = 0) → (∑ i ∈ S, c i • v i = 0) → ∀ i ∈ S, c i = 0

/-- A nonempty affinely independent face `S` with nonnegative affine-projection weights `α`
whose barycenter is orthogonal to every edge `v i - v j` of `S`. -/
private structure IsFeasibleAffineProj {k : ℕ} (v : Fin k → Fin d → K)
    (S : Finset (Fin k)) (α : Fin k → K) : Prop where
  nonempty : S.Nonempty
  affIndep : AffIndep v S
  weights_nonneg : ∀ i ∈ S, 0 ≤ α i
  weights_sum : ∑ i ∈ S, α i = 1
  orth : ∀ i ∈ S, ∀ j ∈ S, dotProduct (∑ l ∈ S, α l • v l) (v i - v j) = 0

/-- Extending weights `c` on `S.erase s₀` to `S` with prescribed total sum `s`. -/
private def affineExt {k : ℕ} (S : Finset (Fin k)) (s₀ : Fin k)
    (c : ↥(S.erase s₀) → K) (s : K) : Fin k → K := fun i =>
  if h : i ∈ S.erase s₀ then c ⟨i, h⟩ else if i = s₀ then s - ∑ a : ↥(S.erase s₀), c a else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem gramMatrix_sqNorm_eq {ι : Type*} [Fintype ι] (u : ι → Fin d → K) (c : ι → K) :
    sqNorm (∑ a : ι, c a • u a) =
      dotProduct c ((Matrix.of fun a b : ι => dotProduct (u a) (u b)).mulVec c) := by
  sum_ring [sqNorm, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem affine_ext_sum_and_vec {k : ℕ} (v : Fin k → Fin d → K)
    {S : Finset (Fin k)} {s₀ : Fin k} (hs₀ : s₀ ∈ S) (c : ↥(S.erase s₀) → K) (s : K) :
    (∑ i ∈ S, affineExt S s₀ c s i = s) ∧
      (∑ i ∈ S, affineExt S s₀ c s i • v i =
        s • v s₀ + ∑ a : ↥(S.erase s₀), c a • (v a.val - v s₀)) := by
  let T : Finset (Fin k) := S.erase s₀
  have h0 : affineExt S s₀ c s s₀ = s - ∑ a : T, c a := by
    simp only [affineExt, T, notMem_erase, ↓reduceDIte, ↓reduceIte]
  have hT : ∑ i ∈ T, affineExt S s₀ c s i = ∑ a : T, c a :=
    (sum_attach T _).symm.trans
      (sum_congr rfl fun a _ => by simp only [affineExt, T, a.property, ↓reduceDIte])
  have hTv : ∑ i ∈ T, affineExt S s₀ c s i • v i = ∑ a : T, c a • v a.val :=
    (sum_attach T _).symm.trans
      (sum_congr rfl fun a _ => by simp only [affineExt, T, a.property, ↓reduceDIte])
  refine ⟨?_, ?_⟩
  · rw [← add_sum_erase S (affineExt S s₀ c s) hs₀]
    change affineExt S s₀ c s s₀ + ∑ i ∈ T, affineExt S s₀ c s i = s
    rw [h0, hT, sub_add_cancel]
  · rw [← add_sum_erase S (fun i => affineExt S s₀ c s i • v i) hs₀]
    change affineExt S s₀ c s s₀ • v s₀ + ∑ i ∈ T, affineExt S s₀ c s i • v i = _
    funext j
    sum_ring [h0, hTv, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]

private theorem gramMatrix_mulVecLin_injective {k : ℕ} (v : Fin k → Fin d → K)
    {S : Finset (Fin k)} {s₀ : Fin k} (hs₀ : s₀ ∈ S) (haff : AffIndep v S) :
    Function.Injective
      (Matrix.of fun a b : ↥(S.erase s₀) =>
        dotProduct (v a.val - v s₀) (v b.val - v s₀)).mulVecLin := by
  let T : Finset (Fin k) := S.erase s₀
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  have hGc : (Matrix.of fun a b : T => dotProduct (v a.val - v s₀) (v b.val - v s₀)).mulVec c = 0 :=
    LinearMap.mem_ker.1 hc
  have hu0 : ∑ a : T, c a • (v a.val - v s₀) = 0 :=
    sqNorm_eq_zero_iff.1 ((gramMatrix_sqNorm_eq _ c).trans (by rw [hGc, dotProduct_zero]))
  obtain ⟨hsum_c, hvec_c⟩ := affine_ext_sum_and_vec v hs₀ c 0
  rw [zero_smul, zero_add, hu0] at hvec_c
  funext a
  simpa only [affineExt, T, a.property, ↓reduceDIte, Pi.zero_apply] using
    haff (affineExt S s₀ c 0) hsum_c hvec_c a.val (mem_of_mem_erase a.property)

private theorem exists_affine_proj {k : ℕ} (v : Fin k → Fin d → K) {S : Finset (Fin k)}
    (hSne : S.Nonempty) (haff : AffIndep v S) :
    ∃ α : Fin k → K, (∑ i ∈ S, α i = 1) ∧
      ∀ i ∈ S, ∀ j ∈ S, dotProduct (∑ l ∈ S, α l • v l) (v i - v j) = 0 := by
  let s₀ : Fin k := S.min' hSne
  have hs₀ : s₀ ∈ S := S.min'_mem hSne
  let T : Finset (Fin k) := S.erase s₀
  let u : T → Fin d → K := fun a => v a.val - v s₀
  let G : Matrix T T K := Matrix.of fun a b => dotProduct (u a) (u b)
  obtain ⟨αT, hαT⟩ := (LinearMap.injective_iff_surjective.1
    (gramMatrix_mulVecLin_injective v hs₀ haff)) fun a : T => -dotProduct (u a) (v s₀)
  obtain ⟨hsum_α, hq_eq⟩ := affine_ext_sum_and_vec v hs₀ αT 1
  rw [one_smul] at hq_eq
  have horth_s₀ : ∀ i ∈ S, dotProduct (∑ l ∈ S, affineExt S s₀ αT 1 l • v l) (v i - v s₀) = 0 := by
    intro i hi
    by_cases his : i = s₀
    · simp only [his, sub_self, dotProduct_zero]
    · have hiT : i ∈ T := mem_erase.2 ⟨his, hi⟩
      have hrow := congrFun hαT ⟨i, hiT⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply] at hrow
      rw [hq_eq, dotProduct_comm]
      change dotProduct (u ⟨i, hiT⟩) (v s₀ + ∑ a : T, αT a • u a) = 0
      rw [dotProduct_add, dotProduct_sum,
        sum_congr rfl fun a _ => by rw [dotProduct_smul, smul_eq_mul, mul_comm]]
      exact (congrArg (dotProduct (u ⟨i, hiT⟩) (v s₀) + ·) hrow).trans (add_neg_cancel _)
  refine ⟨affineExt S s₀ αT 1, hsum_α, fun i hi j hj => ?_⟩
  rw [show v i - v j = (v i - v s₀) - (v j - v s₀) by abel, dotProduct_sub,
    horth_s₀ i hi, horth_s₀ j hj, sub_self]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem pythagoras_of_affine_proj {k : ℕ} {v : Fin k → Fin d → K} {S : Finset (Fin k)}
    {α β : Fin k → K} (hsum_α : ∑ i ∈ S, α i = 1) (hsum_β : ∑ i ∈ S, β i = 1)
    (horth : ∀ i ∈ S, ∀ j ∈ S, dotProduct (∑ l ∈ S, α l • v l) (v i - v j) = 0) :
    dotProduct (∑ l ∈ S, α l • v l) ((∑ l ∈ S, β l • v l) - (∑ l ∈ S, α l • v l)) = 0 ∧
      sqNorm (∑ l ∈ S, β l • v l) =
        sqNorm (∑ l ∈ S, α l • v l) +
          sqNorm ((∑ l ∈ S, β l • v l) - (∑ l ∈ S, α l • v l)) := by
  set q := ∑ l ∈ S, α l • v l
  set y := ∑ l ∈ S, β l • v l
  obtain ⟨s₀, hs₀⟩ : S.Nonempty := ne_empty_iff_nonempty.1 fun h => by
    rw [h, sum_empty] at hsum_α
    exact zero_ne_one hsum_α
  have hy_sub : y - q = ∑ i ∈ S, (β i - α i) • (v i - v s₀) := by
    funext t
    simp only [y, q, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : ∑ i ∈ S, (β i - α i) * (v i t - v s₀ t) =
        (∑ i ∈ S, β i * v i t - ∑ i ∈ S, α i * v i t) -
          (∑ i ∈ S, β i - ∑ i ∈ S, α i) * v s₀ t := by
      sum_ring
    rw [h1, hsum_β, hsum_α, sub_self, zero_mul, sub_zero]
  have hdot : dotProduct q (y - q) = 0 := by
    rw [hy_sub, dotProduct_sum]
    exact sum_eq_zero fun i hi => by rw [dotProduct_smul, smul_eq_mul, horth i hi s₀ hs₀, mul_zero]
  refine ⟨hdot, ?_⟩
  conv_lhs => rw [show y = q + (y - q) by abel]
  rw [sqNorm_add_eq, hdot, mul_zero, add_zero]

/-- Carathéodory ratio-test weight elimination: given a nontrivial affine dependence `c` on `U`
and nonnegative convex weights `β` on `U`, subtracting a nonnegative multiple of `c` zeroes some
coordinate `i₀ ∈ U` while preserving nonnegativity, sum `1`, and the barycenter. -/
theorem exists_caratheodory_drop {k : ℕ} {v : Fin k → Fin d → K} {U : Finset (Fin k)}
    {β c : Fin k → K} (hβ_nn : ∀ i ∈ U, 0 ≤ β i) (hβ_sum : ∑ i ∈ U, β i = 1)
    (hc_sum : ∑ i ∈ U, c i = 0) (hc_vec : ∑ i ∈ U, c i • v i = 0)
    (hc_ne : ∃ i ∈ U, c i ≠ 0) :
    ∃ (i₀ : Fin k) (β' : Fin k → K), i₀ ∈ U ∧ β' i₀ = 0 ∧
      (∀ i ∈ U, 0 ≤ β' i) ∧ (∑ i ∈ U, β' i = 1) ∧
      (∑ i ∈ U, β' i • v i = ∑ i ∈ U, β i • v i) := by
  let P : Finset (Fin k) := U.filter fun i => 0 < c i
  have hPne : P.Nonempty := by
    by_contra hemp
    have hle0 : ∀ i ∈ U, c i ≤ 0 := fun i hiU => not_lt.1 fun hgt =>
      notMem_empty i (not_nonempty_iff_eq_empty.1 hemp ▸ mem_filter.2 ⟨hiU, hgt⟩)
    have hall0 := (sum_eq_zero_iff_of_nonneg fun i hi => neg_nonneg.2 (hle0 i hi)).1
      (by rw [sum_neg_distrib, hc_sum, neg_zero])
    obtain ⟨i₁, hi₁U, hci₁⟩ := hc_ne
    exact hci₁ (neg_eq_zero.1 (hall0 i₁ hi₁U))
  obtain ⟨i₀, hi₀P, hmin⟩ := exists_min_image P (fun i => β i / c i) hPne
  obtain ⟨hi₀U, hci₀⟩ := mem_filter.1 hi₀P
  let t : K := β i₀ / c i₀
  refine ⟨i₀, fun i => β i - t * c i, hi₀U,
    by simp only [t, div_mul_cancel₀ _ hci₀.ne', sub_self], fun i hiU => ?_, ?_, ?_⟩
  · by_cases hci : 0 < c i
    · linarith [(le_div_iff₀ hci).1 (hmin i (mem_filter.2 ⟨hiU, hci⟩))]
    · linarith [hβ_nn i hiU, mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hβ_nn i₀ hi₀U) hci₀.le)
        (not_lt.1 hci)]
  · rw [sum_sub_distrib, ← mul_sum, hc_sum, mul_zero, sub_zero, hβ_sum]
  · simp_rw [sub_smul, sum_sub_distrib, mul_smul, ← smul_sum, hc_vec, smul_zero, sub_zero]

/-- Wolfe face-projection step: if the affine projection weights `α` on `U` have a negative entry,
moving from feasible weights `β` toward `α` hits a proper face `U.erase i₀` with no larger squared
norm. -/
private theorem exists_wolfe_face_step {k : ℕ} {v : Fin k → Fin d → K} {U : Finset (Fin k)}
    {β α : Fin k → K} (hβ_nn : ∀ i ∈ U, 0 ≤ β i) (hβ_sum : ∑ i ∈ U, β i = 1)
    (hα_sum : ∑ i ∈ U, α i = 1)
    (hα_orth : ∀ i ∈ U, ∀ j ∈ U, dotProduct (∑ l ∈ U, α l • v l) (v i - v j) = 0)
    (hneg : ∃ i ∈ U, α i < 0) :
    ∃ (i₀ : Fin k) (x' : Fin d → K), i₀ ∈ U ∧ InIndexedHull v (U.erase i₀) x' ∧
      sqNorm x' ≤ sqNorm (∑ i ∈ U, β i • v i) := by
  let N : Finset (Fin k) := U.filter fun i => α i < 0
  have hNne : N.Nonempty := hneg.imp fun i ⟨hiU, hαi⟩ => mem_filter.2 ⟨hiU, hαi⟩
  obtain ⟨i₀, hi₀N, hmin⟩ := exists_min_image N (fun i => β i / (β i - α i)) hNne
  obtain ⟨hi₀U, hαi₀⟩ := mem_filter.1 hi₀N
  have hdenom_pos : 0 < β i₀ - α i₀ := by linarith [hβ_nn i₀ hi₀U]
  let lam : K := β i₀ / (β i₀ - α i₀)
  have hlam_nn : 0 ≤ lam := div_nonneg (hβ_nn i₀ hi₀U) hdenom_pos.le
  have hlam_lt1 : lam < 1 := (div_lt_one hdenom_pos).2 (by linarith)
  let β' : Fin k → K := fun i => (1 - lam) * β i + lam * α i
  have hβ'_i₀ : β' i₀ = 0 := by
    dsimp only [β', lam]
    field_simp [hdenom_pos.ne']
    ring
  have hβ'_nn : ∀ i ∈ U, 0 ≤ β' i := fun i hiU => by
    dsimp only [β']
    by_cases hαi : α i < 0
    · linarith [(le_div_iff₀ (by linarith [hβ_nn i hiU] : 0 < β i - α i)).1
        (hmin i (mem_filter.2 ⟨hiU, hαi⟩))]
    · exact add_nonneg (mul_nonneg (by linarith) (hβ_nn i hiU)) (mul_nonneg hlam_nn (not_lt.1 hαi))
  have hβ'_sum : ∑ i ∈ U.erase i₀, β' i = 1 := by
    rw [← zero_add (∑ i ∈ U.erase i₀, β' i), ← hβ'_i₀, add_sum_erase U β' hi₀U]
    dsimp only [β']
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hβ_sum, hα_sum]
    ring
  let x' : Fin d → K := ∑ i ∈ U.erase i₀, β' i • v i
  set qU := ∑ i ∈ U, α i • v i
  set xU := ∑ i ∈ U, β i • v i
  have hx'_eq : x' = qU + (1 - lam) • (xU - qU) := by
    have hfull : x' = (1 - lam) • xU + lam • qU := by
      dsimp only [x']
      rw [← zero_add (∑ i ∈ U.erase i₀, β' i • v i), ← zero_smul K (v i₀), ← hβ'_i₀,
        add_sum_erase U (fun i => β' i • v i) hi₀U]
      simp_rw [β', add_smul, sum_add_distrib, mul_smul, ← smul_sum]
      rfl
    rw [hfull]
    funext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨i₀, x', hi₀U, ⟨β', fun i hi => hβ'_nn i (mem_of_mem_erase hi), hβ'_sum, rfl⟩, ?_⟩
  have hpyth := pythagoras_of_affine_proj hα_sum hβ_sum hα_orth
  have hpyth2 : sqNorm xU = sqNorm qU + sqNorm (xU - qU) := hpyth.2
  rw [hx'_eq, sqNorm_add_smul, hpyth.1, mul_zero, add_zero]
  nlinarith [mul_le_mul_of_nonneg_right (show (1 - lam) * (1 - lam) ≤ 1 by nlinarith)
    (sqNorm_nonneg (xU - qU))]

private theorem exists_feasible_affIndep_le_sqNorm {k : ℕ} (v : Fin k → Fin d → K) :
    ∀ m : ℕ, ∀ (U : Finset (Fin k)) (x : Fin d → K), U.card ≤ m → InIndexedHull v U x →
      ∃ (S : Finset (Fin k)) (α : Fin k → K),
        IsFeasibleAffineProj v S α ∧ sqNorm (∑ l ∈ S, α l • v l) ≤ sqNorm x := by
  intro m
  induction m with
  | zero =>
    intro U _ hU ⟨w, _, hsum, _⟩
    rw [card_eq_zero.1 (Nat.eq_zero_of_le_zero hU), sum_empty] at hsum
    exact absurd hsum zero_ne_one
  | succ m ih =>
    intro U x hU ⟨β, hβ_nn, hβ_sum, hx⟩
    subst hx
    have hUne : U.Nonempty := ne_empty_iff_nonempty.1 fun h => by
      rw [h, sum_empty] at hβ_sum
      exact zero_ne_one hβ_sum
    by_cases haff : AffIndep v U
    · obtain ⟨α, hα_sum, hα_orth⟩ := exists_affine_proj v hUne haff
      by_cases hfeas : ∀ i ∈ U, 0 ≤ α i
      · refine ⟨U, α, ⟨hUne, haff, hfeas, hα_sum, hα_orth⟩, ?_⟩
        linarith [(pythagoras_of_affine_proj hα_sum hβ_sum hα_orth).2,
          sqNorm_nonneg ((∑ i ∈ U, β i • v i) - (∑ i ∈ U, α i • v i))]
      · push Not at hfeas
        obtain ⟨i₀, x', hi₀U, hx'_hull, hsq_le⟩ :=
          exists_wolfe_face_step hβ_nn hβ_sum hα_sum hα_orth hfeas
        have hcard_lt : (U.erase i₀).card ≤ m := by
          rw [card_erase_of_mem hi₀U]
          omega
        obtain ⟨S, αS, hSproj, hSsq⟩ := ih (U.erase i₀) x' hcard_lt hx'_hull
        exact ⟨S, αS, hSproj, hSsq.trans hsq_le⟩
    · simp only [AffIndep, not_forall] at haff
      obtain ⟨c, hc_sum, hc_vec, i₁, hi₁U, hci₁⟩ := haff
      obtain ⟨i₀, β', hi₀U, hβ'_i₀, hβ'_nn, hβ'_sum, hβ'_vec⟩ :=
        exists_caratheodory_drop hβ_nn hβ_sum hc_sum hc_vec ⟨i₁, hi₁U, hci₁⟩
      have hβ'_sum' : ∑ i ∈ U.erase i₀, β' i = 1 := by
        rw [← zero_add (∑ i ∈ U.erase i₀, β' i), ← hβ'_i₀, add_sum_erase U β' hi₀U, hβ'_sum]
      have hβ'_vec' : ∑ i ∈ U, β i • v i = ∑ i ∈ U.erase i₀, β' i • v i := by
        rw [← hβ'_vec, ← add_sum_erase U (fun i => β' i • v i) hi₀U, hβ'_i₀, zero_smul, zero_add]
      have hcard_lt : (U.erase i₀).card ≤ m := by
        rw [card_erase_of_mem hi₀U]
        omega
      rw [hβ'_vec']
      exact ih (U.erase i₀) _ hcard_lt
        ⟨β', fun i hi => hβ'_nn i (mem_of_mem_erase hi), hβ'_sum', rfl⟩

/-- Rational line-search descent: whenever `dotProduct q w < sqNorm q`, some convex combination
`(1 - t) • q + t • w` with `t ∈ (0, 1 / 2]` has strictly smaller squared norm than `q`. -/
theorem exists_lineSearch_sqNorm_lt {q w : Fin d → K} (hlt : dotProduct q w < sqNorm q) :
    ∃ t : K, 0 < t ∧ t ≤ (1 : K) / 2 ∧ sqNorm ((1 - t) • q + t • w) < sqNorm q := by
  have hD_pos : 0 < sqNorm (w - q) :=
    sqNorm_pos_of_ne_zero fun h => lt_irrefl _ (sub_eq_zero.1 h ▸ hlt)
  let Δ : K := sqNorm q - dotProduct q w
  have hΔ_pos : 0 < Δ := sub_pos.2 hlt
  let t₀ : K := min ((1 : K) / 2) (Δ / sqNorm (w - q))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos hΔ_pos hD_pos)
  refine ⟨t₀, ht₀_pos, min_le_left _ _, ?_⟩
  have hx_eq : (1 - t₀) • q + t₀ • w = q + t₀ • (w - q) := by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hx_eq, sqNorm_add_smul, dotProduct_sub]
  have hmul : t₀ * sqNorm (w - q) ≤ Δ := (le_div_iff₀ hD_pos).1 (min_le_right _ _)
  have hsq : sqNorm q = dotProduct q q := rfl
  nlinarith [mul_le_mul_of_nonneg_left hmul ht₀_pos.le, mul_pos ht₀_pos hΔ_pos]

/-- Origin case (`p = 0`) of Wolfe's rational Gram-matrix minimum squared-distance simplex theorem.
-/
theorem exists_simplex_min_sqDist_origin {k : ℕ} (hk : 1 ≤ k) (v' : Fin k → Fin d → K) :
    ∃ q' : Fin d → K, InIndexedHull v' univ q' ∧
      ∀ i : Fin k, sqNorm q' ≤ dotProduct q' (v' i) := by
  let P (S : Finset (Fin k)) : Prop := ∃ α : Fin k → K, IsFeasibleAffineProj v' S α
  let _ : DecidablePred P := Classical.decPred P
  let F : Finset (Finset (Fin k)) := univ.filter P
  have hFne : F.Nonempty := by
    let i₀ : Fin k := ⟨0, hk⟩
    refine ⟨{i₀}, mem_filter.2 ⟨mem_univ _, fun _ => 1,
      ⟨singleton_nonempty i₀, fun c hsum _ i hi => by
          simpa only [sum_singleton, mem_singleton.1 hi] using hsum,
        fun _ _ => zero_le_one, sum_singleton _ _, fun i hi j hj => by
          rw [mem_singleton.1 hi, mem_singleton.1 hj, sub_self, dotProduct_zero]⟩⟩⟩
  let qOf (S : Finset (Fin k)) : Fin d → K :=
    if h : P S then ∑ l ∈ S, (Classical.choose h) l • v' l else 0
  have hqOf_unique : ∀ {S : Finset (Fin k)} (h : P S) (α : Fin k → K),
      (∑ i ∈ S, α i = 1) →
      (∀ i ∈ S, ∀ j ∈ S, dotProduct (∑ l ∈ S, α l • v' l) (v' i - v' j) = 0) →
      ∑ l ∈ S, α l • v' l = qOf S := fun {S} h α hα_sum hα_orth => by
    have hspec := Classical.choose_spec h
    dsimp only [qOf]
    rw [dite_eq_left h]
    have hp1 := (pythagoras_of_affine_proj hα_sum hspec.weights_sum hα_orth).2
    have hp2 := (pythagoras_of_affine_proj hspec.weights_sum hα_sum hspec.orth).2
    exact sub_eq_zero.1 <| sqNorm_eq_zero_iff.1 <| by
      linarith [sqNorm_nonneg ((∑ l ∈ S, Classical.choose h l • v' l) - (∑ l ∈ S, α l • v' l)),
        sqNorm_nonneg ((∑ l ∈ S, α l • v' l) - (∑ l ∈ S, Classical.choose h l • v' l))]
  obtain ⟨S₀, hS₀F, hS₀min⟩ := exists_min_image F (fun S => sqNorm (qOf S)) hFne
  have hPS₀ : P S₀ := (mem_filter.1 hS₀F).2
  have hspec₀ := Classical.choose_spec hPS₀
  let α₀ := Classical.choose hPS₀
  let q₀ := qOf S₀
  have hq₀_hull : InIndexedHull v' univ q₀ := by
    refine ⟨fun i => if i ∈ S₀ then α₀ i else 0, fun i _ => ?_,
      by simpa only [sum_ite_mem, univ_inter] using hspec₀.weights_sum, ?_⟩
    · dsimp only
      split_ifs with hi
      · exact hspec₀.weights_nonneg i hi
      · exact le_rfl
    · simp only [q₀, qOf, dite_eq_left hPS₀, α₀, ite_smul, zero_smul, sum_ite_mem, univ_inter]
  refine ⟨q₀, hq₀_hull, fun i => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨t₀, ht₀_pos, ht₀_le, hx₀_sq⟩ := exists_lineSearch_sqNorm_lt hlt
  obtain ⟨S₁, α₁, hS₁proj, hS₁sq⟩ := exists_feasible_affIndep_le_sqNorm v' k univ
    ((1 - t₀) • q₀ + t₀ • v' i) (by simp only [card_univ, Fintype.card_fin, le_refl])
    (inIndexedHull_lineSegment hq₀_hull ht₀_pos.le (by linarith))
  have hPS₁ : P S₁ := ⟨α₁, hS₁proj⟩
  rw [hqOf_unique hPS₁ α₁ hS₁proj.weights_sum hS₁proj.orth] at hS₁sq
  linarith [hS₀min S₁ (mem_filter.2 ⟨mem_univ _, hPS₁⟩)]

end WolfeGramProjection

/-! ### Kirchberger Strict Separation Primitives and `d + 1` Sharpness -/

section KirchbergerPrimitives

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ}

/-- Strict affine hyperplane separation between finite point sets `A, B : Finset (Fin d → K)`. -/
@[expose] def StrictlySeparated (A B : Finset (Fin d → K)) : Prop :=
  ∃ (a : Fin d → K) (γ : K),
    (∀ x ∈ A, dotProduct a x < γ) ∧ (∀ y ∈ B, γ < dotProduct a y)

/-- Open half-spaces `{z | dotProduct a z < γ}` are convex over every linearly ordered field. -/
private theorem convex_dotProduct_lt (a : Fin d → K) (γ : K) :
    Convex K {z : Fin d → K | dotProduct a z < γ} := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rcases lt_or_eq_of_le ht₁ with ht₁' | rfl
  · have hγ : t₁ * γ + t₂ * γ = γ := by rw [← add_mul, hsum, one_mul]
    linarith [mul_lt_mul_of_pos_left hx ht₁', mul_le_mul_of_nonneg_left hy.le ht₂]
  · simp only [zero_mul, zero_add] at hsum ⊢
    rw [hsum, one_mul]
    exact hy

/-- Disjointness of convex hulls of finite sets in `K^d` is equivalent to strict hyperplane
separation. -/
theorem strictlySeparated_iff_disjoint_hull (A B : Finset (Fin d → K)) :
    Disjoint (convexHull K (A : Set (Fin d → K))) (convexHull K (B : Set (Fin d → K))) ↔
      StrictlySeparated A B := by
  constructor
  · intro hdisj
    by_cases hA : A = ∅
    · subst hA
      exact ⟨0, -1, fun _ h => absurd h (notMem_empty _),
        fun _ _ => by simp only [zero_dotProduct, neg_lt_zero, zero_lt_one]⟩
    · by_cases hB : B = ∅
      · subst hB
        exact ⟨0, 1, fun _ _ => by simp only [zero_dotProduct, zero_lt_one],
          fun _ h => absurd h (notMem_empty _)⟩
      · have hAne : A.Nonempty := ne_empty_iff_nonempty.1 hA
        have hBne : B.Nonempty := ne_empty_iff_nonempty.1 hB
        let P := A ×ˢ B
        let k := P.card
        let e : Fin k ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
        let v : Fin k → Fin d → K := fun i => (e i).val.2 - (e i).val.1
        obtain ⟨q, ⟨w, hw_nn, hw_sum, hq_eq⟩, hvar⟩ :=
          exists_simplex_min_sqDist_origin (hAne.product hBne).card_pos v
        have hq_ne : q ≠ 0 := fun hq0 => by
          have hzA := sum_smul_mem_convexHull (S := (A : Set (Fin d → K)))
            (fun i _ => (mem_product.1 (e i).property).1) hw_nn hw_sum
          have hzB := sum_smul_mem_convexHull (S := (B : Set (Fin d → K)))
            (fun i _ => (mem_product.1 (e i).property).2) hw_nn hw_sum
          have heq : (∑ i : Fin k, w i • (e i).val.2) - (∑ i : Fin k, w i • (e i).val.1) = 0 := by
            rw [← sum_sub_distrib, sum_congr rfl fun i _ => (smul_sub _ _ _).symm, ← hq_eq, hq0]
          exact Set.disjoint_left.1 hdisj hzA (sub_eq_zero.1 heq ▸ hzB)
        have hq_pos : 0 < sqNorm q := sqNorm_pos_of_ne_zero hq_ne
        have hsep_pair : ∀ x ∈ A, ∀ y ∈ B, dotProduct q x + sqNorm q ≤ dotProduct q y := by
          intro x hx y hy
          have hvi := hvar (e.symm ⟨(x, y), mem_product.2 ⟨hx, hy⟩⟩)
          have hei : (e (e.symm ⟨(x, y), mem_product.2 ⟨hx, hy⟩⟩)).val = (x, y) :=
            congrArg Subtype.val (e.apply_symm_apply _)
          simp only [v, hei, dotProduct_sub] at hvi
          linarith
        obtain ⟨x₀, hx₀, hmaxA⟩ := exists_max_image A (dotProduct q) hAne
        obtain ⟨y₀, hy₀, hminB⟩ := exists_min_image B (dotProduct q) hBne
        have hgap := hsep_pair x₀ hx₀ y₀ hy₀
        refine ⟨q, (dotProduct q x₀ + dotProduct q y₀) / 2, fun x hx => ?_, fun y hy => ?_⟩
        · linarith [hmaxA x hx]
        · linarith [hminB y hy]
  · rintro ⟨a, γ, hA, hB⟩
    have hconvB : Convex K {z : Fin d → K | γ < dotProduct a z} := by
      have hset :
          {z : Fin d → K | γ < dotProduct a z} = {z : Fin d → K | dotProduct (-a) z < -γ} := by
        ext z
        simp only [Set.mem_ofPred_eq, neg_dotProduct, neg_lt_neg_iff]
      exact hset ▸ convex_dotProduct_lt (-a) (-γ)
    exact Set.disjoint_left.2 fun z hzA hzB => by
      have hlt : dotProduct a z < γ :=
        convexHull_min (fun x hx => hA x hx) (convex_dotProduct_lt a γ) hzA
      have hgt : γ < dotProduct a z := convexHull_min (fun y hy => hB y hy) hconvB hzB
      linarith

/-- The `d + 1` vertices of the standard `d`-simplex in `K^d`: standard basis vectors for
`k < d`, and the origin `0` for `k = d`. -/
private def stdSimplexVertex (K : Type u) [Field K] {d : ℕ} (k : Fin (d + 1)) : Fin d → K :=
  if k.val < d then fun j => if j.val = k.val then 1 else 0 else 0

/-- Barycenter `(1/(d+1), …, 1/(d+1))` of the standard `d`-simplex in `K^d`. -/
private def stdSimplexBarycenter (K : Type u) [Field K] (d : ℕ) : Fin d → K :=
  fun _ => (1 : K) / ((d + 1 : ℕ) : K)

/-- Coordinatewise formula for `stdSimplexVertex`, collapsing the `k = d` origin branch. -/
private theorem stdSimplexVertex_apply (K : Type u) [Field K] {d : ℕ}
    (k : Fin (d + 1)) (j : Fin d) :
    stdSimplexVertex K k j = if j.val = k.val then 1 else 0 := by
  by_cases hkd : k.val < d
  · simp only [stdSimplexVertex, hkd, ↓reduceIte]
  · simp only [stdSimplexVertex, hkd, ↓reduceIte, Pi.zero_apply, show j.val ≠ k.val by omega]

/-- Standard `d`-simplex vertices and their barycenter: the `d + 1` vertices are distinct, the
barycenter lies in their convex hull, and the barycenter is not itself a vertex (`d ≥ 1`). -/
private theorem stdSimplex_barycenter_spec (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (stdSimplexVertex K (d := d)) ∧
      stdSimplexBarycenter K d ∈
        convexHull K ((univ.image (stdSimplexVertex K (d := d)) : Finset (Fin d → K)) : Set _) ∧
      stdSimplexBarycenter K d ∉
        (univ.image (stdSimplexVertex K (d := d)) : Finset (Fin d → K)) := by
  have hd1_pos : (0 : K) < ((d + 1 : ℕ) : K) := Nat.cast_pos.2 (by omega)
  have he_inj : Function.Injective (stdSimplexVertex K (d := d)) := fun k₁ k₂ h => by
    by_contra hne
    have hval : k₁.val ≠ k₂.val := fun hv => hne (Fin.ext hv)
    by_cases h1 : k₁.val < d
    · exact one_ne_zero (by
        simpa only [stdSimplexVertex_apply, ↓reduceIte, hval] using congrFun h ⟨k₁.val, h1⟩)
    · exact one_ne_zero (by
        simpa only [stdSimplexVertex_apply, ↓reduceIte, Ne.symm hval] using
          (congrFun h ⟨k₂.val, by omega⟩).symm)
  have hbary_in : stdSimplexBarycenter K d ∈
      convexHull K ((univ.image (stdSimplexVertex K (d := d)) : Finset (Fin d → K)) : Set _) := by
    have hbary_eq : stdSimplexBarycenter K d =
        ∑ i : Fin (d + 1), ((1 : K) / ((d + 1 : ℕ) : K)) • stdSimplexVertex K i := by
      funext j
      simp only [stdSimplexBarycenter, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        stdSimplexVertex_apply, mul_ite, mul_one, mul_zero,
        show ∀ i : Fin (d + 1), (j.val = i.val) ↔ (Fin.castSucc j = i) from
          fun i => (Fin.ext_iff (a := Fin.castSucc j) (b := i)).symm,
        sum_ite_eq, mem_univ, ↓reduceIte]
    rw [hbary_eq]
    exact sum_smul_mem_convexHull (fun i _ => mem_coe.2 (mem_image_of_mem _ (mem_univ i)))
      (fun _ _ => div_nonneg zero_le_one hd1_pos.le)
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hd1_pos.ne'])
  have hbary_notA : stdSimplexBarycenter K d ∉
      (univ.image (stdSimplexVertex K (d := d)) : Finset (Fin d → K)) := fun hmem => by
    obtain ⟨k, _, hk⟩ := mem_image.1 hmem
    by_cases hkd : k.val < d
    · have hval := congrFun hk ⟨k.val, hkd⟩
      simp only [stdSimplexVertex_apply, ↓reduceIte, stdSimplexBarycenter] at hval
      have hlt : (1 : K) / ((d + 1 : ℕ) : K) < 1 :=
        (div_lt_one hd1_pos).2 (by exact_mod_cast (show 1 < d + 1 by omega))
      linarith
    · have hval := congrFun hk ⟨0, hd⟩
      simp only [stdSimplexVertex_apply, show (0 : ℕ) ≠ k.val by omega, ↓reduceIte,
        stdSimplexBarycenter] at hval
      exact (div_pos zero_lt_one hd1_pos).ne hval
  exact ⟨he_inj, hbary_in, hbary_notA⟩

/-- Unit-sharpness of Kirchberger's threshold at `d + 1` for every `d ≥ 1`. -/
theorem exists_not_strictlySeparated_with_all_sub_d_add_one (K : Type u) [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ} (hd : 1 ≤ d) :
    ∃ A B : Finset (Fin d → K), ¬ StrictlySeparated A B ∧
      ∀ S ⊆ A ∪ B, S.card ≤ d + 1 → StrictlySeparated (A ∩ S) (B ∩ S) := by
  let e : Fin (d + 1) → Fin d → K := stdSimplexVertex K
  let bary : Fin d → K := stdSimplexBarycenter K d
  have hd1_pos : (0 : K) < ((d + 1 : ℕ) : K) := Nat.cast_pos.2 (by omega)
  obtain ⟨he_inj, hbary_in, hbary_notA⟩ := stdSimplex_barycenter_spec K hd
  let A : Finset (Fin d → K) := univ.image e
  let B : Finset (Fin d → K) := {bary}
  have hnot_sep : ¬ StrictlySeparated A B :=
    (strictlySeparated_iff_disjoint_hull A B).not.1 fun h =>
      Set.disjoint_left.1 h hbary_in (subset_convexHull K _ (mem_coe.2 (mem_singleton_self bary)))
  have hAcard : A.card = d + 1 := by rw [card_image_of_injective _ he_inj, card_fin]
  refine ⟨A, B, hnot_sep, fun S _ hScard => ?_⟩
  by_cases hbS : bary ∈ S
  · have hAnS : ¬ A ⊆ S := fun _ => by
      have hbary_notA' : bary ∉ A := hbary_notA
      finset_card [hbary_notA']
    obtain ⟨x₀, hx₀A, hx₀_notS⟩ := not_subset.1 hAnS
    obtain ⟨k₀, _, rfl⟩ := mem_image.1 hx₀A
    by_cases hk₀ : k₀.val < d
    · let j₀ : Fin d := ⟨k₀.val, hk₀⟩
      have hdot_coord (x : Fin d → K) :
          dotProduct (fun j : Fin d => if j = j₀ then (1 : K) else 0) x = x j₀ := by
        simp only [dotProduct, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
      refine ⟨fun j => if j = j₀ then 1 else 0, (1 : K) / ((2 * (d + 1) : ℕ) : K), ?_, ?_⟩
      · intro x hx
        obtain ⟨hxA, hxS⟩ := mem_inter.1 hx
        obtain ⟨k, _, rfl⟩ := mem_image.1 hxA
        have hkne : j₀.val ≠ k.val := fun h => hx₀_notS (Fin.ext h.symm ▸ hxS)
        rw [hdot_coord, show e k j₀ = 0 by simp only [e, stdSimplexVertex_apply, hkne, ↓reduceIte]]
        exact div_pos zero_lt_one (Nat.cast_pos.2 (by omega))
      · intro y hy
        rw [mem_singleton.1 (mem_inter.1 hy).1, hdot_coord]
        dsimp only [bary, stdSimplexBarycenter]
        rw [div_lt_div_iff₀ (Nat.cast_pos.2 (by omega)) hd1_pos, one_mul, one_mul]
        exact_mod_cast (show d + 1 < 2 * (d + 1) by omega)
    · refine ⟨fun _ => -1, -((d : K) + 1 / 2) / ((d + 1 : ℕ) : K), ?_, ?_⟩
      · intro x hx
        obtain ⟨hxA, hxS⟩ := mem_inter.1 hx
        obtain ⟨k, _, rfl⟩ := mem_image.1 hxA
        have hkd : k.val < d := by_contra fun hge =>
          hx₀_notS ((Fin.ext (by omega) : k = k₀) ▸ hxS)
        have hdot : dotProduct (fun _ : Fin d => (-1 : K)) (e k) = -1 := by
          simp only [dotProduct, e, stdSimplexVertex_apply, mul_ite, mul_one, mul_zero,
            show ∀ j : Fin d, (j.val = k.val) ↔ (j = ⟨k.val, hkd⟩) from
              fun j => (Fin.ext_iff (a := j) (b := ⟨k.val, hkd⟩)).symm,
            sum_ite_eq', mem_univ, ↓reduceIte]
        rw [hdot, lt_div_iff₀ hd1_pos]
        cast_linarith
      · intro y hy
        rw [mem_singleton.1 (mem_inter.1 hy).1]
        have hdot : dotProduct (fun _ : Fin d => (-1 : K)) bary = -(d : K) / ((d + 1 : ℕ) : K) := by
          simp only [dotProduct, bary, stdSimplexBarycenter, neg_one_mul, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
        rw [hdot, div_lt_div_iff₀ hd1_pos hd1_pos]
        nlinarith
  · exact ⟨0, 1, fun _ _ => by simp only [zero_dotProduct, zero_lt_one], fun y hy =>
      absurd (mem_singleton.1 (mem_inter.1 hy).1 ▸ (mem_inter.1 hy).2) hbS⟩

end KirchbergerPrimitives

end Cslib.Combinatorics.OrderedFieldConvexity
