/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.DeterminantBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.GeneralABP
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Palindrome
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Free-constants formula-to-ABP compilation and refined Nisan lower bounds

This module complements `CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Formula` and
`CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.DeterminantBounds` by proving
free-constants non-commutative formula-to-ABP compilation (counting only variable leaves
`Formula.leafSize`, folding constant subformulas into affine edge scalars) and an interior-node
`+ 2` sharpening of Nisan's rank bound for general non-commutative ABPs
([Nisan1991NonCommutative]):

1. **Interior-node rank bound (`LabelledBP.rank_nisanMatrix_value_add_two_le`)**: for `k ≥ 1`,
   `m ≥ 1`, and any general non-commutative ABP `P` with `s ≥ 2` vertices, the source and target do
   not contribute to `M_{k,m}`, so `rank M_{k,m}(P.value) + 2 ≤ s`. This sharpens the general-ABP
   lower bounds for `palindrome` and `doubled` to `|X| ^ m + 2 ≤ s`.
2. **Free-constants formula-to-ABP compilation (`Formula.exists_labelledBP_of_leafSize`)**: over any
   commutative semiring `K`, every non-commutative arithmetic formula `F` (arbitrary depth,
   non-homogeneous, with unlimited free scalar constants) is computed by a general non-commutative
   ABP `LabelledBP (NoncommAffineForm K (Fin n)) s` with `2 ≤ s ≤ max 1 F.leafSize + 1`.
3. **Free-constants formula lower bounds (`Formula.sum_rank_nisanMatrix_le_leafSize_add_one`,
   `Formula.two_pow_le_leafSize_add_one_of_weaklyEquivalent`,
   `Formula.pow_add_one_le_leafSize_palindrome`, `Formula.pow_add_one_le_leafSize_doubled`)**:
   over every field `K`, any formula whose polynomial is weakly equivalent to `noncommPermanent K n`
   or `cayleyDeterminant K n` satisfies `2 ^ n ≤ F.leafSize + 1` and `2 ^ n ≤ F.size + 2`, and any
   formula computing `palindrome K (Fin n) m` or `doubled K (Fin n) m` (`n, m ≥ 1`) satisfies
   `n ^ m + 1 ≤ F.leafSize` and `n ^ m ≤ F.size`.

## Main results

* `Cslib.BranchingPrograms.LabelledBP.rank_nisanMatrix_value_add_two_le`,
  `Cslib.BranchingPrograms.LabelledBP.pow_add_two_le_of_value_eq_palindrome`,
  `Cslib.BranchingPrograms.LabelledBP.pow_add_two_le_of_value_eq_doubled`,
  `Cslib.BranchingPrograms.LabelledBP.eventually_nodes_gt_noncommPermanent`,
  `Cslib.BranchingPrograms.LabelledBP.eventually_nodes_gt_cayleyDeterminant`.
* `Cslib.Circuits.Formula.exists_labelledBP_of_leafSize`,
  `Cslib.Circuits.Formula.rank_nisanMatrix_add_one_le_leafSize`,
  `Cslib.Circuits.Formula.rank_nisanMatrix_le_size`,
  `Cslib.Circuits.Formula.sum_rank_nisanMatrix_le_leafSize_add_one`,
  `Cslib.Circuits.Formula.two_pow_le_leafSize_add_one_of_weaklyEquivalent`,
  `Cslib.Circuits.Formula.two_pow_le_size_add_two_of_weaklyEquivalent`,
  `Cslib.Circuits.Formula.eventually_leafSize_gt_noncommPermanent`,
  `Cslib.Circuits.Formula.eventually_leafSize_gt_cayleyDeterminant`,
  `Cslib.Circuits.Formula.pow_add_one_le_leafSize_palindrome`,
  `Cslib.Circuits.Formula.pow_le_size_palindrome`,
  `Cslib.Circuits.Formula.pow_add_one_le_leafSize_doubled`,
  `Cslib.Circuits.Formula.pow_le_size_doubled`.

## References

* [N. Nisan, *Lower bounds for non-commutative computation*][Nisan1991NonCommutative]
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey]
-/

public section

/-! ### General non-commutative ABP interior-node rank bound -/

namespace Cslib.BranchingPrograms.LabelledBP

open FreeAlgebra Filter Cslib.Circuits.Arithmetic

private theorem one_le_nodes {L : Type*} {s : ℕ} (P : LabelledBP L s) : 1 ≤ s := by
  cases P <;> omega

/-- Span of the length-`m` coefficient vectors of the non-target nodes `1, …, r` of `B`. -/
private noncomputable def innerSpan {K X : Type*} [Field K] [Fintype X] {r : ℕ}
    (B : LabelledBP (NoncommAffineForm K X) (r + 1)) (m : ℕ) :
    Submodule K ((Fin m → X) → K) :=
  Submodule.span K (Set.range fun j : Fin r =>
    fun w : Fin m → X => coeff (FreeMonoid.ofFn w) (B.sums NoncommAffineForm.value j.succ))

private theorem mem_innerSpan_node_last_succ {K X : Type*} [Field K] [Fintype X] {r k' m : ℕ}
    (B : LabelledBP (NoncommAffineForm K X) (r + 1))
    (edges : List (NoncommAffineForm K X × Fin (r + 1)))
    (u : Fin (k' + 1) → X)
    (hB : ∀ {k : ℕ} (u' : Fin k → X) (v : Fin (r + 1)),
      (fun w : Fin m → X =>
        coeff (FreeMonoid.ofFn u' * FreeMonoid.ofFn w) (B.sums NoncommAffineForm.value v)) ∈
      innerSpan B m) :
    (fun w : Fin m → X =>
      coeff (FreeMonoid.ofFn u * FreeMonoid.ofFn w)
        ((B.node edges).sums NoncommAffineForm.value (Fin.last (r + 1)))) ∈
    innerSpan B m := by
  have hu : FreeMonoid.ofFn u = FreeMonoid.of (u 0) * FreeMonoid.ofFn (u ∘ Fin.succ) := by
    have hcons : u = Fin.cons (u 0) (u ∘ Fin.succ) := (Fin.cons_self_tail u).symm
    conv_lhs => rw [hcons]
    exact FreeMonoid.ofFn_cons (u 0) (u ∘ Fin.succ)
  have hlist : ∀ es : List (NoncommAffineForm K X × Fin (r + 1)),
      (fun w : Fin m → X =>
        coeff (FreeMonoid.ofFn u * FreeMonoid.ofFn w)
          (es.map fun e => e.1.value * B.sums NoncommAffineForm.value e.2).sum) ∈
      innerSpan B m := by
    intro es
    induction es with
    | nil =>
      have hzero : (fun w : Fin m → X =>
          coeff (FreeMonoid.ofFn u * FreeMonoid.ofFn w) (0 : FreeAlgebra K X)) = 0 := by
        funext w; exact map_zero _
      rw [List.map_nil, List.sum_nil, hzero]
      exact Submodule.zero_mem _
    | cons e es ih =>
      have hsplit : (fun w : Fin m → X =>
          coeff (FreeMonoid.ofFn u * FreeMonoid.ofFn w)
            (e.1.value * B.sums NoncommAffineForm.value e.2 +
              (es.map fun e => e.1.value * B.sums NoncommAffineForm.value e.2).sum)) =
          (e.1.const • fun w : Fin m → X =>
            coeff (FreeMonoid.ofFn u * FreeMonoid.ofFn w) (B.sums NoncommAffineForm.value e.2)) +
          (e.1.linear (u 0) • fun w : Fin m → X =>
            coeff (FreeMonoid.ofFn (u ∘ Fin.succ) * FreeMonoid.ofFn w)
              (B.sums NoncommAffineForm.value e.2)) +
          (fun w : Fin m → X =>
            coeff (FreeMonoid.ofFn u * FreeMonoid.ofFn w)
              (es.map fun e => e.1.value * B.sums NoncommAffineForm.value e.2).sum) := by
        funext w
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
        congr 1
        rw [hu, mul_assoc, coeff_of_mul_value_mul, ← mul_assoc, ← hu]
      rw [List.map_cons, List.sum_cons, hsplit]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (hB u e.2))
          (Submodule.smul_mem _ _ (hB (u ∘ Fin.succ) e.2)))
        ih
  simpa only [LabelledBP.sums_node_last] using hlist edges

private theorem mem_innerSpan {K X : Type*} [Field K] [Fintype X] {m : ℕ} (hm : 1 ≤ m) :
    ∀ {r : ℕ} (B : LabelledBP (NoncommAffineForm K X) (r + 1)) {k : ℕ}
      (u : Fin k → X) (v : Fin (r + 1)),
      (fun w : Fin m → X =>
        coeff (FreeMonoid.ofFn u * FreeMonoid.ofFn w) (B.sums NoncommAffineForm.value v)) ∈
      innerSpan B m
  | 0, .target, k, u, v => by
    have hzero : (fun w : Fin m → X =>
        coeff (FreeMonoid.ofFn u * FreeMonoid.ofFn w)
          (LabelledBP.target.sums NoncommAffineForm.value v)) = (0 : (Fin m → X) → K) := by
      funext w
      rw [LabelledBP.sums_target, coeff_one]
      exact Finsupp.single_eq_of_ne' fun h => by
        have hlen := congrArg (fun z => z.toList.length) h
        simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.length_ofFn,
          FreeMonoid.toList_one, List.length_nil] at hlen
        omega
    rw [hzero]
    exact Submodule.zero_mem _
  | r + 1, .node B edges, k, u, v => by
    have hmono : innerSpan B m ≤ innerSpan (B.node edges) m := by
      rw [innerSpan, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Submodule.subset_span ⟨j.castSucc, ?_⟩
      funext w
      change coeff (FreeMonoid.ofFn w)
        ((B.node edges).sums NoncommAffineForm.value j.succ.castSucc) = _
      rw [LabelledBP.sums_node_castSucc]
    induction v using Fin.lastCases with
    | cast v' =>
      have heq : (fun w : Fin m → X =>
          coeff (FreeMonoid.ofFn u * FreeMonoid.ofFn w)
            ((B.node edges).sums NoncommAffineForm.value v'.castSucc)) =
          (fun w : Fin m → X =>
            coeff (FreeMonoid.ofFn u * FreeMonoid.ofFn w)
              (B.sums NoncommAffineForm.value v')) := by
        funext w
        rw [LabelledBP.sums_node_castSucc]
      rw [heq]
      exact hmono (mem_innerSpan hm B u v')
    | last =>
      cases k with
      | zero =>
        refine Submodule.subset_span ⟨Fin.last r, ?_⟩
        funext w
        rw [FreeMonoid.ofFn_zero, one_mul]
        rfl
      | succ k' =>
        exact hmono (mem_innerSpan_node_last_succ B edges u (mem_innerSpan hm B))

/-- **Interior-node Nisan rank bound for general non-commutative ABPs:** for `k ≥ 1`, `m ≥ 1`, and
any general non-commutative ABP `P` with `s ≥ 2` vertices, the source and target do not contribute
to `M_{k,m}`, so `rank M_{k,m}(P.value) + 2 ≤ s`. -/
theorem rank_nisanMatrix_value_add_two_le {K X : Type*} [Field K] [Fintype X] {s k m : ℕ}
    (P : LabelledBP (NoncommAffineForm K X) s) (hs : 2 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (nisanMatrix k m (P.value NoncommAffineForm.value)).rank + 2 ≤ s := by
  classical
  cases P with
  | target => omega
  | @node n B edges =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by have := one_le_nodes B; omega)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hspan :
        Submodule.span K
          (Set.range (nisanMatrix (k' + 1) m
            ((B.node edges).value NoncommAffineForm.value)).row) ≤ innerSpan B m := by
      rw [Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      have hrow : (nisanMatrix (k' + 1) m ((B.node edges).value NoncommAffineForm.value)).row u =
          fun w => coeff (FreeMonoid.ofFn u * FreeMonoid.ofFn w)
            ((B.node edges).sums NoncommAffineForm.value (Fin.last (r + 1))) := by
        funext w
        simp [Matrix.row, LabelledBP.value, LabelledBP.source]
      rw [hrow]
      exact mem_innerSpan_node_last_succ B edges u (mem_innerSpan hm B)
    have hrank :
        (nisanMatrix (k' + 1) m ((B.node edges).value NoncommAffineForm.value)).rank ≤ r := by
      rw [← Matrix.finrank_span_range_row]
      calc Module.finrank K
            (Submodule.span K (Set.range
              (nisanMatrix (k' + 1) m ((B.node edges).value NoncommAffineForm.value)).row))
          ≤ Module.finrank K (innerSpan B m) := Submodule.finrank_mono hspan
        _ ≤ (Set.range fun j : Fin r => fun w : Fin m → X =>
              coeff (FreeMonoid.ofFn w) (B.sums NoncommAffineForm.value j.succ)).toFinset.card :=
            finrank_span_le_card _
        _ ≤ Fintype.card (Fin r) := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le
        _ = r := Fintype.card_fin r
    exact Nat.add_le_add_right hrank 2

/-- **Superpolynomial general non-commutative ABP lower bound for `noncommPermanent`:** over every
field `K`, for every polynomially bounded size bound `p`, eventually no general non-commutative ABP
of size at most `p n` computes `noncommPermanent K n`. -/
theorem eventually_nodes_gt_noncommPermanent (K : Type*) [Field K]
    {p : ℕ → ℕ} (hp : Cslib.PolynomiallyBounded p) :
    ∀ᶠ n in atTop, ∀ (s : ℕ) (P : LabelledBP (NoncommAffineForm K (Fin (n * n))) s),
      P.value NoncommAffineForm.value = noncommPermanent K n → p n < s := by
  filter_upwards [hp.eventually_lt_two_pow] with n hlt s P hP
  exact hlt.trans_le (two_pow_le_of_weaklyEquivalent P (hP ▸ WeaklyEquivalent.refl _))

/-- **Superpolynomial general non-commutative ABP lower bound for `cayleyDeterminant`:** over every
field `K`, for every polynomially bounded size bound `p`, eventually no general non-commutative ABP
of size at most `p n` computes `cayleyDeterminant K n`. -/
theorem eventually_nodes_gt_cayleyDeterminant (K : Type*) [Field K]
    {p : ℕ → ℕ} (hp : Cslib.PolynomiallyBounded p) :
    ∀ᶠ n in atTop, ∀ (s : ℕ) (P : LabelledBP (NoncommAffineForm K (Fin (n * n))) s),
      P.value NoncommAffineForm.value = cayleyDeterminant K n → p n < s := by
  filter_upwards [hp.eventually_lt_two_pow] with n hlt s P hP
  exact hlt.trans_le (two_pow_le_of_weaklyEquivalent P
    (hP ▸ weaklyEquivalent_cayleyDeterminant_noncommPermanent))

private theorem pow_add_two_le_of_value_eq_of_isHomogeneous {K X : Type*} [Field K] [Fintype X]
    {m s : ℕ} (hm : 1 ≤ m) {f : FreeAlgebra K X} (hf : f.IsHomogeneous (m + m))
    (hrank : (nisanMatrix m m f).rank = Fintype.card X ^ m)
    (P : LabelledBP (NoncommAffineForm K X) s) (hP : P.value NoncommAffineForm.value = f) :
    Fintype.card X ^ m + 2 ≤ s := by
  cases P with
  | target =>
    exfalso
    have hcoeff := congrArg (coeff (1 : FreeMonoid X)) hP
    rw [LabelledBP.value, LabelledBP.sums_target, coeff_one, Finsupp.single_eq_same,
      hf.coeff_eq_zero (by simp; omega)] at hcoeff
    exact one_ne_zero hcoeff
  | node B edges =>
    have hs : 2 ≤ _ := Nat.succ_le_succ (one_le_nodes B)
    have h := (B.node edges).rank_nisanMatrix_value_add_two_le hs hm hm
    rwa [hP, hrank] at h

/-- **Refined general non-commutative ABP lower bound for `palindrome`**
([Nisan1991NonCommutative]): for `m ≥ 1`, every general (unlayered, non-homogeneous) ABP
computing `Pal_{2m}` has at least `|X| ^ m + 2` vertices. -/
theorem pow_add_two_le_of_value_eq_palindrome {K X : Type*} [Field K] [Fintype X] {m s : ℕ}
    (hm : 1 ≤ m) (P : LabelledBP (NoncommAffineForm K X) s)
    (hP : P.value NoncommAffineForm.value = palindrome K X m) :
    Fintype.card X ^ m + 2 ≤ s :=
  pow_add_two_le_of_value_eq_of_isHomogeneous hm isHomogeneous_palindrome
    rank_nisanMatrix_palindrome P hP

/-- **Refined general non-commutative ABP lower bound for `doubled`:** for `m ≥ 1`, every general
(unlayered, non-homogeneous) ABP computing `Doub_{2m}` has at least `|X| ^ m + 2` vertices. -/
theorem pow_add_two_le_of_value_eq_doubled {K X : Type*} [Field K] [Fintype X] {m s : ℕ}
    (hm : 1 ≤ m) (P : LabelledBP (NoncommAffineForm K X) s)
    (hP : P.value NoncommAffineForm.value = doubled K X m) :
    Fintype.card X ^ m + 2 ≤ s :=
  pow_add_two_le_of_value_eq_of_isHomogeneous hm isHomogeneous_doubled
    rank_nisanMatrix_doubled P hP

end Cslib.BranchingPrograms.LabelledBP

/-! ### Free-constants formula-to-ABP compilation and exponential formula lower bounds -/

namespace Cslib.Circuits.Formula

open FreeAlgebra Filter Cslib.Circuits.Arithmetic Cslib.BranchingPrograms

section FormulaToABP

private def smulAffine {K X : Type*} [Mul K] (c : K) (l : NoncommAffineForm K X) :
    NoncommAffineForm K X :=
  ⟨c * l.const, fun x => c * l.linear x⟩

private theorem smulAffine_value {K X : Type*} [CommSemiring K] [Fintype X]
    (c : K) (l : NoncommAffineForm K X) :
    (smulAffine c l).value = c • l.value := by
  rw [smulAffine, NoncommAffineForm.value, NoncommAffineForm.value, smul_add, Finset.smul_sum,
    Algebra.smul_def, ← map_mul]
  congr 1
  exact Finset.sum_congr rfl fun x _ => (smul_smul c (l.linear x) (ι K x)).symm

private def scaleBP {K X : Type*} [Mul K] {inner : ℕ} (c : K) :
    LabelledBP (NoncommAffineForm K X) (inner + 2) →
      LabelledBP (NoncommAffineForm K X) (inner + 2)
  | .node B edges => B.node (edges.map fun e => (smulAffine c e.1, e.2))

private theorem value_scaleBP {K X : Type*} [CommSemiring K] [Fintype X] {inner : ℕ} (c : K)
    (P : LabelledBP (NoncommAffineForm K X) (inner + 2)) :
    (scaleBP c P).value NoncommAffineForm.value = c • P.value NoncommAffineForm.value := by
  cases P with
  | node B edges =>
    simp only [scaleBP, LabelledBP.value, LabelledBP.source, LabelledBP.sums_node_last,
      List.map_map, Function.comp_def, smulAffine_value, smul_mul_assoc]
    induction edges with
    | nil => simp
    | cons e es ih => simp [ih, smul_add]

private theorem source_val {L : Type*} {s : ℕ} (Q : LabelledBP L s) :
    (Q.source : ℕ) + 1 = s := by
  cases Q <;> simp [LabelledBP.source]

private theorem sums_zero {L A : Type*} [Semiring A] (w : L → A) :
    ∀ {n : ℕ} (B : LabelledBP L (n + 1)), B.sums w 0 = 1
  | 0, .target => rfl
  | n + 1, .node B edges => by
    change (B.node edges).sums w (0 : Fin (n + 1)).castSucc = 1
    rw [LabelledBP.sums_node_castSucc]
    exact sums_zero w B

private def seriesBP {L : Type*} {m₂ : ℕ} :
    {n₁ : ℕ} → LabelledBP L (n₁ + 1) → LabelledBP L (m₂ + 1) → LabelledBP L (m₂ + 1 + n₁)
  | 0, .target, P₂ => P₂
  | n₁ + 1, .node P₁ edges, P₂ =>
    (seriesBP P₁ P₂).node (edges.map fun e => (e.1, ⟨m₂ + e.2.val, by omega⟩))

private theorem sums_seriesBP {L A : Type*} [Semiring A] (w : L → A) {m₂ : ℕ} :
    ∀ {n₁ : ℕ} (P₁ : LabelledBP L (n₁ + 1)) (P₂ : LabelledBP L (m₂ + 1)) (v : Fin (n₁ + 1)),
      (seriesBP P₁ P₂).sums w ⟨m₂ + v.val, by omega⟩ = P₁.sums w v * P₂.value w
  | 0, .target, P₂, v => by
    have hv : v.val = 0 := by omega
    have hsrc : (⟨m₂ + v.val, by omega⟩ : Fin (m₂ + 1)) = P₂.source := by
      have := source_val P₂
      exact Fin.ext (by dsimp; omega)
    rw [seriesBP, hsrc, LabelledBP.sums_target, one_mul]
    rfl
  | n₁ + 1, .node P₁ edges, P₂, v => by
    induction v using Fin.lastCases with
    | cast u =>
      have hcast : (⟨m₂ + u.castSucc.val, by omega⟩ : Fin (m₂ + 1 + (n₁ + 1))) =
          (⟨m₂ + u.val, by omega⟩ : Fin (m₂ + 1 + n₁)).castSucc := rfl
      rw [seriesBP, hcast, LabelledBP.sums_node_castSucc, LabelledBP.sums_node_castSucc]
      exact sums_seriesBP w P₁ P₂ u
    | last =>
      have hlast : (⟨m₂ + (Fin.last (n₁ + 1)).val, by omega⟩ : Fin (m₂ + 1 + (n₁ + 1))) =
          Fin.last (m₂ + 1 + n₁) := Fin.ext (by simp; omega)
      rw [seriesBP, hlast, LabelledBP.sums_node_last, LabelledBP.sums_node_last, List.map_map]
      have hmap : (edges.map ((fun e => w e.1 * (seriesBP P₁ P₂).sums w e.2) ∘
          fun e => (e.1, (⟨m₂ + e.2.val, by omega⟩ : Fin (m₂ + 1 + n₁))))) =
          (edges.map fun e => (w e.1 * P₁.sums w e.2) * P₂.value w) := by
        refine List.map_congr_left fun e _ => ?_
        simp only [Function.comp_apply, sums_seriesBP, mul_assoc]
      rw [hmap]
      clear hmap
      induction edges with
      | nil => simp
      | cons e es ih => simp [ih, add_mul]

private theorem value_seriesBP {L A : Type*} [Semiring A] (w : L → A) {n₁ m₂ : ℕ}
    (P₁ : LabelledBP L (n₁ + 1)) (P₂ : LabelledBP L (m₂ + 1)) :
    (seriesBP P₁ P₂).value w = P₁.value w * P₂.value w := by
  have hsrc : (seriesBP P₁ P₂).source = ⟨m₂ + P₁.source.val, by omega⟩ := by
    have h1 := source_val (seriesBP P₁ P₂)
    have h2 := source_val P₁
    exact Fin.ext (by dsimp; omega)
  rw [LabelledBP.value, hsrc]
  exact sums_seriesBP w P₁ P₂ P₁.source

private def embLeft (n₂ n₁ : ℕ) (v : Fin (n₁ + 1)) : Fin (n₂ + 1 + n₁) :=
  if h : v.val = 0 then ⟨0, by omega⟩ else ⟨n₂ + v.val, by omega⟩

private def mergeBP {L : Type*} {n₂ : ℕ} :
    {n₁ : ℕ} → LabelledBP L (n₁ + 1) → LabelledBP L (n₂ + 1) → LabelledBP L (n₂ + 1 + n₁)
  | 0, .target, B₂ => B₂
  | n₁ + 1, .node B₁ edges, B₂ =>
    (mergeBP B₁ B₂).node (edges.map fun e => (e.1, embLeft n₂ n₁ e.2))

private theorem sums_mergeBP_right {L A : Type*} [Semiring A] (w : L → A) {n₂ : ℕ} :
    ∀ {n₁ : ℕ} (B₁ : LabelledBP L (n₁ + 1)) (B₂ : LabelledBP L (n₂ + 1)) (u : Fin (n₂ + 1)),
      (mergeBP B₁ B₂).sums w (Fin.castAdd n₁ u) = B₂.sums w u
  | 0, .target, B₂, u => rfl
  | n₁ + 1, .node B₁ edges, B₂, u => by
    rw [mergeBP, show Fin.castAdd (n₁ + 1) u = (Fin.castAdd n₁ u).castSucc from rfl,
      LabelledBP.sums_node_castSucc]
    exact sums_mergeBP_right w B₁ B₂ u

private theorem sums_mergeBP_left {L A : Type*} [Semiring A] (w : L → A) {n₂ : ℕ} :
    ∀ {n₁ : ℕ} (B₁ : LabelledBP L (n₁ + 1)) (B₂ : LabelledBP L (n₂ + 1)) (v : Fin (n₁ + 1)),
      (mergeBP B₁ B₂).sums w (embLeft n₂ n₁ v) = B₁.sums w v
  | 0, .target, B₂, v => by
    have hv : v.val = 0 := by omega
    simp only [mergeBP, embLeft, hv, ↓reduceDIte, LabelledBP.sums_target]
    exact sums_zero w B₂
  | n₁ + 1, .node B₁ edges, B₂, v => by
    induction v using Fin.lastCases with
    | cast u =>
      have hcast : embLeft n₂ (n₁ + 1) u.castSucc = (embLeft n₂ n₁ u).castSucc := by
        simp only [embLeft, Fin.val_castSucc]
        split_ifs <;> rfl
      rw [mergeBP, hcast, LabelledBP.sums_node_castSucc, LabelledBP.sums_node_castSucc]
      exact sums_mergeBP_left w B₁ B₂ u
    | last =>
      have hlast : embLeft n₂ (n₁ + 1) (Fin.last (n₁ + 1)) = Fin.last (n₂ + 1 + n₁) := by
        apply Fin.ext
        simp only [embLeft, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        omega
      rw [mergeBP, hlast, LabelledBP.sums_node_last, LabelledBP.sums_node_last, List.map_map]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp_apply, sums_mergeBP_left]

private def parallelBP {L : Type*} {n₁ n₂ : ℕ} :
    LabelledBP L (n₁ + 2) → LabelledBP L (n₂ + 2) → LabelledBP L (n₂ + 1 + n₁ + 1)
  | .node B₁ edges₁, .node B₂ edges₂ =>
    (mergeBP B₁ B₂).node
      ((edges₁.map fun e => (e.1, embLeft n₂ n₁ e.2)) ++
       (edges₂.map fun e => (e.1, Fin.castAdd n₁ e.2)))

private theorem value_parallelBP {L A : Type*} [Semiring A] (w : L → A) {n₁ n₂ : ℕ}
    (P₁ : LabelledBP L (n₁ + 2)) (P₂ : LabelledBP L (n₂ + 2)) :
    (parallelBP P₁ P₂).value w = P₁.value w + P₂.value w := by
  cases P₁ with
  | node B₁ edges₁ =>
    cases P₂ with
    | node B₂ edges₂ =>
      simp only [parallelBP, LabelledBP.value, LabelledBP.source, LabelledBP.sums_node_last,
        List.map_append, List.sum_append, List.map_map]
      congr 1
      · congr 1
        refine List.map_congr_left fun e _ => ?_
        simp only [Function.comp_apply, sums_mergeBP_left]
      · congr 1
        refine List.map_congr_left fun e _ => ?_
        simp only [Function.comp_apply, sums_mergeBP_right]

private theorem exists_algebraMap_of_leafSize_eq_zero {K : Type*} [CommSemiring K] {n : ℕ}
    (F : Formula (arithSignature K) n) (hF : F.leafSize = 0) :
    ∃ c : K, F.noncommPolynomial = algebraMap K (FreeAlgebra K (Fin n)) c := by
  induction F with
  | input i => simp at hF
  | gate op args ih =>
    cases op with
    | const c => exact ⟨c, by simp⟩
    | add =>
      simp only [Formula.leafSize_gate, arithSignature, ArithOp.arity, Fin.sum_univ_two,
        Nat.add_eq_zero_iff] at hF
      obtain ⟨c₀, hc₀⟩ := ih 0 hF.1
      obtain ⟨c₁, hc₁⟩ := ih 1 hF.2
      exact ⟨c₀ + c₁, by simp [hc₀, hc₁]⟩
    | mul =>
      simp only [Formula.leafSize_gate, arithSignature, ArithOp.arity, Fin.sum_univ_two,
        Nat.add_eq_zero_iff] at hF
      obtain ⟨c₀, hc₀⟩ := ih 0 hF.1
      obtain ⟨c₁, hc₁⟩ := ih 1 hF.2
      exact ⟨c₀ * c₁, by simp [hc₀, hc₁]⟩

/-- **Free-constants formula-to-ABP compilation:** over any commutative semiring `K`, every
non-commutative arithmetic formula `F` (arbitrary depth, non-homogeneous, unlimited free scalar
constants) is computed by a general non-commutative ABP `LabelledBP (NoncommAffineForm K (Fin n)) s`
with `2 ≤ s` and `s ≤ max 1 F.leafSize + 1` vertices. -/
theorem exists_labelledBP_of_leafSize {K : Type*} [CommSemiring K] {n : ℕ}
    (F : Formula (arithSignature K) n) :
    ∃ (s : ℕ) (P : LabelledBP (NoncommAffineForm K (Fin n)) s),
      P.value NoncommAffineForm.value = F.noncommPolynomial ∧
      2 ≤ s ∧ s ≤ max 1 F.leafSize + 1 := by
  suffices h : ∃ (inner : ℕ) (P : LabelledBP (NoncommAffineForm K (Fin n)) (inner + 2)),
      P.value NoncommAffineForm.value = F.noncommPolynomial ∧
      inner + 1 ≤ max 1 F.leafSize by
    obtain ⟨inner, P, hP, hle⟩ := h
    exact ⟨inner + 2, P, hP, by omega, by omega⟩
  induction F with
  | input i =>
    refine ⟨0, LabelledBP.target.node [(⟨0, Pi.single i 1⟩, 0)], ?_, by simp⟩
    rw [LabelledBP.value, LabelledBP.source, LabelledBP.sums_node_last]
    simp [NoncommAffineForm.value, Pi.single_apply]
  | gate op args ih =>
    cases op with
    | const c =>
      refine ⟨0, LabelledBP.target.node [(⟨c, 0⟩, 0)], ?_, by simp⟩
      rw [LabelledBP.value, LabelledBP.source, LabelledBP.sums_node_last]
      simp [NoncommAffineForm.value]
    | add =>
      obtain ⟨i₀, P₀, hP₀, hle₀⟩ := ih 0
      obtain ⟨i₁, P₁, hP₁, hle₁⟩ := ih 1
      have hleaf : (Formula.gate (σ := arithSignature K) ArithOp.add args).leafSize =
          (args 0).leafSize + (args 1).leafSize := by
        simp [arithSignature, ArithOp.arity, Fin.sum_univ_two]
      refine ⟨i₁ + i₀, (by omega : i₁ + 1 + i₀ + 1 = i₁ + i₀ + 2) ▸ parallelBP P₀ P₁, ?_, by omega⟩
      rw [LabelledBP.value_cast, value_parallelBP, hP₀, hP₁, noncommPolynomial_add]
    | mul =>
      have hleaf : (Formula.gate (σ := arithSignature K) ArithOp.mul args).leafSize =
          (args 0).leafSize + (args 1).leafSize := by
        simp [arithSignature, ArithOp.arity, Fin.sum_univ_two]
      by_cases h0 : (args 0).leafSize = 0
      · obtain ⟨c, hc⟩ := exists_algebraMap_of_leafSize_eq_zero (args 0) h0
        obtain ⟨i₁, P₁, hP₁, hle₁⟩ := ih 1
        refine ⟨i₁, scaleBP c P₁, ?_, by omega⟩
        rw [value_scaleBP, hP₁, noncommPolynomial_mul, hc, Algebra.smul_def]
      · by_cases h1 : (args 1).leafSize = 0
        · obtain ⟨c, hc⟩ := exists_algebraMap_of_leafSize_eq_zero (args 1) h1
          obtain ⟨i₀, P₀, hP₀, hle₀⟩ := ih 0
          refine ⟨i₀, scaleBP c P₀, ?_, by omega⟩
          rw [value_scaleBP, hP₀, noncommPolynomial_mul, hc, Algebra.smul_def, Algebra.commutes]
        · obtain ⟨i₀, P₀, hP₀, hle₀⟩ := ih 0
          obtain ⟨i₁, P₁, hP₁, hle₁⟩ := ih 1
          refine ⟨i₁ + i₀ + 1,
            (by omega : (i₁ + 1) + 1 + (i₀ + 1) = (i₁ + i₀ + 1) + 2) ▸
              seriesBP (n₁ := i₀ + 1) (m₂ := i₁ + 1) P₀ P₁,
            ?_, by omega⟩
          rw [LabelledBP.value_cast, value_seriesBP, hP₀, hP₁, noncommPolynomial_mul]

end FormulaToABP

section FormulaLowerBounds

variable {K : Type*} [Field K]

/-- **Free-constants Nisan rank bound in `leafSize`:** for `k ≥ 1` and `m ≥ 1`, if
`rank M_{k,m}(F.noncommPolynomial) ≥ 1`, then `rank M_{k,m}(F.noncommPolynomial) + 1 ≤ F.leafSize`,
with no charge for scalar constants. -/
theorem rank_nisanMatrix_add_one_le_leafSize {n k m : ℕ}
    (F : Formula (arithSignature K) n) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hrank : 1 ≤ (nisanMatrix k m F.noncommPolynomial).rank) :
    (nisanMatrix k m F.noncommPolynomial).rank + 1 ≤ F.leafSize := by
  obtain ⟨s, P, hP, hs, hle⟩ := F.exists_labelledBP_of_leafSize
  have hbp := P.rank_nisanMatrix_value_add_two_le hs hk hm
  rw [hP] at hbp
  omega

/-- **Nisan rank bound in operation nodes `size`:** for `k ≥ 1` and `m ≥ 1`,
`rank M_{k,m}(F.noncommPolynomial) ≤ F.size`. -/
theorem rank_nisanMatrix_le_size {n k m : ℕ}
    (F : Formula (arithSignature K) n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (nisanMatrix k m F.noncommPolynomial).rank ≤ F.size := by
  by_cases h0 : (nisanMatrix k m F.noncommPolynomial).rank = 0
  · rw [h0]; exact Nat.zero_le _
  · have hleaf := F.rank_nisanMatrix_add_one_le_leafSize hk hm (by omega)
    have hsz := leafSize_le (r := 2)
      (fun op : (arithSignature K).Op => by cases op <;> simp [ArithOp.arity]) F
    simp only [Nat.reduceSub, one_mul] at hsz
    omega

/-- **Free-constants homogeneous sum-of-ranks bound:** if `F.noncommPolynomial` is homogeneous of
degree `d`, then `∑_{k ≤ d} rank M_k(F.noncommPolynomial) ≤ F.leafSize + 1`. -/
theorem sum_rank_nisanMatrix_le_leafSize_add_one {n d : ℕ}
    (F : Formula (arithSignature K) n) (hd : F.noncommPolynomial.IsHomogeneous d) :
    ∑ k ∈ Finset.range (d + 1), (nisanMatrix k (d - k) F.noncommPolynomial).rank ≤
      F.leafSize + 1 := by
  by_cases hf : F.noncommPolynomial = 0
  · have hzero : ∀ k ∈ Finset.range (d + 1),
        (nisanMatrix k (d - k) F.noncommPolynomial).rank = 0 := fun k _ => by
      have hm : nisanMatrix k (d - k) F.noncommPolynomial = 0 := by
        ext u v; simp [hf]
      rw [hm, Matrix.rank_zero]
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le _
  · cases d with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
      exact ((Matrix.rank_le_card_height _).trans (le_of_eq (by simp))).trans
        (Nat.le_add_left 1 _)
    | succ d =>
      have hleaf : 1 ≤ F.leafSize := by
        by_contra h0
        obtain ⟨c, hc⟩ := exists_algebraMap_of_leafSize_eq_zero F (by omega)
        obtain ⟨w, hw⟩ := exists_coeff_ne_zero hf
        have hlen := hd w hw
        rw [hc, coeff_algebraMap] at hw
        have hw1 : w = 1 := by
          by_contra hne
          exact hw (Finsupp.single_eq_of_ne' (Ne.symm hne))
        rw [hw1] at hlen
        simp at hlen
      obtain ⟨s, P, hP, _, hle⟩ := F.exists_labelledBP_of_leafSize
      have hleast := (LabelledBP.isLeast_nodes_value_eq hd hf (Nat.succ_ne_zero d)).2 ⟨P, hP⟩
      omega

/-- **Nisan's free-constants non-commutative formula lower bound (leaf-size form)**
([Nisan1991NonCommutative]): over every field `K` and every `n : ℕ`, any
non-commutative arithmetic formula (arbitrary depth, non-homogeneous, with unlimited free scalar
constants) whose polynomial is weakly equivalent to `noncommPermanent K n` (in particular,
`noncommPermanent K n` itself or `cayleyDeterminant K n`) satisfies `2 ^ n ≤ F.leafSize + 1`. -/
theorem two_pow_le_leafSize_add_one_of_weaklyEquivalent {n : ℕ}
    (F : Formula (arithSignature K) (n * n))
    (hF : WeaklyEquivalent F.noncommPolynomial (noncommPermanent K n)) :
    2 ^ n ≤ F.leafSize + 1 :=
  (two_pow_le_sum_rank_nisanMatrix_of_weaklyEquivalent hF).trans
    (F.sum_rank_nisanMatrix_le_leafSize_add_one (isHomogeneous_of_weaklyEquivalent hF))

/-- **Nisan's free-constants non-commutative formula lower bound (operation-node form):**
`2 ^ n ≤ F.size + 2` for every formula weakly equivalent to `noncommPermanent K n`. -/
theorem two_pow_le_size_add_two_of_weaklyEquivalent {n : ℕ}
    (F : Formula (arithSignature K) (n * n))
    (hF : WeaklyEquivalent F.noncommPolynomial (noncommPermanent K n)) :
    2 ^ n ≤ F.size + 2 := by
  have hleaf := F.two_pow_le_leafSize_add_one_of_weaklyEquivalent hF
  have hsz := leafSize_le (r := 2)
    (fun op : (arithSignature K).Op => by cases op <;> simp [ArithOp.arity]) F
  simp only [Nat.reduceSub, one_mul] at hsz
  omega

/-- **Superpolynomial non-commutative formula lower bound for `noncommPermanent`:** over every field
`K`, for every polynomially bounded `p`, eventually no non-commutative arithmetic formula of leaf
size at most `p n` computes `noncommPermanent K n`. -/
theorem eventually_leafSize_gt_noncommPermanent (K : Type*) [Field K]
    {p : ℕ → ℕ} (hp : Cslib.PolynomiallyBounded p) :
    ∀ᶠ n in atTop, ∀ F : Formula (arithSignature K) (n * n),
      F.noncommPolynomial = noncommPermanent K n → p n < F.leafSize := by
  filter_upwards [(hp.add (Cslib.PolynomiallyBounded.const 1)).eventually_lt_two_pow] with
    n hlt F hF
  have h := F.two_pow_le_leafSize_add_one_of_weaklyEquivalent (hF ▸ WeaklyEquivalent.refl _)
  omega

/-- **Superpolynomial non-commutative formula lower bound for `cayleyDeterminant`:** over every
field `K`, for every polynomially bounded `p`, eventually no non-commutative arithmetic formula of
leaf size at most `p n` computes `cayleyDeterminant K n`. -/
theorem eventually_leafSize_gt_cayleyDeterminant (K : Type*) [Field K]
    {p : ℕ → ℕ} (hp : Cslib.PolynomiallyBounded p) :
    ∀ᶠ n in atTop, ∀ F : Formula (arithSignature K) (n * n),
      F.noncommPolynomial = cayleyDeterminant K n → p n < F.leafSize := by
  filter_upwards [(hp.add (Cslib.PolynomiallyBounded.const 1)).eventually_lt_two_pow] with
    n hlt F hF
  have h := F.two_pow_le_leafSize_add_one_of_weaklyEquivalent
    (hF ▸ weaklyEquivalent_cayleyDeterminant_noncommPermanent)
  omega

/-- **Non-commutative formula lower bound for `palindrome`** ([Nisan1991NonCommutative]):
for `m ≥ 1` and `n ≥ 1`, any non-commutative arithmetic formula computing `palindrome K (Fin n) m`
has `leafSize ≥ n ^ m + 1`. -/
theorem pow_add_one_le_leafSize_palindrome {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (F : Formula (arithSignature K) n) (hF : F.noncommPolynomial = palindrome K (Fin n) m) :
    n ^ m + 1 ≤ F.leafSize := by
  have hpos : 1 ≤ n ^ m := Nat.one_le_pow m n hn
  have h := F.rank_nisanMatrix_add_one_le_leafSize (k := m) (m := m) hm hm
    (by rw [hF, rank_nisanMatrix_palindrome, Fintype.card_fin]; exact hpos)
  rwa [hF, rank_nisanMatrix_palindrome, Fintype.card_fin] at h

/-- Operation-node form `n ^ m ≤ F.size` for non-commutative formulas computing `palindrome`. -/
theorem pow_le_size_palindrome {n m : ℕ}
    (F : Formula (arithSignature K) n) (hF : F.noncommPolynomial = palindrome K (Fin n) m) :
    n ^ m ≤ F.size := by
  cases m with
  | zero =>
    cases F with
    | input i =>
      exfalso
      have hcoeff := congrArg (coeff (1 : FreeMonoid (Fin n))) hF
      rw [noncommPolynomial_input, palindrome_zero, coeff_ι, coeff_one,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne' (fun h => by
          have := congrArg (fun z => z.toList.length) h; simp at this)] at hcoeff
      exact zero_ne_one hcoeff
    | gate op args => simp
  | succ m =>
    have h := F.rank_nisanMatrix_le_size (k := m + 1) (m := m + 1) (Nat.succ_pos m) (Nat.succ_pos m)
    rwa [hF, rank_nisanMatrix_palindrome, Fintype.card_fin] at h

/-- **Non-commutative formula lower bound for `doubled`:** for `m ≥ 1` and `n ≥ 1`, any
non-commutative arithmetic formula computing `doubled K (Fin n) m` has `leafSize ≥ n ^ m + 1`. -/
theorem pow_add_one_le_leafSize_doubled {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (F : Formula (arithSignature K) n) (hF : F.noncommPolynomial = doubled K (Fin n) m) :
    n ^ m + 1 ≤ F.leafSize := by
  have hpos : 1 ≤ n ^ m := Nat.one_le_pow m n hn
  have h := F.rank_nisanMatrix_add_one_le_leafSize (k := m) (m := m) hm hm
    (by rw [hF, rank_nisanMatrix_doubled, Fintype.card_fin]; exact hpos)
  rwa [hF, rank_nisanMatrix_doubled, Fintype.card_fin] at h

/-- Operation-node form `n ^ m ≤ F.size` for non-commutative formulas computing `doubled`. -/
theorem pow_le_size_doubled {n m : ℕ}
    (F : Formula (arithSignature K) n) (hF : F.noncommPolynomial = doubled K (Fin n) m) :
    n ^ m ≤ F.size := by
  cases m with
  | zero =>
    cases F with
    | input i =>
      exfalso
      have hcoeff := congrArg (coeff (1 : FreeMonoid (Fin n))) hF
      have h1 : coeff (1 : FreeMonoid (Fin n)) (doubled K (Fin n) 0) = 1 := by
        simpa [FreeMonoid.ofFn_zero] using
          coeff_doubled (K := K) (X := Fin n) (m := 0) Fin.elim0 Fin.elim0
      rw [noncommPolynomial_input, h1, coeff_ι, Finsupp.single_eq_of_ne' (fun h => by
        have := congrArg (fun z => z.toList.length) h; simp at this)] at hcoeff
      exact zero_ne_one hcoeff
    | gate op args => simp
  | succ m =>
    have h := F.rank_nisanMatrix_le_size (k := m + 1) (m := m + 1) (Nat.succ_pos m) (Nat.succ_pos m)
    rwa [hF, rank_nisanMatrix_doubled, Fintype.card_fin] at h

end FormulaLowerBounds

end Cslib.Circuits.Formula
