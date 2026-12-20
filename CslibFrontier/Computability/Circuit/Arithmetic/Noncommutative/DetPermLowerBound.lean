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

private theorem mem_innerSpan_node_last_succ {K X : Type*} [Field K] [Fintype X] {r m : ℕ}
    (B : LabelledBP (NoncommAffineForm K X) (r + 1))
    (edges : List (NoncommAffineForm K X × Fin (r + 1)))
    (x : X) (u : FreeMonoid X)
    (hB : ∀ (u' : FreeMonoid X) (v : Fin (r + 1)),
      (fun w : Fin m → X => coeff (u' * FreeMonoid.ofFn w) (B.sums NoncommAffineForm.value v)) ∈
      innerSpan B m) :
    (fun w : Fin m → X =>
      coeff ((FreeMonoid.of x * u) * FreeMonoid.ofFn w)
        ((B.node edges).sums NoncommAffineForm.value (Fin.last (r + 1)))) ∈
    innerSpan B m := by
  let L : FreeAlgebra K X →ₗ[K] (Fin m → X) → K :=
    ⟨⟨fun p w => coeff ((FreeMonoid.of x * u) * FreeMonoid.ofFn w) p,
      fun p q => funext fun w => map_add _ p q⟩, fun c p => funext fun w => map_smul _ c p⟩
  change L ((B.node edges).sums NoncommAffineForm.value (Fin.last (r + 1))) ∈ innerSpan B m
  rw [LabelledBP.sums_node_last, map_list_sum, List.map_map]
  refine list_sum_mem fun y hy => ?_
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy
  convert Submodule.add_mem _ (Submodule.smul_mem _ e.1.const (hB (FreeMonoid.of x * u) e.2))
    (Submodule.smul_mem _ (e.1.linear x) (hB u e.2)) using 1
  exact funext fun w => by simp [L, mul_assoc, coeff_of_mul_value_mul]

private theorem mem_innerSpan {K X : Type*} [Field K] [Fintype X] {m : ℕ} (hm : 1 ≤ m) :
    ∀ {r : ℕ} (B : LabelledBP (NoncommAffineForm K X) (r + 1)) (u : FreeMonoid X) (v : Fin (r + 1)),
      (fun w : Fin m → X => coeff (u * FreeMonoid.ofFn w) (B.sums NoncommAffineForm.value v)) ∈
      innerSpan B m
  | 0, .target, u, v => by
    convert Submodule.zero_mem (innerSpan .target m)
    rw [LabelledBP.sums_target, coeff_one]
    exact Finsupp.single_eq_of_ne' fun h =>
      absurd (congrArg (List.length ∘ FreeMonoid.toList) h) (by simp; omega)
  | r + 1, .node B edges, u, v => by
    have hmono : innerSpan B m ≤ innerSpan (B.node edges) m :=
      Submodule.span_le.2 fun _ ⟨j, hj⟩ => hj ▸ Submodule.subset_span ⟨j.castSucc, funext fun w =>
        congrArg (coeff (FreeMonoid.ofFn w)) (LabelledBP.sums_node_castSucc _ _ _ j.succ)⟩
    refine v.lastCases ?_ fun v' =>
      by simpa [LabelledBP.sums_node_castSucc] using hmono (mem_innerSpan hm B u v')
    cases u with
    | one => exact Submodule.subset_span ⟨Fin.last r, funext fun w => by simp⟩
    | of_mul x u' => exact hmono (mem_innerSpan_node_last_succ B edges x u' (mem_innerSpan hm B))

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
    have hspan : Submodule.span K (Set.range (nisanMatrix (k' + 1) m
        ((B.node edges).value NoncommAffineForm.value)).row) ≤ innerSpan B m :=
      Submodule.span_le.2 fun _ ⟨u, hu⟩ => hu ▸ by
        change _ ∈ innerSpan B m
        convert mem_innerSpan_node_last_succ B edges (u 0) (FreeMonoid.ofFn (Fin.tail u))
          (mem_innerSpan hm B) using 1
        ext w
        simp [nisanMatrix_apply, LabelledBP.value, LabelledBP.source, ← FreeMonoid.ofFn_cons,
          Fin.cons_self_tail]
    rw [← Matrix.finrank_span_range_row]
    exact Nat.add_le_add_right
      ((Submodule.finrank_mono hspan).trans
        ((finrank_range_le_card _).trans_eq (Fintype.card_fin r))) 2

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
    have hcoeff := congrArg (coeff (1 : FreeMonoid X)) hP
    simp [LabelledBP.value, coeff_one,
      hf.coeff_eq_zero (show (1 : FreeMonoid X).toList.length ≠ m + m by simp; omega)] at hcoeff
  | node B edges =>
    simpa [hP, hrank] using (B.node edges).rank_nisanMatrix_value_add_two_le
      (Nat.succ_le_succ (one_le_nodes B)) hm hm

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
  simp [smulAffine, NoncommAffineForm.value, Algebra.smul_def, mul_add, Finset.mul_sum, mul_assoc]

private def scaleBP {K X : Type*} [Mul K] {inner : ℕ} (c : K) :
    LabelledBP (NoncommAffineForm K X) (inner + 2) →
      LabelledBP (NoncommAffineForm K X) (inner + 2)
  | .node B edges => B.node (edges.map fun e => (smulAffine c e.1, e.2))

private theorem value_scaleBP {K X : Type*} [CommSemiring K] [Fintype X] {inner : ℕ} (c : K) :
    ∀ (P : LabelledBP (NoncommAffineForm K X) (inner + 2)),
      (scaleBP c P).value NoncommAffineForm.value = c • P.value NoncommAffineForm.value
  | .node _ _ => by
    simp [scaleBP, LabelledBP.value, LabelledBP.source, LabelledBP.sums_node_last, List.map_map,
      Function.comp_def, smulAffine_value, Algebra.smul_def, mul_assoc, List.sum_map_mul_left]

private theorem sums_zero {L A : Type*} [Semiring A] (w : L → A) :
    ∀ {n : ℕ} (B : LabelledBP L (n + 1)), B.sums w 0 = 1
  | 0, .target => rfl
  | _ + 1, .node B _ => (LabelledBP.sums_node_castSucc _ _ _ 0).trans (sums_zero w B)

private def graftIdx (m₂ n₁ : ℕ) (t₀ : Fin (m₂ + 1)) (v : Fin (n₁ + 1)) : Fin (m₂ + 1 + n₁) :=
  if v.val = 0 then Fin.castAdd n₁ t₀ else ⟨m₂ + v.val, by omega⟩

private def graftBP {L : Type*} {m₂ : ℕ} (t₀ : Fin (m₂ + 1)) :
    {n₁ : ℕ} → LabelledBP L (n₁ + 1) → LabelledBP L (m₂ + 1) → LabelledBP L (m₂ + 1 + n₁)
  | 0, .target, P₂ => P₂
  | n₁ + 1, .node P₁ edges, P₂ =>
    (graftBP t₀ P₁ P₂).node (edges.map fun e => (e.1, graftIdx m₂ n₁ t₀ e.2))

private theorem sums_graftBP_right {L A : Type*} [Semiring A] (w : L → A) {m₂ : ℕ}
    (t₀ : Fin (m₂ + 1)) :
    ∀ {n₁ : ℕ} (P₁ : LabelledBP L (n₁ + 1)) (P₂ : LabelledBP L (m₂ + 1)) (u : Fin (m₂ + 1)),
      (graftBP t₀ P₁ P₂).sums w (Fin.castAdd n₁ u) = P₂.sums w u
  | 0, .target, _, _ => rfl
  | _ + 1, .node P₁ _, P₂, u =>
    (LabelledBP.sums_node_castSucc _ _ _ _).trans (sums_graftBP_right w t₀ P₁ P₂ u)

private theorem sums_graftBP_left {L A : Type*} [Semiring A] (w : L → A) {m₂ : ℕ}
    (t₀ : Fin (m₂ + 1)) :
    ∀ {n₁ : ℕ} (P₁ : LabelledBP L (n₁ + 1)) (P₂ : LabelledBP L (m₂ + 1)) (v : Fin (n₁ + 1)),
      (graftBP t₀ P₁ P₂).sums w (graftIdx m₂ n₁ t₀ v) = P₁.sums w v * P₂.sums w t₀
  | 0, .target, _, _ => by simp [graftBP, graftIdx]
  | n₁ + 1, .node P₁ _, P₂, v => v.lastCases (by
      rw [graftBP, show graftIdx m₂ (n₁ + 1) t₀ (Fin.last (n₁ + 1)) = Fin.last (m₂ + 1 + n₁) from
        Fin.ext (by simp [graftIdx]; omega), LabelledBP.sums_node_last, LabelledBP.sums_node_last]
      simp [List.map_map, Function.comp_def, sums_graftBP_left, ← mul_assoc,
        List.sum_map_mul_right])
    fun u => by
      rw [graftBP, show graftIdx m₂ (n₁ + 1) t₀ u.castSucc = (graftIdx m₂ n₁ t₀ u).castSucc by
        simp only [graftIdx, Fin.val_castSucc]; split_ifs <;> rfl,
        LabelledBP.sums_node_castSucc, LabelledBP.sums_node_castSucc]
      exact sums_graftBP_left w t₀ P₁ P₂ u

private theorem value_graftBP_last {L A : Type*} [Semiring A] (w : L → A) {n₁ n₂ : ℕ} :
    ∀ (P₁ : LabelledBP L (n₁ + 2)) (P₂ : LabelledBP L (n₂ + 2)),
      (graftBP (Fin.last (n₂ + 1)) (n₁ := n₁ + 1) P₁ P₂).value w = P₁.value w * P₂.value w
  | .node B₁ e₁, .node B₂ e₂ => by
    have h := sums_graftBP_left w (Fin.last (n₂ + 1)) (B₁.node e₁) (B₂.node e₂) (Fin.last (n₁ + 1))
    rwa [show graftIdx (n₂ + 1) (n₁ + 1) (Fin.last (n₂ + 1)) (Fin.last (n₁ + 1)) =
      Fin.last (n₂ + 1 + 1 + n₁) from Fin.ext (by simp [graftIdx]; omega)] at h

private def parallelBP {L : Type*} {n₁ n₂ : ℕ} :
    LabelledBP L (n₁ + 2) → LabelledBP L (n₂ + 2) → LabelledBP L (n₂ + 1 + n₁ + 1)
  | .node B₁ edges₁, .node B₂ edges₂ =>
    (graftBP 0 B₁ B₂).node
      ((edges₁.map fun e => (e.1, graftIdx n₂ n₁ 0 e.2)) ++
       (edges₂.map fun e => (e.1, Fin.castAdd n₁ e.2)))

private theorem value_parallelBP {L A : Type*} [Semiring A] (w : L → A) {n₁ n₂ : ℕ} :
    ∀ (P₁ : LabelledBP L (n₁ + 2)) (P₂ : LabelledBP L (n₂ + 2)),
      (parallelBP P₁ P₂).value w = P₁.value w + P₂.value w
  | .node _ _, .node _ _ => by
    simp [parallelBP, LabelledBP.value, LabelledBP.source, LabelledBP.sums_node_last,
      List.map_map, Function.comp_def, sums_graftBP_left, sums_graftBP_right, sums_zero]

private theorem exists_algebraMap_of_leafSize_eq_zero {K : Type*} [CommSemiring K] {n : ℕ}
    (F : Formula (arithSignature K) n) (hF : F.leafSize = 0) :
    ∃ c : K, F.noncommPolynomial = algebraMap K (FreeAlgebra K (Fin n)) c := by
  induction F with
  | input i => simp at hF
  | gate op args ih =>
    cases op with
    | const c => exact ⟨c, by simp⟩
    | add | mul =>
      simp only [Formula.leafSize_gate, arithSignature, ArithOp.arity, Fin.sum_univ_two,
        Nat.add_eq_zero_iff] at hF
      obtain ⟨⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩⟩ := And.intro (ih 0 hF.1) (ih 1 hF.2)
      first
      | exact ⟨c₀ + c₁, by rw [noncommPolynomial_add, hc₀, hc₁, map_add]⟩
      | exact ⟨c₀ * c₁, by rw [noncommPolynomial_mul, hc₀, hc₁, map_mul]⟩

/-- **Free-constants formula-to-ABP compilation:** over any commutative semiring `K`, every
non-commutative arithmetic formula `F` (arbitrary depth, non-homogeneous, unlimited free scalar
constants) is computed by a general non-commutative ABP `LabelledBP (NoncommAffineForm K (Fin n)) s`
with `2 ≤ s` and `s ≤ max 1 F.leafSize + 1` vertices. -/
theorem exists_labelledBP_of_leafSize {K : Type*} [CommSemiring K] {n : ℕ}
    (F : Formula (arithSignature K) n) :
    ∃ (s : ℕ) (P : LabelledBP (NoncommAffineForm K (Fin n)) s),
      P.value NoncommAffineForm.value = F.noncommPolynomial ∧
      2 ≤ s ∧ s ≤ max 1 F.leafSize + 1 := by
  suffices ∃ (inner : ℕ) (P : LabelledBP (NoncommAffineForm K (Fin n)) (inner + 2)),
      P.value NoncommAffineForm.value = F.noncommPolynomial ∧ inner + 1 ≤ max 1 F.leafSize by
    obtain ⟨inner, P, hP, hle⟩ := this
    exact ⟨inner + 2, P, hP, by omega, by omega⟩
  have hsingle (a : NoncommAffineForm K (Fin n)) :
      (LabelledBP.target.node [(a, 0)]).value NoncommAffineForm.value = a.value := by
    simpa [LabelledBP.value, LabelledBP.source] using
      LabelledBP.sums_node_last NoncommAffineForm.value LabelledBP.target [(a, 0)]
  induction F with
  | input i =>
    exact ⟨0, LabelledBP.target.node [(⟨0, Pi.single i 1⟩, 0)],
      by simp [hsingle, NoncommAffineForm.value, Pi.single_apply], by simp⟩
  | gate op args ih =>
    cases op with
    | const c =>
      exact ⟨0, LabelledBP.target.node [(⟨c, 0⟩, 0)],
        by simp [hsingle, NoncommAffineForm.value], by simp⟩
    | add =>
      obtain ⟨⟨i₀, P₀, hP₀, hle₀⟩, ⟨i₁, P₁, hP₁, hle₁⟩⟩ := And.intro (ih 0) (ih 1)
      exact ⟨i₁ + i₀, (by omega : i₁ + 1 + i₀ + 1 = i₁ + i₀ + 2) ▸ parallelBP P₀ P₁,
        by rw [LabelledBP.value_cast, value_parallelBP, hP₀, hP₁, noncommPolynomial_add],
        by simp [arithSignature, ArithOp.arity, Fin.sum_univ_two]; omega⟩
    | mul =>
      have hsz : (Formula.gate (σ := arithSignature K) ArithOp.mul args).leafSize =
          (args 0).leafSize + (args 1).leafSize := by
        simp [arithSignature, ArithOp.arity, Fin.sum_univ_two]
      obtain ⟨⟨i₀, P₀, hP₀, hle₀⟩, ⟨i₁, P₁, hP₁, hle₁⟩⟩ := And.intro (ih 0) (ih 1)
      by_cases h0 : (args 0).leafSize = 0
      · obtain ⟨c, hc⟩ := exists_algebraMap_of_leafSize_eq_zero (args 0) h0
        exact ⟨i₁, scaleBP c P₁,
          by rw [value_scaleBP, hP₁, noncommPolynomial_mul, hc, Algebra.smul_def], by omega⟩
      · by_cases h1 : (args 1).leafSize = 0
        · obtain ⟨c, hc⟩ := exists_algebraMap_of_leafSize_eq_zero (args 1) h1
          exact ⟨i₀, scaleBP c P₀,
            by
              rw [value_scaleBP, hP₀, noncommPolynomial_mul, hc, Algebra.smul_def,
                Algebra.commutes],
            by omega⟩
        · exact ⟨i₁ + i₀ + 1,
            (by omega : (i₁ + 1) + 1 + (i₀ + 1) = (i₁ + i₀ + 1) + 2) ▸
              graftBP (Fin.last (i₁ + 1)) (n₁ := i₀ + 1) P₀ P₁,
            by rw [LabelledBP.value_cast, value_graftBP_last, hP₀, hP₁, noncommPolynomial_mul],
            by omega⟩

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
  have hbp := hP ▸ P.rank_nisanMatrix_value_add_two_le hs hk hm
  omega

/-- **Nisan rank bound in operation nodes `size`:** for `k ≥ 1` and `m ≥ 1`,
`rank M_{k,m}(F.noncommPolynomial) ≤ F.size`. -/
theorem rank_nisanMatrix_le_size {n k m : ℕ}
    (F : Formula (arithSignature K) n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (nisanMatrix k m F.noncommPolynomial).rank ≤ F.size := by
  by_cases h0 : (nisanMatrix k m F.noncommPolynomial).rank = 0
  · omega
  · have := F.rank_nisanMatrix_add_one_le_leafSize hk hm (by omega)
    have : F.leafSize ≤ F.size + 1 := by
      simpa using leafSize_le (r := 2)
        (fun op : (arithSignature K).Op => by cases op <;> simp [ArithOp.arity]) F
    omega

/-- **Free-constants homogeneous sum-of-ranks bound:** if `F.noncommPolynomial` is homogeneous of
degree `d`, then `∑_{k ≤ d} rank M_k(F.noncommPolynomial) ≤ F.leafSize + 1`. -/
theorem sum_rank_nisanMatrix_le_leafSize_add_one {n d : ℕ}
    (F : Formula (arithSignature K) n) (hd : F.noncommPolynomial.IsHomogeneous d) :
    ∑ k ∈ Finset.range (d + 1), (nisanMatrix k (d - k) F.noncommPolynomial).rank ≤
      F.leafSize + 1 := by
  by_cases hf : F.noncommPolynomial = 0
  · have h0 (k : ℕ) : nisanMatrix k (d - k) (0 : FreeAlgebra K (Fin n)) = 0 :=
      Matrix.ext fun _ _ => by simp
    simp [hf, h0]
  · cases d with
    | zero =>
      simpa using ((Matrix.rank_le_card_height (nisanMatrix 0 0 F.noncommPolynomial)).trans_eq
        (by simp)).trans (Nat.le_add_left 1 F.leafSize)
    | succ d =>
      have hleaf : 1 ≤ F.leafSize := Nat.pos_of_ne_zero fun h0 => by
        obtain ⟨c, hc⟩ := exists_algebraMap_of_leafSize_eq_zero F h0
        obtain ⟨w, hw⟩ := exists_coeff_ne_zero hf
        by_cases h1 : (1 : FreeMonoid (Fin n)) = w
        · simpa [← h1] using hd w hw
        · simp [hc, coeff_algebraMap, Finsupp.single_eq_of_ne' h1] at hw
      obtain ⟨s, P, hP, _, hle⟩ := F.exists_labelledBP_of_leafSize
      have := (LabelledBP.isLeast_nodes_value_eq hd hf (Nat.succ_ne_zero d)).2 ⟨P, hP⟩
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
  have := F.two_pow_le_leafSize_add_one_of_weaklyEquivalent hF
  have : F.leafSize ≤ F.size + 1 := by
    simpa using leafSize_le (r := 2)
      (fun op : (arithSignature K).Op => by cases op <;> simp [ArithOp.arity]) F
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
  have := F.two_pow_le_leafSize_add_one_of_weaklyEquivalent (hF ▸ WeaklyEquivalent.refl _)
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
  have := F.two_pow_le_leafSize_add_one_of_weaklyEquivalent
    (hF ▸ weaklyEquivalent_cayleyDeterminant_noncommPermanent)
  omega

/-- **Non-commutative formula lower bound for `palindrome`** ([Nisan1991NonCommutative]):
for `m ≥ 1` and `n ≥ 1`, any non-commutative arithmetic formula computing `palindrome K (Fin n) m`
has `leafSize ≥ n ^ m + 1`. -/
theorem pow_add_one_le_leafSize_palindrome {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (F : Formula (arithSignature K) n) (hF : F.noncommPolynomial = palindrome K (Fin n) m) :
    n ^ m + 1 ≤ F.leafSize := by
  simpa [hF, rank_nisanMatrix_palindrome] using
    F.rank_nisanMatrix_add_one_le_leafSize (k := m) (m := m) hm hm
      (by simpa [hF, rank_nisanMatrix_palindrome] using Nat.one_le_pow m n hn)

/-- Operation-node form `n ^ m ≤ F.size` for non-commutative formulas computing `palindrome`. -/
theorem pow_le_size_palindrome {n m : ℕ}
    (F : Formula (arithSignature K) n) (hF : F.noncommPolynomial = palindrome K (Fin n) m) :
    n ^ m ≤ F.size := by
  rcases m with _ | m
  · rcases F with i | ⟨_, _⟩
    · have h := congrArg (coeff (1 : FreeMonoid (Fin n))) hF
      simp [palindrome_zero, coeff_ι, coeff_one] at h
    · simp
  · simpa [hF, rank_nisanMatrix_palindrome] using
      F.rank_nisanMatrix_le_size (k := m + 1) (m := m + 1) (Nat.succ_pos m) (Nat.succ_pos m)

/-- **Non-commutative formula lower bound for `doubled`:** for `m ≥ 1` and `n ≥ 1`, any
non-commutative arithmetic formula computing `doubled K (Fin n) m` has `leafSize ≥ n ^ m + 1`. -/
theorem pow_add_one_le_leafSize_doubled {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (F : Formula (arithSignature K) n) (hF : F.noncommPolynomial = doubled K (Fin n) m) :
    n ^ m + 1 ≤ F.leafSize := by
  simpa [hF, rank_nisanMatrix_doubled] using
    F.rank_nisanMatrix_add_one_le_leafSize (k := m) (m := m) hm hm
      (by simpa [hF, rank_nisanMatrix_doubled] using Nat.one_le_pow m n hn)

/-- Operation-node form `n ^ m ≤ F.size` for non-commutative formulas computing `doubled`. -/
theorem pow_le_size_doubled {n m : ℕ}
    (F : Formula (arithSignature K) n) (hF : F.noncommPolynomial = doubled K (Fin n) m) :
    n ^ m ≤ F.size := by
  rcases m with _ | m
  · rcases F with i | ⟨_, _⟩
    · have h := (congrArg (coeff (1 : FreeMonoid (Fin n))) hF).trans <| by
        simpa [FreeMonoid.ofFn_zero] using
          coeff_doubled (K := K) (X := Fin n) (m := 0) Fin.elim0 Fin.elim0
      simp [coeff_ι] at h
    · simp
  · simpa [hF, rank_nisanMatrix_doubled] using
      F.rank_nisanMatrix_le_size (k := m + 1) (m := m + 1) (Nat.succ_pos m) (Nat.succ_pos m)

end FormulaLowerBounds

end Cslib.Circuits.Formula
