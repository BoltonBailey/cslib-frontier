/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.MinPlus
public import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.NegTriangleSubcubic
public import Mathlib.Data.Matrix.Block

/-!
# `FreeM Q` subroutine call-count steps for subcubic equivalences and log-free Kleene APSP

This module formalizes only the `FreeM Q` query-model subroutine call-count patterns extending
`MinPlus.lean`, `MinPlusViaNegTriangle.lean`, and `NegTriangleSubcubic.lean` after Vassilevska
Williams and Williams [VassilevskaWilliamsWilliams2018] over `MinTropical (WithTop ℤ)`, with all
pure reduction overhead (weight shifts, threshold scans, block indexing, padding, and binary-search
updates) uncharged. It is **not** a Word-RAM running-time reduction; the faithful Word-RAM
realization with charged data movement and bit-length-aware costs remains open in `#3076`.

* **Negative Triangle to `(min, +)` Product Verification** (intermediate `FreeM Q` call-count step
  after [VassilevskaWilliamsWilliams2018]): `Cslib.Query.negTriViaMinPlusVerify` decides
  `HasNegTriangle A B C` for arbitrary unbounded `MinTropical (WithTop ℤ)` matrices using **1 call**
  to a `2n × 2n` `(min, +)` verification subroutine. Missing edges `C i j = ⊤` are handled cleanly
  without `-∞` via the dynamic finite threshold `K = minFinite A + minFinite B - 1 < (A * B) i j`.
* **Symmetric Metricity (`IsPseudoEMetricMatrix`) & Reductions** (intermediate `FreeM Q` steps
  after [VassilevskaWilliamsWilliams2018]):
  - `Cslib.Query.metricityViaMinPlusVerify`: decides `IsPseudoEMetricMatrix D` with **1 call** to
    `verify D D D` (plus uncharged symmetry / zero-diagonal checks).
  - `Cslib.Query.negTriViaMetricity`: decides `HasNegTriangle A B C` for arbitrary unbounded
    `MinTropical (WithTop ℤ)` matrices with **1 call** to a `3n × 3n` metricity subroutine,
    computing `M' = max (maxAbsFinite ...) 1` dynamically and setting missing `C i j = ⊤` edges
    to `17 M' < 18 M' ≤ D(i, k) + D(k, j)` (handling both `C i j = ⊤` and `M = 0`).
* **Log-Free Kleene Block-APSP Reduction** (`Cslib.Query.apspViaMinPlus`):
  reduces `n × n` `APSP` (for `NoNegCycle W`) recursively to `2` half-size `APSP` calls, `6`
  half-size `(min, +)` matrix products (`mp`), and `2` half-size entrywise tropical matrix
  additions (`addMat`), yielding `T(2m) = 2 T(m) + 6 M(m) + 2 A(m)` and eliminating the
  `⌈log₂ n⌉` factor of `apspBySquaring`. Any `(min, +)` product and addition subroutines whose
  costs grow at least as fast as `4×` per doubling (including every `n^{3 - δ}` with `δ ≤ 1`,
  `n²` entrywise addition, and `n^{2.5} √log n` comparison bounds) yield an `APSP` algorithm with
  cost at most `3 M(2n) + A(2n) = O(M(n) + A(n))`.
* **`FreeM Q` Call-Cost Web (not Word-RAM time)**: combining `MinPlus.lean`,
  `MinPlusViaNegTriangle.lean`, `NegTriangleSubcubic.lean`, and this file establishes that an
  `O(n^{3 - δ})` call-cost subroutine (`0 ≤ δ ≤ 2`) for `MinPlusVerify` or `SymMetricity` yields:
  - an `O(n^{3 - δ / 3} log W)` call-cost `(min, +)` product for matrices whose product entries
    lie in `[-W, W]` (`W = 2 M` for inputs in `[-M, M]`), and
  - an `O(n^{3 - δ / 3} log n log (n M))` call-cost `APSP` algorithm (via `apspBySquaring` with
    `W = (n - 1) * M`) for every graph satisfying `NoNegCycle G ∧ FiniteEntriesBounded G M`.

## What is charged

As in `MinPlusViaNegTriangle.lean` and `NegTriangleSubcubic.lean`, `FreeM Q` charges only
subroutine queries (`verify`, `metricity`, `mp`, `addMat`); pure-code weight shifts, threshold
scans, and block indexing are uncharged (`O(n²)` in RAM). Parameterizing `apspBlockRec` and
`apspViaMinPlus` by `addMat` allows comparison-model clients to charge the `Θ(n²)` entrywise `min`
comparisons of `D + CAB` and `As + ABA` explicitly.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.IsPseudoEMetricMatrix`: symmetric, zero-diagonal matrix
  satisfying the triangle inequality over `MinTropical (WithTop ℤ)`.
* `Cslib.Query.minPlusVerifyViaMinPlus`: `(min, +)` verification from one `(min, +)` product.
* `Cslib.Query.negTriViaMinPlusVerify`: `FreeM Q` reduction `NegTri ≤_3 MinPlusVerify`.
* `Cslib.Query.metricityViaMinPlusVerify`: `FreeM Q` reduction `SymMetricity ≤_3 MinPlusVerify`.
* `Cslib.Query.negTriViaMetricity`: `FreeM Q` reduction `NegTri ≤_3 SymMetricity`.
* `Cslib.Query.apspViaMinPlus`: Kleene's recursive block-APSP reduction (`APSP ≤_3 MinPlus`
  without a `log n` factor, parameterized by `mp` and `addMat`).

## Main results

* `Cslib.Query.eval_negTriViaMinPlusVerify`, `Cslib.Query.cost_negTriViaMinPlusVerify_le`
* `Cslib.Query.eval_metricityViaMinPlusVerify`, `Cslib.Query.cost_metricityViaMinPlusVerify`
* `Cslib.Query.eval_negTriViaMetricity`, `Cslib.Query.cost_negTriViaMetricity_le`
* `Cslib.Query.isShortestDistances_apspViaMinPlus`, `Cslib.Query.cost_apspViaMinPlus_le`
* `Cslib.Query.isShortestDistances_apspBySquaring_of_bounded`: bounded-entry correctness of
  repeated squaring under `NoNegCycle G ∧ FiniteEntriesBounded G M` when `W ≥ (n - 1) * M`.
* `Cslib.Query.eval_minPlusViaVerify`, `Cslib.Query.cost_minPlusViaVerify_le_rpow`,
  `Cslib.Query.isShortestDistances_apspViaVerify`, `Cslib.Query.cost_apspViaVerify_le_rpow`
* `Cslib.Query.eval_minPlusViaMetricity`, `Cslib.Query.cost_minPlusViaMetricity_le_rpow`,
  `Cslib.Query.isShortestDistances_apspViaMetricity`, `Cslib.Query.cost_apspViaMetricity_le_rpow`

## References

* [V. Vassilevska Williams, R. Ryan Williams, *Subcubic Equivalences Between Path, Matrix, and
  Triangle Problems*, J. ACM 65(5), 2018][VassilevskaWilliamsWilliams2018]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, C. Stein, *Introduction to
  Algorithms*][CLRS2009]
-/

public section

open MinTropical Cslib.Algorithms.ShortestPaths
open Cslib.ForMathlib.MinTropical (add_eq_or add_le_left add_le_right exists_sum_eq sum_le_of_mem)

namespace Cslib.Algorithms.ShortestPaths

/-! ### Metric matrices (`SymMetricity`) -/

/-- A weight matrix `D` over `MinTropical (WithTop ℤ)` defines an extended pseudometric if it is
symmetric, has zero diagonal (`D i i = 1`, i.e., `untrop (D i i) = 0`), and satisfies the triangle
inequality `untrop (D i j) ≤ untrop (D i k) + untrop (D k j)` for all `i, j, k`
[VassilevskaWilliamsWilliams2018, §5]. Distinct indices may have distance zero or infinity.
This is the convention used throughout the `SymMetricity` reductions. -/
@[expose] def IsPseudoEMetricMatrix {I : Type*} (D : Matrix I I (MinTropical (WithTop ℤ))) : Prop :=
  (∀ i j, D i j = D j i) ∧
  (∀ i, D i i = 1) ∧
  (∀ i j k, untrop (D i j) ≤ untrop (D i k) + untrop (D k j))

instance {I : Type*} [Fintype I] (D : Matrix I I (MinTropical (WithTop ℤ))) :
    Decidable (IsPseudoEMetricMatrix D) :=
  decidable_of_iff
    ((∀ i j, untrop (D i j) = untrop (D j i)) ∧
      (∀ i, untrop (D i i) = 0) ∧
      (∀ i j k, untrop (D i j) ≤ untrop (D i k) + untrop (D k j)))
    ⟨fun ⟨h1, h2, h3⟩ =>
      ⟨fun i j => untrop_injective (h1 i j),
        fun i => untrop_injective ((h2 i).trans untrop_one.symm), h3⟩,
     fun ⟨h1, h2, h3⟩ =>
      ⟨fun i j => congrArg untrop (h1 i j),
        fun i => (congrArg untrop (h2 i)).trans untrop_one, h3⟩⟩

/-- A zero-diagonal matrix satisfies the triangle inequality iff `D * D = D` in `MinTropical`. -/
theorem isPseudoEMetricMatrix_iff_mul_self {I : Type*} [Fintype I]
    (D : Matrix I I (MinTropical (WithTop ℤ))) :
    IsPseudoEMetricMatrix D ↔ (∀ i j, D i j = D j i) ∧ (∀ i, D i i = 1) ∧ D * D = D := by
  refine and_congr_right fun _ => and_congr_right fun hdiag =>
    ⟨fun htri => Matrix.ext fun i j => le_antisymm ?_ ?_, fun hmul i j k => ?_⟩
  · simpa [Matrix.mul_apply, hdiag i] using
      sum_le_of_mem (fun k => D i k * D k j) (Finset.mem_univ i)
  · obtain ⟨k, -, hk⟩ := exists_sum_eq ⟨i, Finset.mem_univ i⟩ (fun k => D i k * D k j)
    simpa [Matrix.mul_apply, hk, ← untrop_le_iff] using htri i j k
  · have hle : D i j ≤ D i k * D k j := by
      conv_lhs => rw [← hmul, Matrix.mul_apply]
      exact sum_le_of_mem (fun x => D i x * D x j) (Finset.mem_univ k)
    simpa only [← untrop_le_iff, untrop_mul] using hle

end Cslib.Algorithms.ShortestPaths

namespace Cslib.Query

variable {Q : Type → Type}

/-! ### Section 1: `(min, +)` product verification from one `(min, +)` product -/

/-- `(min, +)` product verification from one call to a `(min, +)` product subroutine. -/
def minPlusVerifyViaMinPlus {I : Type} [Fintype I]
    (mp : Matrix I I (MinTropical (WithTop ℤ)) → Matrix I I (MinTropical (WithTop ℤ)) →
      FreeM Q (Matrix I I (MinTropical (WithTop ℤ))))
    (A B C : Matrix I I (MinTropical (WithTop ℤ))) : FreeM Q Bool := do
  let P ← mp A B
  return decide (∀ i j, untrop (P i j) = untrop (C i j))

theorem eval_minPlusVerifyViaMinPlus {I : Type} [Fintype I] (oracle : {ι : Type} → Q ι → ι)
    {mp : Matrix I I (MinTropical (WithTop ℤ)) → Matrix I I (MinTropical (WithTop ℤ)) →
      FreeM Q (Matrix I I (MinTropical (WithTop ℤ)))}
    {A B : Matrix I I (MinTropical (WithTop ℤ))} (hmp : (mp A B).eval oracle = A * B)
    (C : Matrix I I (MinTropical (WithTop ℤ))) :
    (minPlusVerifyViaMinPlus mp A B C).eval oracle = true ↔ A * B = C := by
  rw [minPlusVerifyViaMinPlus, FreeM.eval_bind, hmp, FreeM.eval_pure, decide_eq_true_eq]
  exact ⟨fun h => Matrix.ext fun i j => untrop_injective (h i j),
    fun h i j => congrArg untrop (congrFun₂ h i j)⟩

theorem cost_minPlusVerifyViaMinPlus {I : Type} [Fintype I] {T : Type} [AddMonoid T]
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → T)
    (mp : Matrix I I (MinTropical (WithTop ℤ)) → Matrix I I (MinTropical (WithTop ℤ)) →
      FreeM Q (Matrix I I (MinTropical (WithTop ℤ))))
    (A B C : Matrix I I (MinTropical (WithTop ℤ))) :
    (minPlusVerifyViaMinPlus mp A B C).cost oracle weight = (mp A B).cost oracle weight := by
  rw [minPlusVerifyViaMinPlus, FreeM.cost_bind, FreeM.cost_pure, add_zero]

/-! ### Section 2: `FreeM Q` step for Negative Triangle to `(min, +)` Verification -/

/-- Minimum finite integer entry of a matrix (capped above at `0`). -/
private def minFiniteEntry {n : ℕ} (M : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) : ℤ :=
  (Finset.univ : Finset (Fin n × Fin n)).fold min 0 fun p =>
    match untrop (M p.1 p.2) with
    | ⊤ => 0
    | (x : ℤ) => x

private lemma minFiniteEntry_le {n : ℕ} (M : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)))
    (i j : Fin n) {x : ℤ} (hx : untrop (M i j) = (x : WithTop ℤ)) :
    minFiniteEntry M ≤ x :=
  (Finset.fold_min_le _).2 (Or.inr ⟨(i, j), Finset.mem_univ _, by simp [hx]⟩)

/-- Auxiliary target matrix `D(A, B, C)` for the `FreeM Q` reduction after
[VassilevskaWilliamsWilliams2018]: maps finite `C i j = c` to `-c` and missing `C i j = ⊤` to
`K = minFiniteEntry A + minFiniteEntry B - 1 < (A * B) i j`. -/
private def negTriVerifyTarget {n : ℕ}
    (A B C : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)) :=
  let K : ℤ := minFiniteEntry A + minFiniteEntry B - 1
  Matrix.of fun i j =>
    match untrop (C i j) with
    | ⊤ => trop (K : WithTop ℤ)
    | (c : ℤ) => trop ((-c : ℤ) : WithTop ℤ)

private lemma negTriVerifyTarget_lt_mul_of_top {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) (i j : Fin n) :
    ((minFiniteEntry A + minFiniteEntry B - 1 : ℤ) : WithTop ℤ) < untrop ((A * B) i j) := by
  cases hab : untrop ((A * B) i j) with
  | top => exact WithTop.coe_lt_top _
  | coe z =>
    obtain ⟨k, -, hk⟩ := exists_sum_eq ⟨i, Finset.mem_univ i⟩ (fun k => A i k * B k j)
    rw [Matrix.mul_apply, hk, untrop_mul] at hab
    obtain ⟨a, b, ha, hb, rfl⟩ := WithTop.add_eq_coe.1 hab
    exact WithTop.coe_lt_coe.2 (by
      linarith [minFiniteEntry_le A i k ha.symm, minFiniteEntry_le B k j hb.symm])

private lemma add_negTriVerifyTarget_eq_iff {n : ℕ}
    (A B C : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    A * B + negTriVerifyTarget A B C = negTriVerifyTarget A B C ↔ ¬ HasNegTriangle A B C := by
  rw [hasNegTriangle_iff, ← Matrix.ext_iff]
  simp only [not_exists, not_lt, ← untrop_injective.eq_iff, Matrix.add_apply, untrop_add,
    min_eq_right_iff, negTriVerifyTarget, Matrix.of_apply]
  refine forall₂_congr fun i j => ?_
  cases untrop (C i j) with
  | top => simpa only [untrop_trop, add_top, le_top, iff_true] using
      (negTriVerifyTarget_lt_mul_of_top A B i j).le
  | coe c =>
    cases untrop ((A * B) i j) with
    | top => simp
    | coe z =>
      simp only [untrop_trop, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
      omega

private def twoEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
  (finCongr (two_mul n)).trans finSumFinEquiv.symm

/-- Intermediate `FreeM Q` subroutine-call step after [VassilevskaWilliamsWilliams2018] (not a
Word-RAM running-time reduction; pure matrix construction and threshold scans are uncharged,
tracked in `#3076`): decides `HasNegTriangle A B C` for arbitrary unbounded
`MinTropical (WithTop ℤ)` matrices using **1 call** to a `2n × 2n` `(min, +)` product verification
subroutine. -/
def negTriViaMinPlusVerify {n : ℕ}
    (verify : Matrix (Fin (2 * n)) (Fin (2 * n)) (MinTropical (WithTop ℤ)) →
      Matrix (Fin (2 * n)) (Fin (2 * n)) (MinTropical (WithTop ℤ)) →
      Matrix (Fin (2 * n)) (Fin (2 * n)) (MinTropical (WithTop ℤ)) → FreeM Q Bool)
    (A B C : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) : FreeM Q Bool := do
  let D := negTriVerifyTarget A B C
  let e := twoEquiv n
  let X := (Matrix.fromBlocks A 1 0 0).submatrix e e
  let Y := (Matrix.fromBlocks B 0 D 0).submatrix e e
  let Z := (Matrix.fromBlocks D 0 0 0).submatrix e e
  let ok ← verify X Y Z
  return !ok

/-- Correctness of the `FreeM Q` step `negTriViaMinPlusVerify` after
[VassilevskaWilliamsWilliams2018] (not a Word-RAM running-time theorem; `#3076`). -/
theorem eval_negTriViaMinPlusVerify {n : ℕ} (oracle : {ι : Type} → Q ι → ι)
    {verify : Matrix (Fin (2 * n)) (Fin (2 * n)) (MinTropical (WithTop ℤ)) →
      Matrix (Fin (2 * n)) (Fin (2 * n)) (MinTropical (WithTop ℤ)) →
      Matrix (Fin (2 * n)) (Fin (2 * n)) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    (hver : ∀ X Y Z, (verify X Y Z).eval oracle = true ↔ X * Y = Z)
    (A B C : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (negTriViaMinPlusVerify verify A B C).eval oracle = decide (HasNegTriangle A B C) := by
  rw [negTriViaMinPlusVerify, FreeM.eval_bind, FreeM.eval_pure, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq, hver,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, one_mul, mul_zero, zero_mul, add_zero]
  rw [← not_iff_not, not_not, ← add_negTriVerifyTarget_eq_iff]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hblk := congrArg (fun M => M.submatrix (twoEquiv n).symm (twoEquiv n).symm) h
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id,
    Matrix.fromBlocks_inj] at hblk
  exact hblk.1

/-- `FreeM Q` subroutine call-cost bound for `negTriViaMinPlusVerify` (intermediate step after
[VassilevskaWilliamsWilliams2018]; pure matrix setup uncharged, not Word-RAM time; `#3076`): at
most the cost of 1 call to `verify` on `2n × 2n` matrices. -/
theorem cost_negTriViaMinPlusVerify_le {n : ℕ} {T : Type} [AddMonoid T] [Preorder T]
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → T)
    {verify : Matrix (Fin (2 * n)) (Fin (2 * n)) (MinTropical (WithTop ℤ)) →
      Matrix (Fin (2 * n)) (Fin (2 * n)) (MinTropical (WithTop ℤ)) →
      Matrix (Fin (2 * n)) (Fin (2 * n)) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    {τ : T} (hτ : ∀ X Y Z, (verify X Y Z).cost oracle weight ≤ τ)
    (A B C : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (negTriViaMinPlusVerify verify A B C).cost oracle weight ≤ τ := by
  rw [negTriViaMinPlusVerify, FreeM.cost_bind, FreeM.cost_pure, add_zero]
  exact hτ _ _ _

/-! ### Section 3: `FreeM Q` steps for Symmetric Metricity -/

/-- Intermediate `FreeM Q` subroutine-call step for metricity from `(min, +)` product verification
(not a Word-RAM running-time reduction; pure symmetry and diagonal checks are uncharged, `#3076`):
1 call to `verify D D D` combined with symmetry and zero-diagonal checks. -/
def metricityViaMinPlusVerify {I : Type} [Fintype I]
    (verify : Matrix I I (MinTropical (WithTop ℤ)) → Matrix I I (MinTropical (WithTop ℤ)) →
      Matrix I I (MinTropical (WithTop ℤ)) → FreeM Q Bool)
    (D : Matrix I I (MinTropical (WithTop ℤ))) : FreeM Q Bool := do
  let ok ← verify D D D
  return ok && decide ((∀ i j, untrop (D i j) = untrop (D j i)) ∧ ∀ i, untrop (D i i) = 0)

theorem eval_metricityViaMinPlusVerify {I : Type} [Fintype I] (oracle : {ι : Type} → Q ι → ι)
    {verify : Matrix I I (MinTropical (WithTop ℤ)) → Matrix I I (MinTropical (WithTop ℤ)) →
      Matrix I I (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    (hver : ∀ X Y Z, (verify X Y Z).eval oracle = true ↔ X * Y = Z)
    (D : Matrix I I (MinTropical (WithTop ℤ))) :
    (metricityViaMinPlusVerify verify D).eval oracle = decide (IsPseudoEMetricMatrix D) := by
  rw [metricityViaMinPlusVerify, FreeM.eval_bind, FreeM.eval_pure, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hver, isPseudoEMetricMatrix_iff_mul_self]
  simp only [← untrop_one, untrop_injective.eq_iff]
  tauto

theorem cost_metricityViaMinPlusVerify {I : Type} [Fintype I] {T : Type} [AddMonoid T]
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → T)
    (verify : Matrix I I (MinTropical (WithTop ℤ)) → Matrix I I (MinTropical (WithTop ℤ)) →
      Matrix I I (MinTropical (WithTop ℤ)) → FreeM Q Bool)
    (D : Matrix I I (MinTropical (WithTop ℤ))) :
    (metricityViaMinPlusVerify verify D).cost oracle weight =
      (verify D D D).cost oracle weight := by
  rw [metricityViaMinPlusVerify, FreeM.cost_bind, FreeM.cost_pure, add_zero]

/-- Maximum absolute value of all finite entries of a matrix (`0` if all entries are `⊤`). -/
private def maxAbsFinite {n : ℕ} (M : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) : ℕ :=
  (Finset.univ : Finset (Fin n × Fin n)).sup fun p =>
    match untrop (M p.1 p.2) with
    | ⊤ => 0
    | (x : ℤ) => x.natAbs

private lemma finiteEntriesBounded_maxAbsFinite {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    FiniteEntriesBounded M (maxAbsFinite M) := by
  intro i j x hx
  have hle := Finset.le_sup (f := fun p : Fin n × Fin n =>
    match untrop (M p.1 p.2) with | ⊤ => 0 | (z : ℤ) => z.natAbs) (Finset.mem_univ (i, j))
  simp only [hx] at hle
  rw [← Int.natCast_natAbs]
  exact_mod_cast hle

/-- Symmetric `3n × 3n` metric shift matrix on `Fin 3 × Fin n` for the `FreeM Q` reduction after
[VassilevskaWilliamsWilliams2018], using positive scale `M' ≥ 1` so `M = 0` does not degenerate
and `C i j = ⊤` maps to `17 M' < 18 M' ≤ D(i, k) + D(k, j)`. -/
private def metricShiftVal {n : ℕ} (M' : ℤ)
    (A B C : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)))
    (u v : Fin 3 × Fin n) : ℤ :=
  if u = v then 0
  else if u.1 = v.1 then 10 * M'
  else if u.1 = 0 ∧ v.1 = 1 then
    match untrop (A u.2 v.2) with | ⊤ => 13 * M' | (a : ℤ) => 10 * M' + a
  else if u.1 = 1 ∧ v.1 = 0 then
    match untrop (A v.2 u.2) with | ⊤ => 13 * M' | (a : ℤ) => 10 * M' + a
  else if u.1 = 1 ∧ v.1 = 2 then
    match untrop (B u.2 v.2) with | ⊤ => 13 * M' | (b : ℤ) => 10 * M' + b
  else if u.1 = 2 ∧ v.1 = 1 then
    match untrop (B v.2 u.2) with | ⊤ => 13 * M' | (b : ℤ) => 10 * M' + b
  else if u.1 = 0 ∧ v.1 = 2 then
    match untrop (C u.2 v.2) with | ⊤ => 17 * M' | (c : ℤ) => 20 * M' - c
  else
    match untrop (C v.2 u.2) with | ⊤ => 17 * M' | (c : ℤ) => 20 * M' - c

private def metricShiftMatrix {n : ℕ} (M' : ℤ)
    (A B C : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    Matrix (Fin (3 * n)) (Fin (3 * n)) (MinTropical (WithTop ℤ)) :=
  Matrix.of fun p q =>
    trop ((metricShiftVal M' A B C (finProdFinEquiv.symm p) (finProdFinEquiv.symm q) : ℤ) :
      WithTop ℤ)

private lemma metricShiftVal_symm {n : ℕ} (M' : ℤ)
    (A B C : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) (u v : Fin 3 × Fin n) :
    metricShiftVal M' A B C u v = metricShiftVal M' A B C v u := by
  unfold metricShiftVal
  by_cases huv : u = v
  · simp [huv]
  · rw [ite_eq_right huv, ite_eq_right (Ne.symm huv)]
    rcases u with ⟨pu, xu⟩
    rcases v with ⟨pv, xv⟩
    fin_cases pu <;> fin_cases pv <;> rfl

private lemma metricShiftVal_bounds {n : ℕ} {M : ℕ} {M' : ℤ} (hM1 : 1 ≤ M')
    (hMM' : (M : ℤ) ≤ M') {A B C : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))}
    (hA : FiniteEntriesBounded A M) (hB : FiniteEntriesBounded B M) (hC : FiniteEntriesBounded C M)
    (u v : Fin 3 × Fin n) (huv : u ≠ v) :
    9 * M' ≤ metricShiftVal M' A B C u v ∧
    metricShiftVal M' A B C u v ≤ 21 * M' ∧
    (¬ ((u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0)) →
      metricShiftVal M' A B C u v ≤ 13 * M') ∧
    (((u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0)) →
      17 * M' ≤ metricShiftVal M' A B C u v) := by
  unfold metricShiftVal
  rw [ite_eq_right huv]
  rcases u with ⟨pu, xu⟩
  rcases v with ⟨pv, xv⟩
  fin_cases pu <;> fin_cases pv <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, and_self,
      and_false, ↓reduceIte, or_self, or_true, or_false, not_true_eq_false,
      not_false_eq_true, IsEmpty.forall_iff, forall_const, true_and, and_true]
  all_goals try split
  all_goals try first
    | (have := abs_le.1 (hA _ _ _ ‹_›))
    | (have := abs_le.1 (hB _ _ _ ‹_›))
    | (have := abs_le.1 (hC _ _ _ ‹_›))
  all_goals omega

private lemma isPseudoEMetricMatrix_metricShiftMatrix_iff {n : ℕ} {M : ℕ} {M' : ℤ}
    (hM1 : 1 ≤ M') (hMM' : (M : ℤ) ≤ M')
    {A B C : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))}
    (hA : FiniteEntriesBounded A M) (hB : FiniteEntriesBounded B M)
    (hC : FiniteEntriesBounded C M) :
    IsPseudoEMetricMatrix (metricShiftMatrix M' A B C) ↔ ¬ HasNegTriangle A B C := by
  refine ⟨fun ⟨_, _, htri⟩ ⟨i, j, k, hneg⟩ => ?_, fun hno => ⟨fun _ _ => by
      simp only [metricShiftMatrix, Matrix.of_apply, metricShiftVal_symm], fun _ => by
      simp only [metricShiftMatrix, Matrix.of_apply, metricShiftVal, ↓reduceIte]
      rfl, fun p q r => ?_⟩⟩
  · have h := htri (finProdFinEquiv (0, i)) (finProdFinEquiv (2, j)) (finProdFinEquiv (1, k))
    simp only [metricShiftMatrix, Matrix.of_apply, Equiv.symm_apply_apply, untrop_trop,
      ← WithTop.coe_add, WithTop.coe_le_coe, metricShiftVal, IsNegTriangle, Fin.isValue,
      Fin.reduceEq, Prod.mk.injEq, and_self, and_false, false_and, ↓reduceIte] at h hneg
    cases ha : untrop (A i k) <;> cases hb : untrop (B k j) <;> cases hc : untrop (C i j) <;>
      simp_all only [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe, top_add, add_top,
        not_top_lt]
    omega
  · simp only [metricShiftMatrix, Matrix.of_apply, untrop_trop, ← WithTop.coe_add,
      WithTop.coe_le_coe]
    generalize finProdFinEquiv.symm p = u
    generalize finProdFinEquiv.symm q = v
    generalize finProdFinEquiv.symm r = w
    by_cases huw : u = w
    · subst huw
      simp [metricShiftVal]
    by_cases hwv : w = v
    · subst hwv
      simp [metricShiftVal]
    obtain ⟨huw_lo, -, -, huw_02⟩ := metricShiftVal_bounds hM1 hMM' hA hB hC u w huw
    obtain ⟨hwv_lo, -, -, hwv_02⟩ := metricShiftVal_bounds hM1 hMM' hA hB hC w v hwv
    by_cases huv : u = v
    · subst huv
      conv_lhs => simp only [metricShiftVal, ↓reduceIte]
      omega
    obtain ⟨-, huv_hi, huv_non02, -⟩ := metricShiftVal_bounds hM1 hMM' hA hB hC u v huv
    by_cases h02 : (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0)
    · by_cases hw1 : w.1 = 1
      · have h021 (i j k : Fin n) :
            metricShiftVal M' A B C (0, i) (2, j) ≤
              metricShiftVal M' A B C (0, i) (1, k) + metricShiftVal M' A B C (1, k) (2, j) := by
          have hnot : ¬ IsNegTriangle A B C i j k := fun h => hno ⟨i, j, k, h⟩
          simp only [metricShiftVal, IsNegTriangle, Fin.isValue, Fin.reduceEq, Prod.mk.injEq,
            and_self, and_false, false_and, ↓reduceIte] at hnot ⊢
          cases hc : untrop (C i j) <;> cases ha : untrop (A i k) <;> cases hb : untrop (B k j) <;>
            dsimp only
          all_goals try have := abs_le.1 (hC i j _ hc)
          all_goals try have := abs_le.1 (hA i k _ ha)
          all_goals try have := abs_le.1 (hB k j _ hb)
          all_goals simp only [ha, hb, hc, ← WithTop.coe_add, ← WithTop.coe_zero,
            WithTop.coe_lt_coe] at hnot
          all_goals omega
        rcases u, v, w with ⟨⟨pu, iu⟩, ⟨pv, iv⟩, ⟨pw, kw⟩⟩
        dsimp only at h02 hw1
        subst hw1
        rcases h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h021 iu iv kw
        · rw [metricShiftVal_symm M' A B C (2, iu) (0, iv),
            metricShiftVal_symm M' A B C (2, iu) (1, kw),
            metricShiftVal_symm M' A B C (1, kw) (0, iv), add_comm]
          exact h021 iv iu kw
      · rcases (show ((u.1 = 0 ∧ w.1 = 2) ∨ (u.1 = 2 ∧ w.1 = 0)) ∨
            ((w.1 = 0 ∧ v.1 = 2) ∨ (w.1 = 2 ∧ v.1 = 0)) by omega) with h | h
        · linarith [huw_02 h]
        · linarith [hwv_02 h]
    · linarith [huv_non02 h02]

/-- Intermediate `FreeM Q` subroutine-call step after [VassilevskaWilliamsWilliams2018] (not a
Word-RAM running-time reduction; pure weight shifts and scans are uncharged, tracked in `#3076`):
decides `HasNegTriangle A B C` for arbitrary unbounded `MinTropical (WithTop ℤ)` matrices using
**1 call** to a `3n × 3n` metricity subroutine. -/
def negTriViaMetricity {n : ℕ}
    (metricity : Matrix (Fin (3 * n)) (Fin (3 * n)) (MinTropical (WithTop ℤ)) → FreeM Q Bool)
    (A B C : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) : FreeM Q Bool := do
  let M : ℕ := max (maxAbsFinite A) (max (maxAbsFinite B) (maxAbsFinite C))
  let M' : ℤ := max (M : ℤ) 1
  let ok ← metricity (metricShiftMatrix M' A B C)
  return !ok

/-- Correctness of the `FreeM Q` step `negTriViaMetricity` after
[VassilevskaWilliamsWilliams2018] (not a Word-RAM running-time theorem; `#3076`). -/
theorem eval_negTriViaMetricity {n : ℕ} (oracle : {ι : Type} → Q ι → ι)
    {metricity : Matrix (Fin (3 * n)) (Fin (3 * n)) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    (hmet : ∀ D, (metricity D).eval oracle = true ↔ IsPseudoEMetricMatrix D)
    (A B C : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (negTriViaMetricity metricity A B C).eval oracle = decide (HasNegTriangle A B C) := by
  rw [negTriViaMetricity, FreeM.eval_bind, FreeM.eval_pure, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq, hmet]
  rw [← not_iff_not, not_not]
  exact isPseudoEMetricMatrix_metricShiftMatrix_iff (le_max_right _ _) (le_max_left _ _)
    ((finiteEntriesBounded_maxAbsFinite A).mono (le_max_left _ _))
    ((finiteEntriesBounded_maxAbsFinite B).mono ((le_max_left _ _).trans (le_max_right _ _)))
    ((finiteEntriesBounded_maxAbsFinite C).mono ((le_max_right _ _).trans (le_max_right _ _)))

/-- `FreeM Q` subroutine call-cost bound for `negTriViaMetricity` (intermediate step after
[VassilevskaWilliamsWilliams2018]; pure weight shifts uncharged, not Word-RAM time; `#3076`): at
most 1 call to `metricity` on a `3n × 3n` matrix. -/
theorem cost_negTriViaMetricity_le {n : ℕ} {T : Type} [AddMonoid T] [Preorder T]
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → T)
    {metricity : Matrix (Fin (3 * n)) (Fin (3 * n)) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    {τ : T} (hτ : ∀ D, (metricity D).cost oracle weight ≤ τ)
    (A B C : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (negTriViaMetricity metricity A B C).cost oracle weight ≤ τ := by
  rw [negTriViaMetricity, FreeM.cost_bind, FreeM.cost_pure, add_zero]
  exact hτ _

/-! ### Section 4: Log-free Kleene block-APSP reduction (`APSP ≤_3 MinPlus`) -/

section KleeneAPSP

variable {R : Type} [LinearOrderedAddCommMonoidWithTop R]

private lemma walkWeight_fromBlocks_inl {V₁ V₂ : Type*}
    (A : Matrix V₁ V₁ (MinTropical R)) (B : Matrix V₁ V₂ (MinTropical R))
    (C : Matrix V₂ V₁ (MinTropical R)) (D : Matrix V₂ V₂ (MinTropical R)) :
    ∀ (u : V₁) (l : List V₁),
      walkWeight (Matrix.fromBlocks A B C D) (.inl u) (l.map Sum.inl) = walkWeight A u l
  | _, [] => rfl
  | u, v :: l => by
    simp only [List.map_cons, walkWeight_cons, Matrix.fromBlocks_apply₁₁,
      walkWeight_fromBlocks_inl A B C D v l]

private lemma isShortestDistances_diag_eq_one {V : Type*}
    {W D : Matrix V V (MinTropical R)} (hW : NoNegCycle W) (hD : IsShortestDistances W D)
    (i : V) : D i i = 1 :=
  le_antisymm ((hD i i).1 ⟨[], rfl, rfl⟩)
    ((hD i i).2 fun _ ⟨l, hl, hwl⟩ => hwl ▸ hW i l hl)

private lemma isShortestDistances_le_walkWeight {V : Type*}
    {W D : Matrix V V (MinTropical R)} (hD : IsShortestDistances W D) (i : V) (l : List V) :
    D i (l.getLastD i) ≤ walkWeight W i l :=
  (hD i (l.getLastD i)).1 ⟨l, rfl, rfl⟩

private lemma isShortestDistances_exists_walk {V : Type*} [Finite V]
    {W D : Matrix V V (MinTropical R)} (hW : NoNegCycle W) (hD : IsShortestDistances W D)
    (i j : V) :
    D i j = 0 ∨ ∃ l : List V, l.getLastD i = j ∧ walkWeight W i l = D i j := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [hD.unique (isShortestDistances_one_add_pow hW le_rfl)]
  exact (exists_walk_of_one_add_pow W (Fintype.card V - 1) i j).imp_right fun ⟨l, _, h⟩ => ⟨l, h⟩

private lemma isShortestDistances_mul_self_eq {V : Type*} [Fintype V]
    {W D : Matrix V V (MinTropical R)} (hW : NoNegCycle W) (hD : IsShortestDistances W D) :
    D * D = D := by
  refine Matrix.ext fun i k => le_antisymm ?_ ?_
  · simpa [Matrix.mul_apply, isShortestDistances_diag_eq_one hW hD i] using
      sum_le_of_mem (fun j => D i j * D j k) (Finset.mem_univ i)
  · obtain ⟨j, -, hj⟩ := exists_sum_eq ⟨i, Finset.mem_univ i⟩ (fun j => D i j * D j k)
    rw [Matrix.mul_apply, hj]
    rcases isShortestDistances_exists_walk hW hD i j with h0 | ⟨l₁, hl₁, hw₁⟩
    · simp [h0, le_zero]
    rcases isShortestDistances_exists_walk hW hD j k with h0 | ⟨l₂, hl₂, hw₂⟩
    · simp [h0, le_zero]
    rw [← hw₁, ← hw₂, ← hl₁, ← walkWeight_append]
    exact (hD i k).1 ⟨l₁ ++ l₂, by rw [List.getLastD_append, hl₁, hl₂], rfl⟩

private lemma mul_apply_le {α β γ : Type*} [Fintype β]
    (A : Matrix α β (MinTropical R)) (B : Matrix β γ (MinTropical R))
    (i : α) (j : β) (k : γ) :
    (A * B) i k ≤ A i j * B j k :=
  (Matrix.mul_apply (M := A) (N := B) (i := i) (k := k)).symm ▸
    sum_le_of_mem (fun x => A i x * B x k) (Finset.mem_univ j)

private lemma exists_map_inl {V₁ V₂ : Type*} :
    ∀ l : List (V₁ ⊕ V₂), (∀ w ∈ l, ∃ a : V₁, w = .inl a) → ∃ l₁ : List V₁, l = l₁.map Sum.inl
  | [], _ => ⟨[], rfl⟩
  | hd :: tl, hl => by
    obtain ⟨a, rfl⟩ := hl hd List.mem_cons_self
    obtain ⟨l₁, rfl⟩ := exists_map_inl tl fun w hw => hl w (List.mem_cons_of_mem _ hw)
    exact ⟨a :: l₁, rfl⟩

private lemma exists_walk_mul_edge_mul {V α β γ δ : Type*}
    [Fintype β] [Fintype γ] [Nonempty β] [Nonempty γ]
    {W : Matrix V V (MinTropical R)}
    {ι₁ : α → V} {ι₂ : β → V} {ι₃ : γ → V} {ι₄ : δ → V}
    {P : Matrix α β (MinTropical R)} {E : Matrix β γ (MinTropical R)}
    {S : Matrix γ δ (MinTropical R)}
    (hE : ∀ b g, W (ι₂ b) (ι₃ g) = E b g)
    (hP : ∀ a b, P a b = 0 ∨
      ∃ l : List V, l.getLastD (ι₁ a) = ι₂ b ∧ walkWeight W (ι₁ a) l = P a b)
    (hS : ∀ g d, S g d = 0 ∨
      ∃ l : List V, l.getLastD (ι₃ g) = ι₄ d ∧ walkWeight W (ι₃ g) l = S g d)
    (a : α) (d : δ) :
    (P * E * S) a d = 0 ∨
      ∃ l : List V, l.getLastD (ι₁ a) = ι₄ d ∧ walkWeight W (ι₁ a) l = (P * E * S) a d := by
  obtain ⟨g, -, hg⟩ := exists_sum_eq (Finset.univ_nonempty (α := γ)) (fun g => (P * E) a g * S g d)
  obtain ⟨b, -, hb⟩ := exists_sum_eq (Finset.univ_nonempty (α := β)) (fun b => P a b * E b g)
  rw [Matrix.mul_apply, hg, Matrix.mul_apply, hb]
  rcases hP a b with h0 | ⟨l₁, hl₁, hw₁⟩
  · simp [h0]
  rcases hS g d with h0 | ⟨l₂, hl₂, hw₂⟩
  · simp [h0]
  exact Or.inr ⟨l₁ ++ ι₃ g :: l₂, by rw [List.getLastD_append, hl₁, List.getLastD_cons, hl₂],
    by rw [walkWeight_append, hl₁, hw₁, walkWeight_cons, hw₂, hE, mul_assoc]⟩

private lemma kleene_schur_lift {V₁ V₂ : Type*} [Fintype V₁]
    {A : Matrix V₁ V₁ (MinTropical R)} {B : Matrix V₁ V₂ (MinTropical R)}
    {C : Matrix V₂ V₁ (MinTropical R)} {D : Matrix V₂ V₂ (MinTropical R)}
    {As : Matrix V₁ V₁ (MinTropical R)} (hNoA : NoNegCycle A) (hAs : IsShortestDistances A As)
    (x : V₂) (l : List V₂) :
    walkWeight (D + C * As * B) x l = 0 ∨
      ∃ lW : List (V₁ ⊕ V₂), lW.getLastD (.inr x) = .inr (l.getLastD x) ∧
        walkWeight (Matrix.fromBlocks A B C D) (.inr x) lW = walkWeight (D + C * As * B) x l := by
  have hD'_walk (u v : V₂) :
      (D + C * As * B) u v = 0 ∨ ∃ l' : List (V₁ ⊕ V₂),
        l'.getLastD (.inr u) = .inr v ∧
          walkWeight (Matrix.fromBlocks A B C D) (.inr u) l' = (D + C * As * B) u v := by
    rcases add_eq_or (D u v) ((C * As * B) u v) with hD | hCAB
    · exact Or.inr ⟨[.inr v], rfl, by simp [hD]⟩
    · rw [Matrix.add_apply, hCAB]
      rcases isEmpty_or_nonempty V₁ with hE | hNE
      · simp [Matrix.mul_apply]
      obtain ⟨j, -, hj⟩ := exists_sum_eq (Finset.univ_nonempty_iff.2 hNE)
        (fun j => (C * As) u j * B j v)
      obtain ⟨i, -, hi⟩ := exists_sum_eq (Finset.univ_nonempty_iff.2 hNE)
        (fun i => C u i * As i j)
      rw [Matrix.mul_apply, hj, Matrix.mul_apply, hi]
      rcases isShortestDistances_exists_walk hNoA hAs i j with h0 | ⟨l₁, hl₁, hw₁⟩
      · simp [h0]
      exact Or.inr ⟨.inl i :: (l₁.map Sum.inl ++ [.inr v]),
        by simp only [List.getLastD_cons, List.getLastD_append, List.getLastD_nil], by
          rw [walkWeight_cons, walkWeight_append, List.getLastD_map, hl₁]
          simp only [Matrix.fromBlocks_apply₂₁, walkWeight_fromBlocks_inl, hw₁, walkWeight_cons,
            Matrix.fromBlocks_apply₁₂, walkWeight_nil, mul_one, mul_assoc]⟩
  induction l generalizing x with
  | nil => exact Or.inr ⟨[], rfl, rfl⟩
  | cons y rest ih =>
    rw [walkWeight_cons, List.getLastD_cons]
    rcases hD'_walk x y with h0 | ⟨l₁, hl₁, hw₁⟩
    · simp [h0]
    rcases ih y with h0 | ⟨l₂, hl₂, hw₂⟩
    · simp [h0]
    exact Or.inr ⟨l₁ ++ l₂, by rw [List.getLastD_append, hl₁, hl₂],
      by rw [walkWeight_append, hl₁, hw₁, hw₂]⟩

private lemma kleene_blocks_via_V2 {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {B : Matrix V₁ V₂ (MinTropical R)} {C : Matrix V₂ V₁ (MinTropical R)}
    {As : Matrix V₁ V₁ (MinTropical R)} {Ds : Matrix V₂ V₂ (MinTropical R)}
    (hDs_mul : Ds * Ds = Ds) (p q : V₁ ⊕ V₂) (z : V₂) :
    let M := Matrix.fromBlocks (As + As * B * Ds * C * As) (As * B * Ds) (Ds * C * As) Ds
    M p q ≤ M p (.inr z) * M (.inr z) q := by
  rcases p with u | x <;> rcases q with v | y <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply]
  · refine (add_le_right _ _).trans ?_
    have hmul : (As * B * Ds) * (Ds * C * As) = As * B * Ds * C * As := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (As * B) Ds Ds, hDs_mul]
    exact hmul ▸ mul_apply_le (As * B * Ds) (Ds * C * As) u z v
  · simpa only [Matrix.mul_assoc, hDs_mul] using mul_apply_le (As * B * Ds) Ds u z y
  · simpa only [← Matrix.mul_assoc, hDs_mul] using mul_apply_le Ds (Ds * C * As) x z v
  · simpa only [hDs_mul] using mul_apply_le Ds Ds x z y

private lemma kleene_blocks_le_walk_no_V2 {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {A : Matrix V₁ V₁ (MinTropical R)} {B : Matrix V₁ V₂ (MinTropical R)}
    {C : Matrix V₂ V₁ (MinTropical R)} {D : Matrix V₂ V₂ (MinTropical R)}
    {As : Matrix V₁ V₁ (MinTropical R)} {Ds : Matrix V₂ V₂ (MinTropical R)}
    (hAs : IsShortestDistances A As) (hDs : IsShortestDistances (D + C * As * B) Ds)
    (hAs_diag : ∀ u : V₁, As u u = 1) (hDs_diag : ∀ z : V₂, Ds z z = 1)
    (p q : V₁ ⊕ V₂) (l₁ : List V₁) :
    (Matrix.fromBlocks (As + As * B * Ds * C * As) (As * B * Ds) (Ds * C * As) Ds) p q ≤
      walkWeight (Matrix.fromBlocks A B C D) p (l₁.map Sum.inl ++ [q]) := by
  rcases p with u | x <;> rcases q with v | y
  · rw [show l₁.map (Sum.inl (β := V₂)) ++ [.inl v] = (l₁ ++ [v]).map Sum.inl by simp,
      walkWeight_fromBlocks_inl]
    exact (add_le_left _ _).trans
      (by simpa using isShortestDistances_le_walkWeight hAs u (l₁ ++ [v]))
  · rw [walkWeight_append, List.getLastD_map, walkWeight_fromBlocks_inl, walkWeight_cons,
      walkWeight_nil, mul_one]
    calc (As * B * Ds) u y ≤ (As * B) u y * Ds y y := mul_apply_le _ _ u y y
      _ ≤ As u (l₁.getLastD u) * B (l₁.getLastD u) y := by
        simpa [hDs_diag y] using mul_apply_le As B u (l₁.getLastD u) y
      _ ≤ _ := mul_le_mul' (isShortestDistances_le_walkWeight hAs u l₁) le_rfl
  · rcases l₁ with _ | ⟨u₀, l₁'⟩
    · simpa [hAs_diag v, hDs_diag x] using
        (mul_apply_le (Ds * C) As x v v).trans (mul_le_mul' (mul_apply_le Ds C x x v) le_rfl)
    · rw [show (u₀ :: l₁').map (Sum.inl (β := V₂)) ++ [.inl v] =
          .inl u₀ :: (l₁' ++ [v]).map Sum.inl by simp, walkWeight_cons, walkWeight_fromBlocks_inl]
      calc (Ds * C * As) x v ≤ (Ds * C) x u₀ * As u₀ v := mul_apply_le _ _ x u₀ v
        _ ≤ (Ds x x * C x u₀) * As u₀ v := mul_le_mul' (mul_apply_le _ _ x x u₀) le_rfl
        _ ≤ C x u₀ * walkWeight A u₀ (l₁' ++ [v]) := by
            simpa [hDs_diag x] using mul_le_mul' le_rfl
              (by simpa using isShortestDistances_le_walkWeight hAs u₀ (l₁' ++ [v]))
  · have hds : Ds x y ≤ (D + C * As * B) x y := by
      simpa using isShortestDistances_le_walkWeight hDs x [y]
    rcases l₁ with _ | ⟨u₀, l₁'⟩
    · simpa using hds.trans (add_le_left _ _)
    · simp only [List.map_cons, List.cons_append, walkWeight_cons, walkWeight_append,
        List.getLastD_map, walkWeight_nil, mul_one, Matrix.fromBlocks_apply₂₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂, walkWeight_fromBlocks_inl]
      refine (hds.trans (add_le_right _ _)).trans ?_
      calc (C * As * B) x y ≤ (C * As) x (l₁'.getLastD u₀) * B (l₁'.getLastD u₀) y :=
            mul_apply_le _ _ x _ y
        _ ≤ (C x u₀ * As u₀ (l₁'.getLastD u₀)) * B (l₁'.getLastD u₀) y :=
            mul_le_mul' (mul_apply_le _ _ x u₀ _) le_rfl
        _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul' le_rfl
              (mul_le_mul' (isShortestDistances_le_walkWeight hAs u₀ l₁') le_rfl)

/-- **Kleene block-Schur shortest-distances theorem**: for any block matrix
`W = fromBlocks A B C D` without negative cycles, if `A*` is the shortest-distance matrix of `A`
and `D*` is the shortest-distance matrix of the Schur complement `D' = D + C * A* * B`, then
`fromBlocks (A* + A* * B * D* * C * A*) (A* * B * D*) (D* * C * A*) D*` is the shortest-distance
matrix of `W` [CLRS2009], [VassilevskaWilliamsWilliams2018]. -/
private theorem isShortestDistances_kleene_blocks {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {A : Matrix V₁ V₁ (MinTropical R)} {B : Matrix V₁ V₂ (MinTropical R)}
    {C : Matrix V₂ V₁ (MinTropical R)} {D : Matrix V₂ V₂ (MinTropical R)}
    (hW : NoNegCycle (Matrix.fromBlocks A B C D)) :
    NoNegCycle A ∧
    ∀ {As : Matrix V₁ V₁ (MinTropical R)}, IsShortestDistances A As →
      NoNegCycle (D + C * As * B) ∧
      ∀ {Ds : Matrix V₂ V₂ (MinTropical R)}, IsShortestDistances (D + C * As * B) Ds →
        IsShortestDistances (Matrix.fromBlocks A B C D)
          (Matrix.fromBlocks (As + As * B * Ds * C * As) (As * B * Ds) (Ds * C * As) Ds) := by
  let W := Matrix.fromBlocks A B C D
  have hNoA : NoNegCycle A := fun u l hl => by
    simpa [walkWeight_fromBlocks_inl] using
      hW (.inl u) (l.map Sum.inl) (by rw [List.getLastD_map, hl])
  refine ⟨hNoA, fun {As} hAs => ?_⟩
  have hNoD' : NoNegCycle (D + C * As * B) := fun x l hl =>
    (kleene_schur_lift (B := B) (C := C) (D := D) hNoA hAs x l).elim (fun h0 => h0 ▸ le_zero 1)
      fun ⟨lW, hlW, hwW⟩ => hwW ▸ hW (.inr x) lW (hlW.trans (congrArg Sum.inr hl))
  refine ⟨hNoD', fun {Ds} hDs => ?_⟩
  let M := Matrix.fromBlocks (As + As * B * Ds * C * As) (As * B * Ds) (Ds * C * As) Ds
  have hDs_walk (x y : V₂) : Ds x y = 0 ∨ ∃ lW : List (V₁ ⊕ V₂),
      lW.getLastD (.inr x) = .inr y ∧ walkWeight W (.inr x) lW = Ds x y :=
    (isShortestDistances_exists_walk hNoD' hDs x y).elim Or.inl
      fun ⟨l, hl, hw⟩ => (kleene_schur_lift (B := B) (C := C) (D := D) hNoA hAs x l).elim
        (fun h0 => Or.inl (hw.symm.trans h0)) fun ⟨lW, hlW, hwW⟩ =>
          Or.inr ⟨lW, hlW.trans (congrArg Sum.inr hl), hwW.trans hw⟩
  have hAs_walk (u v : V₁) : As u v = 0 ∨ ∃ lW : List (V₁ ⊕ V₂),
      lW.getLastD (.inl u) = .inl v ∧ walkWeight W (.inl u) lW = As u v :=
    (isShortestDistances_exists_walk hNoA hAs u v).elim Or.inl
      fun ⟨l, hl, hw⟩ => Or.inr ⟨l.map Sum.inl, by rw [List.getLastD_map, hl],
        (walkWeight_fromBlocks_inl A B C D u l).trans hw⟩
  have hABDs_walk (u : V₁) (y : V₂) :=
    haveI : Nonempty V₁ := ⟨u⟩
    haveI : Nonempty V₂ := ⟨y⟩
    exists_walk_mul_edge_mul (fun _ _ => rfl) hAs_walk hDs_walk u y
  have hsound (p q : V₁ ⊕ V₂) :
      M p q = 0 ∨ ∃ lW : List (V₁ ⊕ V₂), lW.getLastD p = q ∧ walkWeight W p lW = M p q := by
    rcases p with u | x <;> rcases q with v | y
    · rcases add_eq_or (As u v) ((As * B * Ds * C * As) u v) with h | h <;>
        simp only [M, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, h]
      · exact hAs_walk u v
      · rcases isEmpty_or_nonempty V₂ with hE₂ | hNE₂
        · simp [Matrix.mul_assoc, Matrix.mul_apply]
        · have : Nonempty V₁ := ⟨u⟩
          exact exists_walk_mul_edge_mul (fun _ _ => rfl) hABDs_walk hAs_walk u v
    · exact hABDs_walk u y
    · have : Nonempty V₁ := ⟨v⟩
      have : Nonempty V₂ := ⟨x⟩
      exact exists_walk_mul_edge_mul (fun _ _ => rfl) hDs_walk hAs_walk x v
    · exact hDs_walk x y
  have hDs_mul := isShortestDistances_mul_self_eq hNoD' hDs
  have hDs_diag := isShortestDistances_diag_eq_one hNoD' hDs
  have hAs_diag := isShortestDistances_diag_eq_one hNoA hAs
  refine isShortestDistances_of_sound_complete hW hsound fun p l hnd => ?_
  clear hnd
  induction hn : l.length using Nat.strong_induction_on generalizing p l with
  | _ len ih =>
    rcases l with _ | ⟨hd, tl⟩
    · rcases p with u | x
      · exact (add_le_left _ _).trans (hAs_diag u).le
      · exact (hDs_diag x).le
    · by_cases hdrop : ∀ w ∈ (hd :: tl).dropLast, ∃ a : V₁, w = .inl a
      · obtain ⟨l₁, hl₁⟩ := exists_map_inl _ hdrop
        set q := (hd :: tl).getLast (List.cons_ne_nil _ _)
        have hfull : hd :: tl = l₁.map Sum.inl ++ [q] :=
          hl₁ ▸ (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm
        rw [hfull]
        simpa using kleene_blocks_le_walk_no_V2 hAs hDs hAs_diag hDs_diag p q l₁
      · push Not at hdrop
        obtain ⟨_ | z, hw, hne⟩ := hdrop
        · exact absurd rfl (hne _)
        obtain ⟨l₁, l₂, hdl⟩ := List.append_of_mem hw
        set lL := l₁ ++ [.inr z]
        set lR := l₂ ++ [(hd :: tl).getLast (List.cons_ne_nil _ _)]
        have hcat : hd :: tl = lL ++ lR := by
          have h := (List.dropLast_append_getLast (List.cons_ne_nil hd tl)).symm
          rw [hdl] at h
          simpa [lL, lR, List.append_assoc] using h
        have hlen : len = lL.length + lR.length := by simpa [hcat] using hn.symm
        have h1 := ih lL.length (by simp [lR] at hlen ⊢; omega) p lL rfl
        have h2 := ih lR.length (by simp [lL] at hlen ⊢; omega) (.inr z) lR rfl
        simp only [lL, List.getLastD_append, List.getLastD_cons, List.getLastD_nil] at h1
        rw [hcat, List.getLastD_append, walkWeight_append]
        simpa [lL] using (kleene_blocks_via_V2 hDs_mul p _ z).trans (mul_le_mul' h1 h2)

/-- Kleene's recursive block-APSP algorithm on `2 ^ k × 2 ^ k` matrices, using `2` recursive calls,
`6` `(min, +)` matrix products (`mp`), and `2` entrywise tropical matrix additions (`addMat`) of
size `2 ^ (k - 1)` at each level. -/
@[expose] def apspBlockRec
    (mp : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical R) →
      Matrix (Fin m) (Fin m) (MinTropical R) → FreeM Q (Matrix (Fin m) (Fin m) (MinTropical R)))
    (addMat : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical R) →
      Matrix (Fin m) (Fin m) (MinTropical R) → FreeM Q (Matrix (Fin m) (Fin m) (MinTropical R))) :
    (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical R) →
      FreeM Q (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical R))
  | 0, _ => pure 1
  | k + 1, W => do
    let m := 2 ^ k
    let e : Fin (2 ^ (k + 1)) ≃ Fin m ⊕ Fin m :=
      (finCongr (by rw [pow_succ, mul_two])).trans finSumFinEquiv.symm
    let Wb := W.submatrix e.symm e.symm
    let A : Matrix (Fin m) (Fin m) (MinTropical R) := Matrix.of fun i j => Wb (.inl i) (.inl j)
    let B : Matrix (Fin m) (Fin m) (MinTropical R) := Matrix.of fun i j => Wb (.inl i) (.inr j)
    let C : Matrix (Fin m) (Fin m) (MinTropical R) := Matrix.of fun i j => Wb (.inr i) (.inl j)
    let D : Matrix (Fin m) (Fin m) (MinTropical R) := Matrix.of fun i j => Wb (.inr i) (.inr j)
    let As ← apspBlockRec mp addMat k A
    let B' ← mp m As B
    let C' ← mp m C As
    let CAB ← mp m C' B
    let D' ← addMat m D CAB
    let Ds ← apspBlockRec mp addMat k D'
    let Bs ← mp m B' Ds
    let Cs ← mp m Ds C'
    let ABA ← mp m Bs C'
    let As' ← addMat m As ABA
    return (Matrix.fromBlocks As' Bs Cs Ds).submatrix e e

private theorem isShortestDistances_apspBlockRec (oracle : {ι : Type} → Q ι → ι)
    {mp : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical R) →
      Matrix (Fin m) (Fin m) (MinTropical R) → FreeM Q (Matrix (Fin m) (Fin m) (MinTropical R))}
    {addMat : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical R) →
      Matrix (Fin m) (Fin m) (MinTropical R) → FreeM Q (Matrix (Fin m) (Fin m) (MinTropical R))}
    (hmp : ∀ m A B, (mp m A B).eval oracle = A * B)
    (hadd : ∀ m A B, (addMat m A B).eval oracle = A + B) :
    ∀ (k : ℕ) {W : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical R)},
      NoNegCycle W → IsShortestDistances W ((apspBlockRec mp addMat k W).eval oracle)
  | 0, W, hW => by
    simpa [apspBlockRec] using
      isShortestDistances_one_add_pow hW (le_refl (Fintype.card (Fin 1) - 1))
  | k + 1, W, hW => by
    dsimp only [apspBlockRec]
    set e : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k) ⊕ Fin (2 ^ k) :=
      (finCongr (by rw [pow_succ, mul_two])).trans finSumFinEquiv.symm
    set Wb := W.submatrix e.symm e.symm
    have hWb : Wb = Matrix.fromBlocks (Matrix.of fun i j => Wb (.inl i) (.inl j))
        (Matrix.of fun i j => Wb (.inl i) (.inr j)) (Matrix.of fun i j => Wb (.inr i) (.inl j))
        (Matrix.of fun i j => Wb (.inr i) (.inr j)) := by
      ext (i | i) (j | j) <;> rfl
    have hNoWb : NoNegCycle (Matrix.fromBlocks (Matrix.of fun i j => Wb (.inl i) (.inl j))
        (Matrix.of fun i j => Wb (.inl i) (.inr j)) (Matrix.of fun i j => Wb (.inr i) (.inl j))
        (Matrix.of fun i j => Wb (.inr i) (.inr j))) := by
      rw [← hWb]
      exact hW.submatrix e.symm
    obtain ⟨hNoA, hK1⟩ := isShortestDistances_kleene_blocks hNoWb
    obtain ⟨hNoD', hK2⟩ := hK1 (isShortestDistances_apspBlockRec oracle hmp hadd k hNoA)
    have hSub := (hK2 (isShortestDistances_apspBlockRec oracle hmp hadd k hNoD')).submatrix e
    rw [← hWb, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] at hSub
    simpa only [FreeM.eval_bind, FreeM.eval_pure, hmp, hadd, Matrix.mul_assoc] using hSub

private theorem cost_apspBlockRec_le {T : Type} [AddCommMonoid T] [PartialOrder T]
    [IsOrderedAddMonoid T] (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → T)
    {mp : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical R) →
      Matrix (Fin m) (Fin m) (MinTropical R) → FreeM Q (Matrix (Fin m) (Fin m) (MinTropical R))}
    {addMat : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical R) →
      Matrix (Fin m) (Fin m) (MinTropical R) → FreeM Q (Matrix (Fin m) (Fin m) (MinTropical R))}
    {τ σ : ℕ → T} (hmp : ∀ m A B, (mp m A B).cost oracle weight ≤ τ m)
    (hadd : ∀ m A B, (addMat m A B).cost oracle weight ≤ σ m) :
    ∀ (k : ℕ) (W : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical R)),
      (apspBlockRec mp addMat k W).cost oracle weight ≤
        ∑ j ∈ Finset.range k, 2 ^ (k - 1 - j) • (6 • τ (2 ^ j) + 2 • σ (2 ^ j))
  | 0, _ => by simp [apspBlockRec]
  | k + 1, _ => by
    simp only [apspBlockRec, FreeM.cost_bind, FreeM.cost_pure, add_zero]
    have h1 := cost_apspBlockRec_le oracle weight hmp hadd k
    have hsum :
        (∑ j ∈ Finset.range (k + 1),
            2 ^ (k + 1 - 1 - j) • (6 • τ (2 ^ j) + 2 • σ (2 ^ j))) =
          2 • (∑ j ∈ Finset.range k, 2 ^ (k - 1 - j) • (6 • τ (2 ^ j) + 2 • σ (2 ^ j))) +
            (6 • τ (2 ^ k) + 2 • σ (2 ^ k)) := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul,
        Finset.smul_sum]
      refine congrArg (· + _) (Finset.sum_congr rfl fun j hj => ?_)
      have hlt := Finset.mem_range.1 hj
      rw [smul_smul, show k - j = k - 1 - j + 1 by omega, pow_succ']
    rw [hsum]
    refine (add_le_add (h1 _) (add_le_add (hmp _ _ _) (add_le_add (hmp _ _ _)
      (add_le_add (hmp _ _ _) (add_le_add (hadd _ _ _) (add_le_add (h1 _)
        (add_le_add (hmp _ _ _) (add_le_add (hmp _ _ _)
          (add_le_add (hmp _ _ _) (hadd _ _ _)))))))))).trans_eq ?_
    abel

/-- **Log-free Kleene APSP from `(min, +)` products and entrywise additions**: pads `n` to
`2 ^ ⌈log₂ (max n 1)⌉`, runs `apspBlockRec mp addMat`, and restricts back to `Fin n`. Whenever
the costs of `mp` and `addMat` each scale at least as `4×` per doubling, this solves `APSP` in
`O(M(n) + A(n))` with **no `log n` factor**. -/
@[expose] def apspViaMinPlus
    (mp : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical R) →
      Matrix (Fin m) (Fin m) (MinTropical R) → FreeM Q (Matrix (Fin m) (Fin m) (MinTropical R)))
    (addMat : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical R) →
      Matrix (Fin m) (Fin m) (MinTropical R) → FreeM Q (Matrix (Fin m) (Fin m) (MinTropical R)))
    {n : ℕ} (W : Matrix (Fin n) (Fin n) (MinTropical R)) :
    FreeM Q (Matrix (Fin n) (Fin n) (MinTropical R)) := do
  let k := Nat.clog 2 (max n 1)
  have hle : n ≤ 2 ^ k := (le_max_left n 1).trans (Nat.le_pow_clog one_lt_two _)
  let e : Fin (2 ^ k) ≃ Fin n ⊕ Fin (2 ^ k - n) :=
    (finCongr (Nat.add_sub_cancel' hle).symm).trans finSumFinEquiv.symm
  let Wp : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical R) :=
    (Matrix.fromBlocks W 0 0 0).submatrix e e
  let Dp ← apspBlockRec mp addMat k Wp
  return Matrix.of fun i j => Dp (e.symm (.inl i)) (e.symm (.inl j))

/-- Correctness of `apspViaMinPlus`: computes shortest distances for every `W` with
`NoNegCycle W`. -/
theorem isShortestDistances_apspViaMinPlus (oracle : {ι : Type} → Q ι → ι)
    {mp : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical R) →
      Matrix (Fin m) (Fin m) (MinTropical R) → FreeM Q (Matrix (Fin m) (Fin m) (MinTropical R))}
    {addMat : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical R) →
      Matrix (Fin m) (Fin m) (MinTropical R) → FreeM Q (Matrix (Fin m) (Fin m) (MinTropical R))}
    (hmp : ∀ m A B, (mp m A B).eval oracle = A * B)
    (hadd : ∀ m A B, (addMat m A B).eval oracle = A + B)
    {n : ℕ} {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) :
    IsShortestDistances W ((apspViaMinPlus mp addMat W).eval oracle) := by
  set k := Nat.clog 2 (max n 1)
  have hle : n ≤ 2 ^ k := (le_max_left n 1).trans (Nat.le_pow_clog one_lt_two _)
  let e : Fin (2 ^ k) ≃ Fin n ⊕ Fin (2 ^ k - n) :=
    (finCongr (Nat.add_sub_cancel' hle).symm).trans finSumFinEquiv.symm
  let Wb : Matrix (Fin n ⊕ Fin (2 ^ k - n)) (Fin n ⊕ Fin (2 ^ k - n)) (MinTropical R) :=
    Matrix.fromBlocks W 0 0 0
  have hzero : ∀ (y : Fin (2 ^ k - n)) (q : Fin n ⊕ Fin (2 ^ k - n))
      (l' : List (Fin n ⊕ Fin (2 ^ k - n))), Sum.inr y ∈ l' → walkWeight Wb q l' = 0 := by
    intro y q l'
    induction l' generalizing q with
    | nil => simp
    | cons a t ih =>
      rintro ha
      rcases List.mem_cons.1 ha with rfl | ht
      · rcases q with u' | x' <;> simp [Wb]
      · rw [walkWeight_cons, ih a ht, mul_zero]
  have hwalk (i : Fin n) (l : List (Fin n ⊕ Fin (2 ^ k - n))) :
      walkWeight Wb (.inl i) l = 0 ∨ ∃ l₁ : List (Fin n), l = l₁.map Sum.inl := by
    by_cases hall : ∀ w ∈ l, ∃ a : Fin n, w = .inl a
    · exact Or.inr (exists_map_inl l hall)
    · push Not at hall
      obtain ⟨_ | y, hw, hne⟩ := hall
      · exact absurd rfl (hne _)
      · exact Or.inl (hzero y (.inl i) l hw)
  have hNoWb : NoNegCycle Wb := by
    rintro (u | x) (_ | ⟨hd, tl⟩) hl
    · exact le_rfl
    · rcases hwalk u (hd :: tl) with h0 | ⟨l₁, hl₁⟩
      · exact h0 ▸ le_zero 1
      · rw [hl₁] at hl ⊢
        exact (walkWeight_fromBlocks_inl W 0 0 0 u l₁).symm ▸
          hW u l₁ (by simpa [List.getLastD_map] using hl)
    · exact le_rfl
    · rcases hd with a | y <;> simp [Wb, le_zero]
  have hDb := (isShortestDistances_apspBlockRec oracle hmp hadd k (hNoWb.submatrix e)).submatrix
    e.symm
  rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at hDb
  simp only [apspViaMinPlus, FreeM.eval_bind, FreeM.eval_pure]
  refine isShortestDistances_of_sound_complete hW (fun i j => ?_) (fun i l _ => ?_)
  · rcases isShortestDistances_exists_walk hNoWb hDb (.inl i) (.inl j) with h0 | ⟨lW, hlW, hwW⟩
    · exact Or.inl h0
    · rcases hwalk i lW with h0 | ⟨l₁, rfl⟩
      · exact Or.inl (hwW.symm.trans h0)
      · exact Or.inr ⟨l₁, by simpa [List.getLastD_map] using hlW,
          (walkWeight_fromBlocks_inl W 0 0 0 i l₁).symm.trans hwW⟩
  · simpa only [Matrix.submatrix_apply, Matrix.of_apply, List.getLastD_map, Wb,
      walkWeight_fromBlocks_inl] using
      isShortestDistances_le_walkWeight hDb (.inl i) (l.map Sum.inl)

/-- **Cost of log-free Kleene `apspViaMinPlus`**: whenever the `(min, +)` product bound `τ` and
addition bound `σ` are nonnegative and each satisfy `4 * f m ≤ f (2 * m)` for `m ≥ 1` (true for
every `n ^ α` with `α ≥ 2`, `n²` entrywise addition, and `n^{2.5} √log n` comparison bounds), the
total cost of `apspViaMinPlus mp addMat W` is at most
`3 * τ (2 ^ ⌈log₂ (max n 1)⌉) + σ (2 ^ ⌈log₂ (max n 1)⌉)` — strictly `O(τ(2n) + σ(2n))` with
no `log n` factor. -/
theorem cost_apspViaMinPlus_le (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    {mp : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical R) →
      Matrix (Fin m) (Fin m) (MinTropical R) → FreeM Q (Matrix (Fin m) (Fin m) (MinTropical R))}
    {addMat : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical R) →
      Matrix (Fin m) (Fin m) (MinTropical R) → FreeM Q (Matrix (Fin m) (Fin m) (MinTropical R))}
    {τ σ : ℕ → ℝ} (hτ0 : ∀ m, 0 ≤ τ m) (hσ0 : ∀ m, 0 ≤ σ m)
    (hdoubleτ : ∀ m, 1 ≤ m → 4 * τ m ≤ τ (2 * m))
    (hdoubleσ : ∀ m, 1 ≤ m → 4 * σ m ≤ σ (2 * m))
    (hmp : ∀ m A B, (mp m A B).cost oracle weight ≤ τ m)
    (hadd : ∀ m A B, (addMat m A B).cost oracle weight ≤ σ m)
    {n : ℕ} (W : Matrix (Fin n) (Fin n) (MinTropical R)) :
    (apspViaMinPlus mp addMat W).cost oracle weight ≤
      3 * τ (2 ^ Nat.clog 2 (max n 1)) + σ (2 ^ Nat.clog 2 (max n 1)) := by
  rw [apspViaMinPlus, FreeM.cost_bind, FreeM.cost_pure, add_zero]
  refine (cost_apspBlockRec_le oracle weight hmp hadd (Nat.clog 2 (max n 1)) _).trans ?_
  have hgeom (r : ℕ) :
      (∑ j ∈ Finset.range r, 2 ^ (r - 1 - j) • (6 • τ (2 ^ j) + 2 • σ (2 ^ j))) ≤
        3 * τ (2 ^ r) + σ (2 ^ r) := by
    induction r with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero]
      linarith [hτ0 1, hσ0 1]
    | succ r ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
      have hleft :
          (∑ j ∈ Finset.range r, 2 ^ (r - j) • (6 • τ (2 ^ j) + 2 • σ (2 ^ j))) =
            2 * ∑ j ∈ Finset.range r, 2 ^ (r - 1 - j) • (6 • τ (2 ^ j) + 2 • σ (2 ^ j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt := Finset.mem_range.1 hj
        rw [nsmul_eq_mul, nsmul_eq_mul, show r - j = r - 1 - j + 1 by omega, pow_succ']
        push_cast
        ring
      have hdτ := hdoubleτ (2 ^ r) (Nat.one_le_pow _ _ two_pos)
      have hdσ := hdoubleσ (2 ^ r) (Nat.one_le_pow _ _ two_pos)
      rw [show 2 * 2 ^ r = 2 ^ (r + 1) by ring] at hdτ hdσ
      rw [hleft]
      simp only [nsmul_eq_mul, Nat.cast_ofNat] at ih ⊢
      linarith
  exact hgeom _

end KleeneAPSP

/-! ### Section 5: Bounded-entry APSP correctness and VWW18 subcubic exponent transfer web -/

private lemma finiteEntriesBounded_walkWeight {V : Type*}
    {G : Matrix V V (MinTropical (WithTop ℤ))} {M : ℕ} (hM : FiniteEntriesBounded G M) :
    ∀ (i : V) (l : List V) (x : ℤ),
      untrop (walkWeight G i l) = (x : WithTop ℤ) → |x| ≤ ((l.length * M : ℕ) : ℤ)
  | i, [], x, hx => by
    simp only [walkWeight_nil, untrop_one, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hx
    simp [← hx]
  | i, v :: l, x, hx => by
    rw [walkWeight_cons, untrop_mul] at hx
    obtain ⟨a, b, ha, hb, rfl⟩ := WithTop.add_eq_coe.1 hx
    have h1 := hM i v a ha.symm
    have h2 := finiteEntriesBounded_walkWeight hM v l b hb.symm
    simp only [List.length_cons, Nat.add_mul, one_mul, Nat.cast_add]
    linarith [abs_add_le a b]

/-- Without negative cycles, if the finite edge weights of `G` lie in `[-M, M]`, then for every
exponent `k`, every finite entry of `(1 + G) ^ k` lies in `[-(n - 1) * M, (n - 1) * M]`. -/
theorem finiteEntriesBounded_one_add_pow {n M : ℕ}
    {G : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))}
    (hG : NoNegCycle G) (hM : FiniteEntriesBounded G M) (k : ℕ) :
    FiniteEntriesBounded ((1 + G) ^ k) ((n - 1) * M) := by
  have hpow : (1 + G) ^ k = (1 + G) ^ min k (n - 1) := by
    rcases le_total k (n - 1) with hk | hk
    · rw [min_eq_left hk]
    · rw [min_eq_right hk]
      simpa only [Fintype.card_fin] using one_add_pow_eq_of_le hG (by simpa using hk)
  intro i j x hx
  rw [hpow] at hx
  rcases exists_walk_of_one_add_pow G (min k (n - 1)) i j with h0 | ⟨l, hlen, -, hw⟩
  · rw [h0, untrop_zero] at hx
    exact absurd hx WithTop.top_ne_coe
  · exact (finiteEntriesBounded_walkWeight hM i l x (hw.symm ▸ hx)).trans
      (by exact_mod_cast Nat.mul_le_mul_right M (hlen.trans (min_le_right _ _)))

private theorem eval_squareIter_one_add_pow {n W M : ℕ} (oracle : {ι : Type} → Q ι → ι)
    {mp : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)) →
      Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)) →
      FreeM Q (Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)))}
    (hmp : ∀ A B, FiniteEntriesBounded (A * B) W → (mp A B).eval oracle = A * B)
    {G : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))}
    (hG : NoNegCycle G) (hM : FiniteEntriesBounded G M) (hW : (n - 1) * M ≤ W) :
    ∀ (k m : ℕ),
      (squareIter mp k ((1 + G) ^ m)).eval oracle = ((1 + G) ^ m) ^ 2 ^ k
  | 0, _ => by simp [squareIter]
  | k + 1, m => by
    rw [squareIter, FreeM.eval_bind,
      hmp _ _ ((pow_add (1 + G) m m).symm ▸ (finiteEntriesBounded_one_add_pow hG hM _).mono hW),
      ← pow_add, eval_squareIter_one_add_pow oracle hmp hG hM hW k, ← pow_mul, ← pow_mul,
      pow_succ']
    congr 1
    ring

/-- **Bounded-entry correctness of `apspBySquaring`**: if `mp` computes `A * B` whenever the finite
entries of `A * B` lie in `[-W, W]`, and `G` has no negative cycles with finite entries in
`[-M, M]` where `(n - 1) * M ≤ W`, then `apspBySquaring mp G` computes shortest distances of `G`. -/
theorem isShortestDistances_apspBySquaring_of_bounded {n W M : ℕ}
    (oracle : {ι : Type} → Q ι → ι)
    {mp : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)) →
      Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)) →
      FreeM Q (Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ)))}
    (hmp : ∀ A B, FiniteEntriesBounded (A * B) W → (mp A B).eval oracle = A * B)
    {G : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))}
    (hG : NoNegCycle G) (hM : FiniteEntriesBounded G M) (hW : (n - 1) * M ≤ W) :
    IsShortestDistances G ((apspBySquaring mp G).eval oracle) := by
  rw [apspBySquaring, ← one_add_eq_withOneDiag hG, ← pow_one (1 + G),
    eval_squareIter_one_add_pow oracle hmp hG hM hW, pow_one]
  exact isShortestDistances_one_add_pow hG (by simpa using Nat.le_pow_clog one_lt_two (n - 1))

private lemma cost_minPlusViaNegTri_of_scaled_det {k : ℕ} (hk : 1 ≤ k)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    {det : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    {c δ : ℝ} (hc : 0 ≤ c) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 2)
    (hdet : ∀ m, m ≠ 0 → ∀ X Y Z,
      (det m X Y Z).cost oracle weight ≤ c * ((k * m : ℕ) : ℝ) ^ (3 - δ))
    (W : ℕ) {n : ℕ} (hn : n ≠ 0) (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (minPlusViaNegTri det W A B).cost oracle weight ≤
      544 * ((k : ℝ) ^ 3 * c) * Nat.clog 2 (2 * W + 2) * (n : ℝ) ^ (3 - δ / 3) := by
  refine cost_minPlusViaNegTri_le_rpow_of_det_cost_le oracle weight W hn
    ((finiteEntriesBounded_maxAbsFinite A).mono (le_max_left _ _))
    ((finiteEntriesBounded_maxAbsFinite B).mono (le_max_right _ _)) (by positivity) hδ
    fun m hm X Y Z _ _ _ => (hdet m hm X Y Z).trans ?_
  rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc, mul_comm c,
    ← Real.rpow_ofNat (k : ℝ) 3]
  gcongr
  · exact_mod_cast hk
  · linarith

/-- Intermediate `FreeM Q` subroutine-call step after [VassilevskaWilliamsWilliams2018] (not a
Word-RAM running-time theorem; `#3076`): correctness of `(min, +)` product via `(min, +)`
verification, computing `A * B` whenever the finite entries of `A * B` lie in `[-W, W]`. -/
theorem eval_minPlusViaVerify (oracle : {ι : Type} → Q ι → ι)
    {verify : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    (hver : ∀ m X Y Z, (verify m X Y Z).eval oracle = true ↔ X * Y = Z)
    {W n : ℕ} {A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))}
    (hAB : FiniteEntriesBounded (A * B) W) :
    (minPlusViaNegTri (fun m => negTriViaMinPlusVerify (verify (2 * m))) W A B).eval oracle =
      A * B :=
  eval_minPlusViaNegTri oracle
    ((finiteEntriesBounded_maxAbsFinite A).mono (le_max_left _ _))
    ((finiteEntriesBounded_maxAbsFinite B).mono (le_max_right _ _)) hAB
    (fun m X Y Z _ _ _ => eval_negTriViaMinPlusVerify oracle (hver (2 * m)) X Y Z)

/-- Intermediate `FreeM Q` subroutine call-cost transfer from `MinPlusVerify` to `MinPlus` after
[VassilevskaWilliamsWilliams2018] (not a Word-RAM running-time theorem; pure reduction overhead is
uncharged, `#3076`): if `(min, +)` verification on `m × m` matrices costs `≤ c · m ^ (3 - δ)`
(`c ≥ 0, 0 ≤ δ ≤ 2`), then `minPlusViaNegTri` costs
`≤ 4352 · c · ⌈log₂ (2 W + 2)⌉ · n ^ (3 - δ / 3)`. -/
theorem cost_minPlusViaVerify_le_rpow (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℝ)
    {verify : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    {c δ : ℝ} (hc : 0 ≤ c) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 2)
    (hver : ∀ m, m ≠ 0 → ∀ X Y Z, (verify m X Y Z).cost oracle weight ≤ c * (m : ℝ) ^ (3 - δ))
    (W : ℕ) {n : ℕ} (hn : n ≠ 0) (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (minPlusViaNegTri (fun m => negTriViaMinPlusVerify (verify (2 * m))) W A B).cost
        oracle weight ≤
      4352 * c * Nat.clog 2 (2 * W + 2) * (n : ℝ) ^ (3 - δ / 3) := by
  exact (cost_minPlusViaNegTri_of_scaled_det (k := 2) (by omega) oracle weight hc hδ0 hδ
    (fun m hm _ _ _ => cost_negTriViaMinPlusVerify_le oracle weight
      (fun U V W' => hver (2 * m) (by omega) U V W') _ _ _) W hn A B).trans_eq (by ring)

/-- Intermediate `FreeM Q` subroutine-call step after [VassilevskaWilliamsWilliams2018] (not a
Word-RAM running-time theorem; `#3076`): correctness of `(min, +)` product via symmetric metricity,
computing `A * B` whenever the finite entries of `A * B` lie in `[-W, W]`. -/
theorem eval_minPlusViaMetricity (oracle : {ι : Type} → Q ι → ι)
    {metricity : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    (hmet : ∀ m D, (metricity m D).eval oracle = true ↔ IsPseudoEMetricMatrix D)
    {W n : ℕ} {A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))}
    (hAB : FiniteEntriesBounded (A * B) W) :
    (minPlusViaNegTri (fun m => negTriViaMetricity (metricity (3 * m))) W A B).eval oracle =
      A * B :=
  eval_minPlusViaNegTri oracle
    ((finiteEntriesBounded_maxAbsFinite A).mono (le_max_left _ _))
    ((finiteEntriesBounded_maxAbsFinite B).mono (le_max_right _ _)) hAB
    (fun m X Y Z _ _ _ => eval_negTriViaMetricity oracle (hmet (3 * m)) X Y Z)

/-- Intermediate `FreeM Q` subroutine call-cost transfer from `SymMetricity` to `MinPlus` after
[VassilevskaWilliamsWilliams2018] (not a Word-RAM running-time theorem; pure reduction overhead is
uncharged, `#3076`): if symmetric metricity on `m × m` matrices costs `≤ c · m ^ (3 - δ)`
(`c ≥ 0, 0 ≤ δ ≤ 2`), then `minPlusViaNegTri` costs
`≤ 14688 · c · ⌈log₂ (2 W + 2)⌉ · n ^ (3 - δ / 3)`. -/
theorem cost_minPlusViaMetricity_le_rpow (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℝ)
    {metricity : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    {c δ : ℝ} (hc : 0 ≤ c) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 2)
    (hmet : ∀ m, m ≠ 0 → ∀ D, (metricity m D).cost oracle weight ≤ c * (m : ℝ) ^ (3 - δ))
    (W : ℕ) {n : ℕ} (hn : n ≠ 0) (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (minPlusViaNegTri (fun m => negTriViaMetricity (metricity (3 * m))) W A B).cost
        oracle weight ≤
      14688 * c * Nat.clog 2 (2 * W + 2) * (n : ℝ) ^ (3 - δ / 3) := by
  exact (cost_minPlusViaNegTri_of_scaled_det (k := 3) (by omega) oracle weight hc hδ0 hδ
    (fun m hm _ _ _ => cost_negTriViaMetricity_le oracle weight
      (fun D => hmet (3 * m) (by omega) D) _ _ _) W hn A B).trans_eq (by ring)

/-- Intermediate `FreeM Q` subroutine-call step after [VassilevskaWilliamsWilliams2018] (not a
Word-RAM running-time theorem; `#3076`): correctness of bounded-entry `APSP` via `(min, +)`
verification, computing shortest distances of every graph `G` satisfying
`NoNegCycle G ∧ FiniteEntriesBounded G M` with binary-search bound `W = (n - 1) * M`. -/
theorem isShortestDistances_apspViaVerify (oracle : {ι : Type} → Q ι → ι)
    {verify : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    (hver : ∀ m X Y Z, (verify m X Y Z).eval oracle = true ↔ X * Y = Z)
    {M n : ℕ} {G : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))}
    (hG : NoNegCycle G) (hM : FiniteEntriesBounded G M) :
    IsShortestDistances G
      ((apspBySquaring
          (minPlusViaNegTri (fun m => negTriViaMinPlusVerify (verify (2 * m))) ((n - 1) * M))
          G).eval oracle) :=
  isShortestDistances_apspBySquaring_of_bounded oracle
    (fun _ _ hAB => eval_minPlusViaVerify oracle hver hAB) hG hM le_rfl

/-- Intermediate `FreeM Q` subroutine call-cost transfer from `MinPlusVerify` to `APSP` after
[VassilevskaWilliamsWilliams2018] (not a Word-RAM running-time theorem; pure reduction overhead is
uncharged, `#3076`), via `apspBySquaring` with `W = (n - 1) * M`: costs
`≤ 4352 · c · ⌈log₂ (n - 1)⌉ · ⌈log₂ (2 * ((n - 1) * M) + 2)⌉ · n ^ (3 - δ / 3)`. -/
theorem cost_apspViaVerify_le_rpow (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℝ)
    {verify : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    {c δ : ℝ} (hc : 0 ≤ c) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 2)
    (hver : ∀ m, m ≠ 0 → ∀ X Y Z, (verify m X Y Z).cost oracle weight ≤ c * (m : ℝ) ^ (3 - δ))
    (M : ℕ) {n : ℕ} (hn : n ≠ 0) (G : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (apspBySquaring
        (minPlusViaNegTri (fun m => negTriViaMinPlusVerify (verify (2 * m))) ((n - 1) * M))
        G).cost oracle weight ≤
      4352 * c * Nat.clog 2 (n - 1) * Nat.clog 2 (2 * ((n - 1) * M) + 2) *
        (n : ℝ) ^ (3 - δ / 3) := by
  simpa only [nsmul_eq_mul, mul_assoc, mul_left_comm] using cost_apspBySquaring_le oracle weight
    (fun A B => cost_minPlusViaVerify_le_rpow oracle weight hc hδ0 hδ hver ((n - 1) * M) hn A B) G

/-- Intermediate `FreeM Q` subroutine-call step after [VassilevskaWilliamsWilliams2018] (not a
Word-RAM running-time theorem; `#3076`): correctness of bounded-entry `APSP` via symmetric
metricity, computing shortest distances of every graph `G` satisfying
`NoNegCycle G ∧ FiniteEntriesBounded G M` with binary-search bound `W = (n - 1) * M`. -/
theorem isShortestDistances_apspViaMetricity (oracle : {ι : Type} → Q ι → ι)
    {metricity : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    (hmet : ∀ m D, (metricity m D).eval oracle = true ↔ IsPseudoEMetricMatrix D)
    {M n : ℕ} {G : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))}
    (hG : NoNegCycle G) (hM : FiniteEntriesBounded G M) :
    IsShortestDistances G
      ((apspBySquaring
          (minPlusViaNegTri (fun m => negTriViaMetricity (metricity (3 * m))) ((n - 1) * M))
          G).eval oracle) :=
  isShortestDistances_apspBySquaring_of_bounded oracle
    (fun _ _ hAB => eval_minPlusViaMetricity oracle hmet hAB) hG hM le_rfl

/-- Intermediate `FreeM Q` subroutine call-cost transfer from `SymMetricity` to `APSP` after
[VassilevskaWilliamsWilliams2018] (not a Word-RAM running-time theorem; pure reduction overhead is
uncharged, `#3076`), via `apspBySquaring` with `W = (n - 1) * M`: costs
`≤ 14688 · c · ⌈log₂ (n - 1)⌉ · ⌈log₂ (2 * ((n - 1) * M) + 2)⌉ · n ^ (3 - δ / 3)`. -/
theorem cost_apspViaMetricity_le_rpow (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℝ)
    {metricity : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    {c δ : ℝ} (hc : 0 ≤ c) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 2)
    (hmet : ∀ m, m ≠ 0 → ∀ D, (metricity m D).cost oracle weight ≤ c * (m : ℝ) ^ (3 - δ))
    (M : ℕ) {n : ℕ} (hn : n ≠ 0) (G : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    (apspBySquaring
        (minPlusViaNegTri (fun m => negTriViaMetricity (metricity (3 * m))) ((n - 1) * M))
        G).cost oracle weight ≤
      14688 * c * Nat.clog 2 (n - 1) * Nat.clog 2 (2 * ((n - 1) * M) + 2) *
        (n : ℝ) ^ (3 - δ / 3) := by
  simpa only [nsmul_eq_mul, mul_assoc, mul_left_comm] using cost_apspBySquaring_le oracle weight
    (fun A B =>
      cost_minPlusViaMetricity_le_rpow oracle weight hc hδ0 hδ hmet ((n - 1) * M) hn A B) G

end Cslib.Query
