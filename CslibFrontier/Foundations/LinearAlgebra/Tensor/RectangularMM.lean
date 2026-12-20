/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Degeneration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.Data.Nat.LogRpow
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary rectangular matrix multiplication `ω(1, 1/9, 1) ≤ 2`

Original self-contained bilinear rank upper bound on rectangular matrix multiplication of size
`N × (⌊N ^ (1 / 9)⌋ + 1)` by `(⌊N ^ (1 / 9)⌋ + 1) × N`:

`Tensor.Rank (rectMMConst * N ^ 2 * (Nat.log 2 N + 1)) (Tensor.mm N (Nat.nthRoot 9 N + 1) N)`

over every commutative ring `R` (including `ℤ` and `ZMod 2`). In particular, for every `ε > 0`,
`Tensor.mm N (Nat.nthRoot 9 N + 1) N` has rank at most `N ^ (2 + ε)` for all sufficiently large
`N` (`eventually_rank_mm_rect_le_rpow`), proving `ω(1, 1/9, 1) ≤ 2` directly without the laser
method, Stirling's formula, Bini interpolation, or recursive tensor-power amplification.

These explicit rank bounds and constants are original formalizations built on the 10-term
`⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩` border-rank identity of Schönhage ([Bläser][Blaser2013], Section 7,
Lemma 7.1(3), pp. 29–30; [Alman and Vassilevska Williams][AlmanWilliams2026], Section 2.2,
Lemma 6 and Footnote 6, pp. 16–17; originally due to [Schönhage][Schonhage1981]), serving as the
algebraic tensor-rank foundation toward fast rectangular matrix multiplication in circuit-SAT
pipelines ([Williams][Williams2014]):

1. **Exact 10-term `R[ε]` border-rank identity and `ε = 1` specialization
   (`rectMMBaseTensor`, `isDegen_rectMMBaseTensor`):**
   Over any `[CommRing R]`, the `10`-term polynomial restriction
   `∑_{i, j < 3} (x_i + ε u_{i,j})(y_j + ε v_{i,j})(ε² z_{i,j} + w) - (∑_i x_i)(∑_j y_j) w`,
   with `u_{i,2} = 0`, `u_{2,s} = -(u_{0,s} + u_{1,s})`, `v_{2,j} = 0`, and
   `v_{r,2} = -(v_{r,0} + v_{r,1})`, has vanishing `ε⁰` and `ε¹` coefficients and `ε²` coefficient
   equal to the direct sum `⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩`, proving
   `IsDegen 2 (rectMMBaseTensor R) (unit 10)`. Evaluating this restriction at `ε = 1` produces an
   exact rank-`10` tensor over `R` whose error terms vanish on all inner outputs `Sum.inr ()` and
   on all pure outer triples `(Sum.inl _, Sum.inl _, Sum.inl _)`.
2. **`(10 k)`-th tensor power, fixed-weight error cancellation, and unique binomial peak:**
   Selecting the `k`-element subsets of `Fin (10 * k)` restricts the `(10 * k)`-th tensor power of
   the `ε = 1` rank-`10` tensor directly to `C_k = (10 * k).choose k` disjoint copies of
   `mm (3 ^ (9 * k)) (4 ^ k) (3 ^ (9 * k))`: whenever three `k`-element subsets do not all agree,
   equal cardinality forces an index `t ∈ S₃` with `t ∉ S₁ ∨ t ∉ S₂`, where the `ε = 1` tensor
   vanishes identically, eliminating all cross-terms with no interpolation step. Elementary
   term-ratio comparison (`Cslib.add_one_pow_le_mul_choose_mul_pow`,
   `Cslib.choose_mul_pow_le_peak`) shows `T(j) = (10 * k).choose j * 9 ^ (10 * k - j)` peaks
   uniquely at `j = k`, yielding `10 ^ (10 * k) ≤ (10 * k + 1) * C_k * 9 ^ (9 * k)` and, via
   Vandermonde's identity, `C_{k+1} * 9 ^ (9 * (k + 1)) ≤ C_k * 9 ^ (9 * k) * 10 ^ 10`.
3. **Direct-sum block packing (`rectMMBlockSize`, `rectLevelFor`):**
   Block matrix multiplication (`Cslib.Tensor.isRestriction_mm_mul_dsum`) embeds
   `mm (s * p) q (s * r)` into `s * s` disjoint copies of `mm p q r`. Setting `s_k = Nat.sqrt C_k`
   and `rectMMBlockSize k = s_k * 3 ^ (9 * k)` satisfies
   `10 ^ (10 * k) ≤ (40 * k + 4) * (rectMMBlockSize k) ^ 2` (`ten_pow_le_rectMMBlockSize_sq`),
   `rectMMBlockSize k < 4 ^ (9 * k)` for `k ≥ 1` (since `10 ^ 5 < 4 ^ 9 = 262144`), and
   `rectMMBlockSize (k + 1) ≤ 2 * 10 ^ 5 * rectMMBlockSize k`. Choosing the least level
   `rectLevelFor N` with `N ≤ rectMMBlockSize k` provides uniform padding for both algebraic rank
   bounds and downstream Word-RAM rectangular multiplication.
4. **Exact ring-uniform rank bounds and general-`N` padding
   (`rank_mm_rectMMBlockSize`, `rank_mm_rect`):**
   Combining `Rank.tpow` on the `ε = 1` rank-`10` tensor with fixed-weight restriction and block
   packing gives `Rank (10 ^ (10 * k)) (mm (rectMMBlockSize k) (4 ^ k) (rectMMBlockSize k))` over
   every commutative ring `R`. Handling `N ≤ 1` directly (since `Nat.nthRoot 9 1 + 1 = 2 > 4 ^ 0`)
   and padding `N ≥ 2` via `rectLevelFor N` yields the explicit `O(N ^ 2 * (log₂ N + 1))` bound
   for every `N : ℕ`.

## Main definitions

* `Cslib.Tensor.rectMMBaseTensor`: the `⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩` base tensor on `Sum` index types.
* `Cslib.Tensor.rectMMBlockSize`: the block dimension `Nat.sqrt ((10 * k).choose k) * 3 ^ (9 * k)`.
* `Cslib.Tensor.rectLevelFor`: least tensor-power level `k` such that `n ≤ rectMMBlockSize k`.
* `Cslib.Tensor.rectMMConst`: the explicit leading constant `176 * 10 ^ 10`.

## Main results

* `Cslib.Tensor.isDegen_rectMMBaseTensor`: characteristic-free order-`2` degeneration of `unit 10`
  to `rectMMBaseTensor` ([Bläser][Blaser2013], Section 7, Lemma 7.1(3), pp. 29–30;
  [Alman and Vassilevska Williams][AlmanWilliams2026], Section 2.2, Lemma 6 and Footnote 6,
  pp. 16–17; originally due to [Schönhage][Schonhage1981]).
* `Cslib.Tensor.rank_mm_rectMMBlockSize`: exact `10 ^ (10 * k)` bilinear rank bound at block size
  `rectMMBlockSize k` over every commutative ring.
* `Cslib.Tensor.rank_mm_rect`: uniform `O(N ^ 2 * (Nat.log 2 N + 1))` rank bound for
  `Tensor.mm N (Nat.nthRoot 9 N + 1) N` over every commutative ring and all `N : ℕ`.
* `Cslib.Tensor.eventually_rank_mm_rect_le_rpow`: asymptotic `N ^ (2 + ε)` rank bound
  (`ω(1, 1/9, 1) ≤ 2`) over every commutative ring.

## References

* [J. Alman and V. Vassilevska Williams, *Truly Subquadratic 3SUM and Truly Subcubic APSP via
  Triangles in Sparse Lopsided Graphs*][AlmanWilliams2026], Section 2.2, Lemma 6 and Footnote 6,
  pp. 16–17 (`arXiv:2610.06783v1`)
* [M. Bläser, *Fast Matrix Multiplication*][Blaser2013], Section 7, Lemma 7.1(3), pp. 29–30
* [A. Schönhage, *Partial and total matrix multiplication*][Schonhage1981] (original historical
  source; paywalled journal text not inspected firsthand, so no internal locator is claimed here)
* [R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold
  Gates*][Williams2014]
-/

public section

namespace Cslib.Tensor

open Matrix Finset Polynomial

/-! ### Exact 10-term `R[ε]` border-rank identity for `⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩` -/

section BaseIdentity

/-- Left/right index type of `rectMMBaseTensor`: `Fin 3` for `⟨3, 1, 3⟩` and `Fin 2 × Fin 2` for
`⟨1, 4, 1⟩`. -/
abbrev RectMMInput := Fin 3 ⊕ (Fin 2 × Fin 2)

/-- Output index type of `rectMMBaseTensor`: `Fin 3 × Fin 3` for `⟨3, 1, 3⟩` and `Unit` for
`⟨1, 4, 1⟩`. -/
abbrev RectMMOutput := (Fin 3 × Fin 3) ⊕ Unit

/-- The `⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩` direct-sum base tensor over `R`:
`∑_{i, j < 3} x_i y_j z_{i,j} + ∑_{r, s < 2} u_{r,s} v_{r,s} w`. -/
@[expose] def rectMMBaseTensor (R : Type*) [Zero R] [One R] :
    Tensor R RectMMInput RectMMInput RectMMOutput
  | Sum.inl i, Sum.inl j, Sum.inl (i', j') => if i = i' ∧ j = j' then 1 else 0
  | Sum.inr a, Sum.inr b, Sum.inr () => if a = b then 1 else 0
  | _, _, _ => 0

private def uCoeff (R : Type*) [Ring R] (i j : Fin 3) (rs : Fin 2 × Fin 2) : R :=
  match i.val, j.val, rs.1.val, rs.2.val with
  | 0, 0, 0, 0 | 0, 1, 0, 1 | 1, 0, 1, 0 | 1, 1, 1, 1 => 1
  | 2, 0, _, 0 | 2, 1, _, 1 => -1
  | _, _, _, _ => 0

private def vCoeff (R : Type*) [Ring R] (i j : Fin 3) (rs : Fin 2 × Fin 2) : R :=
  match i.val, j.val, rs.1.val, rs.2.val with
  | 0, 0, 0, 0 | 0, 1, 0, 1 | 1, 0, 1, 0 | 1, 1, 1, 1 => 1
  | 0, 2, 0, _ | 1, 2, 1, _ => -1
  | _, _, _, _ => 0

private theorem sum_uCoeff {R : Type*} [Ring R] (j : Fin 3) (rs : Fin 2 × Fin 2) :
    ∑ i : Fin 3, uCoeff R i j rs = 0 := by
  obtain ⟨r, s⟩ := rs
  fin_cases j <;> fin_cases r <;> fin_cases s <;> simp [Fin.sum_univ_three, uCoeff]

private theorem sum_vCoeff {R : Type*} [Ring R] (i : Fin 3) (rs : Fin 2 × Fin 2) :
    ∑ j : Fin 3, vCoeff R i j rs = 0 := by
  obtain ⟨r, s⟩ := rs
  fin_cases i <;> fin_cases r <;> fin_cases s <;> simp [Fin.sum_univ_three, vCoeff]

private theorem sum_uCoeff_mul_vCoeff {R : Type*} [Ring R] (a b : Fin 2 × Fin 2) :
    ∑ p : Fin 3 × Fin 3, uCoeff R p.1 p.2 a * vCoeff R p.1 p.2 b = if a = b then 1 else 0 := by
  rcases a, b with ⟨⟨r₁, s₁⟩, ⟨r₂, s₂⟩⟩
  fin_cases r₁ <;> fin_cases s₁ <;> fin_cases r₂ <;> fin_cases s₂ <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, uCoeff, vCoeff]

private noncomputable def termEquiv : Fin 10 ≃ (Fin 3 × Fin 3) ⊕ Unit :=
  Fintype.equivFinOfCardEq (by decide) |>.symm

private noncomputable def baseLeft (R : Type*) [CommRing R] : Matrix (Fin 10) RectMMInput R[X] :=
  Matrix.of fun t x =>
    match termEquiv t, x with
    | Sum.inl (i, _), Sum.inl i' => if i' = i then 1 else 0
    | Sum.inl (i, j), Sum.inr rs => Polynomial.X * C (uCoeff R i j rs)
    | Sum.inr (), Sum.inl _ => 1
    | Sum.inr (), Sum.inr _ => 0

private noncomputable def baseRight (R : Type*) [CommRing R] : Matrix (Fin 10) RectMMInput R[X] :=
  Matrix.of fun t y =>
    match termEquiv t, y with
    | Sum.inl (_, j), Sum.inl j' => if j' = j then 1 else 0
    | Sum.inl (i, j), Sum.inr rs => Polynomial.X * C (vCoeff R i j rs)
    | Sum.inr (), Sum.inl _ => 1
    | Sum.inr (), Sum.inr _ => 0

private noncomputable def baseOut (R : Type*) [CommRing R] : Matrix RectMMOutput (Fin 10) R[X] :=
  Matrix.of fun z t =>
    match z, termEquiv t with
    | Sum.inl (i', j'), Sum.inl (i, j) => if (i', j') = (i, j) then Polynomial.X ^ 2 else 0
    | Sum.inr (), Sum.inl _ => 1
    | Sum.inl _, Sum.inr () => 0
    | Sum.inr (), Sum.inr () => -1

private noncomputable def baseError (R : Type*) [CommRing R] :
    Tensor R[X] RectMMInput RectMMInput RectMMOutput
  | Sum.inl i', Sum.inr rs, Sum.inl (i, j) => if i' = i then C (vCoeff R i j rs) else 0
  | Sum.inr rs, Sum.inl j', Sum.inl (i, j) => if j' = j then C (uCoeff R i j rs) else 0
  | Sum.inr a, Sum.inr b, Sum.inl (i, j) => Polynomial.X * C (uCoeff R i j a * vCoeff R i j b)
  | _, _, _ => 0

private theorem restrict_base_eq {R : Type*} [CommRing R] :
    restrict (baseLeft R) (baseRight R) (baseOut R) ((unit 10).map C) =
      (Polynomial.X ^ 2 : R[X]) • (rectMMBaseTensor R).map C +
        (Polynomial.X ^ 3 : R[X]) • baseError R := by
  have hunit : ((unit 10 : Tensor R _ _ _).map (C : R →+* R[X])) = unit 10 := by
    ext
    simp [apply_ite]
  funext x y z
  rw [hunit, restrict_unit, ← termEquiv.symm.sum_comp, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Tensor.map_apply, baseLeft, baseRight,
    baseOut, Matrix.of_apply, Equiv.apply_symm_apply]
  rcases z with ⟨i, j⟩ | ⟨⟩
  · rw [Fintype.sum_eq_single (i, j) (fun _ hne => by simp [hne.symm])]
    rcases x with i' | a <;> rcases y with j' | b <;>
      simp only [rectMMBaseTensor, baseError, ↓reduceIte, mul_zero, add_zero, map_zero, map_mul] <;>
      (try split_ifs) <;>
      simp_all <;>
      ring
  · rcases x with i' | a <;> rcases y with j' | b
    · simp [rectMMBaseTensor, baseError, Fintype.sum_prod_type, mul_ite]
    · simp [rectMMBaseTensor, baseError, Fintype.sum_prod_type, ite_mul, ← Finset.sum_mul,
        ← map_sum, sum_vCoeff]
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp [rectMMBaseTensor, baseError, mul_ite, ← Finset.sum_mul, ← map_sum, sum_uCoeff]
    · simp only [rectMMBaseTensor, baseError, mul_one, mul_zero, zero_mul, add_zero,
        ← sum_uCoeff_mul_vCoeff, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul]
      ring

/-- **Exact 10-term border-rank identity** ([Bläser][Blaser2013], Section 7, Lemma 7.1(3),
pp. 29–30, which states the general `⟨k, 1, n⟩ ⊕ ⟨1, (k - 1)(n - 1), 1⟩` border-rank bound and
proves the `k = n = 3` specialization formalized here; [Alman and Vassilevska
Williams][AlmanWilliams2026], Section 2.2, Lemma 6 and Footnote 6, pp. 16–17; originally due to
[Schönhage][Schonhage1981], paywalled original not inspected firsthand): over every commutative
ring `R`, `rectMMBaseTensor R` (`⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩`) is an order-`2` degeneration of
`unit 10`. -/
theorem isDegen_rectMMBaseTensor (R : Type*) [CommRing R] :
    IsDegen 2 (rectMMBaseTensor R) (unit 10) :=
  ⟨baseLeft R, baseRight R, baseOut R, baseError R, restrict_base_eq⟩

private noncomputable def rectMMExactBaseTensor (R : Type*) [CommRing R] :
    Tensor R RectMMInput RectMMInput RectMMOutput :=
  (restrict (baseLeft R) (baseRight R) (baseOut R) ((unit 10).map C)).map
    (Polynomial.evalRingHom 1)

private theorem rank_rectMMExactBaseTensor (R : Type*) [CommRing R] :
    Rank 10 (rectMMExactBaseTensor R) := by
  refine ⟨(baseLeft R).map (Polynomial.evalRingHom 1), (baseRight R).map (Polynomial.evalRingHom 1),
    (baseOut R).map (Polynomial.evalRingHom 1), ?_⟩
  rw [rectMMExactBaseTensor, map_restrict]
  congr 1
  ext
  simp only [Tensor.map_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]

private theorem rectMMExactBaseTensor_apply {R : Type*} [CommRing R]
    (x y : RectMMInput) (z : RectMMOutput) :
    rectMMExactBaseTensor R x y z =
      rectMMBaseTensor R x y z + Polynomial.eval 1 (baseError R x y z) := by
  simp [rectMMExactBaseTensor, restrict_base_eq]

end BaseIdentity

/-! ### `(10 k)`-th tensor power restriction to `choose (10 * k) k` matrix products -/

section TensorPower

variable {R : Type*} [CommRing R]

private abbrev SubsetK (k : ℕ) := { S : Finset (Fin (10 * k)) // S.card = k }

private theorem card_subsetK (k : ℕ) : Fintype.card (SubsetK k) = (10 * k).choose k := by
  classical
  rw [Fintype.card_subtype, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter]
  simp

private noncomputable def eIn (k : ℕ) (S : SubsetK k) :
    { t : Fin (10 * k) // t ∈ S.val } ≃ Fin k :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, S.property])

private noncomputable def eOut (k : ℕ) (S : SubsetK k) :
    { t : Fin (10 * k) // t ∉ S.val } ≃ Fin (9 * k) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, S.property, Fintype.card_fin]; omega)

private def digits3 (k : ℕ) : Fin (3 ^ (9 * k)) ≃ (Fin (9 * k) → Fin 3) :=
  finFunctionFinEquiv.symm

private def digits4 (k : ℕ) : Fin (4 ^ k) ≃ (Fin k → Fin 2 × Fin 2) :=
  finFunctionFinEquiv.symm.trans
    (Equiv.piCongrRight fun _ => (finProdFinEquiv (m := 2) (n := 2)).symm)

private theorem isRestriction_dsum_subsetK_tpow (k : ℕ) :
    IsRestriction
      (dsum fun _ : SubsetK k => (mm (3 ^ (9 * k)) (4 ^ k) (3 ^ (9 * k)) : Tensor R _ _ _))
      (tpow (10 * k) (rectMMExactBaseTensor R)) := by
  classical
  let fIn (S : SubsetK k) (u : Fin (3 ^ (9 * k))) (v : Fin (4 ^ k)) (t : Fin (10 * k)) :
      RectMMInput :=
    if ht : t ∈ S.val then Sum.inr (digits4 k v (eIn k S ⟨t, ht⟩))
    else Sum.inl (digits3 k u (eOut k S ⟨t, ht⟩))
  let fO : SubsetK k × (Fin (3 ^ (9 * k)) × Fin (3 ^ (9 * k))) → Fin (10 * k) → RectMMOutput :=
    fun ⟨S, a, c⟩ t =>
      if ht : t ∈ S.val then Sum.inr ()
      else Sum.inl (digits3 k a (eOut k S ⟨t, ht⟩), digits3 k c (eOut k S ⟨t, ht⟩))
  refine ⟨incl (fun ⟨S, a, b⟩ => fIn S a b), incl (fun ⟨S, b, c⟩ => fIn S c b), (incl fO)ᵀ, ?_⟩
  ext ⟨S₁, a₁, b₁⟩ ⟨S₂, b₂, c₂⟩ ⟨S₃, a₃, c₃⟩
  rw [restrict_incl]
  simp only [tpow_apply, dsum_apply, mm_apply]
  by_cases hS : S₁ = S₂ ∧ S₂ = S₃
  · rcases hS with ⟨rfl, rfl⟩
    let eS := ((eIn k S₁).symm.sumCongr (eOut k S₁).symm).trans (Equiv.sumCompl (· ∈ S₁.val))
    rw [← eS.prod_comp, Fintype.prod_sum_type]
    simp only [eS, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, fIn, fO, ((eIn k S₁).symm _).property,
      ((eOut k S₁).symm _).property, Subtype.coe_eta, Equiv.apply_symm_apply, ↓reduceDIte,
      rectMMExactBaseTensor_apply, rectMMBaseTensor, baseError, Polynomial.eval_zero, add_zero,
      Fintype.prod_ite_zero, Finset.prod_const_one, forall_and, ← funext_iff,
      EmbeddingLike.apply_eq_iff_eq, ite_zero_mul_ite_zero, mul_one, and_self, ↓reduceIte]
    grind
  · simp only [hS, ↓reduceIte]
    obtain ⟨t, h3, h12⟩ : ∃ t ∈ S₃.val, t ∉ S₁.val ∨ t ∉ S₂.val := by
      by_contra! hall
      have heq {S : SubsetK k} (h : S₃.val ⊆ S.val) : S = S₃ :=
        Subtype.ext (Finset.eq_of_subset_of_card_le h (S.property.trans S₃.property.symm).le).symm
      exact hS ⟨(heq fun t ht => (hall t ht).1).trans (heq fun t ht => (hall t ht).2).symm,
        heq fun t ht => (hall t ht).2⟩
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    by_cases h1 : t ∈ S₁.val <;> by_cases h2 : t ∈ S₂.val <;>
      simp [fIn, fO, h1, h2, h3, rectMMExactBaseTensor_apply, rectMMBaseTensor, baseError] at h12 ⊢

end TensorPower

/-! ### Elementary binomial peak, block-size arithmetic, and level selection -/

section Arithmetic

/-- The rectangular block dimension `M_k = Nat.sqrt ((10 * k).choose k) * 3 ^ (9 * k)`. -/
@[expose] def rectMMBlockSize (k : ℕ) : ℕ :=
  Nat.sqrt ((10 * k).choose k) * 3 ^ (9 * k)

/-- Explicit leading constant `176 * 10 ^ 10` in the general-`N` rank bound. -/
@[expose] def rectMMConst : ℕ := 176 * 10 ^ 10

@[simp] theorem rectMMBlockSize_zero : rectMMBlockSize 0 = 1 := by
  simp [rectMMBlockSize]

private theorem rectMMBlockSize_sq (k : ℕ) :
    (rectMMBlockSize k) ^ 2 = (Nat.sqrt ((10 * k).choose k)) ^ 2 * 9 ^ (9 * k) := by
  rw [rectMMBlockSize, mul_pow, ← pow_mul, show 9 * k * 2 = 2 * (9 * k) by ring, pow_mul]
  norm_num

private theorem choose_le_four_mul_sqrt_sq (k : ℕ) :
    (10 * k).choose k ≤ 4 * (Nat.sqrt ((10 * k).choose k)) ^ 2 := by
  have hs1 : 1 ≤ Nat.sqrt ((10 * k).choose k) := Nat.sqrt_pos.mpr (Nat.choose_pos (by omega))
  have hlt : (10 * k).choose k < (Nat.sqrt ((10 * k).choose k) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  nlinarith

/-- Lower bound relating `10 ^ (10 * k)` to `(rectMMBlockSize k) ^ 2`. -/
theorem ten_pow_le_rectMMBlockSize_sq (k : ℕ) :
    10 ^ (10 * k) ≤ (40 * k + 4) * (rectMMBlockSize k) ^ 2 := by
  rw [rectMMBlockSize_sq]
  exact (Cslib.add_one_pow_le_mul_choose_mul_pow 9 k).trans <|
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (choose_le_four_mul_sqrt_sq k))).trans_eq
      (by ring)

/-- Upper bound `rectMMBlockSize k ≤ 10 ^ (5 * k)`. -/
theorem rectMMBlockSize_le_ten_pow (k : ℕ) : rectMMBlockSize k ≤ 10 ^ (5 * k) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) ?_
  calc (rectMMBlockSize k) ^ 2
      ≤ (10 * k).choose k * 9 ^ (9 * k) :=
          (rectMMBlockSize_sq k).symm ▸ Nat.mul_le_mul_right _ (sq (Nat.sqrt _) ▸ Nat.sqrt_le _)
    _ ≤ 10 ^ (10 * k) := by
          simpa only [show 10 * k - k = 9 * k by omega] using
            Cslib.choose_mul_pow_le_add_one_pow 9 (10 * k) k
    _ = (10 ^ (5 * k)) ^ 2 := by rw [← pow_mul, show 5 * k * 2 = 10 * k by ring]

private theorem rectMMBlockSize_lt_four_pow {k : ℕ} (hk : 1 ≤ k) :
    rectMMBlockSize k < 4 ^ (9 * k) := by
  calc rectMMBlockSize k
      ≤ 10 ^ (5 * k) := rectMMBlockSize_le_ten_pow k
    _ < 4 ^ (9 * k) := by
        rw [pow_mul, pow_mul]
        exact Nat.pow_lt_pow_left (by decide) (by omega)

private theorem choose_succ_mul_nine_pow_le (k : ℕ) :
    (10 * (k + 1)).choose (k + 1) * 9 ^ (9 * (k + 1)) ≤
      (10 * k).choose k * 9 ^ (9 * k) * 10 ^ 10 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  rw [show 10 * (k + 1) = 10 + 10 * k by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose 10 i * (10 * k).choose j),
    Finset.sum_mul, ← Finset.sum_subset (Finset.inter_subset_left (s₂ := range 11))
      (fun j hj hnot => by
        simp only [mem_inter, mem_range] at hj hnot
        simp [Nat.choose_eq_zero_of_lt (show 10 < j by omega)])]
  calc ∑ j ∈ range (k + 2) ∩ range 11,
        Nat.choose 10 j * (10 * k).choose (k + 1 - j) * 9 ^ (9 * (k + 1))
      ≤ ∑ j ∈ range (k + 2) ∩ range 11,
        (10 * k).choose k * 9 ^ (9 * k) * (Nat.choose 10 j * 9 ^ (10 - j)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [mem_inter, mem_range] at hj
          rw [show 9 * (k + 1) = (10 * k - (k + 1 - j)) + (10 - j) by omega, pow_add]
          convert Nat.mul_le_mul_right (Nat.choose 10 j * 9 ^ (10 - j))
            (Cslib.choose_mul_pow_le_peak 9 k (k + 1 - j)) using 1
          ring
    _ ≤ ∑ j ∈ range 11, (10 * k).choose k * 9 ^ (9 * k) * (Nat.choose 10 j * 9 ^ (10 - j)) :=
          Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ = (10 * k).choose k * 9 ^ (9 * k) * 10 ^ 10 := by
          rw [← Finset.mul_sum]
          refine congrArg _ ?_
          simpa [mul_comm (9 ^ _)] using (add_pow (1 : ℕ) 9 10).symm

private theorem rectMMBlockSize_succ_le (k : ℕ) :
    rectMMBlockSize (k + 1) ≤ 2 * 10 ^ 5 * rectMMBlockSize k := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) ?_
  have h4 := choose_le_four_mul_sqrt_sq k
  calc (rectMMBlockSize (k + 1)) ^ 2
      ≤ (10 * (k + 1)).choose (k + 1) * 9 ^ (9 * (k + 1)) :=
        (rectMMBlockSize_sq _).symm ▸ Nat.mul_le_mul_right _ (sq (Nat.sqrt _) ▸ Nat.sqrt_le _)
    _ ≤ (10 * k).choose k * 9 ^ (9 * k) * 10 ^ 10 := choose_succ_mul_nine_pow_le k
    _ ≤ 4 * (Nat.sqrt ((10 * k).choose k)) ^ 2 * 9 ^ (9 * k) * 10 ^ 10 := by gcongr
    _ = (2 * 10 ^ 5 * rectMMBlockSize k) ^ 2 := by
          rw [mul_pow, rectMMBlockSize_sq]
          ring

private theorem two_pow_thirteen_mul_le_rectMMBlockSize (k : ℕ) :
    2 ^ (13 * k) ≤ rectMMBlockSize k := by
  cases k with
  | zero => simp
  | succ k =>
      refine le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) ?_
      refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 100 ^ (k + 1))
      have h44 : 40 * (k + 1) + 4 ≤ 100 ^ (k + 1) := by
        have : k + 1 ≤ 100 ^ k := Nat.lt_pow_self (by decide)
        rw [pow_succ']
        omega
      calc 100 ^ (k + 1) * (2 ^ (13 * (k + 1))) ^ 2
          = (100 * 2 ^ 26) ^ (k + 1) := by
              rw [← pow_mul, show 13 * (k + 1) * 2 = 26 * (k + 1) by ring, pow_mul, ← mul_pow]
        _ ≤ (10 ^ 10) ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
        _ ≤ (40 * (k + 1) + 4) * (rectMMBlockSize (k + 1)) ^ 2 :=
              pow_mul 10 10 (k + 1) ▸ ten_pow_le_rectMMBlockSize_sq (k + 1)
        _ ≤ 100 ^ (k + 1) * (rectMMBlockSize (k + 1)) ^ 2 := Nat.mul_le_mul_right _ h44

private theorem rectLevelFor_exists (n : ℕ) : ∃ k : ℕ, n ≤ rectMMBlockSize k :=
  ⟨n, Nat.lt_two_pow_self.le.trans <|
    (Nat.pow_le_pow_right (by decide) (by omega)).trans (two_pow_thirteen_mul_le_rectMMBlockSize n)⟩

/-- Least tensor-power level `k` such that `n ≤ rectMMBlockSize k`. -/
def rectLevelFor (n : ℕ) : ℕ :=
  Nat.find (rectLevelFor_exists n)

/-- `rectMMBlockSize (rectLevelFor n)` covers `n`. -/
theorem le_rectMMBlockSize_rectLevelFor (n : ℕ) : n ≤ rectMMBlockSize (rectLevelFor n) :=
  Nat.find_spec (rectLevelFor_exists n)

/-- Minimality of `rectLevelFor n`: every smaller level has block size strictly below `n`. -/
theorem rectMMBlockSize_lt_of_lt_rectLevelFor {n k : ℕ} (hk : k < rectLevelFor n) :
    rectMMBlockSize k < n :=
  Nat.lt_of_not_ge (Nat.find_min (rectLevelFor_exists n) hk)

/-- For `n ≤ 1`, the least covering level is `0`. -/
theorem rectLevelFor_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) : rectLevelFor n = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (rectLevelFor_exists n) (by simpa using hn))

private theorem one_le_rectLevelFor {n : ℕ} (hn : 2 ≤ n) : 1 ≤ rectLevelFor n := by
  grind [le_rectMMBlockSize_rectLevelFor n, rectMMBlockSize_zero]

/-- Consecutive-level padding bound: `rectMMBlockSize (rectLevelFor n) ≤ 2 * 10 ^ 5 * n`
whenever `1 ≤ n`. -/
theorem rectMMBlockSize_rectLevelFor_le {n : ℕ} (hn : 1 ≤ n) :
    rectMMBlockSize (rectLevelFor n) ≤ 2 * 10 ^ 5 * n := by
  rcases Nat.eq_zero_or_pos (rectLevelFor n) with h0 | hpos
  · rw [h0, rectMMBlockSize_zero]
    omega
  · have hpred := rectMMBlockSize_lt_of_lt_rectLevelFor (Nat.sub_lt hpos Nat.one_pos)
    rw [← Nat.sub_add_cancel hpos]
    exact (rectMMBlockSize_succ_le _).trans (Nat.mul_le_mul_left _ hpred.le)

/-- Logarithmic upper bound `rectLevelFor n ≤ Nat.log 2 n / 13 + 1` for all `n : ℕ`. -/
theorem rectLevelFor_le_log (n : ℕ) : rectLevelFor n ≤ Nat.log 2 n / 13 + 1 := by
  rcases Nat.eq_zero_or_pos (rectLevelFor n) with h0 | hpos
  · omega
  · have hpred := rectMMBlockSize_lt_of_lt_rectLevelFor (Nat.sub_lt hpos Nat.one_pos)
    have hlog : 13 * (rectLevelFor n - 1) ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide) ((two_pow_thirteen_mul_le_rectMMBlockSize _).trans hpred.le)
    omega

/-- Thin-dimension coverage: `Nat.nthRoot 9 n + 1 ≤ 4 ^ rectLevelFor n` whenever `2 ≤ n`. -/
theorem nthRoot_nine_add_one_le_four_pow_rectLevelFor {n : ℕ} (hn : 2 ≤ n) :
    Nat.nthRoot 9 n + 1 ≤ 4 ^ rectLevelFor n := by
  refine lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _) ?_
  calc (Nat.nthRoot 9 n) ^ 9 ≤ n := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
    _ ≤ rectMMBlockSize (rectLevelFor n) := le_rectMMBlockSize_rectLevelFor n
    _ < 4 ^ (9 * rectLevelFor n) := rectMMBlockSize_lt_four_pow (one_le_rectLevelFor hn)
    _ = (4 ^ rectLevelFor n) ^ 9 := by rw [← pow_mul, mul_comm]

end Arithmetic

/-! ### Ring-uniform rectangular matrix multiplication rank bounds -/

section RankBounds

variable {R : Type*} [CommRing R]

/-- Exact bilinear rank bound at block size `rectMMBlockSize k` over every commutative ring `R`. -/
theorem rank_mm_rectMMBlockSize (k : ℕ) :
    Rank (10 ^ (10 * k))
      (mm (R := R) (rectMMBlockSize k) (4 ^ k) (rectMMBlockSize k)) := by
  classical
  let s := Nat.sqrt ((10 * k).choose k)
  have hcard : Fintype.card (Fin (s * 1 * s)) ≤ Fintype.card (SubsetK k) := by
    rw [Fintype.card_fin, card_subsetK, mul_one]
    exact Nat.sqrt_le _
  exact ((rank_rectMMExactBaseTensor R).tpow (10 * k)).of_isRestriction <|
    (isRestriction_mm_of_eq rfl (one_mul _).symm rfl).trans <|
      (isRestriction_mm_mul_dsum s 1 s (3 ^ (9 * k)) (4 ^ k) (3 ^ (9 * k))).trans <|
        (isRestriction_dsum_const_of_card_le hcard _).trans (isRestriction_dsum_subsetK_tpow k)

/-- **Rectangular matrix multiplication rank bound (`ω(1, 1/9, 1) ≤ 2`):** over every commutative
ring `R` (including `ℤ` and `ZMod 2`) and every `N : ℕ`, `Tensor.mm N (Nat.nthRoot 9 N + 1) N`
has bilinear rank at most `rectMMConst * N ^ 2 * (Nat.log 2 N + 1)`. -/
theorem rank_mm_rect (N : ℕ) :
    Rank (rectMMConst * N ^ 2 * (Nat.log 2 N + 1))
      (mm (R := R) N (Nat.nthRoot 9 N + 1) N) := by
  rcases N with _ | _ | N
  · exact (rank_mm (R := R) 0 _ 0).mono (by simp)
  · have hroot : Nat.nthRoot 9 1 = 1 := Nat.nthRoot_eq_of_le_of_lt (by decide) (by decide)
    exact (rank_mm (R := R) 1 _ 1).mono (by simp [hroot, rectMMConst])
  · set k := rectLevelFor (N + 2)
    refine ((rank_mm_rectMMBlockSize (R := R) k).of_isRestriction
      (isRestriction_mm_of_le_rect (le_rectMMBlockSize_rectLevelFor (N + 2))
        (nthRoot_nine_add_one_le_four_pow_rectLevelFor (n := N + 2) (by omega))
        (le_rectMMBlockSize_rectLevelFor (N + 2)))).mono ?_
    have := rectLevelFor_le_log (N + 2)
    have hM := rectMMBlockSize_rectLevelFor_le (n := N + 2) (by omega)
    calc 10 ^ (10 * k)
        ≤ (40 * k + 4) * (rectMMBlockSize k) ^ 2 := ten_pow_le_rectMMBlockSize_sq k
      _ ≤ (44 * (Nat.log 2 (N + 2) + 1)) * (2 * 10 ^ 5 * (N + 2)) ^ 2 := by
            gcongr
            omega
      _ = rectMMConst * (N + 2) ^ 2 * (Nat.log 2 (N + 2) + 1) := by
            rw [rectMMConst]
            ring

/-- **Asymptotic rectangular matrix multiplication exponent `ω(1, 1/9, 1) ≤ 2`:** over every
commutative ring `R` and every `ε > 0`, for all sufficiently large `N`,
`Tensor.mm N (Nat.nthRoot 9 N + 1) N` admits a bilinear algorithm of rank at most
`N ^ (2 + ε)`. -/
theorem eventually_rank_mm_rect_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ r : ℕ, Rank r (mm (R := R) N (Nat.nthRoot 9 N + 1) N) ∧ (r : ℝ) ≤ (N : ℝ) ^ (2 + ε) := by
  have hconst_pos : (0 : ℝ) < rectMMConst := by norm_num [rectMMConst]
  filter_upwards [Nat.eventually_mul_log_add_pow_le_rpow one_lt_two 0 1 1 hconst_pos hε,
    Filter.eventually_ge_atTop 1] with N hlog hN1
  refine ⟨rectMMConst * N ^ 2 * (Nat.log 2 N + 1), rank_mm_rect N, ?_⟩
  simp only [Nat.add_zero, Nat.cast_one, pow_one] at hlog
  rw [Real.rpow_add (by exact_mod_cast hN1), Real.rpow_two]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, mul_left_comm, mul_assoc]
    using mul_le_mul_of_nonneg_left hlog (sq_nonneg (N : ℝ))

end RankBounds

end Cslib.Tensor
