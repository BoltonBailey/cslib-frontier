/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing.SchattenBounds
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
import CslibFrontier.Foundations.Data.Fin.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PSD Crossing-Rank Sandwich and Exact Saturation Witnesses

This module connects positive-semidefinite (PSD) partial-transpose crossing decompositions to the
bilinear sum-of-squares composition rank (`minBilinearSosRank`, after
[HrubesWigdersonYehudayoff2010], §1), and constructs explicit integer-Gram families that saturate
both the Frobenius and Schatten-`∞` crossing lower bounds:

* **Real and complex PSD-to-SoS sandwich**:
  - `minBilinearSosRank ℝ d ≤ 2 * minPsdCrossingRank ℝ d` and
    `minPsdCrossingRank ℝ d ≤ minBilinearSosRank ℝ d`,
  - `minBilinearSosRank ℝ d ≤ 4 * minPsdCrossingRank ℂ d` and
    `minPsdCrossingRank ℂ d ≤ minBilinearSosRank ℝ d`.
* **Unscaled integer PSD-to-SoS bound**:
  any unscaled integer outer-square crossing decomposition (`IsIntPsdCrossingDecomp d RA RB`)
  yields an integer bilinear sum-of-squares decomposition of size `RA + RB`, so
  `minBilinearSosRank ℤ d ≤ RA + RB`.
* **Exact saturation and tightness witnesses**:
  - `(2, 2; 1, 1)` saturates both Frobenius and Schatten-`∞` bounds and proves
    `minPsdCrossingRank 𝕜 2 = 1` and `minBilinearSosRank ℝ 2 = 2` (exact tightness of the real
    sandwich factor `2`),
  - Quaternion `(4, 4; 4, 4)` saturates both bounds with `frobSq X + frobSq Y = 32`,
  - Koszul `(4, 6; 4, 4)` saturates both bounds with `frobSq X + frobSq Y = 72`.

## Main definitions

* `Cslib.Matrix.PartialTransposeCrossing.IsBilinearSosDecomp`,
  `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank`: bilinear sum-of-squares composition
  predicate and minimum rank `σ_R(d)`.
* `Cslib.Matrix.PartialTransposeCrossing.IsPsdCrossingDecomp`,
  `Cslib.Matrix.PartialTransposeCrossing.minPsdCrossingRank`: PSD partial-transpose crossing
  decomposition predicate and minimum symmetric rank `R_𝕜^{PSD}(d, d)`.
* `Cslib.Matrix.PartialTransposeCrossing.IsIntPsdCrossingDecomp`: unscaled integer outer-square
  crossing decomposition predicate.
* `Cslib.Matrix.PartialTransposeCrossing.IsCrossingSaturation`: bundled PSD, rank, Frobenius, and
  operator-norm saturation predicate for concrete crossing pairs `(X, Y)`.

## Main results

* `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank_le_two_mul_minPsdCrossingRank_real`,
  `Cslib.Matrix.PartialTransposeCrossing.minPsdCrossingRank_real_le_minBilinearSosRank`:
  real PSD crossing sandwich.
* `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank_le_four_mul_minPsdCrossingRank_complex`,
  `Cslib.Matrix.PartialTransposeCrossing.minPsdCrossingRank_complex_le_minBilinearSosRank`:
  complex PSD crossing sandwich.
* `Cslib.Matrix.PartialTransposeCrossing.isBilinearSosDecomp_of_isIntPsdCrossingDecomp`,
  `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank_int_le_of_isIntPsdCrossingDecomp`:
  unscaled integer PSD-to-SoS bounds.
* `Cslib.Matrix.PartialTransposeCrossing.witnessTwoTwo_saturation`,
  `Cslib.Matrix.PartialTransposeCrossing.minPsdCrossingRank_two`,
  `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank_real_two`,
  `Cslib.Matrix.PartialTransposeCrossing.witnessQuat_saturation`,
  `Cslib.Matrix.PartialTransposeCrossing.witnessKoszul46_saturation`:
  exact saturation witnesses and rank-2 tightness evaluations.

## Implementation notes

The PSD-to-SoS direction spectral-decomposes each rank-`≤ R` PSD matrix via
`exists_psd_sum_vecMulVec_of_rank_le` (reusing `Fin.sum_pad_zero` from
`CslibFrontier.Foundations.Data.Fin.Prefix`) and reduces both the real and complex cases (taking
real and imaginary parts) to the ring-level identity
`isBilinearSosDecomp_of_sum_outer_eq_one`. The reverse SoS-to-PSD direction polarizes the
polynomial identity on basis vectors and pairwise sums, while all three concrete witnesses share
`scaledOrthogonalOuterSum` and `IsCrossingSaturation`.

## References

* [P. Hrubeš, A. Wigderson, and A. Yehudayoff, *Non-commutative Circuits and the Sum-of-Squares
  Problem*][HrubesWigdersonYehudayoff2010], §1
-/

public section

namespace Cslib.Matrix.PartialTransposeCrossing

open Finset
open scoped BigOperators ComplexOrder _root_.Matrix

/-! ### Section 1: Bilinear sum-of-squares and PSD crossing rank -/

section PsdSandwich

/-- A bilinear sum-of-squares composition identity of size `s` over `R`:
`(∑ i, X_i ^ 2) * (∑ j, Y_j ^ 2) = ∑ k < s, (∑ i, ∑ j, A k i j * X_i * Y_j) ^ 2`
in `MvPolynomial (Fin d ⊕ Fin d) R`. -/
@[expose] def IsBilinearSosDecomp (R : Type*) [CommRing R] (d s : ℕ) : Prop :=
  ∃ A : Fin s → Matrix (Fin d) (Fin d) R,
    (∑ i : Fin d, MvPolynomial.X (Sum.inl i) ^ 2) *
      (∑ j : Fin d, MvPolynomial.X (Sum.inr j) ^ 2) =
    ∑ k : Fin s,
      (∑ i : Fin d, ∑ j : Fin d,
        MvPolynomial.C (A k i j) * MvPolynomial.X (Sum.inl i) *
          MvPolynomial.X (Sum.inr j)) ^ 2

/-- Every dimension `d` admits the trivial bilinear sum-of-squares decomposition of size `d * d`. -/
theorem isBilinearSosDecomp_mul_self (R : Type*) [CommRing R] (d : ℕ) :
    IsBilinearSosDecomp R d (d * d) := by
  let e : Fin (d * d) ≃ Fin d × Fin d := finProdFinEquiv.symm
  refine ⟨fun k => Matrix.single (e k).1 (e k).2 1, ?_⟩
  have hterm : ∀ k : Fin (d * d),
      (∑ i : Fin d, ∑ j : Fin d,
        MvPolynomial.C (Matrix.single (e k).1 (e k).2 (1 : R) i j) *
          MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)) =
      MvPolynomial.X (Sum.inl (e k).1) * MvPolynomial.X (Sum.inr (e k).2) := fun k => by
    simp [Matrix.single_apply, ite_and, apply_ite MvPolynomial.C, ite_mul]
  simp only [hterm]
  rw [Equiv.sum_comp e (fun p : Fin d × Fin d =>
    ((MvPolynomial.X (Sum.inl p.1) : MvPolynomial (Fin d ⊕ Fin d) R) *
      MvPolynomial.X (Sum.inr p.2)) ^ 2), Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Minimum bilinear sum-of-squares composition size `σ_R(d)`. -/
@[expose] noncomputable def minBilinearSosRank (R : Type*) [CommRing R] (d : ℕ) : ℕ :=
  open Classical in
  Nat.find (p := fun s => IsBilinearSosDecomp R d s) ⟨d * d, isBilinearSosDecomp_mul_self R d⟩

theorem minBilinearSosRank_spec (R : Type*) [CommRing R] (d : ℕ) :
    IsBilinearSosDecomp R d (minBilinearSosRank R d) :=
  open Classical in
  Nat.find_spec (p := fun s => IsBilinearSosDecomp R d s) ⟨d * d, isBilinearSosDecomp_mul_self R d⟩

theorem minBilinearSosRank_le {R : Type*} [CommRing R] {d s : ℕ}
    (h : IsBilinearSosDecomp R d s) : minBilinearSosRank R d ≤ s :=
  open Classical in
  Nat.find_min' (p := fun s => IsBilinearSosDecomp R d s)
    ⟨d * d, isBilinearSosDecomp_mul_self R d⟩ h

/-- Existence of a positive-semidefinite partial-transpose crossing decomposition
`X + partialTransposeRight Y = 1` with `X, Y` PSD and `X.rank ≤ RA`, `Y.rank ≤ RB`. -/
@[expose] def IsPsdCrossingDecomp (𝕜 : Type*) [RCLike 𝕜] (dX dY RA RB : ℕ) : Prop :=
  ∃ X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜,
    X.PosSemidef ∧ Y.PosSemidef ∧ X.rank ≤ RA ∧ Y.rank ≤ RB ∧
      X + partialTransposeRight Y = 1

/-- Trivial PSD crossing decomposition `X = 1`, `Y = 0` of rank at most `d * d`. -/
theorem isPsdCrossingDecomp_mul_self (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    IsPsdCrossingDecomp 𝕜 d d (d * d) (d * d) := by
  refine ⟨1, 0, Matrix.PosSemidef.one, Matrix.PosSemidef.zero, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin] using
      Matrix.rank_le_card_width (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) 𝕜)
  · simp only [Matrix.rank_zero, Nat.zero_le]
  · simp only [partialTransposeRight_zero, add_zero]

/-- Minimum symmetric PSD crossing rank `R_𝕜^{PSD}(d, d)`. -/
@[expose] noncomputable def minPsdCrossingRank (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : ℕ :=
  open Classical in
  Nat.find (p := fun R => IsPsdCrossingDecomp 𝕜 d d R R) ⟨d * d, isPsdCrossingDecomp_mul_self 𝕜 d⟩

theorem minPsdCrossingRank_spec (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    IsPsdCrossingDecomp 𝕜 d d (minPsdCrossingRank 𝕜 d) (minPsdCrossingRank 𝕜 d) :=
  open Classical in
  Nat.find_spec (p := fun R => IsPsdCrossingDecomp 𝕜 d d R R)
    ⟨d * d, isPsdCrossingDecomp_mul_self 𝕜 d⟩

theorem minPsdCrossingRank_le {𝕜 : Type*} [RCLike 𝕜] {d R : ℕ}
    (h : IsPsdCrossingDecomp 𝕜 d d R R) : minPsdCrossingRank 𝕜 d ≤ R :=
  open Classical in
  Nat.find_min' (p := fun R => IsPsdCrossingDecomp 𝕜 d d R R)
    ⟨d * d, isPsdCrossingDecomp_mul_self 𝕜 d⟩ h

/-- Unscaled integer outer-square crossing decomposition:
`∑_{α < RA} u_α u_αᵀ + (∑_{β < RB} p_β p_βᵀ)^{T₂} = 1` with `u_α, p_β : (Fin d × Fin d) → ℤ`.
This unscaled `ℤ`-Gram predicate is strictly narrower than arbitrary integer-entry or
rational-scaled integer PSD splits (such as `witnessQuat`). -/
@[expose] def IsIntPsdCrossingDecomp (d RA RB : ℕ) : Prop :=
  ∃ (u : Fin RA → (Fin d × Fin d) → ℤ) (p : Fin RB → (Fin d × Fin d) → ℤ),
    (∑ α : Fin RA, Matrix.vecMulVec (u α) (u α)) +
      partialTransposeRight (∑ β : Fin RB, Matrix.vecMulVec (p β) (p β)) = 1

/-- Any PSD matrix `A` over `ℝ` or `ℂ` of rank at most `R` decomposes as a sum of `R` rank-one
PSD outer products `vecMulVec (u α) (star (u α))`. -/
private theorem exists_psd_sum_vecMulVec_of_rank_le {ι 𝕜 : Type*} [Finite ι]
    [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) {R : ℕ} (hR : A.rank ≤ R) :
    ∃ u : Fin R → ι → 𝕜, A = ∑ α : Fin R, Matrix.vecMulVec (u α) (star (u α)) := by
  classical
  cases nonempty_fintype ι
  set hH := hA.isHermitian
  set S := {i : ι // hH.eigenvalues i ≠ 0}
  set e : Fin A.rank ≃ S :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hH.rank_eq_card_non_zero_eigs])).symm
  set u : Fin R → ι → 𝕜 := fun α p =>
    if hα : (α : ℕ) < A.rank then
      ((Real.sqrt (hH.eigenvalues (e ⟨α.val, hα⟩).val) : ℝ) : 𝕜) *
        hH.eigenvectorUnitary p (e ⟨α.val, hα⟩).val
    else 0
  refine ⟨u, ?_⟩
  ext p q
  let term : ι → 𝕜 := fun i =>
    hH.eigenvectorUnitary p i * ((hH.eigenvalues i : ℝ) : 𝕜) * star (hH.eigenvectorUnitary q i)
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    Pi.star_apply]
  have hrhs : ∀ α : Fin R, u α p * star (u α q) =
      if hα : (α : ℕ) < A.rank then term (e ⟨α.val, hα⟩).val else 0 := fun α => by
    split_ifs with hα
    · simp only [u, hα, ↓reduceDIte, RCLike.star_def, map_mul, RCLike.conj_ofReal, term]
      rw [mul_mul_mul_comm, ← RCLike.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg _)]
      ring
    · simp [u, hα]
  simp only [hrhs, Fin.sum_pad_zero hR (fun k : Fin A.rank => term (e k).val),
    Equiv.sum_comp e (fun x : S => term x.val)]
  rw [← Finset.sum_subtype (Finset.univ.filter fun i : ι => hH.eigenvalues i ≠ 0)
      (fun _ => by simp) term]
  symm
  rw [← Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi => by
    have h0 : hH.eigenvalues i = 0 :=
      not_not.mp fun hne => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [h0]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal]
  rfl

/-- Core polynomial-sum identity: if
`∑ α, u α (i,j) * u α (i',j') + ∑ β, p β (i,j') * p β (i',j) = δ_{i,i'} δ_{j,j'}`
over a commutative ring `R`, then `IsBilinearSosDecomp R d (RA + RB)` holds. -/
private theorem isBilinearSosDecomp_of_sum_outer_eq_one {R : Type*} [CommRing R]
    {d RA RB : ℕ} (u : Fin RA → (Fin d × Fin d) → R) (p : Fin RB → (Fin d × Fin d) → R)
    (hEq : (∑ α : Fin RA, Matrix.vecMulVec (u α) (u α)) +
      partialTransposeRight (∑ β : Fin RB, Matrix.vecMulVec (p β) (p β)) = 1) :
    IsBilinearSosDecomp R d (RA + RB) := by
  let A : Fin (RA + RB) → Matrix (Fin d) (Fin d) R :=
    Fin.addCases (fun α => Matrix.of fun i j => u α (i, j))
      (fun β => Matrix.of fun i j => p β (i, j))
  refine ⟨A, ?_⟩
  let X : Fin d → MvPolynomial (Fin d ⊕ Fin d) R := fun i => MvPolynomial.X (Sum.inl i)
  let Y : Fin d → MvPolynomial (Fin d ⊕ Fin d) R := fun j => MvPolynomial.X (Sum.inr j)
  let ePT : ((Fin d × Fin d) × (Fin d × Fin d)) ≃ ((Fin d × Fin d) × (Fin d × Fin d)) :=
    ⟨fun q => ((q.1.1, q.2.2), (q.2.1, q.1.2)), fun q => ((q.1.1, q.2.2), (q.2.1, q.1.2)),
      fun _ => rfl, fun _ => rfl⟩
  have hsq : ∀ w : Fin d × Fin d → R,
      (∑ i : Fin d, ∑ j : Fin d, MvPolynomial.C (w (i, j)) * X i * Y j) ^ 2 =
      ∑ q : (Fin d × Fin d) × (Fin d × Fin d),
        MvPolynomial.C (w q.1 * w q.2) * (X q.1.1 * X q.2.1 * Y q.1.2 * Y q.2.2) := fun w => by
    simp only [sq, ← Fintype.sum_prod_type', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [map_mul]
    ring
  have hpt : ∀ w : Fin d × Fin d → R,
      (∑ i : Fin d, ∑ j : Fin d, MvPolynomial.C (w (i, j)) * X i * Y j) ^ 2 =
      ∑ q : (Fin d × Fin d) × (Fin d × Fin d),
        MvPolynomial.C (w (q.1.1, q.2.2) * w (q.2.1, q.1.2)) *
          (X q.1.1 * X q.2.1 * Y q.1.2 * Y q.2.2) := fun w => by
    rw [hsq w, ← Equiv.sum_comp ePT]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [ePT, Equiv.coe_fn_mk]
    ring
  rw [Fin.sum_univ_add]
  simp only [A, Fin.addCases_left, Fin.addCases_right, Matrix.of_apply]
  change _ = (∑ α : Fin RA,
      (∑ i : Fin d, ∑ j : Fin d, MvPolynomial.C (u α (i, j)) * X i * Y j) ^ 2) +
    ∑ β : Fin RB, (∑ i : Fin d, ∑ j : Fin d, MvPolynomial.C (p β (i, j)) * X i * Y j) ^ 2
  simp_rw [hsq (u _), hpt (p _)]
  rw [congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm, ← Finset.sum_add_distrib]
  have hcomb : ∀ q : (Fin d × Fin d) × (Fin d × Fin d),
      (∑ α : Fin RA, MvPolynomial.C (u α q.1 * u α q.2) * (X q.1.1 * X q.2.1 * Y q.1.2 * Y q.2.2)) +
      (∑ β : Fin RB, MvPolynomial.C (p β (q.1.1, q.2.2) * p β (q.2.1, q.1.2)) *
        (X q.1.1 * X q.2.1 * Y q.1.2 * Y q.2.2)) =
      if q.1 = q.2 then X q.1.1 ^ 2 * Y q.1.2 ^ 2 else 0 := fun q => by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← map_sum, ← map_sum, ← map_add]
    have hq := congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) R => M q.1 q.2) hEq
    simp only [Matrix.add_apply, partialTransposeRight_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply] at hq
    rw [hq]
    split_ifs with hqeq
    · rw [hqeq, map_one, one_mul]
      ring
    · rw [map_zero, zero_mul]
  simp only [hcomb, Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Real PSD-to-SoS bound**: any real PSD crossing decomposition of ranks `(RA, RB)` yields a
real bilinear sum-of-squares decomposition of size `RA + RB`. -/
theorem isBilinearSosDecomp_of_isPsdCrossingDecomp_real {d RA RB : ℕ}
    (h : IsPsdCrossingDecomp ℝ d d RA RB) : IsBilinearSosDecomp ℝ d (RA + RB) := by
  obtain ⟨X, Y, hXpsd, hYpsd, hXrk, hYrk, hEq⟩ := h
  obtain ⟨u, rfl⟩ := exists_psd_sum_vecMulVec_of_rank_le hXpsd hXrk
  obtain ⟨p, rfl⟩ := exists_psd_sum_vecMulVec_of_rank_le hYpsd hYrk
  simp only [star_trivial] at hEq
  exact isBilinearSosDecomp_of_sum_outer_eq_one u p hEq

/-- **Complex PSD-to-real-SoS bound**: any complex PSD crossing decomposition of ranks `(RA, RB)`
yields a real bilinear sum-of-squares decomposition of size `2 * (RA + RB)`. -/
theorem isBilinearSosDecomp_of_isPsdCrossingDecomp_complex {d RA RB : ℕ}
    (h : IsPsdCrossingDecomp ℂ d d RA RB) : IsBilinearSosDecomp ℝ d (2 * (RA + RB)) := by
  obtain ⟨X, Y, hXpsd, hYpsd, hXrk, hYrk, hEq⟩ := h
  obtain ⟨u, rfl⟩ := exists_psd_sum_vecMulVec_of_rank_le hXpsd hXrk
  obtain ⟨p, rfl⟩ := exists_psd_sum_vecMulVec_of_rank_le hYpsd hYrk
  let uR : Fin (RA + RA) → (Fin d × Fin d) → ℝ :=
    Fin.addCases (fun α x => (u α x).re) (fun α x => (u α x).im)
  let pR : Fin (RB + RB) → (Fin d × Fin d) → ℝ :=
    Fin.addCases (fun β x => (p β x).re) (fun β x => (p β x).im)
  have hEqR : (∑ α : Fin (RA + RA), Matrix.vecMulVec (uR α) (uR α)) +
      partialTransposeRight (∑ β : Fin (RB + RB), Matrix.vecMulVec (pR β) (pR β)) = 1 := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    have hre := congrArg
      (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ => (M (i, j) (i', j')).re) hEq
    simp only [Matrix.add_apply, partialTransposeRight_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.add_re, Complex.re_sum,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
      Matrix.one_apply, Prod.mk.injEq, Fin.sum_univ_add, uR, pR, Fin.addCases_left,
      Fin.addCases_right, ← Finset.sum_add_distrib] at hre ⊢
    rw [hre]
    split_ifs <;> simp
  have hsos := isBilinearSosDecomp_of_sum_outer_eq_one uR pR hEqR
  rwa [show (RA + RA) + (RB + RB) = 2 * (RA + RB) by omega] at hsos

/-- Polarization of a real bilinear sum-of-squares identity by evaluating at standard basis
vectors and their pairwise sums. -/
private theorem bilinearSos_polarization_entry {d s : ℕ}
    {A : Fin s → Matrix (Fin d) (Fin d) ℝ}
    (h : (∑ i : Fin d, MvPolynomial.X (Sum.inl i) ^ 2) *
        (∑ j : Fin d, MvPolynomial.X (Sum.inr j) ^ 2) =
      ∑ k : Fin s,
        (∑ i : Fin d, ∑ j : Fin d,
          MvPolynomial.C (A k i j) * MvPolynomial.X (Sum.inl i) *
            MvPolynomial.X (Sum.inr j)) ^ 2)
    (i i' j j' : Fin d) :
    (1 / 2 : ℝ) * ((∑ k : Fin s, A k i j * A k i' j') +
        (∑ k : Fin s, A k i j' * A k i' j)) =
      if i = i' ∧ j = j' then 1 else 0 := by
  let e : Fin d → Fin d → ℝ := fun a => Pi.single a (1 : ℝ)
  have heval : ∀ (s₁ s₂ : ℝ),
      (∑ c : Fin d, (e i c + s₁ * e i' c) ^ 2) * (∑ g : Fin d, (e j g + s₂ * e j' g) ^ 2) =
        ∑ k : Fin s, (A k i j + s₂ * A k i j' + s₁ * A k i' j + s₁ * s₂ * A k i' j') ^ 2 := by
    intro s₁ s₂
    have hv := congrArg (MvPolynomial.eval
      (Sum.elim (fun c => e i c + s₁ * e i' c) (fun g => e j g + s₂ * e j' g))) h
    simp only [map_mul, map_sum, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Sum.elim_inl, Sum.elim_inr] at hv
    refine hv.trans (Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) ?_)
    have hexp : ∀ c g : Fin d,
        A k c g * (e i c + s₁ * e i' c) * (e j g + s₂ * e j' g) =
          (A k c g * e i c * e j g + s₂ * (A k c g * e i c * e j' g)) +
          (s₁ * (A k c g * e i' c * e j g) + s₁ * s₂ * (A k c g * e i' c * e j' g)) :=
      fun c g => by ring
    simp_rw [hexp]
    simp only [Finset.sum_add_distrib, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hdiff : ∀ a b : Fin d,
      (∑ c : Fin d, (e a c + 1 * e b c) ^ 2) - (∑ c : Fin d, (e a c + (-1) * e b c) ^ 2) =
        if a = b then 4 else 0 := fun a b => by
    rw [← Finset.sum_sub_distrib]
    have h4 : ∀ c : Fin d, (e a c + 1 * e b c) ^ 2 - (e a c + (-1) * e b c) ^ 2 =
        4 * (e a c * e b c) := fun c => by ring
    simp_rw [h4]
    simp only [e, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, eq_comm (a := b)]
  have h11 := heval 1 1
  have h1m := heval 1 (-1)
  have hm1 := heval (-1) 1
  have hmm := heval (-1) (-1)
  have hcomb :
      ((∑ c : Fin d, (e i c + 1 * e i' c) ^ 2) - (∑ c : Fin d, (e i c + (-1) * e i' c) ^ 2)) *
      ((∑ g : Fin d, (e j g + 1 * e j' g) ^ 2) - (∑ g : Fin d, (e j g + (-1) * e j' g) ^ 2)) =
      8 * ((∑ k : Fin s, A k i j * A k i' j') + (∑ k : Fin s, A k i j' * A k i' j)) := by
    have hlin :
        ((∑ c : Fin d, (e i c + 1 * e i' c) ^ 2) - (∑ c : Fin d, (e i c + (-1) * e i' c) ^ 2)) *
        ((∑ g : Fin d, (e j g + 1 * e j' g) ^ 2) - (∑ g : Fin d, (e j g + (-1) * e j' g) ^ 2)) =
        (∑ k : Fin s, (A k i j + 1 * A k i j' + 1 * A k i' j + 1 * 1 * A k i' j') ^ 2) -
        (∑ k : Fin s, (A k i j + (-1) * A k i j' + 1 * A k i' j + 1 * (-1) * A k i' j') ^ 2) -
        (∑ k : Fin s, (A k i j + 1 * A k i j' + (-1) * A k i' j + (-1) * 1 * A k i' j') ^ 2) +
        (∑ k : Fin s,
          (A k i j + (-1) * A k i j' + (-1) * A k i' j + (-1) * (-1) * A k i' j') ^ 2) := by
      linarith
    rw [hlin, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hdiff i i', hdiff j j'] at hcomb
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp only [hi, hj, ↓reduceIte, and_self, and_false, false_and] at hcomb ⊢ <;> linarith

/-- **SoS-to-PSD bound (over both `ℝ` and `ℂ`)**: any real bilinear sum-of-squares decomposition
of size `s` yields a symmetric PSD crossing decomposition of ranks `(s, s)` over `[RCLike 𝕜]`. -/
theorem isPsdCrossingDecomp_of_isBilinearSosDecomp_real (𝕜 : Type*) [RCLike 𝕜] {d s : ℕ}
    (h : IsBilinearSosDecomp ℝ d s) : IsPsdCrossingDecomp 𝕜 d d s s := by
  obtain ⟨A, hA⟩ := h
  let C : Matrix (Fin d × Fin d) (Fin s) 𝕜 :=
    Matrix.of fun p k => ((Real.sqrt (1 / 2) * A k p.1 p.2 : ℝ) : 𝕜)
  let X : Matrix (Fin d × Fin d) (Fin d × Fin d) 𝕜 := C * Cᴴ
  have hXrk : X.rank ≤ s := (Matrix.rank_mul_le_left C Cᴴ).trans
    (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width C)
  have hXentry : ∀ p q : Fin d × Fin d,
      X p q = (((1 / 2 : ℝ) * ∑ k : Fin s, A k p.1 p.2 * A k q.1 q.2 : ℝ) : 𝕜) := fun p q => by
    simp only [X, C, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      RCLike.star_def, map_mul, RCLike.conj_ofReal, RCLike.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_mul_mul_comm, ← RCLike.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  refine ⟨X, X, Matrix.posSemidef_self_mul_conjTranspose C,
    Matrix.posSemidef_self_mul_conjTranspose C, hXrk, hXrk, ?_⟩
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [Matrix.add_apply, partialTransposeRight_apply, hXentry, hXentry, Matrix.one_apply,
    ← RCLike.ofReal_add, ← mul_add]
  simp only [Prod.mk.injEq, bilinearSos_polarization_entry hA i i' j j']
  split_ifs <;> simp

/-- **Real PSD sandwich (lower bound)**: `σ_ℝ(d) ≤ 2 * R_ℝ^{PSD}(d, d)`. -/
theorem minBilinearSosRank_le_two_mul_minPsdCrossingRank_real (d : ℕ) :
    minBilinearSosRank ℝ d ≤ 2 * minPsdCrossingRank ℝ d := by
  have h := isBilinearSosDecomp_of_isPsdCrossingDecomp_real (minPsdCrossingRank_spec ℝ d)
  rw [← two_mul] at h
  exact minBilinearSosRank_le h

/-- **Real PSD sandwich (upper bound)**: `R_ℝ^{PSD}(d, d) ≤ σ_ℝ(d)`. -/
theorem minPsdCrossingRank_real_le_minBilinearSosRank (d : ℕ) :
    minPsdCrossingRank ℝ d ≤ minBilinearSosRank ℝ d :=
  minPsdCrossingRank_le (isPsdCrossingDecomp_of_isBilinearSosDecomp_real ℝ
    (minBilinearSosRank_spec ℝ d))

/-- **Complex PSD sandwich (lower bound)**: `σ_ℝ(d) ≤ 4 * R_ℂ^{PSD}(d, d)`. -/
theorem minBilinearSosRank_le_four_mul_minPsdCrossingRank_complex (d : ℕ) :
    minBilinearSosRank ℝ d ≤ 4 * minPsdCrossingRank ℂ d := by
  have h := isBilinearSosDecomp_of_isPsdCrossingDecomp_complex (minPsdCrossingRank_spec ℂ d)
  rw [show 2 * (minPsdCrossingRank ℂ d + minPsdCrossingRank ℂ d) = 4 * minPsdCrossingRank ℂ d by
    omega] at h
  exact minBilinearSosRank_le h

/-- **Complex PSD sandwich (upper bound)**: `R_ℂ^{PSD}(d, d) ≤ σ_ℝ(d)`. -/
theorem minPsdCrossingRank_complex_le_minBilinearSosRank (d : ℕ) :
    minPsdCrossingRank ℂ d ≤ minBilinearSosRank ℝ d :=
  minPsdCrossingRank_le (isPsdCrossingDecomp_of_isBilinearSosDecomp_real ℂ
    (minBilinearSosRank_spec ℝ d))

/-- **Unscaled integer PSD-to-SoS bound**: any unscaled integer outer-square crossing
decomposition `∑ u_α u_αᵀ + (∑ p_β p_βᵀ)^{T₂} = 1` of ranks `(RA, RB)` yields an integer
bilinear sum-of-squares decomposition of size `RA + RB`. -/
theorem isBilinearSosDecomp_of_isIntPsdCrossingDecomp {d RA RB : ℕ}
    (h : IsIntPsdCrossingDecomp d RA RB) : IsBilinearSosDecomp ℤ d (RA + RB) := by
  obtain ⟨u, p, hEq⟩ := h
  exact isBilinearSosDecomp_of_sum_outer_eq_one u p hEq

/-- Any unscaled integer outer-square crossing decomposition of ranks `(RA, RB)` satisfies
`minBilinearSosRank ℤ d ≤ RA + RB`. -/
theorem minBilinearSosRank_int_le_of_isIntPsdCrossingDecomp {d RA RB : ℕ}
    (h : IsIntPsdCrossingDecomp d RA RB) : minBilinearSosRank ℤ d ≤ RA + RB :=
  minBilinearSosRank_le (isBilinearSosDecomp_of_isIntPsdCrossingDecomp h)

end PsdSandwich

/-! ### Section 2: Concrete saturation and tightness witnesses -/

section Witnesses

section SaturationSpec

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Exact PSD, rank, Frobenius, and operator-norm (Schatten-`∞`) saturation specification for a
crossing pair `(X, Y)` on a finite index type `ι` with ranks `(RA, RB)`. -/
structure IsCrossingSaturation (X Y : Matrix ι ι 𝕜) (RA RB : ℕ) (fX fY oX oY : ℝ) : Prop where
  /-- First-cut matrix `X` is positive semidefinite. -/
  posSemidef_left : X.PosSemidef
  /-- Second-cut matrix `Y` is positive semidefinite. -/
  posSemidef_right : Y.PosSemidef
  /-- `X` has exact matrix rank `RA`. -/
  rank_left : X.rank = RA
  /-- `Y` has exact matrix rank `RB`. -/
  rank_right : Y.rank = RB
  /-- Exact squared Frobenius norm of `X`. -/
  frobSq_left : frobSq X = fX
  /-- Exact squared Frobenius norm of `Y`. -/
  frobSq_right : frobSq Y = fY
  /-- Exact Euclidean operator norm of `X`. -/
  opNorm_left : opNorm X = oX
  /-- Exact Euclidean operator norm of `Y`. -/
  opNorm_right : opNorm Y = oY
  /-- Exact equality in the Frobenius lower bound
  `|ι| ^ 2 = (RA + RB) * (frobSq X + frobSq Y)`. -/
  frob_bound_eq : ((Fintype.card ι : ℕ) : ℝ) ^ 2 = ((RA + RB : ℕ) : ℝ) * (frobSq X + frobSq Y)
  /-- Exact equality in the Schatten-`∞` lower bound
  `|ι| = max RA RB * (opNorm X + opNorm Y)`. -/
  opNorm_bound_eq : ((Fintype.card ι : ℕ) : ℝ) = (max RA RB : ℝ) * (opNorm X + opNorm Y)

/-- Assemble an `IsCrossingSaturation` certificate directly from integer pairwise-orthogonality
certificates for both cuts by lifting to `[RCLike 𝕜]` and applying
`scaledOrthogonalOuterSum_props`. -/
private theorem isCrossingSaturation_of_intOrth
    {RA RB : ℕ} {s : ℝ} {cX cY : ℤ} {fX fY oX oY : ℝ}
    (hs : 0 < s) (hcX : 0 < (cX : ℝ)) (hcY : 0 < (cY : ℝ)) (hRA : 0 < RA) (hRB : 0 < RB)
    (vX : Fin RA → ι → ℤ) (vY : Fin RB → ι → ℤ)
    (horthX : ∀ a b : Fin RA, ∑ x : ι, vX a x * vX b x = if a = b then cX else 0)
    (horthY : ∀ a b : Fin RB, ∑ x : ι, vY a x * vY b x = if a = b then cY else 0)
    (hfX : (RA : ℝ) * (s * (cX : ℝ)) ^ 2 = fX) (hfY : (RB : ℝ) * (s * (cY : ℝ)) ^ 2 = fY)
    (hoX : s * (cX : ℝ) = oX) (hoY : s * (cY : ℝ) = oY)
    (hFrob : ((Fintype.card ι : ℕ) : ℝ) ^ 2 = ((RA + RB : ℕ) : ℝ) * (fX + fY))
    (hOp : ((Fintype.card ι : ℕ) : ℝ) = (max RA RB : ℝ) * (oX + oY)) :
    IsCrossingSaturation
      (scaledOrthogonalOuterSum s fun a q => (vX a q : 𝕜))
      (scaledOrthogonalOuterSum s fun b q => (vY b q : 𝕜))
      RA RB fX fY oX oY := by
  have hcast : ∀ {r : ℕ} (v : Fin r → ι → ℤ) (c : ℤ),
      (∀ a b : Fin r, ∑ x : ι, v a x * v b x = if a = b then c else 0) →
      ∀ a b : Fin r,
        ∑ x : ι, star (v a x : 𝕜) * (v b x : 𝕜) = if a = b then ((c : ℝ) : 𝕜) else 0 :=
    fun v c hInt a b => by
      simpa only [RCLike.star_def, map_intCast, Int.cast_sum, Int.cast_mul,
        apply_ite (Int.cast (R := 𝕜)), RCLike.ofReal_intCast, Int.cast_zero] using
        congrArg (Int.cast (R := 𝕜)) (hInt a b)
  have hX := scaledOrthogonalOuterSum_props hs hcX _ (hcast vX cX horthX)
  have hY := scaledOrthogonalOuterSum_props hs hcY _ (hcast vY cY horthY)
  exact ⟨hX.posSemidef, hY.posSemidef, hX.rank_eq, hY.rank_eq, hX.frobSq_eq.trans hfX,
    hY.frobSq_eq.trans hfY, (hX.opNorm_eq hRA).trans hoX, (hY.opNorm_eq hRB).trans hoY,
    by rw [hX.frobSq_eq, hY.frobSq_eq, hfX, hfY, hFrob],
    by rw [hX.opNorm_eq hRA, hY.opNorm_eq hRB, hoX, hoY, hOp]⟩

end SaturationSpec

/-- Helper lifting an integer outer-product identity to any `[RCLike 𝕜]`. -/
private theorem int_outer_partialTranspose_cast {dX dY RA RB : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (u : Fin RA → (Fin dX × Fin dY) → ℤ) (p : Fin RB → (Fin dX × Fin dY) → ℤ) (s : ℝ) (c : ℤ)
    (hInt : ∀ i i' : Fin dX, ∀ j j' : Fin dY,
      (∑ a : Fin RA, u a (i, j) * u a (i', j')) + (∑ b : Fin RB, p b (i, j') * p b (i', j)) =
        if i = i' ∧ j = j' then c else 0) (hs : (s : 𝕜) * (c : 𝕜) = 1) :
    scaledOrthogonalOuterSum s (fun a q => (u a q : 𝕜)) +
      partialTransposeRight (scaledOrthogonalOuterSum s (fun b q => (p b q : 𝕜))) = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  have hcast := congrArg (Int.cast (R := 𝕜)) (hInt i i' j j')
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := 𝕜)),
    Int.cast_zero] at hcast
  simp only [Matrix.add_apply, partialTransposeRight_apply, scaledOrthogonalOuterSum_apply,
    ← mul_add, Matrix.one_apply, RCLike.star_def, map_intCast, Prod.mk.injEq, hcast]
  split_ifs <;> simp [hs]

/-! #### Witness 1: `(2, 2; 1, 1)` exact Frobenius, Schatten-`∞`, and PSD-sandwich saturation -/

/-- First vector `vec(I₂)` for the `(2, 2; 1, 1)` witness over `ℤ`. -/
@[expose] def twoTwoVecXInt : Fin 1 → (Fin 2 × Fin 2) → ℤ :=
  fun _ p => if p.1 = p.2 then 1 else 0

/-- Second vector `vec(S₀₁)` for the `(2, 2; 1, 1)` witness over `ℤ`. -/
@[expose] def twoTwoVecYInt : Fin 1 → (Fin 2 × Fin 2) → ℤ :=
  fun _ p => if p.1 = 0 ∧ p.2 = 1 then 1 else if p.1 = 1 ∧ p.2 = 0 then -1 else 0

/-- Explicit `(2, 2; 1, 1)` first-cut matrix `X = vec(I₂) vec(I₂)ᴴ`. -/
@[expose] def witnessTwoTwoX (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  scaledOrthogonalOuterSum 1 fun a p => (twoTwoVecXInt a p : 𝕜)

/-- Explicit `(2, 2; 1, 1)` second-cut matrix `Y = vec(S₀₁) vec(S₀₁)ᴴ`. -/
@[expose] def witnessTwoTwoY (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  scaledOrthogonalOuterSum 1 fun b p => (twoTwoVecYInt b p : 𝕜)

private theorem twoTwo_int_eq : ∀ i i' j j' : Fin 2,
    (∑ a : Fin 1, twoTwoVecXInt a (i, j) * twoTwoVecXInt a (i', j')) +
      (∑ b : Fin 1, twoTwoVecYInt b (i, j') * twoTwoVecYInt b (i', j)) =
      if i = i' ∧ j = j' then 1 else 0 := by
  decide

private theorem twoTwoX_int_orth : ∀ a b : Fin 1,
    ∑ x : Fin 2 × Fin 2, twoTwoVecXInt a x * twoTwoVecXInt b x = if a = b then 2 else 0 := by
  decide

private theorem twoTwoY_int_orth : ∀ a b : Fin 1,
    ∑ x : Fin 2 × Fin 2, twoTwoVecYInt a x * twoTwoVecYInt b x = if a = b then 2 else 0 := by
  decide

theorem witnessTwoTwo_add_partialTranspose_eq_one (𝕜 : Type*) [RCLike 𝕜] :
    witnessTwoTwoX 𝕜 + partialTransposeRight (witnessTwoTwoY 𝕜) = 1 :=
  int_outer_partialTranspose_cast twoTwoVecXInt twoTwoVecYInt 1 1 twoTwo_int_eq (by simp)

/-- Complete spectral, rank, Frobenius, and operator-norm saturation at `(2, 2; 1, 1)`. -/
theorem witnessTwoTwo_saturation (𝕜 : Type*) [RCLike 𝕜] :
    IsCrossingSaturation (witnessTwoTwoX 𝕜) (witnessTwoTwoY 𝕜) 1 1 4 4 2 2 :=
  isCrossingSaturation_of_intOrth zero_lt_one (by norm_num) (by norm_num) Nat.one_pos Nat.one_pos
    twoTwoVecXInt twoTwoVecYInt twoTwoX_int_orth twoTwoY_int_orth
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fintype.card_prod]) (by norm_num [Fintype.card_prod])

/-- Non-vacuity witness for `IsIntPsdCrossingDecomp 2 1 1`. -/
theorem isIntPsdCrossingDecomp_two_one_one : IsIntPsdCrossingDecomp 2 1 1 := by
  refine ⟨twoTwoVecXInt, twoTwoVecYInt, ?_⟩
  ext ⟨i, j⟩ ⟨i', j'⟩
  simpa [partialTransposeRight_apply, Matrix.one_apply, Matrix.vecMulVec_apply] using
    twoTwo_int_eq i i' j j'

/-- Exact evaluation `minPsdCrossingRank 𝕜 2 = 1` over `ℝ` and `ℂ`. -/
theorem minPsdCrossingRank_two (𝕜 : Type*) [RCLike 𝕜] : minPsdCrossingRank 𝕜 2 = 1 := by
  refine le_antisymm ?_ ?_
  · have hs := witnessTwoTwo_saturation 𝕜
    exact minPsdCrossingRank_le ⟨witnessTwoTwoX 𝕜, witnessTwoTwoY 𝕜, hs.posSemidef_left,
      hs.posSemidef_right, hs.rank_left.le, hs.rank_right.le,
      witnessTwoTwo_add_partialTranspose_eq_one 𝕜⟩
  · by_contra h0
    obtain ⟨X, Y, _, _, hX, hY, hEq⟩ :=
      (show minPsdCrossingRank 𝕜 2 = 0 by omega) ▸ minPsdCrossingRank_spec 𝕜 2
    have hsq := sq_mul_le_add_mul_frobSq_add hX hY hEq
    norm_num at hsq

/-- Exact evaluation `minBilinearSosRank ℝ 2 = 2`, proving tightness of
`minBilinearSosRank ℝ d ≤ 2 * minPsdCrossingRank ℝ d`. -/
theorem minBilinearSosRank_real_two : minBilinearSosRank ℝ 2 = 2 := by
  refine le_antisymm
    (by simpa only [minPsdCrossingRank_two] using
      minBilinearSosRank_le_two_mul_minPsdCrossingRank_real 2) ?_
  by_contra hlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show minBilinearSosRank ℝ 2 ≤ 1 by omega) with h0 | h1
  · obtain ⟨A, hA⟩ := h0 ▸ minBilinearSosRank_spec ℝ 2
    have hpol := bilinearSos_polarization_entry hA 0 0 0 0
    simp at hpol
  · obtain ⟨A, hA⟩ := h1 ▸ minBilinearSosRank_spec ℝ 2
    have h00 := bilinearSos_polarization_entry hA 0 0 0 0
    have h01 := bilinearSos_polarization_entry hA 0 0 1 1
    have hcross := bilinearSos_polarization_entry hA 0 0 0 1
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, and_self,
      ↓reduceIte, zero_ne_one, and_false] at h00 h01 hcross
    have hsq0 : (A 0 0 0 * A 0 0 1) ^ 2 = 0 := by nlinarith
    nlinarith

/-! #### Witness 2: Quaternion `(4, 4; 4, 4)` exact Frobenius and Schatten-`∞` saturation -/

/-- The four `4 × 4` integer left-multiplication matrices of the quaternion basis `1, i, j, k`. -/
@[expose] def quatVecInt : Fin 4 → (Fin 4 × Fin 4) → ℤ
  | 0, (r, c) => if r = c then 1 else 0
  | 1, (0, 1) => -1 | 1, (1, 0) => 1 | 1, (2, 3) => -1 | 1, (3, 2) => 1 | 1, _ => 0
  | 2, (0, 2) => -1 | 2, (1, 3) => 1 | 2, (2, 0) => 1  | 2, (3, 1) => -1 | 2, _ => 0
  | 3, (0, 3) => -1 | 3, (1, 2) => -1 | 3, (2, 1) => 1 | 3, (3, 0) => 1 | 3, _ => 0

/-- Explicit quaternion `(4, 4; 4, 4)` PSD matrix `(1/2) • ∑_a vec(H_a) vec(H_a)ᴴ`. -/
@[expose] noncomputable def witnessQuat (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) 𝕜 :=
  scaledOrthogonalOuterSum (1 / 2) fun a p => (quatVecInt a p : 𝕜)

private theorem quat_int_eq : ∀ i i' j j' : Fin 4,
    (∑ a : Fin 4, quatVecInt a (i, j) * quatVecInt a (i', j')) +
      (∑ a : Fin 4, quatVecInt a (i, j') * quatVecInt a (i', j)) =
      if i = i' ∧ j = j' then 2 else 0 := by
  decide

private theorem quat_int_orth : ∀ a b : Fin 4,
    ∑ x : Fin 4 × Fin 4, quatVecInt a x * quatVecInt b x = if a = b then 4 else 0 := by
  decide

theorem witnessQuat_add_partialTranspose_eq_one (𝕜 : Type*) [RCLike 𝕜] :
    witnessQuat 𝕜 + partialTransposeRight (witnessQuat 𝕜) = 1 :=
  int_outer_partialTranspose_cast quatVecInt quatVecInt (1 / 2) 2 quat_int_eq (by
    simp only [one_div, map_inv₀, RCLike.ofReal_ofNat, Int.cast_ofNat]
    exact inv_mul_cancel₀ two_ne_zero)

/-- Complete spectral, rank, Frobenius (`frobSq X + frobSq Y = 32`), and Schatten-`∞` saturation
at quaternion `(4, 4; 4, 4)`. -/
theorem witnessQuat_saturation (𝕜 : Type*) [RCLike 𝕜] :
    IsCrossingSaturation (witnessQuat 𝕜) (witnessQuat 𝕜) 4 4 16 16 2 2 :=
  isCrossingSaturation_of_intOrth (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    quatVecInt quatVecInt quat_int_orth quat_int_orth
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fintype.card_prod]) (by norm_num [Fintype.card_prod])

/-! #### Witness 3: Koszul `(4, 6; 4, 4)` exact Frobenius (`Frob² = 72`) and Schatten-`∞` -/

/-- The six ordered pairs `a < b` in `Fin 4`, indexing `Λ²(K⁴)`. -/
@[expose] def koszulPair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- Interior-contraction integer vectors `ι_x ω` for Koszul `(4, 6; 4, 4)`. -/
@[expose] def koszulContractionVecInt : Fin 4 → (Fin 4 × Fin 6) → ℤ :=
  fun α p =>
    let ab := koszulPair p.2
    if ab.1 = p.1 ∧ ab.2 = α then 1 else if ab.1 = α ∧ ab.2 = p.1 then -1 else 0

/-- Exterior-wedge integer vectors `x ∧ ω` for Koszul `(4, 6; 4, 4)`. -/
@[expose] def koszulWedgeVecInt : Fin 4 → (Fin 4 × Fin 6) → ℤ :=
  fun β p =>
    let ab := koszulPair p.2
    if p.1 ≠ ab.1 ∧ p.1 ≠ ab.2 ∧ β ≠ p.1 ∧ β ≠ ab.1 ∧ β ≠ ab.2 then
      if ab.1 < p.1 ∧ p.1 < ab.2 then -1 else 1
    else 0

/-- Explicit Koszul `(4, 6; 4, 4)` contraction matrix `X`. -/
@[expose] def witnessKoszul46X (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 4 × Fin 6) (Fin 4 × Fin 6) 𝕜 :=
  scaledOrthogonalOuterSum 1 fun a p => (koszulContractionVecInt a p : 𝕜)

/-- Explicit Koszul `(4, 6; 4, 4)` wedge matrix `Y`. -/
@[expose] def witnessKoszul46Y (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 4 × Fin 6) (Fin 4 × Fin 6) 𝕜 :=
  scaledOrthogonalOuterSum 1 fun b p => (koszulWedgeVecInt b p : 𝕜)

private theorem koszul46_int_eq : ∀ i i' : Fin 4, ∀ j j' : Fin 6,
    (∑ a : Fin 4, koszulContractionVecInt a (i, j) * koszulContractionVecInt a (i', j')) +
      (∑ b : Fin 4, koszulWedgeVecInt b (i, j') * koszulWedgeVecInt b (i', j)) =
      if i = i' ∧ j = j' then 1 else 0 := by
  decide

private theorem koszul46X_int_orth : ∀ a b : Fin 4,
    ∑ x : Fin 4 × Fin 6, koszulContractionVecInt a x * koszulContractionVecInt b x =
      if a = b then 3 else 0 := by
  decide

private theorem koszul46Y_int_orth : ∀ a b : Fin 4,
    ∑ x : Fin 4 × Fin 6, koszulWedgeVecInt a x * koszulWedgeVecInt b x =
      if a = b then 3 else 0 := by
  decide

theorem witnessKoszul46_add_partialTranspose_eq_one (𝕜 : Type*) [RCLike 𝕜] :
    witnessKoszul46X 𝕜 + partialTransposeRight (witnessKoszul46Y 𝕜) = 1 :=
  int_outer_partialTranspose_cast koszulContractionVecInt koszulWedgeVecInt 1 1 koszul46_int_eq
    (by simp)

/-- Complete spectral, rank, Frobenius (`frobSq X + frobSq Y = 72`), and Schatten-`∞`
saturation at Koszul `(4, 6; 4, 4)`. -/
theorem witnessKoszul46_saturation (𝕜 : Type*) [RCLike 𝕜] :
    IsCrossingSaturation (witnessKoszul46X 𝕜) (witnessKoszul46Y 𝕜) 4 4 36 36 3 3 :=
  isCrossingSaturation_of_intOrth zero_lt_one (by norm_num) (by norm_num) (by omega) (by omega)
    koszulContractionVecInt koszulWedgeVecInt koszul46X_int_orth koszul46Y_int_orth
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fintype.card_prod]) (by norm_num [Fintype.card_prod])

end Witnesses

end Cslib.Matrix.PartialTransposeCrossing
