/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Foundations.Analysis.Lattice.Dual
import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.HermiteAndSmith
import CslibFrontier.Probability.IID
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast

/-!
# Random integer lattices, Hermite normal form counting, and primal–dual pairs

Foundations for Part 2 (random integer lattices and dimension-preserving reductions) of Paper 2
of `anthropics/formal-math/lattices` (*Approximate search SVP reduces to SIS and SIVP and,
quantumly, to LWE and GapSVP*, commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`, PDF
`02-search-svp-to-sis-and-lwe.pdf`, SHA-256
`98374475fc7853a167716b524bef3ac093ca60a5c93b27e9af8b3974aaa78eb3`; per the repository README,
its results were discovered by an internal AI research model and its formalization was written by
AI models).

The distribution `𝒲_n` (Definition 12.2, p. 55) assigns to each finite-index sublattice of `ℤⁿ`,
represented by its column Hermite normal form `H` of determinant `m = det H`, a probability
proportional to `m^(-n) · ω(m / S^n)`, where `S = 2^(14 n)` and `ω(τ) = max(0, 1 - |log₂ τ|)`.
This file establishes:

* **Column Hermite normal form and counting (§13.2, p. 60)**: the predicate `IsColumnHNF`,
  existence and uniqueness of `N = H · U` (`U ∈ GL_n(ℤ)`) for every nonsingular integer matrix
  `N` (reduced to `hermite_normal_form_int_existsUnique` in `HermiteAndSmith.lean` by
  anti-transposition), and the count `∏_i d_i^(n - 1 - i)` of column-HNF matrices with diagonal
  `d`.
* **Zeta sums and Lemma 13.2(a) (§13.2, p. 60)**: the product `Z_n = ∏_{j=2}^n ζ(j) ∈ [1, 2.3)`,
  the independent zeta-distributed tuple `(1, d₂, …, d_n)`, and the identity rewriting
  `Z_n⁻¹ ∑_H (det H)^(-n) f(det H)` as the expectation of `∑_{d ≥ 1} f(d · d_*) / d`.
* **The distribution `𝒲_n` (Definition 12.2, §13.2, pp. 55 and 60)**: finiteness and positivity
  of the total weight (with `c_𝒲 ≤ 6`), the normalized distribution `randomLatticePMF`, and its
  support characterization `S^n / 2 < det H < 2 S^n`.
* **`HSVP±` and primal–dual pairs (Definitions 12.1 and 17.1, pp. 55 and 72)**: solution
  predicates on `Submodule ℤ (EuclideanSpace ℝ ι)` reusing `Cslib.Crypto.HSVP.IsSolution`, the
  product lower bound `1 ≤ g · g_*`, and the dual certificate `1 / ⨆_i ‖w_i‖ ≤ λ₁(L)`.

## Main definitions

* `Cslib.Crypto.IsColumnHNF`: upper-triangular column Hermite normal form on
  `Matrix (Fin n) (Fin n) ℤ`.
* `Cslib.Crypto.zetaProd`: the zeta product `Z_n = ∏_{j=2}^n ζ(j)`.
* `Cslib.Crypto.zetaPMF`, `Cslib.Crypto.zetaProdPMF`: the zeta distribution
  `Pr[d_j = d] = d^(-j) / ζ(j)` and the independent tuple `(1, d₂, …, d_n)`.
* `Cslib.Crypto.dilation`, `Cslib.Crypto.tent`: `S = 2^(14 n)` and `ω(τ) = max(0, 1 - |log₂ τ|)`.
* `Cslib.Crypto.randomLatticeWeight`, `Cslib.Crypto.randomLatticePMF`, `Cslib.Crypto.normConst`:
  the unnormalized weight, the distribution `𝒲_n`, and `c_𝒲`.
* `Cslib.Crypto.HSVPOrDual.IsSolution`, `Cslib.Crypto.PrimalDualPair.IsSolution`: solution
  predicates for `HSVP±_g` and `(g, g_*)`-bounded primal–dual pairs.

## Main results

* `Cslib.Crypto.isColumnHNF_existsUnique_mul`: every nonsingular integer matrix factors uniquely
  as `H · U` with `IsColumnHNF H` and `U ∈ GL_n(ℤ)`.
* `Cslib.Crypto.encard_isColumnHNF_diag`: count of column-HNF matrices with prescribed diagonal.
* `Cslib.Crypto.zetaProd_lt`: `Z_n < 2.3`.
* `Cslib.Crypto.tsum_isColumnHNF_det_inv_pow`: Lemma 13.2(a), sublattice sum via `zetaProdPMF`.
* `Cslib.Crypto.mem_support_randomLatticePMF`: support characterization `S^n / 2 < det H < 2 S^n`.
* `Cslib.Crypto.HSVPOrDual.isSolution_true_iff`, `Cslib.Crypto.HSVPOrDual.isSolution_smul_iff`:
  duality equivalence and scaling invariance for `HSVP±_g`.
* `Cslib.Crypto.PrimalDualPair.IsSolution.one_le_mul`,
  `Cslib.Crypto.PrimalDualPair.IsSolution.one_div_iSup_le_minimum`: primal–dual lower bounds.

## Scope and limitations

* The sharp asymptotic `|c_𝒲 - ln 2| ≤ S^(-n/2)` (Lemma 13.2(b)), Haar-random lattices
  (Proposition 13.5, Lemma 13.7), the query procedure (Algorithm 14.1), Theorem 17.2, and
  Theorem B are left for subsequent layers under `#16720`.
-/

public section

noncomputable section

open MeasureTheory Real Matrix Finset
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Cslib.Crypto

open Cslib.LinearAlgebra.HermitePIDAndJordanChevalley

/-! ### Column Hermite normal form and counting -/

/-- Upper-triangular column Hermite normal form of a nonsingular `n × n` integer matrix: entries
below the diagonal vanish, diagonal entries are positive, and entries strictly above the diagonal
are reduced modulo the pivot in the same row (`0 ≤ H i j < H i i` for `i < j`). -/
structure IsColumnHNF {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop where
  /-- Entries strictly below the diagonal are zero. -/
  upper : ∀ i j : Fin n, j < i → H i j = 0
  /-- Diagonal entries are positive. -/
  diag_pos : ∀ i : Fin n, 0 < H i i
  /-- Entries strictly above the diagonal lie in `[0, H i i)`. -/
  reduced : ∀ i j : Fin n, i < j → 0 ≤ H i j ∧ H i j < H i i

namespace IsColumnHNF

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}

theorem nonneg (h : IsColumnHNF H) (i j : Fin n) : 0 ≤ H i j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (h.reduced i j hlt).1
  · exact (h.diag_pos i).le
  · rw [h.upper i j hgt]

theorem det_eq_prod (h : IsColumnHNF H) : H.det = ∏ i : Fin n, H i i :=
  Matrix.det_of_isUpperTriangular fun _ _ hlt => h.upper _ _ hlt

theorem det_pos (h : IsColumnHNF H) : 0 < H.det := by
  rw [h.det_eq_prod]
  exact Finset.prod_pos fun i _ => h.diag_pos i

theorem det_ne_zero (h : IsColumnHNF H) : H.det ≠ 0 :=
  h.det_pos.ne'

end IsColumnHNF

section ColumnHNFBridge

variable {n : ℕ}

private def antiTranspose (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  (A.submatrix Fin.revPerm Fin.revPerm)ᵀ

private theorem antiTranspose_involutive (A : Matrix (Fin n) (Fin n) ℤ) :
    antiTranspose (antiTranspose A) = A := by
  ext i j
  simp [antiTranspose, Fin.revPerm]

private theorem antiTranspose_one : antiTranspose (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  ext i j
  simp only [antiTranspose, transpose_apply, submatrix_apply, Fin.revPerm_apply, Matrix.one_apply,
    Fin.rev_inj, eq_comm]

private theorem antiTranspose_mul (A B : Matrix (Fin n) (Fin n) ℤ) :
    antiTranspose (A * B) = antiTranspose B * antiTranspose A := by
  rw [antiTranspose, ← Matrix.submatrix_mul_equiv A B Fin.revPerm Fin.revPerm Fin.revPerm,
    Matrix.transpose_mul]
  rfl

private theorem antiTranspose_det (A : Matrix (Fin n) (Fin n) ℤ) :
    (antiTranspose A).det = A.det := by
  rw [antiTranspose, Matrix.det_transpose, Matrix.det_submatrix_equiv_self Fin.revPerm]

private theorem isColumnHNF_iff_rowForm {H : Matrix (Fin n) (Fin n) ℤ} (hH : H.det ≠ 0) :
    IsColumnHNF H ↔ IsIntHermiteRowForm (antiTranspose H) := by
  constructor
  · intro h
    refine ⟨n, le_rfl, id, strictMono_id,
      fun t => by simpa [antiTranspose, Fin.revPerm] using Int.add_one_le_iff.mpr (h.diag_pos _),
      fun t j hj => by simpa [antiTranspose, Fin.revPerm] using h.upper _ _ (Fin.rev_lt_rev.mpr hj),
      fun t k hk => by
        simpa [antiTranspose, Fin.revPerm] using (h.reduced _ _ (Fin.rev_lt_rev.mpr hk)).1,
      fun t k hk => by
        simpa [antiTranspose, Fin.revPerm] using (h.reduced _ _ (Fin.rev_lt_rev.mpr hk)).2,
      fun i hi => by omega⟩
  · rintro ⟨r, hr, piv, hpiv⟩
    have hrn : r = n := by
      by_contra hne
      have hlt : r < n := lt_of_le_of_ne hr hne
      have hdet0 : (antiTranspose H).det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero ⟨r, hlt⟩ fun j => hpiv.bottom_zero ⟨r, hlt⟩ le_rfl j
      exact hH (antiTranspose_det H ▸ hdet0)
    subst hrn
    have hp : piv = id := hpiv.strictMono.eq_id
    refine ⟨fun i j hji => ?_, fun i => ?_, fun i j hij => ⟨?_, ?_⟩⟩
    · simpa [antiTranspose, Fin.revPerm] using
        hpiv.left_zero (Fin.rev j) (Fin.rev i) (by simp [hp, Fin.rev_lt_rev.mpr hji])
    · have h1 := hpiv.pivot_pos (Fin.rev i)
      simp only [Fin.castLE_rfl, hp, id_eq, antiTranspose, transpose_apply, submatrix_apply,
        Fin.revPerm_apply, Fin.rev_rev] at h1
      omega
    · simpa [hp, antiTranspose, Fin.revPerm] using
        hpiv.above_nonneg (Fin.rev i) (Fin.rev j) (Fin.rev_lt_rev.mpr hij)
    · simpa [hp, antiTranspose, Fin.revPerm] using
        hpiv.above_lt (Fin.rev i) (Fin.rev j) (Fin.rev_lt_rev.mpr hij)

private def antiTransposeUnit (U : (Matrix (Fin n) (Fin n) ℤ)ˣ) :
    (Matrix (Fin n) (Fin n) ℤ)ˣ where
  val := antiTranspose U.val
  inv := antiTranspose U.inv
  val_inv := by rw [← antiTranspose_mul, U.inv_val, antiTranspose_one]
  inv_val := by rw [← antiTranspose_mul, U.val_inv, antiTranspose_one]

/-- Every nonsingular `n × n` integer matrix `N` factors uniquely as `N = H · U` with `H` in
column Hermite normal form and `U ∈ GL_n(ℤ)`. -/
theorem isColumnHNF_existsUnique_mul {N : Matrix (Fin n) (Fin n) ℤ} (hN : N.det ≠ 0) :
    ∃! p : Matrix (Fin n) (Fin n) ℤ × (Matrix (Fin n) (Fin n) ℤ)ˣ,
      IsColumnHNF p.1 ∧ N = p.1 * p.2.val := by
  obtain ⟨H₀, ⟨hH₀, U, hUN⟩, huniq⟩ := hermite_normal_form_int_existsUnique (antiTranspose N)
  set H := antiTranspose H₀
  set V := (antiTransposeUnit U)⁻¹
  have hNV : N * (antiTransposeUnit U).val = H := by
    have := congrArg antiTranspose hUN
    rwa [antiTranspose_mul, antiTranspose_involutive] at this
  have hNHV : N = H * V.val := by
    calc N = N * ((antiTransposeUnit U).val * V.val) := by simp [V]
      _ = (N * (antiTransposeUnit U).val) * V.val := by rw [Matrix.mul_assoc]
      _ = H * V.val := by rw [hNV]
  have hHdet : H.det ≠ 0 := fun h0 => hN (by rw [hNHV, Matrix.det_mul, h0, zero_mul])
  have hH : IsColumnHNF H :=
    (isColumnHNF_iff_rowForm hHdet).mpr (by rwa [antiTranspose_involutive])
  refine ⟨(H, V), ⟨hH, hNHV⟩, ?_⟩
  rintro ⟨H', V'⟩ ⟨hH', hNHV'⟩
  dsimp only at hH' hNHV'
  have hH'row : IsIntHermiteRowForm (antiTranspose H') :=
    (isColumnHNF_iff_rowForm hH'.det_ne_zero).mp hH'
  have hU' : (antiTransposeUnit V'⁻¹).val * antiTranspose N = antiTranspose H' := by
    have h1 : N * V'⁻¹.val = H' := by
      rw [hNHV', Matrix.mul_assoc]
      simp
    have := congrArg antiTranspose h1
    rwa [antiTranspose_mul] at this
  have hHeq : antiTranspose H' = H₀ :=
    huniq (antiTranspose H') ⟨hH'row, antiTransposeUnit V'⁻¹, hU'⟩
  have hH'eq : H' = H := by
    simpa [H, antiTranspose_involutive] using congrArg antiTranspose hHeq
  subst hH'eq
  have hVeq : V' = V := by
    apply Units.ext
    have hmul : H.adjugate * (H * V'.val) = H.adjugate * (H * V.val) := by
      rw [← hNHV', ← hNHV]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at hmul
    ext i j
    exact mul_left_cancel₀ hH.det_ne_zero (congrFun (congrFun hmul i) j)
  exact Prod.ext rfl hVeq

private def hnfBox (d : Fin n → ℕ) (p : Fin n × Fin n) : Finset ℕ :=
  if p.1 < p.2 then Finset.range (d p.1) else {if p.1 = p.2 then d p.1 else 0}

private def natToIntMat (f : Fin n × Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (f (i, j) : ℤ)

private theorem natToIntMat_injective : Function.Injective (natToIntMat (n := n)) :=
  fun _ _ h => funext fun p => Int.ofNat.inj (congrFun (congrFun h p.1) p.2)

private theorem isColumnHNF_diag_iff {H : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) :
    (IsColumnHNF H ∧ ∀ i, H i i = d i) ↔
      ∃ f ∈ Fintype.piFinset (hnfBox d), natToIntMat f = H := by
  simp only [Fintype.mem_piFinset]
  constructor
  · rintro ⟨h, hdiag⟩
    refine ⟨fun p => (H p.1 p.2).toNat, fun ⟨i, j⟩ => ?_, ?_⟩
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      · simpa [hnfBox, hlt, Int.toNat_lt (h.nonneg i j), ← hdiag] using (h.reduced i j hlt).2
      · simp [hnfBox, hdiag]
      · simp [hnfBox, hgt.not_gt, hgt.ne', h.upper i j hgt]
    · ext i j
      exact Int.toNat_of_nonneg (h.nonneg i j)
  · rintro ⟨f, hf, rfl⟩
    have hdiag (i : Fin n) : f (i, i) = d i := by simpa [hnfBox] using hf (i, i)
    refine ⟨⟨fun i j hgt => ?_, fun i => ?_, fun i j hlt => ?_⟩,
      fun i => by simp [natToIntMat, hdiag]⟩
    · simpa [hnfBox, natToIntMat, hgt.not_gt, hgt.ne'] using hf (i, j)
    · simpa [natToIntMat, hdiag] using Nat.lt_of_succ_le (hd i)
    · simpa [hnfBox, natToIntMat, hlt, hdiag] using hf (i, j)

private theorem prod_upper_entries {M : Type*} [CommMonoid M] (x : Fin n → M) :
    ∏ p : Fin n × Fin n, (if p.1 < p.2 then x p.1 else 1) =
      ∏ i : Fin n, x i ^ (n - 1 - i.val) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Fin.card_Ioi]
  congr 2
  ext j
  simp

/-- There are `∏_i d_i^(n - 1 - i)` column-HNF matrices with positive diagonal
`(d₀, …, d_{n-1})`. -/
theorem encard_isColumnHNF_diag (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) :
    {H : Matrix (Fin n) (Fin n) ℤ | IsColumnHNF H ∧ ∀ i, H i i = d i}.encard =
      (∏ i : Fin n, d i ^ (n - 1 - i.val) : ℕ) := by
  have himg : {H : Matrix (Fin n) (Fin n) ℤ | IsColumnHNF H ∧ ∀ i, H i i = d i} =
      natToIntMat '' (Fintype.piFinset (hnfBox d) : Set _) :=
    Set.ext fun H => isColumnHNF_diag_iff hd
  rw [himg, natToIntMat_injective.encard_image, Set.encard_coe_eq_coe_finsetCard,
    Fintype.card_piFinset, ← prod_upper_entries]
  refine congrArg _ (Finset.prod_congr rfl fun p _ => ?_)
  unfold hnfBox
  split_ifs <;> simp

end ColumnHNFBridge

/-! ### Zeta product `Z_n`, zeta distributions, and Lemma 13.2(a) -/

/-- The zeta product `Z_n = ∏_{j=2}^n ζ(j)`. -/
@[expose] def zetaProd (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 2 n, (riemannZeta j).re

private theorem hasSum_re_zeta {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun d : ℕ => 1 / ((d + 1 : ℕ) : ℝ) ^ k) (riemannZeta k).re := by
  have hall : HasSum (fun d : ℕ => 1 / (d : ℝ) ^ k) (riemannZeta k).re := by
    convert (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k)).hasSum
    rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < k), ← Complex.ofReal_re (∑' _, _),
      Complex.ofReal_tsum]
    simp
  simpa [show k ≠ 0 by omega] using (hasSum_nat_add_iff' 1).mpr hall

private theorem one_le_re_zeta {k : ℕ} (hk : 2 ≤ k) : 1 ≤ (riemannZeta k).re := by
  simpa using le_hasSum (hasSum_re_zeta hk) 0 fun _ _ => by positivity

private theorem mul_sum_one_div_pow_le {c : ℝ} (hc : 0 < c) (k m : ℕ) :
    (k : ℝ) * ∑ i ∈ Finset.range m, 1 / (c + i + 1) ^ (k + 1) ≤ 1 / c ^ k - 1 / (c + m) ^ k := by
  have hstep {x : ℝ} (hx : 0 < x) :
      (k : ℝ) * (1 / (x + 1) ^ (k + 1)) + 1 / (x + 1) ^ k ≤ 1 / x ^ k := by
    calc (k : ℝ) * (1 / (x + 1) ^ (k + 1)) + 1 / (x + 1) ^ k
        = (1 + k * (1 / (x + 1))) / (x + 1) ^ k := by
          field_simp
          ring
      _ ≤ (1 + k * (1 / x)) / (x + 1) ^ k := by
          gcongr
          linarith
      _ ≤ (1 + 1 / x) ^ k / (x + 1) ^ k := by
          gcongr
          exact one_add_mul_le_pow (by linarith [one_div_pos.mpr hx]) k
      _ = 1 / x ^ k := by
          rw [← div_pow, ← _root_.one_div_pow]
          congr 1
          field_simp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 := hstep (x := c + m) (by positivity)
    have h2 : (c + (m + 1 : ℕ) : ℝ) = c + m + 1 := by
      push_cast
      ring
    rw [h2]
    linarith

private theorem tsum_one_div_pow_le {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    ∑' i : ℕ, 1 / (c + i + 1) ^ (k + 1) ≤ 1 / (k * c ^ k) := by
  refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun m => ?_
  rw [mul_comm, ← div_div, le_div_iff₀' (by positivity)]
  exact (mul_sum_one_div_pow_le hc k m).trans (sub_le_self _ (by positivity))

private theorem re_zeta_le (s : ℕ) {K : ℕ} (hK : 0 < K) :
    (riemannZeta (s + 2 : ℕ)).re ≤
      ∑ d ∈ Finset.range K, 1 / ((d + 1 : ℕ) : ℝ) ^ (s + 2) +
        1 / ((s + 1 : ℝ) * (K : ℝ) ^ (s + 1)) := by
  have hsum := hasSum_re_zeta (Nat.le_add_left 2 s)
  rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add K]
  gcongr
  simpa [Nat.cast_add, add_comm (K : ℝ), add_assoc] using
    tsum_one_div_pow_le (c := K) (k := s + 1) (Nat.cast_pos.mpr hK) (by omega)

theorem one_le_zetaProd (n : ℕ) : 1 ≤ zetaProd n :=
  Finset.one_le_prod₀ fun _ hj => one_le_re_zeta (Finset.mem_Icc.mp hj).1

theorem zetaProd_pos (n : ℕ) : 0 < zetaProd n :=
  one_pos.trans_le (one_le_zetaProd n)

private theorem zetaProd_succ_eq_prod (m : ℕ) :
    zetaProd (m + 1) = ∏ k : Fin m, (riemannZeta (k.val + 2 : ℕ)).re := by
  induction m with
  | zero => simp [zetaProd]
  | succ m ih =>
    rw [zetaProd, Finset.prod_Icc_succ_top (by omega), ← zetaProd, ih, Fin.prod_univ_castSucc]
    rfl

/-- `Z_n = ∏_{j=2}^n ζ(j) < 2.3` for every `n`. -/
theorem zetaProd_lt (n : ℕ) : zetaProd n < 2.3 := by
  cases n with
  | zero => norm_num [zetaProd]
  | succ m =>
    rw [zetaProd_succ_eq_prod, Fin.prod_univ_eq_prod_range (fun k => (riemannZeta (k + 2 : ℕ)).re)]
    have hone (s : ℕ) : 1 ≤ (riemannZeta (s + 2 : ℕ)).re := one_le_re_zeta (by omega)
    have hnn (s : ℕ) : 0 ≤ (riemannZeta (s + 2 : ℕ)).re := zero_le_one.trans (hone s)
    have hhead : ∏ s ∈ Finset.range 7, (riemannZeta (s + 2 : ℕ)).re ≤ 2.288 := by
      refine (Finset.prod_le_prod₀ (fun s _ => hnn s) fun s _ =>
        re_zeta_le s (K := 20) (by norm_num)).trans ?_
      norm_num [Finset.prod_range_succ, Finset.sum_range_succ]
    have htail_step (s : ℕ) :
        (riemannZeta (7 + s + 2 : ℕ)).re ≤ Real.exp (5 / 2048 * (2⁻¹ : ℝ) ^ s) := by
      have hsub : 1 / (((7 + s : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (7 + s + 1)) ≤
          1 / (8 * (2 : ℝ) ^ (7 + s + 1)) := by
        gcongr
        norm_cast
        omega
      calc (riemannZeta (7 + s + 2 : ℕ)).re
          ≤ 1 + ((2 : ℝ) ^ (7 + s + 2))⁻¹ + 1 / (8 * (2 : ℝ) ^ (7 + s + 1)) := by
            refine (re_zeta_le (7 + s) (K := 2) zero_lt_two).trans (add_le_add ?_ hsub)
            norm_num [Finset.sum_range_succ]
        _ = 5 / 2048 * (2⁻¹ : ℝ) ^ s + 1 := by
            rw [inv_pow, pow_add, pow_add, pow_add]
            field_simp
            ring
        _ ≤ Real.exp (5 / 2048 * (2⁻¹ : ℝ) ^ s) := Real.add_one_le_exp _
    have hgeom : ∑ s ∈ Finset.range m, (2⁻¹ : ℝ) ^ s ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (2⁻¹ : ℝ) ≠ 1)]
      have hpow : 0 ≤ (2⁻¹ : ℝ) ^ m := by positivity
      have heq : ((2⁻¹ : ℝ) ^ m - 1) / (2⁻¹ - 1) = 2 - 2 * (2⁻¹ : ℝ) ^ m := by ring
      linarith
    have hexp : Real.exp (5 / 2048 * 2) ≤ 1.005 := by
      have h1 : 1 - (5 / 2048 * 2 : ℝ) ≤ Real.exp (-(5 / 2048 * 2)) := by
        linarith [Real.add_one_le_exp (-(5 / 2048 * 2 : ℝ))]
      rw [Real.exp_neg] at h1
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 5 / 2048 * 2) h1
      rw [inv_inv] at h2
      linarith
    have htail : ∏ s ∈ Finset.range m, (riemannZeta (7 + s + 2 : ℕ)).re ≤ 1.005 := by
      calc ∏ s ∈ Finset.range m, (riemannZeta (7 + s + 2 : ℕ)).re
          ≤ ∏ s ∈ Finset.range m, Real.exp (5 / 2048 * (2⁻¹ : ℝ) ^ s) :=
            Finset.prod_le_prod₀ (fun _ _ => hnn _) fun s _ => htail_step s
        _ ≤ Real.exp (5 / 2048 * 2) := by
            rw [← Real.exp_sum, ← Finset.mul_sum]
            gcongr
        _ ≤ 1.005 := hexp
    calc ∏ s ∈ Finset.range m, (riemannZeta (s + 2 : ℕ)).re
        ≤ ∏ s ∈ Finset.range (7 + m), (riemannZeta (s + 2 : ℕ)).re :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono (by omega))
            (fun s _ => hnn s) fun s _ _ => hone s
      _ ≤ 2.288 * 1.005 := by
          rw [Finset.prod_range_add]
          exact mul_le_mul hhead htail (Finset.prod_nonneg fun _ _ => hnn _) (by norm_num)
      _ < 2.3 := by norm_num

private def zetaWeight (j d : ℕ) : ℝ≥0∞ :=
  if d = 0 then 0 else (d : ℝ≥0∞)⁻¹ ^ j

private theorem tsum_zetaWeight {j : ℕ} (hj : 2 ≤ j) :
    ∑' d : ℕ, zetaWeight j d = ENNReal.ofReal (riemannZeta j).re := by
  have hsum := hasSum_re_zeta hj
  rw [tsum_eq_zero_add' (f := zetaWeight j) CompleteLattice.summable, zetaWeight,
    ite_eq_left rfl, zero_add, ← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum.summable]
  refine tsum_congr fun d => ?_
  rw [zetaWeight, ite_eq_right (Nat.succ_ne_zero d), one_div, ← inv_pow,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast]

/-- The zeta distribution with parameter `j ≥ 2`: `Pr[d_j = d] = d^(-j) / ζ(j)` for `d ≥ 1`. -/
def zetaPMF (j : ℕ) (hj : 2 ≤ j) : PMF ℕ :=
  PMF.normalize (zetaWeight j)
    (by
      rw [tsum_zetaWeight hj]
      exact (ENNReal.ofReal_pos.mpr (one_pos.trans_le (one_le_re_zeta hj))).ne')
    (by
      rw [tsum_zetaWeight hj]
      exact ENNReal.ofReal_ne_top)

theorem zetaPMF_apply {j : ℕ} (hj : 2 ≤ j) (d : ℕ) :
    zetaPMF j hj d =
      (if d = 0 then 0 else (d : ℝ≥0∞)⁻¹ ^ j) * (ENNReal.ofReal (riemannZeta j).re)⁻¹ := by
  rw [zetaPMF, PMF.normalize_apply, tsum_zetaWeight hj, zetaWeight]

theorem zetaPMF_apply_toReal {j : ℕ} (hj : 2 ≤ j) (d : ℕ) :
    (zetaPMF j hj d).toReal = if d = 0 then 0 else (d : ℝ)⁻¹ ^ j / (riemannZeta j).re := by
  have hpos : 0 ≤ (riemannZeta j).re := zero_le_one.trans (one_le_re_zeta hj)
  rw [zetaPMF_apply hj]
  split_ifs with h0
  · simp
  · ennreal_to_real
    rw [div_eq_mul_inv]

private theorem tsum_fin_cons {m : ℕ} (F : (Fin (m + 1) → ℕ) → ℝ≥0∞) :
    ∑' z, F z = ∑' (z : Fin m → ℕ) (a : ℕ), F (Fin.cons a z) := by
  rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq F, tsum_prod', tsum_comm]
  rfl

/-- Independent tuple `(1, d₂, …, d_n)` with `d_j ∼ zetaPMF j` for `2 ≤ j ≤ n`. -/
def zetaProdPMF (n : ℕ) : PMF (Fin n → ℕ) :=
  Cslib.Probability.PMF.piFin fun i : Fin n =>
    if h : 1 ≤ i.val then zetaPMF (i.val + 1) (by omega) else PMF.pure 1

theorem zetaProdPMF_apply (n : ℕ) (z : Fin n → ℕ) :
    zetaProdPMF n z =
      ∏ i : Fin n, (if h : 1 ≤ i.val then zetaPMF (i.val + 1) (by omega) (z i)
        else PMF.pure 1 (z i)) := by
  rw [zetaProdPMF, Cslib.Probability.PMF.piFin_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> rfl

private theorem zetaProdPMF_pos_of_mem_support {n : ℕ} {z : Fin n → ℕ}
    (hz : z ∈ (zetaProdPMF n).support) (i : Fin n) : 1 ≤ z i := by
  have hi := (Cslib.Probability.PMF.mem_support_piFin_iff _ z).mp hz i
  split_ifs at hi with h1
  · rw [PMF.mem_support_iff, zetaPMF_apply] at hi
    by_contra h0
    simp [show z i = 0 by omega] at hi
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hi
    exact hi.ge

private theorem tsum_zetaProdPMF_succ (m : ℕ) (F : ℕ → ℝ≥0∞) :
    ∑' z : Fin (m + 1) → ℕ, zetaProdPMF (m + 1) z * F (∏ i, z i) =
      ∑' z : Fin m → ℕ, (∏ i : Fin m, zetaPMF (i.val + 2) (by omega) (z i)) * F (∏ i, z i) := by
  rw [tsum_fin_cons]
  refine tsum_congr fun z => ?_
  rw [tsum_eq_single 1]
  · simp only [zetaProdPMF_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
      Fin.val_succ, not_le.mpr zero_lt_one, ↓reduceDIte, PMF.pure_apply_self, one_mul,
      Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_assoc]
  · intro a ha
    simp [zetaProdPMF_apply, Fin.prod_univ_succ, PMF.pure_apply, ha]

/-- Summing any function of `det H` over all column-HNF matrices decomposes by diagonal. -/
theorem tsum_isColumnHNF_diag {n : ℕ} (G : ℕ → ℝ≥0∞) :
    ∑' H : {H : Matrix (Fin n) (Fin n) ℤ // IsColumnHNF H}, G H.val.det.natAbs =
      ∑' d : Fin n → ℕ,
        if ∀ i, 1 ≤ d i then (∏ i : Fin n, d i ^ (n - 1 - i.val) : ℕ) * G (∏ i, d i) else 0 := by
  let fiber (d : Fin n → ℕ) :=
    {H : Matrix (Fin n) (Fin n) ℤ | IsColumnHNF H ∧ ∀ i, H i i = d i}
  have hsingle (H : Matrix (Fin n) (Fin n) ℤ) :
      {H : Matrix (Fin n) (Fin n) ℤ | IsColumnHNF H}.indicator (fun H => G H.det.natAbs) H =
        ∑' d : Fin n → ℕ, (fiber d).indicator (fun _ => G (∏ i, d i)) H := by
    by_cases h : IsColumnHNF H
    · have hdiag (i : Fin n) : H i i = ((H i i).toNat : ℤ) :=
        (Int.toNat_of_nonneg (h.nonneg i i)).symm
      have hdet : H.det.natAbs = ∏ i, (H i i).toNat := by
        rw [h.det_eq_prod, Finset.prod_congr rfl fun i _ => hdiag i, ← Nat.cast_prod,
          Int.natAbs_natCast]
      rw [Set.indicator_of_mem h, tsum_eq_single (fun i => (H i i).toNat)]
      · rw [Set.indicator_of_mem (show H ∈ fiber (fun i => (H i i).toNat) from ⟨h, hdiag⟩), hdet]
      · intro d hd
        refine Set.indicator_of_notMem (fun hm => hd (funext fun i => ?_)) _
        exact Int.ofNat.inj ((hdiag i).symm.trans (hm.2 i)).symm
    · rw [Set.indicator_of_notMem h]
      exact (tsum_eq_zero_iff.mpr fun d =>
        Set.indicator_of_notMem (s := fiber d) (fun hm => h hm.1) _).symm
  have hsub : ∑' H : {H : Matrix (Fin n) (Fin n) ℤ // IsColumnHNF H}, G H.val.det.natAbs =
      ∑' H : Matrix (Fin n) (Fin n) ℤ,
        {H : Matrix (Fin n) (Fin n) ℤ | IsColumnHNF H}.indicator (fun H => G H.det.natAbs) H :=
    _root_.tsum_subtype {H | IsColumnHNF H} (fun H => G H.det.natAbs)
  rw [hsub, tsum_congr hsingle, tsum_comm]
  refine tsum_congr fun d => ?_
  by_cases hd : ∀ i, 1 ≤ d i
  · classical
    set S : Finset (Matrix (Fin n) (Fin n) ℤ) := (Fintype.piFinset (hnfBox d)).image natToIntMat
    have hfib : fiber d = (S : Set _) := by
      ext H
      simpa [fiber, S] using isColumnHNF_diag_iff hd
    have hcard : S.card = ∏ i : Fin n, d i ^ (n - 1 - i.val) := by
      have h := encard_isColumnHNF_diag d hd
      rw [show {H : Matrix (Fin n) (Fin n) ℤ | IsColumnHNF H ∧ ∀ i, H i i = d i} = (S : Set _)
        from hfib, Set.encard_coe_eq_coe_finsetCard] at h
      exact ENat.natCast_inj.mp h
    rw [ite_eq_left hd, hfib, tsum_eq_sum (s := S) fun a ha => Set.indicator_of_notMem ha _,
      Finset.sum_congr rfl fun a ha => Set.indicator_of_mem ha _, Finset.sum_const, nsmul_eq_mul,
      hcard]
  · have hemp : fiber d = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun H hm =>
      hd fun i => by
        have hpos := hm.1.diag_pos i
        have hdiag := hm.2 i
        omega
    rw [ite_eq_right hd, hemp, Set.indicator_empty, tsum_zero]

/-- Lemma 13.2(a): summing `m^(-n) f(m)` over all column-HNF matrices of determinant `m` equals
`Z_n` times the expectation under `zetaProdPMF n` of `∑_{d ≥ 1} f(d · d_*) / d`. -/
theorem tsum_isColumnHNF_det_inv_pow {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ≥0∞) :
    (ENNReal.ofReal (zetaProd n))⁻¹ *
        ∑' H : {H : Matrix (Fin n) (Fin n) ℤ // IsColumnHNF H},
          (H.val.det.natAbs : ℝ≥0∞)⁻¹ ^ n * f H.val.det.natAbs =
      ∑' z : Fin n → ℕ, zetaProdPMF n z * ∑' d : ℕ, f ((d + 1) * ∏ i, z i) / (d + 1 : ℕ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hterm (d : Fin (m + 1) → ℕ) :
      (if ∀ i, 1 ≤ d i then
          (∏ i : Fin (m + 1), d i ^ (m + 1 - 1 - i.val) : ℕ) *
            ((∏ i, d i : ℕ) : ℝ≥0∞)⁻¹ ^ (m + 1) * f (∏ i, d i)
        else 0) =
      (∏ i : Fin (m + 1), zetaWeight (i.val + 1) (d i)) * f (∏ i, d i) := by
    by_cases hd : ∀ i, 1 ≤ d i
    · rw [ite_eq_left hd]
      congr 1
      simp only [Nat.cast_prod, Nat.cast_pow]
      rw [ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _)),
        ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hdi : d i ≠ 0 := Nat.ne_of_gt (hd i)
      have hpow : (d i : ℝ≥0∞)⁻¹ ^ (m + 1) =
          (d i : ℝ≥0∞)⁻¹ ^ (m + 1 - 1 - i.val) * (d i : ℝ≥0∞)⁻¹ ^ (i.val + 1) := by
        rw [← pow_add, show m + 1 - 1 - i.val + (i.val + 1) = m + 1 by omega]
      rw [zetaWeight, ite_eq_right hdi, hpow, ← mul_assoc, ← mul_pow,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hdi) (ENNReal.natCast_ne_top _),
        one_pow, one_mul]
    · rw [ite_eq_right hd]
      obtain ⟨i, hi⟩ := not_forall.mp hd
      have h0 : d i = 0 := by omega
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zetaWeight, h0]), zero_mul]
  have hlaw (z : Fin m → ℕ) :
      ∏ i : Fin m, zetaPMF (i.val + 2) (by omega) (z i) =
        (ENNReal.ofReal (zetaProd (m + 1)))⁻¹ * ∏ i : Fin m, zetaWeight (i.val + 2) (z i) := by
    rw [zetaProd_succ_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
        zero_le_one.trans (one_le_re_zeta (by omega))),
      ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr ENNReal.ofReal_ne_top),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zetaPMF_apply (by omega), zetaWeight, mul_comm]
  rw [tsum_isColumnHNF_diag (fun k => (k : ℝ≥0∞)⁻¹ ^ (m + 1) * f k),
    tsum_zetaProdPMF_succ m (fun x => ∑' d : ℕ, f ((d + 1) * x) / (d + 1 : ℕ))]
  simp only [← mul_assoc]
  simp_rw [hterm]
  rw [tsum_fin_cons, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [hlaw z, mul_assoc]
  congr 1
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, zero_add]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have hz0 : zetaWeight 1 0 = 0 := rfl
  rw [hz0, zero_mul, zero_mul, zero_add, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun d => ?_
  rw [zetaWeight, ite_eq_right (Nat.succ_ne_zero d), pow_one, div_eq_mul_inv]
  ring

/-! ### The random integer lattice distribution `𝒲_n` -/

/-- The dilation scale `S = 2^(14 n)` of Definition 12.2. -/
@[expose] def dilation (n : ℕ) : ℕ :=
  2 ^ (14 * n)

theorem dilation_pos (n : ℕ) : 0 < dilation n :=
  Nat.pow_pos two_pos

/-- The tent weight `ω(τ) = max(0, 1 - |log₂ τ|)` (for `τ > 0`; at `τ = 0`, `Real.logb 2 0 = 0`
gives `tent 0 = 1`) of Definition 12.2. -/
@[expose] def tent (τ : ℝ) : ℝ :=
  max 0 (1 - |Real.logb 2 τ|)

theorem tent_nonneg (τ : ℝ) : 0 ≤ tent τ :=
  le_max_left _ _

theorem tent_le_one (τ : ℝ) : tent τ ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (abs_nonneg _))

theorem tent_eq_zero_iff {τ : ℝ} (hτ : 0 < τ) : tent τ = 0 ↔ τ ≤ 1 / 2 ∨ 2 ≤ τ := by
  rw [tent, max_eq_left_iff, sub_nonpos, le_abs',
    Real.logb_le_iff_le_rpow one_lt_two hτ, Real.le_logb_iff_rpow_le one_lt_two hτ,
    Real.rpow_neg_one, Real.rpow_one, one_div]

theorem tent_inv (τ : ℝ) : tent τ⁻¹ = tent τ := by
  rw [tent, tent, Real.logb_inv, abs_neg]

theorem abs_tent_mul_sub_le {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) :
    |tent (x * τ) - tent τ| ≤ |Real.logb 2 x| := by
  have h1 : |tent (x * τ) - tent τ| ≤ |(1 - |Real.logb 2 (x * τ)|) - (1 - |Real.logb 2 τ|)| := by
    rw [tent, tent, max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ (0 : ℝ)
  have h2 : |(1 - |Real.logb 2 (x * τ)|) - (1 - |Real.logb 2 τ|)| =
      |(|Real.logb 2 (x * τ)| - |Real.logb 2 τ|)| := by
    rw [show (1 - |Real.logb 2 (x * τ)|) - (1 - |Real.logb 2 τ|) =
      -(|Real.logb 2 (x * τ)| - |Real.logb 2 τ|) by ring, abs_neg]
  calc |tent (x * τ) - tent τ|
      ≤ |(|Real.logb 2 (x * τ)| - |Real.logb 2 τ|)| := h1.trans_eq h2
    _ ≤ |Real.logb 2 (x * τ) - Real.logb 2 τ| := abs_abs_sub_abs_le _ _
    _ = |Real.logb 2 x| := by rw [Real.logb_mul hx.ne' hτ.ne', add_sub_cancel_right]

section Distribution

/-- Unnormalized weight `m^(-n) ω(m / S^n)` on column-HNF matrices of determinant `m`. -/
@[expose] def randomLatticeWeight (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ) : ℝ≥0∞ :=
  open Classical in
  if IsColumnHNF H then
    ENNReal.ofReal ((H.det : ℝ)⁻¹ ^ n * tent ((H.det : ℝ) / (dilation n : ℝ) ^ n))
  else 0

private theorem tsum_tent_div_le_six {X : ℝ} (hX : 0 < X) {e : ℕ} (he : 1 ≤ e) :
    ∑' d : ℕ, ENNReal.ofReal (tent (((d + 1) * e : ℕ) / X)) / (d + 1 : ℕ) ≤ 6 := by
  set x : ℝ := X / e
  have hx : 0 < x := div_pos hX (Nat.cast_pos.mpr he)
  have hterm (d : ℕ) : ENNReal.ofReal (tent (((d + 1) * e : ℕ) / X)) / (d + 1 : ℕ) =
      ENNReal.ofReal (tent ((d + 1 : ℕ) / x) / (d + 1 : ℕ)) := by
    have harg : (((d + 1) * e : ℕ) : ℝ) / X = ((d + 1 : ℕ) : ℝ) / x := by
      simp only [x, Nat.cast_mul]
      field_simp
    rw [harg, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
  simp_rw [hterm]
  have hzero {d : ℕ} (hge2 : (2 : ℝ) ≤ (d + 1 : ℕ) / x) :
      ENNReal.ofReal (tent ((d + 1 : ℕ) / x) / (d + 1 : ℕ)) = 0 := by
    rw [(tent_eq_zero_iff (by positivity)).mpr (.inr hge2), zero_div, ENNReal.ofReal_zero]
  rcases lt_or_ge x 1 with hlt | hge
  · rw [tsum_eq_single 0]
    · exact (ENNReal.ofReal_le_ofReal (by
        simpa using (tent_le_one _).trans (by norm_num : (1 : ℝ) ≤ 6))).trans (by norm_num)
    · intro d hd
      refine hzero ((le_div_iff₀ hx).mpr ?_)
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
      cast_linarith [hd1]
  · set N := ⌈2 * x⌉₊
    have hsum : ∑' d : ℕ, ENNReal.ofReal (tent ((d + 1 : ℕ) / x) / (d + 1 : ℕ)) =
        ∑ d ∈ Finset.range N, ENNReal.ofReal (tent ((d + 1 : ℕ) / x) / (d + 1 : ℕ)) := by
      refine tsum_eq_sum fun d hd => hzero ((le_div_iff₀ hx).mpr ?_)
      have hgeN : (N : ℝ) ≤ d := Nat.cast_le.mpr (not_lt.mp (Finset.mem_range.not.mp hd))
      rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil (2 * x)]
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => div_nonneg (tent_nonneg _) (by positivity)),
      show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpt (d : ℕ) : tent ((d + 1 : ℕ) / x) / (d + 1 : ℕ) ≤ 2 / x := by
      rcases le_or_gt ((d + 1 : ℕ) / x) (1 / 2) with hlo | hhi
      · rw [(tent_eq_zero_iff (by positivity)).mpr (.inl hlo), zero_div]
        positivity
      · rw [div_le_div_iff₀ (by positivity) hx]
        calc tent ((d + 1 : ℕ) / x) * x ≤ 1 * x :=
              mul_le_mul_of_nonneg_right (tent_le_one _) hx.le
          _ ≤ 2 * (d + 1 : ℕ) := by linarith [(div_lt_div_iff₀ two_pos hx).mp hhi]
    calc ∑ d ∈ Finset.range N, tent ((d + 1 : ℕ) / x) / (d + 1 : ℕ)
        ≤ (N : ℝ) * (2 / x) := by
          simpa using Finset.sum_le_sum fun d (_ : d ∈ Finset.range N) => hpt d
      _ ≤ (3 * x) * (2 / x) := by
          gcongr
          linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * x)]
      _ = 6 := by
          field_simp
          norm_num

private theorem inv_mul_tsum_randomLatticeWeight_le_six (n : ℕ) :
    (ENNReal.ofReal (zetaProd n))⁻¹ * ∑' H, randomLatticeWeight n H ≤ 6 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : IsColumnHNF (0 : Matrix (Fin 0) (Fin 0) ℤ) :=
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    rw [tsum_eq_single (0 : Matrix (Fin 0) (Fin 0) ℤ)
        (fun H hH => absurd (Subsingleton.elim H 0) hH),
      zetaProd, Finset.Icc_eq_empty (by decide), Finset.prod_empty, ENNReal.ofReal_one, inv_one,
      one_mul, randomLatticeWeight, ite_eq_left h0]
    norm_num [tent]
  · have hS : (0 : ℝ) < (dilation n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (dilation_pos n)) n
    have hsupp : Function.support (randomLatticeWeight n) ⊆ {H | IsColumnHNF H} :=
      fun H h => by_contra fun hnH =>
        h (by rw [randomLatticeWeight, ite_eq_right (show ¬ IsColumnHNF H from hnH)])
    have htsum_eq : ∑' H, randomLatticeWeight n H =
        ∑' H : {H : Matrix (Fin n) (Fin n) ℤ // IsColumnHNF H},
          (H.val.det.natAbs : ℝ≥0∞)⁻¹ ^ n *
            ENNReal.ofReal (tent ((H.val.det.natAbs : ℝ) / (dilation n : ℝ) ^ n)) := by
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      refine tsum_congr fun ⟨H, hH⟩ => ?_
      have hdet : (0 : ℝ) < H.det := Int.cast_pos.mpr hH.det_pos
      have habs : (H.det.natAbs : ℝ) = (H.det : ℝ) := by
        rw [Nat.cast_natAbs, abs_of_pos hH.det_pos]
      dsimp only
      rw [randomLatticeWeight, ite_eq_left (show IsColumnHNF H from hH),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos hdet, ← habs, ENNReal.ofReal_natCast]
    rw [htsum_eq, tsum_isColumnHNF_det_inv_pow hn
      (fun m => ENNReal.ofReal (tent ((m : ℝ) / (dilation n : ℝ) ^ n)))]
    calc _ ≤ ∑' z : Fin n → ℕ, zetaProdPMF n z * 6 := by
          refine tsum_le_tsum fun z => ?_
          by_cases hz : z ∈ (zetaProdPMF n).support
          · exact mul_le_mul_right (tsum_tent_div_le_six hS
              (Finset.one_le_prod fun i _ => zetaProdPMF_pos_of_mem_support hz i)) _
          · rw [(PMF.apply_eq_zero_iff _ _).mpr hz, zero_mul, zero_mul]
      _ = 6 := by rw [ENNReal.tsum_mul_right, (zetaProdPMF n).tsum_coe, one_mul]

private theorem isColumnHNF_dilation_one (n : ℕ) :
    IsColumnHNF ((dilation n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) :=
  have hS : (0 : ℤ) < dilation n := Int.natCast_pos.mpr (dilation_pos n)
  ⟨fun i j hgt => by simp [Matrix.one_apply_ne hgt.ne'], fun i => by simpa using hS,
    fun i j hlt => by simpa [Matrix.one_apply_ne hlt.ne] using hS⟩

theorem tsum_randomLatticeWeight_ne_zero (n : ℕ) :
    ∑' H, randomLatticeWeight n H ≠ 0 := by
  have hSR : (0 : ℝ) < (dilation n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (dilation_pos n)) n
  intro h0
  have hpos : 0 < randomLatticeWeight n ((dilation n : ℤ) • 1) := by
    unfold randomLatticeWeight
    rw [ite_eq_left (isColumnHNF_dilation_one n), Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, Int.cast_pow, Int.cast_natCast, div_self hSR.ne', ENNReal.ofReal_pos]
    simp only [tent, Real.logb_one, abs_zero, sub_zero, zero_le_one, max_eq_right, mul_one]
    exact pow_pos (inv_pos.mpr hSR) n
  exact hpos.ne' (tsum_eq_zero_iff.mp h0 _)

theorem tsum_randomLatticeWeight_ne_top (n : ℕ) :
    ∑' H, randomLatticeWeight n H ≠ ∞ := by
  intro htop
  have h := inv_mul_tsum_randomLatticeWeight_le_six n
  rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at h
  exact absurd h (by simp)

/-- Definition 12.2: the distribution `𝒲_n` of random integer lattices of rank `n`,
represented by their column Hermite normal forms. -/
def randomLatticePMF (n : ℕ) : PMF (Matrix (Fin n) (Fin n) ℤ) :=
  PMF.normalize (randomLatticeWeight n)
    (tsum_randomLatticeWeight_ne_zero n) (tsum_randomLatticeWeight_ne_top n)

/-- The normalization constant `c_𝒲 = Z_n⁻¹ ∑_H (det H)^(-n) ω(det H / S^n)` of §13.2. -/
@[expose] def normConst (n : ℕ) : ℝ :=
  (zetaProd n)⁻¹ * (∑' H, randomLatticeWeight n H).toReal

theorem normConst_pos (n : ℕ) : 0 < normConst n :=
  mul_pos (inv_pos.mpr (zetaProd_pos n))
    (ENNReal.toReal_pos (tsum_randomLatticeWeight_ne_zero n) (tsum_randomLatticeWeight_ne_top n))

theorem normConst_le_six (n : ℕ) : normConst n ≤ 6 := by
  have h := inv_mul_tsum_randomLatticeWeight_le_six n
  have hz := (zetaProd_pos n).le
  ennreal_to_real at h
  simpa only [normConst] using h

theorem randomLatticePMF_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    randomLatticePMF n H =
      randomLatticeWeight n H * (ENNReal.ofReal (zetaProd n * normConst n))⁻¹ := by
  have htot : ENNReal.ofReal (zetaProd n * normConst n) = ∑' H', randomLatticeWeight n H' := by
    rw [normConst, mul_inv_cancel_left₀ (zetaProd_pos n).ne',
      ENNReal.ofReal_toReal (tsum_randomLatticeWeight_ne_top n)]
  rw [htot, randomLatticePMF, PMF.normalize_apply]

theorem randomLatticePMF_apply_toReal {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : IsColumnHNF H) :
    (randomLatticePMF n H).toReal =
      (H.det : ℝ)⁻¹ ^ n * tent ((H.det : ℝ) / (dilation n : ℝ) ^ n) /
        (zetaProd n * normConst n) := by
  have hdet : (0 : ℝ) < (H.det : ℝ) := Int.cast_pos.mpr hH.det_pos
  have hnn : 0 ≤ (H.det : ℝ)⁻¹ ^ n * tent ((H.det : ℝ) / (dilation n : ℝ) ^ n) :=
    mul_nonneg (by positivity) (tent_nonneg _)
  have hpos : 0 ≤ zetaProd n * normConst n := mul_nonneg (zetaProd_pos n).le (normConst_pos n).le
  rw [randomLatticePMF_apply, randomLatticeWeight, ite_eq_left hH]
  ennreal_to_real
  rw [← div_eq_mul_inv]

/-- Definition 12.2: `H` lies in the support of `𝒲_n` iff `IsColumnHNF H` and
`S^n / 2 < det H < 2 S^n`. -/
theorem mem_support_randomLatticePMF {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    H ∈ (randomLatticePMF n).support ↔
      IsColumnHNF H ∧ (dilation n : ℤ) ^ n < 2 * H.det ∧ H.det < 2 * (dilation n : ℤ) ^ n := by
  rw [randomLatticePMF, PMF.mem_support_normalize_iff]
  by_cases hH : IsColumnHNF H
  · have hS : (0 : ℝ) < (dilation n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (dilation_pos n)) n
    have hdet : (0 : ℝ) < (H.det : ℝ) := Int.cast_pos.mpr hH.det_pos
    have hcastS : (((dilation n : ℤ) ^ n : ℤ) : ℝ) = (dilation n : ℝ) ^ n := by
      rw [Int.cast_pow, Int.cast_natCast]
    rw [randomLatticeWeight, ite_eq_left hH, ne_eq, ENNReal.ofReal_eq_zero, not_le,
      mul_pos_iff_of_pos_left (by positivity), lt_iff_le_and_ne, and_iff_right (tent_nonneg _),
      ne_comm, ne_eq, tent_eq_zero_iff (div_pos hdet hS), not_or, not_le, not_le,
      lt_div_iff₀ hS, div_lt_iff₀ hS, and_iff_right hH]
    constructor <;> intro ⟨h1, h2⟩
    · refine ⟨Int.cast_lt (R := ℝ).mp ?_, Int.cast_lt (R := ℝ).mp ?_⟩
      · rw [hcastS, Int.cast_mul, Int.cast_ofNat]
        linarith
      · rw [Int.cast_mul, Int.cast_ofNat, hcastS]
        linarith
    · have h1r : (((dilation n : ℤ) ^ n : ℤ) : ℝ) < ((2 * H.det : ℤ) : ℝ) := Int.cast_lt.mpr h1
      have h2r : (H.det : ℝ) < ((2 * (dilation n : ℤ) ^ n : ℤ) : ℝ) := Int.cast_lt.mpr h2
      rw [hcastS, Int.cast_mul, Int.cast_ofNat] at h1r
      rw [Int.cast_mul, Int.cast_ofNat, hcastS] at h2r
      exact ⟨by linarith, by linarith⟩
  · rw [randomLatticeWeight, ite_eq_right hH]
    simp [hH]

end Distribution

/-! ### `HSVP±` and primal–dual pairs -/

section PrimalDual

variable {ι : Type*} [Fintype ι]

/-- Definition 12.1: `HSVP±_g` asks for a nonzero vector of `L` of norm at most `g · det(L)^(1/n)`
(`inDual = false`), or a nonzero vector of `L*` of norm at most `g / det(L)^(1/n)`
(`inDual = true`). -/
@[expose] def HSVPOrDual.IsSolution (g : ℝ) (L : Submodule ℤ (EuclideanSpace ℝ ι))
    (v : EuclideanSpace ℝ ι) (inDual : Bool) : Prop :=
  if inDual then
    v ∈ LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ ι)) L ∧
      v ≠ 0 ∧ ‖v‖ ≤ g / ZLattice.covolume L ^ ((Fintype.card ι : ℝ)⁻¹)
  else
    HSVP.IsSolution g L v

/-- On a full-rank discrete lattice, an `HSVP±_g` solution in the dual (`inDual = true`) is
equivalent to an `HSVP_g` solution on the dual lattice `L*`. -/
theorem HSVPOrDual.isSolution_true_iff {g : ℝ} {L : Submodule ℤ (EuclideanSpace ℝ ι)}
    [DiscreteTopology L] [IsZLattice ℝ L] {v : EuclideanSpace ℝ ι} :
    HSVPOrDual.IsSolution g L v true ↔
      HSVP.IsSolution g (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ ι)) L) v := by
  rw [HSVPOrDual.IsSolution, ite_eq_left rfl]
  have hcov : ZLattice.covolume
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ ι)) L) ^
        ((Fintype.card ι : ℝ)⁻¹) =
      (ZLattice.covolume L ^ ((Fintype.card ι : ℝ)⁻¹))⁻¹ := by
    rw [ZLattice.covolume_dualSubmodule L, Real.inv_rpow (ZLattice.covolume_pos L volume).le]
  constructor
  · rintro ⟨hmem, hne, hnorm⟩
    exact ⟨hmem, hne, by rwa [hcov, ← div_eq_mul_inv]⟩
  · intro h
    exact ⟨h.mem, h.ne_zero, by simpa only [hcov, ← div_eq_mul_inv] using h.norm_le⟩

/-- Scaling invariance of `HSVP±_g`: on a full-rank discrete lattice `L` and nonzero `c : ℝ`,
scaling `L` by `c` scales primal solutions by `c` and dual solutions by `c⁻¹`. -/
theorem HSVPOrDual.isSolution_smul_iff {g c : ℝ} (hc : c ≠ 0)
    {L : Submodule ℤ (EuclideanSpace ℝ ι)} [DiscreteTopology L] [IsZLattice ℝ L]
    {v : EuclideanSpace ℝ ι} {inDual : Bool} :
    HSVPOrDual.IsSolution g (c • L) ((if inDual then c⁻¹ else c) • v) inDual ↔
      HSVPOrDual.IsSolution g L v inDual := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0
    cases inDual
    · exact ⟨fun h => absurd (by simp) h.ne_zero, fun h => absurd rfl h.ne_zero⟩
    · simp [HSVPOrDual.IsSolution]
  · have hpos : (0 : ℝ) < |c| := abs_pos.mpr hc
    have hcov : ZLattice.covolume (c • L) ^ ((Fintype.card ι : ℝ)⁻¹) =
        |c| * ZLattice.covolume L ^ ((Fintype.card ι : ℝ)⁻¹) := by
      rw [Cslib.ForMathlib.ZLattice.covolume_smul L hc volume, finrank_euclideanSpace,
        Real.mul_rpow (pow_nonneg (abs_nonneg c) _) (ZLattice.covolume_pos L volume).le,
        ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcard), Real.rpow_one]
    have hmem_smul {a : ℝ} (ha : a ≠ 0) (M : Submodule ℤ (EuclideanSpace ℝ ι)) :
        a • v ∈ a • M ↔ v ∈ M := by
      rw [Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨fun ⟨y, hy, heq⟩ => smul_right_injective _ ha heq ▸ hy, fun hv => ⟨v, hv, rfl⟩⟩
    cases inDual
    · simp only [HSVPOrDual.IsSolution, Bool.false_eq_true, ↓reduceIte]
      constructor <;> intro h
      · refine ⟨(hmem_smul hc L).mp h.mem, fun hv0 => h.ne_zero (by rw [hv0, smul_zero]), ?_⟩
        have hnorm := h.norm_le
        rw [norm_smul, Real.norm_eq_abs, hcov, mul_left_comm] at hnorm
        exact le_of_mul_le_mul_left hnorm hpos
      · refine ⟨(hmem_smul hc L).mpr h.mem, smul_ne_zero hc h.ne_zero, ?_⟩
        rw [norm_smul, Real.norm_eq_abs, hcov, mul_left_comm]
        exact mul_le_mul_of_nonneg_left h.norm_le hpos.le
    · simp only [HSVPOrDual.IsSolution, ↓reduceIte, ZLattice.dualSubmodule_smul L hc, hcov,
        hmem_smul (inv_ne_zero hc), smul_ne_zero_iff, ne_eq, inv_eq_zero, hc, not_false_eq_true,
        true_and, norm_smul, Real.norm_eq_abs, abs_inv]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      rw [show g / (|c| * ZLattice.covolume L volume ^ ((Fintype.card ι : ℝ)⁻¹)) =
        |c|⁻¹ * (g / ZLattice.covolume L volume ^ ((Fintype.card ι : ℝ)⁻¹)) by ring,
        mul_le_mul_iff_right₀ (inv_pos.mpr hpos)]

/-- Definition 17.1: a `(g, g_*)`-bounded primal–dual pair for `L` consists of an `HSVP_g`
solution `u ∈ L` together with `|ι|` linearly independent vectors `w_i ∈ L*` of norm at most
`g_* / det(L)^(1/n)`. -/
structure PrimalDualPair.IsSolution (g gStar : ℝ) (L : Submodule ℤ (EuclideanSpace ℝ ι))
    (u : EuclideanSpace ℝ ι) (w : ι → EuclideanSpace ℝ ι) : Prop where
  /-- The primal vector solves `HSVP_g`. -/
  primal : HSVP.IsSolution g L u
  /-- The dual vectors are linearly independent over `ℝ`. -/
  indep : LinearIndependent ℝ w
  /-- Each dual vector belongs to `L*`. -/
  dual_mem : ∀ i, w i ∈ LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ ι)) L
  /-- Each dual vector has norm at most `g_* / det(L)^(1/n)`. -/
  dual_norm_le : ∀ i, ‖w i‖ ≤ gStar / ZLattice.covolume L ^ ((Fintype.card ι : ℝ)⁻¹)

/-- Each dual vector of a `(g, g_*)`-bounded primal–dual pair solves `HSVP±_{g_*}` in the dual. -/
theorem PrimalDualPair.IsSolution.hsvpOrDual_dual {g gStar : ℝ}
    {L : Submodule ℤ (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι} {w : ι → EuclideanSpace ℝ ι}
    (h : PrimalDualPair.IsSolution g gStar L u w) (i : ι) :
    HSVPOrDual.IsSolution gStar L (w i) true :=
  ⟨h.dual_mem i, h.indep.ne_zero i, h.dual_norm_le i⟩

/-- Every `(g, g_*)`-bounded primal–dual pair satisfies `1 ≤ g · g_*`. -/
theorem PrimalDualPair.IsSolution.one_le_mul {g gStar : ℝ}
    {L : Submodule ℤ (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι} {w : ι → EuclideanSpace ℝ ι}
    (h : PrimalDualPair.IsSolution g gStar L u w) :
    1 ≤ g * gStar := by
  have hspan : Submodule.span ℝ (Set.range w) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card h.indep, finrank_euclideanSpace])
  obtain ⟨i, hi⟩ :=
    ZLattice.exists_one_le_mul_of_dual hspan h.dual_mem h.primal.mem h.primal.ne_zero
  set nd : ℝ := ZLattice.covolume L ^ ((Fintype.card ι : ℝ)⁻¹)
  have hcov_nn : 0 ≤ ZLattice.covolume L := ENNReal.toReal_nonneg
  have hnd : 0 < nd := lt_of_le_of_ne (Real.rpow_nonneg hcov_nn _) fun h0 => by
    have hle : ‖u‖ ≤ g * nd := h.primal.norm_le
    rw [← h0, mul_zero] at hle
    exact (norm_pos_iff.mpr h.primal.ne_zero).not_ge hle
  calc (1 : ℝ) ≤ ‖w i‖ * ‖u‖ := hi
    _ ≤ (gStar / nd) * (g * nd) :=
        mul_le_mul (h.dual_norm_le i) h.primal.norm_le (norm_nonneg _)
          ((norm_nonneg _).trans (h.dual_norm_le i))
    _ = g * gStar := by field_simp [hnd.ne']

/-- The dual vectors of a primal–dual pair certify `1 / ⨆_i ‖w_i‖ ≤ λ₁(L)`. -/
theorem PrimalDualPair.IsSolution.one_div_iSup_le_minimum {g gStar : ℝ}
    {L : Submodule ℤ (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι} {w : ι → EuclideanSpace ℝ ι}
    (h : PrimalDualPair.IsSolution g gStar L u w) :
    1 / ⨆ i, ‖w i‖ ≤ ZLattice.minimum L := by
  have hL : L ≠ ⊥ := by
    intro hbot
    have hm := h.primal.mem
    rw [hbot, Submodule.mem_bot] at hm
    exact h.primal.ne_zero hm
  have hspan : Submodule.span ℝ (Set.range w) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card h.indep, finrank_euclideanSpace])
  rw [ZLattice.le_minimum_iff hL]
  intro x hx h0
  obtain ⟨i, hi⟩ := ZLattice.exists_one_le_mul_of_dual hspan h.dual_mem hx h0
  have hpos : 0 < ‖w i‖ := norm_pos_iff.mpr (h.indep.ne_zero i)
  calc 1 / ⨆ j, ‖w j‖ ≤ 1 / ‖w i‖ :=
        one_div_le_one_div_of_le hpos
          (le_ciSup (f := fun j => ‖w j‖) (Set.finite_range _).bddAbove i)
    _ ≤ ‖x‖ := (div_le_iff₀' hpos).mpr hi

end PrimalDual

/-! ### Concrete witnesses -/

/-- A concrete `2 × 2` column-HNF matrix of determinant `6`, and the exact count `2` of
column-HNF matrices with diagonal `(2, 3)`. -/
private example : IsColumnHNF ![![(2 : ℤ), 1], ![0, 3]] ∧
    {H : Matrix (Fin 2) (Fin 2) ℤ | IsColumnHNF H ∧ ∀ i, H i i = ![2, 3] i}.encard = 2 := by
  refine ⟨⟨fun i j hgt => by fin_cases i <;> fin_cases j <;> simp_all,
    fun i => by fin_cases i <;> decide,
    fun i j hlt => by fin_cases i <;> fin_cases j <;> simp_all⟩, ?_⟩
  simpa using encard_isColumnHNF_diag ![2, 3] (fun i => by fin_cases i <;> decide)

/-- At `n = 2`, the scaled identity `S · I₂` belongs to the support of `𝒲₂` and
`0 < c_𝒲 ≤ 6`. -/
private example :
    ((dilation 2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ∈ (randomLatticePMF 2).support ∧
      0 < normConst 2 ∧ normConst 2 ≤ 6 := by
  have hmem : ((dilation 2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ∈
      (randomLatticePMF 2).support := by
    rw [mem_support_randomLatticePMF]
    have hS : (0 : ℤ) < dilation 2 := Int.natCast_pos.mpr (dilation_pos 2)
    refine ⟨isColumnHNF_dilation_one 2, ?_, ?_⟩
    · simp only [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      linarith [pow_pos hS 2]
    · simp only [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      linarith [pow_pos hS 2]
  exact ⟨hmem, normConst_pos 2, normConst_le_six 2⟩

/-- On `ℤ² ⊂ EuclideanSpace ℝ (Fin 2)`, the standard basis yields a `(1, 1)`-bounded primal–dual
pair, an `HSVP±₁` dual witness, and certifies `1 ≤ λ₁(ℤ²)`. -/
private example :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ (Set.range e.toBasis)
    PrimalDualPair.IsSolution 1 1 L (e 0) e ∧ HSVPOrDual.IsSolution 1 L (e 0) true ∧
      1 ≤ ZLattice.minimum L := by
  intro e L
  have hcov : ZLattice.covolume L = 1 := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume
      (ZSpan.isAddFundamentalDomain e.toBasis volume),
      measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
      Measure.real_def, OrthonormalBasis.coe_toBasis, e.volume_parallelepiped]
    simp
  have hdual (i : Fin 2) :
      e i ∈ LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 2))) L := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      by_cases hij : i = j
      · exact Submodule.mem_one.mpr ⟨1, by simp [hij, e]⟩
      · exact Submodule.mem_one.mpr ⟨0, by simp [e.orthonormal.2 hij]⟩
    | zero => simp
    | add _ _ _ _ hx hy => simpa only [map_add] using add_mem hx hy
    | smul n _ _ hx => simpa only [LinearMap.map_smul_of_tower] using Submodule.smul_mem _ n hx
  have hsol : PrimalDualPair.IsSolution 1 1 L (e 0) e :=
    ⟨⟨Submodule.subset_span (Set.mem_range_self 0), e.toBasis.ne_zero 0, by simp [hcov, e]⟩,
      e.toBasis.linearIndependent, hdual, fun i => by simp [hcov, e]⟩
  have hmin := hsol.one_div_iSup_le_minimum
  have hsup : (⨆ i : Fin 2, ‖e i‖) = 1 := by
    simp [e.orthonormal.1]
  rw [hsup, div_one] at hmin
  exact ⟨hsol, hsol.hsvpOrDual_dual 0, hmin⟩

end Cslib.Crypto
