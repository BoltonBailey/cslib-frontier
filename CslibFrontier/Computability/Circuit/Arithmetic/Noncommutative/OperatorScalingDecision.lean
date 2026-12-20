/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.OperatorScaling
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GGOW2016 Operator Scaling: Exact Algorithm G Decision and the `c`-to-`1` Reduction

This module builds on `OperatorScaling.lean` and formalizes two decision-level parts
of the Garg–Gurvits–Oliveira–Wigderson deterministic `ncRANK` algorithm
[GargGurvitsOliveiraWigderson2020]:

1. **Exact Algorithm G decides rank non-decrease.** The alternating-normalization iterates
   `exactIter A j` certify rank non-decrease as soon as `dsDist (exactIter A j) < 1 / n`
   (for an arbitrary real Kraus tuple, including the case where some normalization is singular and
   the iterates collapse to the zero tuple). Conversely, for an integer Kraus tuple with entries
   bounded by `M`, given a small-norm blow-up witness (the hypothesis of the conditional capacity
   lower bound in `OperatorScaling.lean`), some
   `j ≤ ggowIterBound n m M = 2 + 216 * n ^ 2 * Nat.clog 2 (M * m * n)` has
   `dsDist (exactIter A j) < 1 / (12 * n)`. The constant `216 = 3 · 72` uses the threshold
   `1 / (12 n)` that leaves room for the rational truncation of Algorithm G'.
2. **The quantum `c`-to-`1` reduction.** The explicit integer Kraus tuple `barKraus A k` on
   `Fin (n + k)` (the padded `A i` together with the `{0, 1}` matrix units `E_{i, n + j}` and
   `E_{n + j, i}`) realizes the operator
   `[[X₁₁, X₁₂], [X₂₁, X₂₂]] ↦ [[T(X₁₁) + tr(X₂₂) I, 0], [0, tr(X₁₁) I]]`, and
   `IsRankDecreasing (barKraus A k) 1 ↔ IsRankDecreasing A (k + 1)` for `k + 1 ≤ n`. Hence any exact
   Boolean oracle for `1`-rank-decrease computes the largest rank decrease `maxRankDecrease A` by
   scanning `c = n, …, 1`.

## Main definitions

* `padTop`, `padBot`: top/bottom coordinate block embeddings into `Fin (n + k)`.
* `barKraus`: the explicit Kraus tuple of the operator `\overline{T}` of the reduction.
* `ggowIterBound`: the iteration count `2 + 216 * n ^ 2 * Nat.clog 2 (M * m * n)`.
* `maxRankDecrease`: the largest `c ≤ n` with `IsRankDecreasing A c`.
* `maxRankDecreaseVia`: the oracle scan computing `maxRankDecrease` from a `1`-rank-decrease
  oracle on `barKraus` instances.

## Main results

* `not_isRankDecreasing_of_exactIter_dsDist_lt`: unconditional soundness of exact Algorithm G
  ([Gurvits2004]; [GargGurvitsOliveiraWigderson2020, Sec. 2.2, Theorem 2.12, pp. 22–23, and
  Theorem 2.14, p. 24]).
* `cpOp_barKraus` and `isRankDecreasing_barKraus_one_iff`: the block formula and the quantum
  `c`-to-`1` reduction lemma
  ([GargGurvitsOliveiraWigderson2020, subsection "The Quantum Reduction"]).
* `isRankDecreasing_iff_le_maxRankDecrease` and `maxRankDecreaseVia_eq`: characterization of
  `maxRankDecrease` and correctness of the oracle scan.

## Conditional steps (not the cited unconditional theorems)

* `exists_exactIter_dsDist_lt_of_blowup` and `exists_exactIter_dsDist_lt_iff_of_blowup`:
  conditional completeness and decision-equivalence steps for exact Algorithm G (not the
  unconditional [GargGurvitsOliveiraWigderson2020, Sec. 2.2, Theorem 2.14, p. 24]), parameterized
  over an explicit small-norm blow-up witness (or a hypothesis producing one), matching the
  conditional capacity lower bound in `OperatorScaling.lean`. Unconditional blow-up witness
  construction and capacity lower bounds (Theorems 2.18 and 2.20) remain open on
  [#11594](https://github.com/cslib-community/cslib-frontier/issues/11594).

## Design note

The paper obtains Kraus operators for `\overline{T}` from eigenvectors of its Choi matrix. Here they
are written down directly as integer matrices. The blow-up witness enters only as a hypothesis,
without depending on a specific noncommutative rank interface, matching `OperatorScaling.lean`.

## References

* [A. Garg, L. Gurvits, R. Oliveira, and A. Wigderson, *Operator scaling: theory and
  applications*][GargGurvitsOliveiraWigderson2020], Foundations of Computational Mathematics 20(2),
  2020, pp. 223–290 (preliminary version FOCS 2016; arXiv:1511.03730v4).
* [L. Gurvits, *Classical complexity and quantum entanglement*][Gurvits2004], Journal of Computer
  and System Sciences 69(3), 2004, pp. 448–484.
-/

public section

namespace Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling

open Finset Matrix
open scoped Kronecker MatrixOrder

/-! ### Block embeddings and the Kraus tuple `barKraus` -/

/-- Top coordinate block embedding `Fin n ↪ Fin (n + k)`, as an `n × (n + k)` matrix. -/
@[expose] def padTop (R : Type*) [Zero R] [One R] (n k : ℕ) : Matrix (Fin n) (Fin (n + k)) R :=
  Matrix.of fun i j => if Fin.castAdd k i = j then 1 else 0

/-- Bottom coordinate block embedding `Fin k ↪ Fin (n + k)`, as a `k × (n + k)` matrix. -/
@[expose] def padBot (R : Type*) [Zero R] [One R] (n k : ℕ) : Matrix (Fin k) (Fin (n + k)) R :=
  Matrix.of fun i j => if Fin.natAdd n i = j then 1 else 0

/-- Kraus tuple of the GGOW operator `\overline{T}` on `Fin (n + k)`: the padded matrices
`A l ⊕ 0`, followed by the matrix units `E_{i, n + j}` and `E_{n + j, i}` (`i < n`, `j < k`). -/
@[expose] def barKraus {R : Type*} [CommRing R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (k : ℕ) :
    Fin (m + (n * k + k * n)) → Matrix (Fin (n + k)) (Fin (n + k)) R :=
  Fin.append (fun l => (padTop R n k)ᵀ * A l * padTop R n k)
    (Fin.append
      (fun p => (padTop R n k)ᵀ *
        single (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 (1 : R) * padBot R n k)
      (fun p => (padBot R n k)ᵀ *
        single (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 (1 : R) * padTop R n k))

section Pad

variable {R : Type*} [CommRing R] {n k : ℕ}

@[simp] theorem padTop_apply (i : Fin n) (j : Fin (n + k)) :
    padTop R n k i j = if Fin.castAdd k i = j then 1 else 0 := rfl

@[simp] theorem padBot_apply (i : Fin k) (j : Fin (n + k)) :
    padBot R n k i j = if Fin.natAdd n i = j then 1 else 0 := rfl

end Pad

@[local simp] private theorem padTop_mul_transpose {R : Type*} [CommRing R] {n k : ℕ} :
    padTop R n k * (padTop R n k)ᵀ = 1 := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]

@[local simp] private theorem padBot_mul_transpose {R : Type*} [CommRing R] {n k : ℕ} :
    padBot R n k * (padBot R n k)ᵀ = 1 := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]

@[local simp] private theorem padTop_mul_padBot_transpose {R : Type*} [CommRing R] {n k : ℕ} :
    padTop R n k * (padBot R n k)ᵀ = 0 := by
  ext i j
  simp [Matrix.mul_apply, show Fin.castAdd k i ≠ Fin.natAdd n j from
    Fin.ne_of_val_ne (by simp; omega)]

@[local simp] private theorem padBot_mul_padTop_transpose {R : Type*} [CommRing R] {n k : ℕ} :
    padBot R n k * (padTop R n k)ᵀ = 0 := by
  rw [← transpose_transpose (padBot R n k * _), transpose_mul, transpose_transpose,
    padTop_mul_padBot_transpose, transpose_zero]

private theorem padTop_transpose_mul_add {R : Type*} [CommRing R] {n k : ℕ} :
    (padTop R n k)ᵀ * padTop R n k + (padBot R n k)ᵀ * padBot R n k = 1 := by
  have hne (i : Fin n) (j : Fin k) : Fin.castAdd k i ≠ Fin.natAdd n j :=
    Fin.ne_of_val_ne (by simp; omega)
  ext a b
  induction a using Fin.addCases <;> induction b using Fin.addCases <;>
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm, hne]

/-! ### The block formula for `cpOp (barKraus A k)` -/

section BlockFormula

variable {R : Type*} [CommRing R]

private theorem sum_conj_single {N : Type*} [Fintype N] {p q : ℕ}
    (G : Matrix N (Fin p) R) (H : Matrix (Fin q) N R) (Y : Matrix N N R) :
    ∑ t : Fin (p * q),
        (G * single (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 (1 : R) * H) * Y *
          (G * single (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 (1 : R) * H)ᵀ =
      (H * Y * Hᵀ).trace • (G * Gᵀ) := by
  have hsingle (X : Matrix (Fin q) (Fin q) R) :
      ∑ x : Fin p × Fin q, single x.1 x.2 (1 : R) * X * (single x.1 x.2 (1 : R))ᵀ =
        X.trace • (1 : Matrix (Fin p) (Fin p) R) := by
    simp only [transpose_single, single_mul_mul_single, one_mul, mul_one, Fintype.sum_prod_type]
    exact Matrix.ext fun i j => by simp [Matrix.single, Matrix.trace, Matrix.one_apply, ite_and]
  rw [finProdFinEquiv.symm.sum_comp fun x =>
    (G * single x.1 x.2 (1 : R) * H) * Y * (G * single x.1 x.2 (1 : R) * H)ᵀ]
  simp only [show ∀ x : Fin p × Fin q, (G * single x.1 x.2 (1 : R) * H) * Y *
      (G * single x.1 x.2 (1 : R) * H)ᵀ =
      G * (single x.1 x.2 (1 : R) * (H * Y * Hᵀ) * (single x.1 x.2 (1 : R))ᵀ) * Gᵀ from
      fun _ => by simp only [transpose_mul, Matrix.mul_assoc],
    ← Matrix.sum_mul, ← Matrix.mul_sum, hsingle, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- **Block formula** for the operator of `barKraus A k`: writing `E = padTop`, `F = padBot`,
`cpOp (barKraus A k) Y = Eᵀ T(E Y Eᵀ) E + tr(F Y Fᵀ) • Eᵀ E + tr(E Y Eᵀ) • Fᵀ F`. -/
theorem cpOp_barKraus {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) R) (k : ℕ)
    (Y : Matrix (Fin (n + k)) (Fin (n + k)) R) :
    cpOp (barKraus A k) Y =
      (padTop R n k)ᵀ * cpOp A (padTop R n k * Y * (padTop R n k)ᵀ) * padTop R n k +
        (padBot R n k * Y * (padBot R n k)ᵀ).trace • ((padTop R n k)ᵀ * padTop R n k) +
        (padTop R n k * Y * (padTop R n k)ᵀ).trace • ((padBot R n k)ᵀ * padBot R n k) := by
  conv_lhs => unfold cpOp
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [barKraus, Fin.append_left, Fin.append_right, sum_conj_single, transpose_transpose,
    ← add_assoc]
  simp only [cpOp, Matrix.mul_sum, Matrix.sum_mul, transpose_mul, transpose_transpose,
    Matrix.mul_assoc]

end BlockFormula

/-! ### Rank bookkeeping for block-diagonal operators -/

section Rank

variable {n k : ℕ}

private theorem padTop_conj_inv {R : Type*} [CommRing R] {n k : ℕ}
    (X : Matrix (Fin n) (Fin n) R) :
    padTop R n k * ((padTop R n k)ᵀ * X * padTop R n k) * (padTop R n k)ᵀ = X := by
  simp only [← Matrix.mul_assoc, padTop_mul_transpose, Matrix.one_mul]
  rw [Matrix.mul_assoc, padTop_mul_transpose, Matrix.mul_one]

private theorem rank_padTop_conj (X : Matrix (Fin n) (Fin n) ℝ) :
    ((padTop ℝ n k)ᵀ * X * padTop ℝ n k).rank = X.rank :=
  le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) <| by
    conv_lhs => rw [← padTop_conj_inv (k := k) X]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- For `τ ≠ 0`, `rank (Eᵀ P E + τ • Fᵀ F) = rank P + k`. -/
private theorem rank_padTop_conj_add_smul (P : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    ((padTop ℝ n k)ᵀ * P * padTop ℝ n k + τ • ((padBot ℝ n k)ᵀ * padBot ℝ n k)).rank =
      P.rank + k := by
  set E := padTop ℝ n k
  set F := padBot ℝ n k
  set M := Eᵀ * P * E + τ • (Fᵀ * F)
  have hEM : E * M = P * E := by simp [M, E, F, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc]
  have hFM : F * M = τ • F := by simp [M, E, F, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc]
  have hMEt : M * Eᵀ = Eᵀ * P := by
    simp [M, E, F, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have hker : LinearMap.ker M.mulVecLin = (LinearMap.ker P.mulVecLin).map Eᵀ.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_map, mulVecLin_apply]
    refine ⟨fun hv => ⟨E *ᵥ v, by rw [mulVec_mulVec, ← hEM, ← mulVec_mulVec, hv, mulVec_zero], ?_⟩,
      fun ⟨w, hw, hwv⟩ => by rw [← hwv, mulVec_mulVec, hMEt, ← mulVec_mulVec, hw, mulVec_zero]⟩
    have hFv : F *ᵥ v = 0 := (smul_eq_zero.mp <| by
      rw [← smul_mulVec, ← hFM, ← mulVec_mulVec, hv, mulVec_zero]).resolve_left hτ
    conv_rhs => rw [← one_mulVec v, ← padTop_transpose_mul_add (n := n) (k := k), add_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec]
    simp [E, F, hFv]
  have hinj : Function.Injective Eᵀ.mulVecLin := fun u w h => by
    simpa only [E, mulVecLin_apply, mulVec_mulVec, padTop_mul_transpose, one_mulVec] using
      congrArg (E *ᵥ ·) h
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [hker, (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm] at h1
  simp only [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at h1 h2
  omega

/-- A PSD matrix whose compression `B Y Bᵀ` has zero trace satisfies `Y Bᵀ = 0`. -/
private theorem mul_transpose_eq_zero_of_trace_eq_zero {N q : Type*} [Fintype N] [Fintype q]
    {Y : Matrix N N ℝ} (hY : Y.PosSemidef) (B : Matrix q N ℝ) (h : (B * Y * Bᵀ).trace = 0) :
    Y * Bᵀ = 0 := by
  have hdiag (j : q) : (B * Y * Bᵀ) j j = B j ⬝ᵥ (Y *ᵥ B j) := by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, dotProduct, mulVec]
  have hz : ∀ j : q, B j ⬝ᵥ (Y *ᵥ B j) = 0 := fun j =>
    hdiag j ▸ (sum_eq_zero_iff_of_nonneg fun i _ =>
      by simpa [hdiag i] using hY.dotProduct_mulVec_nonneg (B i)).mp h j (mem_univ j)
  ext a j
  simpa [Matrix.mul_apply, mulVec, dotProduct] using
    congrFun (hY.dotProduct_mulVec_zero_iff.mp (by simpa using hz j)) a

end Rank

/-! ### The reduction lemma -/

/-- **GGOW quantum `c`-to-`1` reduction**
([GargGurvitsOliveiraWigderson2020, subsection "The Quantum Reduction"]): for `k + 1 ≤ n`,
`barKraus A k` is rank-decreasing if and only if `A` is `(k + 1)`-rank-decreasing. -/
theorem isRankDecreasing_barKraus_one_iff {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {k : ℕ} (hk : k + 1 ≤ n) :
    IsRankDecreasing (barKraus A k) 1 ↔ IsRankDecreasing A (k + 1) := by
  set E := padTop ℝ n k
  set F := padBot ℝ n k
  constructor
  · rintro ⟨Y, hY, hr⟩
    rw [cpOp_barKraus] at hr
    have hX11 : (E * Y * Eᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hY.mul_mul_conjTranspose_same E
    have hblock {p q : ℕ} (G : Matrix (Fin p) (Fin (n + k)) ℝ) (H : Matrix (Fin q) (Fin (n + k)) ℝ)
        (hsum : Gᵀ * G + Hᵀ * H = 1) (h0 : (H * Y * Hᵀ).trace = 0) :
        Y = Gᵀ * (G * Y * Gᵀ) * G := by
      have hYH : Y * Hᵀ = 0 := mul_transpose_eq_zero_of_trace_eq_zero hY H h0
      have hHY : H * Y = 0 := by
        simpa [show Yᵀ = Y from by
          simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hY.isHermitian] using
          congrArg transpose hYH
      rw [show Gᵀ * (G * Y * Gᵀ) * G = (Gᵀ * G * Y) * (Gᵀ * G) by simp only [Matrix.mul_assoc],
        show Gᵀ * G * Y = Y by
          simpa [Matrix.add_mul, Matrix.mul_assoc, hHY] using congrArg (· * Y) hsum,
        show Y * (Gᵀ * G) = Y by
          simpa [Matrix.mul_add, ← Matrix.mul_assoc, hYH] using congrArg (Y * ·) hsum]
    by_cases h2 : (F * Y * Fᵀ).trace = 0
    · have hYr : Y.rank = (E * Y * Eᵀ).rank := by
        conv_lhs => rw [hblock E F padTop_transpose_mul_add h2]
        exact rank_padTop_conj _
      by_cases h1 : (E * Y * Eᵀ).trace = 0
      · rw [hYr, show E * Y * Eᵀ = 0 by rw [Matrix.mul_assoc,
          mul_transpose_eq_zero_of_trace_eq_zero hY E h1, Matrix.mul_zero], rank_zero] at hr
        omega
      · refine ⟨E * Y * Eᵀ, hX11, ?_⟩
        rw [h2, zero_smul, add_zero, rank_padTop_conj_add_smul _ h1, hYr] at hr
        omega
    · exfalso
      have hPD :
          (cpOp A (E * Y * Eᵀ) + (F * Y * Fᵀ).trace • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
        PosDef.posSemidef_add (cpOp_posSemidef A hX11)
          (PosDef.one.smul (lt_of_le_of_ne (show (F * Y * Fᵀ).PosSemidef by
            simpa [conjTranspose_eq_transpose_of_trivial] using
              hY.mul_mul_conjTranspose_same F).trace_nonneg (Ne.symm h2)))
      rw [show Eᵀ * cpOp A (E * Y * Eᵀ) * E + (F * Y * Fᵀ).trace • (Eᵀ * E) =
          Eᵀ * (cpOp A (E * Y * Eᵀ) + (F * Y * Fᵀ).trace • (1 : Matrix (Fin n) (Fin n) ℝ)) * E by
        simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]] at hr
      by_cases h1 : (E * Y * Eᵀ).trace = 0
      · have hYr : Y.rank ≤ k := by
          conv_lhs =>
            rw [hblock F E ((add_comm (Fᵀ * F) (Eᵀ * E)).trans padTop_transpose_mul_add) h1]
          exact (rank_mul_le_right _ _).trans (by simpa using rank_le_card_height F)
        rw [h1, zero_smul, add_zero, rank_padTop_conj, rank_of_isUnit _ hPD.isUnit,
          Fintype.card_fin] at hr
        omega
      · have : Y.rank ≤ n + k := by simpa using rank_le_card_height Y
        rw [rank_padTop_conj_add_smul _ h1, rank_of_isUnit _ hPD.isUnit, Fintype.card_fin] at hr
        omega
  · rintro ⟨X, hX, hr⟩
    have hXtr : X.trace ≠ 0 := fun h0 => by
      have hX0 := mul_transpose_eq_zero_of_trace_eq_zero hX 1
        (by rwa [Matrix.one_mul, transpose_one, Matrix.mul_one])
      rw [transpose_one, Matrix.mul_one] at hX0
      simp [hX0] at hr
    refine ⟨Eᵀ * X * E, by simpa [conjTranspose_eq_transpose_of_trivial] using
      hX.mul_mul_conjTranspose_same Eᵀ, ?_⟩
    rw [cpOp_barKraus, padTop_conj_inv,
      show F * (Eᵀ * X * E) * Fᵀ = 0 by simp [E, F, ← Matrix.mul_assoc],
      trace_zero, zero_smul, add_zero, rank_padTop_conj_add_smul _ hXtr, rank_padTop_conj]
    omega

/-- `barKraus` commutes with coefficientwise ring homomorphisms. -/
private theorem barKraus_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (fun l => (barKraus A k l).map f) = barKraus (fun l => (A l).map f) k := by
  have hE : (padTop R n k).map f = padTop S n k :=
    Matrix.ext fun i j => by simp [padTop, apply_ite f]
  have hF : (padBot R n k).map f = padBot S n k :=
    Matrix.ext fun i j => by simp [padBot, apply_ite f]
  funext l
  induction l using Fin.addCases with
  | left l => simp [barKraus, Matrix.map_mul, transpose_map, hE]
  | right l =>
    induction l using Fin.addCases <;>
      simp [barKraus, Matrix.map_mul, transpose_map, hE, hF, map_single]

/-! ### Exact Algorithm G: soundness -/

section Soundness

variable {m n : ℕ}

private theorem isRankDecreasing_conj {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {B C : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) (hC : IsUnit C.det) {c : ℕ}
    (h : IsRankDecreasing A c) : IsRankDecreasing (fun i => B * A i * C) c := by
  obtain ⟨X, hX, hr⟩ := h
  have hCi : IsUnit C⁻¹.det := isUnit_nonsing_inv_det _ hC
  have hCX : C * (C⁻¹ * X * (C⁻¹)ᵀ) * Cᵀ = X := by
    simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hC, Matrix.one_mul]
    rw [Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv _ hC, transpose_one, Matrix.mul_one]
  refine ⟨C⁻¹ * X * (C⁻¹)ᵀ, by simpa [conjTranspose_eq_transpose_of_trivial] using
    hX.mul_mul_conjTranspose_same C⁻¹, ?_⟩
  rwa [cpOp_scale, hCX, rank_mul_eq_left_of_isUnit_det Bᵀ _ (by rwa [det_transpose]),
    rank_mul_eq_right_of_isUnit_det B _ hB,
    rank_mul_eq_left_of_isUnit_det (C⁻¹)ᵀ _ (by rwa [det_transpose]),
    rank_mul_eq_right_of_isUnit_det C⁻¹ _ hCi]

private theorem scaleNorm_step {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {op : (Fin m → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {norm : (Fin m → Matrix (Fin n) (Fin n) ℝ) → (Fin m → Matrix (Fin n) (Fin n) ℝ)}
    (hB : B = 0 ∨ IsRankDecreasing B 1)
    (hzero : norm 0 = 0)
    (hpsd : ∀ C, (op C).PosSemidef)
    (hdet0 : ∀ C, (CFC.sqrt (op C))⁻¹ = 0 → norm C = 0)
    (hnorm1 : ∀ C, (op C).PosDef → op (norm C) = 1)
    (hconj : ∀ C, IsUnit ((CFC.sqrt (op C))⁻¹.det) → IsRankDecreasing C 1 →
      IsRankDecreasing (norm C) 1) :
    norm B = 0 ∨ (IsRankDecreasing (norm B) 1 ∧ op (norm B) = 1) := by
  rcases hB with rfl | hB
  · exact Or.inl hzero
  have : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ op B := (hpsd B).nonneg
  have hdet_sq : (CFC.sqrt (op B)).det ^ 2 = (op B).det := by
    rw [sq, ← det_mul, ← sq, CFC.sq_sqrt (op B)]
  by_cases hdet : (op B).det = 0
  · exact Or.inl (hdet0 B (nonsing_inv_apply_not_isUnit _
      (by simp [sq_eq_zero_iff.mp (hdet_sq.trans hdet)])))
  · exact Or.inr ⟨hconj B (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr fun h0 =>
      hdet (by simp [← hdet_sq, h0]))) hB,
      hnorm1 B ((hpsd B).posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr hdet)))⟩

/-- Along a rank-decreasing input, every Algorithm G iterate is either the zero tuple or a
normalized rank-decreasing tuple. -/
private theorem exactIter_zero_or_normalized {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (h : IsRankDecreasing A 1) (j : ℕ) :
    exactIter A j = 0 ∨ (IsRankDecreasing (exactIter A j) 1 ∧
      (cpOp (exactIter A j) 1 = 1 ∨ cpDual (exactIter A j) 1 = 1)) := by
  have hR {B : Fin m → Matrix (Fin n) (Fin n) ℝ} (hB : B = 0 ∨ IsRankDecreasing B 1) :
      rightNorm B = 0 ∨ (IsRankDecreasing (rightNorm B) 1 ∧ cpDual (rightNorm B) 1 = 1) :=
    scaleNorm_step hB (funext fun i => by simp [rightNorm])
      (fun C => cpDual_posSemidef C PosSemidef.one)
      (fun C h0 => funext fun i => by simp [rightNorm, h0]) (fun _ => cpDual_rightNorm_one)
      (fun C hC h1 => show IsRankDecreasing (fun i => C i * _) 1 by
        simpa only [Matrix.one_mul] using isRankDecreasing_conj (B := 1) (by simp) hC h1)
  induction j with
  | zero => exact (hR (Or.inr h)).imp_right fun ⟨hr, hn⟩ => ⟨hr, Or.inr hn⟩
  | succ j ih =>
    simp only [exactIter]
    split_ifs
    · exact (scaleNorm_step (ih.imp_right And.left) (funext fun i => by simp [leftNorm])
        (fun C => cpOp_posSemidef C PosSemidef.one)
        (fun C h0 => funext fun i => by simp [leftNorm, h0]) (fun _ => cpOp_leftNorm_one)
        (fun C hC h1 => show IsRankDecreasing (fun i => _ * C i) 1 by
          simpa only [Matrix.mul_one] using
            isRankDecreasing_conj (C := 1) hC (by simp) h1)).imp_right
        fun ⟨hr, hn⟩ => ⟨hr, Or.inl hn⟩
    · exact (hR (ih.imp_right And.left)).imp_right fun ⟨hr, hn⟩ => ⟨hr, Or.inr hn⟩

/-- **Soundness of Algorithm G** ([Gurvits2004]; [GargGurvitsOliveiraWigderson2020, Sec. 2.2,
Theorem 2.12, pp. 22–23, and Theorem 2.14, p. 24]): if some iterate satisfies `dsDist < 1 / n`,
then the input is rank non-decreasing. No integrality or normalization hypothesis is needed. -/
theorem not_isRankDecreasing_of_exactIter_dsDist_lt (hn : 1 ≤ n)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (j : ℕ)
    (hds : dsDist (exactIter A j) < 1 / (n : ℝ)) : ¬ IsRankDecreasing A 1 := fun h => by
  rcases exactIter_zero_or_normalized h j with h0 | ⟨hr, hnorm⟩
  · simp only [h0, dsDist, cpOp, cpDual, Pi.zero_apply, transpose_zero, Matrix.zero_mul,
      Matrix.mul_zero, Finset.sum_const_zero, zero_sub, neg_one_sq, trace_one,
      Fintype.card_fin] at hds
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hle : 1 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hn'
    linarith
  · exact not_isRankDecreasing_of_dsDist_lt hn hnorm hds hr

end Soundness

/-! ### Exact Algorithm G: completeness with the corrected iteration count -/

/-- Iteration count `2 + 216 * n ^ 2 * Nat.clog 2 (M * m * n)` of Algorithm G at threshold
`1 / (12 n)` (leaving room for the rational truncation of Algorithm G'). -/
@[expose] def ggowIterBound (n m M : ℕ) : ℕ := 2 + 216 * n ^ 2 * Nat.clog 2 (M * m * n)

private theorem exp_neg_ggowIterBound_lt {n m M : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hM : 1 ≤ M) :
    Real.exp (-(ggowIterBound n m M : ℝ) * (1 / (12 * (n : ℝ))) / 6) <
      ((M * m * n : ℝ) ^ (3 * n))⁻¹ := by
  set c := Nat.clog 2 (M * m * n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hLpos : (0 : ℝ) < M * m * n := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hM hm) hn
  have hlog : Real.log (M * m * n : ℝ) ≤ c :=
    ((Real.log_le_log hLpos (by exact_mod_cast Nat.le_pow_clog (by norm_num) (M * m * n))).trans_eq
      (Real.log_pow 2 c)).trans (mul_le_of_le_one_right (Nat.cast_nonneg c)
        ((Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])))
  rw [← Real.exp_log (pow_pos hLpos (3 * n)), ← Real.exp_neg, Real.exp_lt_exp, Real.log_pow]
  push_cast [ggowIterBound]
  have key : -(2 + 216 * (n : ℝ) ^ 2 * c) * (1 / (12 * n)) / 6 = -(1 / (36 * n) + 3 * n * c) := by
    field_simp
    ring
  linarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 3 * n),
    (by positivity : (0 : ℝ) < 1 / (36 * n))]

/-- Conditional completeness step for exact Algorithm G (not the unconditional
[GargGurvitsOliveiraWigderson2020, Sec. 2.2, Theorem 2.14, p. 24]; after [Gurvits2004] and
[GargGurvitsOliveiraWigderson2020, Sec. 2.2, Theorem 2.14, p. 24; Sec. 2.3, Theorem 2.20, p. 28];
unconditional capacity lower bounds and blow-up witness construction remain open on
[#11594](https://github.com/cslib-community/cslib-frontier/issues/11594)): for an integer rank
non-decreasing Kraus tuple with entries bounded by `M` and an explicit caller-supplied small-norm
blow-up witness `D`, some iterate `j ≤ ggowIterBound n m M` has
`dsDist (exactIter A j) < 1 / (12 n)`. -/
theorem exists_exactIter_dsDist_lt_of_blowup {m n d M : ℕ} (hn : 1 ≤ n)
    (hd : 1 ≤ d) (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i r c, |A i r c| ≤ (M : ℤ)) (D : Fin m → Matrix (Fin d) (Fin d) ℕ)
    (hdet_ne : (∑ i : Fin m, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ A i).det ≠ 0)
    (hnorm : ∑ i : Fin m, ∑ k : Fin d, ∑ l : Fin d, (D i k l) ^ 2 ≤ n ^ 2 * d)
    (hnd : ¬ IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1) :
    ∃ j ≤ ggowIterBound n m M,
      dsDist (exactIter (fun i => (A i).map (Int.cast : ℤ → ℝ)) j) < 1 / (12 * (n : ℝ)) := by
  have hcp_ne : cpOp (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 ≠ 0 := fun h0 =>
    hnd ⟨1, Matrix.PosSemidef.one, by
      rw [h0, Matrix.rank_zero, Matrix.rank_one, Fintype.card_fin]
      omega⟩
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => hcp_ne (by subst hm0; simp [cpOp])
  have hM : 1 ≤ M := Nat.pos_of_ne_zero fun hM0 => hcp_ne <| by
    subst hM0
    have hA0 (i) : (A i).map (Int.cast : ℤ → ℝ) = 0 := by
      ext r c
      simpa using abs_nonpos_iff.mp (by simpa using hA i r c)
    simp [cpOp, hA0]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact exists_exactIter_dsDist_lt hn hnd
    ((div_le_one (by positivity)).mpr (by linarith))
    ((exp_neg_ggowIterBound_lt hn hm hM).trans_le
      (inv_pow_le_capacity_rightNorm_of_blowup hn hd A hA D hdet_ne hnorm))

/-- Conditional decision-equivalence step for exact Algorithm G (not the unconditional
[GargGurvitsOliveiraWigderson2020, Sec. 2.2, Theorem 2.14, p. 24]; unconditional capacity lower
bounds and blow-up witness construction remain open on
[#11594](https://github.com/cslib-community/cslib-frontier/issues/11594)): given a caller-supplied
hypothesis producing a small-norm blow-up witness for rank non-decreasing inputs, an integer Kraus
tuple is rank non-decreasing if and only if one of the first `ggowIterBound n m M + 1` iterates has
`dsDist < 1 / (12 n)`. -/
theorem exists_exactIter_dsDist_lt_iff_of_blowup {m n M : ℕ} (hn : 1 ≤ n)
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hwit : ¬ IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 →
      ∃ d, 1 ≤ d ∧ ∃ D : Fin m → Matrix (Fin d) (Fin d) ℕ,
        (∑ i : Fin m, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ A i).det ≠ 0 ∧
          ∑ i : Fin m, ∑ k : Fin d, ∑ l : Fin d, (D i k l) ^ 2 ≤ n ^ 2 * d) :
    (∃ j ≤ ggowIterBound n m M,
        dsDist (exactIter (fun i => (A i).map (Int.cast : ℤ → ℝ)) j) < 1 / (12 * (n : ℝ))) ↔
      ¬ IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 :=
  ⟨fun ⟨j, _, hj⟩ => not_isRankDecreasing_of_exactIter_dsDist_lt hn _ j
      (hj.trans_le (one_div_le_one_div_of_le (by exact_mod_cast hn) (by
        have : (0 : ℝ) < n := by exact_mod_cast hn
        linarith))),
    fun hnd => let ⟨d, hd, D, hdet, hnorm⟩ := hwit hnd
      exists_exactIter_dsDist_lt_of_blowup hn hd A hA D hdet hnorm hnd⟩

/-! ### Maximal rank decrease and the oracle scan -/

/-- `IsRankDecreasing A 0` always holds (take `X = 0`). -/
theorem isRankDecreasing_zero {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    IsRankDecreasing A 0 :=
  ⟨0, PosSemidef.zero, by simp [cpOp]⟩

/-- Rank decrease is monotone in the amount `c`. -/
theorem IsRankDecreasing.mono {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {c c' : ℕ}
    (h : IsRankDecreasing A c') (hc : c ≤ c') : IsRankDecreasing A c :=
  let ⟨X, hX, hr⟩ := h
  ⟨X, hX, by omega⟩

open scoped Classical in
/-- The largest `c ≤ n` with `IsRankDecreasing A c`. -/
@[expose] noncomputable def maxRankDecrease {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    ℕ :=
  Nat.findGreatest (IsRankDecreasing A) n

theorem maxRankDecrease_le {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    maxRankDecrease A ≤ n := by
  classical
  exact Nat.findGreatest_le n

/-- For `c ≤ n`, `A` is `c`-rank-decreasing exactly when `c ≤ maxRankDecrease A`. -/
theorem isRankDecreasing_iff_le_maxRankDecrease {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) {c : ℕ} (hc : c ≤ n) :
    IsRankDecreasing A c ↔ c ≤ maxRankDecrease A := by
  classical
  exact ⟨Nat.le_findGreatest hc,
    (Nat.findGreatest_spec (Nat.zero_le n) (isRankDecreasing_zero A)).mono⟩

/-- Oracle scan: the largest `c ≤ n` such that `c = 0` or the oracle rejects
`barKraus A (c - 1)` (at most `n` oracle calls). -/
@[expose] def maxRankDecreaseVia
    (oracle : (N K : ℕ) → (Fin K → Matrix (Fin N) (Fin N) ℤ) → Bool) {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  Nat.findGreatest (fun c => c = 0 ∨ oracle _ _ (barKraus A (c - 1)) = false) n

/-- **Correctness of the oracle scan**: with any exact Boolean oracle for `1`-rank-decrease, the
scan over `barKraus` instances computes `maxRankDecrease`. -/
theorem maxRankDecreaseVia_eq
    (oracle : (N K : ℕ) → (Fin K → Matrix (Fin N) (Fin N) ℤ) → Bool)
    (hor : ∀ N K (B : Fin K → Matrix (Fin N) (Fin N) ℤ),
      oracle N K B = true ↔ ¬ IsRankDecreasing (fun i => (B i).map (Int.cast : ℤ → ℝ)) 1)
    {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ) :
    maxRankDecreaseVia oracle A = maxRankDecrease (fun i => (A i).map (Int.cast : ℤ → ℝ)) := by
  classical
  let P (c : ℕ) : Prop := c = 0 ∨ oracle _ _ (barKraus A (c - 1)) = false
  have hP (c : ℕ) (hc : c ≤ n) : P c ↔
      IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · exact iff_of_true (Or.inl rfl) (isRankDecreasing_zero _)
    · have hiff := isRankDecreasing_barKraus_one_iff
        (fun i => (A i).map (Int.cast : ℤ → ℝ)) (k := c - 1) (by omega)
      rw [Nat.sub_add_cancel hpos, ← show (fun i => (barKraus A (c - 1) i).map (Int.cast : ℤ → ℝ)) =
          barKraus (fun i => (A i).map (Int.cast : ℤ → ℝ)) (c - 1) by
        simpa only [Int.coe_castRingHom] using barKraus_map (Int.castRingHom ℝ) A (c - 1)] at hiff
      simp only [P, ← hiff, or_iff_right (Nat.ne_of_gt hpos), Bool.eq_false_iff, ne_eq, hor,
        not_not]
  exact le_antisymm
    (Nat.le_findGreatest (Nat.findGreatest_le n)
      ((hP _ (Nat.findGreatest_le n)).mp
        (Nat.findGreatest_spec (P := P) (Nat.zero_le n) (Or.inl rfl))))
    (Nat.le_findGreatest (Nat.findGreatest_le n)
      ((hP _ (Nat.findGreatest_le n)).mpr
        (Nat.findGreatest_spec (Nat.zero_le n) (isRankDecreasing_zero _))))

end Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling
