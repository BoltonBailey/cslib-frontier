/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.Basic
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.Foundations.Data.MvPolynomial.Determinant
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Large-field linear partition-rank vs. analytic-rank bound

This module proves the integer-`A` specialization of the large-field linear partition-rank upper
bound for arbitrary-order multilinear forms `T : (∀ k : Fin d, V k) →ₘₗ[F] F` (`d ≥ 2`) over
finite fields `F` of arbitrary characteristic ([MoshkovitzZhu2022], arXiv:2211.05780v2,
Theorem 1.6). In [MoshkovitzZhu2022] Theorem 1.6, the bound is stated for real analytic rank
`AR(T)` and `ε ∈ (0, 1]` as `PR(T) ≤ (2 ^ (d - 1) - 1 + ε) · AR(T)` over fields of size
`|F| ≥ C_d · (AR(T) + 1) ^ (d - 2) / ε`. Specializing to a division-free integer upper bound
`A : ℕ` on analytic rank (`Fintype.card F ^ A * (sliceZeroFinset j T).card ≥
∏ k ≠ j, Fintype.card (V k.val)`, i.e. `AR(T) ≤ A`), whenever
`prkFieldThreshold d A ≤ Fintype.card F` (a polynomial threshold in `A` of degree `d - 2`,
without a `1 / ε` factor at integer bounds), we obtain
`HasPartitionRank ((2 ^ (d - 1) - 1) * A) T` (corresponding to `(2 ^ (d - 1) - 1) · ⌈AR(T)⌉`
for general real `AR(T)`). The linear factor `2 ^ (d - 1) - 1` also matches the doubly-exponential
large-field bound of [CohenMoshkovitz2023] (Theorem 1).

The proof reduces arbitrary finite-dimensional vector spaces `V : Fin d → Type*` to a uniform
coordinate space `Fin N → F` via `Cslib.Tensor.exists_fin_surjective_section`, then carries out
the polynomial adjugate-projection tower, Gibbs-walk anchor selection (with Schwartz–Zippel),
and backward induction over iterated Mathlib `DualNumber` rings (`IterDual F lv`) using purely
algebraic and rational-counting arguments (no `Real`, `Complex`, `MeasureTheory`, algebraic
closure, or localization).

## Main definitions

* `Cslib.Tensor.prkFieldThreshold`: explicit polynomial field-size threshold `Q_d(A)` (`Q_2(A) = 2`
  for `d ≤ 2`, degree `d - 2` in `A` for `d ≥ 3`).

## Main results

* `Cslib.Tensor.hasPartitionRank_of_large_field`: integer-`A` specialization of
  [MoshkovitzZhu2022] Theorem 1.6 — over any finite field `F` with
  `prkFieldThreshold d A ≤ Fintype.card F` (`d ≥ 2`, arbitrary characteristic), an integer
  analytic-rank bound `A` implies `HasPartitionRank ((2 ^ (d - 1) - 1) * A) T`.

## References

* [MoshkovitzZhu2022], arXiv:2211.05780v2, Theorem 1.6 (polynomial-threshold large-field bound
  via local-rank Gibbs walk and differential Schur-complement factorization, here formalized for
  integer analytic-rank bounds `A`; see #15021 for the remaining all-finite-fields Theorem 2
  objective).
* [CohenMoshkovitz2023], Theorem 1 (doubly-exponential large-field bound with constant
  `2 ^ (d - 1) - 1`).
-/

public section

namespace Cslib.Tensor

open scoped BigOperators Matrix DualNumber

/-- Explicit polynomial field-size threshold `Q_d(A)` for `hasPartitionRank_of_large_field`:
`Q_2(A) = 2`, and for `d ≥ 3`,
`Q_d(A) = max (2 * d - 2) (2 * ((A + 2) * ∑ j ∈ Finset.range (d - 2), (A + 1) ^ j - (d - 2)))`. -/
@[expose] def prkFieldThreshold (d A : ℕ) : ℕ :=
  if d ≤ 2 then 2
  else
    let μ := ∑ j ∈ Finset.range (d - 2), (A + 1) ^ j
    max (2 * d - 2) (2 * ((A + 2) * μ - (d - 2)))

/-! ### Internal multilinear extension on uniform coordinates -/

section UniformExtension

private def IsMultilinearOn {R : Type*} [CommSemiring R] {d N : ℕ}
    (S : Finset (Fin d)) (Φ : (Fin d → Fin N → R) → R) : Prop :=
  (∀ x y, (∀ k ∈ S, x k = y k) → Φ x = Φ y) ∧
  (∀ k ∈ S, ∀ x (u v : Fin N → R) (a b : R),
    Φ (Function.update x k (a • u + b • v)) =
      a * Φ (Function.update x k u) + b * Φ (Function.update x k v))

private lemma extendZero_update {R : Type*} [Zero R] {d N : ℕ} {S : Finset (Fin d)}
    [DecidableEq ↥S] (m : ∀ _ : ↥S, Fin N → R) (j : ↥S) (w : Fin N → R) :
    (fun k => if h : k ∈ S then Function.update m j w ⟨k, h⟩ else 0) =
      Function.update (fun k => if h : k ∈ S then m ⟨k, h⟩ else 0) j.val w := by
  funext k
  by_cases hk : k = j.val
  · subst hk
    simp only [j.property, ↓reduceDIte, Function.update_self]
  · rw [Function.update_of_ne hk]
    split_ifs with hS
    · exact Function.update_of_ne (fun h : (⟨k, hS⟩ : ↥S) = j => hk (congrArg Subtype.val h)) w m
    · rfl

private def toSubsetMultilinear {R : Type*} [CommSemiring R] {d N : ℕ} {S : Finset (Fin d)}
    {Φ : (Fin d → Fin N → R) → R} (hΦ : IsMultilinearOn S Φ) :
    (∀ _ : ↥S, Fin N → R) →ₘₗ[R] R where
  toFun y := Φ fun k => if h : k ∈ S then y ⟨k, h⟩ else 0
  map_update_add' m j u v := by
    rw [extendZero_update, extendZero_update, extendZero_update]
    simpa only [one_smul, one_mul] using hΦ.2 j.val j.property _ u v 1 1
  map_update_smul' m j c u := by
    rw [extendZero_update, extendZero_update]
    simpa only [zero_smul, add_zero, zero_mul, RingHom.id_apply, smul_eq_mul] using
      hΦ.2 j.val j.property _ u 0 c 0

end UniformExtension

/-! ### Determinantal rank and adjugate projection on square matrices -/

section DeterminantalRank

private noncomputable def detRankFinset {D : Type*} [CommRing D] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) D) : Finset ℕ :=
  open Classical in
  (Finset.range (N + 1)).filter fun r =>
    ∃ (I J : Fin r → Fin N), (M.submatrix I J).det ≠ 0

private lemma zero_mem_detRankFinset {D : Type*} [CommRing D] [IsDomain D] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) D) : 0 ∈ detRankFinset M := by
  simp only [detRankFinset, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and]
  exact ⟨Fin.elim0, Fin.elim0, by
    simp only [Matrix.det_isEmpty, ne_eq, one_ne_zero, not_false_eq_true]⟩

private noncomputable def detRank {D : Type*} [CommRing D] [IsDomain D] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) D) : ℕ :=
  (detRankFinset M).max' ⟨0, zero_mem_detRankFinset M⟩

private lemma detRank_le {D : Type*} [CommRing D] [IsDomain D] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) D) : detRank M ≤ N := by
  have hmem := Finset.max'_mem (detRankFinset M) ⟨0, zero_mem_detRankFinset M⟩
  simp only [detRankFinset, Finset.mem_filter, Finset.mem_range] at hmem
  exact Nat.lt_succ_iff.mp hmem.1

private lemma detRank_witness {D : Type*} [CommRing D] [IsDomain D] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) D) :
    ∃ (I J : Fin (detRank M) → Fin N), (M.submatrix I J).det ≠ 0 := by
  have hmem := Finset.max'_mem (detRankFinset M) ⟨0, zero_mem_detRankFinset M⟩
  simp only [detRankFinset, Finset.mem_filter] at hmem
  exact hmem.2

private lemma detMinor_colInj_and_le {D : Type*} [CommRing D] [IsDomain D] {N s : ℕ}
    {M : Matrix (Fin N) (Fin N) D} {I J : Fin s → Fin N} (hdet : (M.submatrix I J).det ≠ 0) :
    Function.Injective J ∧ s ≤ detRank M := by
  have hJ : Function.Injective J := fun a b hab => by
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne fun c => by
      simp only [Matrix.submatrix_apply, hab])
  have hsN : s ≤ N := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective J hJ
  have hmem : s ∈ detRankFinset M := by
    simp only [detRankFinset, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, I, J, hdet⟩
  exact ⟨hJ, Finset.le_max' _ _ hmem⟩

private lemma adjugate_schur_identity {D : Type*} [CommRing D] [IsDomain D] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) D) {I J : Fin (detRank M) → Fin N}
    (hP : (M.submatrix I J).det ≠ 0) (i₀ j₀ : Fin N) :
    (M.submatrix I J).det * M i₀ j₀ =
      ∑ α : Fin (detRank M), ∑ β : Fin (detRank M),
        M i₀ (J α) * (M.submatrix I J).adjugate α β * M (I β) j₀ := by
  set B := M.submatrix I J
  set P := B.det
  let b : Matrix (Fin (detRank M)) (Fin 1) D := fun β _ => M (I β) j₀
  let c : Matrix (Fin 1) (Fin (detRank M)) D := fun _ α => M i₀ (J α)
  let d : Matrix (Fin 1) (Fin 1) D := fun _ _ => M i₀ j₀
  let Mat := Matrix.fromBlocks B b c d
  let L := Matrix.fromBlocks (1 : Matrix (Fin (detRank M)) (Fin (detRank M)) D) 0
    (-(c * B.adjugate)) (P • (1 : Matrix (Fin 1) (Fin 1) D))
  have hdetMat : Mat.det = 0 := by
    let I' : Fin (detRank M) ⊕ Fin 1 → Fin N := Sum.elim I (fun _ => i₀)
    let J' : Fin (detRank M) ⊕ Fin 1 → Fin N := Sum.elim J (fun _ => j₀)
    have hblk : Mat = M.submatrix I' J' := by ext a b; cases a <;> cases b <;> rfl
    rw [hblk]
    by_contra hne
    have hre : (M.submatrix (I' ∘ finSumFinEquiv.symm) (J' ∘ finSumFinEquiv.symm)).det ≠ 0 := by
      have heq : M.submatrix (I' ∘ finSumFinEquiv.symm) (J' ∘ finSumFinEquiv.symm) =
          Matrix.reindex finSumFinEquiv finSumFinEquiv (M.submatrix I' J') := by ext a b; rfl
      rwa [heq, Matrix.det_reindex_self]
    have hle := (detMinor_colInj_and_le hre).2
    omega
  have hLN : L * Mat = Matrix.fromBlocks B b 0
      (-(c * B.adjugate) * b + (P • (1 : Matrix (Fin 1) (Fin 1) D)) * d) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
    · simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
    · rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.one_mul, neg_add_cancel]
  have hdetL : L.det = P := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_fin_one]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have h22 : (-(c * B.adjugate) * b + (P • (1 : Matrix (Fin 1) (Fin 1) D)) * d) 0 0 =
      P * M i₀ j₀ - ∑ α : Fin (detRank M), ∑ β : Fin (detRank M),
        M i₀ (J α) * B.adjugate α β * M (I β) j₀ := by
    rw [Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, sub_eq_neg_add]
    congr 1
    rw [neg_inj, Matrix.mul_apply]
    simp only [Matrix.mul_apply]
    dsimp only [b, c]
    sum_ring
  have hzero : P * (P * M i₀ j₀ - ∑ α : Fin (detRank M), ∑ β : Fin (detRank M),
      M i₀ (J α) * B.adjugate α β * M (I β) j₀) = 0 := by
    have hdetLN : (L * Mat).det = P * (P * M i₀ j₀ - ∑ α, ∑ β,
        M i₀ (J α) * B.adjugate α β * M (I β) j₀) := by
      rw [hLN, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one, h22]
    rw [← hdetLN, Matrix.det_mul, hdetL, hdetMat, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hP)

private lemma exists_submatrix_det_ne_zero_of_le {D : Type*} [CommRing D] [IsDomain D] {N s : ℕ}
    (M : Matrix (Fin N) (Fin N) D) (hs : s ≤ detRank M) :
    ∃ (I J : Fin s → Fin N), (M.submatrix I J).det ≠ 0 := by
  suffices hstep : ∀ t : ℕ,
      (∃ I J : Fin (t + 1) → Fin N, (M.submatrix I J).det ≠ 0) →
      (∃ I J : Fin t → Fin N, (M.submatrix I J).det ≠ 0) by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hs
    induction k generalizing s with
    | zero =>
      obtain rfl : s = detRank M := by omega
      exact detRank_witness M
    | succ k ih => exact hstep s (ih (s := s + 1) (by omega) (by omega))
  intro t ⟨I, J, hne⟩
  rw [Matrix.det_succ_row_zero] at hne
  have hex : ∃ j : Fin (t + 1), (-1 : D) ^ (j : ℕ) * M (I 0) (J j) *
      ((M.submatrix I J).submatrix Fin.succ j.succAbove).det ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero fun j _ => hall j)
  rcases hex with ⟨j, hj⟩
  exact ⟨I ∘ Fin.succ, J ∘ j.succAbove, fun h0 => hj (by
    change _ * (M.submatrix (I ∘ Fin.succ) (J ∘ j.succAbove)).det ≠ 0 at hj
    exact (mul_eq_zero_of_right _ h0))⟩

private def adjProj {D : Type*} [CommRing D] {N r : ℕ} (M : Matrix (Fin N) (Fin N) D)
    (I J : Fin r → Fin N) : (Fin N → D) →ₗ[D] (Fin N → D) where
  toFun v :=
    (M.submatrix I J).det • v -
      ∑ α : Fin r,
        (∑ β : Fin r, (M.submatrix I J).adjugate α β * M.mulVec v (I β)) •
          Pi.single (J α) (1 : D)
  map_add' u v := by
    ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Matrix.mulVec_add]
    sum_ring
  map_smul' c v := by
    ext k
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply,
      Matrix.mulVec_smul]
    sum_ring

private lemma mulVec_adjProj_eq_zero {D : Type*} [CommRing D] [IsDomain D] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) D) {I J : Fin (detRank M) → Fin N}
    (hP : (M.submatrix I J).det ≠ 0) (v : Fin N → D) :
    M.mulVec (adjProj M I J v) = 0 := by
  funext i₀
  simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [sub_eq_zero, Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_single_one, Matrix.col_apply]
  simp only [Matrix.mulVec, dotProduct]
  have h1 : (M.submatrix I J).det * ∑ j₀ : Fin N, M i₀ j₀ * v j₀ =
      ∑ j₀ : Fin N, (∑ α, ∑ β, M i₀ (J α) * (M.submatrix I J).adjugate α β * M (I β) j₀) *
        v j₀ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₀ _ => ?_
    rw [← mul_assoc, adjugate_schur_identity M hP i₀ j₀]
  rw [h1]
  sum_ring

private lemma adjProj_map {D F : Type*} [CommRing D] [CommRing F] (φ : D →+* F)
    {N r : ℕ} (M : Matrix (Fin N) (Fin N) D) (I J : Fin r → Fin N)
    (v : Fin N → D) (k : Fin N) :
    φ (adjProj M I J v k) = adjProj (M.map φ) I J (fun j => φ (v j)) k := by
  have hsub : (M.map φ).submatrix I J = φ.mapMatrix (M.submatrix I J) := rfl
  simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, map_sub, map_mul, map_sum, hsub,
    RingHom.map_det, ← RingHom.map_adjugate]
  congr 1
  refine Finset.sum_congr rfl fun α _ => congrArg₂ (· * ·)
    (Finset.sum_congr rfl fun β _ => by
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mulVec, dotProduct,
        map_sum, map_mul])
    (by simp only [Pi.single_apply]; split_ifs <;> simp only [map_one, map_zero])

private lemma detRank_map_eq {D F : Type*} [CommRing D] [IsDomain D] [Field F]
    (φ : D →+* F) {N : ℕ} (M : Matrix (Fin N) (Fin N) D)
    {I J : Fin (detRank M) → Fin N} (hφP : φ (M.submatrix I J).det ≠ 0) :
    detRank (M.map φ) = detRank M := by
  apply le_antisymm
  · obtain ⟨I', J', hne⟩ := detRank_witness (M.map φ)
    have hdet' : φ (M.submatrix I' J').det ≠ 0 := by
      change (φ.mapMatrix (M.submatrix I' J')).det ≠ 0 at hne
      rwa [← RingHom.map_det] at hne
    exact (detMinor_colInj_and_le (fun h0 => hdet' (by rw [h0, map_zero]))).2
  · have hdet : ((M.map φ).submatrix I J).det ≠ 0 := by
      change (φ.mapMatrix (M.submatrix I J)).det ≠ 0
      rwa [← RingHom.map_det]
    exact (detMinor_colInj_and_le hdet).2

private lemma adjProj_range_ker_finrank {F : Type*} [Field F] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) F) {I J : Fin (detRank M) → Fin N}
    (hP : (M.submatrix I J).det ≠ 0) :
    LinearMap.range (adjProj M I J) = LinearMap.ker M.mulVecLin ∧
      Module.finrank F (LinearMap.ker (adjProj M I J)) = detRank M ∧
      Module.finrank F (LinearMap.ker M.mulVecLin) + detRank M = N := by
  set B := M.submatrix I J with hBdef
  set P := B.det with hPdef
  have hrange : LinearMap.range (adjProj M I J) = LinearMap.ker M.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩; exact mulVec_adjProj_eq_zero M hP v
    · intro y hy
      refine ⟨P⁻¹ • y, ?_⟩
      have hMy : M.mulVec (P⁻¹ • y) = 0 := by
        rw [Matrix.mulVec_smul, show M.mulVec y = 0 from hy, smul_zero]
      simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, ← hBdef, ← hPdef, hMy,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_smul, sub_zero, smul_smul,
        mul_inv_cancel₀ hP, one_smul]
  have hker : LinearMap.ker (adjProj M I J) =
      Submodule.span F (Set.range fun α : Fin (detRank M) => Pi.single (J α) (1 : F)) := by
    apply le_antisymm
    · intro v hv
      have hveq : P • v = ∑ α, (∑ β, B.adjugate α β * M.mulVec v (I β)) •
          Pi.single (J α) (1 : F) := sub_eq_zero.mp hv
      have hv' : v = ∑ α, (P⁻¹ * ∑ β, B.adjugate α β * M.mulVec v (I β)) •
          Pi.single (J α) (1 : F) := by
        calc v = P⁻¹ • (P • v) := by rw [smul_smul, inv_mul_cancel₀ hP, one_smul]
          _ = _ := by
            rw [hveq, Finset.smul_sum]
            exact Finset.sum_congr rfl fun _ _ => smul_smul _ _ _
      rw [hv']
      exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨γ, rfl⟩
      change adjProj M I J (Pi.single (J γ) (1 : F)) = 0
      simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, ← hBdef, ← hPdef,
        Matrix.mulVec_single_one, Matrix.col_apply]
      have hsum : ∀ α : Fin (detRank M),
          ∑ β, B.adjugate α β * M (I β) (J γ) = if α = γ then P else 0 := fun α => by
        simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero, hBdef, Matrix.submatrix_apply] using
          congrFun (congrFun (Matrix.adjugate_mul B) α) γ
      simp only [hsum, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        sub_self]
  have hli : LinearIndependent F
      (fun α : Fin (detRank M) => (Pi.single (J α) (1 : F) : Fin N → F)) := by
    have hbasis := (Pi.basisFun F (Fin N)).linearIndependent.comp J (detMinor_colInj_and_le hP).1
    simpa only [Function.comp_def, Pi.basisFun_apply] using hbasis
  have hfinKer : Module.finrank F (LinearMap.ker (adjProj M I J)) = detRank M := by
    rw [hker, finrank_span_eq_card hli, Fintype.card_fin]
  have hfinAdd : Module.finrank F (LinearMap.ker M.mulVecLin) + detRank M = N := by
    have hq := LinearMap.finrank_range_add_finrank_ker (adjProj M I J)
    rwa [hrange, hfinKer, Module.finrank_fin_fun] at hq
  exact ⟨hrange, hfinKer, hfinAdd⟩

private lemma card_ker_mulVec_eq {F : Type*} [Field F] [Fintype F] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) F) :
    letI := Classical.decEq F
    (Finset.univ.filter fun v : Fin N → F => M.mulVec v = 0).card =
      Fintype.card F ^ (N - detRank M) := by
  classical
  obtain ⟨I, J, hP⟩ := detRank_witness M
  obtain ⟨_, _, hfinAdd⟩ := adjProj_range_ker_finrank M hP
  have hfilt : (Finset.univ.filter fun v : Fin N → F => M.mulVec v = 0).card =
      Fintype.card (LinearMap.ker M.mulVecLin) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun v => ⟨v.val, (Finset.mem_filter.mp v.property).2⟩
        invFun := fun v => ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hfilt, Module.card_eq_pow_finrank (K := F),
    show Module.finrank F (LinearMap.ker M.mulVecLin) = N - detRank M by omega]

private lemma adjProj_avg_eq {F : Type*} [Field F] [Fintype F] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) F) {I J : Fin (detRank M) → Fin N}
    (hP : (M.submatrix I J).det ≠ 0) (g : (Fin N → F) → ℚ) :
    letI := Classical.decEq F
    (((Finset.univ.filter fun v : Fin N → F => M.mulVec v = 0).card : ℚ)⁻¹ *
      ∑ y ∈ Finset.univ.filter fun v : Fin N → F => M.mulVec v = 0, g y) =
    ((Fintype.card F ^ N : ℕ) : ℚ)⁻¹ * ∑ w : Fin N → F, g (adjProj M I J w) := by
  classical
  obtain ⟨hrange, hfinKer, _⟩ := adjProj_range_ker_finrank M hP
  set K := Finset.univ.filter fun v : Fin N → F => M.mulVec v = 0
  have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin N → F)), adjProj M I J w ∈ K := fun w _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, mulVec_adjProj_eq_zero M hP w⟩
  have hfiber_card : ∀ y ∈ K,
      (Finset.univ.filter fun w : Fin N → F => adjProj M I J w = y).card =
        Fintype.card F ^ detRank M := fun y hy => by
    obtain ⟨w₀, hw₀⟩ : y ∈ LinearMap.range (adjProj M I J) :=
      hrange.symm ▸ (Finset.mem_filter.mp hy).2
    have hcard_ker : Fintype.card (LinearMap.ker (adjProj M I J)) =
        Fintype.card F ^ detRank M := by
      rw [Module.card_eq_pow_finrank (K := F), hfinKer]
    rw [← hcard_ker, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun w => ⟨w.val - w₀, by
          change adjProj M I J (w.val - w₀) = 0
          rw [map_sub, (Finset.mem_filter.mp w.property).2, hw₀, sub_self]⟩
        invFun := fun z => ⟨z.val + w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, show adjProj M I J z.val = 0 from z.property, zero_add, hw₀]⟩⟩
        left_inv := fun w => Subtype.ext (sub_add_cancel w.val w₀)
        right_inv := fun z => Subtype.ext (add_sub_cancel_right z.val w₀) }
  have hsum : ∑ w : Fin N → F, g (adjProj M I J w) =
      ((Fintype.card F ^ detRank M : ℕ) : ℚ) * ∑ y ∈ K, g y := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun w => g (adjProj M I J w)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2],
      Finset.sum_const, nsmul_eq_mul, hfiber_card y hy]
  have hKcard : K.card = Fintype.card F ^ (N - detRank M) := card_ker_mulVec_eq M
  have hpow : (K.card : ℚ) * ((Fintype.card F ^ detRank M : ℕ) : ℚ) =
      ((Fintype.card F ^ N : ℕ) : ℚ) := by
    rw [hKcard]
    exact_mod_cast (by rw [← pow_add, Nat.sub_add_cancel (detRank_le M)] :
      Fintype.card F ^ (N - detRank M) * Fintype.card F ^ detRank M = Fintype.card F ^ N)
  have hne1 : (K.card : ℚ) ≠ 0 := by
    rw [hKcard]; exact_mod_cast (pow_pos Fintype.card_pos (N - detRank M)).ne'
  have hne2 : ((Fintype.card F ^ N : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (pow_pos Fintype.card_pos N).ne'
  rw [hsum, ← mul_assoc]
  apply mul_left_cancel₀ hne2
  rw [← mul_assoc, ← hpow]
  field_simp [hne1, hne2]

private lemma vars_units_int_smul_subset {F σ : Type*} [CommRing F]
    (u : ℤˣ) (p : MvPolynomial σ F) : (u • p).vars ⊆ p.vars := by
  classical
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [one_smul, Finset.Subset.refl]
  · simp only [Units.neg_smul, one_smul, MvPolynomial.vars_neg, Finset.Subset.refl]

private lemma vars_det_submatrix_subset {F σ : Type*} [CommRing F] {N s : ℕ}
    {M : Matrix (Fin N) (Fin N) (MvPolynomial σ F)} {V : Finset σ}
    (hvars : ∀ i j, (M i j).vars ⊆ V) (I J : Fin s → Fin N) :
    ((M.submatrix I J).det).vars ⊆ V := by
  classical
  rw [Matrix.det_apply]
  refine (MvPolynomial.vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun π _ => ?_)
  exact (vars_units_int_smul_subset _ _).trans
    ((MvPolynomial.vars_prod _).trans (Finset.biUnion_subset.mpr fun t _ => hvars _ _))

private lemma totalDegree_adjugate_submatrix_le {F σ : Type*} [CommRing F] {N r μ : ℕ}
    {M : Matrix (Fin N) (Fin N) (MvPolynomial σ F)}
    (hdeg : ∀ i j, (M i j).totalDegree ≤ μ) (I J : Fin r → Fin N) (α β : Fin r) :
    ((M.submatrix I J).adjugate α β).totalDegree ≤ (r - 1) * μ := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  total_degree
  rename_i π _
  set t₀ := π.symm β with ht₀def
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀)]
  have ht₀ : (((M.submatrix I J).updateRow β (Pi.single α 1)) (π t₀) t₀).totalDegree = 0 := by
    simp only [ht₀def, Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.single_apply]
    split_ifs <;> simp only [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_zero]
  rw [ht₀, zero_add]
  calc ∑ t ∈ Finset.univ.erase t₀,
        (((M.submatrix I J).updateRow β (Pi.single α 1)) (π t) t).totalDegree
      ≤ ∑ _t ∈ Finset.univ.erase t₀, μ := Finset.sum_le_sum fun t ht => by
        have hne : π t ≠ β := fun h =>
          (Finset.ne_of_mem_erase ht) (by rw [ht₀def, ← h, Equiv.symm_apply_apply])
        simp only [Matrix.updateRow_ne hne, Matrix.submatrix_apply]
        exact hdeg _ _
    _ = (r - 1) * μ := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t₀),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma totalDegree_adjProj_le {F σ : Type*} [CommRing F] {N r μ d_v : ℕ}
    {M : Matrix (Fin N) (Fin N) (MvPolynomial σ F)}
    (hdeg : ∀ i j, (M i j).totalDegree ≤ μ) (I J : Fin r → Fin N)
    {v : Fin N → MvPolynomial σ F} (hv : ∀ j, (v j).totalDegree ≤ d_v) (ν : Fin N) :
    (adjProj M I J v ν).totalDegree ≤ r * μ + d_v := by
  cases r with
  | zero =>
    simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Matrix.det_isEmpty, one_mul, zero_mul,
      zero_add]
    exact hv ν
  | succ r' =>
    have hdet : ((M.submatrix I J).det).totalDegree ≤ (r' + 1) * μ := by
      simpa only [Fintype.card_fin] using
        Cslib.ForMathlib.MvPolynomial.totalDegree_det_le (M.submatrix I J) μ (fun _ _ => hdeg _ _)
    have hadj : ∀ α β, ((M.submatrix I J).adjugate α β).totalDegree ≤ r' * μ := fun α β => by
      simpa only [Nat.add_sub_cancel] using totalDegree_adjugate_submatrix_le hdeg I J α β
    have hmul : (r' + 1) * μ = r' * μ + μ := by ring
    simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    total_degree [hdet, hadj, hdeg, hv, hmul]

private lemma vars_adjugate_submatrix_subset {F σ : Type*} [CommRing F] {N r : ℕ}
    {M : Matrix (Fin N) (Fin N) (MvPolynomial σ F)} {V : Finset σ}
    (hvars : ∀ i j, (M i j).vars ⊆ V) (I J : Fin r → Fin N) (α β : Fin r) :
    ((M.submatrix I J).adjugate α β).vars ⊆ V := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine (MvPolynomial.vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun π _ => ?_)
  refine (vars_units_int_smul_subset _ _).trans
    ((MvPolynomial.vars_prod _).trans (Finset.biUnion_subset.mpr fun t _ => ?_))
  by_cases h : π t = β
  · simp only [h, Matrix.updateRow_self, Pi.single_apply]
    split_ifs <;> simp only [MvPolynomial.vars_one, MvPolynomial.vars_0, Finset.empty_subset]
  · simp only [Matrix.updateRow_ne h, Matrix.submatrix_apply]
    exact hvars _ _

private lemma vars_adjProj_subset {F σ : Type*} [CommRing F] {N r : ℕ}
    {M : Matrix (Fin N) (Fin N) (MvPolynomial σ F)} {V : Finset σ}
    (hvars : ∀ i j, (M i j).vars ⊆ V) (I J : Fin r → Fin N)
    {v : Fin N → MvPolynomial σ F} (hv : ∀ j, (v j).vars ⊆ V) (ν : Fin N) :
    (adjProj M I J v ν).vars ⊆ V := by
  classical
  simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine (MvPolynomial.vars_sub_subset _).trans (Finset.union_subset
    ((MvPolynomial.vars_mul _ _).trans
      (Finset.union_subset (vars_det_submatrix_subset hvars I J) (hv ν)))
    ((MvPolynomial.vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun α _ =>
      (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
        ((MvPolynomial.vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun β _ =>
          (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
            (vars_adjugate_submatrix_subset hvars I J α β)
            ((MvPolynomial.vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun j _ =>
              (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (hvars _ j) (hv j)))))))
        (by
          simp only [Pi.single_apply]
          split_ifs <;> simp only [MvPolynomial.vars_one, MvPolynomial.vars_0,
            Finset.empty_subset])))))

private lemma schwartz_zippel_half {F σ : Type*} [Field F] [Fintype F] [Fintype σ] [DecidableEq σ]
    {P : MvPolynomial σ F} (hP : P ≠ 0) {D : ℕ} (hdeg : P.totalDegree ≤ D)
    (hq : 2 * D ≤ Fintype.card F) :
    letI := Classical.decEq F
    Fintype.card F ^ Fintype.card σ ≤
      2 * (Finset.univ.filter fun u : σ → F => MvPolynomial.eval u P ≠ 0).card := by
  classical
  set q := Fintype.card F
  set M := Fintype.card σ
  set Z₀ := (Finset.univ.filter fun u : σ → F => MvPolynomial.eval u P = 0).card
  set Z₁ := (Finset.univ.filter fun u : σ → F => MvPolynomial.eval u P ≠ 0).card
  have hsum : Z₀ + Z₁ = q ^ M := by
    simpa only [Finset.card_univ, Fintype.card_fun] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (σ → F)))
        (p := fun u => MvPolynomial.eval u P = 0)
  have hsz : Z₀ * q ≤ D * q ^ M := by
    have h := MvPolynomial.schwartz_zippel_totalDegree_fintype hP (Finset.univ : Finset F)
    simp only [Fintype.piFinset_univ, Finset.card_univ] at h
    have hqpos : (0 : NNRat) < q := by exact_mod_cast Fintype.card_pos (α := F)
    rw [div_le_div_iff₀ (pow_pos hqpos M) hqpos] at h
    have hnat : Z₀ * q ≤ P.totalDegree * q ^ M := by exact_mod_cast h
    exact hnat.trans (Nat.mul_le_mul_right _ hdeg)
  have h2Z₀ : 2 * Z₀ ≤ q ^ M := by
    have hmul : (2 * Z₀) * q ≤ q ^ M * q := calc
      (2 * Z₀) * q = 2 * (Z₀ * q) := by ring
      _ ≤ 2 * (D * q ^ M) := Nat.mul_le_mul_left 2 hsz
      _ = q ^ M * (2 * D) := by ring
      _ ≤ q ^ M * q := Nat.mul_le_mul_left _ hq
    exact Nat.le_of_mul_le_mul_right hmul Fintype.card_pos
  omega

end DeterminantalRank

/-! ### Iterated `DualNumber` rings and disjoint dual-multilinearity -/

section IteratedDual

private abbrev IterDual (F : Type*) : ℕ → Type _
  | 0 => F
  | lv + 1 => DualNumber (IterDual F lv)

private instance iterDualCommRing (F : Type*) [CommRing F] : (lv : ℕ) → CommRing (IterDual F lv)
  | 0 => inferInstance
  | lv + 1 =>
    letI := iterDualCommRing F lv
    inferInstance

private instance iterDualAlgebra (F : Type*) [CommRing F] : (lv : ℕ) → Algebra F (IterDual F lv)
  | 0 => Algebra.id F
  | lv + 1 =>
    letI := iterDualCommRing F lv
    letI := iterDualAlgebra F lv
    inferInstance

private abbrev mkDual {R : Type*} [Add R] [Zero R] (a b : R) : DualNumber R :=
  TrivSqZeroExt.inl a + TrivSqZeroExt.inr b

private def constCoeff (F : Type*) [CommRing F] : (lv : ℕ) → IterDual F lv →ₐ[F] F
  | 0 => AlgHom.id F F
  | lv + 1 => (constCoeff F lv).comp (TrivSqZeroExt.fstHom F (IterDual F lv) (IterDual F lv))

private noncomputable def dualInv (F : Type*) [Field F] : (lv : ℕ) → IterDual F lv → IterDual F lv
  | 0, a => a⁻¹
  | lv + 1, x =>
    let ai := dualInv F lv x.fst
    TrivSqZeroExt.inl ai - TrivSqZeroExt.inr (ai * x.snd * ai)

private lemma mul_dualInv_of_constCoeff_ne_zero {F : Type*} [Field F] :
    ∀ {lv : ℕ} {x : IterDual F lv}, constCoeff F lv x ≠ 0 → x * dualInv F lv x = 1
  | 0, x, hx => mul_inv_cancel₀ hx
  | lv + 1, x, hx => by
    have ih : x.fst * dualInv F lv x.fst = 1 :=
      mul_dualInv_of_constCoeff_ne_zero (lv := lv) hx
    apply TrivSqZeroExt.ext
    · simp only [dualInv, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, sub_zero, TrivSqZeroExt.fst_one, ih]
    · simp only [dualInv, DualNumber.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        sub_zero, zero_sub, TrivSqZeroExt.snd_one]
      calc x.fst * -(dualInv F lv x.fst * x.snd * dualInv F lv x.fst) + x.snd * dualInv F lv x.fst
          = -((x.fst * dualInv F lv x.fst) * (x.snd * dualInv F lv x.fst)) +
              x.snd * dualInv F lv x.fst := by ring
        _ = 0 := by rw [ih]; ring

private def liftDual (F : Type*) [CommRing F] :
    {lv₁ lv₂ : ℕ} → lv₁ ≤ lv₂ → IterDual F lv₁ →ₐ[F] IterDual F lv₂
  | lv₁, 0, h =>
    have h0 : 0 = lv₁ := (Nat.eq_zero_of_le_zero h).symm
    Eq.rec (motive := fun k _ => IterDual F k →ₐ[F] IterDual F 0) (AlgHom.id F _) h0
  | lv₁, lv₂ + 1, h =>
    if hlt : lv₁ ≤ lv₂ then
      (TrivSqZeroExt.inlAlgHom F (IterDual F lv₂) (IterDual F lv₂)).comp (liftDual F hlt)
    else
      have heq : lv₂ + 1 = lv₁ := by omega
      Eq.rec (motive := fun k _ => IterDual F k →ₐ[F] IterDual F (lv₂ + 1)) (AlgHom.id F _) heq

private lemma liftDual_refl {F : Type*} [CommRing F] {lv : ℕ} {h : lv ≤ lv} (x : IterDual F lv) :
    liftDual F h x = x := by
  cases lv with
  | zero => rfl
  | succ lv =>
    simp only [liftDual, show ¬ (lv + 1 ≤ lv) by omega, ↓reduceDIte, AlgHom.id_apply]

private lemma liftDual_succ {F : Type*} [CommRing F] {lv₁ lv₂ : ℕ} (h : lv₁ ≤ lv₂)
    (x : IterDual F lv₁) :
    liftDual F (Nat.le_succ_of_le h) x = TrivSqZeroExt.inl (liftDual F h x) := by
  simp only [liftDual, h, ↓reduceDIte, AlgHom.comp_apply, TrivSqZeroExt.inlAlgHom_apply]

private lemma liftDual_trans {F : Type*} [CommRing F] {lv₁ lv₂ lv₃ : ℕ}
    (h₁ : lv₁ ≤ lv₂) (h₂ : lv₂ ≤ lv₃) (x : IterDual F lv₁) :
    liftDual F h₂ (liftDual F h₁ x) = liftDual F (le_trans h₁ h₂) x := by
  induction lv₃ with
  | zero =>
    obtain rfl : lv₂ = 0 := Nat.eq_zero_of_le_zero h₂
    obtain rfl : lv₁ = 0 := Nat.eq_zero_of_le_zero h₁
    rfl
  | succ lv₃ ih =>
    by_cases hlt : lv₂ ≤ lv₃
    · rw [liftDual_succ hlt, liftDual_succ (h₁.trans hlt), ih hlt]
    · obtain rfl : lv₂ = lv₃ + 1 := by omega
      rw [liftDual_refl]

private lemma constCoeff_liftDual {F : Type*} [CommRing F] {lv₁ lv₂ : ℕ} (h : lv₁ ≤ lv₂)
    (x : IterDual F lv₁) :
    constCoeff F lv₂ (liftDual F h x) = constCoeff F lv₁ x := by
  induction lv₂ with
  | zero => obtain rfl : lv₁ = 0 := Nat.eq_zero_of_le_zero h; rfl
  | succ lv₂ ih =>
    by_cases hlt : lv₁ ≤ lv₂
    · rw [liftDual_succ hlt]; exact ih hlt
    · obtain rfl : lv₁ = lv₂ + 1 := by omega
      rw [liftDual_refl]

private def freeModes (d lv : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun k : Fin d => k.val = 0 ∨ lv < k.val

private def IsDualMultilinear {F : Type*} [Field F] {d N : ℕ} :
    (lv : ℕ) → (hlv : lv ≤ d - 2) → Finset (Fin d) →
    ((Fin d → Fin N → F) → IterDual F lv) → Prop
  | 0, _, S, Φ => IsMultilinearOn S Φ
  | lv + 1, hlv, S, Φ =>
    let mStar : Fin d := ⟨lv + 1, by omega⟩
    mStar ∉ S ∧
      IsDualMultilinear lv (by omega) S (fun x => (Φ x).fst) ∧
      IsDualMultilinear lv (by omega) (insert mStar S) (fun x => (Φ x).snd)

private def HasDualPrk {F : Type*} [Field F] {d N : ℕ}
    (lv : ℕ) (hlv : lv ≤ d - 2) (E : Finset (Fin d)) (r : ℕ)
    (Φ : (Fin d → Fin N → F) → IterDual F lv) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ r) (I : Fin k → Finset (Fin d))
    (A B : Fin k → (Fin d → Fin N → F) → IterDual F lv),
    (∀ i, I i ⊆ E ∧ (I i).Nonempty ∧ (E \ I i).Nonempty ∧
      IsDualMultilinear lv hlv (I i) (A i) ∧
      IsDualMultilinear lv hlv (E \ I i) (B i)) ∧
    ∀ x, Φ x = ∑ i : Fin k, A i x * B i x

private lemma isDualMultilinear_zero {F : Type*} [Field F] {d N : ℕ} :
    ∀ {lv : ℕ} (hlv : lv ≤ d - 2) {S : Finset (Fin d)}, S ⊆ freeModes d lv →
      IsDualMultilinear lv hlv S (fun (_ : Fin d → Fin N → F) => (0 : IterDual F lv))
  | 0, _, _, _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => by simp only [mul_zero, add_zero]⟩
  | lv + 1, hlv, S, hS => by
    have hm : (⟨lv + 1, by omega⟩ : Fin d) ∉ S := fun hmem => by
      have h := (Finset.mem_filter.mp (hS hmem)).2; dsimp only at h; omega
    have hS' : S ⊆ freeModes d lv := fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp (hS hk)).2; omega⟩
    have hS'' : insert ⟨lv + 1, by omega⟩ S ⊆ freeModes d lv :=
      Finset.insert_subset_iff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp only; omega)⟩, hS'⟩
    exact ⟨hm, isDualMultilinear_zero (lv := lv) (by omega) hS',
      isDualMultilinear_zero (lv := lv) (by omega) hS''⟩

private lemma isDualMultilinear_const {F : Type*} [Field F] {d N : ℕ} :
    ∀ {lv : ℕ} (hlv : lv ≤ d - 2) (c : F),
      IsDualMultilinear lv hlv ∅
        (fun (_ : Fin d → Fin N → F) => algebraMap F (IterDual F lv) c)
  | 0, _, _ => ⟨fun _ _ _ => rfl, fun _ hk => absurd hk (Finset.notMem_empty _)⟩
  | lv + 1, hlv, c =>
    ⟨Finset.notMem_empty _, isDualMultilinear_const (lv := lv) (by omega) c,
      isDualMultilinear_zero (lv := lv) (by omega) (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp only; omega)⟩,
          Finset.empty_subset _⟩)⟩

private lemma isDualMultilinear_add {F : Type*} [Field F] {d N : ℕ} :
    ∀ {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
      {Φ Ψ : (Fin d → Fin N → F) → IterDual F lv},
      IsDualMultilinear lv hlv S Φ → IsDualMultilinear lv hlv S Ψ →
      IsDualMultilinear lv hlv S (fun x => Φ x + Ψ x)
  | 0, _, _, _, _, hΦ, hΨ =>
    ⟨fun x y hxy => by dsimp only; rw [hΦ.1 x y hxy, hΨ.1 x y hxy],
     fun k hk x u v a b => by dsimp only; rw [hΦ.2 k hk x u v a b, hΨ.2 k hk x u v a b]; ring⟩
  | lv + 1, _, _, _, _, ⟨hm, hΦ1, hΦ2⟩, ⟨_, hΨ1, hΨ2⟩ =>
    ⟨hm, isDualMultilinear_add hΦ1 hΨ1, isDualMultilinear_add hΦ2 hΨ2⟩

private lemma isDualMultilinear_neg {F : Type*} [Field F] {d N : ℕ} :
    ∀ {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
      {Φ : (Fin d → Fin N → F) → IterDual F lv},
      IsDualMultilinear lv hlv S Φ → IsDualMultilinear lv hlv S (fun x => -Φ x)
  | 0, _, _, _, hΦ =>
    ⟨fun x y hxy => by dsimp only; rw [hΦ.1 x y hxy],
     fun k hk x u v a b => by dsimp only; rw [hΦ.2 k hk x u v a b]; ring⟩
  | lv + 1, _, _, _, ⟨hm, hΦ1, hΦ2⟩ => ⟨hm, isDualMultilinear_neg hΦ1, isDualMultilinear_neg hΦ2⟩

private lemma isDualMultilinear_sub {F : Type*} [Field F] {d N : ℕ}
    {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
    {Φ Ψ : (Fin d → Fin N → F) → IterDual F lv}
    (hΦ : IsDualMultilinear lv hlv S Φ) (hΨ : IsDualMultilinear lv hlv S Ψ) :
    IsDualMultilinear lv hlv S (fun x => Φ x - Ψ x) := by
  simpa only [sub_eq_add_neg] using isDualMultilinear_add hΦ (isDualMultilinear_neg hΨ)

private lemma isDualMultilinear_sum {F ι : Type*} [Field F] {d N : ℕ}
    {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)} (hS : S ⊆ freeModes d lv)
    (t : Finset ι) (Φ : ι → (Fin d → Fin N → F) → IterDual F lv)
    (hΦ : ∀ i ∈ t, IsDualMultilinear lv hlv S (Φ i)) :
    IsDualMultilinear lv hlv S (fun x => ∑ i ∈ t, Φ i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isDualMultilinear_zero hlv hS
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isDualMultilinear_add (hΦ a (Finset.mem_insert_self a s))
      (ih fun i hi => hΦ i (Finset.mem_insert_of_mem hi))

private lemma isDualMultilinear_coord {F : Type*} [Field F] {d N : ℕ} :
    ∀ {lv : ℕ} (hlv : lv ≤ d - 2) {k : Fin d} (_hk : k ∈ freeModes d lv) (i : Fin N),
      IsDualMultilinear lv hlv {k}
        (fun x : Fin d → Fin N → F => algebraMap F (IterDual F lv) (x k i))
  | 0, _, k, _, i =>
    ⟨fun x y hxy => by
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      exact congrFun (hxy k (Finset.mem_singleton_self k)) i,
     fun m hm x u v a b => by
      obtain rfl : m = k := Finset.mem_singleton.mp hm
      simp only [Algebra.algebraMap_self, RingHom.id_apply, Function.update_self,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]⟩
  | lv + 1, hlv, k, hk, i => by
    have hk' := (Finset.mem_filter.mp hk).2
    have hne : (⟨lv + 1, by omega⟩ : Fin d) ≠ k := fun h => by
      have : lv + 1 = k.val := congrArg Fin.val h; omega
    have hk_free : k ∈ freeModes d lv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    exact ⟨by rwa [Finset.mem_singleton],
      isDualMultilinear_coord (lv := lv) (by omega) hk_free i,
      isDualMultilinear_zero (lv := lv) (by omega) (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp only; omega)⟩,
          Finset.singleton_subset_iff.mpr hk_free⟩)⟩

private lemma isDualMultilinear_mkDual {F : Type*} [Field F] {d N : ℕ}
    {lv : ℕ} (hlv : lv + 1 ≤ d - 2) {S : Finset (Fin d)} (hS : S ⊆ freeModes d (lv + 1))
    {Φ Ψ : (Fin d → Fin N → F) → IterDual F lv}
    (hΦ : IsDualMultilinear lv (by omega) S Φ)
    (hΨ : IsDualMultilinear lv (by omega) (insert ⟨lv + 1, by omega⟩ S) Ψ) :
    IsDualMultilinear (lv + 1) hlv S (fun x => mkDual (Φ x) (Ψ x)) := by
  have hm : (⟨lv + 1, by omega⟩ : Fin d) ∉ S := fun hmem => by
    have h := (Finset.mem_filter.mp (hS hmem)).2; dsimp only at h; omega
  refine ⟨hm, ?_, ?_⟩
  · simpa only [mkDual, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      add_zero] using hΦ
  · simpa only [mkDual, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      zero_add] using hΨ

private lemma isDualMultilinear_liftDual {F : Type*} [Field F] {d N : ℕ}
    {lv₁ lv₂ : ℕ} (h : lv₁ ≤ lv₂) (hlv₂ : lv₂ ≤ d - 2) {S : Finset (Fin d)}
    (hS : S ⊆ freeModes d lv₂)
    {Φ : (Fin d → Fin N → F) → IterDual F lv₁} (hΦ : IsDualMultilinear lv₁ (by omega) S Φ) :
    IsDualMultilinear lv₂ hlv₂ S (fun x => liftDual F h (Φ x)) := by
  induction lv₂ with
  | zero =>
    obtain rfl : lv₁ = 0 := Nat.eq_zero_of_le_zero h
    have heq : (fun x => liftDual F h (Φ x)) = Φ := funext fun x => liftDual_refl (Φ x)
    rw [heq]; exact hΦ
  | succ lv₂ ih =>
    by_cases hlt : lv₁ ≤ lv₂
    · simp_rw [liftDual_succ hlt]
      have hS' : S ⊆ freeModes d lv₂ := fun k hk =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp (hS hk)).2; omega⟩
      have hS'' : insert ⟨lv₂ + 1, by omega⟩ S ⊆ freeModes d lv₂ :=
        Finset.insert_subset_iff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp only; omega)⟩, hS'⟩
      have hm : (⟨lv₂ + 1, by omega⟩ : Fin d) ∉ S := fun hmem => by
        have := (Finset.mem_filter.mp (hS hmem)).2; dsimp only at this; omega
      exact ⟨hm,
        by simpa only [TrivSqZeroExt.fst_inl] using ih hlt (by omega) hS' hΦ,
        by
          simpa only [TrivSqZeroExt.snd_inl] using
            isDualMultilinear_zero (lv := lv₂) (by omega) hS''⟩
    · obtain rfl : lv₁ = lv₂ + 1 := by omega
      have heq : (fun x => liftDual F h (Φ x)) = Φ := funext fun x => liftDual_refl (Φ x)
      rw [heq]; exact hΦ

private lemma isDualMultilinear_mul {F : Type*} [Field F] {d N : ℕ} :
    ∀ {lv : ℕ} {hlv : lv ≤ d - 2} {S₁ S₂ : Finset (Fin d)} (_hdisj : Disjoint S₁ S₂)
      {Φ Ψ : (Fin d → Fin N → F) → IterDual F lv},
      IsDualMultilinear lv hlv S₁ Φ → IsDualMultilinear lv hlv S₂ Ψ →
      IsDualMultilinear lv hlv (S₁ ∪ S₂) (fun x => Φ x * Ψ x)
  | 0, _, S₁, S₂, hdisj, Φ, Ψ, hΦ, hΨ => by
    refine ⟨fun x y hxy => by
      dsimp only
      rw [hΦ.1 x y (fun m hm => hxy m (Finset.mem_union_left S₂ hm)),
        hΨ.1 x y (fun m hm => hxy m (Finset.mem_union_right S₁ hm))],
     fun k hk x u v a b => ?_⟩
    dsimp only
    rcases Finset.mem_union.mp hk with hk1 | hk2
    · have hk2 : k ∉ S₂ := Finset.disjoint_left.mp hdisj hk1
      have hΨeq : ∀ w, Ψ (Function.update x k w) = Ψ x := fun w =>
        hΨ.1 _ _ fun m hm => Function.update_of_ne (fun h => hk2 (by rwa [← h])) _ _
      rw [hΦ.2 k hk1 x u v a b, hΨeq, hΨeq, hΨeq]; ring
    · have hk1 : k ∉ S₁ := Finset.disjoint_right.mp hdisj hk2
      have hΦeq : ∀ w, Φ (Function.update x k w) = Φ x := fun w =>
        hΦ.1 _ _ fun m hm => Function.update_of_ne (fun h => hk1 (by rwa [← h])) _ _
      rw [hΨ.2 k hk2 x u v a b, hΦeq, hΦeq, hΦeq]; ring
  | lv + 1, hlv, S₁, S₂, hdisj, Φ, Ψ, ⟨hm1, hΦ1, hΦ2⟩, ⟨hm2, hΨ1, hΨ2⟩ => by
    have hm : (⟨lv + 1, by omega⟩ : Fin d) ∉ S₁ ∪ S₂ := by
      rw [Finset.mem_union]; push Not; exact ⟨hm1, hm2⟩
    have hun1 : S₁ ∪ insert ⟨lv + 1, by omega⟩ S₂ = insert ⟨lv + 1, by omega⟩ (S₁ ∪ S₂) := by
      ext m; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hun2 : insert ⟨lv + 1, by omega⟩ S₁ ∪ S₂ = insert ⟨lv + 1, by omega⟩ (S₁ ∪ S₂) := by
      ext m; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    refine ⟨hm, isDualMultilinear_mul hdisj hΦ1 hΨ1, ?_⟩
    exact isDualMultilinear_add
      (hun1 ▸ isDualMultilinear_mul (Finset.disjoint_insert_right.mpr ⟨hm1, hdisj⟩) hΦ1 hΨ2)
      (hun2 ▸ isDualMultilinear_mul (Finset.disjoint_insert_left.mpr ⟨hm2, hdisj⟩) hΦ2 hΨ1)

private lemma isDualMultilinear_mul_empty_left {F : Type*} [Field F] {d N : ℕ}
    {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
    {Φ Ψ : (Fin d → Fin N → F) → IterDual F lv}
    (hΦ : IsDualMultilinear lv hlv ∅ Φ) (hΨ : IsDualMultilinear lv hlv S Ψ) :
    IsDualMultilinear lv hlv S (fun x => Φ x * Ψ x) := by
  simpa only [Finset.empty_union] using isDualMultilinear_mul (Finset.disjoint_empty_left S) hΦ hΨ

private lemma isDualMultilinear_mul_empty_right {F : Type*} [Field F] {d N : ℕ}
    {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
    {Φ Ψ : (Fin d → Fin N → F) → IterDual F lv}
    (hΦ : IsDualMultilinear lv hlv S Φ) (hΨ : IsDualMultilinear lv hlv ∅ Ψ) :
    IsDualMultilinear lv hlv S (fun x => Φ x * Ψ x) := by
  simpa only [Finset.union_empty] using isDualMultilinear_mul (Finset.disjoint_empty_right S) hΦ hΨ

private lemma isDualMultilinear_dualInv {F : Type*} [Field F] {d N : ℕ} :
    ∀ {lv : ℕ} {hlv : lv ≤ d - 2} {Φ : (Fin d → Fin N → F) → IterDual F lv},
      IsDualMultilinear lv hlv ∅ Φ →
      IsDualMultilinear lv hlv ∅ (fun x => dualInv F lv (Φ x))
  | 0, _, Φ, hΦ =>
    ⟨fun x y _ => by
      dsimp only [dualInv]
      rw [hΦ.1 x y (fun _ h => absurd h (Finset.notMem_empty _))],
     fun _ hk => absurd hk (Finset.notMem_empty _)⟩
  | lv + 1, hlv, Φ, ⟨hm, hΦ1, hΦ2⟩ => by
    have hai := isDualMultilinear_dualInv hΦ1
    have hprod : IsDualMultilinear lv (by omega) (insert ⟨lv + 1, by omega⟩ ∅)
        (fun x => -(dualInv F lv (Φ x).fst * (Φ x).snd * dualInv F lv (Φ x).fst)) :=
      isDualMultilinear_neg (isDualMultilinear_mul_empty_right
        (isDualMultilinear_mul_empty_left hai hΦ2) hai)
    refine ⟨hm, ?_, ?_⟩
    · simpa only [dualInv, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        sub_zero] using hai
    · simpa only [dualInv, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        zero_sub] using hprod

private lemma hasDualPrk_add {F : Type*} [Field F] {d N : ℕ}
    {lv : ℕ} {hlv : lv ≤ d - 2} {E : Finset (Fin d)} {r₁ r₂ : ℕ}
    {Φ₁ Φ₂ : (Fin d → Fin N → F) → IterDual F lv}
    (h₁ : HasDualPrk lv hlv E r₁ Φ₁) (h₂ : HasDualPrk lv hlv E r₂ Φ₂) :
    HasDualPrk lv hlv E (r₁ + r₂) (fun x => Φ₁ x + Φ₂ x) := by
  rcases h₁ with ⟨k₁, hk₁, I₁, A₁, B₁, hAB₁, heq₁⟩
  rcases h₂ with ⟨k₂, hk₂, I₂, A₂, B₂, hAB₂, heq₂⟩
  let e := finSumFinEquiv (m := k₁) (n := k₂)
  refine ⟨k₁ + k₂, Nat.add_le_add hk₁ hk₂,
    Sum.elim I₁ I₂ ∘ e.symm, Sum.elim A₁ A₂ ∘ e.symm, Sum.elim B₁ B₂ ∘ e.symm, ?_, ?_⟩
  · intro i
    rcases hi : e.symm i with i₁ | i₂
    · simpa only [Function.comp_apply, hi, Sum.elim_inl] using hAB₁ i₁
    · simpa only [Function.comp_apply, hi, Sum.elim_inr] using hAB₂ i₂
  · intro x
    dsimp only
    rw [heq₁ x, heq₂ x, ← Fintype.sum_equiv e (fun s => Sum.elim A₁ A₂ s x * Sum.elim B₁ B₂ s x)
      (fun i => (Sum.elim A₁ A₂ ∘ e.symm) i x * (Sum.elim B₁ B₂ ∘ e.symm) i x)
      (fun s => by simp only [Function.comp_apply, Equiv.symm_apply_apply]), Fintype.sum_sum_type]
    rfl

private lemma hasDualPrk_snd {F : Type*} [Field F] {d N : ℕ}
    {lv : ℕ} (hlv : lv + 1 ≤ d - 2) {E : Finset (Fin d)} (hE : E ⊆ freeModes d (lv + 1))
    {r : ℕ} {Φ : (Fin d → Fin N → F) → IterDual F (lv + 1)}
    (hΦ : HasDualPrk (lv + 1) hlv E r Φ) :
    HasDualPrk lv (by omega) (insert ⟨lv + 1, by omega⟩ E) (2 * r) (fun x => (Φ x).snd) := by
  set mStar : Fin d := ⟨lv + 1, by omega⟩
  have hmE : mStar ∉ E := fun hmem => by
    have h := (Finset.mem_filter.mp (hE hmem)).2; dsimp only [mStar] at h; omega
  rcases hΦ with ⟨k, hk, I, A, B, hAB, heq⟩
  let e := finSumFinEquiv (m := k) (n := k)
  let I' : Fin k ⊕ Fin k → Finset (Fin d) := Sum.elim I (fun i => insert mStar (I i))
  let A' : Fin k ⊕ Fin k → (Fin d → Fin N → F) → IterDual F lv :=
    Sum.elim (fun i x => (A i x).fst) (fun i x => (A i x).snd)
  let B' : Fin k ⊕ Fin k → (Fin d → Fin N → F) → IterDual F lv :=
    Sum.elim (fun i x => (B i x).snd) (fun i x => (B i x).fst)
  refine ⟨k + k, by omega, I' ∘ e.symm, A' ∘ e.symm, B' ∘ e.symm, ?_, ?_⟩
  · intro idx
    rcases hidx : e.symm idx with i | i
    · obtain ⟨hIE, hIne, _, ⟨_, hAf, _⟩, ⟨_, _, hBs⟩⟩ := hAB i
      have hmI : mStar ∉ I i := fun h => hmE (hIE h)
      have hsdiff : insert mStar E \ I i = insert mStar (E \ I i) := by
        ext m; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hm', hmn⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hm', hmn⟩
        · rintro (rfl | ⟨hm', hmn⟩)
          · exact ⟨Or.inl rfl, hmI⟩
          · exact ⟨Or.inr hm', hmn⟩
      simp only [Function.comp_apply, hidx, I', A', B', Sum.elim_inl, hsdiff]
      exact ⟨hIE.trans (Finset.subset_insert mStar E), hIne,
        ⟨mStar, Finset.mem_insert_self _ _⟩, hAf, hBs⟩
    · obtain ⟨hIE, _, hEne, ⟨_, _, hAs⟩, ⟨_, hBf, _⟩⟩ := hAB i
      have hsdiff : insert mStar E \ insert mStar (I i) = E \ I i := by
        ext m; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hm', hmn⟩
          · exact absurd (Or.inl rfl) hmn
          · exact ⟨hm', fun h => hmn (Or.inr h)⟩
        · rintro ⟨hm', hmn⟩
          exact ⟨Or.inr hm', by push Not; exact ⟨fun h => hmE (h ▸ hm'), hmn⟩⟩
      simp only [Function.comp_apply, hidx, I', A', B', Sum.elim_inr, hsdiff]
      exact ⟨Finset.insert_subset_insert mStar hIE, ⟨mStar, Finset.mem_insert_self _ _⟩,
        hEne, hAs, hBf⟩
  · intro x
    dsimp only
    rw [heq x, TrivSqZeroExt.snd_sum,
      ← Fintype.sum_equiv e (fun s => A' s x * B' s x)
        (fun idx => (A' ∘ e.symm) idx x * (B' ∘ e.symm) idx x)
        (fun s => by simp only [Function.comp_apply, Equiv.symm_apply_apply]),
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => rfl

end IteratedDual

/-! ### Polynomial tower, Gibbs walk, and backward dual-number induction (`d ≥ 3`) -/

section LargeFieldCore

private def muSeq (A s : ℕ) : ℕ :=
  if s ≤ 1 then 0 else ∑ j ∈ Finset.range (s - 1), (A + 1) ^ j

private lemma muSeq_one (A : ℕ) : muSeq A 1 = 0 := rfl

private lemma muSeq_succ (A : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    muSeq A (s + 1) = (A + 1) * muSeq A s + 1 := by
  by_cases hs1 : s = 1
  · subst hs1
    simp only [muSeq, show ¬ (1 + 1 ≤ 1) by omega, show (1 ≤ 1) by omega, ↓reduceIte,
      show 1 + 1 - 1 = 1 by omega, Finset.range_one, Finset.sum_singleton, pow_zero,
      mul_zero, zero_add]
  · simp only [muSeq, show ¬ (s ≤ 1) by omega, show ¬ (s + 1 ≤ 1) by omega, ↓reduceIte,
      show s + 1 - 1 = (s - 1) + 1 by omega, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring

private lemma sub_one_le_muSeq (A : ℕ) : ∀ {s : ℕ}, 1 ≤ s → s - 1 ≤ muSeq A s
  | 0, hs => absurd hs (by omega)
  | 1, _ => le_rfl
  | s + 2, _ => by
    rw [muSeq_succ A (s := s + 1) (by omega)]
    have ih := sub_one_le_muSeq A (s := s + 1) (by omega)
    have h2 : muSeq A (s + 1) ≤ (A + 1) * muSeq A (s + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma sum_Ico_A_mul_muSeq_add_one (A : ℕ) :
    ∀ {s : ℕ}, 1 ≤ s → ∑ t ∈ Finset.Ico 1 s, (A * muSeq A t + 1) = muSeq A s
  | 0, hs => absurd hs (by omega)
  | 1, _ => by simp only [Finset.Ico_self, Finset.sum_empty, muSeq_one]
  | s + 2, _ => by
    have hIco : Finset.Ico 1 (s + 2) = insert (s + 1) (Finset.Ico 1 (s + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
      sum_Ico_A_mul_muSeq_add_one A (s := s + 1) (by omega),
      muSeq_succ A (s := s + 1) (by omega)]
    ring

private lemma sum_Ico_A_mul_muSeq_add_sub (A : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∑ t ∈ Finset.Ico 1 s, A * muSeq A t + (s - 1) = muSeq A s := by
  have h := sum_Ico_A_mul_muSeq_add_one A hs
  rwa [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h

private lemma delta_eq_sum_deg (A : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    (A + 1) * muSeq A s + ∑ t ∈ Finset.Ico 1 s, A * muSeq A t =
      (A + 2) * muSeq A s - (s - 1) := by
  have hsum := sum_Ico_A_mul_muSeq_add_sub A (by omega : 1 ≤ s)
  have hle := sub_one_le_muSeq A (by omega : 1 ≤ s)
  have hmul : (A + 2) * muSeq A s = (A + 1) * muSeq A s + muSeq A s := by ring
  omega

private lemma delta_mono (A : ℕ) {s₁ s₂ : ℕ} (hs1 : 2 ≤ s₁) (h : s₁ ≤ s₂) :
    (A + 2) * muSeq A s₁ - (s₁ - 1) ≤ (A + 2) * muSeq A s₂ - (s₂ - 1) := by
  induction h with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine ih.trans ?_
    have hsm : s₁ ≤ m := hm
    have hm1 : 1 ≤ m := by omega
    have hle1 := sub_one_le_muSeq A hm1
    have hstep : (A + 2) * muSeq A m + 1 ≤ (A + 2) * muSeq A (m + 1) := by
      have hmul_le : muSeq A m ≤ (A + 1) * muSeq A m := Nat.le_mul_of_pos_left _ (by omega)
      have hmul_le2 : (A + 2) * muSeq A m ≤ (A + 2) * ((A + 1) * muSeq A m) :=
        Nat.mul_le_mul_left _ hmul_le
      rw [muSeq_succ A hm1, mul_add, mul_one]; omega
    have hge : m - 1 ≤ (A + 2) * muSeq A m := hle1.trans (Nat.le_mul_of_pos_left _ (by omega))
    change (A + 2) * muSeq A m - (m - 1) ≤ (A + 2) * muSeq A (m + 1) - ((m + 1) - 1)
    omega

private lemma sum_Ico_A_mul_muSeq_lt_delta (A : ℕ) {d : ℕ} (hd : 3 ≤ d) :
    ∑ t ∈ Finset.Ico 1 d, A * muSeq A t < (A + 2) * muSeq A (d - 1) - (d - 2) := by
  have hsum := sum_Ico_A_mul_muSeq_add_sub A (s := d) (by omega)
  have hsucc : muSeq A d = (A + 1) * muSeq A (d - 1) + 1 := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    exact muSeq_succ A (by omega)
  have hmu_pos : 1 ≤ muSeq A (d - 1) := by
    have := sub_one_le_muSeq A (s := d - 1) (by omega); omega
  have hmul : (A + 2) * muSeq A (d - 1) = (A + 1) * muSeq A (d - 1) + muSeq A (d - 1) := by ring
  omega

private abbrev TowerVar (d N : ℕ) := Fin (d - 2) × Fin N

private abbrev stepOf {d : ℕ} (hd : 3 ≤ d) (t : Fin (d - 2)) : Fin (d - 1) :=
  ⟨t.val, by have := t.isLt; omega⟩

private abbrev succStepOf {d : ℕ} (hd : 3 ≤ d) (t : Fin (d - 2)) : Fin (d - 1) :=
  ⟨t.val + 1, by have := t.isLt; omega⟩

private abbrev Anchor (d N : ℕ) (F : Type*) := {m : Fin d // 2 ≤ m.val} → Fin N → F

private def varLt (d N s : ℕ) : Finset (TowerVar d N) :=
  Finset.univ.filter fun v => v.1.val + 1 < s

private noncomputable def towerSliceArgs {F : Type*} [CommRing F] {d N : ℕ} (hd : 3 ≤ d)
    (ω : Anchor d N F) (Y : Fin (d - 2) → Fin N → MvPolynomial (TowerVar d N) F)
    (s : Fin (d - 1)) (i j : Fin N) : Fin d → Fin N → MvPolynomial (TowerVar d N) F := fun m =>
  if h0 : m.val = 0 then Pi.single i 1
  else if hs : m.val = s.val + 1 then Pi.single j 1
  else if hlt : m.val < s.val + 1 then Y ⟨m.val - 1, by have := s.isLt; omega⟩
  else fun ν => MvPolynomial.C (ω ⟨m, by omega⟩ ν)

private noncomputable def towerSliceMat {F : Type*} [CommRing F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F)
    (Y : Fin (d - 2) → Fin N → MvPolynomial (TowerVar d N) F) (s : Fin (d - 1)) :
    Matrix (Fin N) (Fin N) (MvPolynomial (TowerVar d N) F) :=
  fun i j => extendTensor T (towerSliceArgs hd ω Y s i j)

private lemma towerSliceMat_congr {F : Type*} [CommRing F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F)
    {Y₁ Y₂ : Fin (d - 2) → Fin N → MvPolynomial (TowerVar d N) F} {s : Fin (d - 1)}
    (hY : ∀ t : Fin (d - 2), t.val < s.val → Y₁ t = Y₂ t) :
    towerSliceMat hd T ω Y₁ s = towerSliceMat hd T ω Y₂ s := by
  funext i j
  change extendTensor T (towerSliceArgs hd ω Y₁ s i j) =
    extendTensor T (towerSliceArgs hd ω Y₂ s i j)
  refine congrArg (extendTensor T) (funext fun m => ?_)
  simp only [towerSliceArgs]
  split_ifs with h0 hs hlt <;> try rfl
  exact hY ⟨m.val - 1, by have := s.isLt; omega⟩ (by dsimp only; omega)

private noncomputable def towerPrefix {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) :
    ℕ → Fin (d - 2) → Fin N → MvPolynomial (TowerVar d N) F
  | 0 => fun _ _ => 0
  | k + 1 =>
    let prev := towerPrefix hd T ω k
    if hk : k < d - 2 then
      let M := towerSliceMat hd T ω prev ⟨k, by omega⟩
      let I := Classical.choose (detRank_witness M)
      let J := Classical.choose (Classical.choose_spec (detRank_witness M))
      Function.update prev ⟨k, hk⟩ (adjProj M I J fun ν => MvPolynomial.X (⟨k, hk⟩, ν))
    else prev

private lemma towerPrefix_eq_of_lt {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (t : Fin (d - 2)) (ht : t.val < k₁) :
    towerPrefix hd T ω k₂ t = towerPrefix hd T ω k₁ t := by
  induction hk with
  | refl => rfl
  | @step m hm ih =>
    have hkm : k₁ ≤ m := hm
    rw [← ih]; dsimp only [towerPrefix]
    split_ifs with hlt
    · exact Function.update_of_ne (fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega) _ _
    · rfl

private noncomputable def towerY {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) :
    Fin (d - 2) → Fin N → MvPolynomial (TowerVar d N) F :=
  towerPrefix hd T ω (d - 2)

private noncomputable def towerMat {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (s : Fin (d - 1)) :
    Matrix (Fin N) (Fin N) (MvPolynomial (TowerVar d N) F) :=
  towerSliceMat hd T ω (towerY hd T ω) s

private noncomputable def towerRank {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (s : Fin (d - 1)) : ℕ :=
  detRank (towerMat hd T ω s)

private noncomputable def towerI {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (s : Fin (d - 1)) :
    Fin (towerRank hd T ω s) → Fin N :=
  Classical.choose (detRank_witness (towerMat hd T ω s))

private noncomputable def towerJ {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (s : Fin (d - 1)) :
    Fin (towerRank hd T ω s) → Fin N :=
  Classical.choose (Classical.choose_spec (detRank_witness (towerMat hd T ω s)))

private noncomputable def towerDet {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (s : Fin (d - 1)) :
    MvPolynomial (TowerVar d N) F :=
  ((towerMat hd T ω s).submatrix (towerI hd T ω s) (towerJ hd T ω s)).det

private lemma towerDet_ne_zero {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (s : Fin (d - 1)) :
    towerDet hd T ω s ≠ 0 :=
  Classical.choose_spec (Classical.choose_spec (detRank_witness (towerMat hd T ω s)))

private lemma towerY_eq_adjProj {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (t : Fin (d - 2)) :
    towerY hd T ω t = adjProj (towerMat hd T ω (stepOf hd t))
      (towerI hd T ω (stepOf hd t)) (towerJ hd T ω (stepOf hd t))
      (fun ν => MvPolynomial.X (t, ν)) := by
  have hpref : towerY hd T ω t = towerPrefix hd T ω (t.val + 1) t :=
    towerPrefix_eq_of_lt hd T ω (by omega) t (Nat.lt_succ_self t.val)
  have hmat : towerSliceMat hd T ω (towerPrefix hd T ω t.val) (stepOf hd t) =
      towerMat hd T ω (stepOf hd t) :=
    towerSliceMat_congr hd T ω fun t' ht' =>
      (towerPrefix_eq_of_lt hd T ω (by omega) t' ht').symm
  rw [hpref]; dsimp only [towerPrefix]
  simp only [t.isLt, ↓reduceDIte, Function.update_self]
  have hcongr : ∀ {M₁ M₂ : Matrix (Fin N) (Fin N) (MvPolynomial (TowerVar d N) F)}, M₁ = M₂ →
      ∀ U, adjProj M₁ (Classical.choose (detRank_witness M₁))
        (Classical.choose (Classical.choose_spec (detRank_witness M₁))) U =
      adjProj M₂ (Classical.choose (detRank_witness M₂))
        (Classical.choose (Classical.choose_spec (detRank_witness M₂))) U := by
    intro _ _ h _; subst h; rfl
  exact hcongr hmat _

private lemma towerMat_and_Y_vars_subset {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) :
    ∀ (s : Fin (d - 1)),
      (∀ i j, (towerMat hd T ω s i j).vars ⊆ varLt d N (s.val + 1)) ∧
      (∀ (ht : s.val < d - 2) (ν : Fin N),
        (towerY hd T ω ⟨s.val, ht⟩ ν).vars ⊆ varLt d N (s.val + 2)) := by
  classical
  suffices h : ∀ (s : ℕ) (hs : s < d - 1),
      (∀ i j, (towerMat hd T ω ⟨s, hs⟩ i j).vars ⊆ varLt d N (s + 1)) ∧
      (∀ (ht : s < d - 2) (ν : Fin N),
        (towerY hd T ω ⟨s, ht⟩ ν).vars ⊆ varLt d N (s + 2)) from fun ⟨s, hs⟩ => h s hs
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs
    have hmat_vars : ∀ i j, (towerMat hd T ω ⟨s, hs⟩ i j).vars ⊆ varLt d N (s + 1) := fun i j => by
      simp only [towerMat, towerSliceMat, extendTensor_apply]
      refine (MvPolynomial.vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun idx _ => ?_)
      refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
        (by simp only [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C, Finset.empty_subset]) ?_)
      refine (MvPolynomial.vars_prod _).trans (Finset.biUnion_subset.mpr fun m _ => ?_)
      simp only [towerSliceArgs]
      split_ifs with hm0 hms hlt
      · simp only [Pi.single_apply]
        split_ifs <;>
          simp only [MvPolynomial.vars_one, MvPolynomial.vars_0, Finset.empty_subset]
      · simp only [Pi.single_apply]
        split_ifs <;>
          simp only [MvPolynomial.vars_one, MvPolynomial.vars_0, Finset.empty_subset]
      · refine ((ih (m.val - 1) (by omega) (by omega)).2 (by omega) (idx m)).trans fun v hv => ?_
        simp only [varLt, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        omega
      · simp only [MvPolynomial.vars_C, Finset.empty_subset]
    refine ⟨hmat_vars, fun ht ν => ?_⟩
    rw [congrFun (towerY_eq_adjProj hd T ω ⟨s, ht⟩) ν]
    have hsub : varLt d N (s + 1) ⊆ varLt d N (s + 2) := fun v hv => by
      simp only [varLt, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      omega
    refine vars_adjProj_subset (fun i j => (hmat_vars i j).trans hsub) _ _ (fun j => ?_) ν
    rw [MvPolynomial.vars_X, Finset.singleton_subset_iff]
    simp only [varLt, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

private lemma towerMat_and_Y_totalDegree_le {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (A : ℕ) :
    ∀ (s : Fin (d - 1)),
      (∀ t : Fin (d - 1), 1 ≤ t.val → t.val < s.val → towerRank hd T ω t ≤ A) →
      (∀ i j, (towerMat hd T ω s i j).totalDegree ≤ muSeq A (s.val + 1)) ∧
      ((s.val = 0 ∨ towerRank hd T ω s ≤ A) →
        ∀ (ht : s.val < d - 2) (ν : Fin N),
          (towerY hd T ω ⟨s.val, ht⟩ ν).totalDegree ≤ A * muSeq A (s.val + 1) + 1) := by
  suffices h : ∀ (s : ℕ) (hs : s < d - 1),
      (∀ t : Fin (d - 1), 1 ≤ t.val → t.val < s → towerRank hd T ω t ≤ A) →
      (∀ i j, (towerMat hd T ω ⟨s, hs⟩ i j).totalDegree ≤ muSeq A (s + 1)) ∧
      ((s = 0 ∨ towerRank hd T ω ⟨s, hs⟩ ≤ A) →
        ∀ (ht : s < d - 2) (ν : Fin N),
          (towerY hd T ω ⟨s, ht⟩ ν).totalDegree ≤ A * muSeq A (s + 1) + 1) from
    fun ⟨s, hs⟩ => h s hs
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs hrprev
    have hmat_deg : ∀ i j, (towerMat hd T ω ⟨s, hs⟩ i j).totalDegree ≤ muSeq A (s + 1) :=
      fun i j => by
      simp only [towerMat, towerSliceMat, extendTensor_apply, MvPolynomial.algebraMap_eq]
      total_degree
      rename_i idx _
      have hterm : ∀ m : Fin d,
          (towerSliceArgs hd ω (towerY hd T ω) ⟨s, hs⟩ i j m (idx m)).totalDegree ≤
            if 1 ≤ m.val ∧ m.val < s + 1 then A * muSeq A m.val + 1 else 0 := fun m => by
        by_cases h0s : m.val = 0 ∨ m.val = s + 1
        · rcases h0s with hm0 | hms
          · simp only [towerSliceArgs, hm0, ↓reduceDIte, Pi.single_apply]
            total_degree
          · simp only [towerSliceArgs, hms, Nat.succ_ne_zero, ↓reduceDIte, Pi.single_apply]
            total_degree
        · by_cases hlt : m.val < s + 1
          · have hcond : 1 ≤ m.val ∧ m.val < s + 1 := by omega
            simp only [towerSliceArgs, show m.val ≠ 0 by omega, show m.val ≠ s + 1 by omega,
              hlt, hcond, and_self, ↓reduceDIte, ↓reduceIte]
            have hih := (ih (m.val - 1) (by omega) (by omega)
              (fun t ht1 htlt => hrprev t ht1 (by omega))).2
              (by
                by_cases hm1 : m.val = 1
                · exact Or.inl (by omega)
                · exact Or.inr (hrprev ⟨m.val - 1, by omega⟩ (by dsimp only; omega)
                    (by dsimp only; omega)))
              (by omega) (idx m)
            rwa [show m.val - 1 + 1 = m.val by omega] at hih
          · simp only [towerSliceArgs, show m.val ≠ 0 by omega, show m.val ≠ s + 1 by omega,
              hlt, ↓reduceDIte]
            total_degree
      calc ∑ m : Fin d, (towerSliceArgs hd ω (towerY hd T ω) ⟨s, hs⟩ i j m (idx m)).totalDegree
          ≤ ∑ m : Fin d, (if 1 ≤ m.val ∧ m.val < s + 1 then A * muSeq A m.val + 1 else 0) :=
            Finset.sum_le_sum fun m _ => hterm m
        _ = ∑ m ∈ Finset.range d, (if 1 ≤ m ∧ m < s + 1 then A * muSeq A m + 1 else 0) :=
            Fin.sum_univ_eq_sum_range
              (fun m => if 1 ≤ m ∧ m < s + 1 then A * muSeq A m + 1 else 0) d
        _ = ∑ t ∈ Finset.Ico 1 (s + 1), (A * muSeq A t + 1) := by
            rw [← Finset.sum_filter]
            congr 1
            ext t
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            omega
        _ = muSeq A (s + 1) := sum_Ico_A_mul_muSeq_add_one A (by omega)
    refine ⟨hmat_deg, fun hrs ht ν => ?_⟩
    rw [congrFun (towerY_eq_adjProj hd T ω ⟨s, ht⟩) ν]
    have hdegY := totalDegree_adjProj_le (v := fun j => MvPolynomial.X ((⟨s, ht⟩ : Fin (d - 2)), j))
      (d_v := 1) hmat_deg (towerI hd T ω (stepOf hd ⟨s, ht⟩)) (towerJ hd T ω (stepOf hd ⟨s, ht⟩))
      (fun _ => by total_degree) ν
    have hr_mul : towerRank hd T ω (stepOf hd ⟨s, ht⟩) * muSeq A (s + 1) ≤
        A * muSeq A (s + 1) := by
      rcases hrs with rfl | hle
      · simp only [zero_add, muSeq_one, mul_zero, le_rfl]
      · exact Nat.mul_le_mul_right _ hle
    exact hdegY.trans (Nat.add_le_add_right hr_mul 1)

/-! #### Gibbs walk and existence of a good anchor -/

private abbrev modeZero {d : ℕ} (hd : 3 ≤ d) : Fin d := ⟨0, by omega⟩

private abbrev modeSub {d : ℕ} (hd : 3 ≤ d) (s : Fin (d - 1)) : {m : Fin d // m ≠ modeZero hd} :=
  ⟨⟨s.val + 1, by have := s.isLt; omega⟩, fun h => by
    have := congrArg Fin.val h; dsimp only [modeZero] at this; omega⟩

private abbrev SliceTuple (d N : ℕ) (F : Type*) (hd : 3 ≤ d) :=
  {m : Fin d // m ≠ modeZero hd} → Fin N → F

private def concreteSliceMat {F : Type*} [CommRing F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (s : Fin (d - 1)) (z : SliceTuple d N F hd) :
    Matrix (Fin N) (Fin N) F :=
  fun i j => T fun m =>
    if h0 : m.val = 0 then Pi.single i 1
    else if hs : m.val = s.val + 1 then Pi.single j 1
    else z ⟨m, fun heq => by
      have := congrArg Fin.val heq; dsimp only [modeZero] at this; omega⟩

private lemma concreteSliceMat_update_self {F : Type*} [CommRing F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (s : Fin (d - 1)) (z : SliceTuple d N F hd) (v : Fin N → F) :
    concreteSliceMat hd T s (Function.update z (modeSub hd s) v) = concreteSliceMat hd T s z := by
  ext i j; simp only [concreteSliceMat]; congr 1; funext m
  split_ifs with h0 hs <;> try rfl
  exact Function.update_of_ne (fun h => hs (congrArg (fun x => x.val.val) h)) _ _

private lemma update_piSplitAt_symm {ι β : Type*} [DecidableEq ι]
    (i : ι) (v w : β) (u : {j : ι // j ≠ i} → β) :
    Function.update ((Equiv.piSplitAt i (fun _ => β)).symm (v, u)) i w =
      (Equiv.piSplitAt i (fun _ => β)).symm (w, u) := by
  funext m
  by_cases hm : m = i
  · subst hm
    simp only [Function.update_self, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
  · simp only [Function.update_of_ne hm, Equiv.piSplitAt_symm_apply, hm, ↓reduceDIte]

private lemma mem_sliceZeroFinset_iff_concreteSliceMat {F : Type*} [CommRing F] [Fintype F]
    {d N : ℕ} (hd : 3 ≤ d) (T : (Fin d → Fin N → F) →ₘₗ[F] F) (s : Fin (d - 1))
    (z : SliceTuple d N F hd) :
    z ∈ sliceZeroFinset (modeZero hd) T ↔
      (concreteSliceMat hd T s z).mulVec (z (modeSub hd s)) = 0 := by
  have hT_eq : ∀ v₀ : Fin N → F,
      T ((Equiv.piSplitAt (modeZero hd) (fun _ => Fin N → F)).symm (v₀, z)) =
        ∑ i : Fin N, v₀ i * (concreteSliceMat hd T s z).mulVec (z (modeSub hd s)) i := fun v₀ => by
    conv_lhs =>
      rw [pi_eq_sum_univ' v₀,
        ← update_piSplitAt_symm (modeZero hd) (0 : Fin N → F) _ z, T.map_update_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [T.map_update_smul, RingHom.id_apply, smul_eq_mul, update_piSplitAt_symm]
    congr 1
    set sFin : Fin d := (modeSub hd s).val
    have hsne : sFin ≠ modeZero hd := (modeSub hd s).property
    have hsval :
        (Equiv.piSplitAt (modeZero hd) (fun _ => Fin N → F)).symm (Pi.single i 1, z) sFin =
          ∑ j : Fin N, z (modeSub hd s) j • Pi.single j (1 : F) := by
      rw [← pi_eq_sum_univ' (z (modeSub hd s))]
      simp only [Equiv.piSplitAt_symm_apply, hsne, ↓reduceDIte]
      rfl
    rw [← Function.update_eq_self sFin
        ((Equiv.piSplitAt (modeZero hd) (fun _ => Fin N → F)).symm (Pi.single i 1, z)),
      hsval, T.map_update_sum]
    simp only [Matrix.mulVec, dotProduct, concreteSliceMat]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [T.map_update_smul, RingHom.id_apply, smul_eq_mul, mul_comm]
    congr 2
    funext m
    by_cases hm0 : m = modeZero hd
    · subst hm0
      simp only [Function.update_of_ne hsne.symm, Equiv.piSplitAt_symm_apply, ↓reduceDIte,
        modeZero]
    · by_cases hms : m = sFin
      · subst hms
        have hm0v : sFin.val ≠ 0 := fun h => hsne (Fin.ext h)
        simp only [Function.update_self, hm0v, ↓reduceDIte, sFin, modeSub]
      · have hm0v : m.val ≠ 0 := fun h => hm0 (Fin.ext h)
        have hmsv : m.val ≠ s.val + 1 := fun h => hms (Fin.ext h)
        simp only [Function.update_of_ne hms, Equiv.piSplitAt_symm_apply, hm0, hm0v, hmsv,
          ↓reduceDIte]
  rw [mem_sliceZeroFinset_iff]
  constructor
  · intro hz
    funext i
    have hi := hz (Pi.single i 1)
    rw [hT_eq] at hi
    simpa only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Pi.zero_apply] using hi
  · intro hmv v₀
    rw [hT_eq, hmv]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private noncomputable def rankIndicator {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (A : ℕ) (s : Fin (d - 1)) (z : SliceTuple d N F hd) : ℚ :=
  open Classical in
  if A + 1 ≤ detRank (concreteSliceMat hd T s z) then 1 else 0

private lemma sum_rankIndicator_le {F : Type*} [Field F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    {A : ℕ} (T : (Fin d → Fin N → F) →ₘₗ[F] F)
    (hark : Fintype.card F ^ A * (sliceZeroFinset (modeZero hd) T).card ≥
      ∏ _k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ N)
    (s : Fin (d - 1)) :
    (Fintype.card F : ℚ) *
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, rankIndicator hd T A s z ≤
        ((sliceZeroFinset (modeZero hd) T).card : ℚ) := by
  classical
  let sSub := modeSub hd s
  let Rest := {m : {k : Fin d // k ≠ modeZero hd} // m ≠ sSub} → Fin N → F
  let e : SliceTuple d N F hd ≃ (Fin N → F) × Rest :=
    Equiv.piSplitAt sSub (fun _ => Fin N → F)
  have hmat_eq : ∀ (u : Rest) (v : Fin N → F),
      concreteSliceMat hd T s (e.symm (v, u)) = concreteSliceMat hd T s (e.symm (0, u)) :=
    fun u v => by
      dsimp only [e]
      rw [← update_piSplitAt_symm sSub (0 : Fin N → F) v u, concreteSliceMat_update_self]
  set S := Finset.univ.filter fun z : SliceTuple d N F hd =>
    z ∈ sliceZeroFinset (modeZero hd) T ∧ A + 1 ≤ detRank (concreteSliceMat hd T s z)
  have hnat : Fintype.card F ^ (A + 1) * S.card ≤
      ∏ _k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ N := by
    have hcard_eq : S.card = ∑ u : Rest,
        if A + 1 ≤ detRank (concreteSliceMat hd T s (e.symm (0, u))) then
          Fintype.card F ^ (N - detRank (concreteSliceMat hd T s (e.symm (0, u)))) else 0 := by
      rw [Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := fun z => (e z).2) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.card_eq_sum_ones]
      have hmat_fib : ∀ z, (e z).2 = u →
          concreteSliceMat hd T s z = concreteSliceMat hd T s (e.symm (0, u)) := fun z hzu => by
        have hz : z = e.symm ((e z).1, u) := by
          rw [← hzu]
          exact (e.left_inv z).symm
        rw [hz, hmat_eq]
      split_ifs with hr
      · rw [← card_ker_mulVec_eq (concreteSliceMat hd T s (e.symm (0, u)))]
        have heval : ∀ v : Fin N → F, e.symm (v, u) sSub = v := fun v => by
          dsimp only [e]
          rw [Equiv.piSplitAt_symm_apply]
          simp only [↓reduceDIte]
        refine Finset.card_bij (fun z _ => z sSub) (fun z hz => ?_) (fun z₁ hz₁ z₂ hz₂ h => ?_)
          (fun v hv => ⟨e.symm (v, u), ?_, heval v⟩)
        · obtain ⟨hzS, hzu⟩ := Finset.mem_filter.mp hz
          have hmv := (mem_sliceZeroFinset_iff_concreteSliceMat hd T s z).mp
            (Finset.mem_filter.mp hzS).2.1
          rw [hmat_fib z hzu] at hmv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmv⟩
        · exact e.injective (Prod.ext h
            ((Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm))
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · rw [mem_sliceZeroFinset_iff_concreteSliceMat hd T s, hmat_eq]
            change (concreteSliceMat hd T s (e.symm (0, u))).mulVec (e.symm (v, u) sSub) = 0
            rw [heval v]
            exact (Finset.mem_filter.mp hv).2
          · rwa [hmat_eq]
          · simp only [Equiv.apply_symm_apply]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hz hzu
        exact hr (hmat_fib z hzu ▸ (Finset.mem_filter.mp hz).2.2)
    have hprod_split : (∏ _k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ N) =
        Fintype.card Rest * Fintype.card F ^ N := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne (fun _ => Fintype.card F ^ N) sSub, mul_comm]
      congr 1
      simp only [Rest, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hcard_eq, Finset.mul_sum, hprod_split]
    calc ∑ u : Rest, Fintype.card F ^ (A + 1) *
          (if A + 1 ≤ detRank (concreteSliceMat hd T s (e.symm (0, u))) then
            Fintype.card F ^ (N - detRank (concreteSliceMat hd T s (e.symm (0, u)))) else 0)
        ≤ ∑ _u : Rest, Fintype.card F ^ N := Finset.sum_le_sum fun u _ => by
          split_ifs with hr
          · rw [← pow_add]
            have := detRank_le (concreteSliceMat hd T s (e.symm (0, u)))
            exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
          · simp only [mul_zero, Nat.zero_le]
      _ = Fintype.card Rest * Fintype.card F ^ N := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hle_nat : Fintype.card F * S.card ≤ (sliceZeroFinset (modeZero hd) T).card := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (Fintype.card_pos (α := F)) A)
    calc Fintype.card F ^ A * (Fintype.card F * S.card) = Fintype.card F ^ (A + 1) * S.card := by
            rw [pow_succ, mul_assoc]
      _ ≤ _ := hnat.trans hark
  have hsum_eq :
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, rankIndicator hd T A s z = (S.card : ℚ) := by
    simp only [rankIndicator, Finset.sum_boole]
    exact congrArg (fun U : Finset _ => (U.card : ℚ)) (by
      ext z
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and])
  rw [hsum_eq]
  exact_mod_cast hle_nat

private noncomputable def gibbsStep {F : Type*} [Field F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (s : Fin (d - 1))
    (f : SliceTuple d N F hd → ℚ) (z : SliceTuple d N F hd) : ℚ :=
  open Classical in
  let K := Finset.univ.filter fun v : Fin N → F =>
    Function.update z (modeSub hd s) v ∈ sliceZeroFinset (modeZero hd) T
  (K.card : ℚ)⁻¹ * ∑ v ∈ K, f (Function.update z (modeSub hd s) v)

private lemma gibbsStep_nonneg {F : Type*} [Field F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (s : Fin (d - 1)) {f : SliceTuple d N F hd → ℚ}
    (hf : ∀ z, 0 ≤ f z) (z : SliceTuple d N F hd) : 0 ≤ gibbsStep hd T s f z := by
  classical
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => hf _)

private lemma gibbsStep_update_self {F : Type*} [Field F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (s : Fin (d - 1)) (f : SliceTuple d N F hd → ℚ)
    (z : SliceTuple d N F hd) (w : Fin N → F) :
    gibbsStep hd T s f (Function.update z (modeSub hd s) w) = gibbsStep hd T s f z := by
  classical
  simp only [gibbsStep, Function.update_idem]

private lemma gibbsStep_sum_eq {F : Type*} [Field F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (s : Fin (d - 1)) (f : SliceTuple d N F hd → ℚ) :
    ∑ z ∈ sliceZeroFinset (modeZero hd) T, gibbsStep hd T s f z =
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, f z := by
  classical
  let sSub := modeSub hd s
  let Rest := {m : {k : Fin d // k ≠ modeZero hd} // m ≠ sSub} → Fin N → F
  let e : SliceTuple d N F hd ≃ (Fin N → F) × Rest := Equiv.piSplitAt sSub (fun _ => Fin N → F)
  let proj := fun z => (e z).2
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _),
    ← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) f]
  refine Finset.sum_congr rfl fun u _ => ?_
  set K_u := Finset.univ.filter fun v : Fin N → F =>
    Function.update (e.symm (0, u)) sSub v ∈ sliceZeroFinset (modeZero hd) T
  have hbij : ∀ g : SliceTuple d N F hd → ℚ,
      ∑ z ∈ sliceZeroFinset (modeZero hd) T with proj z = u, g z =
        ∑ v ∈ K_u, g (Function.update (e.symm (0, u)) sSub v) := fun g => by
    refine Finset.sum_bij (fun z _ => z sSub) (fun z hz => ?_) (fun z₁ hz₁ z₂ hz₂ hv => ?_)
      (fun v hv => ⟨Function.update (e.symm (0, u)) sSub v, ?_, Function.update_self _ _ _⟩)
      (fun z hz => ?_)
    · have hz' := Finset.mem_filter.mp hz
      have hzeq : Function.update (e.symm (0, u)) sSub (z sSub) = z := by
        rw [update_piSplitAt_symm, ← hz'.2]
        exact e.left_inv z
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzeq.symm ▸ hz'.1⟩
    · apply e.injective
      exact Prod.ext hv ((Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm)
    · refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, ?_⟩
      dsimp only [proj, e]
      rw [update_piSplitAt_symm, Equiv.apply_symm_apply]
    · have hz' := Finset.mem_filter.mp hz
      have hzeq : Function.update (e.symm (0, u)) sSub (z sSub) = z := by
        rw [update_piSplitAt_symm, ← hz'.2]
        exact e.left_inv z
      rw [hzeq]
  rw [hbij (gibbsStep hd T s f), hbij f]
  have hconst : ∀ v ∈ K_u, gibbsStep hd T s f (Function.update (e.symm (0, u)) sSub v) =
      (K_u.card : ℚ)⁻¹ * ∑ w ∈ K_u, f (Function.update (e.symm (0, u)) sSub w) := fun v _ => by
    rw [gibbsStep_update_self]
    rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have h0mem : (0 : Fin N → F) ∈ K_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [mem_sliceZeroFinset_iff_concreteSliceMat hd T s, Function.update_self, Matrix.mulVec_zero]⟩
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨0, h0mem⟩).ne'), one_mul]

private noncomputable def gibbsChain {F : Type*} [Field F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) :
    (k : ℕ) → (s : Fin (d - 1)) → k ≤ s.val →
    (SliceTuple d N F hd → ℚ) → SliceTuple d N F hd → ℚ
  | 0, _, _, f => f
  | k + 1, s, hks, f =>
    gibbsStep hd T ⟨s.val - (k + 1), by have := s.isLt; omega⟩
      (gibbsChain hd T k s (by omega) f)

private lemma gibbsChain_nonneg {F : Type*} [Field F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) :
    ∀ (k : ℕ) (s : Fin (d - 1)) (hks : k ≤ s.val) {f : SliceTuple d N F hd → ℚ},
      (∀ z, 0 ≤ f z) → ∀ z, 0 ≤ gibbsChain hd T k s hks f z
  | 0, _, _, _, hf, z => hf z
  | k + 1, s, hks, _, hf, z =>
    gibbsStep_nonneg hd T _ (gibbsChain_nonneg hd T k s (by omega) hf) z

private lemma gibbsChain_sum_eq {F : Type*} [Field F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) :
    ∀ (k : ℕ) (s : Fin (d - 1)) (hks : k ≤ s.val) (f : SliceTuple d N F hd → ℚ),
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, gibbsChain hd T k s hks f z =
        ∑ z ∈ sliceZeroFinset (modeZero hd) T, f z
  | 0, _, _, _ => rfl
  | k + 1, s, hks, f => by
    rw [gibbsChain, gibbsStep_sum_eq, gibbsChain_sum_eq hd T k s (by omega) f]

private def mkSliceTuple {F : Type*} {d N : ℕ} (hd : 3 ≤ d) (v₁ : Fin N → F) (ω : Anchor d N F) :
    SliceTuple d N F hd := fun m =>
  if h1 : m.val.val = 1 then v₁
  else ω ⟨m.val, by have : m.val.val ≠ 0 := fun h => m.property (Fin.ext h); omega⟩

private noncomputable def anchorWeight {F : Type*} [CommRing F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) : ℕ :=
  open Classical in
  (Finset.univ.filter fun v₁ : Fin N → F =>
    mkSliceTuple hd v₁ ω ∈ sliceZeroFinset (modeZero hd) T).card

private lemma sum_anchorWeight_mul_eq {F : Type*} [CommRing F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (g : SliceTuple d N F hd → ℚ)
    (hg : ∀ (z : SliceTuple d N F hd) (w : Fin N → F),
      g (Function.update z (modeSub hd ⟨0, by omega⟩) w) = g z) :
    ∑ ω : Anchor d N F, (anchorWeight hd T ω : ℚ) * g (mkSliceTuple hd 0 ω) =
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, g z := by
  classical
  let m1 := modeSub hd ⟨0, by omega⟩
  let proj (z : SliceTuple d N F hd) : Anchor d N F :=
    fun m => z ⟨m.val, fun h => by
      have := congrArg Fin.val h
      dsimp only [modeZero] at this
      omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hfiber : ∑ z ∈ sliceZeroFinset (modeZero hd) T with proj z = ω, g z =
      ∑ _z ∈ sliceZeroFinset (modeZero hd) T with proj _z = ω, g (mkSliceTuple hd 0 ω) :=
    Finset.sum_congr rfl fun z hz => by
      have hp := (Finset.mem_filter.mp hz).2
      have hupd : Function.update z m1 0 = mkSliceTuple hd 0 ω := by
        funext m
        by_cases hm : m = m1
        · subst hm
          simp only [Function.update_self, mkSliceTuple, m1, modeSub, ↓reduceDIte]
        · have h1 : m.val.val ≠ 1 := fun h => hm (Subtype.ext (Fin.ext h))
          simp only [Function.update_of_ne hm, mkSliceTuple, h1, ↓reduceDIte, ← hp, proj]
      rw [← hg z 0, hupd]
  rw [hfiber, Finset.sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  symm
  refine Finset.card_bij (fun z _ => z m1) (fun z hz => ?_) (fun z₁ hz₁ z₂ hz₂ h1 => ?_)
    (fun v₁ hv₁ => ⟨mkSliceTuple hd v₁ ω, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hv₁).2, funext fun m => by
        simp only [proj, mkSliceTuple, show m.val.val ≠ 1 by omega, ↓reduceDIte]⟩,
      by simp only [mkSliceTuple, m1, ↓reduceDIte]⟩)
  · have hz' := Finset.mem_filter.mp hz
    have heq : mkSliceTuple hd (z m1) ω = z := by
      funext m
      by_cases hm : m = m1
      · subst hm
        simp only [mkSliceTuple, m1, modeSub, ↓reduceDIte]
      · have h1 : m.val.val ≠ 1 := fun h => hm (Subtype.ext (Fin.ext h))
        simp only [mkSliceTuple, h1, ↓reduceDIte, ← hz'.2, proj]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hz'.1⟩
  · have h1' := (Finset.mem_filter.mp hz₁).2
    have h2' := (Finset.mem_filter.mp hz₂).2
    funext m
    by_cases hm : m = m1
    · subst hm
      exact h1
    · have h1v : m.val.val ≠ 1 := fun h => hm (Subtype.ext (Fin.ext h))
      have h0v : m.val.val ≠ 0 := fun h => m.property (Fin.ext h)
      exact (congrFun h1' ⟨m.val, by omega⟩).trans (congrFun h2' ⟨m.val, by omega⟩).symm

private noncomputable def evalTowerTuple {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (t : ℕ) (u : TowerVar d N → F) :
    SliceTuple d N F hd := fun m =>
  if hlt : m.val.val < t then
    if hlt2 : m.val.val - 1 < d - 2 then
      fun ν => MvPolynomial.eval u (towerY hd T ω ⟨m.val.val - 1, hlt2⟩ ν)
    else 0
  else if h1 : m.val.val = 1 then 0
  else ω ⟨m.val, by
    have : m.val.val ≠ 0 := fun h => m.property (Fin.ext h); omega⟩

private lemma evalTowerTuple_one {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F) :
    evalTowerTuple hd T ω 1 u = mkSliceTuple hd 0 ω := by
  funext m
  have h0 : m.val.val ≠ 0 := fun h => m.property (Fin.ext h)
  simp only [evalTowerTuple, show ¬ (m.val.val < 1) by omega, ↓reduceDIte, mkSliceTuple]

private lemma towerMat_map_eval_eq {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F)
    (s : Fin (d - 1)) (u : TowerVar d N → F) :
    (towerMat hd T ω s).map (MvPolynomial.eval u) =
      concreteSliceMat hd T s (evalTowerTuple hd T ω (s.val + 1) u) := by
  ext i j
  simp only [Matrix.map_apply, towerMat, towerSliceMat, concreteSliceMat]
  change (MvPolynomial.aeval u) (extendTensor T (towerSliceArgs hd ω (towerY hd T ω) s i j)) = _
  rw [extendTensor_map, extendTensor_self]
  congr 1
  funext m
  simp only [towerSliceArgs]
  split_ifs with hm0 hms hlt
  · funext ν
    simp only [Pi.single_apply]
    split_ifs <;> simp only [map_one, map_zero]
  · funext ν
    simp only [Pi.single_apply]
    split_ifs <;> simp only [map_one, map_zero]
  · have hlt2 : m.val - 1 < d - 2 := by
      have := s.isLt
      omega
    simp only [evalTowerTuple, hlt, hlt2, ↓reduceDIte]
    rfl
  · simp only [evalTowerTuple, hlt, show m.val ≠ 1 by omega, ↓reduceDIte]
    funext ν
    exact MvPolynomial.aeval_C u _

private def patchBlock {F : Type*} {d N : ℕ} (t : Fin (d - 2))
    (u : TowerVar d N → F) (v : Fin N → F) : TowerVar d N → F :=
  fun x => if x.1 = t then v x.2 else u x

private lemma eval_eq_of_vars_subset {F : Type*} [Field F] {d N s : ℕ}
    {p : MvPolynomial (TowerVar d N) F} (hvars : p.vars ⊆ varLt d N s)
    {u₁ u₂ : TowerVar d N → F} (heq : ∀ x, x.1.val + 1 < s → u₁ x = u₂ x) :
    MvPolynomial.eval u₁ p = MvPolynomial.eval u₂ p :=
  MvPolynomial.eval₂Hom_congr' rfl (fun x hx _ => heq x (Finset.mem_filter.mp (hvars hx)).2) rfl

private lemma eval_patchBlock_of_vars_subset {F : Type*} [Field F] {d N : ℕ}
    {t : Fin (d - 2)} {p : MvPolynomial (TowerVar d N) F}
    (hvars : p.vars ⊆ varLt d N (t.val + 1)) (u : TowerVar d N → F) (v : Fin N → F) :
    MvPolynomial.eval (patchBlock t u v) p = MvPolynomial.eval u p :=
  eval_eq_of_vars_subset hvars fun x hlt => by
    simp only [patchBlock, show x.1 ≠ t by intro h; rw [h] at hlt; omega, ↓reduceIte]

private lemma evalTowerTuple_patchBlock_succ {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F)
    (t : Fin (d - 2)) (u : TowerVar d N → F) (v : Fin N → F) :
    evalTowerTuple hd T ω (t.val + 2) (patchBlock t u v) =
      Function.update (evalTowerTuple hd T ω (t.val + 1) u) (modeSub hd (stepOf hd t))
        (adjProj (concreteSliceMat hd T (stepOf hd t) (evalTowerTuple hd T ω (t.val + 1) u))
          (towerI hd T ω (stepOf hd t)) (towerJ hd T ω (stepOf hd t)) v) := by
  funext m
  by_cases hm : m = modeSub hd (stepOf hd t)
  · subst hm
    rw [Function.update_self]
    simp only [evalTowerTuple, stepOf, show t.val + 1 < t.val + 2 by omega,
      show t.val + 1 - 1 < d - 2 by have := t.isLt; omega, ↓reduceDIte]
    funext ν
    rw [show (⟨t.val + 1 - 1, _⟩ : Fin (d - 2)) = t from Fin.ext (by dsimp only; omega),
      congrFun (towerY_eq_adjProj hd T ω t) ν, adjProj_map]
    have hmat_eq : (towerMat hd T ω (stepOf hd t)).map (MvPolynomial.eval (patchBlock t u v)) =
        concreteSliceMat hd T (stepOf hd t) (evalTowerTuple hd T ω (t.val + 1) u) := by
      rw [← towerMat_map_eval_eq hd T ω (stepOf hd t) u]
      ext i j; exact eval_patchBlock_of_vars_subset
        ((towerMat_and_Y_vars_subset hd T ω (stepOf hd t)).1 i j) u v
    rw [hmat_eq]
    refine congrFun (congrArg (adjProj _ _ _) (funext fun ν' => ?_)) ν
    simp only [MvPolynomial.eval_X, patchBlock, ↓reduceIte]
  · rw [Function.update_of_ne hm]
    have hm_ne : m.val.val ≠ t.val + 1 := fun h => hm (Subtype.ext (Fin.ext h))
    simp only [evalTowerTuple]
    by_cases hlt : m.val.val < t.val + 1
    · have hlt2 : m.val.val - 1 < d - 2 := by have := t.isLt; omega
      simp only [hlt, show m.val.val < t.val + 2 by omega, hlt2, ↓reduceDIte]
      funext ν
      have h0 : m.val.val ≠ 0 := fun h => m.property (Fin.ext h)
      have hm_lt := m.val.isLt
      have hvars : (towerY hd T ω ⟨m.val.val - 1, hlt2⟩ ν).vars ⊆ varLt d N (t.val + 1) :=
        ((towerMat_and_Y_vars_subset hd T ω ⟨m.val.val - 1, by omega⟩).2 hlt2 ν).trans
          fun x hx => by
            simp only [varLt, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
      exact eval_patchBlock_of_vars_subset hvars u v
    · simp only [hlt, show ¬ (m.val.val < t.val + 2) by omega, ↓reduceDIte]

private abbrev BlockRange (d : ℕ) (a b : ℕ) := {j : Fin (d - 2) // a ≤ j.val ∧ j.val < b}

private def mergeBlocks {F : Type*} {d N a b : ℕ}
    (u : TowerVar d N → F) (v : BlockRange d a b → Fin N → F) : TowerVar d N → F :=
  fun x => if hx : a ≤ x.1.val ∧ x.1.val < b then v ⟨x.1, hx⟩ x.2 else u x

private def blockRangeFunEquiv {α : Type*} {d a b : ℕ} (ha : a < d - 2) (hab : a < b) :
    (BlockRange d a b → α) ≃ α × (BlockRange d (a + 1) b → α) where
  toFun v := (v ⟨⟨a, ha⟩, le_rfl, hab⟩, fun j => v ⟨j.val, by have := j.property; omega⟩)
  invFun p j :=
    if h : j.val.val = a then p.1
    else p.2 ⟨j.val, by have := j.property; omega⟩
  left_inv v := funext fun j => by
    dsimp only
    by_cases h : j.val.val = a
    · simp only [h, ↓reduceDIte]; exact congrArg v (Subtype.ext (Fin.ext h.symm))
    · simp only [h, ↓reduceDIte]
  right_inv p := Prod.ext (by simp only [↓reduceDIte])
    (funext fun j => by
      dsimp only
      have hne : j.val.val ≠ a := by have := j.property; omega
      simp only [hne, ↓reduceDIte])

private lemma mergeBlocks_blockRangeFunEquiv {F : Type*} {d N a b : ℕ}
    (ha : a < d - 2) (hab : a < b) (u : TowerVar d N → F) (v : BlockRange d a b → Fin N → F) :
    mergeBlocks (patchBlock ⟨a, ha⟩ u (blockRangeFunEquiv ha hab v).1)
      (blockRangeFunEquiv ha hab v).2 = mergeBlocks u v := by
  funext x
  dsimp only [mergeBlocks, patchBlock, blockRangeFunEquiv, Equiv.coe_fn_mk]
  by_cases hx2 : a + 1 ≤ x.1.val ∧ x.1.val < b
  · have hx1 : a ≤ x.1.val ∧ x.1.val < b := by omega
    simp only [hx1, hx2, and_self, ↓reduceDIte]
  · by_cases hx1 : a ≤ x.1.val ∧ x.1.val < b
    · have hxa : x.1 = ⟨a, ha⟩ := Fin.ext (by dsimp only; omega)
      simp only [hx2, ↓reduceDIte]
      simp only [hx1, and_self, ↓reduceDIte]
      simp only [hxa, ↓reduceIte]
    · have hne : x.1 ≠ ⟨a, ha⟩ := fun h => hx1 ⟨by rw [h], by rw [h]; exact hab⟩
      simp only [hx1, hx2, hne, ↓reduceDIte, ↓reduceIte]

private lemma sum_mergeBlocks_eq {F : Type*} [Fintype F] {d N a b : ℕ}
    (f : (TowerVar d N → F) → ℚ) :
    ∑ u : TowerVar d N → F, ∑ v : BlockRange d a b → Fin N → F, f (mergeBlocks u v) =
      (Fintype.card (BlockRange d a b → Fin N → F) : ℚ) * ∑ u : TowerVar d N → F, f u := by
  let swapFn (p : (TowerVar d N → F) × (BlockRange d a b → Fin N → F)) :
      (TowerVar d N → F) × (BlockRange d a b → Fin N → F) :=
    (mergeBlocks p.1 p.2, fun j i => p.1 (j.val, i))
  have hinv : Function.Involutive swapFn := fun ⟨u, v⟩ =>
    Prod.ext (funext fun x => by
      dsimp only [swapFn, mergeBlocks]
      split_ifs <;> rfl)
      (funext fun j => funext fun i => by
        simp only [swapFn, mergeBlocks, j.property, and_self, ↓reduceDIte])
  rw [← Fintype.sum_prod_type']
  change (∑ p, f (swapFn p).1) = _
  rw [Fintype.sum_equiv hinv.toPerm (fun p => f (swapFn p).1) (fun p => f p.1) (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

private lemma detRank_concreteSliceMat_evalTowerTuple {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (s : Fin (d - 1))
    (u : TowerVar d N → F) (hPt : MvPolynomial.eval u (towerDet hd T ω s) ≠ 0) :
    detRank (concreteSliceMat hd T s (evalTowerTuple hd T ω (s.val + 1) u)) =
      towerRank hd T ω s := by
  rw [← towerMat_map_eval_eq hd T ω s u]
  exact detRank_map_eq (MvPolynomial.eval u) (towerMat hd T ω s) hPt

private lemma gibbsStep_evalTowerTuple_eq {F : Type*} [Field F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (t : Fin (d - 2))
    (u : TowerVar d N → F) (hPt : MvPolynomial.eval u (towerDet hd T ω (stepOf hd t)) ≠ 0)
    (f : SliceTuple d N F hd → ℚ) :
    gibbsStep hd T (stepOf hd t) f (evalTowerTuple hd T ω (t.val + 1) u) =
      ((Fintype.card F ^ N : ℕ) : ℚ)⁻¹ *
        ∑ w : Fin N → F, f (evalTowerTuple hd T ω (t.val + 2) (patchBlock t u w)) := by
  classical
  set s := stepOf hd t
  set M := concreteSliceMat hd T s (evalTowerTuple hd T ω (t.val + 1) u)
  have hrM : detRank M = towerRank hd T ω s :=
    detRank_concreteSliceMat_evalTowerTuple hd T ω s u hPt
  have hdetM : (M.submatrix (towerI hd T ω s ∘ Fin.cast hrM)
      (towerJ hd T ω s ∘ Fin.cast hrM)).det ≠ 0 := by
    have hre : M.submatrix (towerI hd T ω s ∘ Fin.cast hrM)
        (towerJ hd T ω s ∘ Fin.cast hrM) =
        Matrix.reindex (finCongr hrM.symm) (finCongr hrM.symm)
          ((MvPolynomial.eval u).mapMatrix ((towerMat hd T ω s).submatrix
            (towerI hd T ω s) (towerJ hd T ω s))) := by
      ext a b
      have hMeq : M = (towerMat hd T ω s).map (MvPolynomial.eval u) :=
        (towerMat_map_eval_eq hd T ω s u).symm
      simp only [Matrix.submatrix_apply, Function.comp_apply, Matrix.reindex_apply,
        finCongr_symm, finCongr_apply, RingHom.mapMatrix_apply, hMeq, Matrix.map_apply]
    rwa [hre, Matrix.det_reindex_self, ← RingHom.map_det]
  have hadj_cast : ∀ w : Fin N → F,
      adjProj M (towerI hd T ω s ∘ Fin.cast hrM) (towerJ hd T ω s ∘ Fin.cast hrM) w =
      adjProj M (towerI hd T ω s) (towerJ hd T ω s) w := fun w => by
    have hgen : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂) (I J : Fin r₂ → Fin N),
        adjProj M (I ∘ Fin.cast hr) (J ∘ Fin.cast hr) w = adjProj M I J w := by
      intro _ _ hr _ _; subst hr; rfl
    exact hgen hrM _ _
  have hKeq : (Finset.univ.filter fun w : Fin N → F =>
      Function.update (evalTowerTuple hd T ω (t.val + 1) u) (modeSub hd s) w ∈
        sliceZeroFinset (modeZero hd) T) =
      Finset.univ.filter fun w : Fin N → F => M.mulVec w = 0 := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_sliceZeroFinset_iff_concreteSliceMat hd T s,
      concreteSliceMat_update_self, Function.update_self]
  simp only [gibbsStep, hKeq]
  rw [adjProj_avg_eq M hdetM (fun w => f (Function.update (evalTowerTuple hd T ω (t.val + 1) u)
    (modeSub hd s) w))]
  congr 1; refine Finset.sum_congr rfl fun w _ => ?_
  rw [hadj_cast w, evalTowerTuple_patchBlock_succ hd T ω t u w]

private lemma gibbsChain_ge_avg_of_bad {F : Type*} [Field F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    {A : ℕ} (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F)
    (s : Fin (d - 1)) (hs1 : 1 ≤ s.val) (I' J' : Fin (A + 1) → Fin N) :
    letI := Classical.decEq F
    let Pprod : MvPolynomial (TowerVar d N) F :=
      ((towerMat hd T ω s).submatrix I' J').det *
        ∏ j : Fin s.val, towerDet hd T ω ⟨j.val, by have := s.isLt; omega⟩
    ∀ (k : ℕ) (hks : k ≤ s.val) (u : TowerVar d N → F),
      gibbsChain hd T k s hks (rankIndicator hd T A s)
        (evalTowerTuple hd T ω (s.val - k + 1) u) ≥
      ((Fintype.card (BlockRange d (s.val - k) s.val → Fin N → F) : ℕ) : ℚ)⁻¹ *
        ∑ v : BlockRange d (s.val - k) s.val → Fin N → F,
          if MvPolynomial.eval (mergeBlocks u v) Pprod ≠ 0 then (1 : ℚ) else 0 := by
  classical
  intro Pprod k
  induction k with
  | zero =>
    intro hks u
    have : IsEmpty (BlockRange d (s.val - 0) s.val) := ⟨fun j => by have := j.property; omega⟩
    rw [Fintype.card_eq_one_iff.mpr ⟨default, fun _ => Subsingleton.elim _ _⟩, Nat.cast_one,
      inv_one, one_mul, Fintype.sum_unique, gibbsChain]
    have hmerge : mergeBlocks u (default : BlockRange d (s.val - 0) s.val → Fin N → F) = u :=
      funext fun x => by
        simp only [mergeBlocks, show ¬ (s.val - 0 ≤ x.1.val ∧ x.1.val < s.val) by omega,
          ↓reduceDIte]
    rw [hmerge]
    split_ifs with hPprod
    · simp only [rankIndicator]
      have hQne : MvPolynomial.eval u (((towerMat hd T ω s).submatrix I' J').det) ≠ 0 :=
        fun h0 => hPprod (by simp only [Pprod, map_mul, h0, zero_mul])
      have hdet_ne : ((concreteSliceMat hd T s (evalTowerTuple hd T ω (s.val - 0 + 1) u)).submatrix
          I' J').det ≠ 0 := by
        have hsub : (concreteSliceMat hd T s (evalTowerTuple hd T ω (s.val - 0 + 1) u)).submatrix
            I' J' = (MvPolynomial.eval u).mapMatrix ((towerMat hd T ω s).submatrix I' J') := by
          simp only [Nat.sub_zero, ← towerMat_map_eval_eq hd T ω s u]
          rfl
        rwa [hsub, ← RingHom.map_det]
      simp only [(detMinor_colInj_and_le hdet_ne).2, ↓reduceIte, le_rfl]
    · simp only [rankIndicator]
      split_ifs <;> norm_num
  | succ k ih =>
    intro hks u
    set t : ℕ := s.val - (k + 1)
    have ht_lt : t < d - 2 := by
      have := s.isLt
      omega
    set tFin : Fin (d - 2) := ⟨t, ht_lt⟩
    by_cases hPt : MvPolynomial.eval u (towerDet hd T ω (stepOf hd tFin)) = 0
    · have hzero : ∀ v : BlockRange d t s.val → Fin N → F,
          MvPolynomial.eval (mergeBlocks u v) Pprod = 0 := fun v => by
        simp only [Pprod, map_mul, map_prod]
        apply mul_eq_zero_of_right
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨t, by omega⟩ : Fin s.val)) ?_
        have hvars := vars_det_submatrix_subset
          (towerMat_and_Y_vars_subset hd T ω (stepOf hd tFin)).1
          (towerI hd T ω (stepOf hd tFin)) (towerJ hd T ω (stepOf hd tFin))
        exact (eval_eq_of_vars_subset hvars fun x hlt => by
          dsimp only [stepOf, tFin] at hlt
          simp only [mergeBlocks, show ¬ (t ≤ x.1.val ∧ x.1.val < s.val) by omega,
            ↓reduceDIte]).trans hPt
      have hsum0 : (∑ v : BlockRange d t s.val → Fin N → F,
          if MvPolynomial.eval (mergeBlocks u v) Pprod ≠ 0 then (1 : ℚ) else 0) = 0 :=
        Finset.sum_eq_zero fun v _ => by
          simp only [hzero v, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [hsum0, mul_zero]
      exact gibbsChain_nonneg hd T (k + 1) s hks (fun _ => by
        simp only [rankIndicator]
        split_ifs <;> norm_num) _
    · have hstep_avg : gibbsChain hd T (k + 1) s hks (rankIndicator hd T A s)
            (evalTowerTuple hd T ω (t + 1) u) =
          ((Fintype.card F ^ N : ℕ) : ℚ)⁻¹ *
            ∑ w : Fin N → F, gibbsChain hd T k s (by omega) (rankIndicator hd T A s)
              (evalTowerTuple hd T ω (s.val - k + 1) (patchBlock tFin u w)) := by
        change gibbsStep hd T (stepOf hd tFin) _ (evalTowerTuple hd T ω (tFin.val + 1) u) = _
        rw [gibbsStep_evalTowerTuple_eq hd T ω tFin u hPt,
          show tFin.val + 2 = s.val - k + 1 by dsimp only [tFin]; omega]
      have hge_ih := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => ih (by omega) (patchBlock tFin u w))
        (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card F ^ N)))
      rw [← hstep_avg] at hge_ih
      generalize hsub : s.val - k = a at hge_ih
      obtain rfl : a = t + 1 := by omega
      refine le_trans ?_ hge_ih
      rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← Nat.cast_mul]
      let eV := blockRangeFunEquiv (α := Fin N → F) ht_lt (by omega : t < s.val)
      have hcard_eq : Fintype.card (BlockRange d t s.val → Fin N → F) =
          Fintype.card F ^ N * Fintype.card (BlockRange d (t + 1) s.val → Fin N → F) := by
        rw [Fintype.card_congr eV, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [hcard_eq]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      rw [← Fintype.sum_prod_type']
      refine le_of_eq (Fintype.sum_equiv eV _ _ fun v => ?_)
      simp only [eV, tFin, mergeBlocks_blockRangeFunEquiv]

private lemma totalDegree_prod_towerDet_le {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (A m : ℕ) (hm : m ≤ d - 1)
    (hrank : ∀ t : Fin (d - 1), 1 ≤ t.val → t.val < m → towerRank hd T ω t ≤ A) :
    (∏ j : Fin m, towerDet hd T ω ⟨j.val, by omega⟩).totalDegree ≤
      ∑ t ∈ Finset.Ico 1 (m + 1), A * muSeq A t := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ j : Fin m, (towerDet hd T ω ⟨j.val, by omega⟩).totalDegree
      ≤ ∑ j : Fin m, A * muSeq A (j.val + 1) := Finset.sum_le_sum fun j _ => by
        have hjlt := j.isLt
        have hmat_j := (towerMat_and_Y_totalDegree_le hd T ω A ⟨j.val, by omega⟩
          (fun t ht1 htlt => hrank t ht1 (by dsimp only at htlt; omega))).1
        have hd_j := Cslib.ForMathlib.MvPolynomial.totalDegree_det_le
          ((towerMat hd T ω ⟨j.val, by omega⟩).submatrix
            (towerI hd T ω ⟨j.val, by omega⟩) (towerJ hd T ω ⟨j.val, by omega⟩))
          (muSeq A (j.val + 1)) (fun _ _ => hmat_j _ _)
        rw [Fintype.card_fin] at hd_j
        refine hd_j.trans ?_
        by_cases hj0 : j.val = 0
        · simp only [hj0, zero_add, muSeq_one, mul_zero, le_rfl]
        · exact Nat.mul_le_mul_right _ (hrank ⟨j.val, by omega⟩ (by dsimp only; omega) hjlt)
    _ = ∑ t ∈ Finset.Ico 1 (m + 1), A * muSeq A t :=
        Finset.sum_bij (fun j _ => j.val + 1)
          (fun j _ => Finset.mem_Ico.mpr ⟨by omega, by have := j.isLt; omega⟩)
          (fun _ _ _ _ h => Fin.ext (by omega))
          (fun t ht => ⟨⟨t - 1, by have := Finset.mem_Ico.mp ht; omega⟩,
            Finset.mem_univ _, by dsimp only; have := Finset.mem_Ico.mp ht; omega⟩)
          (fun _ _ => rfl)

private lemma bad_anchor_weight_le_one {F : Type*} [Field F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    {A : ℕ} (T : (Fin d → Fin N → F) →ₘₗ[F] F)
    (hark : Fintype.card F ^ A * (sliceZeroFinset (modeZero hd) T).card ≥
      ∏ _k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ N) :
    open Classical in
    (Fintype.card F : ℚ) *
      ∑ ω ∈ Finset.univ.filter (fun ω : Anchor d N F =>
        A + 1 ≤ towerRank hd T ω ⟨0, by omega⟩), (anchorWeight hd T ω : ℚ) ≤
      ((sliceZeroFinset (modeZero hd) T).card : ℚ) := by
  classical
  have h1 : ∑ ω ∈ Finset.univ.filter (fun ω : Anchor d N F =>
      A + 1 ≤ towerRank hd T ω ⟨0, by omega⟩), (anchorWeight hd T ω : ℚ) =
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, rankIndicator hd T A ⟨0, by omega⟩ z := by
    rw [← sum_anchorWeight_mul_eq hd T (rankIndicator hd T A ⟨0, by omega⟩) (fun z w => by
      simp only [rankIndicator, concreteSliceMat_update_self]), Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    set s0 : Fin (d - 1) := ⟨0, by omega⟩
    have hdet0 : MvPolynomial.eval 0 (towerDet hd T ω s0) ≠ 0 := by
      have hvars := vars_det_submatrix_subset (towerMat_and_Y_vars_subset hd T ω s0).1
        (towerI hd T ω s0) (towerJ hd T ω s0)
      have hemp : (towerDet hd T ω s0).vars = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
          have := (Finset.mem_filter.mp (hvars hv)).2
          dsimp only [varLt, s0] at this; omega
      have hC := MvPolynomial.vars_eq_empty_iff_eq_C.mp hemp
      intro h0; apply towerDet_ne_zero hd T ω s0
      rw [hC, MvPolynomial.eval_C] at h0; rw [hC, h0, map_zero]
    have hr1 : detRank (concreteSliceMat hd T s0 (mkSliceTuple hd 0 ω)) =
        towerRank hd T ω s0 := by
      rw [← evalTowerTuple_one hd T ω 0]
      exact detRank_concreteSliceMat_evalTowerTuple hd T ω s0 0 hdet0
    simp only [rankIndicator, hr1]; split_ifs <;> simp only [mul_one, mul_zero]
  rw [h1]
  exact sum_rankIndicator_le hd T hark ⟨0, by omega⟩

private lemma gibbsChain_update_first {F : Type*} [Field F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (s : Fin (d - 1)) (hs1 : 1 ≤ s.val)
    (f : SliceTuple d N F hd → ℚ) (z : SliceTuple d N F hd) (w : Fin N → F) :
    gibbsChain hd T s.val s le_rfl f (Function.update z (modeSub hd ⟨0, by omega⟩) w) =
      gibbsChain hd T s.val s le_rfl f z := by
  have hgen : ∀ (k : ℕ) (hk : k + 1 ≤ s.val) (h0 : s.val - (k + 1) = 0),
      gibbsChain hd T (k + 1) s hk f (Function.update z (modeSub hd ⟨0, by omega⟩) w) =
        gibbsChain hd T (k + 1) s hk f z := fun k hk h0 => by
    dsimp only [gibbsChain]
    have hfin : (⟨s.val - (k + 1), by have := s.isLt; omega⟩ : Fin (d - 1)) = ⟨0, by omega⟩ :=
      Fin.ext h0
    rw [hfin]; exact gibbsStep_update_self hd T ⟨0, by omega⟩ _ z w
  have hgen2 : ∀ (k : ℕ) (hk : k = s.val) (hle : k ≤ s.val),
      gibbsChain hd T k s hle f (Function.update z (modeSub hd ⟨0, by omega⟩) w) =
        gibbsChain hd T k s hle f z →
      gibbsChain hd T s.val s le_rfl f (Function.update z (modeSub hd ⟨0, by omega⟩) w) =
        gibbsChain hd T s.val s le_rfl f z := by
    intro k hk _ h; subst hk; exact h
  exact hgen2 (s.val - 1 + 1) (by omega) (by omega) (hgen (s.val - 1) (by omega) (by omega))

private lemma bad_anchor_weight_le_step {F : Type*} [Field F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    {A : ℕ} (hq_2D : 2 * ((A + 2) * muSeq A (d - 1) - (d - 2)) ≤ Fintype.card F)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F)
    (hark : Fintype.card F ^ A * (sliceZeroFinset (modeZero hd) T).card ≥
      ∏ _k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ N)
    (s : Fin (d - 1)) (hs1 : 1 ≤ s.val) :
    open Classical in
    (Fintype.card F : ℚ) *
      ∑ ω ∈ Finset.univ.filter (fun ω : Anchor d N F =>
        (∀ t : Fin (d - 1), 1 ≤ t.val → t.val < s.val → towerRank hd T ω t ≤ A) ∧
          A + 1 ≤ towerRank hd T ω s), (anchorWeight hd T ω : ℚ) ≤
      2 * ((sliceZeroFinset (modeZero hd) T).card : ℚ) := by
  classical
  set Es : Finset (Anchor d N F) := Finset.univ.filter fun ω =>
    (∀ t : Fin (d - 1), 1 ≤ t.val → t.val < s.val → towerRank hd T ω t ≤ A) ∧
      A + 1 ≤ towerRank hd T ω s
  have hhalf : ∀ ω ∈ Es, (1 : ℚ) / 2 ≤ gibbsChain hd T s.val s le_rfl
      (rankIndicator hd T A s) (mkSliceTuple hd 0 ω) := fun ω hω => by
    have hω' := (Finset.mem_filter.mp hω).2
    obtain ⟨I', J', hQne⟩ := exists_submatrix_det_ne_zero_of_le (towerMat hd T ω s) hω'.2
    set Pprod : MvPolynomial (TowerVar d N) F :=
      ((towerMat hd T ω s).submatrix I' J').det *
        ∏ j : Fin s.val, towerDet hd T ω ⟨j.val, by have := s.isLt; omega⟩
    have hPne : Pprod ≠ 0 := mul_ne_zero hQne (Finset.prod_ne_zero_iff.mpr fun j _ =>
      towerDet_ne_zero hd T ω ⟨j.val, by have := s.isLt; omega⟩)
    have hPdeg : Pprod.totalDegree ≤ (A + 2) * muSeq A (d - 1) - (d - 2) := by
      have hQdeg := Cslib.ForMathlib.MvPolynomial.totalDegree_det_le
        ((towerMat hd T ω s).submatrix I' J') (muSeq A (s.val + 1))
        (fun _ _ => (towerMat_and_Y_totalDegree_le hd T ω A s hω'.1).1 _ _)
      rw [Fintype.card_fin] at hQdeg
      have hprod_deg := totalDegree_prod_towerDet_le hd T ω A s.val (by omega) hω'.1
      have hdelta := delta_mono A (s₁ := s.val + 1) (s₂ := d - 1) (by omega)
        (by have := s.isLt; omega)
      have hdeq := delta_eq_sum_deg A (s := s.val + 1) (by omega)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    let V_in := BlockRange d 0 s.val → Fin N → F
    set LHS := gibbsChain hd T s.val s le_rfl (rankIndicator hd T A s) (mkSliceTuple hd 0 ω)
    have hsum_all : (Fintype.card (TowerVar d N → F) : ℚ) * LHS ≥
        ((Finset.univ.filter fun u : TowerVar d N → F =>
          MvPolynomial.eval u Pprod ≠ 0).card : ℚ) := by
      have hge : (Fintype.card (TowerVar d N → F) : ℚ) * LHS ≥
          ((Fintype.card V_in : ℕ) : ℚ)⁻¹ *
            ∑ u : TowerVar d N → F, ∑ v : V_in,
              if MvPolynomial.eval (mergeBlocks u v) Pprod ≠ 0 then (1 : ℚ) else 0 := by
        calc (Fintype.card (TowerVar d N → F) : ℚ) * LHS
            = ∑ _u : TowerVar d N → F, LHS := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≥ ∑ u : TowerVar d N → F, ((Fintype.card V_in : ℕ) : ℚ)⁻¹ *
                ∑ v : V_in, if MvPolynomial.eval (mergeBlocks u v) Pprod ≠ 0 then (1 : ℚ) else 0 :=
              Finset.sum_le_sum fun u _ => by
                have h := gibbsChain_ge_avg_of_bad hd T ω s hs1 I' J' s.val le_rfl u
                rwa [Nat.sub_self, zero_add, evalTowerTuple_one] at h
          _ = ((Fintype.card V_in : ℕ) : ℚ)⁻¹ *
                ∑ u : TowerVar d N → F, ∑ v : V_in,
                  if MvPolynomial.eval (mergeBlocks u v) Pprod ≠ 0 then (1 : ℚ) else 0 :=
              (Finset.mul_sum _ _ _).symm
      rw [sum_mergeBlocks_eq (a := 0) (b := s.val)
          (f := fun u => if MvPolynomial.eval u Pprod ≠ 0 then (1 : ℚ) else 0),
        Finset.sum_boole, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul] at hge
      exact hge
    have hsz_q : (Fintype.card (TowerVar d N → F) : ℚ) ≤
        2 * ((Finset.univ.filter fun u : TowerVar d N → F =>
          MvPolynomial.eval u Pprod ≠ 0).card : ℚ) := by
      rw [Fintype.card_fun]
      exact_mod_cast schwartz_zippel_half hPne hPdeg hq_2D
    have hNall_pos : (0 : ℚ) < (Fintype.card (TowerVar d N → F) : ℚ) := by
      exact_mod_cast Fintype.card_pos
    nlinarith
  have hsum_le : ((1 : ℚ) / 2) * ∑ ω ∈ Es, (anchorWeight hd T ω : ℚ) ≤
      ∑ ω : Anchor d N F, (anchorWeight hd T ω : ℚ) *
        gibbsChain hd T s.val s le_rfl (rankIndicator hd T A s) (mkSliceTuple hd 0 ω) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun ω hω => ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun _ =>
      mul_nonneg (Nat.cast_nonneg _) (gibbsChain_nonneg hd T s.val s le_rfl
        (fun _ => by simp only [rankIndicator]; split_ifs <;> norm_num) _))
    rw [mul_comm ((1 : ℚ) / 2)]
    exact mul_le_mul_of_nonneg_left (hhalf ω hω) (Nat.cast_nonneg _)
  rw [sum_anchorWeight_mul_eq hd T _ (gibbsChain_update_first hd T s hs1 _),
    gibbsChain_sum_eq] at hsum_le
  have htail := sum_rankIndicator_le hd T hark s
  nlinarith [show (0 : ℚ) ≤ (Fintype.card F : ℚ) from Nat.cast_nonneg _]

private lemma exists_good_anchor_and_eval {F : Type*} [Field F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    {A : ℕ} (hq : prkFieldThreshold d A ≤ Fintype.card F) (T : (Fin d → Fin N → F) →ₘₗ[F] F)
    (hark : Fintype.card F ^ A * (sliceZeroFinset (modeZero hd) T).card ≥
      ∏ _k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ N) :
    ∃ (ω : Anchor d N F) (u : TowerVar d N → F),
      (∀ s : Fin (d - 1), towerRank hd T ω s ≤ A) ∧
      (∀ s : Fin (d - 1), MvPolynomial.eval u (towerDet hd T ω s) ≠ 0) := by
  classical
  have hq_unfold :
      max (2 * d - 2) (2 * ((A + 2) * muSeq A (d - 1) - (d - 2))) ≤ Fintype.card F := by
    simpa only [prkFieldThreshold, muSeq, show ¬ (d ≤ 2) by omega,
      show ¬ (d - 1 ≤ 1) by omega, show d - 1 - 1 = d - 2 by omega, ↓reduceIte] using hq
  have hq_2d : 2 * d - 2 ≤ Fintype.card F := (le_max_left _ _).trans hq_unfold
  have hq_2D : 2 * ((A + 2) * muSeq A (d - 1) - (d - 2)) ≤ Fintype.card F :=
    (le_max_right _ _).trans hq_unfold
  set Z := sliceZeroFinset (modeZero hd) T
  have hZpos : (0 : ℚ) < (Z.card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_sliceZeroFinset (by omega) _ T⟩
  set E1 : Finset (Anchor d N F) :=
    Finset.univ.filter fun ω => A + 1 ≤ towerRank hd T ω ⟨0, by omega⟩
  set Good : Finset (Anchor d N F) :=
    Finset.univ.filter fun ω => ∀ s : Fin (d - 1), towerRank hd T ω s ≤ A
  have hgood_ne : Good.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    let badAt (j : Fin (d - 2)) : Finset (Anchor d N F) :=
      Finset.univ.filter fun ω =>
        (∀ t : Fin (d - 1), 1 ≤ t.val → t.val < j.val + 1 → towerRank hd T ω t ≤ A) ∧
          A + 1 ≤ towerRank hd T ω (succStepOf hd j)
    have hcover : (Finset.univ : Finset (Anchor d N F)) ⊆ E1 ∪ Finset.univ.biUnion badAt := by
      intro ω _
      have hnot : ¬ ∀ s : Fin (d - 1), towerRank hd T ω s ≤ A := by
        have : ω ∉ Good := hemp.symm ▸ Finset.notMem_empty ω
        simpa only [Good, Finset.mem_filter, Finset.mem_univ, true_and] using this
      push Not at hnot
      by_cases h1 : A + 1 ≤ towerRank hd T ω ⟨0, by omega⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · refine Finset.mem_union_right _ ?_
        have hex : ∃ s : ℕ, ∃ hs : s < d - 1, 1 ≤ s ∧ A + 1 ≤ towerRank hd T ω ⟨s, hs⟩ := by
          rcases hnot with ⟨⟨s, hs⟩, hgt⟩
          refine ⟨s, hs, ?_, by omega⟩
          by_contra hlt
          obtain rfl : s = 0 := by omega
          omega
        let s₀ := Nat.find hex
        rcases Nat.find_spec hex with ⟨hs₀, hs₀1, hgt₀⟩
        refine Finset.mem_biUnion.mpr ⟨⟨s₀ - 1, by omega⟩, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht1 htlt => ?_, ?_⟩⟩
        · dsimp only at htlt
          by_contra hgt_t
          exact Nat.find_min hex (by omega) ⟨t.isLt, ht1, by
            simpa only [Fin.eta] using (show A + 1 ≤ towerRank hd T ω t by omega)⟩
        · simpa only [succStepOf, show s₀ - 1 + 1 = s₀ by omega] using hgt₀
    have hsum_card : ∑ ω : Anchor d N F, (anchorWeight hd T ω : ℚ) = (Z.card : ℚ) := by
      simpa only [mul_one, Finset.sum_const, nsmul_eq_mul] using
        sum_anchorWeight_mul_eq hd T (fun _ => (1 : ℚ)) (fun _ _ => rfl)
    have hsum_all : (Z.card : ℚ) ≤ ∑ ω ∈ E1, (anchorWeight hd T ω : ℚ) +
        ∑ j : Fin (d - 2), ∑ ω ∈ badAt j, (anchorWeight hd T ω : ℚ) := by
      rw [← hsum_card]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hcover
        (f := fun ω => (anchorWeight hd T ω : ℚ)) (fun _ _ _ => Nat.cast_nonneg _)
      have hun := Finset.sum_union_le_of_nonneg (s := E1) (t := Finset.univ.biUnion badAt)
        (f := fun ω => (anchorWeight hd T ω : ℚ)) (fun _ _ => Nat.cast_nonneg _)
      have hbi := Finset.sum_biUnion_le_of_nonneg Finset.univ badAt
        (f := fun ω => (anchorWeight hd T ω : ℚ)) (fun _ _ => Nat.cast_nonneg _)
      exact hsub.trans (hun.trans (add_le_add le_rfl hbi))
    have hmul_q : (Fintype.card F : ℚ) * (Z.card : ℚ) ≤ ((2 * d - 3 : ℕ) : ℚ) * (Z.card : ℚ) := by
      have h1 : (Fintype.card F : ℚ) * (Z.card : ℚ) ≤
          (Fintype.card F : ℚ) * ∑ ω ∈ E1, (anchorWeight hd T ω : ℚ) +
          ∑ j : Fin (d - 2), (Fintype.card F : ℚ) * ∑ ω ∈ badAt j, (anchorWeight hd T ω : ℚ) := by
        rw [← Finset.mul_sum, ← mul_add]
        exact mul_le_mul_of_nonneg_left hsum_all (Nat.cast_nonneg _)
      have h2 : ∑ j : Fin (d - 2), (Fintype.card F : ℚ) * ∑ ω ∈ badAt j, (anchorWeight hd T ω : ℚ) ≤
          ∑ _j : Fin (d - 2), 2 * (Z.card : ℚ) :=
        Finset.sum_le_sum fun j _ => bad_anchor_weight_le_step hd hq_2D T hark (succStepOf hd j)
          (by dsimp only [succStepOf]; omega)
      refine h1.trans ((add_le_add (bad_anchor_weight_le_one hd T hark) h2).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcoeff : (1 : ℚ) + ((d - 2 : ℕ) : ℚ) * 2 = ((2 * d - 3 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 1 + (d - 2) * 2 = 2 * d - 3)
      nlinarith
    have hq_nat : Fintype.card F ≤ 2 * d - 3 := by
      exact_mod_cast le_of_mul_le_mul_right hmul_q hZpos
    omega
  rcases hgood_ne with ⟨ω, hω⟩
  have hω_good : ∀ s : Fin (d - 1), towerRank hd T ω s ≤ A := (Finset.mem_filter.mp hω).2
  set Pstar : MvPolynomial (TowerVar d N) F := ∏ j : Fin (d - 1), towerDet hd T ω j
  have hPstar_ne : Pstar ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => towerDet_ne_zero hd T ω j
  have hPstar_deg : Pstar.totalDegree < Fintype.card F := by
    have hdeg1 := totalDegree_prod_towerDet_le hd T ω A (d - 1) le_rfl (fun t _ _ => hω_good t)
    have hlt := sum_Ico_A_mul_muSeq_lt_delta A hd
    rw [show d - 1 + 1 = d by omega] at hdeg1
    have hPeq : Pstar = ∏ j : Fin (d - 1), towerDet hd T ω ⟨j.val, by omega⟩ := rfl
    rw [hPeq]
    omega
  obtain ⟨u, _, hu⟩ := Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card
    hPstar_ne (S := (Finset.univ : Finset F)) (by simpa only [Finset.card_univ] using hPstar_deg)
  exact ⟨ω, u, hω_good, fun s h0 => hu (by
    simp only [Pstar, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ s) h0)⟩

/-! #### Backward dual-number induction and Theorem 1.6 -/

private lemma extendTensor_dual_snd {F R : Type*} [CommRing F] [CommRing R] [Algebra F R]
    {d N : ℕ} (T : (Fin d → Fin N → F) →ₘₗ[F] F) (s : Fin d)
    (Z : Fin d → Fin N → R) (u v : Fin N → R) :
    (extendTensor (R := DualNumber R) T (fun k =>
      if k = s then fun i => mkDual (u i) (v i)
      else fun i => TrivSqZeroExt.inl (Z k i))).snd =
    extendTensor (R := R) T (Function.update Z s v) := by
  simp only [extendTensor_apply, TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  have hprod_inl : (∏ k ∈ Finset.univ.erase s,
      (if k = s then fun i => mkDual (u i) (v i)
      else fun i => TrivSqZeroExt.inl (Z k i)) (idx k)) =
      TrivSqZeroExt.inl (∏ k ∈ Finset.univ.erase s, Z k (idx k)) := by
    change _ = TrivSqZeroExt.inlHom R R (∏ k ∈ Finset.univ.erase s, Z k (idx k))
    rw [map_prod (TrivSqZeroExt.inlHom R R)]
    exact Finset.prod_congr rfl fun k hk => by
      simp only [Finset.ne_of_mem_erase hk, ↓reduceIte]; rfl
  have hprod_upd : ∏ k ∈ Finset.univ.erase s, Function.update Z s v k (idx k) =
      ∏ k ∈ Finset.univ.erase s, Z k (idx k) :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hprod_inl, hprod_upd, Function.update_self]
  simp only [↓reduceIte, DualNumber.snd_mul, TrivSqZeroExt.fst_mul, mkDual,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr]
  change algebraMap F R (T fun k => Pi.single (idx k) 1) *
      ((u (idx s) + 0) * 0 + (0 + v (idx s)) * ∏ k ∈ Finset.univ.erase s, Z k (idx k)) +
      0 * ((u (idx s) + 0) * ∏ k ∈ Finset.univ.erase s, Z k (idx k)) = _
  ring

private noncomputable def evalDual {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (u : TowerVar d N → F) (lv : ℕ) (_hlv : lv ≤ d - 2) (x : Fin d → Fin N → F) :
    MvPolynomial (TowerVar d N) F →ₐ[F] IterDual F lv :=
  MvPolynomial.aeval fun v : TowerVar d N =>
    if hle : v.1.val + 1 ≤ lv then
      liftDual F hle (mkDual
        (algebraMap F (IterDual F v.1.val) (u v))
        (algebraMap F (IterDual F v.1.val) (x ⟨v.1.val + 1, by have := v.1.isLt; omega⟩ v.2)))
    else 0

private lemma isDualMultilinear_evalDual {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (u : TowerVar d N → F) (lv : ℕ) (hlv : lv ≤ d - 2) (p : MvPolynomial (TowerVar d N) F) :
    IsDualMultilinear lv hlv ∅ (fun x => evalDual hd u lv hlv x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [evalDual, MvPolynomial.aeval_C] using isDualMultilinear_const hlv a
  | add p q hp hq => simpa only [map_add] using isDualMultilinear_add hp hq
  | mul_X p v hp =>
    simp only [map_mul]
    refine isDualMultilinear_mul_empty_left hp ?_
    simp only [evalDual, MvPolynomial.aeval_X]
    split_ifs with hle
    · refine isDualMultilinear_liftDual hle hlv (Finset.empty_subset _)
        (isDualMultilinear_mkDual (by omega) (Finset.empty_subset _)
          (isDualMultilinear_const (by omega) (u v)) ?_)
      have hmem : (⟨v.1.val + 1, by have := v.1.isLt; omega⟩ : Fin d) ∈ freeModes d v.1.val :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp only; omega)⟩
      exact isDualMultilinear_coord (lv := v.1.val) (by omega) hmem v.2
    · exact isDualMultilinear_zero hlv (Finset.empty_subset _)

private lemma map_evalDual_of_vars {F R : Type*} [Field F] [CommRing R] {d N : ℕ} (hd : 3 ≤ d)
    (u : TowerVar d N → F) {lv : ℕ} (hlv : lv ≤ d - 2) (x : Fin d → Fin N → F)
    {p : MvPolynomial (TowerVar d N) F} (hvars : p.vars ⊆ varLt d N (lv + 1))
    (φ : IterDual F lv →+* R) (g : F →+* R)
    (hcomp : φ.comp (algebraMap F (IterDual F lv)) = g) (val : TowerVar d N → R)
    (hval : ∀ (v : TowerVar d N) (hle : v.1.val + 1 ≤ lv),
      φ (liftDual F hle (mkDual (algebraMap F (IterDual F v.1.val) (u v))
        (algebraMap F (IterDual F v.1.val)
          (x ⟨v.1.val + 1, by have := v.1.isLt; omega⟩ v.2)))) = val v) :
    φ (evalDual hd u lv hlv x p) = MvPolynomial.eval₂ g val p := by
  simp only [evalDual, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom]
  rw [MvPolynomial.hom_eval₂, hcomp]
  change (MvPolynomial.eval₂Hom g _) p = (MvPolynomial.eval₂Hom g val) p
  refine MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl
  have hlt := (Finset.mem_filter.mp (hvars hv)).2
  have hle : v.1.val + 1 ≤ lv := by omega
  simp only [hle, ↓reduceDIte]
  exact hval v hle

private lemma evalDual_lift_succ {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (u : TowerVar d N → F) {lv : ℕ} (hlv : lv + 1 ≤ d - 2) (x : Fin d → Fin N → F)
    {p : MvPolynomial (TowerVar d N) F} (hvars : p.vars ⊆ varLt d N (lv + 1)) :
    evalDual hd u (lv + 1) hlv x p = TrivSqZeroExt.inl (evalDual hd u lv (by omega) x p) := by
  symm
  change TrivSqZeroExt.inlHom (IterDual F lv) (IterDual F lv) (evalDual hd u lv (by omega) x p) = _
  rw [map_evalDual_of_vars hd u (by omega) x hvars
    (TrivSqZeroExt.inlHom (IterDual F lv) (IterDual F lv))
    (algebraMap F (IterDual F (lv + 1))) (RingHom.ext fun _ => rfl)
    (fun v => if hle : v.1.val + 1 ≤ lv + 1 then
      liftDual F hle (mkDual (algebraMap F (IterDual F v.1.val) (u v))
        (algebraMap F (IterDual F v.1.val)
          (x ⟨v.1.val + 1, by have := v.1.isLt; omega⟩ v.2))) else 0)]
  · rfl
  · intro v hle
    simp only [show v.1.val + 1 ≤ lv + 1 by omega, ↓reduceDIte]
    exact (liftDual_succ hle _).symm

private lemma evalDual_lift {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (u : TowerVar d N → F) {lv₁ lv₂ : ℕ} (h : lv₁ ≤ lv₂) (hlv₂ : lv₂ ≤ d - 2)
    (x : Fin d → Fin N → F) {p : MvPolynomial (TowerVar d N) F}
    (hvars : p.vars ⊆ varLt d N (lv₁ + 1)) :
    evalDual hd u lv₂ hlv₂ x p = liftDual F h (evalDual hd u lv₁ (by omega) x p) := by
  induction lv₂ with
  | zero => obtain rfl : lv₁ = 0 := Nat.eq_zero_of_le_zero h; rw [liftDual_refl]
  | succ lv₂ ih =>
    by_cases hlt : lv₁ ≤ lv₂
    · rw [liftDual_succ hlt, ← ih hlt (by omega)]
      exact evalDual_lift_succ hd u hlv₂ x (hvars.trans fun v hv => by
        simp only [varLt, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; omega)
    · obtain rfl : lv₁ = lv₂ + 1 := by omega
      rw [liftDual_refl]

private lemma constCoeff_evalDual {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (u : TowerVar d N → F) (lv : ℕ) (hlv : lv ≤ d - 2) (x : Fin d → Fin N → F)
    {p : MvPolynomial (TowerVar d N) F} (hvars : p.vars ⊆ varLt d N (lv + 1)) :
    constCoeff F lv (evalDual hd u lv hlv x p) = MvPolynomial.eval u p := by
  change (constCoeff F lv).toRingHom (evalDual hd u lv hlv x p) =
    MvPolynomial.eval₂ (RingHom.id F) u p
  refine map_evalDual_of_vars hd u hlv x hvars (constCoeff F lv).toRingHom (RingHom.id F)
    (RingHom.ext fun c => (constCoeff F lv).commutes c) u fun v hle => ?_
  change constCoeff F lv (liftDual F hle _) = u v
  rw [constCoeff_liftDual]
  change constCoeff F v.1.val (TrivSqZeroExt.fst (mkDual _ _)) = u v
  simp only [mkDual, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  exact (constCoeff F v.1.val).commutes (u v)

private noncomputable def pDual {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) (x : Fin d → Fin N → F) : IterDual F lv :=
  evalDual hd u lv hlv x (towerDet hd T ω ⟨lv, by omega⟩)

private lemma constCoeff_pDual_eq {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) (x : Fin d → Fin N → F) :
    constCoeff F lv (pDual hd T ω u lv hlv x) =
      MvPolynomial.eval u (towerDet hd T ω ⟨lv, by omega⟩) :=
  constCoeff_evalDual hd u lv hlv x
    (vars_det_submatrix_subset (towerMat_and_Y_vars_subset hd T ω ⟨lv, by omega⟩).1 _ _)

private lemma pDual_mul_dualInv {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) (hu : MvPolynomial.eval u (towerDet hd T ω ⟨lv, by omega⟩) ≠ 0)
    (x : Fin d → Fin N → F) :
    pDual hd T ω u lv hlv x * dualInv F lv (pDual hd T ω u lv hlv x) = 1 :=
  mul_dualInv_of_constCoeff_ne_zero (by rwa [constCoeff_pDual_eq])

private noncomputable def betaCoeff {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) (α : Fin (towerRank hd T ω ⟨lv, by omega⟩))
    (x : Fin d → Fin N → F) (v : Fin N → F) : IterDual F lv :=
  let s : Fin (d - 1) := ⟨lv, by omega⟩
  dualInv F lv (pDual hd T ω u lv hlv x) *
    ∑ β : Fin (towerRank hd T ω s), ∑ ν : Fin N,
      evalDual hd u lv hlv x
        (((towerMat hd T ω s).submatrix (towerI hd T ω s) (towerJ hd T ω s)).adjugate α β) *
      evalDual hd u lv hlv x (towerMat hd T ω s (towerI hd T ω s β) ν) *
      algebraMap F (IterDual F lv) (v ν)

private lemma isDualMultilinear_betaCoeff_const {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) (α : Fin (towerRank hd T ω ⟨lv, by omega⟩)) (v : Fin N → F) :
    IsDualMultilinear lv hlv ∅ (fun x => betaCoeff hd T ω u lv hlv α x v) :=
  isDualMultilinear_mul_empty_left
    (isDualMultilinear_dualInv (isDualMultilinear_evalDual hd u lv hlv _))
    (isDualMultilinear_sum (Finset.empty_subset _) _ _ fun _ _ =>
      isDualMultilinear_sum (Finset.empty_subset _) _ _ fun ν _ =>
        isDualMultilinear_mul_empty_right
          (isDualMultilinear_mul_empty_left
            (isDualMultilinear_evalDual hd u lv hlv _)
            (isDualMultilinear_evalDual hd u lv hlv _))
          (isDualMultilinear_const hlv (v ν)))

private lemma isDualMultilinear_betaCoeff_x {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) (α : Fin (towerRank hd T ω ⟨lv, by omega⟩)) :
    IsDualMultilinear lv hlv {⟨lv + 1, by omega⟩}
      (fun x => betaCoeff hd T ω u lv hlv α x (x ⟨lv + 1, by omega⟩)) := by
  have hs_free : (⟨lv + 1, by omega⟩ : Fin d) ∈ freeModes d lv :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp only; omega)⟩
  exact isDualMultilinear_mul_empty_left
    (isDualMultilinear_dualInv (isDualMultilinear_evalDual hd u lv hlv _))
    (isDualMultilinear_sum (Finset.singleton_subset_iff.mpr hs_free) _ _ fun _ _ =>
      isDualMultilinear_sum (Finset.singleton_subset_iff.mpr hs_free) _ _ fun ν _ =>
        isDualMultilinear_mul_empty_left
          (isDualMultilinear_mul_empty_left
            (isDualMultilinear_evalDual hd u lv hlv _)
            (isDualMultilinear_evalDual hd u lv hlv _))
          (isDualMultilinear_coord (lv := lv) hlv hs_free ν))

private noncomputable def piDual {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) (x : Fin d → Fin N → F) (v : Fin N → F) :
    Fin N → IterDual F lv := fun ν =>
  algebraMap F (IterDual F lv) (v ν) -
    ∑ α : Fin (towerRank hd T ω ⟨lv, by omega⟩),
      betaCoeff hd T ω u lv hlv α x v *
        (Pi.single (towerJ hd T ω ⟨lv, by omega⟩ α) (1 : IterDual F lv) : Fin N → IterDual F lv) ν

private noncomputable def scriptY {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (t : Fin (d - 2)) (x : Fin d → Fin N → F) : Fin N → IterDual F (t.val + 1) := fun ν =>
  mkDual (piDual hd T ω u t.val (by omega) x (fun i => u (t, i)) ν)
    (piDual hd T ω u t.val (by omega) x (x ⟨t.val + 1, by have := t.isLt; omega⟩) ν)

private lemma isDualMultilinear_scriptY {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (t : Fin (d - 2)) (ν : Fin N) :
    IsDualMultilinear (t.val + 1) (by omega) ∅ (fun x => scriptY hd T ω u t x ν) := by
  have htlt := t.isLt
  have hsingle : ∀ α : Fin (towerRank hd T ω (stepOf hd t)),
      IsDualMultilinear t.val (by omega) ∅
        (fun _ : Fin d → Fin N → F =>
          (Pi.single (towerJ hd T ω (stepOf hd t) α) (1 : IterDual F t.val) :
            Fin N → IterDual F t.val) ν) := fun α => by
    simp only [Pi.single_apply]; split_ifs
    · simpa only [map_one] using isDualMultilinear_const (lv := t.val) (by omega) (1 : F)
    · exact isDualMultilinear_zero (lv := t.val) (by omega) (Finset.empty_subset _)
  refine isDualMultilinear_mkDual (by omega) (Finset.empty_subset _)
    (isDualMultilinear_sub (isDualMultilinear_const (by omega) _)
      (isDualMultilinear_sum (Finset.empty_subset _) _ _ fun α _ =>
        isDualMultilinear_mul_empty_right
          (isDualMultilinear_betaCoeff_const hd T ω u t.val (by omega) α _) (hsingle α))) ?_
  have hs_free : (⟨t.val + 1, by omega⟩ : Fin d) ∈ freeModes d t.val :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp only; omega)⟩
  exact isDualMultilinear_sub (isDualMultilinear_coord (lv := t.val) (by omega) hs_free ν)
    (isDualMultilinear_sum (Finset.singleton_subset_iff.mpr hs_free) _ _ fun α _ =>
      isDualMultilinear_mul_empty_right (isDualMultilinear_betaCoeff_x hd T ω u t.val (by omega) α)
        (hsingle α))

private lemma evalDual_towerY_eq {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (t : Fin (d - 2)) (hu : MvPolynomial.eval u (towerDet hd T ω (stepOf hd t)) ≠ 0)
    (x : Fin d → Fin N → F) (ν : Fin N) :
    evalDual hd u (t.val + 1) (by omega) x (towerY hd T ω t ν) =
      TrivSqZeroExt.inl (pDual hd T ω u t.val (by omega) x) * scriptY hd T ω u t x ν := by
  set s := stepOf hd t
  set ev := evalDual hd u t.val (by omega) x
  set ev1 := evalDual hd u (t.val + 1) (by omega) x
  set p := pDual hd T ω u t.val (by omega) x
  set M := towerMat hd T ω s
  set I := towerI hd T ω s
  set J := towerJ hd T ω s
  set B := M.submatrix I J
  rw [congrFun (towerY_eq_adjProj hd T ω t) ν]
  have hvarsM := (towerMat_and_Y_vars_subset hd T ω s).1
  have hdet_ev : ev1 (towerDet hd T ω s) = TrivSqZeroExt.inl p :=
    evalDual_lift_succ hd u (by omega) x (vars_det_submatrix_subset hvarsM I J)
  have hM_ev : ∀ i j, ev1 (M i j) = TrivSqZeroExt.inl (ev (M i j)) := fun i j =>
    evalDual_lift_succ hd u (by omega) x (hvarsM i j)
  have hAdj_ev : ∀ α β, ev1 (B.adjugate α β) = TrivSqZeroExt.inl (ev (B.adjugate α β)) := fun α β =>
    evalDual_lift_succ hd u (by omega) x (vars_adjugate_submatrix_subset hvarsM I J α β)
  have hevX : ∀ i : Fin N, ev1 (MvPolynomial.X (t, i)) =
      mkDual (algebraMap F (IterDual F t.val) (u (t, i)))
        (algebraMap F (IterDual F t.val) (x ⟨t.val + 1, by have := t.isLt; omega⟩ i)) := fun i => by
    simp only [ev1, evalDual, MvPolynomial.aeval_X, le_rfl, ↓reduceDIte]
    exact liftDual_refl _
  have hSingle_ev : ∀ α,
      ev1 ((Pi.single (J α) (1 : MvPolynomial (TowerVar d N) F) :
        Fin N → MvPolynomial (TowerVar d N) F) ν) =
      TrivSqZeroExt.inl ((Pi.single (J α) (1 : IterDual F t.val) :
        Fin N → IterDual F t.val) ν) := fun α => by
    simp only [Pi.single_apply]
    split_ifs <;> simp only [map_one, map_zero, TrivSqZeroExt.inl_one, TrivSqZeroExt.inl_zero]
  have hp_beta : ∀ (v : Fin N → F) α, p * betaCoeff hd T ω u t.val (by omega) α x v =
      ∑ β, ∑ i, ev (B.adjugate α β) * ev (M (I β) i) * algebraMap F (IterDual F t.val) (v i) :=
    fun v α => by
      dsimp only [betaCoeff]
      rw [← mul_assoc, pDual_mul_dualInv hd T ω u t.val (by omega) hu x, one_mul]
  have hterm : ∀ α,
      ev1 ((∑ β, B.adjugate α β * M.mulVec (fun j => MvPolynomial.X (t, j)) (I β)) *
        (Pi.single (J α) (1 : MvPolynomial (TowerVar d N) F) :
          Fin N → MvPolynomial (TowerVar d N) F) ν) =
      mkDual (p * betaCoeff hd T ω u t.val (by omega) α x (fun i => u (t, i)))
        (p * betaCoeff hd T ω u t.val (by omega) α x (x ⟨t.val + 1, by have := t.isLt; omega⟩)) *
      TrivSqZeroExt.inl ((Pi.single (J α) (1 : IterDual F t.val) :
        Fin N → IterDual F t.val) ν) := fun α => by
    rw [map_mul, hSingle_ev α]
    congr 1
    simp only [map_sum, map_mul, Matrix.mulVec, dotProduct, hAdj_ev, hM_ev, hevX]
    apply TrivSqZeroExt.ext <;>
    · simp only [mkDual, DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sum,
        TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inr, zero_mul, add_zero, zero_add]
      rw [hp_beta]
      exact Finset.sum_congr rfl fun β _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply]
  rw [map_sub, map_mul, map_sum]
  change ev1 (towerDet hd T ω s) * ev1 (MvPolynomial.X (t, ν)) - ∑ α, _ = _
  rw [hdet_ev, hevX ν, Finset.sum_congr rfl fun α _ => hterm α]
  apply TrivSqZeroExt.ext <;>
    simp only [scriptY, piDual, mkDual, J, s, stepOf, DualNumber.snd_mul, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, zero_mul, mul_zero, add_zero, zero_add,
      mul_sub, Finset.mul_sum, Finset.sum_const_zero, sub_self, mul_assoc]

private def activeSet (d lv : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun m : Fin d => m.val = 0 ∨ lv + 1 ≤ m.val

private noncomputable def psiArgs {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) (x : Fin d → Fin N → F) : Fin d → Fin N → IterDual F lv := fun m =>
  if h0 : m.val = 0 then fun i => algebraMap F (IterDual F lv) (x m i)
  else if hlt : m.val ≤ lv then
    fun i => liftDual F (by omega : m.val - 1 + 1 ≤ lv)
      (scriptY hd T ω u ⟨m.val - 1, by omega⟩ x i)
  else fun i => algebraMap F (IterDual F lv) (x m i)

private noncomputable def psiFn {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) (x : Fin d → Fin N → F) : IterDual F lv :=
  extendTensor T (psiArgs hd T ω u lv hlv x)

private lemma isDualMultilinear_prod {F ι : Type*} [Field F] {d N : ℕ}
    {lv : ℕ} {hlv : lv ≤ d - 2} (U : Finset ι) (S : ι → Finset (Fin d))
    (Φ : ι → (Fin d → Fin N → F) → IterDual F lv)
    (hdisj : (U : Set ι).PairwiseDisjoint S)
    (hΦ : ∀ i ∈ U, IsDualMultilinear lv hlv (S i) (Φ i)) :
    IsDualMultilinear lv hlv (U.biUnion S) (fun x => ∏ i ∈ U, Φ i x) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    simpa only [Finset.biUnion_empty, Finset.prod_empty, map_one] using
      isDualMultilinear_const hlv (1 : F)
  | @insert a s ha ih =>
    simp_rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have hdisj_a : Disjoint (S a) (s.biUnion S) :=
      Finset.disjoint_left.mpr fun m hma hms => by
        obtain ⟨b, hb, hmb⟩ := Finset.mem_biUnion.mp hms
        exact Finset.disjoint_left.mp
          (hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb)))
          hma hmb
    exact isDualMultilinear_mul hdisj_a (hΦ a (Finset.mem_insert_self a s))
      (ih (hdisj.subset (Finset.subset_insert a s)) fun b hb =>
        hΦ b (Finset.mem_insert_of_mem hb))

private lemma isDualMultilinear_psiSlice {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) (c : Fin N → IterDual F lv)
    (hc : ∀ i, IsDualMultilinear lv hlv ∅ (fun _ : Fin d → Fin N → F => c i)) :
    IsDualMultilinear lv hlv (activeSet d lv \ {⟨lv + 1, by omega⟩})
      (fun x => extendTensor T
        (Function.update (psiArgs hd T ω u lv hlv x) ⟨lv + 1, by omega⟩ c)) := by
  classical
  set mCur : Fin d := ⟨lv + 1, by omega⟩
  set Sact : Finset (Fin d) := activeSet d lv \ {mCur}
  have hSact_free : Sact ⊆ freeModes d lv := fun m hm => by
    have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  simp only [extendTensor_apply]
  refine isDualMultilinear_sum hSact_free Finset.univ _ fun idx _ =>
    isDualMultilinear_mul_empty_left (isDualMultilinear_const hlv _) ?_
  let f (m : Fin d) (x : Fin d → Fin N → F) : IterDual F lv :=
    Function.update (psiArgs hd T ω u lv hlv x) mCur c m (idx m)
  have hprod_empty : IsDualMultilinear lv hlv ∅
      (fun x => ∏ m ∈ Finset.univ \ Sact, f m x) := by
    have hemp : (Finset.univ \ Sact).biUnion (fun _ => (∅ : Finset (Fin d))) = ∅ := by
      ext m
      simp only [Finset.mem_biUnion, Finset.notMem_empty, and_false, exists_false]
    simpa only [hemp] using
      isDualMultilinear_prod (Finset.univ \ Sact) (fun _ => ∅) f
        (fun _ _ _ _ _ => Finset.disjoint_empty_left ∅) fun m hm => by
          by_cases hmc : m = mCur
          · subst hmc
            simp only [f, Function.update_self]
            exact hc (idx mCur)
          · have hm_not : m ∉ activeSet d lv := fun h =>
              (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mpr ⟨h, Finset.notMem_singleton.mpr hmc⟩)
            have hm_le : m.val ≠ 0 ∧ m.val ≤ lv := by
              simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm_not
              omega
            simp only [f, Function.update_of_ne hmc, psiArgs, hm_le.1, hm_le.2, ↓reduceDIte]
            exact isDualMultilinear_liftDual (by omega) hlv (Finset.empty_subset _)
              (isDualMultilinear_scriptY hd T ω u ⟨m.val - 1, by omega⟩ (idx m))
  have hprod_act : IsDualMultilinear lv hlv Sact (fun x => ∏ m ∈ Sact, f m x) := by
    simpa only [Finset.biUnion_singleton_eq_self] using
      isDualMultilinear_prod Sact (fun m => {m}) f
        (fun _ _ _ _ hne => Finset.disjoint_singleton.mpr hne) fun a haS => by
          have hne : a ≠ mCur := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp haS).2
          have hfree : a ∈ freeModes d lv := hSact_free haS
          simp only [f, Function.update_of_ne hne, psiArgs]
          by_cases ha0 : a.val = 0
          · simp only [ha0, ↓reduceDIte]
            exact isDualMultilinear_coord hlv hfree (idx a)
          · have hnotle : ¬ (a.val ≤ lv) := by
              have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haS).1).2
              omega
            simp only [ha0, hnotle, ↓reduceDIte]
            exact isDualMultilinear_coord hlv hfree (idx a)
  change IsDualMultilinear lv hlv Sact (fun x => ∏ m : Fin d, f m x)
  have hsplit : ∀ x, ∏ m : Fin d, f m x =
      (∏ m ∈ Finset.univ \ Sact, f m x) * ∏ m ∈ Sact, f m x :=
    fun x => (Finset.prod_sdiff (Finset.subset_univ Sact)).symm
  simp_rw [hsplit]
  exact isDualMultilinear_mul_empty_left hprod_empty hprod_act

private lemma evalDual_towerMat_last_eq {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (hu : ∀ s : Fin (d - 1), MvPolynomial.eval u (towerDet hd T ω s) ≠ 0)
    (x : Fin d → Fin N → F) (i₀ j₀ : Fin N) :
    let sLast : Fin (d - 1) := ⟨d - 2, by omega⟩
    let Λ : IterDual F (d - 2) :=
      ∏ t : Fin (d - 2), liftDual F (by omega : t.val ≤ d - 2) (pDual hd T ω u t.val (by omega) x)
    evalDual hd u (d - 2) le_rfl x (towerMat hd T ω sLast i₀ j₀) =
      Λ * extendTensor T (Function.update
        (Function.update (psiArgs hd T ω u (d - 2) le_rfl x) ⟨0, by omega⟩ (Pi.single i₀ 1))
        ⟨d - 1, by omega⟩ (Pi.single j₀ 1)) := by
  intro sLast Λ
  set mZero : Fin d := ⟨0, by omega⟩
  set mLast : Fin d := ⟨d - 1, by omega⟩
  have hne0L : mZero ≠ mLast := fun h => by
    have := congrArg Fin.val h
    dsimp only [mZero, mLast] at this
    omega
  simp only [towerMat, towerSliceMat]
  rw [extendTensor_map]
  simp only [extendTensor_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [← mul_assoc, mul_comm Λ, mul_assoc]
  congr 1
  have hmode : ∀ m : Fin d,
      evalDual hd u (d - 2) le_rfl x (towerSliceArgs hd ω (towerY hd T ω) sLast i₀ j₀ m (idx m)) =
        (if hm : 1 ≤ m.val ∧ m.val < d - 1 then
          liftDual F (by omega : m.val - 1 ≤ d - 2) (pDual hd T ω u (m.val - 1) (by omega) x)
        else 1) *
        Function.update (Function.update (psiArgs hd T ω u (d - 2) le_rfl x) mZero (Pi.single i₀ 1))
          mLast (Pi.single j₀ 1) m (idx m) := fun m => by
    by_cases hm0 : m = mZero
    · subst hm0
      simp only [towerSliceArgs, mZero, show ¬ (1 ≤ 0 ∧ 0 < d - 1) by omega,
        ↓reduceDIte, one_mul, Function.update_of_ne hne0L, Function.update_self, Pi.single_apply]
      split_ifs <;> simp only [map_one, map_zero]
    · by_cases hmd : m = mLast
      · subst hmd
        dsimp only [towerSliceArgs]
        rw [Function.update_self]
        simp only [show ¬ (1 ≤ mLast.val ∧ mLast.val < d - 1) by dsimp only [mLast]; omega,
          show mLast.val ≠ 0 by dsimp only [mLast]; omega, ↓reduceDIte, one_mul]
        simp only [show mLast.val = sLast.val + 1 by dsimp only [mLast, sLast]; omega,
          ↓reduceDIte, Pi.single_apply]
        split_ifs <;> simp only [map_one, map_zero]
      · have hcond : 1 ≤ m.val ∧ m.val < d - 1 := by
          have := m.isLt
          have : m.val ≠ 0 := fun h => hm0 (Fin.ext h)
          have : m.val ≠ d - 1 := fun h => hmd (Fin.ext h)
          omega
        simp only [towerSliceArgs, sLast, show m.val ≠ 0 by omega, show m.val ≠ d - 2 + 1 by omega,
          show m.val < d - 2 + 1 by omega, hcond, and_self, ↓reduceDIte,
          Function.update_of_ne hmd, Function.update_of_ne hm0, psiArgs,
          show m.val ≤ d - 2 by omega]
        set t : Fin (d - 2) := ⟨m.val - 1, by omega⟩
        have hvarsY := (towerMat_and_Y_vars_subset hd T ω (stepOf hd t)).2 t.isLt (idx m)
        rw [evalDual_lift hd u (lv₁ := t.val + 1) (by omega) le_rfl x hvarsY,
          evalDual_towerY_eq hd T ω u t (hu (stepOf hd t)) x (idx m), map_mul]
        congr 1
        have h1 := liftDual_succ (F := F) (le_refl t.val) (pDual hd T ω u t.val (by omega) x)
        rw [liftDual_refl] at h1
        rw [← h1, liftDual_trans]
  simp_rw [hmode, Finset.prod_mul_distrib]
  congr 1
  rw [show (∏ m : Fin d, if hm : 1 ≤ m.val ∧ m.val < d - 1 then
      liftDual F (by omega : m.val - 1 ≤ d - 2) (pDual hd T ω u (m.val - 1) (by omega) x) else 1) =
      ∏ m ∈ Finset.univ.filter (fun m : Fin d => 1 ≤ m.val ∧ m.val < d - 1),
        liftDual F (by omega : m.val - 1 ≤ d - 2) (pDual hd T ω u (m.val - 1) (by omega) x) by
    rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun _ _ => by split_ifs <;> rfl]
  symm
  refine Finset.prod_nbij' (fun t : Fin (d - 2) => (⟨t.val + 1, by omega⟩ : Fin d))
    (fun m : Fin d => (⟨min (m.val - 1) (d - 3), by omega⟩ : Fin (d - 2)))
    (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun t _ => Fin.ext (by dsimp only; omega))
    (fun m hm => Fin.ext (by have := (Finset.mem_filter.mp hm).2; dsimp only; omega))
    (fun t _ => rfl)

private lemma extendTensor_expand_mode {F R : Type*} [CommRing F] [CommRing R] [Algebra F R]
    {d N : ℕ} (T : (Fin d → Fin N → F) →ₘₗ[F] F) (Z : Fin d → Fin N → R) (m : Fin d)
    (v : Fin N → F) (hZm : Z m = fun i => algebraMap F R (v i)) :
    extendTensor T Z =
      ∑ i : Fin N, algebraMap F R (v i) * extendTensor T (Function.update Z m (Pi.single i 1)) := by
  have hZ : Z = Function.update Z m
      (∑ i : Fin N, algebraMap F R (v i) • (Pi.single i (1 : R) : Fin N → R)) := by
    rw [← pi_eq_sum_univ' (fun i => algebraMap F R (v i)), ← hZm, Function.update_eq_self]
  conv_lhs => rw [hZ, (extendTensor T).map_update_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [(extendTensor T).map_update_smul, RingHom.id_apply, smul_eq_mul]

private lemma psiFn_base_eq_sum {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (hu : ∀ s : Fin (d - 1), MvPolynomial.eval u (towerDet hd T ω s) ≠ 0)
    (x : Fin d → Fin N → F) :
    let sLast : Fin (d - 1) := ⟨d - 2, by omega⟩
    let mLast : Fin d := ⟨d - 1, by omega⟩
    psiFn hd T ω u (d - 2) le_rfl x =
      ∑ α : Fin (towerRank hd T ω sLast),
        extendTensor T (Function.update (psiArgs hd T ω u (d - 2) le_rfl x)
          mLast (Pi.single (towerJ hd T ω sLast α) 1)) *
        betaCoeff hd T ω u (d - 2) le_rfl α x (x mLast) := by
  intro sLast mLast
  set mZero : Fin d := ⟨0, by omega⟩
  have hne0L : mZero ≠ mLast := fun h => by
    have := congrArg Fin.val h
    dsimp only [mZero, mLast] at this
    omega
  set ev := evalDual hd u (d - 2) le_rfl x
  set Λ : IterDual F (d - 2) :=
    ∏ t : Fin (d - 2), liftDual F (by omega : t.val ≤ d - 2) (pDual hd T ω u t.val (by omega) x)
  set pL := pDual hd T ω u (d - 2) le_rfl x
  set M_ev : Fin N → Fin N → IterDual F (d - 2) := fun i j => ev (towerMat hd T ω sLast i j)
  set adj_ev : Fin (towerRank hd T ω sLast) → Fin (towerRank hd T ω sLast) →
      IterDual F (d - 2) := fun α β =>
    ev (((towerMat hd T ω sLast).submatrix (towerI hd T ω sLast)
      (towerJ hd T ω sLast)).adjugate α β)
  have hΛ_inv : Λ * dualInv F (d - 2) Λ = 1 :=
    mul_dualInv_of_constCoeff_ne_zero (by
      simp only [Λ, map_prod, constCoeff_liftDual, constCoeff_pDual_eq]
      exact Finset.prod_ne_zero_iff.mpr fun t _ => hu (stepOf hd t))
  have hpinv := pDual_mul_dualInv hd T ω u (d - 2) le_rfl (hu sLast) x
  have hM_fac := evalDual_towerMat_last_eq hd T ω u hu x
  have hschur : ∀ i₀ j₀, pL * M_ev i₀ j₀ =
      ∑ α, ∑ β, M_ev i₀ (towerJ hd T ω sLast α) * adj_ev α β *
        M_ev (towerI hd T ω sLast β) j₀ := fun i₀ j₀ => by
    have h := congrArg ev
      (adjugate_schur_identity (towerMat hd T ω sLast) (towerDet_ne_zero hd T ω sLast) i₀ j₀)
    simp only [map_mul, map_sum] at h
    exact h
  have hpsi0 := extendTensor_expand_mode T (psiArgs hd T ω u (d - 2) le_rfl x) mZero (x mZero)
    (by simp only [psiArgs, mZero, ↓reduceDIte])
  have hpsi1 : ∀ i₀,
      extendTensor T (Function.update (psiArgs hd T ω u (d - 2) le_rfl x) mZero (Pi.single i₀ 1)) =
      ∑ j₀ : Fin N, algebraMap F (IterDual F (d - 2)) (x mLast j₀) *
        extendTensor T (Function.update (Function.update (psiArgs hd T ω u (d - 2) le_rfl x)
          mZero (Pi.single i₀ 1)) mLast (Pi.single j₀ 1)) := fun i₀ =>
    extendTensor_expand_mode T _ mLast (x mLast) (by
      rw [Function.update_of_ne hne0L.symm]
      simp only [psiArgs, mLast, show d - 1 ≠ 0 by omega,
        show ¬ (d - 1 ≤ d - 2) by omega, ↓reduceDIte])
  have hA_exp : ∀ α, Λ * extendTensor T (Function.update (psiArgs hd T ω u (d - 2) le_rfl x)
        mLast (Pi.single (towerJ hd T ω sLast α) 1)) =
      ∑ i₀, algebraMap F (IterDual F (d - 2)) (x mZero i₀) *
        M_ev i₀ (towerJ hd T ω sLast α) := fun α => by
    rw [extendTensor_expand_mode T _ mZero (x mZero) (by
      rw [Function.update_of_ne hne0L]
      simp only [psiArgs, mZero, ↓reduceDIte]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    dsimp only [M_ev]
    rw [hM_fac i₀ (towerJ hd T ω sLast α), Function.update_comm hne0L]
    ring
  have hp_beta : ∀ α, pL * betaCoeff hd T ω u (d - 2) le_rfl α x (x mLast) =
      ∑ β, ∑ j₀, adj_ev α β * M_ev (towerI hd T ω sLast β) j₀ *
        algebraMap F (IterDual F (d - 2)) (x mLast j₀) := fun α => by
    dsimp only [betaCoeff]
    rw [← mul_assoc, hpinv, one_mul]
  have hL : Λ * pL * psiFn hd T ω u (d - 2) le_rfl x =
      ∑ i₀, ∑ j₀, ∑ α, ∑ β, algebraMap F (IterDual F (d - 2)) (x mZero i₀) *
        M_ev i₀ (towerJ hd T ω sLast α) * adj_ev α β * M_ev (towerI hd T ω sLast β) j₀ *
        algebraMap F (IterDual F (d - 2)) (x mLast j₀) := by
    calc Λ * pL * psiFn hd T ω u (d - 2) le_rfl x
        = ∑ i₀, ∑ j₀, algebraMap F (IterDual F (d - 2)) (x mZero i₀) * (pL * M_ev i₀ j₀) *
            algebraMap F (IterDual F (d - 2)) (x mLast j₀) := by
          dsimp only [psiFn]
          rw [hpsi0]
          simp_rw [hpsi1, show ∀ i₀ j₀, M_ev i₀ j₀ = _ from hM_fac]
          sum_ring
      _ = _ := by
          simp_rw [hschur]
          sum_ring
  have hR : Λ * pL * ∑ α, extendTensor T (Function.update (psiArgs hd T ω u (d - 2) le_rfl x)
        mLast (Pi.single (towerJ hd T ω sLast α) 1)) *
        betaCoeff hd T ω u (d - 2) le_rfl α x (x mLast) =
      ∑ i₀, ∑ j₀, ∑ α, ∑ β, algebraMap F (IterDual F (d - 2)) (x mZero i₀) *
        M_ev i₀ (towerJ hd T ω sLast α) * adj_ev α β * M_ev (towerI hd T ω sLast β) j₀ *
        algebraMap F (IterDual F (d - 2)) (x mLast j₀) := by
    calc _ = ∑ α, (Λ * extendTensor T (Function.update (psiArgs hd T ω u (d - 2) le_rfl x)
            mLast (Pi.single (towerJ hd T ω sLast α) 1))) *
            (pL * betaCoeff hd T ω u (d - 2) le_rfl α x (x mLast)) := by sum_ring
      _ = _ := by
          simp_rw [hA_exp, hp_beta]
          sum_ring
  have hunit : (dualInv F (d - 2) Λ * dualInv F (d - 2) pL) * (Λ * pL) = 1 := by
    calc _ = (Λ * dualInv F (d - 2) Λ) * (pL * dualInv F (d - 2) pL) := by ring
      _ = 1 := by rw [hΛ_inv, hpinv, one_mul]
  calc psiFn hd T ω u (d - 2) le_rfl x
      = (dualInv F (d - 2) Λ * dualInv F (d - 2) pL) *
          (Λ * pL * psiFn hd T ω u (d - 2) le_rfl x) := by
        rw [← mul_assoc, hunit, one_mul]
    _ = _ := by rw [hL.trans hR.symm, ← mul_assoc, hunit, one_mul]

private lemma hasDualPrk_psiSlice_tail {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (lv : ℕ) (hlv : lv ≤ d - 2) :
    let sF : Fin (d - 1) := ⟨lv, by omega⟩
    let mCur : Fin d := ⟨lv + 1, by omega⟩
    HasDualPrk lv hlv (activeSet d lv) (towerRank hd T ω sF)
      (fun x => ∑ α : Fin (towerRank hd T ω sF),
        extendTensor T (Function.update (psiArgs hd T ω u lv hlv x) mCur
          (Pi.single (towerJ hd T ω sF α) 1)) * betaCoeff hd T ω u lv hlv α x (x mCur)) := by
  intro sF mCur
  have hsdiff_eq : activeSet d lv \ (activeSet d lv \ {mCur}) = {mCur} := by
    ext m
    simp only [activeSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, mCur]
    constructor
    · rintro ⟨hm, hnot⟩
      by_contra hne
      exact hnot ⟨hm, hne⟩
    · rintro rfl
      exact ⟨Or.inr le_rfl, fun h => h.2 rfl⟩
  refine ⟨towerRank hd T ω sF, le_rfl, fun _ => activeSet d lv \ {mCur},
    fun α x => extendTensor T (Function.update (psiArgs hd T ω u lv hlv x) mCur
      (Pi.single (towerJ hd T ω sF α) 1)),
    fun α x => betaCoeff hd T ω u lv hlv α x (x mCur),
    fun α => ⟨Finset.sdiff_subset,
      ⟨⟨0, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩,
        fun h => by
          have := congrArg Fin.val (Finset.mem_singleton.mp h)
          dsimp only [mCur] at this
          omega⟩⟩,
      hsdiff_eq.symm ▸ ⟨mCur, Finset.mem_singleton_self _⟩,
      isDualMultilinear_psiSlice hd T ω u lv hlv _ fun i => by
        simp only [Pi.single_apply]
        split_ifs
        · simpa only [map_one] using isDualMultilinear_const (lv := lv) hlv (1 : F)
        · exact isDualMultilinear_zero hlv (Finset.empty_subset _),
      hsdiff_eq.symm ▸ isDualMultilinear_betaCoeff_x hd T ω u lv hlv α⟩,
    fun _ => rfl⟩

private lemma hasDualPrk_psiFn_base {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (hu : ∀ s : Fin (d - 1), MvPolynomial.eval u (towerDet hd T ω s) ≠ 0) :
    HasDualPrk (d - 2) le_rfl (activeSet d (d - 2)) (towerRank hd T ω ⟨d - 2, by omega⟩)
      (psiFn hd T ω u (d - 2) le_rfl) := by
  have hmLast_eq : (⟨d - 2 + 1, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have htail := hasDualPrk_psiSlice_tail hd T ω u (d - 2) le_rfl
  dsimp only at htail
  rw [hmLast_eq] at htail
  have hfn : (fun x => ∑ α : Fin (towerRank hd T ω ⟨d - 2, by omega⟩),
      extendTensor T (Function.update (psiArgs hd T ω u (d - 2) le_rfl x)
        ⟨d - 1, by omega⟩ (Pi.single (towerJ hd T ω ⟨d - 2, by omega⟩ α) 1)) *
      betaCoeff hd T ω u (d - 2) le_rfl α x (x ⟨d - 1, by omega⟩)) =
      psiFn hd T ω u (d - 2) le_rfl := funext fun x => (psiFn_base_eq_sum hd T ω u hu x).symm
  rwa [hfn] at htail

private lemma psiFn_succ_snd {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    {lv : ℕ} (hlv : lv + 1 ≤ d - 2) (x : Fin d → Fin N → F) :
    (psiFn hd T ω u (lv + 1) hlv x).snd =
      extendTensor T (Function.update (psiArgs hd T ω u lv (by omega) x)
        ⟨lv + 1, by omega⟩ (piDual hd T ω u lv (by omega) x (x ⟨lv + 1, by omega⟩))) := by
  let u0 := piDual hd T ω u lv (by omega) x (fun j => u (⟨lv, by omega⟩, j))
  let v0 := piDual hd T ω u lv (by omega) x (x ⟨lv + 1, by omega⟩)
  have hargs_eq : psiArgs hd T ω u (lv + 1) hlv x = fun m =>
      if m = ⟨lv + 1, by omega⟩ then fun i => mkDual (u0 i) (v0 i)
      else fun i => TrivSqZeroExt.inl (psiArgs hd T ω u lv (by omega) x m i) := by
    funext m
    by_cases hm : m = ⟨lv + 1, by omega⟩
    · subst hm
      simp only [psiArgs, show lv + 1 ≠ 0 by omega, le_rfl, ↓reduceDIte, ↓reduceIte]
      funext i
      have hgen : ∀ (a b : Fin (d - 2)) (_ : a = b) (ha : a.val + 1 ≤ lv + 1)
          (hb : b.val + 1 ≤ lv + 1),
          liftDual F ha (scriptY hd T ω u a x i) = liftDual F hb (scriptY hd T ω u b x i) := by
        rintro a _ rfl _ _; rfl
      rw [hgen ⟨lv + 1 - 1, by omega⟩ ⟨lv, by omega⟩ (Fin.ext (by dsimp only; omega)) _ le_rfl,
        liftDual_refl]
      rfl
    · have hm_val : m.val ≠ lv + 1 := fun h => hm (Fin.ext h)
      simp only [hm, ↓reduceIte, psiArgs]
      by_cases hm0 : m.val = 0
      · simp only [hm0, ↓reduceDIte]; rfl
      · by_cases hlt : m.val ≤ lv
        · simp only [hm0, hlt, show m.val ≤ lv + 1 by omega, ↓reduceDIte]
          funext i; exact liftDual_succ (by omega : m.val - 1 + 1 ≤ lv) _
        · simp only [hm0, hlt, show ¬ (m.val ≤ lv + 1) by omega, ↓reduceDIte]; rfl
  change (extendTensor (R := DualNumber (IterDual F lv)) T
    (psiArgs hd T ω u (lv + 1) hlv x)).snd = _
  rw [hargs_eq]
  exact extendTensor_dual_snd T ⟨lv + 1, by omega⟩ (psiArgs hd T ω u lv (by omega) x) u0 v0

private lemma hasDualPrk_psiFn_step {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    {lv r : ℕ} (hlv : lv + 1 ≤ d - 2)
    (hnext : HasDualPrk (lv + 1) hlv (activeSet d (lv + 1)) r (psiFn hd T ω u (lv + 1) hlv)) :
    HasDualPrk lv (by omega) (activeSet d lv) (2 * r + towerRank hd T ω ⟨lv, by omega⟩)
      (psiFn hd T ω u lv (by omega)) := by
  have hE_free : activeSet d (lv + 1) ⊆ freeModes d (lv + 1) := fun m hm =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hm).2
      omega⟩
  have hsnd_prk := hasDualPrk_snd hlv hE_free hnext
  have hact_insert :
      insert (⟨lv + 1, by omega⟩ : Fin d) (activeSet d (lv + 1)) = activeSet d lv := by
    ext m
    simp only [activeSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff]
    omega
  set sF : Fin (d - 1) := ⟨lv, by omega⟩
  set mCur : Fin d := ⟨lv + 1, by omega⟩
  have hdecomp : ∀ x, psiFn hd T ω u lv (by omega) x =
      (psiFn hd T ω u (lv + 1) hlv x).snd +
      ∑ α : Fin (towerRank hd T ω sF),
        extendTensor T (Function.update (psiArgs hd T ω u lv (by omega) x) mCur
          (Pi.single (towerJ hd T ω sF α) 1)) * betaCoeff hd T ω u lv (by omega) α x (x mCur) :=
    fun x => by
    rw [psiFn_succ_snd hd T ω u hlv x]
    have hvec : psiArgs hd T ω u lv (by omega) x mCur =
        piDual hd T ω u lv (by omega) x (x mCur) +
        ∑ α : Fin (towerRank hd T ω sF),
          betaCoeff hd T ω u lv (by omega) α x (x mCur) •
            (Pi.single (towerJ hd T ω sF α) (1 : IterDual F lv) : Fin N → IterDual F lv) := by
      funext ν
      simp only [psiArgs, mCur, sF, show lv + 1 ≠ 0 by omega, show ¬ (lv + 1 ≤ lv) by omega,
        ↓reduceDIte, piDual, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        sub_add_cancel]
    dsimp only [psiFn]
    conv_lhs => rw [← Function.update_eq_self mCur (psiArgs hd T ω u lv (by omega) x), hvec]
    rw [(extendTensor T).map_update_add, (extendTensor T).map_update_sum]
    congr 1
    exact Finset.sum_congr rfl fun α _ => by
      rw [(extendTensor T).map_update_smul, RingHom.id_apply, smul_eq_mul, mul_comm]
  have hcomb := hasDualPrk_add (hact_insert ▸ hsnd_prk)
    (hasDualPrk_psiSlice_tail hd T ω u lv (by omega))
  have hfn_eq : (fun x => (psiFn hd T ω u (lv + 1) hlv x).snd + _) = psiFn hd T ω u lv (by omega) :=
    funext fun x => (hdecomp x).symm
  rwa [hfn_eq] at hcomb

private lemma hasDualPrk_psiFn_down {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)
    (hu : ∀ s : Fin (d - 1), MvPolynomial.eval u (towerDet hd T ω s) ≠ 0) :
    ∀ (k : ℕ) (hk : k ≤ d - 2),
      let lv := (d - 2) - k
      HasDualPrk lv (by omega) (activeSet d lv)
        (∑ t : {t : Fin (d - 1) // lv ≤ t.val}, 2 ^ (t.val.val - lv) * towerRank hd T ω t.val)
        (psiFn hd T ω u lv (by omega))
  | 0, _ => by
    dsimp only
    have huniv : (Finset.univ : Finset {t : Fin (d - 1) // d - 2 - 0 ≤ t.val}) =
        {⟨⟨d - 2, by omega⟩, by dsimp only; omega⟩} := by
      ext ⟨⟨t, ht⟩, hge⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, Fin.ext_iff, true_iff]
      dsimp only at hge ⊢
      omega
    rw [huniv, Finset.sum_singleton, show d - 2 - (d - 2 - 0) = 0 by omega, pow_zero, one_mul]
    exact hasDualPrk_psiFn_base hd T ω u hu
  | k + 1, hk => by
    dsimp only
    set lv := (d - 2) - (k + 1)
    have hih := hasDualPrk_psiFn_down hd T ω u hu k (by omega)
    dsimp only at hih
    have hlv_eq : (d - 2) - k = lv + 1 := by omega
    have hih' : HasDualPrk (lv + 1) (by omega) (activeSet d (lv + 1))
        (∑ t : {t : Fin (d - 1) // lv + 1 ≤ t.val},
          2 ^ (t.val.val - (lv + 1)) * towerRank hd T ω t.val)
        (psiFn hd T ω u (lv + 1) (by omega)) := by
      have hgen : ∀ (a b : ℕ) (hab : a = b) (ha : a ≤ d - 2) (hb : b ≤ d - 2),
          HasDualPrk a ha (activeSet d a)
            (∑ t : {t : Fin (d - 1) // a ≤ t.val}, 2 ^ (t.val.val - a) * towerRank hd T ω t.val)
            (psiFn hd T ω u a ha) →
          HasDualPrk b hb (activeSet d b)
            (∑ t : {t : Fin (d - 1) // b ≤ t.val}, 2 ^ (t.val.val - b) * towerRank hd T ω t.val)
            (psiFn hd T ω u b hb) := by
        intro _ _ hab _ _ h
        subst hab
        exact h
      exact hgen _ _ hlv_eq (by omega) (by omega) hih
    have hstep := hasDualPrk_psiFn_step hd T ω u (by omega) hih'
    have hsum_eq : 2 * (∑ t : {t : Fin (d - 1) // lv + 1 ≤ t.val},
          2 ^ (t.val.val - (lv + 1)) * towerRank hd T ω t.val) + towerRank hd T ω ⟨lv, by omega⟩ =
        ∑ t : {t : Fin (d - 1) // lv ≤ t.val}, 2 ^ (t.val.val - lv) * towerRank hd T ω t.val := by
      let lvEl : {t : Fin (d - 1) // lv ≤ t.val} := ⟨⟨lv, by omega⟩, le_rfl⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lvEl),
        Nat.sub_self, pow_zero, one_mul, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun t _ => ⟨t.val, by have := t.property; omega⟩)
        (fun t _ => Finset.mem_erase.mpr ⟨fun h => by
          have := congrArg (fun x => x.val.val) h
          dsimp only [lvEl] at this
          have := t.property
          omega, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext
          (congrArg (Subtype.val : {t : Fin (d - 1) // lv ≤ t.val} → Fin (d - 1)) h))
        (fun t ht => ⟨⟨t.val, by
          have hne : t.val.val ≠ lv := fun h =>
            (Finset.ne_of_mem_erase ht) (Subtype.ext (Fin.ext h))
          have := t.property
          omega⟩, Finset.mem_univ _, rfl⟩)
        (fun t _ => by
          have := t.property
          rw [← mul_assoc, show 2 * 2 ^ (t.val.val - (lv + 1)) = 2 ^ (t.val.val - lv) by
            rw [← pow_succ', show t.val.val - (lv + 1) + 1 = t.val.val - lv by omega]])
    rwa [hsum_eq] at hstep

private lemma hasPartitionRank_uniform_of_large_field {F : Type*} [Field F] [Fintype F]
    {d N : ℕ} (hd : 3 ≤ d) {A : ℕ} (hq : prkFieldThreshold d A ≤ Fintype.card F)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F)
    (hark : Fintype.card F ^ A * (sliceZeroFinset (modeZero hd) T).card ≥
      ∏ _k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ N) :
    HasPartitionRank ((2 ^ (d - 1) - 1) * A) T := by
  obtain ⟨ω, u, hω, hu⟩ := exists_good_anchor_and_eval hd hq T hark
  have h0 := hasDualPrk_psiFn_down hd T ω u hu (d - 2) le_rfl
  dsimp only at h0
  have hgen : ∀ (lv : ℕ) (hlv : lv ≤ d - 2) (_ : lv = 0),
      HasDualPrk lv hlv (activeSet d lv)
        (∑ t : {t : Fin (d - 1) // lv ≤ t.val}, 2 ^ (t.val.val - lv) * towerRank hd T ω t.val)
        (psiFn hd T ω u lv hlv) →
      HasDualPrk 0 (by omega) (activeSet d 0)
        (∑ t : {t : Fin (d - 1) // 0 ≤ t.val}, 2 ^ (t.val.val - 0) * towerRank hd T ω t.val)
        (psiFn hd T ω u 0 (by omega)) := by
    intro _ _ h0' h
    subst h0'
    exact h
  have h0' := hgen _ (by omega) (Nat.sub_self _) h0
  have hact0 : activeSet d 0 = Finset.univ := by
    ext m
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hpsi0 : psiFn hd T ω u 0 (by omega) = fun x => T x := funext fun x => by
    dsimp only [psiFn]
    have hargs : psiArgs hd T ω u 0 (by omega) x = x := funext fun m => by
      simp only [psiArgs]
      split_ifs <;> first | rfl | omega
    rw [hargs, extendTensor_self]
  have hbound : (∑ t : {t : Fin (d - 1) // 0 ≤ t.val},
      2 ^ (t.val.val - 0) * towerRank hd T ω t.val) ≤ (2 ^ (d - 1) - 1) * A := by
    let e0 : {t : Fin (d - 1) // 0 ≤ t.val} ≃ Fin (d - 1) :=
      { toFun := Subtype.val, invFun := fun t => ⟨t, Nat.zero_le _⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    calc ∑ t : {t : Fin (d - 1) // 0 ≤ t.val}, 2 ^ (t.val.val - 0) * towerRank hd T ω t.val
        ≤ ∑ t : {t : Fin (d - 1) // 0 ≤ t.val}, 2 ^ t.val.val * A :=
          Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _ (hω t.val)
      _ = (∑ t : Fin (d - 1), 2 ^ t.val) * A := by
          rw [← Finset.sum_mul, Fintype.sum_equiv e0 (fun t => 2 ^ t.val.val)
            (fun t => 2 ^ t.val) fun _ => rfl]
      _ = (2 ^ (d - 1) - 1) * A := by
          congr 1
          rw [Fin.sum_univ_eq_sum_range]
          have hgeom := geom_sum_mul_add (1 : ℕ) (d - 1)
          simp only [mul_one, Nat.reduceAdd] at hgeom
          omega
  rw [hact0, hpsi0] at h0'
  rcases h0' with ⟨k, hk, I, Afn, Bfn, hAB, heq⟩
  refine ⟨k, hk.trans hbound, I,
    fun i => toSubsetMultilinear (show IsMultilinearOn (I i) (Afn i) from (hAB i).2.2.2.1),
    fun i => toSubsetMultilinear
      (show IsMultilinearOn (Finset.univ \ I i) (Bfn i) from (hAB i).2.2.2.2),
    fun i => ⟨(hAB i).2.1, (hAB i).2.2.1⟩, fun x => ?_⟩
  change (fun x => T x) x = _
  rw [heq x]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·)
    ((show IsMultilinearOn (I i) (Afn i) from (hAB i).2.2.2.1).1 x _
      fun m hm => by simp only [hm, ↓reduceDIte])
    ((show IsMultilinearOn (Finset.univ \ I i) (Bfn i) from (hAB i).2.2.2.2).1 x _
      fun m hm => by simp only [hm, ↓reduceDIte])

end LargeFieldCore

/-- Over any finite field `F` of cardinality at least `prkFieldThreshold d A` (`d ≥ 2`, arbitrary
characteristic), any `d`-linear form `T : (∀ k : Fin d, V k) →ₘₗ[F] F` whose mode-`j` slice-zero
density satisfies
`Fintype.card F ^ A * (sliceZeroFinset j T).card ≥ ∏ k ≠ j, Fintype.card (V k.val)`
has partition rank at most `(2 ^ (d - 1) - 1) * A` ([MoshkovitzZhu2022], arXiv:2211.05780v2,
Theorem 1.6, specialized to an integer analytic-rank bound `A`; the `(2 ^ (d - 1) - 1)` linear
constant also appears in [CohenMoshkovitz2023], Theorem 1, over doubly-exponentially large
fields). -/
theorem hasPartitionRank_of_large_field {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd : 2 ≤ d) {V : Fin d → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    {A : ℕ} (hq : prkFieldThreshold d A ≤ Fintype.card F)
    (T : (∀ k : Fin d, V k) →ₘₗ[F] F) (j : Fin d)
    (hark : Fintype.card F ^ A * (sliceZeroFinset j T).card ≥
      ∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val)) :
    HasPartitionRank ((2 ^ (d - 1) - 1) * A) T := by
  by_cases hd2 : d = 2
  · subst hd2
    simpa only [show (2 ^ (2 - 1) - 1) * A = A by omega] using
      hasPartitionRank_two_of_sliceZero T j hark
  · have hd3 : 3 ≤ d := by omega
    have hark0 : Fintype.card F ^ A * (sliceZeroFinset (modeZero hd3) T).card ≥
        ∏ k : {k : Fin d // k ≠ modeZero hd3}, Fintype.card (V k.val) := by
      have hmul : Fintype.card (V (modeZero hd3)) *
            ∏ k : {k : Fin d // k ≠ modeZero hd3}, Fintype.card (V k.val) ≤
          Fintype.card (V (modeZero hd3)) *
            (Fintype.card F ^ A * (sliceZeroFinset (modeZero hd3) T).card) := by
        calc Fintype.card (V (modeZero hd3)) *
              ∏ k : {k : Fin d // k ≠ modeZero hd3}, Fintype.card (V k.val)
            = ∏ k : Fin d, Fintype.card (V k) :=
              (Fintype.prod_eq_mul_prod_subtype_ne (fun k => Fintype.card (V k))
                (modeZero hd3)).symm
          _ = Fintype.card (V j) * ∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val) :=
              Fintype.prod_eq_mul_prod_subtype_ne (fun k => Fintype.card (V k)) j
          _ ≤ Fintype.card (V j) * (Fintype.card F ^ A * (sliceZeroFinset j T).card) :=
              Nat.mul_le_mul_left _ hark
          _ = Fintype.card (V (modeZero hd3)) *
              (Fintype.card F ^ A * (sliceZeroFinset (modeZero hd3) T).card) := by
              rw [mul_left_comm, card_sliceZeroFinset_mode_symm T j (modeZero hd3), mul_left_comm]
      exact Nat.le_of_mul_le_mul_left hmul Fintype.card_pos
    obtain ⟨N, proj, incl, hri⟩ := exists_fin_surjective_section (F := F) (V := V)
    let T' : (Fin d → Fin N → F) →ₘₗ[F] F := T.compLinearMap proj
    have hark' : Fintype.card F ^ A * (sliceZeroFinset (modeZero hd3) T').card ≥
        ∏ _k : {k : Fin d // k ≠ modeZero hd3}, Fintype.card F ^ N := by
      simpa only [Fintype.card_fun, Fintype.card_fin] using
        prod_card_le_mul_card_sliceZeroFinset_compLinearMap (modeZero hd3) T proj
          (fun k _ => (hri k).surjective) hark0
    have hprk' := hasPartitionRank_uniform_of_large_field hd3 hq T' hark'
    have hcomp : T'.compLinearMap incl = T := by
      ext x
      simp only [T', MultilinearMap.compLinearMap_apply]
      exact congrArg T (funext fun k => hri k (x k))
    simpa only [hcomp] using hprk'.compLinearMap incl

end Cslib.Tensor

end
