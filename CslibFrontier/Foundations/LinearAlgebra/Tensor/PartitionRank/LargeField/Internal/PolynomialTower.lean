/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.Basic
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import CslibFrontier.Foundations.Data.MvPolynomial.Determinant
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finiteness

/-!
# Determinantal rank, adjugate projections, and the polynomial tower

Internal algebra and polynomial-tower layer for the large-field partition-rank proof (`d ≥ 3`):
determinantal rank `detRank`, the adjugate Schur-complement identity and kernel projection
`adjProj`, finite-field fiber averaging (`adjProj_avg_eq`), the degree-growth recurrence `muSeq`,
and the inductively defined polynomial adjugate-projection tower (`towerY`, `towerMat`, `towerRank`,
`towerI`, `towerJ`, `towerDet`) with variable-support and total-degree bounds.
-/

public section

namespace Cslib.Tensor.LargeField.Internal

open scoped BigOperators Matrix

/-- Applying a `0`- and `1`-preserving homomorphism entrywise to `Pi.single i 1` yields
`Pi.single i 1` in the codomain. -/
theorem map_piSingle_one {R S F : Type*} [Zero R] [One R] [Zero S] [One S]
    [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S] {N : ℕ}
    (φ : F) (i j : Fin N) :
    φ ((Pi.single i (1 : R) : Fin N → R) j) = (Pi.single i (1 : S) : Fin N → S) j := by
  simp only [Pi.single_apply]
  split_ifs <;> simp only [map_one, map_zero]

/-- Expanding a coordinate multilinear form along the standard basis in mode `m`. -/
theorem multilinear_expand_mode {R : Type*} [CommSemiring R] {d N : ℕ}
    (M : (Fin d → Fin N → R) →ₘₗ[R] R) (Z : Fin d → Fin N → R) (m : Fin d) :
    M Z = ∑ i : Fin N, Z m i * M (Function.update Z m (Pi.single i 1)) := by
  have hZ : Z = Function.update Z m (∑ i : Fin N, Z m i • (Pi.single i (1 : R) : Fin N → R)) := by
    rw [← pi_eq_sum_univ' (Z m), Function.update_eq_self]
  conv_lhs => rw [hZ, M.map_update_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [M.map_update_smul, RingHom.id_apply, smul_eq_mul]

/-- Expanding a coordinate multilinear form along two distinct modes `m₁ ≠ m₂`. -/
theorem multilinear_expand_two_modes {R : Type*} [CommSemiring R] {d N : ℕ}
    (M : (Fin d → Fin N → R) →ₘₗ[R] R) (Z : Fin d → Fin N → R) {m₁ m₂ : Fin d} (hne : m₁ ≠ m₂) :
    M Z = ∑ i : Fin N, ∑ j : Fin N, Z m₁ i * Z m₂ j *
      M (Function.update (Function.update Z m₁ (Pi.single i 1)) m₂ (Pi.single j 1)) := by
  rw [multilinear_expand_mode M Z m₁]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [multilinear_expand_mode M _ m₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.update_of_ne hne.symm, mul_assoc]

/-! ### Determinantal rank and adjugate kernel projection -/

section Domain

variable {D : Type*} [CommRing D] {N : ℕ}

private noncomputable def detRankFinset (M : Matrix (Fin N) (Fin N) D) : Finset ℕ :=
  open Classical in
  (Finset.range (N + 1)).filter fun r => ∃ I J : Fin r → Fin N, (M.submatrix I J).det ≠ 0

private lemma mem_detRankFinset_iff {M : Matrix (Fin N) (Fin N) D} {r : ℕ} :
    r ∈ detRankFinset M ↔ r ≤ N ∧ ∃ I J : Fin r → Fin N, (M.submatrix I J).det ≠ 0 := by
  classical
  simp only [detRankFinset, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

variable [IsDomain D]

private lemma zero_mem_detRankFinset (M : Matrix (Fin N) (Fin N) D) : 0 ∈ detRankFinset M :=
  mem_detRankFinset_iff.mpr ⟨Nat.zero_le _, Fin.elim0, Fin.elim0, by simp⟩

/-- Determinantal rank of a square matrix over an integral domain. -/
noncomputable def detRank (M : Matrix (Fin N) (Fin N) D) : ℕ :=
  (detRankFinset M).max' ⟨0, zero_mem_detRankFinset M⟩

/-- Determinantal rank is at most the matrix dimension. -/
theorem detRank_le (M : Matrix (Fin N) (Fin N) D) : detRank M ≤ N :=
  (mem_detRankFinset_iff.mp (Finset.max'_mem _ ⟨0, zero_mem_detRankFinset M⟩)).1

private lemma detRank_witness (M : Matrix (Fin N) (Fin N) D) :
    ∃ I J : Fin (detRank M) → Fin N, (M.submatrix I J).det ≠ 0 :=
  (mem_detRankFinset_iff.mp (Finset.max'_mem _ ⟨0, zero_mem_detRankFinset M⟩)).2

/-- A nonzero `s × s` minor has injective column indices and satisfies `s ≤ detRank M`. -/
theorem detMinor_colInj_and_le {s : ℕ} {M : Matrix (Fin N) (Fin N) D} {I J : Fin s → Fin N}
    (hdet : (M.submatrix I J).det ≠ 0) :
    Function.Injective J ∧ s ≤ detRank M := by
  have hJ : Function.Injective J := fun _ _ hab => by_contra fun hne =>
    hdet (Matrix.det_zero_of_column_eq hne fun _ => by simp only [Matrix.submatrix_apply, hab])
  exact ⟨hJ, Finset.le_max' _ _ (mem_detRankFinset_iff.mpr
    ⟨by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective J hJ, I, J, hdet⟩)⟩

/-- Adjugate Schur-complement identity for a maximal nonzero minor `M.submatrix I J`. -/
theorem adjugate_schur_identity (M : Matrix (Fin N) (Fin N) D)
    {I J : Fin (detRank M) → Fin N} (hP : (M.submatrix I J).det ≠ 0) (i₀ j₀ : Fin N) :
    (M.submatrix I J).det * M i₀ j₀ =
      ∑ α : Fin (detRank M), ∑ β : Fin (detRank M),
        M i₀ (J α) * (M.submatrix I J).adjugate α β * M (I β) j₀ := by
  set B := M.submatrix I J
  let b : Matrix (Fin (detRank M)) (Fin 1) D := fun β _ => M (I β) j₀
  let c : Matrix (Fin 1) (Fin (detRank M)) D := fun _ α => M i₀ (J α)
  let d : Matrix (Fin 1) (Fin 1) D := fun _ _ => M i₀ j₀
  let Mat := Matrix.fromBlocks B b c d
  let L := Matrix.fromBlocks (1 : Matrix (Fin (detRank M)) (Fin (detRank M)) D) 0
    (-(c * B.adjugate)) (B.det • (1 : Matrix (Fin 1) (Fin 1) D))
  have hdetMat : Mat.det = 0 := by_contra fun hne => by
    let I' : Fin (detRank M) ⊕ Fin 1 → Fin N := Sum.elim I fun _ => i₀
    let J' : Fin (detRank M) ⊕ Fin 1 → Fin N := Sum.elim J fun _ => j₀
    have hblk : Mat = M.submatrix I' J' := by
      ext x y
      cases x <;> cases y <;> rfl
    have hre : (M.submatrix (I' ∘ finSumFinEquiv.symm) (J' ∘ finSumFinEquiv.symm)).det ≠ 0 := by
      change (Matrix.reindex finSumFinEquiv finSumFinEquiv (M.submatrix I' J')).det ≠ 0
      rwa [Matrix.det_reindex_self, ← hblk]
    have := (detMinor_colInj_and_le hre).2
    omega
  have hLN : L * Mat = Matrix.fromBlocks B b 0
      (-(c * B.adjugate) * b + (B.det • (1 : Matrix (Fin 1) (Fin 1) D)) * d) := by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc, Matrix.adjugate_mul]
  have h22 : (-(c * B.adjugate) * b + (B.det • (1 : Matrix (Fin 1) (Fin 1) D)) * d) 0 0 =
      B.det * M i₀ j₀ - ∑ α, ∑ β, M i₀ (J α) * B.adjugate α β * M (I β) j₀ := by
    simp only [Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    dsimp only [b, c, d]
    sum_ring
  have hzero : B.det *
      (B.det * M i₀ j₀ - ∑ α, ∑ β, M i₀ (J α) * B.adjugate α β * M (I β) j₀) = 0 := by
    calc _ = (L * Mat).det := by rw [hLN, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one, h22]
      _ = 0 := by rw [Matrix.det_mul, hdetMat, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hP)

/-- Every size `s ≤ detRank M` admits a nonzero `s × s` minor. -/
theorem exists_submatrix_det_ne_zero_of_le {s : ℕ} (M : Matrix (Fin N) (Fin N) D)
    (hs : s ≤ detRank M) : ∃ I J : Fin s → Fin N, (M.submatrix I J).det ≠ 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hs
  induction k generalizing s with
  | zero => exact (by omega : s = detRank M) ▸ detRank_witness M
  | succ k ih =>
    obtain ⟨I, J, hne⟩ := ih (s := s + 1) (by omega) (by omega)
    rw [Matrix.det_succ_row_zero] at hne
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨I ∘ Fin.succ, J ∘ j.succAbove, fun h0 => hj (mul_eq_zero_of_right _ h0)⟩

end Domain

/-- Adjugate kernel projection associated to `M.submatrix I J`. -/
def adjProj {D : Type*} [CommRing D] {N r : ℕ} (M : Matrix (Fin N) (Fin N) D)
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

/-- Coordinate formula for `adjProj`. -/
theorem adjProj_apply {D : Type*} [CommRing D] {N r : ℕ} (M : Matrix (Fin N) (Fin N) D)
    (I J : Fin r → Fin N) (v : Fin N → D) (k : Fin N) :
    adjProj M I J v k =
      (M.submatrix I J).det * v k -
        ∑ α : Fin r,
          (∑ β : Fin r, (M.submatrix I J).adjugate α β * M.mulVec v (I β)) *
            (Pi.single (J α) (1 : D) : Fin N → D) k := by
  simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]

private lemma mulVec_adjProj_eq_zero {D : Type*} [CommRing D] [IsDomain D] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) D) {I J : Fin (detRank M) → Fin N}
    (hP : (M.submatrix I J).det ≠ 0) (v : Fin N → D) :
    M.mulVec (adjProj M I J v) = 0 := by
  funext i₀
  simp only [adjProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [sub_eq_zero, Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  simp_rw [← mul_assoc, adjugate_schur_identity M hP i₀]
  sum_ring

/-- Ring homomorphisms commute with `adjProj`. -/
theorem adjProj_map {D F : Type*} [CommRing D] [CommRing F] (φ : D →+* F)
    {N r : ℕ} (M : Matrix (Fin N) (Fin N) D) (I J : Fin r → Fin N)
    (v : Fin N → D) (k : Fin N) :
    φ (adjProj M I J v k) = adjProj (M.map φ) I J (fun j => φ (v j)) k := by
  have hsub : (M.map φ).submatrix I J = φ.mapMatrix (M.submatrix I J) := rfl
  simp only [adjProj_apply, map_sub, map_mul, map_sum, hsub, RingHom.map_det,
    ← RingHom.map_adjugate, map_piSingle_one]
  congr 1
  refine Finset.sum_congr rfl fun α _ => congrArg (· * _) (Finset.sum_congr rfl fun β _ => ?_)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mulVec, dotProduct, map_sum,
    map_mul]

/-- Mapping a matrix along a ring homomorphism preserves `detRank` whenever a maximal minor
remains nonzero. -/
theorem detRank_map_eq {D F : Type*} [CommRing D] [IsDomain D] [Field F]
    (φ : D →+* F) {N : ℕ} (M : Matrix (Fin N) (Fin N) D)
    {I J : Fin (detRank M) → Fin N} (hφP : φ (M.submatrix I J).det ≠ 0) :
    detRank (M.map φ) = detRank M := by
  refine le_antisymm ?_ (detMinor_colInj_and_le (by
    change (φ.mapMatrix (M.submatrix I J)).det ≠ 0
    rwa [← RingHom.map_det])).2
  obtain ⟨I', J', hne⟩ := detRank_witness (M.map φ)
  change (φ.mapMatrix (M.submatrix I' J')).det ≠ 0 at hne
  rw [← RingHom.map_det] at hne
  exact (detMinor_colInj_and_le fun h0 => hne (by rw [h0, map_zero])).2

section FieldCount

variable {F : Type*} [Field F] {N : ℕ}

private lemma adjProj_range_ker_finrank (M : Matrix (Fin N) (Fin N) F)
    {I J : Fin (detRank M) → Fin N} (hP : (M.submatrix I J).det ≠ 0) :
    LinearMap.range (adjProj M I J) = LinearMap.ker M.mulVecLin ∧
      Module.finrank F (LinearMap.ker (adjProj M I J)) = detRank M ∧
      Module.finrank F (LinearMap.ker M.mulVecLin) + detRank M = N := by
  set B := M.submatrix I J with hBdef
  set P := B.det with hPdef
  have hrange : LinearMap.range (adjProj M I J) = LinearMap.ker M.mulVecLin :=
    le_antisymm (fun _ ⟨v, hv⟩ => hv ▸ mulVec_adjProj_eq_zero M hP v) fun y hy =>
      ⟨P⁻¹ • y, by simp [adjProj, show M.mulVec y = 0 from hy, P, B, inv_smul_smul₀ hP]⟩
  have hker : LinearMap.ker (adjProj M I J) =
      Submodule.span F (Set.range fun α : Fin (detRank M) => Pi.single (J α) (1 : F)) := by
    refine le_antisymm (fun v hv => ?_) (Submodule.span_le.mpr ?_)
    · rw [show v = P⁻¹ • (P • v) by rw [smul_smul, inv_mul_cancel₀ hP, one_smul],
        sub_eq_zero.mp hv, Finset.smul_sum]
      exact Submodule.sum_mem _ fun α _ =>
        Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩))
    · rintro _ ⟨γ, rfl⟩
      have hsum : ∀ α, ∑ β, B.adjugate α β * M (I β) (J γ) = if α = γ then P else 0 := fun α => by
        simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero, hBdef, Matrix.submatrix_apply] using
          congrFun (congrFun (Matrix.adjugate_mul B) α) γ
      simp [adjProj, ← hBdef, ← hPdef, hsum]
  have hfinKer : Module.finrank F (LinearMap.ker (adjProj M I J)) = detRank M := by
    rw [hker, finrank_span_eq_card (by
      simpa only [Function.comp_def, Pi.basisFun_apply] using
        (Pi.basisFun F (Fin N)).linearIndependent.comp J (detMinor_colInj_and_le hP).1),
      Fintype.card_fin]
  have hq := LinearMap.finrank_range_add_finrank_ker (adjProj M I J)
  rw [hrange, hfinKer, Module.finrank_fin_fun] at hq
  exact ⟨hrange, hfinKer, hq⟩

/-- Over a finite field `F`, `{v | M *ᵥ v = 0}` has cardinality `|F| ^ (N - detRank M)`. -/
theorem card_ker_mulVec_eq [Fintype F] (M : Matrix (Fin N) (Fin N) F) :
    letI := Classical.decEq F
    (Finset.univ.filter fun v : Fin N → F => M.mulVec v = 0).card =
      Fintype.card F ^ (N - detRank M) := by
  classical
  obtain ⟨I, J, hP⟩ := detRank_witness M
  obtain ⟨_, _, hfinAdd⟩ := adjProj_range_ker_finrank M hP
  change (Finset.univ.filter fun v : Fin N → F => M.mulVecLin v = 0).card = _
  rw [LinearMap.card_filter_eq_card_ker M.mulVecLin (y := 0) ⟨0, map_zero _⟩,
    Module.card_eq_pow_finrank (K := F),
    show Module.finrank F (LinearMap.ker M.mulVecLin) = N - detRank M by omega]

/-- Uniform averaging over `ker M` equals uniform averaging through `adjProj M I J`. -/
theorem adjProj_avg_eq [Fintype F] (M : Matrix (Fin N) (Fin N) F) {r : ℕ} (hr : r = detRank M)
    {I J : Fin r → Fin N} (hP : (M.submatrix I J).det ≠ 0) (g : (Fin N → F) → ℚ) :
    letI := Classical.decEq F
    (((Finset.univ.filter fun v : Fin N → F => M.mulVec v = 0).card : ℚ)⁻¹ *
      ∑ y ∈ Finset.univ.filter fun v : Fin N → F => M.mulVec v = 0, g y) =
    ((Fintype.card F ^ N : ℕ) : ℚ)⁻¹ * ∑ w : Fin N → F, g (adjProj M I J w) := by
  classical
  subst hr
  obtain ⟨hrange, hfinKer, _⟩ := adjProj_range_ker_finrank M hP
  set K := Finset.univ.filter fun v : Fin N → F => M.mulVec v = 0
  have hsum : ∑ w : Fin N → F, g (adjProj M I J w) =
      ((Fintype.card F ^ detRank M : ℕ) : ℚ) * ∑ y ∈ K, g y := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := K)
        (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, mulVec_adjProj_eq_zero M hP w⟩)
        (fun w => g (adjProj M I J w)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2], Finset.sum_const,
      nsmul_eq_mul, LinearMap.card_filter_eq_card_ker (adjProj M I J)
        (LinearMap.mem_range.mp (hrange.symm ▸ (Finset.mem_filter.mp hy).2)),
      Module.card_eq_pow_finrank (K := F), hfinKer]
  have hpow : (K.card : ℚ) * ((Fintype.card F ^ detRank M : ℕ) : ℚ) =
      ((Fintype.card F ^ N : ℕ) : ℚ) := by
    rw [card_ker_mulVec_eq M]
    exact_mod_cast (by rw [← pow_add, Nat.sub_add_cancel (detRank_le M)] :
      Fintype.card F ^ (N - detRank M) * Fintype.card F ^ detRank M = Fintype.card F ^ N)
  rw [hsum, ← hpow, mul_inv, mul_assoc, inv_mul_cancel_left₀
    (by exact_mod_cast (pow_pos Fintype.card_pos (detRank M)).ne')]

end FieldCount

section PolyBounds

variable {F σ : Type*} [CommRing F]

private def varsSubalgebra [DecidableEq σ] (V : Finset σ) : Subalgebra F (MvPolynomial σ F) where
  carrier := {p | p.vars ⊆ V}
  mul_mem' ha hb := (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ha hb)
  one_mem' := by simp
  add_mem' ha hb := (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ha hb)
  zero_mem' := by simp
  algebraMap_mem' c := by simp

private lemma piSingle_one_mem_varsSubalgebra [DecidableEq σ] {N : ℕ} (V : Finset σ)
    (i j : Fin N) :
    (Pi.single i (1 : MvPolynomial σ F) : Fin N → MvPolynomial σ F) j ∈
      varsSubalgebra (F := F) V := by
  simp only [Pi.single_apply]
  split_ifs <;> first | exact one_mem _ | exact zero_mem _

private lemma det_mem_varsSubalgebra {ι : Type*} [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    {V : Finset σ} {M : Matrix ι ι (MvPolynomial σ F)}
    (hvars : ∀ i j, M i j ∈ varsSubalgebra (F := F) V) :
    M.det ∈ varsSubalgebra (F := F) V := by
  rw [Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun π _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subalgebra.prod_mem _ fun t _ => hvars (π t) t) _

/-- Every minor determinant of a polynomial matrix supported on `V` is supported on `V`. -/
theorem vars_det_submatrix_subset {N s : ℕ} {M : Matrix (Fin N) (Fin N) (MvPolynomial σ F)}
    {V : Finset σ} (hvars : ∀ i j, (M i j).vars ⊆ V) (I J : Fin s → Fin N) :
    ((M.submatrix I J).det).vars ⊆ V := by
  classical
  exact det_mem_varsSubalgebra (V := V) fun i j => hvars (I i) (J j)

/-- Every entry of the adjugate of a minor of a polynomial matrix supported on `V` is supported on
`V`. -/
theorem vars_adjugate_submatrix_subset {N r : ℕ} {M : Matrix (Fin N) (Fin N) (MvPolynomial σ F)}
    {V : Finset σ} (hvars : ∀ i j, (M i j).vars ⊆ V) (I J : Fin r → Fin N) (α β : Fin r) :
    ((M.submatrix I J).adjugate α β).vars ⊆ V := by
  classical
  rw [Matrix.adjugate_apply]
  refine det_mem_varsSubalgebra (V := V) fun i j => ?_
  by_cases h : i = β
  · subst h
    simpa only [Matrix.updateRow_self] using piSingle_one_mem_varsSubalgebra (F := F) V α j
  · rw [Matrix.updateRow_ne h, Matrix.submatrix_apply]
    exact hvars (I i) (J j)

private lemma vars_adjProj_subset {N r : ℕ} {M : Matrix (Fin N) (Fin N) (MvPolynomial σ F)}
    {V : Finset σ} (hvars : ∀ i j, (M i j).vars ⊆ V) (I J : Fin r → Fin N)
    {v : Fin N → MvPolynomial σ F} (hv : ∀ j, (v j).vars ⊆ V) (ν : Fin N) :
    (adjProj M I J v ν).vars ⊆ V := by
  classical
  change adjProj M I J v ν ∈ varsSubalgebra (F := F) V
  simp only [adjProj_apply, Matrix.mulVec, dotProduct]
  exact sub_mem (mul_mem (vars_det_submatrix_subset hvars I J) (hv ν))
    (Subalgebra.sum_mem _ fun α _ => mul_mem (Subalgebra.sum_mem _ fun β _ =>
      mul_mem (vars_adjugate_submatrix_subset hvars I J α β)
        (Subalgebra.sum_mem _ fun j _ => mul_mem (hvars (I β) j) (hv j)))
      (piSingle_one_mem_varsSubalgebra V (J α) ν))

private lemma totalDegree_adjugate_submatrix_le {N r μ : ℕ}
    {M : Matrix (Fin N) (Fin N) (MvPolynomial σ F)}
    (hdeg : ∀ i j, (M i j).totalDegree ≤ μ) (I J : Fin r → Fin N) (α β : Fin r) :
    ((M.submatrix I J).adjugate α β).totalDegree ≤ (r - 1) * μ := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  total_degree
  rename_i π _
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (π.symm β)),
    show (((M.submatrix I J).updateRow β (Pi.single α 1)) (π (π.symm β)) (π.symm β)).totalDegree =
      0 by
        simp only [Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.single_apply]
        split_ifs <;> simp,
    zero_add]
  refine (Finset.sum_le_sum (g := fun _ => μ) fun t ht => ?_).trans_eq
    (by simp [Finset.card_erase_of_mem])
  have hne : π t ≠ β := fun h =>
    Finset.ne_of_mem_erase ht (by rw [← h, Equiv.symm_apply_apply])
  simpa only [Matrix.updateRow_ne hne, Matrix.submatrix_apply] using hdeg (I (π t)) (J t)

private lemma totalDegree_adjProj_le {N r μ d_v : ℕ} {M : Matrix (Fin N) (Fin N) (MvPolynomial σ F)}
    (hdeg : ∀ i j, (M i j).totalDegree ≤ μ) (I J : Fin r → Fin N)
    {v : Fin N → MvPolynomial σ F} (hv : ∀ j, (v j).totalDegree ≤ d_v) (ν : Fin N) :
    (adjProj M I J v ν).totalDegree ≤ r * μ + d_v := by
  cases r with
  | zero => simpa [adjProj_apply] using hv ν
  | succ r' =>
    have hdet : ((M.submatrix I J).det).totalDegree ≤ (r' + 1) * μ := by
      simpa only [Fintype.card_fin] using
        Cslib.ForMathlib.MvPolynomial.totalDegree_det_le (M.submatrix I J) μ fun _ _ => hdeg _ _
    have hadj : ∀ α β, ((M.submatrix I J).adjugate α β).totalDegree ≤ r' * μ := fun α β => by
      simpa only [Nat.add_sub_cancel] using totalDegree_adjugate_submatrix_le hdeg I J α β
    have hmul : (r' + 1) * μ = r' * μ + μ := by ring
    simp only [adjProj_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    total_degree [hdet, hadj, hdeg, hv, hmul]

end PolyBounds

/-! ### Degree-growth recurrence `muSeq` -/

/-- Degree-growth sequence `μ_s(A) = ∑_{j < s - 1} (A + 1) ^ j` (`μ_1 = 0`). -/
@[expose] def muSeq (A s : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (s - 1), (A + 1) ^ j

private lemma mul_muSeq_add_one (A s : ℕ) : A * muSeq A s + 1 = (A + 1) ^ (s - 1) := by
  simpa only [muSeq, mul_comm A] using geom_sum_mul_add A (s - 1)

private lemma sub_one_le_muSeq (A s : ℕ) : s - 1 ≤ muSeq A s := by
  simpa only [muSeq, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := Finset.range (s - 1)) fun j _ =>
      Nat.one_le_pow j (A + 1) (Nat.succ_pos A)

private lemma sum_Ico_A_mul_muSeq_add_one (A s : ℕ) :
    ∑ t ∈ Finset.Ico 1 s, (A * muSeq A t + 1) = muSeq A s := by
  simp_rw [mul_muSeq_add_one]
  rw [Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => by simp

/-- Closed form for the combined degree bound of a minor at step `s` and prior tower
determinants. -/
theorem delta_eq_sum_deg (A s : ℕ) :
    (A + 1) * muSeq A s + ∑ t ∈ Finset.Ico 1 s, A * muSeq A t =
      (A + 2) * muSeq A s - (s - 1) := by
  have hsum := sum_Ico_A_mul_muSeq_add_one A s
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hsum
  have hle := sub_one_le_muSeq A s
  have hmul : (A + 2) * muSeq A s = (A + 1) * muSeq A s + muSeq A s := by ring
  omega

/-- Monotonicity of `(A + 2) * muSeq A s - (s - 1)`. -/
theorem delta_mono (A : ℕ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    (A + 2) * muSeq A s₁ - (s₁ - 1) ≤ (A + 2) * muSeq A s₂ - (s₂ - 1) := by
  rw [← delta_eq_sum_deg A s₁, ← delta_eq_sum_deg A s₂]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset
      (Finset.range_mono (Nat.sub_le_sub_right h 1))))
    (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right h))

/-- Total degree of the product of all `d - 1` tower determinants is strictly below
`(A + 2) * muSeq A (d - 1) - (d - 2)`. -/
theorem sum_Ico_A_mul_muSeq_lt_delta (A : ℕ) {d : ℕ} (hd : 3 ≤ d) :
    ∑ t ∈ Finset.Ico 1 d, A * muSeq A t < (A + 2) * muSeq A (d - 1) - (d - 2) := by
  have hsum := sum_Ico_A_mul_muSeq_add_one A d
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hsum
  have hsucc : muSeq A d = (A + 1) * muSeq A (d - 1) + 1 := by
    rw [muSeq, muSeq, show d - 1 - 1 = d - 2 by omega, show d - 1 = (d - 2) + 1 by omega,
      Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    exact congrArg (· + 1) (Finset.sum_congr rfl fun j _ => by ring)
  have hle := sub_one_le_muSeq A (d - 1)
  have hmul : (A + 2) * muSeq A (d - 1) = (A + 1) * muSeq A (d - 1) + muSeq A (d - 1) := by ring
  omega

/-! ### Polynomial adjugate-projection tower -/

/-- Variable index `(step, coordinate)` for the polynomial tower. -/
abbrev TowerVar (d N : ℕ) := Fin (d - 2) × Fin N

/-- Embed a tower step `t : Fin (d - 2)` into `Fin (d - 1)`. -/
abbrev stepOf {d : ℕ} (hd : 3 ≤ d) (t : Fin (d - 2)) : Fin (d - 1) :=
  ⟨t.val, by omega⟩

/-- Anchor assignment on modes `m ≥ 2`. -/
abbrev Anchor (d N : ℕ) (F : Type*) := {m : Fin d // 2 ≤ m.val} → Fin N → F

/-- Tower variables from strictly earlier steps (`v.1.val + 1 < s`). -/
def varLt (d N s : ℕ) : Finset (TowerVar d N) :=
  Finset.univ.filter fun v => v.1.val + 1 < s

/-- Membership characterization for `varLt`. -/
theorem mem_varLt_iff {d N s : ℕ} {v : TowerVar d N} :
    v ∈ varLt d N s ↔ v.1.val + 1 < s := by
  simp [varLt]

/-- Monotonicity of `varLt` in the step bound `s`. -/
theorem varLt_mono {d N s₁ s₂ : ℕ} (h : s₁ ≤ s₂) : varLt d N s₁ ⊆ varLt d N s₂ := fun _ hv =>
  mem_varLt_iff.mpr (lt_of_lt_of_le (mem_varLt_iff.mp hv) h)

/-- Evaluating a polynomial supported in `varLt d N s` depends only on variables with
`x.1.val + 1 < s`. -/
theorem eval_eq_of_vars_subset {F : Type*} [Field F] {d N s : ℕ}
    {p : MvPolynomial (TowerVar d N) F} (hvars : p.vars ⊆ varLt d N s)
    {u₁ u₂ : TowerVar d N → F} (heq : ∀ x, x.1.val + 1 < s → u₁ x = u₂ x) :
    MvPolynomial.eval u₁ p = MvPolynomial.eval u₂ p :=
  MvPolynomial.eval₂Hom_congr' rfl (fun x hx _ => heq x (mem_varLt_iff.mp (hvars hx))) rfl

/-- Input tuple to `extendTensor T` defining entry `(i, j)` of the step-`s` slice matrix. -/
@[expose] noncomputable def towerSliceArgs {F : Type*} [CommRing F] {d N : ℕ} (hd : 3 ≤ d)
    (ω : Anchor d N F) (Y : Fin (d - 2) → Fin N → MvPolynomial (TowerVar d N) F)
    (s : Fin (d - 1)) (i j : Fin N) : Fin d → Fin N → MvPolynomial (TowerVar d N) F := fun m =>
  if h0 : m.val = 0 then Pi.single i 1
  else if hs : m.val = s.val + 1 then Pi.single j 1
  else if hlt : m.val < s.val + 1 then
    Y ⟨m.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt_right_of_lt_add (by omega) hlt)
      (Nat.le_sub_one_of_lt s.isLt)⟩
  else fun ν => MvPolynomial.C (ω ⟨m, by omega⟩ ν)

/-- Step-`s` polynomial slice matrix built from an anchor `ω` and polynomial prefix `Y`. -/
@[expose] noncomputable def towerSliceMat {F : Type*} [CommRing F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F)
    (Y : Fin (d - 2) → Fin N → MvPolynomial (TowerVar d N) F) (s : Fin (d - 1)) :
    Matrix (Fin N) (Fin N) (MvPolynomial (TowerVar d N) F) :=
  fun i j => extendTensor T (towerSliceArgs hd ω Y s i j)

section Tower

variable {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
variable (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F)

private lemma towerSliceMat_congr {Y₁ Y₂ : Fin (d - 2) → Fin N → MvPolynomial (TowerVar d N) F}
    {s : Fin (d - 1)} (hY : ∀ t : Fin (d - 2), t.val < s.val → Y₁ t = Y₂ t) :
    towerSliceMat hd T ω Y₁ s = towerSliceMat hd T ω Y₂ s := by
  funext i j
  refine congrArg (extendTensor T) (funext fun m => ?_)
  simp only [towerSliceArgs]
  split_ifs with h0 hs hlt <;> try rfl
  exact hY ⟨m.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt_right_of_lt_add (by omega) hlt)
    (Nat.le_sub_one_of_lt s.isLt)⟩ (Nat.sub_lt_right_of_lt_add (by omega) hlt)

private noncomputable def towerPrefix :
    ℕ → Fin (d - 2) → Fin N → MvPolynomial (TowerVar d N) F
  | 0 => fun _ _ => 0
  | k + 1 =>
    let prev := towerPrefix k
    if hk : k < d - 2 then
      let M := towerSliceMat hd T ω prev ⟨k, by omega⟩
      let I := Classical.choose (detRank_witness M)
      let J := Classical.choose (Classical.choose_spec (detRank_witness M))
      Function.update prev ⟨k, hk⟩ (adjProj M I J fun ν => MvPolynomial.X (⟨k, hk⟩, ν))
    else prev

private lemma towerPrefix_eq_of_lt {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (t : Fin (d - 2)) (ht : t.val < k₁) :
    towerPrefix hd T ω k₂ t = towerPrefix hd T ω k₁ t := by
  induction hk with
  | refl => rfl
  | @step m hm ih =>
    rw [← ih]
    dsimp only [towerPrefix]
    split_ifs with hlt
    · exact Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_lt_of_le ht hm))) _ _
    · rfl

/-- Complete polynomial tower `Y_0, …, Y_{d-3}` generated by iterated adjugate projections. -/
noncomputable def towerY : Fin (d - 2) → Fin N → MvPolynomial (TowerVar d N) F :=
  towerPrefix hd T ω (d - 2)

/-- Step-`s` polynomial slice matrix of the completed tower. -/
@[expose] noncomputable def towerMat (s : Fin (d - 1)) :
    Matrix (Fin N) (Fin N) (MvPolynomial (TowerVar d N) F) :=
  towerSliceMat hd T ω (towerY hd T ω) s

/-- Determinantal rank of `towerMat hd T ω s`. -/
@[expose] noncomputable def towerRank (s : Fin (d - 1)) : ℕ :=
  detRank (towerMat hd T ω s)

/-- Witness row indices for a maximal nonzero minor of `towerMat hd T ω s`. -/
noncomputable def towerI (s : Fin (d - 1)) : Fin (towerRank hd T ω s) → Fin N :=
  Classical.choose (detRank_witness (towerMat hd T ω s))

/-- Witness column indices for a maximal nonzero minor of `towerMat hd T ω s`. -/
noncomputable def towerJ (s : Fin (d - 1)) : Fin (towerRank hd T ω s) → Fin N :=
  Classical.choose (Classical.choose_spec (detRank_witness (towerMat hd T ω s)))

/-- Maximal nonzero minor determinant of `towerMat hd T ω s`. -/
@[expose] noncomputable def towerDet (s : Fin (d - 1)) : MvPolynomial (TowerVar d N) F :=
  ((towerMat hd T ω s).submatrix (towerI hd T ω s) (towerJ hd T ω s)).det

/-- Each tower determinant `towerDet hd T ω s` is nonzero. -/
theorem towerDet_ne_zero (s : Fin (d - 1)) : towerDet hd T ω s ≠ 0 :=
  Classical.choose_spec (Classical.choose_spec (detRank_witness (towerMat hd T ω s)))

/-- Fixed-point characterization: `towerY t` is the adjugate projection of `X (t, ·)`. -/
theorem towerY_eq_adjProj (t : Fin (d - 2)) :
    towerY hd T ω t = adjProj (towerMat hd T ω (stepOf hd t))
      (towerI hd T ω (stepOf hd t)) (towerJ hd T ω (stepOf hd t))
      (fun ν => MvPolynomial.X (t, ν)) := by
  have hmat : towerSliceMat hd T ω (towerPrefix hd T ω t.val) (stepOf hd t) =
      towerMat hd T ω (stepOf hd t) :=
    towerSliceMat_congr hd T ω fun t' ht' => (towerPrefix_eq_of_lt hd T ω (by omega) t' ht').symm
  rw [show towerY hd T ω t = towerPrefix hd T ω (t.val + 1) t from
    towerPrefix_eq_of_lt hd T ω (by omega) t (Nat.lt_succ_self t.val)]
  dsimp only [towerPrefix]
  simp only [t.isLt, ↓reduceDIte, Function.update_self]
  change (fun M => adjProj M (Classical.choose (detRank_witness M))
    (Classical.choose (Classical.choose_spec (detRank_witness M))) _) _ = _
  rw [hmat]
  rfl

private lemma vars_extendTensor_subset {σ : Type*} {V : Finset σ}
    {Z : Fin d → Fin N → MvPolynomial σ F} (hZ : ∀ m i, (Z m i).vars ⊆ V) :
    (extendTensor T Z).vars ⊆ V := by
  classical
  change extendTensor T Z ∈ varsSubalgebra (F := F) V
  rw [extendTensor_apply]
  exact Subalgebra.sum_mem _ fun idx _ =>
    mul_mem (Subalgebra.algebraMap_mem _ _) (Subalgebra.prod_mem _ fun m _ => hZ m (idx m))

/-- Variable support of `towerMat` and `towerY`. -/
theorem towerMat_and_Y_vars_subset :
    ∀ s : Fin (d - 1),
      (∀ i j, (towerMat hd T ω s i j).vars ⊆ varLt d N (s.val + 1)) ∧
      (∀ (ht : s.val < d - 2) (ν : Fin N),
        (towerY hd T ω ⟨s.val, ht⟩ ν).vars ⊆ varLt d N (s.val + 2)) := by
  classical
  rintro ⟨s, hs⟩
  dsimp only
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    have hmat_vars : ∀ i j, (towerMat hd T ω ⟨s, hs⟩ i j).vars ⊆ varLt d N (s + 1) := fun i j => by
      refine vars_extendTensor_subset T fun m ν => ?_
      simp only [towerSliceArgs]
      split_ifs with hm0 hms hlt
      · exact piSingle_one_mem_varsSubalgebra _ i ν
      · exact piSingle_one_mem_varsSubalgebra _ j ν
      · exact ((ih (m.val - 1) (by omega) (by omega)).2 (by omega) ν).trans (varLt_mono (by omega))
      · simp
    refine ⟨hmat_vars, fun ht ν => ?_⟩
    rw [congrFun (towerY_eq_adjProj hd T ω ⟨s, ht⟩) ν]
    refine vars_adjProj_subset (fun i j => (hmat_vars i j).trans (varLt_mono (by omega))) _ _
      (fun j => ?_) ν
    rw [MvPolynomial.vars_X, Finset.singleton_subset_iff, mem_varLt_iff]
    exact Nat.lt_succ_self (s + 1)

private lemma totalDegree_extendTensor_le {σ : Type*} (Z : Fin d → Fin N → MvPolynomial σ F)
    (b : Fin d → ℕ) (hb : ∀ m i, (Z m i).totalDegree ≤ b m) :
    (extendTensor T Z).totalDegree ≤ ∑ m : Fin d, b m := by
  rw [extendTensor_apply]
  simp_rw [MvPolynomial.algebraMap_eq]
  total_degree [hb]

/-- Total-degree bounds for `towerMat` and `towerY` when preceding non-initial ranks are `≤ A`. -/
theorem towerMat_and_Y_totalDegree_le (A : ℕ) :
    ∀ s : Fin (d - 1),
      (∀ t : Fin (d - 1), 1 ≤ t.val → t.val < s.val → towerRank hd T ω t ≤ A) →
      (∀ i j, (towerMat hd T ω s i j).totalDegree ≤ muSeq A (s.val + 1)) ∧
      ((s.val = 0 ∨ towerRank hd T ω s ≤ A) →
        ∀ (ht : s.val < d - 2) (ν : Fin N),
          (towerY hd T ω ⟨s.val, ht⟩ ν).totalDegree ≤ A * muSeq A (s.val + 1) + 1) := by
  rintro ⟨s, hs⟩
  dsimp only
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hrprev
    have hmat_deg : ∀ i j, (towerMat hd T ω ⟨s, hs⟩ i j).totalDegree ≤ muSeq A (s + 1) :=
      fun i j => by
      refine (totalDegree_extendTensor_le T _
        (fun m => if 1 ≤ m.val ∧ m.val < s + 1 then A * muSeq A m.val + 1 else 0)
        fun m ν => ?_).trans_eq ?_
      · set rhs := if 1 ≤ m.val ∧ m.val < s + 1 then A * muSeq A m.val + 1 else 0
        simp only [towerSliceArgs]
        split_ifs with hm0 hms hlt
        · simp only [Pi.single_apply]
          total_degree
        · simp only [Pi.single_apply]
          total_degree
        · simp only [rhs, show 1 ≤ m.val ∧ m.val < s + 1 by omega, and_self, ↓reduceIte]
          have hih := (ih (m.val - 1) (by omega) (by omega)
            (fun t ht1 htlt => hrprev t ht1 (by omega))).2
            (if hm1 : m.val = 1 then Or.inl (by omega)
              else Or.inr (hrprev ⟨m.val - 1, by omega⟩ (Nat.le_sub_one_of_lt (by omega))
                (Nat.sub_lt_right_of_lt_add (by omega) hlt)))
            (by omega) ν
          rwa [show m.val - 1 + 1 = m.val by omega] at hih
        · simp only [MvPolynomial.totalDegree_C, Nat.zero_le]
      · have hflt : (Finset.range d).filter (fun m => 1 ≤ m ∧ m < s + 1) =
            Finset.Ico 1 (s + 1) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          omega
        rw [Fin.sum_univ_eq_sum_range
            (fun m => if 1 ≤ m ∧ m < s + 1 then A * muSeq A m + 1 else 0) d,
          ← Finset.sum_filter, hflt]
        exact sum_Ico_A_mul_muSeq_add_one A (s + 1)
    refine ⟨hmat_deg, fun hrs ht ν => ?_⟩
    rw [congrFun (towerY_eq_adjProj hd T ω ⟨s, ht⟩) ν]
    refine (totalDegree_adjProj_le (v := fun j => MvPolynomial.X ((⟨s, ht⟩ : Fin (d - 2)), j))
      (d_v := 1) hmat_deg (towerI hd T ω (stepOf hd ⟨s, ht⟩)) (towerJ hd T ω (stepOf hd ⟨s, ht⟩))
      (fun _ => by total_degree) ν).trans (Nat.add_le_add_right ?_ 1)
    rcases hrs with rfl | hle
    · simp [muSeq]
    · exact Nat.mul_le_mul_right _ hle

/-- Total-degree bound for the product of the first `m` tower determinants. -/
theorem totalDegree_prod_towerDet_le (A m : ℕ) (hm : m ≤ d - 1)
    (hrank : ∀ t : Fin (d - 1), 1 ≤ t.val → t.val < m → towerRank hd T ω t ≤ A) :
    (∏ j : Fin m, towerDet hd T ω ⟨j.val, by omega⟩).totalDegree ≤
      ∑ t ∈ Finset.Ico 1 (m + 1), A * muSeq A t := by
  refine ((MvPolynomial.totalDegree_finsetProd _ _).trans
    (Finset.sum_le_sum (g := fun j : Fin m => A * muSeq A (j.val + 1)) fun j _ => ?_)).trans_eq ?_
  · have hdet := Cslib.ForMathlib.MvPolynomial.totalDegree_det_le
      ((towerMat hd T ω ⟨j.val, by omega⟩).submatrix
        (towerI hd T ω ⟨j.val, by omega⟩) (towerJ hd T ω ⟨j.val, by omega⟩))
      (muSeq A (j.val + 1))
      (fun _ _ => (towerMat_and_Y_totalDegree_le hd T ω A ⟨j.val, by omega⟩
        (fun t ht1 htlt => hrank t ht1 (lt_trans htlt j.isLt))).1 _ _)
    rw [Fintype.card_fin] at hdet
    refine hdet.trans ?_
    by_cases hj0 : j.val = 0
    · simp [hj0, muSeq]
    · exact Nat.mul_le_mul_right _
        (hrank ⟨j.val, by omega⟩ (Nat.one_le_iff_ne_zero.mpr hj0) j.isLt)
  · rw [Fin.sum_univ_eq_sum_range (fun j => A * muSeq A (j + 1)) m, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]

end Tower

end Cslib.Tensor.LargeField.Internal

end
