/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Data.MvPolynomial.SplitRank
import CslibFrontier.Tactic.NatDegree

/-!
# General-Width Strong Support Concentration and Equal-Rank Markov Lemma

This module provides reusable, general-width, all-characteristic foundations for support
concentration and matrix rank preservation (with no characteristic, perfection, or infinitude
assumption, and no `MvPowerSeries` / `AlgebraicClosure` / `ringKrullDim`):

1. **Strong `ℓ`-concentration** (`IsStronglyConcentrated`, `IsStronglyConcentratedMat`,
   `IsStronglyConcentratedVec`), dual characterization (`isStronglyConcentrated_iff_dual`),
   and invariance under arbitrary field extensions (`isStronglyConcentratedMat_iff_map`).
2. **Equal-Rank Markov Lemma** (`rank_list_prod_eq_of_adjacent`, `rank_list_prod_eq_iff_isChain`)
   for square matrices over any field.
3. **Uncoupled invertible prefix concentration** (`isStronglyConcentrated_invertible_prod`),
   proving strong `(D * w - 1)`-concentration for any `D × w` product `M₀ * ∏ A_t(x_{i_t})` with
   invertible `A_t(0)` and distinct variables `i_t`.
4. **Shift-freeze substitutions and predicates** (`shiftFreeze`, `shiftedFrozenInterval`,
   `shiftedFrozenPrefix`, `shiftedFrozenSuffix`, `PreservesAllPaddedRanks`, `HasStarProperty`).

## Main results

* `isStronglyConcentrated_iff_dual`: linear-functional duality over any field `K`.
* `rank_list_prod_eq_of_adjacent`, `rank_list_prod_eq_iff_isChain`: equal-rank Markov lemma and
  adjacent-pair chain equivalence for square matrices over any field.
* `isStronglyConcentrated_invertible_prod`: strong `(D * w - 1)`-concentration for invertible
  univariate matrix products over every field.
-/

public section

open scoped Polynomial BigOperators

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open Finset MvPolynomial

/-! ### §1. Strong `ℓ`-Concentration, Duality, and Field-Extension Descent -/

/-- Monomial coefficient matrix `m ↦ (M i j).coeff m`. -/
@[expose] def matCoeff {ι κ R : Type*} [CommSemiring R] {n : ℕ}
    (M : Matrix ι κ (MvPolynomial (Fin n) R)) (m : Fin n →₀ ℕ) : Matrix ι κ R :=
  M.map fun p => p.coeff m

/-- Monomial coefficient vector `m ↦ (v i).coeff m`. -/
@[expose] def vecCoeff {ι R : Type*} [CommSemiring R] {n : ℕ}
    (v : ι → MvPolynomial (Fin n) R) (m : Fin n →₀ ℕ) : ι → R := fun i => (v i).coeff m

/-- A family `f : (Fin n →₀ ℕ) → V` is *strongly `ℓ`-concentrated* over `K` if every `f m` lies
in the `K`-linear span of `{f τ : τ.support.card ≤ ℓ}`. -/
@[expose] def IsStronglyConcentrated (K : Type*) [Semiring K] {n : ℕ} {V : Type*}
    [AddCommMonoid V] [Module K V] (ℓ : ℕ) (f : (Fin n →₀ ℕ) → V) : Prop := ∀ m : Fin n →₀ ℕ,
    f m ∈ Submodule.span K {v : V | ∃ τ : Fin n →₀ ℕ, τ.support.card ≤ ℓ ∧ f τ = v}

/-- Strong `ℓ`-concentration for polynomial matrices. -/
@[expose] def IsStronglyConcentratedMat {K : Type*} [CommSemiring K] {ι κ : Type*} {n : ℕ}
    (ℓ : ℕ) (M : Matrix ι κ (MvPolynomial (Fin n) K)) : Prop :=
  IsStronglyConcentrated K ℓ (matCoeff M)

/-- Strong `ℓ`-concentration for polynomial vectors. -/
@[expose] def IsStronglyConcentratedVec {K : Type*} [CommSemiring K] {ι : Type*} {n : ℕ}
    (ℓ : ℕ) (v : ι → MvPolynomial (Fin n) K) : Prop := IsStronglyConcentrated K ℓ (vecCoeff v)

theorem isStronglyConcentrated_iff_span_eq {K : Type*} [Semiring K] {n : ℕ} {V : Type*}
    [AddCommMonoid V] [Module K V] {ℓ : ℕ} {f : (Fin n →₀ ℕ) → V} :
    IsStronglyConcentrated K ℓ f ↔ Submodule.span K (Set.range f) =
        Submodule.span K {v : V | ∃ τ : Fin n →₀ ℕ, τ.support.card ≤ ℓ ∧ f τ = v} :=
  ⟨fun h => le_antisymm (Submodule.span_le.2 fun _ ⟨m, hm⟩ => hm ▸ h m)
      (Submodule.span_mono fun _ ⟨τ, _, hτ⟩ => ⟨τ, hτ⟩),
    fun heq m => heq ▸ Submodule.subset_span ⟨m, rfl⟩⟩

theorem IsStronglyConcentrated.mono {K : Type*} [Semiring K] {n : ℕ} {V : Type*}
    [AddCommMonoid V] [Module K V] {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) {f : (Fin n →₀ ℕ) → V}
    (hf : IsStronglyConcentrated K ℓ₁ f) : IsStronglyConcentrated K ℓ₂ f := fun m => by
  refine Submodule.span_mono ?_ (hf m)
  rintro _ ⟨τ, hτ, hv⟩
  exact ⟨τ, hτ.trans h, hv⟩

/-- Strong `ℓ`-concentration is preserved under any semilinear map. -/
theorem IsStronglyConcentrated.map {K L : Type*} [Semiring K] [Semiring L] {σ : K →+* L}
    {n : ℕ} {V W : Type*} [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module L W]
    {ℓ : ℕ} {f : (Fin n →₀ ℕ) → V} (hf : IsStronglyConcentrated K ℓ f) (T : V →ₛₗ[σ] W) :
    IsStronglyConcentrated L ℓ (fun m => T (f m)) := fun m => by
  refine Submodule.span_induction (p := fun x _ => T x ∈ _) ?_
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun r _ _ hx => by rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx) (hf m)
  rintro _ ⟨τ, hτ, rfl⟩
  exact Submodule.subset_span ⟨τ, hτ, rfl⟩

theorem isStronglyConcentratedMat_zero {K : Type*} [CommSemiring K] {ι κ : Type*} {n : ℕ} (ℓ : ℕ) :
    IsStronglyConcentratedMat ℓ (0 : Matrix ι κ (MvPolynomial (Fin n) K)) := fun _ =>
  Submodule.zero_mem _

theorem isStronglyConcentratedVec_zero {K : Type*} [CommSemiring K] {ι : Type*} {n : ℕ} (ℓ : ℕ) :
    IsStronglyConcentratedVec ℓ (0 : ι → MvPolynomial (Fin n) K) := fun _ =>
  Submodule.zero_mem _

/-- Linear-functional duality over any division ring `K`: `f` is strongly `ℓ`-concentrated iff
every linear functional vanishing on all `f τ` with `τ.support.card ≤ ℓ` vanishes on every `f m`. -/
theorem isStronglyConcentrated_iff_dual {K : Type*} [DivisionRing K] {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] {ℓ : ℕ} {f : (Fin n →₀ ℕ) → V} :
    IsStronglyConcentrated K ℓ f ↔ ∀ Λ : V →ₗ[K] K,
        (∀ τ : Fin n →₀ ℕ, τ.support.card ≤ ℓ → Λ (f τ) = 0) → ∀ m : Fin n →₀ ℕ, Λ (f m) = 0 := by
  constructor
  · intro hf Λ hΛ m
    exact Submodule.span_induction (fun _ ⟨τ, hτ, hv⟩ => hv ▸ hΛ τ hτ) (map_zero Λ)
      (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun _ _ _ hx => by rw [map_smul, hx, smul_zero]) (hf m)
  · intro hdual m
    by_contra hnm
    obtain ⟨Λ, hΛm, hker⟩ := Submodule.exists_le_ker_of_notMem hnm
    exact hΛm (hdual Λ (fun τ hτ => hker (Submodule.subset_span ⟨τ, hτ, rfl⟩)) m)

theorem exists_dual_eq_one_vanishing {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) {v : V} (hv : v ∉ W) :
    ∃ φ : V →ₗ[K] K, (∀ w ∈ W, φ w = 0) ∧ φ v = 1 := by
  obtain ⟨Λ, hΛv, hker⟩ := Submodule.exists_le_ker_of_notMem hv
  exact ⟨(Λ v)⁻¹ • Λ, fun w hw => by
    simp only [LinearMap.smul_apply, LinearMap.mem_ker.mp (hker hw), smul_zero],
    inv_mul_cancel₀ hΛv⟩

/-- Apply a `K`-linear functional `Λ : Matrix ι κ K →ₗ[K] K` coefficientwise to a polynomial
matrix, yielding a scalar polynomial in `MvPolynomial (Fin n) K`. -/
@[expose] noncomputable def applyDualMat {K : Type*} [CommSemiring K] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ℕ}
    (Λ : Matrix ι κ K →ₗ[K] K) (M : Matrix ι κ (MvPolynomial (Fin n) K)) :
    MvPolynomial (Fin n) K := ∑ i : ι, ∑ j : κ, C (Λ (Matrix.single i j 1)) * M i j

theorem coeff_applyDualMat {K : Type*} [CommSemiring K] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ℕ}
    (Λ : Matrix ι κ K →ₗ[K] K) (M : Matrix ι κ (MvPolynomial (Fin n) K))
    (m : Fin n →₀ ℕ) :
    (applyDualMat Λ M).coeff m = Λ (matCoeff M m) := by
  have hdecomp : matCoeff M m =
      ∑ i : ι, ∑ j : κ, ((M i j).coeff m) • Matrix.single i j (1 : K) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (matCoeff M m)]
    simp only [matCoeff, Matrix.map_apply, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hdecomp, map_sum]
  simp_rw [map_sum, map_smul, smul_eq_mul]
  simp only [applyDualMat, coeff_sum, coeff_C_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem applyDualMat_smul {K : Type*} [CommSemiring K] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ℕ}
    (Λ : Matrix ι κ K →ₗ[K] K) (s : MvPolynomial (Fin n) K)
    (M : Matrix ι κ (MvPolynomial (Fin n) K)) :
    applyDualMat Λ (s • M) = s * applyDualMat Λ M := by
  simp only [applyDualMat, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem aeval_applyDualMat {K : Type*} [CommSemiring K] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ℕ}
    (Λ : Matrix ι κ K →ₗ[K] K) (σ : Fin n → MvPolynomial (Fin n) K)
    (M : Matrix ι κ (MvPolynomial (Fin n) K)) :
    MvPolynomial.aeval σ (applyDualMat Λ M) = applyDualMat Λ (M.map (MvPolynomial.aeval σ)) := by
  simp only [applyDualMat, map_sum, map_mul, aeval_C, algebraMap_eq, Matrix.map_apply]

/-- A nonzero linear functional `Λ` applied to a strongly `k`-concentrated polynomial matrix `M`
has a nonzero coefficient at some monomial of support cardinality at most `k`. -/
theorem exists_coeff_applyDualMat_ne_zero {K : Type*} [Field K] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n k : ℕ}
    {M : Matrix ι κ (MvPolynomial (Fin n) K)} (hconc : IsStronglyConcentratedMat k M)
    {Λ : Matrix ι κ K →ₗ[K] K} (hne : applyDualMat Λ M ≠ 0) :
    ∃ τ : Fin n →₀ ℕ, τ.support.card ≤ k ∧ (applyDualMat Λ M).coeff τ ≠ 0 := by
  by_contra hall
  push Not at hall
  refine hne (MvPolynomial.ext _ _ fun d => ?_)
  rw [show (0 : MvPolynomial (Fin n) K).coeff d = 0 from rfl, coeff_applyDualMat]
  exact (isStronglyConcentrated_iff_dual.mp hconc) Λ
    (fun τ hτ => by simpa only [coeff_applyDualMat] using hall τ hτ) d

/-- Strong `ℓ`-concentration of a polynomial matrix is invariant under arbitrary field extensions
`K → L` (enabling descent from `FractionRing K[X]` to finite and imperfect fields). -/
theorem isStronglyConcentratedMat_iff_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι κ : Type*} {n ℓ : ℕ} (M : Matrix ι κ (MvPolynomial (Fin n) K)) :
    IsStronglyConcentratedMat ℓ M ↔
      IsStronglyConcentratedMat ℓ (M.map (MvPolynomial.map (algebraMap K L))) := by
  classical
  have hmc : ∀ m, matCoeff (M.map (MvPolynomial.map (algebraMap K L))) m =
      (matCoeff M m).map (algebraMap K L) := fun m =>
    Matrix.ext fun i j => MvPolynomial.coeff_map (algebraMap K L) (M i j) m
  constructor
  · intro h
    let mapLin : Matrix ι κ K →ₛₗ[algebraMap K L] Matrix ι κ L :=
      { toFun := fun A => A.map (algebraMap K L)
        map_add' := fun _ _ => Matrix.map_add _ (map_add _) _ _
        map_smul' := fun r A => Matrix.ext fun i j => map_mul (algebraMap K L) r (A i j) }
    rw [IsStronglyConcentratedMat, show matCoeff (M.map (MvPolynomial.map (algebraMap K L))) =
      fun m => mapLin (matCoeff M m) from funext hmc]
    exact IsStronglyConcentrated.map h mapLin
  · intro h m
    obtain ⟨ρ, _, hρ1⟩ := exists_dual_eq_one_vanishing (⊥ : Submodule K L)
      (show (1 : L) ∉ (⊥ : Submodule K L) from one_ne_zero)
    have hρ_alg : ∀ x : K, ρ (algebraMap K L x) = x := fun x => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hρ1, smul_eq_mul, mul_one]
    obtain ⟨c, hc_supp, hc_sum⟩ := (Submodule.mem_span_set (R := L)).1 (h m)
    have hsum_eq : matCoeff M m = ∑ v ∈ c.support, ρ (c v) • v.map ρ := by
      ext i j
      have hij := congrFun (congrFun hc_sum.symm i) j
      simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matCoeff,
        Matrix.map_apply, MvPolynomial.coeff_map] at hij ⊢
      rw [← hρ_alg ((M i j).coeff m), hij, map_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨τ, _, rfl⟩ := hc_supp hv
      simp only [matCoeff, Matrix.map_apply, MvPolynomial.coeff_map, hρ_alg]
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [hsum_eq]
    refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ?_
    obtain ⟨τ, hτ, rfl⟩ := hc_supp hv
    exact Submodule.subset_span ⟨τ, hτ, Matrix.ext fun _ _ => by
      simp only [matCoeff, Matrix.map_apply, MvPolynomial.coeff_map, hρ_alg]⟩

/-- Strong `ℓ`-concentration of a polynomial vector descends along any field extension `K → L`. -/
theorem isStronglyConcentratedVec_of_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} {n ℓ : ℕ} {v : ι → MvPolynomial (Fin n) K}
    (h : IsStronglyConcentratedVec ℓ (fun i => MvPolynomial.map (algebraMap K L) (v i))) :
    IsStronglyConcentratedVec ℓ v := by
  let M : Matrix (Fin 1) ι (MvPolynomial (Fin n) K) := Matrix.of fun _ j => v j
  let toRow : (ι → L) →ₗ[L] Matrix (Fin 1) ι L :=
    { toFun := fun u => Matrix.of fun _ j => u j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let fromRow : Matrix (Fin 1) ι K →ₗ[K] (ι → K) :=
    { toFun := fun A j => A 0 j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact IsStronglyConcentrated.map
    ((isStronglyConcentratedMat_iff_map (L := L) M).2 (IsStronglyConcentrated.map h toRow)) fromRow

/-! ### §2. Equal-Rank Markov Lemma and Chain Equivalence -/

/-- **Equal-rank Markov lemma:** If a nonempty list `L` of square matrices over a field `K` has
every entry of rank `r` and every adjacent product of rank `r`, then `L.prod` has rank `r`, range
equal to `L[0]`, and kernel equal to `L[L.length - 1]`. -/
theorem rank_list_prod_eq_of_adjacent {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ} :
    ∀ (L : List (Matrix ι ι K)) (hne : L ≠ []), (∀ A ∈ L, A.rank = r) →
      (∀ (j : ℕ) (hj : j + 1 < L.length), (L[j] * L[j + 1]).rank = r) → L.prod.rank = r ∧
      LinearMap.range L.prod.mulVecLin =
        LinearMap.range (L[0]'(List.length_pos_of_ne_nil hne)).mulVecLin ∧
      LinearMap.ker L.prod.mulVecLin =
        LinearMap.ker (L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
          Nat.one_pos)).mulVecLin
  | [], hne, _, _ => absurd rfl hne
  | [A], _, hsingle, _ => by
    rw [List.prod_singleton]
    exact ⟨hsingle A (List.mem_singleton_self A), rfl, rfl⟩
  | A :: B :: rest, _, hsingle, hadj => by
    obtain ⟨hP_rank, hP_range, hP_ker⟩ :=
      rank_list_prod_eq_of_adjacent (B :: rest) (List.cons_ne_nil _ _)
        (fun M hM => hsingle M (List.mem_cons_of_mem A hM))
        (fun j hj => hadj (j + 1) (Nat.succ_lt_succ hj))
    have hA : A.rank = r := hsingle A List.mem_cons_self
    have hAB : (A * B).rank = r := hadj 0 (by simp)
    simp only [List.getElem_cons_zero] at hP_range
    have hAP_range : LinearMap.range (A * (B :: rest).prod).mulVecLin =
        LinearMap.range (A * B).mulVecLin := by
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.range_comp,
        LinearMap.range_comp, hP_range]
    have hAP_rank : (A * (B :: rest).prod).rank = r := by
      rw [← Matrix.finrank_range_mulVecLin, hAP_range, Matrix.finrank_range_mulVecLin]
      exact hAB
    have hrange_eq : LinearMap.range (A * (B :: rest).prod).mulVecLin =
        LinearMap.range A.mulVecLin := Submodule.eq_of_le_of_finrank_eq
        (Matrix.mulVecLin_mul A (B :: rest).prod ▸ LinearMap.range_comp_le_range _ _)
        (by rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, hAP_rank, hA])
    have hker_eq : LinearMap.ker (A * (B :: rest).prod).mulVecLin =
        LinearMap.ker (B :: rest).prod.mulVecLin := (Submodule.eq_of_le_of_finrank_eq
        (Matrix.mulVecLin_mul A (B :: rest).prod ▸ LinearMap.ker_le_ker_comp _ _)
        (by
          have h1 := LinearMap.finrank_range_add_finrank_ker (B :: rest).prod.mulVecLin
          have h2 := LinearMap.finrank_range_add_finrank_ker (A * (B :: rest).prod).mulVecLin
          rw [Matrix.finrank_range_mulVecLin, hP_rank] at h1
          rw [Matrix.finrank_range_mulVecLin, hAP_rank] at h2
          omega)).symm
    rw [List.prod_cons]
    refine ⟨hAP_rank, hrange_eq, ?_⟩
    rw [hker_eq, hP_ker]
    rfl

/-- **Equal-rank chain equivalence:** If a nonempty list `L` of square matrices over a field `K`
has every entry of rank `r`, then `L.prod` has rank `r` if and only if every adjacent product
`A * B` in `L` has rank `r`. -/
theorem rank_list_prod_eq_iff_isChain {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ} (L : List (Matrix ι ι K)) (hne : L ≠ [])
    (hsingle : ∀ A ∈ L, A.rank = r) :
    L.prod.rank = r ↔ L.IsChain (fun A B => (A * B).rank = r) := by
  constructor
  · intro hr
    refine List.isChain_iff_forall_rel_of_append_cons_cons.mpr fun A B P S heq => ?_
    subst L
    refine le_antisymm ((Matrix.rank_mul_le_left _ _).trans_eq (hsingle A (by simp))) ?_
    rw [← hr, List.prod_append, List.prod_cons, List.prod_cons, ← Matrix.mul_assoc A B]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
  · intro h
    exact (rank_list_prod_eq_of_adjacent L hne hsingle (List.isChain_iff_getElem.mp h)).1

/-! ### §3. Uncoupled Invertible Prefix Concentration (General Width `w`) -/

/-- Product of a list of variable-tagged univariate polynomial matrices. -/
@[expose] noncomputable def taggedProd {K : Type*} [CommSemiring K] {n w : ℕ}
    (U : List (Fin n × Matrix (Fin w) (Fin w) K[X])) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K) :=
  (U.map fun p => p.snd.map (Polynomial.aeval (X p.fst : MvPolynomial (Fin n) K))).prod

private theorem coeff_taggedProd_mul_layer {K : Type*} [Field K] {n D w : ℕ}
    (P : Matrix (Fin D) (Fin w) (MvPolynomial (Fin n) K)) (x : Fin n)
    (hsupp : ∀ i j, P i j ∈ MvPolynomial.supported K ({x}ᶜ : Set (Fin n)))
    (A : Matrix (Fin w) (Fin w) K[X]) (m : Fin n →₀ ℕ) :
    matCoeff (P * A.map (Polynomial.aeval (X x : MvPolynomial (Fin n) K))) m =
      matCoeff P (m.erase x) * A.map (fun q => q.coeff (m x)) := by
  classical
  refine Matrix.ext fun i j => ?_
  simp only [matCoeff, Matrix.map_apply, Matrix.mul_apply, coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (P i k), coeff_aeval_X_mul_of_mem_supported (by simp) _ (hsupp i k) m, mul_comm]

private theorem taggedProd_mem_supported {K : Type*} [CommSemiring K] {n w : ℕ}
    (x : Fin n) : ∀ (V : List (Fin n × Matrix (Fin w) (Fin w) K[X])), x ∉ V.map Prod.fst → ∀ a b,
        taggedProd V a b ∈ MvPolynomial.supported K ({x}ᶜ : Set (Fin n))
  | [], _, a, b => by
    rw [taggedProd, List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs <;> [exact one_mem _; exact zero_mem _]
  | p :: ps, hxp, a, b => by
    have hpx : p.fst ≠ x := fun h => hxp (by simp [h])
    rw [taggedProd, List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine sum_mem fun k _ => mul_mem ?_
      (taggedProd_mem_supported x ps (fun h => hxp (List.mem_cons_of_mem _ h)) k b)
    have hX : (X p.fst : MvPolynomial (Fin n) K) ∈ MvPolynomial.supported K ({x}ᶜ : Set (Fin n)) :=
      Algebra.subset_adjoin ⟨p.fst, hpx, rfl⟩
    rw [Matrix.map_apply, ← Subtype.coe_mk (X p.fst) hX, ← Polynomial.aeval_subalgebra_coe]
    exact Subtype.coe_prop _

/-- Strong `(D * w - 1)`-concentration for uncoupled unipotent univariate matrix products
`M₀ * ∏ U_t(X_{i_t})` with `U_t(0) = 1` and distinct variables `i_t`. -/
private theorem isStronglyConcentrated_unipotent_prod {K : Type*} [Field K] {n D w : ℕ}
    (M₀ : Matrix (Fin D) (Fin w) K) (hM₀ : M₀ ≠ 0)
    (U : List (Fin n × Matrix (Fin w) (Fin w) K[X]))
    (hnd : (U.map Prod.fst).Nodup)
    (hunit : ∀ p ∈ U, p.snd.map (Polynomial.eval 0) = 1) :
    IsStronglyConcentratedMat (D * w - 1) (M₀.map C * taggedProd U) := by
  classical
  let spanS (V : List (Fin n × Matrix (Fin w) (Fin w) K[X])) (S : Finset (Fin n)) :
      Submodule K (Matrix (Fin D) (Fin w) K) :=
    Submodule.span K
      {B | ∃ τ : Fin n →₀ ℕ, τ.support ⊆ S ∧ matCoeff (M₀.map C * taggedProd V) τ = B}
  have haux : ∀ (V : List (Fin n × Matrix (Fin w) (Fin w) K[X])),
      (V.map Prod.fst).Nodup → (∀ p ∈ V, p.snd.map (Polynomial.eval 0) = 1) →
      ∃ S : Finset (Fin n), (∀ x ∈ S, x ∈ V.map Prod.fst) ∧
        (∀ m : Fin n →₀ ℕ, matCoeff (M₀.map C * taggedProd V) m ∈ spanS V S) ∧
        S.card + 1 ≤ Module.finrank K (spanS V S) := by
    intro V
    induction V using List.reverseRecOn with
    | nil =>
      intro _ _
      refine ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), fun m => ?_, ?_⟩
      · by_cases hm : m = 0
        · exact hm ▸ Submodule.subset_span ⟨0, by simp, rfl⟩
        · exact (Matrix.ext fun i j => by simp [taggedProd, matCoeff, coeff_C, hm] :
            matCoeff (M₀.map C * taggedProd []) m = 0).symm ▸ Submodule.zero_mem _
      · rw [Finset.card_empty, zero_add]
        exact Module.finrank_pos_iff_exists_ne_zero.2
          ⟨⟨M₀, Submodule.subset_span ⟨0, by simp,
              Matrix.ext fun _ _ => by simp [taggedProd, matCoeff]⟩⟩,
            fun h => hM₀ (congrArg Subtype.val h)⟩
    | append_singleton V p ih =>
      obtain ⟨x, A⟩ := p
      intro hnd' hunit'
      rw [List.map_append, List.map_singleton, List.nodup_append] at hnd'
      obtain ⟨hndV, _, hdisj⟩ := hnd'
      have hx_not : x ∉ V.map Prod.fst := fun hx => hdisj x hx x (List.mem_singleton_self x) rfl
      have hA0 : A.map (fun q => q.coeff 0) = 1 := by
        simpa only [Polynomial.coeff_zero_eq_eval_zero] using
          hunit' (x, A) (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨S, hSV, hW_all, hScard⟩ := ih hndV (fun q hq => hunit' q (List.mem_append_left _ hq))
      have hxS : x ∉ S := fun hx => hx_not (hSV x hx)
      have hcoeff_eq : ∀ m : Fin n →₀ ℕ,
          matCoeff (M₀.map (C : K → MvPolynomial (Fin n) K) * taggedProd (V ++ [(x, A)])) m =
            matCoeff (M₀.map (C : K → MvPolynomial (Fin n) K) * taggedProd V) (m.erase x) *
              A.map (fun q => q.coeff (m x)) := fun m => by
        rw [show M₀.map (C : K → MvPolynomial (Fin n) K) * taggedProd (V ++ [(x, A)]) =
          (M₀.map (C : K → MvPolynomial (Fin n) K) * taggedProd V) *
          A.map (Polynomial.aeval (X x : MvPolynomial (Fin n) K)) by
            simp only [taggedProd, List.map_append, List.map_singleton, List.prod_append,
              List.prod_singleton, Matrix.mul_assoc]]
        exact coeff_taggedProd_mul_layer (M₀.map C * taggedProd V) x
          (fun i j => by
            rw [Matrix.mul_apply]
            exact sum_mem fun k _ => mul_mem ((MvPolynomial.supported K _).algebraMap_mem _)
              (taggedProd_mem_supported x V hx_not k j))
          A m
      have hcoeff_S : ∀ {τ : Fin n →₀ ℕ}, τ.support ⊆ S →
          matCoeff (M₀.map C * taggedProd (V ++ [(x, A)])) τ =
            matCoeff (M₀.map C * taggedProd V) τ := fun {τ} hτ => by
        have hτx : τ x = 0 := by_contra fun h => hxS (hτ (Finsupp.mem_support_iff.2 h))
        rw [hcoeff_eq, hτx, hA0, Matrix.mul_one, Finsupp.erase_of_notMem_support (by simp [hτx])]
      have hWS_eq : spanS (V ++ [(x, A)]) S = spanS V S := congrArg (Submodule.span K)
        (Set.ext fun _ => ⟨fun ⟨τ, hτ, hB⟩ => ⟨τ, hτ, hcoeff_S hτ ▸ hB⟩,
          fun ⟨τ, hτ, hB⟩ => ⟨τ, hτ, (hcoeff_S hτ).trans hB⟩⟩)
      have hall : ∀ m, matCoeff (M₀.map C * taggedProd (V ++ [(x, A)])) m ∈
          spanS (V ++ [(x, A)]) (insert x S) := fun m => by
        rw [hcoeff_eq]
        refine Submodule.span_induction ?_
          (by simpa only [Matrix.zero_mul] using Submodule.zero_mem _)
          (fun _ _ _ _ h1 h2 => by simpa only [Matrix.add_mul] using Submodule.add_mem _ h1 h2)
          (fun _ _ _ h1 => by simpa only [Matrix.smul_mul] using Submodule.smul_mem _ _ h1)
          (hW_all (m.erase x))
        rintro _ ⟨τ, hτ, rfl⟩
        have hτx : τ x = 0 := by_contra fun h => hxS (hτ (Finsupp.mem_support_iff.2 h))
        let τ' : Fin n →₀ ℕ := τ + Finsupp.single x (m x)
        refine Submodule.subset_span ⟨τ', Finsupp.support_add.trans (Finset.union_subset
          (hτ.trans (Finset.subset_insert x S))
          (Finsupp.support_single_subset.trans
            (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x S)))), ?_⟩
        rw [hcoeff_eq, show τ' x = m x by simp [τ', hτx], Finsupp.erase_add, Finsupp.erase_single,
          add_zero, Finsupp.erase_of_notMem_support (by simp [hτx])]
      by_cases hgrow : spanS (V ++ [(x, A)]) (insert x S) ≤ spanS (V ++ [(x, A)]) S
      · exact ⟨S, fun y hy => List.map_append .. ▸ List.mem_append_left _ (hSV y hy),
          fun m => hgrow (hall m), hWS_eq.symm ▸ hScard⟩
      · have hWS_le : spanS (V ++ [(x, A)]) S ≤ spanS (V ++ [(x, A)]) (insert x S) :=
          Submodule.span_mono fun _ ⟨τ, hτ, hB⟩ => ⟨τ, hτ.trans (Finset.subset_insert x S), hB⟩
        have hlt := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne hWS_le fun h => hgrow h.symm.le)
        refine ⟨insert x S, fun y hy => List.map_append .. ▸ (Finset.mem_insert.mp hy).elim
          (fun h => h ▸ List.mem_append_right _ (List.mem_singleton_self _))
          (fun h => List.mem_append_left _ (hSV y h)), hall, ?_⟩
        rw [hWS_eq] at hlt
        rw [Finset.card_insert_of_notMem hxS]
        omega
  obtain ⟨S, _, hWall, hScard⟩ := haux U hnd hunit
  have hfin : Module.finrank K (spanS U S) ≤ D * w := by
    simpa only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] using
      Submodule.finrank_le (spanS U S)
  intro m
  refine Submodule.span_mono ?_ (hWall m)
  rintro _ ⟨τ, hτ, hB⟩
  exact ⟨τ, (Finset.card_le_card hτ).trans (by omega), hB⟩

/-- Strong `(D * w - 1)`-concentration for any invertible-at-`0` univariate matrix product
`M₀ * ∏ A_t(X_{i_t})` via prefix conjugation `P_t = A_0(0) ⋯ A_{t-1}(0) ∈ GL_w(K)`. -/
theorem isStronglyConcentrated_invertible_prod {K : Type*} [Field K] {n D w : ℕ}
    (M₀ : Matrix (Fin D) (Fin w) K)
    (U : List (Fin n × Matrix (Fin w) (Fin w) K[X]))
    (hnd : (U.map Prod.fst).Nodup)
    (hinv : ∀ p ∈ U, IsUnit (p.snd.map (Polynomial.eval 0))) :
    IsStronglyConcentratedMat (D * w - 1) (M₀.map C * taggedProd U) := by
  by_cases hM₀ : M₀ = 0
  · subst hM₀
    rw [Matrix.map_zero _ (map_zero _), Matrix.zero_mul]
    exact isStronglyConcentratedMat_zero _
  have hconj : ∀ (L : List (Fin n × Matrix (Fin w) (Fin w) K[X]))
      (P : Matrix (Fin w) (Fin w) K), IsUnit P →
      (∀ p ∈ L, IsUnit (p.snd.map (Polynomial.eval 0))) →
      ∃ (V : List (Fin n × Matrix (Fin w) (Fin w) K[X])) (Q : Matrix (Fin w) (Fin w) K),
        V.map Prod.fst = L.map Prod.fst ∧ (∀ q ∈ V, q.snd.map (Polynomial.eval 0) = 1) ∧
        P.map C * taggedProd L = taggedProd V * Q.map C := by
    intro L
    induction L with
    | nil =>
      intro P _ _
      exact ⟨[], P, rfl, fun _ h => absurd h List.not_mem_nil, by simp [taggedProd]⟩
    | cons p rest ih =>
      obtain ⟨x, A⟩ := p
      intro P hP hL
      obtain ⟨uP', huP'⟩ := hP.mul (hL (x, A) List.mem_cons_self)
      let B : Matrix (Fin w) (Fin w) K[X] :=
        P.map Polynomial.C * A * (uP'⁻¹ : (Matrix (Fin w) (Fin w) K)ˣ).val.map Polynomial.C
      have hB0 : B.map (Polynomial.eval 0) = 1 := by
        change B.map (Polynomial.evalRingHom 0) = 1
        dsimp only [B]
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
        have hcomp : Polynomial.evalRingHom (0 : K) ∘ Polynomial.C = id :=
          funext fun r => Polynomial.eval_C
        rw [hcomp, Matrix.map_id, Matrix.map_id]
        exact (congrArg (· * (uP'⁻¹).val) huP'.symm).trans (Units.mul_inv uP')
      obtain ⟨V', Q, hVmap, hVunit, hVeq⟩ :=
        ih uP'.val uP'.isUnit (fun q hq => hL q (List.mem_cons_of_mem _ hq))
      refine ⟨(x, B) :: V', Q, by simp [hVmap],
        fun q hq => (List.mem_cons.1 hq).elim (· ▸ hB0) (hVunit q), ?_⟩
      have hmap : B.map (Polynomial.aeval (X x : MvPolynomial (Fin n) K)) =
          P.map C * A.map (Polynomial.aeval (X x : MvPolynomial (Fin n) K)) *
            (uP'⁻¹).val.map C := by
        simp only [B, Matrix.map_mul, Matrix.map_map, Function.comp_def, Polynomial.aeval_C,
          algebraMap_eq]
      have hmulC : (uP'⁻¹).val.map (C : K → MvPolynomial (Fin n) K) * uP'.val.map C = 1 := by
        rw [← Matrix.map_mul (f := (C : K →+* MvPolynomial (Fin n) K)), ← Units.val_mul,
          inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
      change P.map C * (A.map (Polynomial.aeval (X x)) * taggedProd rest) =
        (B.map (Polynomial.aeval (X x)) * taggedProd V') * Q.map C
      rw [← mul_assoc, show P.map C * A.map (Polynomial.aeval (X x)) =
        B.map (Polynomial.aeval (X x)) * uP'.val.map C by rw [hmap, mul_assoc, hmulC, mul_one],
        mul_assoc, hVeq, ← mul_assoc]
  obtain ⟨V, Q, hVmap, hVunit, hVeq⟩ := hconj U 1 isUnit_one hinv
  rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul] at hVeq
  have hmc : ∀ m, matCoeff (M₀.map (C : K → MvPolynomial (Fin n) K) * taggedProd U) m =
      matCoeff (M₀.map (C : K → MvPolynomial (Fin n) K) * taggedProd V) m * Q := fun m => by
    rw [hVeq, ← Matrix.mul_assoc]
    refine Matrix.ext fun i j => ?_
    rw [matCoeff, Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, coeff_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [matCoeff, Matrix.map_apply, Matrix.map_apply, mul_comm, coeff_C_mul, mul_comm]
  let mulQ : Matrix (Fin D) (Fin w) K →ₗ[K] Matrix (Fin D) (Fin w) K :=
    { toFun := (· * Q)
      map_add' := fun _ _ => Matrix.add_mul _ _ _
      map_smul' := fun _ _ => Matrix.smul_mul _ _ _ }
  rw [IsStronglyConcentratedMat,
    show matCoeff (M₀.map (C : K → MvPolynomial (Fin n) K) * taggedProd U) =
      fun m => mulQ (matCoeff (M₀.map (C : K → MvPolynomial (Fin n) K) * taggedProd V) m)
    from funext hmc]
  exact IsStronglyConcentrated.map
    (isStronglyConcentrated_unipotent_prod M₀ hM₀ V (hVmap ▸ hnd) hVunit) mulQ

/-! ### §4. Shift-Freeze Substitution & Rank-Preservation Predicates -/

/-- Substitution freezing `i ∈ F₀` to `a i` and shifting active `i ∉ F₀` to `X i + C (a i)`. -/
@[expose] noncomputable def shiftFreeze {K : Type*} [CommSemiring K] {n : ℕ}
    (a : Fin n → K) (F₀ : Finset (Fin n)) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun i => if i ∈ F₀ then C (a i) else X i + C (a i)

private theorem shiftFreeze_zero_empty_id {K : Type*} [CommSemiring K] {n : ℕ} :
    shiftFreeze (0 : Fin n → K) ∅ = AlgHom.id K (MvPolynomial (Fin n) K) :=
  MvPolynomial.algHom_ext fun _ => by simp [shiftFreeze]

/-- Shifted and frozen unpadded interval product `M_{[p, q)}(a + w)|_{w_{F₀} = 0}`. -/
@[expose] noncomputable def shiftedFrozenInterval {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n)) (p q : ℕ) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K) := (P.intervalProd p q).map (shiftFreeze a F₀)

theorem shiftedFrozenInterval_zero_empty {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a b : ℕ) :
    shiftedFrozenInterval P 0 ∅ a b = P.intervalProd a b :=
  Matrix.ext fun _ _ => by simp [shiftedFrozenInterval, shiftFreeze_zero_empty_id]

/-- Shifted and frozen prefix row vector `uᵀ M_{[0, b)}(a + w)|_{w_{F₀} = 0}`. -/
@[expose] noncomputable def shiftedFrozenPrefix {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n)) (b : ℕ) :
    Fin w → MvPolynomial (Fin n) K :=
  fun j => ∑ i : Fin w, C (P.leftVec i) * shiftedFrozenInterval P a F₀ 0 b i j

/-- Shifted and frozen suffix column vector `M_{[a₀, n)}(a + w)|_{w_{F₀} = 0} v`. -/
@[expose] noncomputable def shiftedFrozenSuffix {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n)) (a₀ : ℕ) :
    Fin w → MvPolynomial (Fin n) K :=
  fun i => ∑ j : Fin w, shiftedFrozenInterval P a F₀ a₀ n i j * C (P.rightVec j)

/-- Specialization point `a : Fin n → K` preserves the exact generic rank of every padded
interval `[p, q] ⊆ [0, n + 1]` of `P` over a field extension `K` of `F`. -/
@[expose] def PreservesAllPaddedRanks {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n d w : ℕ} (P : UnknownOrderROABP F n d w) (a : Fin n → K) : Prop :=
  ∀ p q : ℕ, p ≤ q → q ≤ n + 1 → ((P.paddedIntervalProd p q).map (MvPolynomial.aeval a)).rank =
      genericRank (P.paddedIntervalProd p q)

/-- Freezing-stable strong `ℓ`-concentration property `(*_ℓ)` across `c` width-`w` ROABPs. -/
@[expose] def HasStarProperty {K : Type*} [Field K] {n c d w : ℕ} (ℓ : ℕ)
    (Ps : Fin c → UnknownOrderROABP K n d w) : Prop :=
  ∀ (i : Fin c) (F₀ : Finset (Fin n)) (p q : ℕ), p ≤ q → q ≤ n →
    IsStronglyConcentratedMat ℓ (shiftedFrozenInterval (Ps i) 0 F₀ p q)

/-- Shift an `UnknownOrderROABP` by `a : Fin n → K`: layer `t` becomes `q(X + a_{π(t)})`. -/
@[expose] noncomputable def shiftROABP {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) : UnknownOrderROABP K n d w where
  order := P.order
  leftVec := P.leftVec
  rightVec := P.rightVec
  layer t := (P.layer t).map fun q => q.comp (Polynomial.X + Polynomial.C (a (P.order t)))
  layer_natDegree_le t i j := by
    have _ := P.layer_natDegree_le t i j
    nat_degree [Matrix.map_apply]

theorem shiftedFrozenInterval_shiftROABP_zero {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n)) (p q : ℕ) :
    shiftedFrozenInterval (shiftROABP P a) 0 F₀ p q = shiftedFrozenInterval P a F₀ p q := by
  simp only [shiftedFrozenInterval, UnknownOrderROABP.intervalProd, roabpProd,
    UnknownOrderROABP.layerByVar, shiftROABP]
  change RingHom.mapMatrix (shiftFreeze 0 F₀).toRingHom _ =
    RingHom.mapMatrix (shiftFreeze a F₀).toRingHom _
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun x _ => Matrix.ext fun i j => ?_)
  simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Equiv.apply_symm_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← Polynomial.aeval_algHom_apply,
    Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq,
    shiftFreeze, aeval_X, Pi.zero_apply, map_zero, add_zero]
  by_cases hx : x ∈ F₀ <;> simp [hx]

theorem evalPoly_shiftROABP {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) :
    (shiftROABP P a).evalPoly = shiftFreeze a ∅ P.evalPoly := by
  rw [UnknownOrderROABP.evalPoly, ← shiftedFrozenInterval_zero_empty,
    shiftedFrozenInterval_shiftROABP_zero, UnknownOrderROABP.evalPoly, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [shiftROABP, shiftedFrozenInterval]

/-- Univariate layer matrix with frozen coordinates collapsed to constants and active coordinates
shifted by `a`. -/
private noncomputable def shiftedLayerPoly {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n)) (t : Fin n) :
    Matrix (Fin w) (Fin w) K[X] := if P.order t ∈ F₀ then
    (P.layer t).map fun q => Polynomial.C (q.eval (a (P.order t)))
  else (P.layer t).map fun q => q.comp (Polynomial.X + Polynomial.C (a (P.order t)))

private theorem shiftedLayerPoly_eval_zero {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n)) (t : Fin n) :
    (shiftedLayerPoly P a F₀ t).map (Polynomial.eval 0) =
      (P.layer t).map (Polynomial.eval (a (P.order t))) := Matrix.ext fun _ _ => by
  unfold shiftedLayerPoly
  split_ifs <;> simp [Polynomial.eval_comp]

private noncomputable def shiftedTaggedList {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n)) (p q : ℕ) :
    List (Fin n × Matrix (Fin w) (Fin w) K[X]) :=
  ((List.finRange n).filter fun t => decide (p ≤ t.val ∧ t.val < q)).map
    fun t => (P.order t, shiftedLayerPoly P a F₀ t)

private theorem shiftedFrozenInterval_eq_taggedProd {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n)) (p q : ℕ) :
    shiftedFrozenInterval P a F₀ p q = taggedProd (shiftedTaggedList P a F₀ p q) := by
  simp only [shiftedFrozenInterval, UnknownOrderROABP.intervalProd, UnknownOrderROABP.sliceOrder,
    roabpProd, taggedProd, shiftedTaggedList, List.map_map]
  change RingHom.mapMatrix (shiftFreeze a F₀).toRingHom _ = _
  rw [map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun t _ => Matrix.ext fun i j => ?_)
  simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    UnknownOrderROABP.layerByVar, Equiv.symm_apply_apply, shiftedLayerPoly]
  split_ifs with hF
  · simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
      algebraMap_eq, ← Polynomial.aeval_algHom_apply, shiftFreeze, aeval_X, ite_eq_left hF]
    rw [← Polynomial.coe_aeval_eq_eval, ← algebraMap_eq]
    exact Polynomial.aeval_algHom_apply (Algebra.ofId K (MvPolynomial (Fin n) K)) _ _
  · simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← Polynomial.aeval_algHom_apply, Polynomial.aeval_comp, map_add, Polynomial.aeval_X,
      Polynomial.aeval_C, algebraMap_eq, shiftFreeze, aeval_X, ite_eq_right hF]

/-- Strong `(D * w - 1)`-concentration for `M₀ * shiftedFrozenInterval P a F₀ p₀ q₀` when
every layer in `[p₀, q₀)` evaluates to an invertible matrix at `a`. -/
theorem isStronglyConcentrated_shiftedFrozenInterval_of_isUnit {K : Type*} [Field K]
    {n d w D : ℕ} (M₀ : Matrix (Fin D) (Fin w) K) (P : UnknownOrderROABP K n d w)
    (a : Fin n → K) (F₀ : Finset (Fin n)) {p₀ q₀ : ℕ}
    (hinv : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t))))) :
    IsStronglyConcentratedMat (D * w - 1)
      (M₀.map (C : K → MvPolynomial (Fin n) K) * shiftedFrozenInterval P a F₀ p₀ q₀) := by
  rw [shiftedFrozenInterval_eq_taggedProd]
  refine isStronglyConcentrated_invertible_prod M₀ (shiftedTaggedList P a F₀ p₀ q₀) ?_ ?_
  · simp only [shiftedTaggedList, List.map_map]
    exact ((List.nodup_finRange n).filter _).map P.order.injective
  · intro p hp
    simp only [shiftedTaggedList, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hp
    obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hp
    rw [shiftedLayerPoly_eval_zero]
    exact hinv t ht1 ht2

theorem shiftedFrozenInterval_mul {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p m q : ℕ} (hpm : p ≤ m) (hmq : m ≤ q) :
    shiftedFrozenInterval P a F₀ p m * shiftedFrozenInterval P a F₀ m q =
      shiftedFrozenInterval P a F₀ p q := by
  rw [shiftedFrozenInterval, shiftedFrozenInterval, shiftedFrozenInterval, ← Matrix.map_mul,
    P.intervalProd_mul hpm hmq]

theorem eval_zero_shiftedFrozenInterval {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n)) (p q : ℕ) :
    (shiftedFrozenInterval P a F₀ p q).map (MvPolynomial.eval 0) =
      (P.intervalProd p q).map (MvPolynomial.eval a) := Matrix.ext fun i j => by
  have hcomp : (MvPolynomial.aeval (0 : Fin n → K)).comp (shiftFreeze a F₀) =
      MvPolynomial.aeval a := MvPolynomial.algHom_ext fun k => by
    simp only [AlgHom.comp_apply, shiftFreeze, aeval_X]
    split_ifs <;> simp
  exact congrArg (fun g : MvPolynomial (Fin n) K →ₐ[K] K => g (P.intervalProd p q i j)) hcomp

theorem shiftedFrozenInterval_coeff_zero_outside {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n)) (p q : ℕ)
    {x : Fin n} (hx : x ∈ F₀ ∨ (P.order.symm x).val < p ∨ q ≤ (P.order.symm x).val)
    (i j : Fin w) (m : Fin n →₀ ℕ)
    (hm : (shiftedFrozenInterval P a F₀ p q i j).coeff m ≠ 0) : m x = 0 := by
  have hsupp : shiftedFrozenInterval P a F₀ p q i j ∈
      MvPolynomial.supported K ({x}ᶜ : Set (Fin n)) := by
    refine MvPolynomial.aeval_mem_of_mem_supported
      (roabpProd_mem_supported
        (S := {v : Fin n | p ≤ (P.order.symm v).val ∧ (P.order.symm v).val < q})
        _ _ (fun v hv => (UnknownOrderROABP.mem_sliceOrder_iff P.order p q v).1 hv) i j) _
      fun v hv => ?_
    change (if v ∈ F₀ then C (a v) else X v + C (a v)) ∈ _
    split_ifs with hvF
    · exact (MvPolynomial.supported K _).algebraMap_mem _
    · refine add_mem (Algebra.subset_adjoin ⟨v, ?_, rfl⟩)
        ((MvPolynomial.supported K _).algebraMap_mem _)
      rintro rfl
      rcases hx with h1 | h2 | h3
      · exact hvF h1
      · exact not_lt.2 hv.1 h2
      · exact not_le.2 hv.2 h3
  by_contra hmx
  exact (MvPolynomial.mem_supported.1 hsupp (Finset.mem_coe.2
    ((MvPolynomial.mem_vars_iff_mem_support x).2
      ⟨m, mem_support_iff.2 hm, Finsupp.mem_support_iff.2 hmx⟩))) rfl

/-- Shared congruence helper: `aeval σ₁ f = aeval σ₂ f` whenever `σ₁` and `σ₂` agree on every
variable appearing in `f`. -/
theorem aeval_congr_of_coeff_zero {K : Type*} [CommSemiring K] {n : ℕ}
    {σ₁ σ₂ : Fin n → MvPolynomial (Fin n) K} {f : MvPolynomial (Fin n) K}
    (h : ∀ v, (∃ m, f.coeff m ≠ 0 ∧ m v ≠ 0) → σ₁ v = σ₂ v) :
    MvPolynomial.aeval σ₁ f = MvPolynomial.aeval σ₂ f :=
  MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ => by
    obtain ⟨m, hm, hmv⟩ := (MvPolynomial.mem_vars_iff_mem_support v).1 hv
    exact h v ⟨m, mem_support_iff.1 hm, Finsupp.mem_support_iff.1 hmv⟩) rfl

/-- Disjoint-support multiplication coefficient factorization: if `p` is supported on `P` and `q`
is supported outside `P`, then `(p * q).coeff m = p.coeff (m.filter P) * q.coeff (m.filter ¬P)`. -/
theorem coeff_mul_of_disjoint_pred {R σ : Type*} [CommSemiring R]
    (P : σ → Prop) [DecidablePred P] {p q : MvPolynomial σ R}
    (hp : ∀ d, p.coeff d ≠ 0 → ∀ v, d v ≠ 0 → P v)
    (hq : ∀ d, q.coeff d ≠ 0 → ∀ v, d v ≠ 0 → ¬ P v)
    (m : σ →₀ ℕ) :
    (p * q).coeff m = p.coeff (m.filter P) * q.coeff (m.filter fun v => ¬ P v) := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (m.filter P, m.filter fun v => ¬ P v)]
  · intro ⟨e₁, e₂⟩ he hne
    by_cases h1 : p.coeff e₁ = 0
    · rw [h1, zero_mul]
    · by_cases h2 : q.coeff e₂ = 0
      · rw [h2, mul_zero]
      · have hsum : e₁ + e₂ = m := Finset.mem_antidiagonal.mp he
        have he1 : e₁ = m.filter P := by
          rw [← hsum, Finsupp.filter_add, (Finsupp.filter_eq_self_iff P e₁).2 (hp e₁ h1),
            (Finsupp.filter_eq_zero_iff P e₂).2 fun v hv => by_contra fun h => hq e₂ h2 v h hv,
            add_zero]
        have he2 : e₂ = m.filter (fun v => ¬ P v) := by
          rw [← hsum, Finsupp.filter_add, (Finsupp.filter_eq_self_iff _ e₂).2 (hq e₂ h2),
            (Finsupp.filter_eq_zero_iff _ e₁).2 fun v hv => by_contra fun h => hv (hp e₁ h1 v h),
            zero_add]
        exact absurd (Prod.ext he1 he2) hne
  · exact fun h => absurd (Finset.mem_antidiagonal.mpr (Finsupp.filter_add_filter_not m P)) h

theorem shiftFreeze_inv_id {K : Type*} [CommRing K] {n : ℕ} (φ : Fin n → K) :
    (MvPolynomial.aeval fun v : Fin n => (X v : MvPolynomial (Fin n) K) - C (φ v)).comp
      (shiftFreeze φ ∅) = AlgHom.id K (MvPolynomial (Fin n) K) :=
  MvPolynomial.algHom_ext fun _ => by simp [shiftFreeze]

theorem shiftedFrozenInterval_coeff_support {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n)) (p q : ℕ)
    {i j : Fin w} {m : Fin n →₀ ℕ} (hm : (shiftedFrozenInterval P a F₀ p q i j).coeff m ≠ 0)
    {v : Fin n} (hv : v ∈ m.support) :
    v ∉ F₀ ∧ p ≤ (P.order.symm v).val ∧ (P.order.symm v).val < q := by
  have hmv := Finsupp.mem_support_iff.mp hv
  exact ⟨fun hF => hmv (shiftedFrozenInterval_coeff_zero_outside P a F₀ p q (Or.inl hF) i j m hm),
    by_contra fun h => hmv (shiftedFrozenInterval_coeff_zero_outside P a F₀ p q
      (Or.inr (Or.inl (not_le.mp h))) i j m hm),
    by_contra fun h => hmv (shiftedFrozenInterval_coeff_zero_outside P a F₀ p q
      (Or.inr (Or.inr (not_lt.mp h))) i j m hm)⟩

theorem intervalProd_coeff_support {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (p q : ℕ) {i j : Fin w} {m : Fin n →₀ ℕ}
    (hm : (P.intervalProd p q i j).coeff m ≠ 0) {v : Fin n} (hv : v ∈ m.support) :
    p ≤ (P.order.symm v).val ∧ (P.order.symm v).val < q :=
  (shiftedFrozenInterval_coeff_support P 0 ∅ p q
    (by rwa [shiftedFrozenInterval_zero_empty]) hv).right

end Cslib.Circuits.Arithmetic.SumROABPPit
