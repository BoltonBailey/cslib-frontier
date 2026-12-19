/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.SymbolicGW

import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Guruswami–Wang Linear System, Lower-Triangular Kernel, and Lagrange Extraction

Linear-system reduction from symbolic Guruswami–Wang interpolation under any ring homomorphism
`φ : MvPolynomial (Fin ℓ) F →+* K`, the shared lower-triangular kernel-finrank theorem over an
arbitrary field `K`, and Lagrange interpolation extraction into `canonicalList P u t`.

## Main definitions

* `Cslib.Code.FoldedRSProximityGaps.gwRowLinearMap`: linear map applying the `Igood` rows of a
  `k × k` matrix `L` to the first `k` coefficients of a polynomial.
* `Cslib.Code.FoldedRSProximityGaps.gwRowKer`: residual solution subspace
  `ker (gwRowLinearMap L Igood) ∩ degreeLT K k`.
* `Cslib.Code.FoldedRSProximityGaps.gwSymbolicMatrix`: lower-triangular symbolic coefficient
  matrix over `MvPolynomial (Fin ℓ) F`.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.natDegree_sum_fin_C_mul_X_pow_le`,
  `Cslib.Code.FoldedRSProximityGaps.mem_degreeLT_sum_C_mul_X_pow`,
  `Cslib.Code.FoldedRSProximityGaps.coeff_sum_fin_C_mul_X_pow`,
  `Cslib.Code.FoldedRSProximityGaps.coeff_sum_range_C_mul_X_pow`,
  `Cslib.Code.FoldedRSProximityGaps.coeff_sum_subtype_C_mul_X_pow`: degree and coefficient helpers
  for finite `C * X ^ i` polynomial sums.
* `Cslib.Code.FoldedRSProximityGaps.gw_symbolic_good_indices`: nonvanishing diagonal index set
  `Igood` of size `P.k - d` with `d ≤ gwDMax P.k r`.
* `Cslib.Code.FoldedRSProximityGaps.gw_good_lower_tri_kernel_finrank`: row linear independence
  and exact `finrank K (gwRowKer L Igood) = d` for any lower-triangular matrix `L` over a field
  `K` with nonzero diagonal on `Igood`.
* `Cslib.Code.FoldedRSProximityGaps.gw_linear_system_of_agree`: lower-triangular coefficient
  system satisfied by any agreeing polynomial under any specialization `φ : R_ℓ →+* K`.
* `Cslib.Code.FoldedRSProximityGaps.gw_lagrange_extract`: Lagrange extraction of
  `g ∈ canonicalList P u t` matching a Cramer specialization `fz`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial MvPolynomial Finset Matrix

/-! ### Polynomial-Sum Degree and Coefficient Helpers -/

/-- `natDegree` bound for a finite `Fin m`-indexed polynomial `∑ i, C (c i) * X ^ i`. -/
theorem natDegree_sum_fin_C_mul_X_pow_le {R : Type*} [CommSemiring R] {m : ℕ} (c : Fin m → R) :
    (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree ≤ m - 1 :=
  (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- Membership in `Polynomial.degreeLT K k` for any sum of `C (c i) * X ^ (idx i)`. -/
theorem mem_degreeLT_sum_C_mul_X_pow {K ι : Type*} [Field K] {k : ℕ}
    (s : Finset ι) (idx : ι → Fin k) (c : ι → K) :
    (∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ (idx i : ℕ)) ∈ Polynomial.degreeLT K k := by
  apply Submodule.sum_mem
  intro i _
  rw [Polynomial.mem_degreeLT]
  calc (Polynomial.C (c i) * Polynomial.X ^ (idx i : ℕ)).degree
      ≤ (Polynomial.C (c i)).degree + (Polynomial.X ^ (idx i : ℕ)).degree :=
        Polynomial.degree_mul_le _ _
    _ ≤ 0 + (idx i : ℕ) := by
        gcongr
        · exact Polynomial.degree_C_le
        · rw [Polynomial.degree_X_pow]
    _ < k := by
        rw [zero_add]
        exact_mod_cast (idx i).isLt

/-- Coefficient formula for a finite sum `∑ j ∈ s, C (c j) * X ^ (idx j)`. -/
private theorem coeff_sum_C_mul_X_pow_eq {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (idx : ι → ℕ) (c : ι → R) (n : ℕ) :
    (∑ j ∈ s, Polynomial.C (c j) * Polynomial.X ^ (idx j)).coeff n =
      ∑ j ∈ s, if idx j = n then c j else 0 := by
  change (Polynomial.lcoeff R n) (∑ j ∈ s, Polynomial.C (c j) * Polynomial.X ^ (idx j)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h1 h2 <;> simp_all

/-- Coefficient extraction for `∑ i : Fin m, C (c i) * X ^ i`. -/
theorem coeff_sum_fin_C_mul_X_pow {R : Type*} [CommSemiring R] {m : ℕ} (c : Fin m → R) (n : ℕ) :
    (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n =
      if h : n < m then c ⟨n, h⟩ else 0 := by
  rw [coeff_sum_C_mul_X_pow_eq]
  by_cases hn : n < m
  · simp only [hn, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨n, hn⟩ (fun i _ hne => by simp [Fin.val_ne_of_ne hne])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · simp only [hn, ↓reduceDIte]
    exact Finset.sum_eq_zero fun i _ => by simp [show (i : ℕ) ≠ n by omega]

/-- Coefficient extraction for `∑ m ∈ Finset.range M, C (c m) * X ^ m`. -/
theorem coeff_sum_range_C_mul_X_pow {R : Type*} [CommSemiring R] (M : ℕ) (c : ℕ → R) (n : ℕ) :
    (∑ m ∈ Finset.range M, Polynomial.C (c m) * Polynomial.X ^ m).coeff n =
      if n < M then c n else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun m => Polynomial.C (c m) * Polynomial.X ^ m) M,
    coeff_sum_fin_C_mul_X_pow]
  split_ifs <;> rfl

/-- Coefficient extraction for `∑ j : I, C (y j) * X ^ j` over a subset `I : Finset (Fin k)`. -/
theorem coeff_sum_subtype_C_mul_X_pow {R : Type*} [CommSemiring R] {k : ℕ}
    (I : Finset (Fin k)) (y : I → R) (u : Fin k) :
    (∑ j : I, Polynomial.C (y j) * Polynomial.X ^ (j.val : ℕ)).coeff (u : ℕ) =
      if h : u ∈ I then y ⟨u, h⟩ else 0 := by
  rw [coeff_sum_C_mul_X_pow_eq]
  by_cases hu : u ∈ I
  · simp only [hu, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨u, hu⟩
      (fun j _ hne => by
        simp [show (j.val : ℕ) ≠ (u : ℕ) from fun h => hne (Subtype.ext (Fin.ext h))])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · simp only [hu, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j _ => by
      simp [show (j.val : ℕ) ≠ (u : ℕ) from fun h => hu (Fin.ext h ▸ j.property)]

/-- Coefficient formula `(q.comp (C c * X)).coeff n = q.coeff n * c ^ n`. -/
private theorem coeff_comp_C_mul_X {K : Type*} [CommSemiring K] (q : K[X]) (c : K) (n : ℕ) :
    (q.comp (Polynomial.C c * Polynomial.X)).coeff n = q.coeff n * c ^ n := by
  induction q using Polynomial.induction_on' with
  | add p1 p2 h1 h2 =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, h1, h2, add_mul]
  | monomial m a =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : m = n <;> simp [h]

/-! ### Shared Lower-Triangular System and Residual Kernel -/

/-- Linear map applying the `Igood` rows of a `k × k` matrix `L` to the first `k` coefficients
of a polynomial `q ∈ K[X]`. -/
@[expose] noncomputable def gwRowLinearMap {K : Type*} [Field K] {k : ℕ}
    (L : Matrix (Fin k) (Fin k) K) (Igood : Finset (Fin k)) :
    K[X] →ₗ[K] (Igood → K) where
  toFun g i := ∑ u : Fin k, L i.val u * g.coeff (u : ℕ)
  map_add' g1 g2 := by
    ext i
    simp only [Pi.add_apply, Polynomial.coeff_add, mul_add, Finset.sum_add_distrib]
  map_smul' c g1 := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Polynomial.smul_eq_C_mul,
      Polynomial.coeff_C_mul, mul_left_comm, Finset.mul_sum]

/-- Residual solution subspace `ker (gwRowLinearMap L Igood) ∩ degreeLT K k` in `K[X]`. -/
@[expose] noncomputable def gwRowKer {K : Type*} [Field K] {k : ℕ}
    (L : Matrix (Fin k) (Fin k) K) (Igood : Finset (Fin k)) :
    Submodule K K[X] :=
  Submodule.comap (gwRowLinearMap L Igood) ⊥ ⊓ Polynomial.degreeLT K k

/-- Symbolic lower-triangular Guruswami–Wang coefficient matrix over `MvPolynomial (Fin ℓ) F`. -/
@[expose] noncomputable def gwSymbolicMatrix {F : Type*} [Field F] {ℓ r : ℕ}
    (P : FRSParams F) (a : Fin (r + 1) → ℕ → MvPolynomial (Fin ℓ) F) (e : ℕ) :
    Matrix (Fin P.k) (Fin P.k) (MvPolynomial (Fin ℓ) F) :=
  fun i u_idx =>
    if (u_idx : ℕ) ≤ (i : ℕ) then
      ∑ j : Fin r, a j.succ (e + (i : ℕ) - (u_idx : ℕ)) *
        MvPolynomial.C ((P.γ ^ (j : ℕ)) ^ (u_idx : ℕ))
    else 0

/-- Strict upper-triangular entries of `gwSymbolicMatrix` vanish. -/
theorem gwSymbolicMatrix_isLowerTriangular {F : Type*} [Field F] {ℓ r : ℕ}
    (P : FRSParams F) (a : Fin (r + 1) → ℕ → MvPolynomial (Fin ℓ) F) (e : ℕ)
    {i u : Fin P.k} (h : (i : ℕ) < (u : ℕ)) :
    gwSymbolicMatrix P a e i u = 0 := by
  have hnotle : ¬(u : ℕ) ≤ (i : ℕ) := by omega
  simp only [gwSymbolicMatrix, hnotle, ↓reduceIte]

/-- Entrywise total-degree bound for `gwSymbolicMatrix`. -/
theorem gwSymbolicMatrix_totalDegree_le {F : Type*} [Field F] {ℓ r dZ : ℕ}
    (P : FRSParams F) (a : Fin (r + 1) → ℕ → MvPolynomial (Fin ℓ) F) (e : ℕ)
    (ha_deg : ∀ j m, (a j m).totalDegree ≤ dZ) (i u : Fin P.k) :
    (gwSymbolicMatrix P a e i u).totalDegree ≤ dZ := by
  simp only [gwSymbolicMatrix]
  split_ifs with h
  · apply mvPoly_totalDegree_sum_le
    intro j _
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, add_zero]; exact ha_deg _ _)
  · simp

/-- In Subcase B (`∃ j : Fin r, a j.succ e ≠ 0`), extract the nonvanishing diagonal index set
`Igood` of `gwSymbolicMatrix P a e` with complementary size `d ≤ gwDMax P.k r`. -/
theorem gw_symbolic_good_indices {F : Type*} [Field F] {ℓ r : ℕ}
    (P : FRSParams F) (a : Fin (r + 1) → ℕ → MvPolynomial (Fin ℓ) F) (e : ℕ)
    (hsubB : ∃ j : Fin r, a j.succ e ≠ 0) :
    ∃ (Igood : Finset (Fin P.k)) (d : ℕ),
      Igood.card + d = P.k ∧ d ≤ gwDMax P.k r ∧
      ∀ i ∈ Igood, gwSymbolicMatrix P a e i i ≠ 0 := by
  classical
  let R := MvPolynomial (Fin ℓ) F
  let Bpoly : R[X] := ∑ j : Fin r, Polynomial.C (a j.succ e) * Polynomial.X ^ (j : ℕ)
  have hB_coeff : ∀ j : Fin r, Bpoly.coeff (j : ℕ) = a j.succ e := fun j => by
    simp only [Bpoly, coeff_sum_fin_C_mul_X_pow, j.isLt, ↓reduceDIte, Fin.eta]
  have hB_ne : Bpoly ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := hsubB
    have := hB_coeff j
    rw [h0, Polynomial.coeff_zero] at this
    exact hj this.symm
  have hB_deg : Bpoly.natDegree ≤ r - 1 := natDegree_sum_fin_C_mul_X_pow_le _
  have hLdiag : ∀ i : Fin P.k,
      gwSymbolicMatrix P a e i i = Bpoly.eval (MvPolynomial.C (P.γ ^ (i : ℕ))) := by
    intro i
    simp only [gwSymbolicMatrix, le_refl, ↓reduceIte, Bpoly, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    apply Finset.sum_congr rfl
    intro j _
    have hsub : e + (i : ℕ) - (i : ℕ) = e := by omega
    rw [hsub, ← map_pow, ← pow_mul, mul_comm (j : ℕ) (i : ℕ), pow_mul]
  let Ibad : Finset (Fin P.k) :=
    Finset.univ.filter (fun i : Fin P.k => Bpoly.eval (MvPolynomial.C (P.γ ^ (i : ℕ))) = 0)
  let Igood : Finset (Fin P.k) := Finset.univ \ Ibad
  let d := Ibad.card
  have hIgood_card : Igood.card + d = P.k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hle : Ibad.card ≤ P.k :=
      (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    omega
  have hd_le_dmax : d ≤ gwDMax P.k r := by
    unfold gwDMax
    apply le_min
    · have hinjC : Function.Injective (fun i : Fin P.k => (MvPolynomial.C (P.γ ^ (i : ℕ)) : R)) :=
        fun _ _ h => P.hpow (MvPolynomial.C_injective (Fin ℓ) F h)
      exact (Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hB_ne
        (Set.injOn_of_injective hinjC) fun _ hi => (Finset.mem_filter.mp hi).right).trans hB_deg
    · exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  refine ⟨Igood, d, hIgood_card, hd_le_dmax, fun i hi => ?_⟩
  rw [hLdiag i]
  have hnot : i ∉ Ibad := (Finset.mem_sdiff.mp hi).right
  simpa [Ibad] using hnot

/-- For any lower-triangular `k × k` matrix `L` over an arbitrary field `K` whose diagonal entries
on `Igood` are all nonzero, the `Igood` rows of `L` are linearly independent and the residual
polynomial kernel `gwRowKer L Igood` has `finrank K = d` (where `Igood.card + d = k`). -/
theorem gw_good_lower_tri_kernel_finrank {K : Type*} [Field K] {k d : ℕ}
    (L : Matrix (Fin k) (Fin k) K) (Igood : Finset (Fin k))
    (hIgood : Igood.card + d = k)
    (htri : ∀ i j : Fin k, (i : ℕ) < (j : ℕ) → L i j = 0)
    (hdiag : ∀ i ∈ Igood, L i i ≠ 0) :
    LinearIndependent K (fun i : Igood => fun u : Fin k => L i.val u) ∧
    Module.finrank K (gwRowKer L Igood) = d := by
  let Lsub : Matrix Igood Igood K := fun i j => L i.val j.val
  have hLsub_tri : Lsub.IsLowerTriangular := fun i j hij => htri i.val j.val hij
  have hLsub_det : Lsub.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular Lsub hLsub_tri]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdiag i.val i.property)
  have hli_rows : LinearIndependent K (fun i : Igood => fun u : Fin k => L i.val u) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : Lsubᵀ *ᵥ c = 0 := by
      funext j
      have hj := congr_fun hc j.val
      rw [Finset.sum_apply, Pi.zero_apply] at hj
      change ∑ i : Igood, Lsub i j * c i = 0
      rw [← hj]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply, smul_eq_mul, Lsub]
      ring
    have hdetT : Lsubᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hLsub_det
    exact fun i => congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul) i
  refine ⟨hli_rows, ?_⟩
  let φres : Polynomial.degreeLT K k →ₗ[K] (Igood → K) :=
    (gwRowLinearMap L Igood).comp (Polynomial.degreeLT K k).subtype
  have hdegLT := degreeLT_finiteDimensional K k
  have : FiniteDimensional K (Polynomial.degreeLT K k) := hdegLT.left
  have hφres_surj : LinearMap.range φres = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro b
    let y : Igood → K := Lsub⁻¹ *ᵥ b
    let g : K[X] := ∑ j : Igood, Polynomial.C (y j) * Polynomial.X ^ (j.val : ℕ)
    have hg_deg : g ∈ Polynomial.degreeLT K k :=
      mem_degreeLT_sum_C_mul_X_pow Finset.univ Subtype.val y
    refine ⟨⟨g, hg_deg⟩, ?_⟩
    funext i
    simp only [φres, gwRowLinearMap, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.coe_mk, AddHom.coe_mk, g, coeff_sum_subtype_C_mul_X_pow]
    have hsum_eq : ∑ u : Fin k, L i.val u * (if h : u ∈ Igood then y ⟨u, h⟩ else 0) =
        (Lsub *ᵥ y) i := by
      rw [← Finset.sum_subset (Finset.subset_univ Igood) (fun u _ hu => by simp [hu])]
      rw [← Finset.sum_attach Igood
        (fun u => L i.val u * if h : u ∈ Igood then y ⟨u, h⟩ else 0)]
      change ∑ j : Igood, L i.val j.val * (if h : j.val ∈ Igood then y ⟨j.val, h⟩ else 0) =
        ∑ j : Igood, Lsub i j * y j
      apply Finset.sum_congr rfl
      intro j _
      simp only [j.property, ↓reduceDIte, Lsub]
    rw [hsum_eq]
    have hinv : Lsub * Lsub⁻¹ = 1 := Matrix.mul_nonsing_inv Lsub (isUnit_iff_ne_zero.mpr hLsub_det)
    change (Lsub *ᵥ (Lsub⁻¹ *ᵥ b)) i = b i
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hker_dim : Module.finrank K (LinearMap.ker φres) = d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φres
    rw [hφres_surj, finrank_top, Module.finrank_pi, hdegLT.right] at hrn
    simp only [Fintype.card_coe] at hrn
    omega
  have hker_map :
      (LinearMap.ker φres).map (Polynomial.degreeLT K k).subtype = gwRowKer L Igood := by
    ext g
    simp only [gwRowKer, Submodule.mem_map, LinearMap.mem_ker, φres, LinearMap.coe_comp,
      Function.comp_apply, Submodule.coe_subtype, Submodule.mem_inf, Submodule.mem_comap,
      Submodule.mem_bot]
    constructor
    · rintro ⟨⟨x, hx⟩, hx0, rfl⟩
      exact ⟨hx0, hx⟩
    · rintro ⟨hg0, hg⟩
      exact ⟨⟨g, hg⟩, hg0, rfl⟩
  rw [← hker_map, Submodule.finrank_map_subtype_eq]
  exact hker_dim

/-! ### Linear-System Reduction, Lagrange Extraction, and Subcase B Setup -/

/-- Polynomial vanishing identity for any specialization `φ : MvPolynomial (Fin ℓ) F →+* K`
(applicable both for `K = F` and for `K = FractionRing (MvPolynomial (Fin ℓ) F)`). -/
theorem gw_linear_system_of_agree {F K : Type*} [Field F] [Field K] {ℓ p Δ r t : ℕ}
    (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (a : Fin (r + 1) → ℕ → MvPolynomial (Fin ℓ) F) (e : ℕ)
    (he_lt : e < gwD0 P.D.card P.k P.s r)
    (ha0_ge : ∀ m ≥ gwD0 P.D.card P.k P.s r, a 0 m = 0)
    (hasucc_ge : ∀ (j : Fin r) (m : ℕ), m ≥ gwD1 P.D.card P.k P.s r → a j.succ m = 0)
    (hid : ∀ (α : P.D) (τ : Fin (P.s - r + 1)),
      (∑ m ∈ Finset.range (gwD0 P.D.card P.k P.s r - e),
        a 0 (e + m) * MvPolynomial.C ((P.γ ^ (τ : ℕ) * (α : F)) ^ m)) +
      ∑ j : Fin r,
        (∑ m ∈ Finset.range (gwD1 P.D.card P.k P.s r - e),
          a j.succ (e + m) * MvPolynomial.C ((P.γ ^ (τ : ℕ) * (α : F)) ^ m)) *
          symWord P Φ u α ⟨(τ : ℕ) + (j : ℕ), by omega⟩ = 0)
    (φ : MvPolynomial (Fin ℓ) F →+* K)
    (hφC : Function.Injective (φ.comp MvPolynomial.C))
    (f : K[X]) (hf : f ∈ Polynomial.degreeLT K P.k)
    (S : Finset P.D) (hSt : t ≤ S.card)
    (hagr : ∀ α ∈ S, ∀ j : Fin P.s,
      f.eval (φ (MvPolynomial.C (P.γ ^ (j : ℕ) * (α : F)))) = φ (symWord P Φ u α j)) :
    (∀ i : Fin P.k,
      ∑ u_idx : Fin P.k,
        (if (u_idx : ℕ) ≤ (i : ℕ) then
          ∑ j : Fin r, φ (a j.succ (e + (i : ℕ) - (u_idx : ℕ))) *
            φ (MvPolynomial.C ((P.γ ^ (j : ℕ)) ^ (u_idx : ℕ)))
        else 0) * f.coeff (u_idx : ℕ) = -φ (a 0 (e + (i : ℕ)))) ∧
    ((∀ j : Fin r, a j.succ e = 0) → φ (a 0 e) = 0) := by
  classical
  let D1 := gwD1 P.D.card P.k P.s r
  let D0 := gwD0 P.D.card P.k P.s r
  obtain ⟨_hD1_pos, _hD0_ge_k, _hD1_le_D0, _⟩ := gw_params_arith P.hk hr1 hrs hkn
  let A0 : K[X] :=
    ∑ m ∈ Finset.range (D0 - e), Polynomial.C (φ (a 0 (e + m))) * Polynomial.X ^ m
  let Aj : Fin r → K[X] := fun j =>
    ∑ m ∈ Finset.range (D1 - e), Polynomial.C (φ (a j.succ (e + m))) * Polynomial.X ^ m
  let Ppoly : K[X] :=
    A0 + ∑ j : Fin r, Aj j *
      f.comp (Polynomial.C (φ (MvPolynomial.C (P.γ ^ (j : ℕ)))) * Polynomial.X)
  have hPpoly_deg : Ppoly ∈ Polynomial.degreeLT K D0 := by
    apply Submodule.add_mem
    · apply Submodule.sum_mem
      intro m hm
      rw [Polynomial.mem_degreeLT]
      have hmlt : m < D0 := by
        rw [Finset.mem_range] at hm
        omega
      calc (Polynomial.C (φ (a 0 (e + m))) * Polynomial.X ^ m).degree
          ≤ (Polynomial.C (φ (a 0 (e + m)))).degree + (Polynomial.X ^ m).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + (m : ℕ) := by
            gcongr
            · exact Polynomial.degree_C_le
            · rw [Polynomial.degree_X_pow]
        _ < D0 := by
            rw [zero_add]
            exact_mod_cast hmlt
    · apply Submodule.sum_mem
      intro j _
      by_cases hf0 : f = 0
      · simp [hf0]
      · by_cases hAj0 : Aj j = 0
        · simp [hAj0]
        · have hAj_lt : (Aj j).natDegree < D1 - e := by
            have hle : (Aj j).natDegree ≤ D1 - e - 1 := by
              rw [show Aj j = ∑ m : Fin (D1 - e),
                Polynomial.C (φ (a j.succ (e + (m : ℕ)))) * Polynomial.X ^ (m : ℕ) from
                (Fin.sum_univ_eq_sum_range _ _).symm]
              exact natDegree_sum_fin_C_mul_X_pow_le _
            have hpos_D1e : 0 < D1 - e := by
              by_contra h0
              push Not at h0
              have h0' : D1 - e = 0 := by omega
              simp [Aj, h0'] at hAj0
            omega
          have hf_lt : f.natDegree < P.k := by
            rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hf0] at hf
            exact_mod_cast hf
          have hcomp_le :
              (f.comp (Polynomial.C (φ (MvPolynomial.C (P.γ ^ (j : ℕ)))) * Polynomial.X)).natDegree
                ≤ f.natDegree := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro n hn
            rw [coeff_comp_C_mul_X, Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]
          rw [Polynomial.mem_degreeLT]
          by_cases hprod0 :
              Aj j * f.comp (Polynomial.C (φ (MvPolynomial.C (P.γ ^ (j : ℕ)))) * Polynomial.X) = 0
          · rw [hprod0, Polynomial.degree_zero]
            exact WithBot.bot_lt_coe _
          · rw [Polynomial.degree_eq_natDegree hprod0]
            have htot :
                (Aj j * f.comp
                  (Polynomial.C (φ (MvPolynomial.C (P.γ ^ (j : ℕ)))) * Polynomial.X)).natDegree
                  < D0 := by
              have h1 := Polynomial.natDegree_mul_le (p := Aj j)
                (q := f.comp (Polynomial.C (φ (MvPolynomial.C (P.γ ^ (j : ℕ)))) * Polynomial.X))
              have hD0_def : D0 = D1 + P.k - 1 := rfl
              omega
            exact_mod_cast htot
  have hPpoly_zero : Ppoly = 0 := by
    by_contra hne
    have hpts_inj : Function.Injective (fun q : P.D × Fin (P.s - r + 1) =>
        φ (MvPolynomial.C (P.γ ^ (q.snd : ℕ) * (q.fst : F)))) := by
      intro q1 q2 heq
      have hF : P.γ ^ (q1.snd : ℕ) * (q1.fst : F) = P.γ ^ (q2.snd : ℕ) * (q2.fst : F) := hφC heq
      have hinj :=
        P.horb (a₁ := (q1.fst, ⟨q1.snd.val, by omega⟩)) (a₂ := (q2.fst, ⟨q2.snd.val, by omega⟩)) hF
      exact Prod.ext (congr_arg (fun x : P.D × Fin P.s => x.fst) hinj)
        (Fin.ext (congr_arg (fun x : P.D × Fin P.s => (x.snd : ℕ)) hinj))
    have hcard_le : (S ×ˢ (Finset.univ : Finset (Fin (P.s - r + 1)))).card ≤ Ppoly.natDegree := by
      refine Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hne
        (Set.injOn_of_injective hpts_inj) fun ⟨α, τ⟩ hmem => ?_
      have hαS : α ∈ S := (Finset.mem_product.mp hmem).left
      have h1 := congr_arg φ (hid α τ)
      rw [map_zero, map_add, map_sum, map_sum] at h1
      have hA0_ev : A0.eval (φ (MvPolynomial.C (P.γ ^ (τ : ℕ) * (α : F)))) =
          ∑ m ∈ Finset.range (D0 - e),
            φ (a 0 (e + m) * MvPolynomial.C ((P.γ ^ (τ : ℕ) * (α : F)) ^ m)) := by
        simp only [A0, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow]
      have hAj_ev : ∀ j : Fin r,
          (Aj j * f.comp (Polynomial.C (φ (MvPolynomial.C (P.γ ^ (j : ℕ)))) * Polynomial.X)).eval
            (φ (MvPolynomial.C (P.γ ^ (τ : ℕ) * (α : F)))) =
          φ ((∑ m ∈ Finset.range (D1 - e),
              a j.succ (e + m) * MvPolynomial.C ((P.γ ^ (τ : ℕ) * (α : F)) ^ m)) *
            symWord P Φ u α ⟨(τ : ℕ) + (j : ℕ), by omega⟩) := by
        intro j
        rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, map_mul]
        rw [← map_mul MvPolynomial.C (P.γ ^ (τ : ℕ)) (α : F)]
        have harg2 : φ (MvPolynomial.C (P.γ ^ (j : ℕ))) *
            φ (MvPolynomial.C (P.γ ^ (τ : ℕ) * (α : F))) =
            φ (MvPolynomial.C (P.γ ^ ((τ : ℕ) + (j : ℕ)) * (α : F))) := by
          rw [← map_mul φ, ← map_mul MvPolynomial.C, ← mul_assoc, ← pow_add,
            add_comm (j : ℕ) (τ : ℕ)]
        rw [harg2, hagr α hαS ⟨(τ : ℕ) + (j : ℕ), by omega⟩]
        simp only [Aj, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, map_pow]
      simp only [Ppoly, Polynomial.eval_add, Polynomial.eval_finsetSum, hA0_ev]
      simp_rw [hAj_ev]
      exact h1
    have hdeg_lt : Ppoly.natDegree < D0 := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hne] at hPpoly_deg
      exact_mod_cast hPpoly_deg
    have hge_D0 : D0 ≤ (S ×ˢ (Finset.univ : Finset (Fin (P.s - r + 1)))).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
      exact htlo.trans (Nat.mul_le_mul_left _ hSt)
    omega
  have hA0_coeff : ∀ i : ℕ, A0.coeff i = φ (a 0 (e + i)) := by
    intro i
    simp only [A0, coeff_sum_range_C_mul_X_pow]
    split_ifs with hi
    · rfl
    · rw [ha0_ge (e + i) (by omega), map_zero]
  have hAj_coeff : ∀ (j : Fin r) (i : ℕ), (Aj j).coeff i = φ (a j.succ (e + i)) := by
    intro j i
    simp only [Aj, coeff_sum_range_C_mul_X_pow]
    split_ifs with hi
    · rfl
    · rw [hasucc_ge j (e + i) (by omega), map_zero]
  have hcomp_coeff : ∀ (q : K[X]) (j : Fin r) (n : ℕ),
      (q.comp (Polynomial.C (φ (MvPolynomial.C (P.γ ^ (j : ℕ)))) * Polynomial.X)).coeff n =
        q.coeff n * φ (MvPolynomial.C ((P.γ ^ (j : ℕ)) ^ n)) := by
    intro q j n
    rw [coeff_comp_C_mul_X, ← map_pow φ, ← map_pow MvPolynomial.C]
  refine ⟨?_, ?_⟩
  · intro i
    have hci := congr_arg (fun p : K[X] => p.coeff (i : ℕ)) hPpoly_zero
    rw [Polynomial.coeff_zero] at hci
    simp only [Ppoly, Polynomial.coeff_add] at hci
    change A0.coeff (i : ℕ) + (Polynomial.lcoeff K (i : ℕ)) (∑ j : Fin r, Aj j *
      f.comp (Polynomial.C (φ (MvPolynomial.C (P.γ ^ (j : ℕ)))) * Polynomial.X)) = 0 at hci
    rw [map_sum, hA0_coeff] at hci
    simp only [Polynomial.lcoeff_apply] at hci
    have hsum_eq :
        ∑ j : Fin r, (Aj j *
          f.comp (Polynomial.C (φ (MvPolynomial.C (P.γ ^ (j : ℕ)))) * Polynomial.X)).coeff (i : ℕ) =
        ∑ u_idx : Fin P.k,
          (if (u_idx : ℕ) ≤ (i : ℕ) then
            ∑ j : Fin r, φ (a j.succ (e + (i : ℕ) - (u_idx : ℕ))) *
              φ (MvPolynomial.C ((P.γ ^ (j : ℕ)) ^ (u_idx : ℕ)))
          else 0) * f.coeff (u_idx : ℕ) := by
      have hterm : ∀ j : Fin r,
          (Aj j * f.comp (Polynomial.C (φ (MvPolynomial.C (P.γ ^ (j : ℕ)))) * Polynomial.X)).coeff
            (i : ℕ) =
          ∑ u_idx : Fin P.k,
            if (u_idx : ℕ) ≤ (i : ℕ) then
              φ (a j.succ (e + (i : ℕ) - (u_idx : ℕ))) *
                φ (MvPolynomial.C ((P.γ ^ (j : ℕ)) ^ (u_idx : ℕ))) * f.coeff (u_idx : ℕ)
            else 0 := by
        intro j
        rw [Polynomial.coeff_mul, ← Finset.sum_filter]
        refine Finset.sum_bij (fun x hx => ⟨x.snd, by
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx; omega⟩) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro x1 hx1 x2 hx2 h
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx1 hx2
          have h2 : x1.snd = x2.snd := congr_arg Fin.val h
          exact Prod.ext (by omega) h2
        · intro u_idx hu
          have hle : (u_idx : ℕ) ≤ (i : ℕ) := (Finset.mem_filter.mp hu).right
          refine ⟨((i : ℕ) - (u_idx : ℕ), (u_idx : ℕ)),
            Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.sub_add_cancel hle), Fin.ext rfl⟩
        · intro x hx
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          rw [hAj_coeff j x.fst, hcomp_coeff f j x.snd]
          have hsub : e + (i : ℕ) - x.snd = e + x.fst := by omega
          rw [hsub]
          ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u_idx _
      by_cases hle : (u_idx : ℕ) ≤ (i : ℕ)
      · simp only [hle, ↓reduceIte, Finset.sum_mul]
      · simp only [hle, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    rw [hsum_eq] at hci
    exact eq_neg_of_add_eq_zero_right hci
  · intro hall
    have hc0 := congr_arg (fun p : K[X] => p.coeff 0) hPpoly_zero
    rw [Polynomial.coeff_zero] at hc0
    simp only [Ppoly, Polynomial.coeff_add] at hc0
    change A0.coeff 0 + (Polynomial.lcoeff K 0) (∑ j : Fin r, Aj j *
      f.comp (Polynomial.C (φ (MvPolynomial.C (P.γ ^ (j : ℕ)))) * Polynomial.X)) = 0 at hc0
    rw [map_sum, hA0_coeff, add_zero] at hc0
    have hsum0 : ∑ j : Fin r, (Polynomial.lcoeff K 0) (Aj j *
        f.comp (Polynomial.C (φ (MvPolynomial.C (P.γ ^ (j : ℕ)))) * Polynomial.X)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [Polynomial.lcoeff_apply, Polynomial.mul_coeff_zero, hAj_coeff, add_zero, hall j,
        map_zero, zero_mul]
    rwa [hsum0, add_zero] at hc0

/-- Lagrange interpolation on `P.k` points in `S × Fin P.s` extracts `g ∈ canonicalList P u t`
matching a specialization `fz`. -/
theorem gw_lagrange_extract {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ t : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (Q : MvPolynomial (Fin ℓ) F) (hQ_ne : Q ≠ 0)
    (Npoly : Polynomial (MvPolynomial (Fin ℓ) F))
    (hN_deg : Npoly.natDegree ≤ P.k - 1)
    (S : Finset P.D) (hSt : t ≤ S.card) (hk_le_sS : P.k ≤ P.s * S.card)
    (hS_eq : ∀ α ∈ S, ∀ j : Fin P.s,
      Npoly.eval (MvPolynomial.C (P.γ ^ (j : ℕ) * (α : F))) = Q * symWord P Φ u α j)
    (zstar : Fin ℓ → F) (hQz : MvPolynomial.eval zstar Q ≠ 0)
    (fz : F[X])
    (hspec : Polynomial.C (MvPolynomial.eval zstar Q) * fz = Npoly.map (MvPolynomial.eval zstar)) :
    ∃ g ∈ canonicalList P u t, evalPolyTuple Φ g zstar = fz := by
  let R := MvPolynomial (Fin ℓ) F
  have hcard_le : Fintype.card (Fin P.k) ≤ Fintype.card (S × Fin P.s) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
    exact hk_le_sS
  obtain ⟨ι, hι_inj⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  let β : Fin P.k → F := fun c => P.γ ^ ((ι c).snd : ℕ) * ((ι c).fst.val : F)
  have hβ_inj : Function.Injective β := by
    intro c1 c2 h
    have hinj :=
      P.horb (a₁ := ((ι c1).fst.val, (ι c1).snd)) (a₂ := ((ι c2).fst.val, (ι c2).snd)) h
    apply hι_inj
    exact Prod.ext (Subtype.ext (congr_arg (fun x : P.D × Fin P.s => x.fst) hinj))
      (congr_arg (fun x : P.D × Fin P.s => x.snd) hinj)
  let g : Fin (p + 1) → F[X] := fun b =>
    ∑ c : Fin P.k, Polynomial.C (u b (ι c).fst.val (ι c).snd) * Lagrange.basis Finset.univ β c
  have hg_deg : ∀ b : Fin (p + 1), g b ∈ Polynomial.degreeLT F P.k := by
    intro b
    apply Submodule.sum_mem
    intro c _
    rw [Polynomial.mem_degreeLT]
    have hdeg_L : (Lagrange.basis Finset.univ β c).degree = (P.k - 1 : ℕ) := by
      have h := Lagrange.degree_basis (s := Finset.univ) (v := β) (i := c)
        (fun _ _ _ _ hxy => hβ_inj hxy) (Finset.mem_univ c)
      simpa using h
    calc (Polynomial.C (u b (ι c).fst.val (ι c).snd) * Lagrange.basis Finset.univ β c).degree
        ≤ (Polynomial.C (u b (ι c).fst.val (ι c).snd)).degree +
            (Lagrange.basis Finset.univ β c).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (P.k - 1 : ℕ) := by
          rw [hdeg_L]
          gcongr
          exact Polynomial.degree_C_le
      _ < P.k := by
          rw [zero_add]
          exact_mod_cast (show P.k - 1 < P.k by have := P.hk; omega)
  have hg_eval_β : ∀ (b : Fin (p + 1)) (c : Fin P.k),
      (g b).eval (β c) = u b (ι c).fst.val (ι c).snd := by
    intro b c
    simp only [g, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single c]
    · rw [Lagrange.eval_basis_self (fun _ _ _ _ hxy => hβ_inj hxy) (Finset.mem_univ c), mul_one]
    · intro c' _ hne
      rw [Lagrange.eval_basis_of_ne hne (Finset.mem_univ c), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ c) h
  let Gpoly : R[X] := ∑ b : Fin (p + 1), Polynomial.C (Φ.φ b) * (g b).map MvPolynomial.C
  have hQG_eq_N : Polynomial.C Q * Gpoly = Npoly := by
    let Dpoly : R[X] := Polynomial.C Q * Gpoly - Npoly
    by_contra hne
    have hDne : Dpoly ≠ 0 := sub_ne_zero.mpr hne
    have hG_deg : Gpoly.natDegree ≤ P.k - 1 := by
      apply (Polynomial.natDegree_sum_le _ _).trans
      apply Finset.sup_le
      intro b _
      apply Polynomial.natDegree_mul_le.trans
      rw [Polynomial.natDegree_C, zero_add]
      apply Polynomial.natDegree_map_le.trans
      by_cases hgb0 : g b = 0
      · simp [hgb0]
      · have hm := hg_deg b
        rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hgb0] at hm
        have : (g b).natDegree < P.k := by exact_mod_cast hm
        omega
    have hQG_deg : (Polynomial.C Q * Gpoly).natDegree ≤ P.k - 1 := by
      apply Polynomial.natDegree_mul_le.trans
      rw [Polynomial.natDegree_C, zero_add]
      exact hG_deg
    have hD_deg_lt : Dpoly.natDegree < P.k := by
      have hle : Dpoly.natDegree ≤ P.k - 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hQG_deg hN_deg)
      have := P.hk
      omega
    have hinjC : Function.Injective (fun c : Fin P.k => (MvPolynomial.C (β c) : R)) :=
      fun _ _ h => hβ_inj (MvPolynomial.C_injective (Fin ℓ) F h)
    have hle : (Finset.univ : Finset (Fin P.k)).card ≤ Dpoly.natDegree := by
      refine Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hDne
        (Set.injOn_of_injective hinjC) fun c _ => ?_
      simp only [Dpoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      have hG_ev : Gpoly.eval (MvPolynomial.C (β c)) = symWord P Φ u (ι c).fst.val (ι c).snd := by
        simp only [Gpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_map_apply, hg_eval_β]
        rfl
      have hN_ev : Npoly.eval (MvPolynomial.C (β c)) =
          Q * symWord P Φ u (ι c).fst.val (ι c).snd :=
        hS_eq (ι c).fst.val (ι c).fst.property (ι c).snd
      rw [hG_ev, hN_ev, sub_self]
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hg_in_L : g ∈ canonicalList P u t := by
    refine ⟨hg_deg, ?_⟩
    have hS_sub : S ⊆ corrAgreeSet P u g := by
      intro α hαS
      rw [corrAgreeSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ α, ?_⟩
      have hall_j : ∀ j : Fin P.s, ∀ b : Fin (p + 1),
          (g b).eval (P.γ ^ (j : ℕ) * (α : F)) = u b α j := by
        intro j
        have hN_ev := hS_eq α hαS j
        have hQG_ev :=
          congr_arg (fun q : R[X] => q.eval (MvPolynomial.C (P.γ ^ (j : ℕ) * (α : F)))) hQG_eq_N
        rw [Polynomial.eval_mul, Polynomial.eval_C, hN_ev] at hQG_ev
        have hG_eq : Gpoly.eval (MvPolynomial.C (P.γ ^ (j : ℕ) * (α : F))) =
            symWord P Φ u α j :=
          mul_left_cancel₀ hQ_ne hQG_ev
        have hlin0 : ∑ b : Fin (p + 1),
            ((g b).eval (P.γ ^ (j : ℕ) * (α : F)) - u b α j) • Φ.φ b = 0 := by
          have hG_exp : Gpoly.eval (MvPolynomial.C (P.γ ^ (j : ℕ) * (α : F))) =
              ∑ b : Fin (p + 1), Φ.φ b * MvPolynomial.C ((g b).eval (P.γ ^ (j : ℕ) * (α : F))) := by
            simp only [Gpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_map_apply]
          rw [hG_exp, symWord] at hG_eq
          have hsub := sub_eq_zero.mpr hG_eq
          rw [← Finset.sum_sub_distrib] at hsub
          rw [← hsub]
          apply Finset.sum_congr rfl
          intro b _
          rw [MvPolynomial.smul_eq_C_mul, map_sub]
          ring
        intro b
        exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp Φ.lindep) _ hlin0 b)
      intro b
      funext j
      exact hall_j j b
    exact hSt.trans (Finset.card_le_card hS_sub)
  refine ⟨g, hg_in_L, ?_⟩
  have hmap_QG := congr_arg (Polynomial.map (MvPolynomial.eval zstar)) hQG_eq_N
  rw [Polynomial.map_mul, Polynomial.map_C] at hmap_QG
  have hG_map : Gpoly.map (MvPolynomial.eval zstar) = evalPolyTuple Φ g zstar := by
    simp only [Gpoly, evalPolyTuple, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    rw [Polynomial.map_map]
    have hcomp : (MvPolynomial.eval zstar).comp MvPolynomial.C = RingHom.id F := by
      ext x
      simp
    rw [hcomp, Polynomial.map_id]
  rw [hG_map, ← hspec] at hmap_QG
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hQz) hmap_QG

end Cslib.Code.FoldedRSProximityGaps
