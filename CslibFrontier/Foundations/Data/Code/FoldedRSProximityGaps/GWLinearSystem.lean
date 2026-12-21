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

import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount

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
    (∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ (idx i : ℕ)) ∈ Polynomial.degreeLT K k :=
  Submodule.sum_mem _ fun i _ => mem_degreeLT.2 <|
    (degree_C_mul_X_pow_le (idx i : ℕ) (c i)).trans_lt (by exact_mod_cast (idx i).isLt)

/-- Coefficient formula for a finite sum `∑ j ∈ s, C (c j) * X ^ (idx j)`. -/
private theorem coeff_sum_C_mul_X_pow_eq {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (idx : ι → ℕ) (c : ι → R) (n : ℕ) :
    (∑ j ∈ s, Polynomial.C (c j) * Polynomial.X ^ (idx j)).coeff n =
      ∑ j ∈ s, if idx j = n then c j else 0 := by
  simp [Polynomial.coeff_X_pow, eq_comm]

/-- Coefficient extraction for `∑ i : Fin m, C (c i) * X ^ i`. -/
theorem coeff_sum_fin_C_mul_X_pow {R : Type*} [CommSemiring R] {m : ℕ} (c : Fin m → R) (n : ℕ) :
    (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n =
      if h : n < m then c ⟨n, h⟩ else 0 := by
  rw [coeff_sum_C_mul_X_pow_eq]
  split_ifs with hn
  · rw [sum_eq_single ⟨n, hn⟩ (fun i _ hne => by simp [Fin.val_ne_of_ne hne]) (by simp)]
    simp
  · exact sum_eq_zero fun i _ => by simp [show (i : ℕ) ≠ n by omega]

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
  split_ifs with hu
  · rw [sum_eq_single ⟨u, hu⟩ (fun j _ hne => by
      simp [show (j.val : ℕ) ≠ (u : ℕ) from fun h => hne (Subtype.ext (Fin.ext h))]) (by simp)]
    simp
  · exact sum_eq_zero fun j _ => by
      simp [show (j.val : ℕ) ≠ (u : ℕ) from fun h => hu (Fin.ext h ▸ j.property)]

/-- Coefficient formula `(q.comp (C c * X)).coeff n = q.coeff n * c ^ n`. -/
private theorem coeff_comp_C_mul_X {K : Type*} [CommSemiring K] (q : K[X]) (c : K) (n : ℕ) :
    (q.comp (Polynomial.C c * Polynomial.X)).coeff n = q.coeff n * c ^ n := by
  induction q using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => simp [add_comp, h1, h2, add_mul]
  | monomial m a =>
    rw [monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.C_mul_X_pow_eq_monomial]
    by_cases h : m = n <;> simp [Polynomial.coeff_monomial, h]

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
  simp [gwSymbolicMatrix, not_le.2 h]

/-- Entrywise total-degree bound for `gwSymbolicMatrix`. -/
theorem gwSymbolicMatrix_totalDegree_le {F : Type*} [Field F] {ℓ r dZ : ℕ}
    (P : FRSParams F) (a : Fin (r + 1) → ℕ → MvPolynomial (Fin ℓ) F) (e : ℕ)
    (ha_deg : ∀ j m, (a j m).totalDegree ≤ dZ) (i u : Fin P.k) :
    (gwSymbolicMatrix P a e i u).totalDegree ≤ dZ := by
  simp only [gwSymbolicMatrix]
  split_ifs
  · exact mvPoly_totalDegree_sum_le _ _ _ fun j _ =>
      (totalDegree_mul _ _).trans <| by
        rw [MvPolynomial.totalDegree_C, add_zero]
        exact ha_deg _ _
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
  let Bpoly : (MvPolynomial (Fin ℓ) F)[X] :=
    ∑ j : Fin r, Polynomial.C (a j.succ e) * Polynomial.X ^ (j : ℕ)
  have hB_ne : Bpoly ≠ 0 := fun h0 => by
    obtain ⟨j, hj⟩ := hsubB
    have h := congrArg (·.coeff (j : ℕ)) h0
    simp only [Bpoly, coeff_sum_fin_C_mul_X_pow, j.isLt, ↓reduceDIte, Fin.eta, coeff_zero] at h
    exact hj h
  have hLdiag (i : Fin P.k) :
      gwSymbolicMatrix P a e i i = Bpoly.eval (MvPolynomial.C (P.γ ^ (i : ℕ))) := by
    simp only [gwSymbolicMatrix, le_refl, ↓reduceIte, Bpoly, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      add_tsub_cancel_right]
    exact sum_congr rfl fun j _ => by rw [← map_pow, ← pow_mul, mul_comm (j : ℕ), pow_mul]
  let Ibad := univ.filter fun i : Fin P.k => Bpoly.eval (MvPolynomial.C (P.γ ^ (i : ℕ))) = 0
  refine ⟨univ \ Ibad, Ibad.card, ?_, le_min ?_ (by simpa using card_le_univ Ibad), fun i hi => ?_⟩
  · have := card_le_univ Ibad
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin] at *
    omega
  · exact (Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hB_ne
      (Set.injOn_of_injective fun _ _ h => P.hpow (MvPolynomial.C_injective (Fin ℓ) F h))
      fun _ hi => (mem_filter.1 hi).2).trans (natDegree_sum_fin_C_mul_X_pow_le _)
  · rw [hLdiag i]
    simpa [Ibad] using (mem_sdiff.1 hi).2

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
  have hLsub_det : Lsub.det ≠ 0 := by
    rw [det_of_isLowerTriangular Lsub fun i j hij => htri i.val j.val hij]
    exact prod_ne_zero_iff.2 fun i _ => hdiag i.val i.property
  refine ⟨Fintype.linearIndependent_iff.2 fun c hc => congrFun <|
    eq_zero_of_mulVec_eq_zero (by rwa [det_transpose]) <| funext fun j => by
      change ∑ i : Igood, L i.val j.val * c i = 0
      simpa [mul_comm] using congrFun hc j.val, ?_⟩
  let φres : degreeLT K k →ₗ[K] (Igood → K) := (gwRowLinearMap L Igood).comp (degreeLT K k).subtype
  have hdegLT := degreeLT_finiteDimensional K k
  have : FiniteDimensional K (degreeLT K k) := hdegLT.1
  have hsurj : LinearMap.range φres = ⊤ := Submodule.eq_top_iff'.2 fun b => by
    let y : Igood → K := Lsub⁻¹ *ᵥ b
    refine ⟨⟨∑ j : Igood, Polynomial.C (y j) * Polynomial.X ^ (j.val : ℕ),
      mem_degreeLT_sum_C_mul_X_pow univ Subtype.val y⟩, funext fun i => ?_⟩
    simp only [φres, gwRowLinearMap, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.coe_mk, AddHom.coe_mk, coeff_sum_subtype_C_mul_X_pow]
    have hsum : ∑ u : Fin k, L i.val u * (if h : u ∈ Igood then y ⟨u, h⟩ else 0) =
        (Lsub *ᵥ y) i := by
      rw [← sum_subset (subset_univ Igood) (fun u _ hu => by simp [hu]), ← sum_attach Igood]
      exact sum_congr rfl fun j _ => by simp [j.property, Lsub]
    rw [hsum, mulVec_mulVec, mul_nonsing_inv Lsub (isUnit_iff_ne_zero.2 hLsub_det), one_mulVec]
  have hrn := LinearMap.finrank_range_add_finrank_ker φres
  rw [hsurj, finrank_top, Module.finrank_pi, Fintype.card_coe, hdegLT.2] at hrn
  have hmap : (LinearMap.ker φres).map (degreeLT K k).subtype = gwRowKer L Igood :=
    Submodule.ext fun g => by simp [gwRowKer, φres, and_comm]
  rw [← hmap, Submodule.finrank_map_subtype_eq]
  omega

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
  obtain ⟨hD1_pos, _, _, _⟩ := gw_params_arith P.hk hr1 hrs hkn
  let A0 : K[X] := ∑ m ∈ range (D0 - e), Polynomial.C (φ (a 0 (e + m))) * Polynomial.X ^ m
  let Aj (j : Fin r) : K[X] :=
    ∑ m ∈ range (D1 - e), Polynomial.C (φ (a j.succ (e + m))) * Polynomial.X ^ m
  let fj (j : Fin r) : K[X] :=
    f.comp (Polynomial.C (φ (MvPolynomial.C (P.γ ^ (j : ℕ)))) * Polynomial.X)
  let Ppoly : K[X] := A0 + ∑ j : Fin r, Aj j * fj j
  have hPpoly_deg : Ppoly ∈ degreeLT K D0 := Submodule.add_mem _
    (Submodule.sum_mem _ fun m hm => mem_degreeLT.2 <| (degree_C_mul_X_pow_le m _).trans_lt <|
      Nat.cast_lt.2 ((Nat.lt_add_right e (mem_range.1 hm)).trans_eq (Nat.sub_add_cancel he_lt.le)))
    (Submodule.sum_mem _ fun j _ => mem_degreeLT.2 <| by
      have hcomp : (fj j).degree < P.k := (degree_lt_iff_coeff_zero _ _).2 fun n hn => by
        rw [coeff_comp_C_mul_X, (degree_lt_iff_coeff_zero _ _).1 (mem_degreeLT.1 hf) n hn, zero_mul]
      have hAj : (Aj j).degree ≤ ↑(D1 - 1) := (degree_sum_le _ _).trans <| Finset.sup_le fun m hm =>
        (degree_C_mul_X_pow_le m _).trans <|
          Nat.cast_le.2 (Nat.le_sub_one_of_lt ((mem_range.1 hm).trans_le (Nat.sub_le _ _)))
      have hD0_eq : D0 = P.k + (D1 - 1) := by
        change D1 + P.k - 1 = _
        omega
      rw [mul_comm, hD0_eq]
      exact degree_mul_lt_add_of_lt_of_le hcomp hAj)
  have hPpoly_zero : Ppoly = 0 := by_contra fun hne => by
    let xpt (α : P.D) (k : ℕ) : K := φ (MvPolynomial.C (P.γ ^ k * (α : F)))
    have hpts_inj : Function.Injective (fun q : P.D × Fin (P.s - r + 1) => xpt q.1 q.2) :=
      fun q1 q2 heq => by
        have hinj := P.horb (a₁ := (q1.1, ⟨q1.2.val, by omega⟩))
          (a₂ := (q2.1, ⟨q2.2.val, by omega⟩)) (hφC heq)
        exact Prod.ext (congrArg (fun x : P.D × Fin P.s => x.1) hinj)
          (Fin.ext (congrArg (fun x : P.D × Fin P.s => (x.2 : ℕ)) hinj))
    have hcard_le : (S ×ˢ (univ : Finset (Fin (P.s - r + 1)))).card ≤ Ppoly.natDegree := by
      refine Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hne
        (Set.injOn_of_injective hpts_inj) fun ⟨α, τ⟩ hmem => ?_
      rw [← map_zero φ, ← hid α τ]
      have harg (j : Fin r) : φ (MvPolynomial.C (P.γ ^ (j : ℕ))) * xpt α τ =
          xpt α ((τ : ℕ) + (j : ℕ)) := by
        simp only [xpt, ← map_mul φ, ← map_mul MvPolynomial.C, ← mul_assoc, ← pow_add,
          add_comm (j : ℕ)]
      simp only [Ppoly, A0, Aj, fj, Polynomial.eval_add, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, harg]
      simp_rw [show ∀ j : Fin r, f.eval (xpt α ((τ : ℕ) + (j : ℕ))) =
          φ (symWord P Φ u α ⟨(τ : ℕ) + (j : ℕ), by omega⟩) from
        fun j => hagr α (mem_product.1 hmem).1 ⟨(τ : ℕ) + (j : ℕ), by omega⟩]
      simp only [xpt, map_add, map_sum, map_mul, map_pow]
      rfl
    have hdeg_lt : Ppoly.natDegree < D0 :=
      (natDegree_lt_iff_degree_lt hne).2 (mem_degreeLT.1 hPpoly_deg)
    have hge_D0 : D0 ≤ (S ×ˢ (univ : Finset (Fin (P.s - r + 1)))).card := by
      simpa [mul_comm] using htlo.trans (Nat.mul_le_mul_left _ hSt)
    omega
  have hcoeff (D : ℕ) (c : ℕ → MvPolynomial (Fin ℓ) F) (hc : ∀ m ≥ D, c m = 0) (i : ℕ) :
      (∑ m ∈ range (D - e), Polynomial.C (φ (c (e + m))) * Polynomial.X ^ m).coeff i =
        φ (c (e + i)) := by
    rw [coeff_sum_range_C_mul_X_pow]
    split_ifs with hi
    · rfl
    · rw [hc (e + i) (by omega), map_zero]
  have hsys (i : Fin P.k) :
      ∑ u_idx : Fin P.k,
        (if (u_idx : ℕ) ≤ (i : ℕ) then
          ∑ j : Fin r, φ (a j.succ (e + (i : ℕ) - (u_idx : ℕ))) *
            φ (MvPolynomial.C ((P.γ ^ (j : ℕ)) ^ (u_idx : ℕ)))
        else 0) * f.coeff (u_idx : ℕ) = -φ (a 0 (e + (i : ℕ))) := by
    have hci : φ (a 0 (e + (i : ℕ))) + ∑ j : Fin r, (fj j * Aj j).coeff (i : ℕ) = 0 := by
      have h0 := congrArg (·.coeff (i : ℕ)) hPpoly_zero
      simp only [Ppoly, A0, coeff_add, coeff_zero, finsetSum_coeff, hcoeff D0 (a 0) ha0_ge] at h0
      simpa only [mul_comm (Aj _)] using h0
    have hrange : (range P.k).filter (· ≤ (i : ℕ)) = range ((i : ℕ) + 1) :=
      ext fun n => by simp only [mem_filter, mem_range]; omega
    refine Eq.trans ?_ (eq_neg_of_add_eq_zero_right hci)
    symm
    simp_rw [Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, fj, Aj,
      coeff_comp_C_mul_X, fun j : Fin r => hcoeff D1 (a j.succ) (hasucc_ge j),
      ← map_pow φ, ← map_pow MvPolynomial.C]
    rw [sum_comm, ← hrange, sum_filter, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun u_idx _ => ?_
    split_ifs with hu
    · rw [sum_mul]
      exact sum_congr rfl fun j _ => by
        rw [Nat.add_sub_assoc hu]
        ring
    · simp
  refine ⟨hsys, fun hall => neg_eq_zero.1 <|
    (hsys ⟨0, P.hk⟩).symm.trans <| sum_eq_zero fun u _ => ?_⟩
  split_ifs with hu
  · simp [Nat.eq_zero_of_le_zero hu, hall]
  · simp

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
  obtain ⟨ι, hι_inj⟩ :=
    Function.Embedding.nonempty_of_card_le (α := Fin P.k) (β := S × Fin P.s) <| by
      simpa [mul_comm] using hk_le_sS
  let β : Fin P.k → F := fun c => P.γ ^ ((ι c).2 : ℕ) * ((ι c).1.val : F)
  have hβ_inj : Function.Injective β := fun c1 c2 h => hι_inj <| by
    have hinj := P.horb (a₁ := ((ι c1).1.val, (ι c1).2)) (a₂ := ((ι c2).1.val, (ι c2).2)) h
    exact Prod.ext (Subtype.ext (congrArg (fun x : P.D × Fin P.s => x.1) hinj))
      (congrArg (fun x : P.D × Fin P.s => x.2) hinj)
  let g : Fin (p + 1) → F[X] := fun b =>
    Lagrange.interpolate univ β fun c => u b (ι c).1.val (ι c).2
  have hg_deg (b : Fin (p + 1)) : g b ∈ degreeLT F P.k := by
    rw [mem_degreeLT]
    simpa only [card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (s := univ) (fun c => u b (ι c).1.val (ι c).2) hβ_inj.injOn
  have hg_eval (b : Fin (p + 1)) (c : Fin P.k) : (g b).eval (β c) = u b (ι c).1.val (ι c).2 :=
    Lagrange.eval_interpolate_at_node _ hβ_inj.injOn (mem_univ c)
  let Gpoly : R[X] := ∑ b : Fin (p + 1), Polynomial.C (Φ.φ b) * (g b).map MvPolynomial.C
  have hQG_eq_N : Polynomial.C Q * Gpoly = Npoly := by_contra fun hne => by
    let Dpoly : R[X] := Polynomial.C Q * Gpoly - Npoly
    have hG_deg : Gpoly.natDegree ≤ P.k - 1 :=
      (natDegree_sum_le _ _).trans <| Finset.sup_le fun b _ =>
        natDegree_mul_le.trans <| by
          rw [natDegree_C, zero_add]
          exact natDegree_map_le.trans (natDegree_le_pred_of_degree_lt (mem_degreeLT.1 (hg_deg b)))
    have hD_deg : Dpoly.natDegree ≤ P.k - 1 :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by simpa using hG_deg)) hN_deg)
    have hle : (univ : Finset (Fin P.k)).card ≤ Dpoly.natDegree :=
      Polynomial.card_le_natDegree_of_injOn_eval_eq_zero (sub_ne_zero.2 hne)
        (Set.injOn_of_injective fun _ _ h => hβ_inj (MvPolynomial.C_injective (Fin ℓ) F h))
        fun c _ => by
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Gpoly, Polynomial.eval_finsetSum, Polynomial.eval_map_apply, hg_eval]
          rw [show Npoly.eval (MvPolynomial.C (β c)) = Q * symWord P Φ u (ι c).1.val (ι c).2 from
            hS_eq (ι c).1.val (ι c).1.property (ι c).2, symWord, sub_self]
    have := P.hk
    rw [card_univ, Fintype.card_fin] at hle
    omega
  have hg_in_L : g ∈ canonicalList P u t := ⟨hg_deg, hSt.trans <| card_le_card fun α hαS =>
    mem_filter.2 ⟨mem_univ α, fun b => funext fun j => by
      have hQG_ev := congrArg (·.eval (MvPolynomial.C (P.γ ^ (j : ℕ) * (α : F)))) hQG_eq_N
      rw [Polynomial.eval_mul, Polynomial.eval_C, hS_eq α hαS j] at hQG_ev
      have hG_eq : Gpoly.eval (MvPolynomial.C (P.γ ^ (j : ℕ) * (α : F))) = symWord P Φ u α j :=
        mul_left_cancel₀ hQ_ne hQG_ev
      have hlin : ∑ b' : Fin (p + 1),
          ((g b').eval (P.γ ^ (j : ℕ) * (α : F)) - u b' α j) • Φ.φ b' = 0 := by
        simp only [Gpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_map_apply, symWord] at hG_eq
        rw [← sub_eq_zero, ← sum_sub_distrib] at hG_eq
        convert hG_eq using 2 with b'
        rw [MvPolynomial.smul_eq_C_mul, map_sub]
        ring
      exact sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 Φ.lindep) _ hlin b)⟩⟩
  refine ⟨g, hg_in_L, mul_left_cancel₀ (C_ne_zero.2 hQz) ?_⟩
  have hG_map : Gpoly.map (MvPolynomial.eval zstar) = evalPolyTuple Φ g zstar := by
    simp [Gpoly, evalPolyTuple, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_map, show (MvPolynomial.eval zstar).comp MvPolynomial.C = RingHom.id F from
        RingHom.ext fun x => by simp]
  simpa [hG_map, ← hspec] using congrArg (Polynomial.map (MvPolynomial.eval zstar)) hQG_eq_N

end Cslib.Code.FoldedRSProximityGaps
