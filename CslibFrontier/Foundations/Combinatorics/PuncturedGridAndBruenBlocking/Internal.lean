/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod.Multiplicity
public import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.GridMinProd
public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi

import CslibFrontier.Foundations.Data.MvPolynomial.InterpolateLast
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-!
# Shared Internal Helpers for Punctured Grids and Bruen Blocking

Internal Hasse-vanishing, shift-based last-variable division, and `gridMinProd` monotonicity
helpers shared across the `PuncturedGridAndBruenBlocking` submodules. Sibling modules import this
module privately so clients of `PuncturedGridAndBruenBlocking` do not see these internal
declarations.
-/

public section

namespace Cslib.CombinatorialNullstellensatz.Internal

open Cslib.Combinatorics.Kakeya Finset MvPolynomial
open Cslib.ForMathlib.MvPolynomial (interpolateLast specializeLast_interpolateLast
  degreeOf_last_interpolateLast_le eq_of_specializeLast_eq)
open scoped BigOperators

/-! ### 1. Hasse vanishing order via shifted homogeneous components -/

/-- `VanishesToOrder P a m` holds iff every homogeneous component of `MvPolynomial.shift a P`
of degree strictly less than `m` vanishes. -/
theorem vanishesToOrder_iff_homogeneousComponent_shift {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) (a : σ → R) (m : ℕ) :
    VanishesToOrder P a m ↔
      ∀ k < m, MvPolynomial.homogeneousComponent k (MvPolynomial.shift a P) = 0 := by
  constructor
  · intro h k hk
    ext α
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, zero_apply]
    split_ifs with hdeg
    · rw [coeff_shift_eq_eval_mvHasseDeriv]
      exact h α (by
        change α.degree < m
        omega)
    · rfl
  · intro h α hα
    rw [← coeff_shift_eq_eval_mvHasseDeriv]
    exact MvPolynomial.coeff_eq_zero_of_homogeneousComponent_eq_zero h hα

/-- Vanishing at `a` gives vanishing order at least `1`. -/
theorem vanishesToOrder_one_of_eval_eq_zero {σ R : Type*} [CommSemiring R]
    {P : MvPolynomial σ R} {a : σ → R} (h : MvPolynomial.eval a P = 0) :
    VanishesToOrder P a 1 := by
  rw [vanishesToOrder_iff_homogeneousComponent_shift]
  intro k hk
  obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
  rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.coeff_zero_shift, h, map_zero]

/-- Vanishing order is preserved under subtraction. -/
theorem vanishesToOrder_sub {σ R : Type*} [CommRing R]
    {P Q : MvPolynomial σ R} {a : σ → R} {m : ℕ}
    (hP : VanishesToOrder P a m) (hQ : VanishesToOrder Q a m) :
    VanishesToOrder (P - Q) a m := by
  rw [vanishesToOrder_iff_homogeneousComponent_shift] at hP hQ ⊢
  intro k hk
  rw [map_sub, map_sub, hP k hk, hQ k hk, sub_zero]

/-- Vanishing orders add under polynomial multiplication. -/
theorem vanishesToOrder_mul {σ R : Type*} [CommSemiring R]
    {P Q : MvPolynomial σ R} {a : σ → R} {m₁ m₂ : ℕ}
    (hP : VanishesToOrder P a m₁) (hQ : VanishesToOrder Q a m₂) :
    VanishesToOrder (P * Q) a (m₁ + m₂) := by
  rw [vanishesToOrder_iff_homogeneousComponent_shift] at hP hQ ⊢
  intro k hk
  rw [map_mul, MvPolynomial.homogeneousComponent_mul_eq_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum := Finset.mem_antidiagonal.mp hx
  by_cases h1 : x.1 < m₁
  · rw [hP x.1 h1, zero_mul]
  · rw [hQ x.2 (by omega), mul_zero]

/-- Injective base change preserves Hasse vanishing order. -/
theorem vanishesToOrder_map_iff {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) (P : MvPolynomial σ R) (a : σ → R) (m : ℕ) :
    VanishesToOrder (MvPolynomial.map φ P) (φ ∘ a) m ↔ VanishesToOrder P a m := by
  constructor
  · intro h α hα
    rw [← coeff_shift_eq_eval_mvHasseDeriv]
    have h0 := h α hα
    rw [← coeff_shift_eq_eval_mvHasseDeriv, ← MvPolynomial.map_shift_ringHom,
      MvPolynomial.coeff_map] at h0
    exact hφ (h0.trans (map_zero φ).symm)
  · intro h α hα
    rw [← coeff_shift_eq_eval_mvHasseDeriv, ← MvPolynomial.map_shift_ringHom,
      MvPolynomial.coeff_map, coeff_shift_eq_eval_mvHasseDeriv, h α hα, map_zero]

private theorem vanishesToOrder_of_mul_ne_zero {σ R : Type*} [CommRing R] [IsDomain R]
    {g Q : MvPolynomial σ R} {a : σ → R} {m : ℕ}
    (h : VanishesToOrder (g * Q) a m) (hg : MvPolynomial.eval a g ≠ 0) :
    VanishesToOrder Q a m := by
  rw [vanishesToOrder_iff_homogeneousComponent_shift] at h ⊢
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have h0 := h k hk
    rw [map_mul, Cslib.ForMathlib.MvPolynomial.homogeneousComponent_mul
      (fun j hj => ih j hj (hj.trans hk)), MvPolynomial.coeff_zero_shift] at h0
    exact (smul_eq_zero.mp h0).resolve_left hg

private theorem vanishesToOrder_of_X_sub_C_mul {σ R : Type*} [CommRing R]
    {i : σ} {Q : MvPolynomial σ R} {a : σ → R} {m : ℕ}
    (h : VanishesToOrder ((MvPolynomial.X i - MvPolynomial.C (a i)) * Q) a (m + 1)) :
    VanishesToOrder Q a m := by
  intro α hα
  have hshift : MvPolynomial.shift a (MvPolynomial.X i - MvPolynomial.C (a i)) =
      MvPolynomial.X i := by
    simp [MvPolynomial.shift_X]
  have hdeg : (α + Finsupp.single i 1).sum (fun _ k => k) < m + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    omega
  have h0 := h (α + Finsupp.single i 1) hdeg
  rw [← coeff_shift_eq_eval_mvHasseDeriv, map_mul, hshift, MvPolynomial.X,
    MvPolynomial.coeff_monomial_mul', one_mul, add_comm,
    ite_eq_left (le_self_add : Finsupp.single i 1 ≤ Finsupp.single i 1 + α),
    add_tsub_cancel_left, coeff_shift_eq_eval_mvHasseDeriv] at h0
  exact h0

/-! ### 2. Last-variable monic grid polynomial, shift identity, and division -/

/-- Univariate-in-last-variable vanishing polynomial `∏ b ∈ Z, (X (Fin.last m) - C b)`. -/
@[expose] noncomputable def prodLastSub {m : ℕ} {R : Type*} [CommRing R] (Z : Finset R) :
    MvPolynomial (Fin (m + 1)) R :=
  ∏ b ∈ Z, (MvPolynomial.X (Fin.last m) - MvPolynomial.C b)

/-- Cancelling `prodLastSub Z` at a point whose last coordinate is outside `Z` preserves order. -/
theorem vanishesToOrder_of_prodLastSub_mul_of_notMem {m t : ℕ} {R : Type*} [CommRing R]
    [IsDomain R] {Z : Finset R} {Q : MvPolynomial (Fin (m + 1)) R} {a : Fin (m + 1) → R}
    (h : VanishesToOrder (prodLastSub Z * Q) a t) (ha : a (Fin.last m) ∉ Z) :
    VanishesToOrder Q a t := by
  refine vanishesToOrder_of_mul_ne_zero h ?_
  simp only [prodLastSub, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr fun heq => ha (heq ▸ hb)

/-- Cancelling `prodLastSub Z` at a point whose last coordinate lies in `Z` drops order by `1`. -/
theorem vanishesToOrder_of_prodLastSub_mul_of_mem {m t : ℕ} {R : Type*} [CommRing R]
    [IsDomain R] {Z : Finset R} {Q : MvPolynomial (Fin (m + 1)) R}
    {a : Fin (m + 1) → R} (ht : 1 ≤ t) (h : VanishesToOrder (prodLastSub Z * Q) a t)
    (ha : a (Fin.last m) ∈ Z) :
    VanishesToOrder Q a (t - 1) := by
  classical
  have hfac : prodLastSub Z =
      prodLastSub (Z.erase (a (Fin.last m))) *
        (MvPolynomial.X (Fin.last m) - MvPolynomial.C (a (Fin.last m))) := by
    rw [mul_comm, prodLastSub, prodLastSub]
    exact (Finset.mul_prod_erase Z
      (fun b => MvPolynomial.X (Fin.last m) - MvPolynomial.C b) ha).symm
  rw [hfac, mul_assoc] at h
  have h1 := vanishesToOrder_of_prodLastSub_mul_of_notMem h (Finset.notMem_erase _ Z)
  rw [show t = (t - 1) + 1 by omega] at h1
  exact vanishesToOrder_of_X_sub_C_mul h1

/-- Isolating the last variable commutes with shifting by `Fin.snoc x' y`: prefix coordinates
shift coefficients via `shift x'`, and the last coordinate shifts the outer variable by `C y`. -/
theorem lastVariableEquiv_shift_snoc {m : ℕ} {R : Type*} [CommSemiring R]
    (x' : Fin m → R) (y : R) (Q : MvPolynomial (Fin (m + 1)) R) :
    MvPolynomial.lastVariableEquiv R m (MvPolynomial.shift (Fin.snoc x' y) Q) =
      ((MvPolynomial.lastVariableEquiv R m Q).map (MvPolynomial.shift x').toRingHom).comp
        (Polynomial.X + Polynomial.C (MvPolynomial.C y)) := by
  have h : (MvPolynomial.lastVariableEquiv R m).toRingHom.comp
        (MvPolynomial.shift (Fin.snoc x' y)).toRingHom =
      ((Polynomial.aeval
          (Polynomial.X + Polynomial.C (MvPolynomial.C y) :
            Polynomial (MvPolynomial (Fin m) R))).toRingHom.comp
        (Polynomial.mapRingHom (MvPolynomial.shift x').toRingHom)).comp
        (MvPolynomial.lastVariableEquiv R m).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.shift]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [MvPolynomial.shift_X]
  rw [Polynomial.comp_eq_aeval]
  exact RingHom.congr_fun h Q

private theorem vanishesToOrder_interpolateLast {m t : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (P : MvPolynomial (Fin (m + 1)) K) {Z : Finset K} (S' : Fin m → Finset K)
    (hvan : ∀ x' ∈ Fintype.piFinset S', ∀ b ∈ Z, VanishesToOrder P (Fin.snoc x' b) t)
    {x' : Fin m → K} (hx' : x' ∈ Fintype.piFinset S') (y : K) :
    VanishesToOrder (interpolateLast Z id (fun b => MvPolynomial.specializeLast b P))
      (Fin.snoc x' y) t := by
  intro α hα
  rw [← coeff_shift_eq_eval_mvHasseDeriv]
  let α' : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.init α)
  have hα_eq : α = Finsupp.equivFunOnFinite.symm (Fin.snoc α' (α (Fin.last m))) := by
    ext i
    exact Fin.lastCases (by simp) (fun j => by simp [α']) i
  have hα'_lt : α'.sum (fun _ c => c) < t := by
    have hsum : α.sum (fun _ c => c) = α'.sum (fun _ c => c) + α (Fin.last m) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
        Fin.sum_univ_castSucc]
      rfl
    omega
  rw [hα_eq, ← Cslib.ForMathlib.MvPolynomial.coeff_coeff_lastVariableEquiv,
    lastVariableEquiv_shift_snoc, Cslib.ForMathlib.MvPolynomial.lastVariableEquiv_interpolateLast,
    Polynomial.map_sum, Polynomial.sum_comp, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hmap_C : ((Lagrange.basis Z id b).map (MvPolynomial.C : K →+* MvPolynomial (Fin m) K)).map
      (MvPolynomial.shift x').toRingHom = (Lagrange.basis Z id b).map MvPolynomial.C := by
    rw [Polynomial.map_map]
    congr 1
    ext r
    simp [MvPolynomial.shift]
  have hcomp_C :
      ((Lagrange.basis Z id b).map (MvPolynomial.C : K →+* MvPolynomial (Fin m) K)).comp
          (Polynomial.X + Polynomial.C (MvPolynomial.C y)) =
        ((Lagrange.basis Z id b).comp (Polynomial.X + Polynomial.C y)).map MvPolynomial.C := by
    rw [Polynomial.map_comp]
    simp
  rw [Polynomial.map_mul, Polynomial.map_C, hmap_C, Polynomial.mul_comp, Polynomial.C_comp,
    hcomp_C, Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm, MvPolynomial.coeff_C_mul]
  have hspec0 : (MvPolynomial.shift x' (MvPolynomial.specializeLast b P)).coeff α' = 0 := by
    have hspec_eq : MvPolynomial.shift x' (MvPolynomial.specializeLast b P) =
        (MvPolynomial.lastVariableEquiv K m (MvPolynomial.shift (Fin.snoc x' b) P)).coeff 0 := by
      rw [lastVariableEquiv_shift_snoc, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add,
        MvPolynomial.specializeLast_apply]
      change (MvPolynomial.shift x').toRingHom _ = _
      rw [← Polynomial.eval_map_apply]
      simp [MvPolynomial.shift]
    rw [hspec_eq, Cslib.ForMathlib.MvPolynomial.coeff_coeff_lastVariableEquiv,
      coeff_shift_eq_eval_mvHasseDeriv]
    apply hvan x' hx' b hb
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc]
    have hsum' : α'.sum (fun _ c => c) = ∑ j : Fin m, α' j :=
      Finsupp.sum_fintype α' (fun _ c => c) (fun _ => rfl)
    simpa [hsum'] using hα'_lt
  change _ * (MvPolynomial.shift x' (MvPolynomial.specializeLast b P)).coeff α' = 0
  rw [hspec0, mul_zero]

private theorem totalDegree_add_card_le_of_prodLastSub_mul_add {m : ℕ} {K : Type*} [Field K]
    {P Q Rem : MvPolynomial (Fin (m + 1)) K} {Z : Finset K}
    (hdiv : P = prodLastSub Z * Q + Rem) (hRem_empty : Z = ∅ → Rem = 0)
    (hRem_lt : Z.Nonempty → Rem.degreeOf (Fin.last m) < Z.card) (hQ : Q ≠ 0) :
    Q.totalDegree + Z.card ≤ P.totalDegree := by
  have hmonic : (MonomialOrder.degLex (σ := Fin (m + 1))).Monic (prodLastSub Z) :=
    MonomialOrder.Monic.prod fun b _ => MonomialOrder.degLex.monic_X_sub_C _ _
  have hdeg_g : (MonomialOrder.degLex (σ := Fin (m + 1))).degree (prodLastSub Z) =
      Finsupp.single (Fin.last m) Z.card := by
    rw [prodLastSub, MonomialOrder.degree_prod_of_regular fun b _ => by
      rw [(MonomialOrder.degLex.monic_X_sub_C (Fin.last m) b).leadingCoeff_eq_one]
      exact isRegular_one]
    simp [MonomialOrder.degLex.degree_X_sub_C, Finsupp.smul_single]
  have hreg : IsRegular ((MonomialOrder.degLex (σ := Fin (m + 1))).leadingCoeff (prodLastSub Z)) :=
    by
    rw [hmonic.leadingCoeff_eq_one]
    exact isRegular_one
  set α := (MonomialOrder.degLex (σ := Fin (m + 1))).degree (prodLastSub Z * Q) with hα_def
  have hα_eq : α = Finsupp.single (Fin.last m) Z.card +
      (MonomialOrder.degLex (σ := Fin (m + 1))).degree Q := by
    rw [hα_def, MonomialOrder.degree_mul_of_isRegular_left hreg hQ, hdeg_g]
  have hRem_α : Rem.coeff α = 0 := by
    by_cases hZ : Z.Nonempty
    · by_contra hne
      have hle := MvPolynomial.le_degreeOf_of_mem_support (Fin.last m)
        (MvPolynomial.mem_support_iff.mpr hne)
      have hα_last : α (Fin.last m) = Z.card +
          ((MonomialOrder.degLex (σ := Fin (m + 1))).degree Q) (Fin.last m) := by
        simp [hα_eq]
      have := hRem_lt hZ
      omega
    · rw [hRem_empty (Finset.not_nonempty_iff_eq_empty.mp hZ), AddMonoidAlgebra.coeff_zero,
        zero_apply]
  have hP_α : P.coeff α ≠ 0 := by
    rw [hdiv, AddMonoidAlgebra.coeff_add, add_apply, hRem_α, add_zero]
    have hg_ne : prodLastSub (m := m) Z ≠ 0 := fun h0 => one_ne_zero (by
      rw [← hmonic.leadingCoeff_eq_one, h0, MonomialOrder.leadingCoeff_zero])
    exact MonomialOrder.coeff_degree_ne_zero_iff.mpr (mul_ne_zero hg_ne hQ)
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hP_α)
  change α.degree ≤ P.totalDegree at hle
  rw [hα_eq, map_add, Finsupp.degree_single, MvPolynomial.degree_degLexDegree, add_comm] at hle
  exact hle

/-- Monic last-variable division by `prodLastSub Z`: decomposes `P = prodLastSub Z * Q + Rem`
with `Rem` vanishing to order `t` on every slice `(x', y)` (`x' ∈ piFinset S'`) whenever `P`
vanishes to order `t` on `piFinset S' × Z`, and `Q.totalDegree + Z.card ≤ P.totalDegree` for
`Q ≠ 0`. -/
theorem exists_divByMonic_prodLastSub_vanishes {m t : ℕ} {K : Type*} [Field K]
    (P : MvPolynomial (Fin (m + 1)) K) (Z : Finset K) (S' : Fin m → Finset K)
    (hvan : ∀ x' ∈ Fintype.piFinset S', ∀ b ∈ Z, VanishesToOrder P (Fin.snoc x' b) t) :
    ∃ (Q Rem : MvPolynomial (Fin (m + 1)) K),
      P = prodLastSub Z * Q + Rem ∧
      (∀ x' ∈ Fintype.piFinset S', ∀ y : K, VanishesToOrder Rem (Fin.snoc x' y) t) ∧
      (Q ≠ 0 → Q.totalDegree + Z.card ≤ P.totalDegree) := by
  classical
  let e := MvPolynomial.lastVariableEquiv K m
  let gp : Polynomial (MvPolynomial (Fin m) K) := e (prodLastSub Z)
  have hgp_eq : gp = ∏ b ∈ Z, (Polynomial.X - Polynomial.C (MvPolynomial.C b)) := by
    simp [gp, prodLastSub, e]
  have hgp_monic : gp.Monic :=
    hgp_eq ▸ Polynomial.monic_prod_of_monic Z _ fun b _ => Polynomial.monic_X_sub_C _
  have hgp_deg : gp.natDegree = Z.card := by
    rw [hgp_eq, Polynomial.natDegree_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C _)]
    simp
  let Q := e.symm ((e P) /ₘ gp)
  let Rem := e.symm ((e P) %ₘ gp)
  have hdiv : P = prodLastSub Z * Q + Rem := by
    apply e.injective
    rw [map_add, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact (Polynomial.modByMonic_add_div (e P) gp).symm.trans (add_comm _ _)
  have hRem_deg : Z = ∅ → Rem = 0 := by
    rintro rfl
    have hgp1 : gp = 1 := by simp [hgp_eq]
    simp [Rem, hgp1]
  have hRem_lt : Z.Nonempty → Rem.degreeOf (Fin.last m) < Z.card := fun hZ => by
    rw [← MvPolynomial.natDegree_lastVariableEquiv]
    change (e (e.symm ((e P) %ₘ gp))).natDegree < Z.card
    rw [AlgEquiv.apply_symm_apply]
    by_cases hR0 : (e P) %ₘ gp = 0
    · rw [hR0, Polynomial.natDegree_zero]
      exact Finset.card_pos.mpr hZ
    · have hlt := Polynomial.degree_modByMonic_lt (e P) hgp_monic
      rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hgp_monic.ne_zero,
        hgp_deg] at hlt
      exact_mod_cast hlt
  refine ⟨Q, Rem, hdiv, fun x' hx' y => ?_,
    totalDegree_add_card_le_of_prodLastSub_mul_add hdiv hRem_deg hRem_lt⟩
  by_cases hZ : Z.Nonempty
  · have hRem_eq :
        Rem = interpolateLast Z id (fun b => MvPolynomial.specializeLast b P) := by
      refine eq_of_specializeLast_eq (Set.injOn_id _) (hRem_lt hZ)
        (lt_of_le_of_lt (degreeOf_last_interpolateLast_le (Set.injOn_id _) _)
          (Nat.sub_lt (Finset.card_pos.mpr hZ) Nat.one_pos)) fun b hb => ?_
      rw [specializeLast_interpolateLast (Set.injOn_id _) _ hb]
      have hspec := congrArg (MvPolynomial.specializeLast b) hdiv
      have hg0 : MvPolynomial.specializeLast b (prodLastSub (m := m) Z) = 0 := by
        rw [MvPolynomial.specializeLast_apply, show e (prodLastSub Z) = gp from rfl, hgp_eq,
          Polynomial.eval_prod]
        exact Finset.prod_eq_zero hb (by simp)
      rw [map_add, map_mul, hg0, zero_mul, zero_add] at hspec
      exact hspec.symm
    rw [hRem_eq]
    exact vanishesToOrder_interpolateLast P S' hvan hx' y
  · rw [hRem_deg (Finset.not_nonempty_iff_eq_empty.mp hZ)]
    intro α _
    simp

/-! ### 3. Monotonicity of `gridMinProd` -/

/-- `gridMinProd sizes` is antitone in the degree budget when every axis is nonempty. -/
theorem gridMinProd_antitone_of_pos {n : ℕ} {sizes : Fin n → ℕ}
    (hpos : ∀ i, 1 ≤ sizes i) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    gridMinProd sizes d₂ ≤ gridMinProd sizes d₁ := by
  obtain ⟨c, hbd, hsum, hprod⟩ := (gridMinProd_le_prod_and_attained sizes hpos d₁).2
  exact hprod ▸ (gridMinProd_le_prod_and_attained sizes hpos d₂).1 c hbd (hsum.trans h)

end Cslib.CombinatorialNullstellensatz.Internal
