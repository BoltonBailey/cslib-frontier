/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod.HasseDeriv
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Computability.Circuit.Arithmetic.PowerSeriesHensel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Fintype.Card

/-!
# Shifted partial derivatives and border semicontinuity

This module defines the `(k, ℓ)`-shifted partial derivative subspace `shiftedPartialSpace R k ℓ f`
(`span_R { x^β · D^α(f) : |α| = k, |β| ≤ ℓ }`) and its dimension measure
`shiftedPartialDim F k ℓ f` over any field `F` of arbitrary characteristic (`0` or prime `p`),
following [KayalSaptharishi2014, §9.2 Def. 43, p. 28] and
[Saptharishi2026Survey, `chap_d4botfanin.tex`, Def. `defn:shifted-partials`].

Rather than ordinary iterated partial derivatives (which vanish on `p`-th powers in characteristic
`p`), the definition uses the characteristic-free multivariate Hasse derivative
`Cslib.Combinatorics.Kakeya.mvHasseDeriv`.

1. **Shifted partial derivative dimension (`shiftedPartialSpace`, `shiftedPartialDim`):**
   subadditivity (`shiftedPartialDim_add_le`, `shiftedPartialDim_sum_le`), scalar monotonicity,
   vanishing above total degree, and the monomial-space upper bound via `monomialExponentsLe` and
   `card_monomialExponentsLe`.
2. **Laurent-series border semicontinuity (`Approximates.shiftedPartialDim_le`):**
   expressing `shiftedPartialDim` as the rank of the finite shifted-partial coefficient matrix
   reduces `Γ_{k, ℓ}^K(P) ≤ Γ_{k, ℓ}^{K⸨X⸩}(Q)` to `Approximates.exists_powerSeries_eq` and
   `Cslib.ForMathlib.Matrix.rank_map_constantCoeff_le_rank_map_ofPowerSeries`.

## Main definitions

* `Cslib.Circuits.Arithmetic.monomialExponentsLe`: finite set of `σ`-indexed multi-indices of
  total degree at most `d`.
* `Cslib.Circuits.Arithmetic.shiftedPartialSpace`: the `(k, ℓ)`-shifted partial derivative
  subspace of `f`.
* `Cslib.Circuits.Arithmetic.shiftedPartialDim`: `Module.finrank F (shiftedPartialSpace F k ℓ f)`.

## Main results

* `Cslib.Circuits.Arithmetic.shiftedPartialDim_add_le`,
  `Cslib.Circuits.Arithmetic.shiftedPartialDim_sum_le`,
  `Cslib.Circuits.Arithmetic.shiftedPartialDim_le_card_monomials`: core structural bounds on
  `Γ_{k, ℓ}`.
* `Cslib.Circuits.Arithmetic.Approximates.shiftedPartialDim_le`: `ε`-adic border semicontinuity
  of `Γ_{k, ℓ}`.

## References

* [N. Kayal, R. Saptharishi, *A Selection of Lower Bounds for Arithmetic
  Circuits*][KayalSaptharishi2014]
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.Combinatorics.Kakeya
open scoped PowerSeries LaurentSeries

/-! ### 1. Shifted partial derivative spaces and dimension bounds -/

section ShiftedPartial

variable {R F : Type*} [CommSemiring R] [Field F] {σ : Type*}

/-- The finite set of `σ`-indexed multi-indices of total degree at most `d`. -/
@[expose] def monomialExponentsLe (σ : Type*) [Fintype σ] [DecidableEq σ] (d : ℕ) :
    Finset (σ →₀ ℕ) :=
  (Finset.range (d + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)

@[simp]
theorem mem_monomialExponentsLe [Fintype σ] [DecidableEq σ] {d : ℕ} {β : σ →₀ ℕ} :
    β ∈ monomialExponentsLe σ d ↔ β.degree ≤ d := by
  simp only [monomialExponentsLe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag,
    Finset.subset_univ, and_true, ← Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨e, he, rfl⟩; omega
  · intro h; exact ⟨β.degree, Nat.lt_succ_of_le h, rfl⟩

/-- The number of `σ`-indexed multi-indices of total degree at most `d` equals
`choose (|σ| + d) |σ|`. -/
theorem card_monomialExponentsLe [Fintype σ] [DecidableEq σ] (d : ℕ) :
    (monomialExponentsLe σ d).card = Nat.choose (Fintype.card σ + d) (Fintype.card σ) := by
  rw [monomialExponentsLe, Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]
    rw [Nat.sum_range_multichoose, add_comm d (Fintype.card σ)]
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun s ha hb => hab ?_
    rw [Finset.mem_finsuppAntidiag] at ha hb
    exact ha.1.symm.trans hb.1

/-- The `(k, ℓ)`-shifted partial derivative subspace
`span_R { x^β · D^α(f) : |α| = k, |β| ≤ ℓ }`, using characteristic-free Hasse derivatives
`mvHasseDeriv` ([KayalSaptharishi2014, §9.2 Def. 43, p. 28]). -/
@[expose] noncomputable def shiftedPartialSpace (R : Type*) [CommSemiring R] {σ : Type*}
    (k ℓ : ℕ) (f : MvPolynomial σ R) : Submodule R (MvPolynomial σ R) :=
  Submodule.span R
    { p | ∃ (α β : σ →₀ ℕ), α.degree = k ∧ β.degree ≤ ℓ ∧
      p = MvPolynomial.monomial β 1 * mvHasseDeriv α f }

/-- The shifted partial derivative dimension measure `Γ_{k, ℓ}(f) = finrank_F ⟨∂^{=k} f⟩_{≤ ℓ}`
([KayalSaptharishi2014, §9.2 Def. 43, p. 28]). -/
@[expose] noncomputable def shiftedPartialDim (F : Type*) [Field F] {σ : Type*}
    (k ℓ : ℕ) (f : MvPolynomial σ F) : ℕ :=
  Module.finrank F (shiftedPartialSpace F k ℓ f)

theorem monomial_mul_mvHasseDeriv_mem_shiftedPartialSpace {k ℓ : ℕ} (f : MvPolynomial σ R)
    {α β : σ →₀ ℕ} (hα : α.degree = k) (hβ : β.degree ≤ ℓ) :
    MvPolynomial.monomial β 1 * mvHasseDeriv α f ∈ shiftedPartialSpace R k ℓ f :=
  Submodule.subset_span ⟨α, β, hα, hβ, rfl⟩

theorem shiftedPartialSpace_smul_le (k ℓ : ℕ) (c : R) (f : MvPolynomial σ R) :
    shiftedPartialSpace R k ℓ (c • f) ≤ shiftedPartialSpace R k ℓ f := by
  rw [shiftedPartialSpace, Submodule.span_le]
  rintro _ ⟨α, β, hα, hβ, rfl⟩
  rw [mvHasseDeriv_smul, mul_smul_comm]
  exact Submodule.smul_mem _ c (monomial_mul_mvHasseDeriv_mem_shiftedPartialSpace f hα hβ)

theorem shiftedPartialSpace_add_le (k ℓ : ℕ) (f g : MvPolynomial σ R) :
    shiftedPartialSpace R k ℓ (f + g) ≤
      shiftedPartialSpace R k ℓ f ⊔ shiftedPartialSpace R k ℓ g := by
  rw [shiftedPartialSpace, Submodule.span_le]
  rintro _ ⟨α, β, hα, hβ, rfl⟩
  rw [mvHasseDeriv_add, mul_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (monomial_mul_mvHasseDeriv_mem_shiftedPartialSpace f hα hβ))
    (Submodule.mem_sup_right (monomial_mul_mvHasseDeriv_mem_shiftedPartialSpace g hα hβ))

theorem shiftedPartialDim_eq_zero_of_totalDegree_lt {k ℓ : ℕ} {f : MvPolynomial σ F}
    (hf : f.totalDegree < k) : shiftedPartialDim F k ℓ f = 0 := by
  have hbot : shiftedPartialSpace F k ℓ f = ⊥ := by
    rw [eq_bot_iff, shiftedPartialSpace, Submodule.span_le]
    rintro _ ⟨α, β, hα, _, rfl⟩
    rw [mvHasseDeriv_eq_zero_of_totalDegree_lt
      (by change f.totalDegree < α.degree; rw [hα]; exact hf), mul_zero]
    exact Submodule.zero_mem _
  rw [shiftedPartialDim, hbot, finrank_bot]

private theorem shiftedPartialSpace_eq_span_finset [Fintype σ] [DecidableEq σ]
    (k ℓ : ℕ) (f : MvPolynomial σ R) :
    shiftedPartialSpace R k ℓ f =
      Submodule.span R
        ((fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => MvPolynomial.monomial p.2 1 * mvHasseDeriv p.1 f) ''
          (((Finset.univ : Finset σ).finsuppAntidiag k ×ˢ monomialExponentsLe σ ℓ : Finset _) :
            Set _)) := by
  rw [shiftedPartialSpace]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_product,
    Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true, mem_monomialExponentsLe,
    ← Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨α, β, hα, hβ, rfl⟩; exact ⟨(α, β), ⟨hα, hβ⟩, rfl⟩
  · rintro ⟨⟨α, β⟩, ⟨hα, hβ⟩, rfl⟩; exact ⟨α, β, hα, hβ, rfl⟩

/-- `shiftedPartialSpace F k ℓ f` is finite-dimensional whenever the variable index type `σ`
is finite. -/
instance finiteDimensional_shiftedPartialSpace [Finite σ] (k ℓ : ℕ)
    (f : MvPolynomial σ F) : Module.Finite F (shiftedPartialSpace F k ℓ f) := by
  classical
  cases nonempty_fintype σ
  rw [shiftedPartialSpace_eq_span_finset]
  exact Module.Finite.span_of_finite F (Set.Finite.image _ (Finset.finite_toSet _))

/-- Subadditivity of `shiftedPartialDim`. -/
theorem shiftedPartialDim_add_le [Finite σ] (k ℓ : ℕ) (f g : MvPolynomial σ F) :
    shiftedPartialDim F k ℓ (f + g) ≤
      shiftedPartialDim F k ℓ f + shiftedPartialDim F k ℓ g := by
  have := finiteDimensional_shiftedPartialSpace k ℓ f
  have := finiteDimensional_shiftedPartialSpace k ℓ g
  calc
    shiftedPartialDim F k ℓ (f + g)
      ≤ Module.finrank F (↥(shiftedPartialSpace F k ℓ f ⊔ shiftedPartialSpace F k ℓ g)) :=
        Submodule.finrank_mono (shiftedPartialSpace_add_le k ℓ f g)
    _ ≤ shiftedPartialDim F k ℓ f + shiftedPartialDim F k ℓ g := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq
          (shiftedPartialSpace F k ℓ f) (shiftedPartialSpace F k ℓ g)
        rw [shiftedPartialDim, shiftedPartialDim]
        omega

/-- Finite-sum subadditivity of `shiftedPartialDim`. -/
theorem shiftedPartialDim_sum_le [Finite σ] {ι : Type*} (s : Finset ι) (k ℓ : ℕ)
    (g : ι → MvPolynomial σ F) :
    shiftedPartialDim F k ℓ (∑ i ∈ s, g i) ≤ ∑ i ∈ s, shiftedPartialDim F k ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hbot : shiftedPartialSpace F k ℓ (0 : MvPolynomial σ F) = ⊥ := by
      rw [eq_bot_iff, shiftedPartialSpace, Submodule.span_le]
      rintro _ ⟨α, β, _, _, rfl⟩
      simp
    rw [shiftedPartialDim, hbot, finrank_bot]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (shiftedPartialDim_add_le k ℓ _ _).trans (Nat.add_le_add_left ih _)

/-- Trivial monomial-space upper bound: `Γ_{k, ℓ}(f) ≤ choose (|σ| + ℓ + (deg f - k)) |σ|`. -/
theorem shiftedPartialDim_le_card_monomials [Fintype σ] (k ℓ : ℕ) (f : MvPolynomial σ F) :
    shiftedPartialDim F k ℓ f ≤
      Nat.choose (Fintype.card σ + (ℓ + (f.totalDegree - k))) (Fintype.card σ) := by
  classical
  let M := ℓ + (f.totalDegree - k)
  let G : Finset (MvPolynomial σ F) :=
    (monomialExponentsLe σ M).image fun d => MvPolynomial.monomial d (1 : F)
  have hsub : shiftedPartialSpace F k ℓ f ≤ Submodule.span F (G : Set (MvPolynomial σ F)) := by
    rw [shiftedPartialSpace, Submodule.span_le]
    rintro _ ⟨α, β, hα, hβ, rfl⟩
    set g := MvPolynomial.monomial β (1 : F) * mvHasseDeriv α f
    have hdeg : g.totalDegree ≤ M := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (MvPolynomial.monomial β (1 : F)).totalDegree ≤ ℓ := by
        rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]; exact hβ
      have h2 : (mvHasseDeriv α f).totalDegree ≤ f.totalDegree - k := by
        have h := totalDegree_mvHasseDeriv_le (R := F) α f
        change _ ≤ f.totalDegree - α.degree at h
        rwa [hα] at h
      omega
    have hsum : g = ∑ d ∈ g.support, g.coeff d • MvPolynomial.monomial d (1 : F) := by
      conv_lhs => rw [g.as_sum]
      exact Finset.sum_congr rfl fun d _ => by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsum]
    refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨d, mem_monomialExponentsLe.mpr ((MvPolynomial.le_totalDegree hd).trans hdeg), rfl⟩)
  calc
    shiftedPartialDim F k ℓ f
      ≤ Module.finrank F (Submodule.span F (G : Set (MvPolynomial σ F))) :=
        Submodule.finrank_mono hsub
    _ ≤ G.card := by simpa using finrank_span_le_card (R := F) (G : Set (MvPolynomial σ F))
    _ ≤ (monomialExponentsLe σ M).card := Finset.card_image_le
    _ = Nat.choose (Fintype.card σ + M) (Fintype.card σ) := card_monomialExponentsLe M

end ShiftedPartial

/-! ### 2. Laurent-series border semicontinuity -/

section BorderSemicontinuity

private theorem mvHasseDeriv_map {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : Type*}
    (φ : R →+* S) (α : σ →₀ ℕ) (P : MvPolynomial σ R) :
    mvHasseDeriv α (MvPolynomial.map φ P) = MvPolynomial.map φ (mvHasseDeriv α P) := by
  ext d
  simp only [coeff_mvHasseDeriv, MvPolynomial.coeff_map, map_mul, map_natCast]

private noncomputable def shiftedPartialCoeffMatrix {R : Type*} [CommSemiring R] {σ : Type*}
    [Fintype σ] [DecidableEq σ] (k ℓ D : ℕ) (f : MvPolynomial σ R) :
    Matrix (monomialExponentsLe σ (ℓ + D))
      ((Finset.univ : Finset σ).finsuppAntidiag k ×ˢ monomialExponentsLe σ ℓ) R :=
  fun d p => (MvPolynomial.monomial p.val.2 (1 : R) * mvHasseDeriv p.val.1 f).coeff d.val

private theorem map_shiftedPartialCoeffMatrix {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : Type*} [Fintype σ] [DecidableEq σ] (φ : R →+* S) (k ℓ D : ℕ) (f : MvPolynomial σ R) :
    (shiftedPartialCoeffMatrix k ℓ D f).map φ =
      shiftedPartialCoeffMatrix k ℓ D (MvPolynomial.map φ f) := by
  ext d p
  rw [Matrix.map_apply, shiftedPartialCoeffMatrix, shiftedPartialCoeffMatrix,
    ← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_monomial, map_one, mvHasseDeriv_map]

private theorem shiftedPartialDim_eq_rank_coeffMatrix {F : Type*} [Field F] {σ : Type*}
    [Fintype σ] [DecidableEq σ] {k ℓ D : ℕ} {f : MvPolynomial σ F} (hf : f.totalDegree ≤ D) :
    shiftedPartialDim F k ℓ f = (shiftedPartialCoeffMatrix k ℓ D f).rank := by
  let genIdx := (Finset.univ : Finset σ).finsuppAntidiag k ×ˢ monomialExponentsLe σ ℓ
  let monIdx := monomialExponentsLe σ (ℓ + D)
  let v : genIdx → MvPolynomial σ F := fun p =>
    MvPolynomial.monomial p.val.2 (1 : F) * mvHasseDeriv p.val.1 f
  let M : Matrix monIdx genIdx F := shiftedPartialCoeffMatrix k ℓ D f
  let φ : MvPolynomial σ F →ₗ[F] (monIdx → F) :=
    { toFun := fun g d => g.coeff d.val
      map_add' := fun g₁ g₂ => funext fun d => by simp
      map_smul' := fun c g => funext fun d => by simp }
  have hspan : shiftedPartialSpace F k ℓ f = Submodule.span F (Set.range v) := by
    rw [shiftedPartialSpace_eq_span_finset]; congr 1; ext x; simp [v, genIdx]
  have hmulVec : ∀ c : genIdx → F, M.mulVecLin c = φ (∑ p, c p • v p) := fun c => funext fun d => by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    simp [M, shiftedPartialCoeffMatrix, v, φ, mul_comm]
  have hrange : LinearMap.range M.mulVecLin = (shiftedPartialSpace F k ℓ f).map φ := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, hspan,
      Submodule.mem_span_range_iff_exists_fun, hmulVec]
    exact ⟨fun ⟨c, hc⟩ => ⟨_, ⟨c, rfl⟩, hc⟩, fun ⟨_, ⟨c, rfl⟩, hc⟩ => ⟨c, hc⟩⟩
  have hker : ∀ g ∈ shiftedPartialSpace F k ℓ f, φ g = 0 → g = 0 := by
    let suppSub : Submodule F (MvPolynomial σ F) :=
      { carrier := { g | ∀ d, d ∉ monIdx → g.coeff d = 0 }
        add_mem' := fun ha hb d hd => by simp [ha d hd, hb d hd]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun c _ ha d hd => by simp [ha d hd] }
    have hle : shiftedPartialSpace F k ℓ f ≤ suppSub := by
      rw [shiftedPartialSpace, Submodule.span_le]
      rintro _ ⟨α, β, hα, hβ, rfl⟩ d hd
      by_contra hne
      have hdeg : (MvPolynomial.monomial β (1 : F) * mvHasseDeriv α f).totalDegree ≤ ℓ + D := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 : (MvPolynomial.monomial β (1 : F)).totalDegree ≤ ℓ := by
          rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]; exact hβ
        have h2 : (mvHasseDeriv α f).totalDegree ≤ D :=
          (totalDegree_mvHasseDeriv_le α f).trans ((Nat.sub_le _ _).trans hf)
        omega
      exact hd (mem_monomialExponentsLe.mpr
        ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hdeg))
    intro g hg hφ
    ext d
    by_cases hd : d ∈ monIdx
    · exact congrFun hφ ⟨d, hd⟩
    · exact hle hg d hd
  have hfin : shiftedPartialDim F k ℓ f =
      Module.finrank F ((shiftedPartialSpace F k ℓ f).map φ) := by
    rw [shiftedPartialDim]
    have hdom : LinearMap.range (φ.domRestrict (shiftedPartialSpace F k ℓ f)) =
        (shiftedPartialSpace F k ℓ f).map φ := by
      ext y; simp
    rw [← hdom]
    exact (LinearEquiv.ofInjective (φ.domRestrict (shiftedPartialSpace F k ℓ f))
      (LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun ⟨g, hg⟩ h =>
        Subtype.ext (hker g hg h)))).finrank_eq
  rw [hfin, ← hrange, Matrix.finrank_range_mulVecLin]

/-- **`ε`-adic border semicontinuity of `Γ_{k, ℓ}`**: if `Q ∈ K⸨X⸩[σ]` approximates `P ∈ K[σ]`
in the Laurent-series border sense (`Approximates Q P`), then
`shiftedPartialDim K k ℓ P ≤ shiftedPartialDim K⸨X⸩ k ℓ Q`. -/
theorem Approximates.shiftedPartialDim_le {K : Type*} [Field K] {σ : Type*} [Finite σ]
    (k ℓ : ℕ) {Q : MvPolynomial σ K⸨X⸩} {P : MvPolynomial σ K}
    (hQP : Approximates Q P) :
    shiftedPartialDim K k ℓ P ≤ shiftedPartialDim K⸨X⸩ k ℓ Q := by
  classical
  cases nonempty_fintype σ
  obtain ⟨Qps, hQ, hP⟩ := hQP.exists_powerSeries_eq
  let D := max P.totalDegree Q.totalDegree
  rw [shiftedPartialDim_eq_rank_coeffMatrix (D := D) (le_max_left _ _),
      shiftedPartialDim_eq_rank_coeffMatrix (D := D) (le_max_right _ _),
      ← hP, ← hQ, ← map_shiftedPartialCoeffMatrix, ← map_shiftedPartialCoeffMatrix]
  exact Cslib.ForMathlib.Matrix.rank_map_constantCoeff_le_rank_map_ofPowerSeries
    (shiftedPartialCoeffMatrix k ℓ D Qps)

end BorderSemicontinuity

end Cslib.Circuits.Arithmetic
