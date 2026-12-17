/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal
public import CslibFrontier.Computability.Circuit.Arithmetic.PowerSeriesHensel
public import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# GCT test polynomials, separating modules, and border persistence under `Approximates`

Following [Grochow, *Unifying and Generalizing Known Lower Bounds via Geometric Complexity
Theory*][Grochow2015], a **test polynomial** over a commutative ring `K` on input polynomials in
variables `σ` is an element `T : MvPolynomial (σ →₀ ℕ) K` whose variables index the monomial
exponents `e : σ →₀ ℕ` of an input polynomial `f : MvPolynomial σ K`. Evaluating `T` at the
coefficient vector `f.coeff` gives `evalTest T f` (and `evalTestAlg T Q` for `Q : MvPolynomial σ R`
over any `K`-algebra `R`, including formal power series `K⟦X⟧` and formal Laurent series `K⸨X⸩`).

This module establishes:

1. **Test-polynomial evaluation and border persistence:**
   - `evalTest_eq_zero_of_approximates`: if `Approximates Q f` and `evalTestAlg T Q = 0` in
     `K⸨X⸩`, then `evalTest T f = 0` in `K` (via `Approximates.exists_powerSeries_eq`).
   - `not_approximatedWithin_of_testPoly`, `not_hasBorderDeterminantalRepresentation_of_testPoly`,
     and `lt_borderDeterminantalComplexity_of_testPoly`: transferring test-polynomial obstructions
     to `ApproximatedWithin` and `HasBorderDeterminantalRepresentation`.
2. **Dual `Matrix` / `GL` linear action on test polynomials ([Grochow2015]):**
   - `testLinearAct A : MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K` and `glTestAct`,
     reusing `Cslib.ForMathlib.MvPolynomial.linearSubst`.
   - Exact duality `evalTestAlg_testLinearAct` over every `K`-algebra `R`, and formal left-action
     laws `testLinearAct_one` and `testLinearAct_mul` over every commutative ring `K`.
3. **Test `G`-modules, separating modules, invariant correspondence, and pullback functoriality
   ([Grochow2015]):**
   - `vanishingSet`, `IsTestModule`, `IsSeparatingModule`, `orbitSpan`, and `borderClosure`.
   - `isInvariant_vanishingSet_of_isTestModule`, `subset_vanishingSet_orbitSpan_iff`, and
     `exists_finite_testModule_of_isInvariant_vanishingSet`: for any group action dual to an input
     action, `vanishingSet (orbitSpan act S)` is the largest `G`-invariant subset of
     `vanishingSet S`, and for finite `G` and finite `s` it yields a finitely generated test
     `G`-module.
   - `IsSeparatingModule.pullback` and `IsSeparatingModule.of_vanishes_laurent` (where
     `borderClosure` models algebraic degeneration via `Approximates` over `K⸨X⸩` rather than
     Euclidean or full Zariski closure over `ℂ`).
4. **Concrete non-vacuous separating module witnesses ([Grochow2015]):**
   - **Binary quadratic discriminant:** `discTestPoly K` satisfies the exact relative-invariance
     identity `testLinearAct A (discTestPoly K) = C (A.det ^ 2) * discTestPoly K` over every
     commutative ring `K`, making `K ∙ discTestPoly K` a 1-dimensional `GL_2(K)` separating module
     proving that `X 0 * X 1` is not a border square (`not_exists_approximates_sq_X_mul_X`).
   - **Matrix-minor test polynomials:** `matrixMinorTestPoly M ρ κ` characterizes
     `(M.map (fun T => evalTest T f)).rank ≤ r` over any field `K`
     (`rank_map_evalTest_le_iff_forall_minor_eq_zero`) and transfers across `Approximates`
     (`rank_map_evalTest_le_of_approximates`).

## Main definitions

* `Cslib.Circuits.Arithmetic.evalTestAlg`, `Cslib.Circuits.Arithmetic.evalTest`: evaluating a test
  polynomial at the coefficient vector of an input polynomial.
* `Cslib.Circuits.Arithmetic.testLinearAct`, `Cslib.Circuits.Arithmetic.glTestAct`: the dual linear
  change-of-variables action on test polynomials.
* `Cslib.Circuits.Arithmetic.vanishingSet`, `Cslib.Circuits.Arithmetic.IsTestModule`,
  `Cslib.Circuits.Arithmetic.IsSeparatingModule`, `Cslib.Circuits.Arithmetic.orbitSpan`,
  `Cslib.Circuits.Arithmetic.borderClosure`: Grochow's test and separating `G`-modules.
* `Cslib.Circuits.Arithmetic.discTestPoly`, `Cslib.Circuits.Arithmetic.matrixMinorTestPoly`:
  concrete test-polynomial families.

## Main results

* `Cslib.Circuits.Arithmetic.evalTest_eq_zero_of_approximates`: border persistence of test
  polynomials under `Approximates`.
* `Cslib.Circuits.Arithmetic.not_approximatedWithin_of_testPoly`,
  `Cslib.Circuits.Arithmetic.not_hasBorderDeterminantalRepresentation_of_testPoly`,
  `Cslib.Circuits.Arithmetic.lt_borderDeterminantalComplexity_of_testPoly`: border circuit and
  border determinantal complexity lower-bound transfers.
* `Cslib.Circuits.Arithmetic.evalTestAlg_testLinearAct`,
  `Cslib.Circuits.Arithmetic.testLinearAct_one`, `Cslib.Circuits.Arithmetic.testLinearAct_mul`:
  duality and left-action laws for `testLinearAct`.
* `Cslib.Circuits.Arithmetic.subset_vanishingSet_orbitSpan_iff`,
  `Cslib.Circuits.Arithmetic.exists_finite_testModule_of_isInvariant_vanishingSet`:
  correspondence between invariant algebraic sets and test modules.
* `Cslib.Circuits.Arithmetic.IsSeparatingModule.pullback`,
  `Cslib.Circuits.Arithmetic.IsSeparatingModule.of_vanishes_laurent`: pullback functoriality
  and border-closure strengthening.
* `Cslib.Circuits.Arithmetic.testLinearAct_discTestPoly`,
  `Cslib.Circuits.Arithmetic.isSeparatingModule_discTestPoly`,
  `Cslib.Circuits.Arithmetic.not_exists_approximates_sq_X_mul_X`: exact `GL_2(K)` relative
  invariance and border-square separation witness.
* `Cslib.Circuits.Arithmetic.rank_map_evalTest_le_iff_forall_minor_eq_zero`,
  `Cslib.Circuits.Arithmetic.rank_map_evalTest_le_of_approximates`: minor test-polynomial
  characterization of matrix rank and transfer across `Approximates`.

## References

* [J. A. Grochow, *Unifying and Generalizing Known Lower Bounds via Geometric Complexity
  Theory*][Grochow2015]
* [K. D. Mulmuley, M. Sohoni, *Geometric Complexity Theory I*][MulmuleySohoni2001]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Matrix
open Cslib.ForMathlib.MvPolynomial (linearSubst linearSubst_one)
open scoped PowerSeries LaurentSeries

/-! ### Test-polynomial evaluation and border persistence -/

section TestEval

variable {K R S σ : Type*} [CommRing K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

/-- Evaluate a test polynomial `T : MvPolynomial (σ →₀ ℕ) K` at the coefficient vector of an input
polynomial `f : MvPolynomial σ R` over any `K`-algebra `R` ([Grochow2015]). -/
@[expose] noncomputable def evalTestAlg (T : MvPolynomial (σ →₀ ℕ) K) (f : MvPolynomial σ R) : R :=
  MvPolynomial.aeval f.coeff T

/-- Evaluate a test polynomial `T : MvPolynomial (σ →₀ ℕ) K` at an input polynomial
`f : MvPolynomial σ K` over the base ring `K` ([Grochow2015]). -/
@[expose] noncomputable def evalTest (T : MvPolynomial (σ →₀ ℕ) K) (f : MvPolynomial σ K) : K :=
  MvPolynomial.eval f.coeff T

theorem evalTestAlg_self (T : MvPolynomial (σ →₀ ℕ) K) (f : MvPolynomial σ K) :
    evalTestAlg T f = evalTest T f :=
  rfl

/-- Mapping the coefficients of `f` along a `K`-algebra homomorphism `φ : R →ₐ[K] S` commutes with
evaluating any test polynomial `T`. -/
theorem map_evalTestAlg (φ : R →ₐ[K] S) (T : MvPolynomial (σ →₀ ℕ) K) (f : MvPolynomial σ R) :
    φ (evalTestAlg T f) = evalTestAlg T (MvPolynomial.map φ.toRingHom f) := by
  rw [evalTestAlg, evalTestAlg, ← AlgHom.comp_apply]
  have hcomp : φ.comp (MvPolynomial.aeval f.coeff) =
      MvPolynomial.aeval (MvPolynomial.map φ.toRingHom f).coeff := by
    ext e
    simp only [AlgHom.comp_apply, aeval_X, coeff_map]
    rfl
  exact AlgHom.congr_fun hcomp T

private noncomputable def ofPowerSeriesAlgHom (K : Type*) [CommRing K] : K⟦X⟧ →ₐ[K] K⸨X⸩ where
  toRingHom := HahnSeries.ofPowerSeries ℤ K
  commutes' _ := rfl

private noncomputable def constantCoeffAlgHom (K : Type*) [CommRing K] : K⟦X⟧ →ₐ[K] K where
  toRingHom := PowerSeries.constantCoeff
  commutes' a := PowerSeries.constantCoeff_C a

/-- **Border persistence of test polynomials**: if `Q : MvPolynomial σ K⸨X⸩` approximates
`f : MvPolynomial σ K` (`Approximates Q f`) and a test polynomial `T : MvPolynomial (σ →₀ ℕ) K`
vanishes on `Q`, then `T` vanishes on `f`. -/
theorem evalTest_eq_zero_of_approximates {T : MvPolynomial (σ →₀ ℕ) K}
    {Q : MvPolynomial σ K⸨X⸩} {f : MvPolynomial σ K}
    (hQ : Approximates Q f) (hT : evalTestAlg T Q = 0) : evalTest T f = 0 := by
  obtain ⟨Qps, hQps_eq, hQps_const⟩ := hQ.exists_powerSeries_eq
  have hps_zero : evalTestAlg T Qps = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have h1 : ofPowerSeriesAlgHom K (evalTestAlg T Qps) = evalTestAlg T Q := by
      rw [map_evalTestAlg]
      exact congrArg (evalTestAlg T) hQps_eq
    change ofPowerSeriesAlgHom K (evalTestAlg T Qps) = HahnSeries.ofPowerSeries ℤ K 0
    rw [h1, hT, map_zero]
  have h2 : constantCoeffAlgHom K (evalTestAlg T Qps) = evalTest T f := by
    rw [map_evalTestAlg, evalTestAlg_self]
    exact congrArg (evalTest T) hQps_const
  rw [← h2, hps_zero, map_zero]

/-- **Border circuit obstruction**: if a test polynomial `T` vanishes on every `K⸨X⸩`-polynomial
computed within `s` nodes and `evalTest T f ≠ 0`, then `¬ ApproximatedWithin f s`. -/
theorem not_approximatedWithin_of_testPoly {T : MvPolynomial (σ →₀ ℕ) K}
    {f : MvPolynomial σ K} {s : ℕ}
    (heasy : ∀ Q : MvPolynomial σ K⸨X⸩, ComputedWithin Q s → evalTestAlg T Q = 0)
    (hhard : evalTest T f ≠ 0) : ¬ ApproximatedWithin f s := by
  rintro ⟨Q, hQ, hc⟩
  exact hhard (evalTest_eq_zero_of_approximates hQ (heasy Q hc))

/-- **Border determinantal obstruction**: if `T` vanishes on `A.det` for every `m × m` matrix `A`
of affine-linear polynomials over `K⸨X⸩` and `evalTest T f ≠ 0`, then
`¬ HasBorderDeterminantalRepresentation f m`. -/
theorem not_hasBorderDeterminantalRepresentation_of_testPoly {T : MvPolynomial (σ →₀ ℕ) K}
    {f : MvPolynomial σ K} {m : ℕ}
    (heasy : ∀ A : Matrix (Fin m) (Fin m) (MvPolynomial σ K⸨X⸩),
      (∀ i j, (A i j).totalDegree ≤ 1) → evalTestAlg T A.det = 0)
    (hhard : evalTest T f ≠ 0) : ¬ HasBorderDeterminantalRepresentation f m := by
  intro hrep
  obtain ⟨A, hA, hQ⟩ := hasBorderDeterminantalRepresentation_iff_exists_matrix.1 hrep
  exact hhard (evalTest_eq_zero_of_approximates hQ (heasy A hA))

/-- Monotone `ℕ∞` lower-bound form of `not_hasBorderDeterminantalRepresentation_of_testPoly`. -/
theorem lt_borderDeterminantalComplexity_of_testPoly {T : MvPolynomial (σ →₀ ℕ) K}
    {f : MvPolynomial σ K} {m : ℕ}
    (heasy : ∀ A : Matrix (Fin m) (Fin m) (MvPolynomial σ K⸨X⸩),
      (∀ i j, (A i j).totalDegree ≤ 1) → evalTestAlg T A.det = 0)
    (hhard : evalTest T f ≠ 0) : (m : ℕ∞) < borderDeterminantalComplexity f := by
  rw [lt_iff_not_ge]
  intro hle
  obtain ⟨k, hk, hkeq⟩ :=
    exists_hasBorderDeterminantalRepresentation_eq_borderDeterminantalComplexity f
  have hkm : k ≤ m := by
    have hle' : (k : ℕ∞) ≤ (m : ℕ∞) := hkeq ▸ hle
    exact_mod_cast hle'
  exact not_hasBorderDeterminantalRepresentation_of_testPoly heasy hhard (hk.mono hkm)

end TestEval

/-! ### Dual linear change-of-variables action on test polynomials -/

section LinearTestAction

variable {K R σ : Type*} [CommRing K] [CommRing R] [Algebra K R] [Fintype σ] [DecidableEq σ]

private noncomputable def homogeneousExponents (σ : Type*) [Fintype σ] [DecidableEq σ] (d : ℕ) :
    Finset (σ →₀ ℕ) :=
  ((Fintype.piFinset fun _ : σ => Finset.range (d + 1)).image
    Finsupp.equivFunOnFinite.symm).filter fun b => b.sum (fun _ k => k) = d

private theorem mem_homogeneousExponents {d : ℕ} {b : σ →₀ ℕ} :
    b ∈ homogeneousExponents σ d ↔ b.sum (fun _ k => k) = d := by
  simp only [homogeneousExponents, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hsum
  refine ⟨fun i => b i, fun i => ?_, ?_⟩
  · have hle : b i ≤ b.sum (fun _ k => k) := by
      by_cases hi : i ∈ b.support
      · exact Finset.single_le_sum (f := fun j => b j) (fun _ _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.1 hi]
        exact Nat.zero_le _
    dsimp only
    omega
  · ext i
    rfl

omit [DecidableEq σ] in
private theorem linearSubst_monomial_isHomogeneous (A : Matrix σ σ K) (b : σ →₀ ℕ) :
    (linearSubst A (monomial b (1 : K))).IsHomogeneous (b.sum fun _ k => k) := by
  rw [linearSubst, aeval_monomial, map_one, one_mul, Finsupp.prod]
  have hlin (i : σ) : (∑ j : σ, C (A i j) * X j : MvPolynomial σ K).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ => by
      simpa only [zero_add] using (isHomogeneous_C σ (A i j)).mul (isHomogeneous_X K j)
  simpa only [Finsupp.sum] using
    IsHomogeneous.prod b.support (fun i => (∑ j : σ, C (A i j) * X j) ^ b i) (fun i => b i)
      (fun i _ => by simpa only [one_mul] using (hlin i).pow (b i))

omit [DecidableEq σ] in
private theorem coeff_linearSubst_monomial_eq_zero_of_ne (A : Matrix σ σ K) {b e : σ →₀ ℕ}
    (hne : b.sum (fun _ k => k) ≠ e.sum (fun _ k => k)) :
    (linearSubst A (monomial b (1 : K))).coeff e = 0 := by
  by_contra h0
  exact hne ((linearSubst_monomial_isHomogeneous A b).degree_eq_sum_deg_support
    (mem_support_iff.2 h0))

omit [DecidableEq σ] in
private theorem coeff_linearSubst_map_monomial (A : Matrix σ σ K) (b e : σ →₀ ℕ) :
    (linearSubst (A.map (algebraMap K R)) (monomial b (1 : R))).coeff e =
      algebraMap K R ((linearSubst A (monomial b (1 : K))).coeff e) := by
  rw [← coeff_map]
  have hcomp :
      (MvPolynomial.map (algebraMap K R)).comp (linearSubst A).toRingHom =
        (linearSubst (A.map (algebraMap K R))).toRingHom.comp
          (MvPolynomial.map (algebraMap K R)) := by
    ext c
    · simp [linearSubst]
    · simp [linearSubst, map_sum, map_mul, map_C, map_X]
  have h := RingHom.congr_fun hcomp (monomial b (1 : K))
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_monomial,
    map_one] at h
  exact congrArg (fun p : MvPolynomial σ R => p.coeff e) h.symm

private theorem coeff_linearSubst_eq_sum_homogeneousExponents (A : Matrix σ σ K)
    (f : MvPolynomial σ R) (e : σ →₀ ℕ) :
    (linearSubst (A.map (algebraMap K R)) f).coeff e =
      ∑ b ∈ homogeneousExponents σ (e.sum fun _ k => k),
        algebraMap K R ((linearSubst A (monomial b (1 : K))).coeff e) * f.coeff b := by
  classical
  have h1 : (linearSubst (A.map (algebraMap K R)) f).coeff e =
      ∑ b ∈ f.support,
        algebraMap K R ((linearSubst A (monomial b (1 : K))).coeff e) * f.coeff b := by
    conv_lhs => rw [f.as_sum, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_one (f.coeff b), ← C_mul_monomial, map_mul, algHom_C, algebraMap_eq, coeff_C_mul,
      coeff_linearSubst_map_monomial, mul_one, mul_comm]
  rw [h1]
  refine Finset.sum_subset_zero_on_sdiff (s₁ := f.support)
    (s₂ := f.support ∪ homogeneousExponents σ (e.sum fun _ k => k)) Finset.subset_union_left
    (fun b hb => ?_) (fun _ _ => rfl) |>.trans ?_
  · rw [Finset.mem_sdiff] at hb
    rw [notMem_support_iff.1 hb.2, mul_zero]
  · symm
    refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_right (fun b hb => ?_)
      (fun _ _ => rfl)
    rw [Finset.mem_sdiff, mem_homogeneousExponents] at hb
    rw [coeff_linearSubst_monomial_eq_zero_of_ne A hb.2, map_zero, zero_mul]

private noncomputable def coeffLinearForm (A : Matrix σ σ K) (e : σ →₀ ℕ) :
    MvPolynomial (σ →₀ ℕ) K :=
  ∑ b ∈ homogeneousExponents σ (e.sum fun _ k => k),
    C ((linearSubst A (monomial b (1 : K))).coeff e) * X b

/-- Induced dual `K`-algebra endomorphism on test polynomials `MvPolynomial (σ →₀ ℕ) K`
associated to a linear change of variables `A : Matrix σ σ K` ([Grochow2015]). -/
noncomputable def testLinearAct (A : Matrix σ σ K) :
    MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K :=
  MvPolynomial.aeval (coeffLinearForm A)

/-- **Exact duality** between `testLinearAct A` on test polynomials and `linearSubst A` on input
polynomials, valid over every `K`-algebra `R` (including `K`, `K⟦X⟧`, and `K⸨X⸩`). -/
theorem evalTestAlg_testLinearAct (A : Matrix σ σ K) (T : MvPolynomial (σ →₀ ℕ) K)
    (f : MvPolynomial σ R) :
    evalTestAlg (testLinearAct A T) f =
      evalTestAlg T (linearSubst (A.map (algebraMap K R)) f) := by
  rw [evalTestAlg, evalTestAlg, testLinearAct, ← AlgHom.comp_apply]
  have hcomp :
      (MvPolynomial.aeval f.coeff).comp (MvPolynomial.aeval (coeffLinearForm A)) =
        MvPolynomial.aeval (linearSubst (A.map (algebraMap K R)) f).coeff := by
    ext e
    simp only [AlgHom.comp_apply, aeval_X, coeffLinearForm, map_sum, map_mul, algHom_C]
    exact (coeff_linearSubst_eq_sum_homogeneousExponents A f e).symm
  exact AlgHom.congr_fun hcomp T

/-- Base-ring specialization of `evalTestAlg_testLinearAct`. -/
theorem evalTest_testLinearAct (A : Matrix σ σ K) (T : MvPolynomial (σ →₀ ℕ) K)
    (f : MvPolynomial σ K) :
    evalTest (testLinearAct A T) f = evalTest T (linearSubst A f) := by
  have h := evalTestAlg_testLinearAct (R := K) A T f
  have hmap : A.map (algebraMap K K) = A := by
    ext i j
    rfl
  rwa [hmap, evalTestAlg_self, evalTestAlg_self] at h

/-- Identity law: `testLinearAct 1 = id`. -/
@[simp]
theorem testLinearAct_one (T : MvPolynomial (σ →₀ ℕ) K) :
    testLinearAct (1 : Matrix σ σ K) T = T := by
  have hcomp : testLinearAct (1 : Matrix σ σ K) = AlgHom.id K (MvPolynomial (σ →₀ ℕ) K) := by
    apply MvPolynomial.algHom_ext
    intro e
    simp only [testLinearAct, aeval_X, AlgHom.id_apply, coeffLinearForm]
    rw [Finset.sum_eq_single e]
    · simp [linearSubst_one]
    · intro b _ hbe
      rw [linearSubst_one, coeff_monomial, ite_eq_right (Ne.symm hbe), map_zero, zero_mul]
    · intro he
      exact absurd (mem_homogeneousExponents.2 rfl) he
  exact AlgHom.congr_fun hcomp T

/-- Left-action composition law: `testLinearAct A (testLinearAct B T) = testLinearAct (A * B) T`
holds as a formal polynomial identity over every commutative ring `K`. -/
theorem testLinearAct_mul (A B : Matrix σ σ K) (T : MvPolynomial (σ →₀ ℕ) K) :
    testLinearAct A (testLinearAct B T) = testLinearAct (A * B) T := by
  have hcomp : (testLinearAct A).comp (testLinearAct B) = testLinearAct (A * B) := by
    apply MvPolynomial.algHom_ext
    intro e
    simp only [AlgHom.comp_apply, testLinearAct, aeval_X]
    conv_lhs => rw [coeffLinearForm, map_sum]
    have hexp :
        (∑ c ∈ homogeneousExponents σ (e.sum fun _ k => k),
          MvPolynomial.aeval (coeffLinearForm A)
            (C ((linearSubst B (monomial c (1 : K))).coeff e) * X c)) =
        ∑ b ∈ homogeneousExponents σ (e.sum fun _ k => k),
          C (∑ c ∈ homogeneousExponents σ (e.sum fun _ k => k),
              (linearSubst B (monomial c (1 : K))).coeff e *
                (linearSubst A (monomial b (1 : K))).coeff c) * X b := by
      have hterm : ∀ c ∈ homogeneousExponents σ (e.sum fun _ k => k),
          MvPolynomial.aeval (coeffLinearForm A)
            (C ((linearSubst B (monomial c (1 : K))).coeff e) * X c) =
          ∑ b ∈ homogeneousExponents σ (e.sum fun _ k => k),
            C ((linearSubst B (monomial c (1 : K))).coeff e *
              (linearSubst A (monomial b (1 : K))).coeff c) * X b := by
        intro c hc
        have hdegc : c.sum (fun _ k => k) = e.sum (fun _ k => k) := mem_homogeneousExponents.1 hc
        simp only [map_mul, algHom_C, algebraMap_eq, aeval_X, coeffLinearForm, hdegc,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, ← map_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_sum, Finset.sum_mul]
    rw [hexp, coeffLinearForm]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 2
    have hmul := coeff_linearSubst_eq_sum_homogeneousExponents (R := K) B
      (linearSubst A (monomial b (1 : K))) e
    have hBmap : B.map (algebraMap K K) = B := by
      ext i j
      rfl
    rw [hBmap, linearSubst_linearSubst] at hmul
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hmul.symm
  exact AlgHom.congr_fun hcomp T

/-- Left `GL_σ(K)` action on test polynomials `MvPolynomial (σ →₀ ℕ) K` via `testLinearAct`. -/
noncomputable def glTestAct (K : Type*) [CommRing K] (σ : Type*) [Fintype σ] [DecidableEq σ] :
    Matrix.GeneralLinearGroup σ K →* (MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K) where
  toFun g := testLinearAct g.val
  map_one' := AlgHom.ext fun T => testLinearAct_one T
  map_mul' g h := AlgHom.ext fun T => (testLinearAct_mul g.val h.val T).symm

end LinearTestAction

/-! ### Test `G`-modules, separating modules, invariant correspondence, and pullback -/

section SeparatingModules

variable {K G σ : Type*} [CommRing K] [Group G]

/-- The algebraic vanishing set of a collection `S` of test polynomials ([Grochow2015]):
all input polynomials `f : MvPolynomial σ K` on which every `T ∈ S` vanishes. -/
@[expose] def vanishingSet (S : Set (MvPolynomial (σ →₀ ℕ) K)) : Set (MvPolynomial σ K) :=
  {f | ∀ T ∈ S, evalTest T f = 0}

/-- A `K`-submodule `M` of test polynomials is a **test `G`-module** under `act` if it is
`G`-stable ([Grochow2015]). Pair with `Module.Finite K M` for finite-dimensional test modules. -/
@[expose] def IsTestModule (act : G →* (MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K))
    (M : Submodule K (MvPolynomial (σ →₀ ℕ) K)) : Prop :=
  ∀ (g : G) (T : MvPolynomial (σ →₀ ℕ) K), T ∈ M → act g T ∈ M

/-- A **separating `G`-module** for `C_hard ⊄ C_easy` ([Grochow2015]): a finitely generated test
`G`-module `M` vanishing on every `f ∈ C_easy` and failing to vanish on some `f_hard ∈ C_hard`. -/
@[expose] def IsSeparatingModule
    (act : G →* (MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K))
    (M : Submodule K (MvPolynomial (σ →₀ ℕ) K))
    (C_easy C_hard : Set (MvPolynomial σ K)) : Prop :=
  IsTestModule act M ∧ Module.Finite K M ∧
    C_easy ⊆ vanishingSet (M : Set (MvPolynomial (σ →₀ ℕ) K)) ∧
    ∃ f ∈ C_hard, f ∉ vanishingSet (M : Set (MvPolynomial (σ →₀ ℕ) K))

/-- A separating module immediately implies `¬ C_hard ⊆ C_easy`. -/
theorem IsSeparatingModule.not_subset
    {act : G →* (MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K)}
    {M : Submodule K (MvPolynomial (σ →₀ ℕ) K)} {C_easy C_hard : Set (MvPolynomial σ K)}
    (h : IsSeparatingModule act M C_easy C_hard) : ¬ C_hard ⊆ C_easy := by
  intro hsub
  obtain ⟨_, _, heasy, f, hf_hard, hf_not⟩ := h
  exact hf_not (heasy (hsub hf_hard))

/-- The `K`-linear span of all `G`-translates `{act g T | g ∈ G, T ∈ S}` ([Grochow2015]). -/
noncomputable def orbitSpan
    (act : G →* (MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K))
    (S : Set (MvPolynomial (σ →₀ ℕ) K)) : Submodule K (MvPolynomial (σ →₀ ℕ) K) :=
  Submodule.span K {U | ∃ (g : G) (T : MvPolynomial (σ →₀ ℕ) K), T ∈ S ∧ U = act g T}

/-- `orbitSpan act S` is always a test `G`-module. -/
theorem isTestModule_orbitSpan
    (act : G →* (MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K))
    (S : Set (MvPolynomial (σ →₀ ℕ) K)) : IsTestModule act (orbitSpan act S) := by
  intro g U hU
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hU
  · rintro _ ⟨h, T, hT, rfl⟩
    refine Submodule.subset_span ⟨g * h, T, hT, ?_⟩
    rw [map_mul]
    rfl
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro u v _ _ ihu ihv
    rw [map_add]
    exact Submodule.add_mem _ ihu ihv
  · intro r u _ ihu
    rw [map_smul]
    exact Submodule.smul_mem _ r ihu

/-- When `G` is finite and `s` is a finite set of test polynomials, `orbitSpan act s` is finitely
generated over `K` ([Grochow2015]). -/
theorem finite_orbitSpan_of_finite [Finite G]
    (act : G →* (MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K))
    (s : Finset (MvPolynomial (σ →₀ ℕ) K)) :
    Module.Finite K (orbitSpan act (s : Set (MvPolynomial (σ →₀ ℕ) K))) := by
  let gen : Set (MvPolynomial (σ →₀ ℕ) K) :=
    {U | ∃ (g : G) (T : MvPolynomial (σ →₀ ℕ) K), T ∈ (s : Set _) ∧ U = act g T}
  have hfin : gen.Finite := by
    have heq : gen =
        (fun p : G × MvPolynomial (σ →₀ ℕ) K => act p.1 p.2) ''
          ((Set.univ : Set G) ×ˢ (s : Set _)) := by
      ext U
      simp only [gen, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
        Prod.exists]
      exact ⟨fun ⟨g, T, hT, hU⟩ => ⟨g, T, hT, hU.symm⟩,
        fun ⟨g, T, hT, hU⟩ => ⟨g, T, hT, hU.symm⟩⟩
    rw [heq]
    exact (Set.finite_univ.prod s.finite_toSet).image _
  exact Module.Finite.span_of_finite K hfin

/-- `evalTest` vanishing extends linearly from a set `S` to `Submodule.span K S`. -/
theorem vanishingSet_span (S : Set (MvPolynomial (σ →₀ ℕ) K)) :
    vanishingSet (Submodule.span K S : Set (MvPolynomial (σ →₀ ℕ) K)) = vanishingSet S := by
  ext f
  simp only [vanishingSet, Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro h T hT
    exact h T (Submodule.subset_span hT)
  · intro h T hT
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hT
    · exact fun U hU => h U hU
    · exact map_zero _
    · intro u v _ _ ihu ihv
      rw [evalTest, map_add]
      change evalTest u f + evalTest v f = 0
      rw [ihu, ihv, add_zero]
    · intro r u _ ihu
      rw [evalTest, smul_eq_C_mul, map_mul]
      change evalTest (C r) f * evalTest u f = 0
      rw [ihu, mul_zero]

/-- If `M` is a test `G`-module and `act` is dual to an input action
`inAct : G → MvPolynomial σ K → MvPolynomial σ K`
(`evalTest (act g T) f = evalTest T (inAct g f)`), then `vanishingSet M` is closed under `inAct`
([Grochow2015]). -/
theorem isInvariant_vanishingSet_of_isTestModule
    {act : G →* (MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K)}
    {inAct : G → MvPolynomial σ K → MvPolynomial σ K}
    (hdual : ∀ g T f, evalTest (act g T) f = evalTest T (inAct g f))
    {M : Submodule K (MvPolynomial (σ →₀ ℕ) K)} (hM : IsTestModule act M)
    {f : MvPolynomial σ K} (hf : f ∈ vanishingSet (M : Set (MvPolynomial (σ →₀ ℕ) K))) (g : G) :
    inAct g f ∈ vanishingSet (M : Set (MvPolynomial (σ →₀ ℕ) K)) := by
  intro T hT
  rw [← hdual g T f]
  exact hf (act g T) (hM g T hT)

/-- Maximality of `orbitSpan` ([Grochow2015]): for any set `S` of test polynomials,
`vanishingSet (orbitSpan act S)` is contained in `vanishingSet S` and contains every
`inAct`-invariant subset `P ⊆ vanishingSet S`. -/
theorem subset_vanishingSet_orbitSpan_iff
    {act : G →* (MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K)}
    {inAct : G → MvPolynomial σ K → MvPolynomial σ K}
    (hdual : ∀ g T f, evalTest (act g T) f = evalTest T (inAct g f))
    (S : Set (MvPolynomial (σ →₀ ℕ) K)) {P : Set (MvPolynomial σ K)}
    (hP : ∀ g, ∀ f ∈ P, inAct g f ∈ P) :
    P ⊆ vanishingSet (orbitSpan act S : Set (MvPolynomial (σ →₀ ℕ) K)) ↔ P ⊆ vanishingSet S := by
  rw [orbitSpan, vanishingSet_span]
  constructor
  · intro h f hf T hT
    have h1 : act 1 T = T := by
      rw [map_one]
      rfl
    exact h hf T ⟨1, T, hT, h1.symm⟩
  · rintro h f hf _ ⟨g, T, hT, rfl⟩
    rw [hdual g T f]
    exact h (hP g f hf) T hT

/-- Finite-group correspondence ([Grochow2015]): any `G`-invariant property defined by finitely
many test polynomials `s` for a finite group `G` is defined by the finitely generated test
`G`-module `orbitSpan act s`. -/
theorem exists_finite_testModule_of_isInvariant_vanishingSet [Finite G]
    (act : G →* (MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K))
    {inAct : G → MvPolynomial σ K → MvPolynomial σ K}
    (hdual : ∀ g T f, evalTest (act g T) f = evalTest T (inAct g f))
    (s : Finset (MvPolynomial (σ →₀ ℕ) K))
    (hinv : ∀ g, ∀ f ∈ vanishingSet (s : Set (MvPolynomial (σ →₀ ℕ) K)),
      inAct g f ∈ vanishingSet (s : Set (MvPolynomial (σ →₀ ℕ) K))) :
    ∃ M : Submodule K (MvPolynomial (σ →₀ ℕ) K),
      IsTestModule act M ∧ Module.Finite K M ∧
      vanishingSet (M : Set (MvPolynomial (σ →₀ ℕ) K)) =
        vanishingSet (s : Set (MvPolynomial (σ →₀ ℕ) K)) := by
  let S : Set (MvPolynomial (σ →₀ ℕ) K) := (s : Set (MvPolynomial (σ →₀ ℕ) K))
  refine ⟨orbitSpan act S, isTestModule_orbitSpan act S, finite_orbitSpan_of_finite act s,
    Set.Subset.antisymm ?_ ?_⟩
  · intro f hf T hT
    have h1 : act 1 T = T := by
      rw [map_one]
      rfl
    exact hf T (Submodule.subset_span ⟨1, T, hT, h1.symm⟩)
  · exact (subset_vanishingSet_orbitSpan_iff hdual S hinv).2 Set.Subset.rfl

/-- **Equivariant pullback of separating modules** ([Grochow2015]): if `φ` is a polynomial map on
input polynomials with `G`-equivariant dual pullback `φStar` on test polynomials
(`evalTest (φStar T) f = evalTest T (φ f)`), then pushing a separating `G`-module `M` forward along
`φStar` separates `C_hard` from `C_easy` whenever `M` separates `φ '' C_hard` from `φ '' C_easy`. -/
theorem IsSeparatingModule.pullback {τ : Type*}
    {actσ : G →* (MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K)}
    {actτ : G →* (MvPolynomial (τ →₀ ℕ) K →ₐ[K] MvPolynomial (τ →₀ ℕ) K)}
    (φ : MvPolynomial σ K → MvPolynomial τ K)
    (φStar : MvPolynomial (τ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K)
    (hdual : ∀ T f, evalTest (φStar T) f = evalTest T (φ f))
    (hequiv : ∀ g T, actσ g (φStar T) = φStar (actτ g T))
    {M : Submodule K (MvPolynomial (τ →₀ ℕ) K)} {C_easy C_hard : Set (MvPolynomial σ K)}
    (hsep : IsSeparatingModule actτ M (φ '' C_easy) (φ '' C_hard)) :
    IsSeparatingModule actσ (M.map φStar.toLinearMap) C_easy C_hard := by
  obtain ⟨hM, hfin, heasy, _, ⟨f, hf_hard, rfl⟩, hf_not⟩ := hsep
  refine ⟨?_, ?_, ?_, f, hf_hard, ?_⟩
  · rintro g _ ⟨T, hT, rfl⟩
    exact ⟨actτ g T, hM g T hT, (hequiv g T).symm⟩
  · exact Module.Finite.map M φStar.toLinearMap
  · rintro g hg _ ⟨T, hT, rfl⟩
    rw [AlgHom.toLinearMap_apply, hdual T g]
    exact heasy ⟨g, hg, rfl⟩ T hT
  · intro hf_van
    apply hf_not
    intro T hT
    rw [← hdual T f]
    exact hf_van (φStar T) ⟨T, hT, rfl⟩

/-- The **border closure** of a class `C_laurent` of `K⸨X⸩`-polynomials: all `f : MvPolynomial σ K`
approximated (`Approximates Q f`) by some `Q ∈ C_laurent`. -/
@[expose] def borderClosure (C_laurent : Set (MvPolynomial σ K⸨X⸩)) : Set (MvPolynomial σ K) :=
  {f | ∃ Q ∈ C_laurent, Approximates Q f}

/-- **Border-closure strengthening** ([Grochow2015], formalized via algebraic degeneration
`Approximates` over `K⸨X⸩`): if a finite-dimensional test `G`-module `M` vanishes on every
`Q ∈ C_laurent` over `K⸨X⸩` and does not vanish on some `f ∈ C_hard`, then `M` separates `C_hard`
from `borderClosure C_laurent`. -/
theorem IsSeparatingModule.of_vanishes_laurent
    {act : G →* (MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K)}
    {M : Submodule K (MvPolynomial (σ →₀ ℕ) K)}
    {C_laurent : Set (MvPolynomial σ K⸨X⸩)} {C_hard : Set (MvPolynomial σ K)}
    (hM : IsTestModule act M) (hfin : Module.Finite K M)
    (heasy : ∀ Q ∈ C_laurent, ∀ T ∈ M, evalTestAlg T Q = 0)
    (hhard : ∃ f ∈ C_hard, f ∉ vanishingSet (M : Set (MvPolynomial (σ →₀ ℕ) K))) :
    IsSeparatingModule act M (borderClosure C_laurent) C_hard :=
  ⟨hM, hfin, fun _ ⟨Q, hQmem, hQapprox⟩ T hT =>
    evalTest_eq_zero_of_approximates hQapprox (heasy Q hQmem T hT), hhard⟩

end SeparatingModules

/-! ### Witness 1: `GL_2(K)` binary quadratic discriminant separating module -/

section BinaryQuadraticDiscriminant

variable (K : Type*) [CommRing K]

private noncomputable def exp20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
private noncomputable def exp11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
private noncomputable def exp02 : Fin 2 →₀ ℕ := Finsupp.single 1 2

/-- The **binary quadratic discriminant test polynomial** `b² - 4 a c` ([Grochow2015]),
evaluating on `f = a x₀² + b x₀ x₁ + c x₁²` to `b² - 4 a c`. -/
@[expose] noncomputable def discTestPoly : MvPolynomial (Fin 2 →₀ ℕ) K :=
  X (Finsupp.single 0 1 + Finsupp.single 1 1) ^ 2 -
    C 4 * X (Finsupp.single 0 2) * X (Finsupp.single 1 2)

variable {K}

private theorem homogeneousExponents_fin2_two :
    homogeneousExponents (Fin 2) 2 = {exp20, exp11, exp02} := by
  ext b
  rw [mem_homogeneousExponents]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hsum : b.sum (fun _ k => k) = b 0 + b 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  rw [hsum]
  constructor
  · intro h
    have hb0 : b 0 = 0 ∨ b 0 = 1 ∨ b 0 = 2 := by omega
    rcases hb0 with h0 | h0 | h0
    · refine .inr (.inr ?_)
      ext i
      fin_cases i
      · simp [exp02, h0]
      · simp [exp02]
        omega
    · refine .inr (.inl ?_)
      ext i
      fin_cases i
      · simp [exp11, h0]
      · simp [exp11]
        omega
    · refine .inl ?_
      ext i
      fin_cases i
      · simp [exp20, h0]
      · simp [exp20]
        omega
  · rintro (rfl | rfl | rfl) <;> simp [exp20, exp11, exp02]

private theorem exp20_ne_exp11 : exp20 ≠ exp11 := fun h => by
  have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  simp [exp20, exp11] at this

private theorem exp20_ne_exp02 : exp20 ≠ exp02 := fun h => by
  have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  simp [exp20, exp02] at this

private theorem exp11_ne_exp02 : exp11 ≠ exp02 := fun h => by
  have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  simp [exp11, exp02] at this

private theorem monomial_single_two {R : Type*} [CommRing R] (i : Fin 2) :
    monomial (Finsupp.single i 2) (1 : R) = X i ^ 2 := by
  rw [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem monomial_exp11 {R : Type*} [CommRing R] :
    monomial exp11 (1 : R) = X 0 * X 1 := by
  rw [exp11, X, X, monomial_mul_monomial, one_mul]

private theorem linear_sq_eq_monomials {R : Type*} [CommRing R] (u v : R) :
    (C u * X 0 + C v * X 1 : MvPolynomial (Fin 2) R) ^ 2 =
      monomial exp20 (u ^ 2) + monomial exp11 (2 * u * v) + monomial exp02 (v ^ 2) := by
  rw [← mul_one (u ^ 2), ← C_mul_monomial, ← mul_one (2 * u * v), ← C_mul_monomial,
    ← mul_one (v ^ 2), ← C_mul_monomial, exp20, exp02, monomial_single_two, monomial_exp11,
    monomial_single_two]
  simp only [map_pow, map_mul, map_ofNat]
  ring

private theorem linear_mul_eq_monomials {R : Type*} [CommRing R] (u v w z : R) :
    (C u * X 0 + C v * X 1 : MvPolynomial (Fin 2) R) * (C w * X 0 + C z * X 1) =
      monomial exp20 (u * w) + monomial exp11 (u * z + v * w) + monomial exp02 (v * z) := by
  rw [← mul_one (u * w), ← C_mul_monomial, ← mul_one (u * z + v * w), ← C_mul_monomial,
    ← mul_one (v * z), ← C_mul_monomial, exp20, exp02, monomial_single_two, monomial_exp11,
    monomial_single_two]
  simp only [map_add, map_mul]
  ring

private theorem coeff_quadratic_triple {R : Type*} [CommRing R] (a b c : R) :
    (monomial exp20 a + monomial exp11 b + monomial exp02 c).coeff exp20 = a ∧
    (monomial exp20 a + monomial exp11 b + monomial exp02 c).coeff exp11 = b ∧
    (monomial exp20 a + monomial exp11 b + monomial exp02 c).coeff exp02 = c := by
  simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_monomial,
    exp20_ne_exp11, exp20_ne_exp02, exp11_ne_exp02, exp20_ne_exp11.symm, exp20_ne_exp02.symm,
    exp11_ne_exp02.symm, ite_true, ite_false, add_zero, zero_add, and_self]

private theorem coeff_linearSubst_fin2 (A : Matrix (Fin 2) (Fin 2) K) :
    (linearSubst A (monomial exp20 (1 : K))).coeff exp20 = A 0 0 ^ 2 ∧
    (linearSubst A (monomial exp11 (1 : K))).coeff exp20 = A 0 0 * A 1 0 ∧
    (linearSubst A (monomial exp02 (1 : K))).coeff exp20 = A 1 0 ^ 2 ∧
    (linearSubst A (monomial exp20 (1 : K))).coeff exp11 = 2 * A 0 0 * A 0 1 ∧
    (linearSubst A (monomial exp11 (1 : K))).coeff exp11 = A 0 0 * A 1 1 + A 0 1 * A 1 0 ∧
    (linearSubst A (monomial exp02 (1 : K))).coeff exp11 = 2 * A 1 0 * A 1 1 ∧
    (linearSubst A (monomial exp20 (1 : K))).coeff exp02 = A 0 1 ^ 2 ∧
    (linearSubst A (monomial exp11 (1 : K))).coeff exp02 = A 0 1 * A 1 1 ∧
    (linearSubst A (monomial exp02 (1 : K))).coeff exp02 = A 1 1 ^ 2 := by
  have hX (i : Fin 2) : linearSubst A (X i : MvPolynomial (Fin 2) K) =
      C (A i 0) * X 0 + C (A i 1) * X 1 := by
    simp [linearSubst, Fin.sum_univ_two]
  have hsq (i : Fin 2) : linearSubst A (monomial (Finsupp.single i 2) (1 : K)) =
      monomial exp20 (A i 0 ^ 2) + monomial exp11 (2 * A i 0 * A i 1) +
        monomial exp02 (A i 1 ^ 2) := by
    rw [monomial_single_two, map_pow, hX, linear_sq_eq_monomials]
  have h11 : linearSubst A (monomial exp11 (1 : K)) =
      monomial exp20 (A 0 0 * A 1 0) + monomial exp11 (A 0 0 * A 1 1 + A 0 1 * A 1 0) +
        monomial exp02 (A 0 1 * A 1 1) := by
    rw [monomial_exp11, map_mul, hX 0, hX 1, linear_mul_eq_monomials]
  obtain ⟨a1, a2, a3⟩ := coeff_quadratic_triple (A 0 0 ^ 2) (2 * A 0 0 * A 0 1) (A 0 1 ^ 2)
  obtain ⟨b1, b2, b3⟩ :=
    coeff_quadratic_triple (A 0 0 * A 1 0) (A 0 0 * A 1 1 + A 0 1 * A 1 0) (A 0 1 * A 1 1)
  obtain ⟨c1, c2, c3⟩ := coeff_quadratic_triple (A 1 0 ^ 2) (2 * A 1 0 * A 1 1) (A 1 1 ^ 2)
  rw [show linearSubst A (monomial exp20 (1 : K)) = _ from hsq 0, h11,
    show linearSubst A (monomial exp02 (1 : K)) = _ from hsq 1]
  exact ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3⟩

/-- **`GL_2(K)` relative-invariance of the binary quadratic discriminant** ([Grochow2015]):
as a formal polynomial identity over every commutative ring `K`,
`testLinearAct A (discTestPoly K) = C (A.det ^ 2) * discTestPoly K`. -/
theorem testLinearAct_discTestPoly (A : Matrix (Fin 2) (Fin 2) K) :
    testLinearAct A (discTestPoly K) = C (A.det ^ 2) * discTestPoly K := by
  have hd20 : exp20.sum (fun _ k => k) = 2 := by simp [exp20]
  have hd11 : exp11.sum (fun _ k => k) = 2 := by simp [exp11, Finsupp.sum_add_index']
  have hd02 : exp02.sum (fun _ k => k) = 2 := by simp [exp02]
  obtain ⟨c20_20, c11_20, c02_20, c20_11, c11_11, c02_11, c20_02, c11_02, c02_02⟩ :=
    coeff_linearSubst_fin2 A
  have hf (e : Fin 2 →₀ ℕ) (he : e.sum (fun _ k => k) = 2) :
      coeffLinearForm A e =
        C ((linearSubst A (monomial exp20 (1 : K))).coeff e) * X exp20 +
        C ((linearSubst A (monomial exp11 (1 : K))).coeff e) * X exp11 +
        C ((linearSubst A (monomial exp02 (1 : K))).coeff e) * X exp02 := by
    rw [coeffLinearForm, he, homogeneousExponents_fin2_two]
    rw [Finset.sum_insert (by simp [exp20_ne_exp11, exp20_ne_exp02])]
    rw [Finset.sum_insert (by simp [exp11_ne_exp02])]
    rw [Finset.sum_singleton, add_assoc]
  have hdisc : discTestPoly K = X exp11 ^ 2 - C 4 * X exp20 * X exp02 := rfl
  simp only [hdisc, testLinearAct, map_sub, map_pow, map_mul, algHom_C, algebraMap_eq,
    aeval_X, hf exp20 hd20, hf exp11 hd11, hf exp02 hd02, c20_20, c11_20, c02_20, c20_11, c11_11,
    c02_11, c20_02, c11_02, c02_02, Matrix.det_fin_two]
  simp only [map_add, map_mul, map_ofNat]
  ring

private theorem isTestModule_span_discTestPoly :
    IsTestModule (glTestAct K (Fin 2)) (Submodule.span K {discTestPoly K}) := by
  intro g T hT
  rw [Submodule.mem_span_singleton] at hT ⊢
  obtain ⟨r, rfl⟩ := hT
  refine ⟨r * g.val.det ^ 2, ?_⟩
  symm
  change testLinearAct g.val (r • discTestPoly K) = (r * g.val.det ^ 2) • discTestPoly K
  rw [map_smul, testLinearAct_discTestPoly, ← smul_eq_C_mul, smul_smul, mul_comm]

private theorem evalTestAlg_discTestPoly_sq {R : Type*} [CommRing R] [Algebra K R]
    {L : MvPolynomial (Fin 2) R} (hL : L.IsHomogeneous 1) :
    evalTestAlg (discTestPoly K) (L ^ 2) = 0 := by
  have hL_eq :
      L = C (L.coeff (Finsupp.single 0 1)) * X 0 + C (L.coeff (Finsupp.single 1 1)) * X 1 := by
    ext d
    simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_C_mul, coeff_X, mul_ite,
      mul_one, mul_zero]
    by_cases hd : d.sum (fun _ k => k) = 1
    · have hsum : d 0 + d 1 = 1 := by
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hd
      have h01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        simp at this
      have hcases : d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := by
        by_cases h0 : d 0 = 1
        · refine .inl ?_
          ext i
          fin_cases i
          · simp [h0]
          · simp
            omega
        · refine .inr ?_
          ext i
          fin_cases i <;> simp <;> omega
      rcases hcases with rfl | rfl
      · simp [h01]
      · simp [h01.symm]
    · have h0 : L.coeff d = 0 := by
        by_contra hne
        exact hd (hL.degree_eq_sum_deg_support (mem_support_iff.2 hne)).symm
      have hn0 : Finsupp.single (0 : Fin 2) 1 ≠ d := fun h => hd (by simp [← h])
      have hn1 : Finsupp.single (1 : Fin 2) 1 ≠ d := fun h => hd (by simp [← h])
      rw [h0, ite_eq_right hn0.symm, ite_eq_right hn1.symm, add_zero]
  set u := L.coeff (Finsupp.single 0 1)
  set v := L.coeff (Finsupp.single 1 1)
  have hsq : L ^ 2 =
      monomial exp20 (u ^ 2) + monomial exp11 (2 * u * v) + monomial exp02 (v ^ 2) := by
    rw [hL_eq, linear_sq_eq_monomials]
  obtain ⟨hc20, hc11, hc02⟩ := coeff_quadratic_triple (u ^ 2) (2 * u * v) (v ^ 2)
  have hdisc : discTestPoly K = X exp11 ^ 2 - C 4 * X exp20 * X exp02 := rfl
  rw [hsq, evalTestAlg, hdisc]
  simp only [map_sub, map_pow, map_mul, aeval_X, hc20, hc11, hc02, map_ofNat]
  ring

private theorem evalTest_discTestPoly_X_mul_X :
    evalTest (discTestPoly K) (X 0 * X 1 : MvPolynomial (Fin 2) K) = 1 := by
  have hdisc : discTestPoly K = X exp11 ^ 2 - C 4 * X exp20 * X exp02 := rfl
  rw [← monomial_exp11, evalTest, hdisc]
  simp only [map_sub, map_pow, map_mul, eval_C, eval_X, coeff_monomial, exp11_ne_exp02.symm,
    exp20_ne_exp11, ite_true, ite_false, mul_zero, sub_zero, one_pow]

/-- **Concrete separating `GL_2(K)`-module witness** ([Grochow2015]): over every nontrivial
commutative ring `K`, `K ∙ discTestPoly K` separates `{X 0 * X 1}` from the border closure of
squares of binary homogeneous linear forms. -/
theorem isSeparatingModule_discTestPoly [Nontrivial K] :
    IsSeparatingModule (glTestAct K (Fin 2)) (Submodule.span K {discTestPoly K})
      (borderClosure {Q : MvPolynomial (Fin 2) K⸨X⸩ | ∃ L, L.IsHomogeneous 1 ∧ Q = L ^ 2})
      {X 0 * X 1} := by
  refine IsSeparatingModule.of_vanishes_laurent isTestModule_span_discTestPoly
    (Module.Finite.span_of_finite K (Set.finite_singleton _)) ?_ ?_
  · rintro Q ⟨L, hL, rfl⟩ T hT
    rw [Submodule.mem_span_singleton] at hT
    obtain ⟨r, rfl⟩ := hT
    rw [evalTestAlg, smul_eq_C_mul, map_mul]
    change evalTestAlg (C r) (L ^ 2) * evalTestAlg (discTestPoly K) (L ^ 2) = 0
    rw [evalTestAlg_discTestPoly_sq hL, mul_zero]
  · refine ⟨X 0 * X 1, Set.mem_singleton _, fun hvan => ?_⟩
    have h1 := hvan (discTestPoly K) (Submodule.subset_span (Set.mem_singleton _))
    rw [evalTest_discTestPoly_X_mul_X] at h1
    exact one_ne_zero h1

/-- Over every nontrivial commutative ring `K` (including characteristic `2`), `X 0 * X 1` is not a
border square of any homogeneous linear form. -/
theorem not_exists_approximates_sq_X_mul_X [Nontrivial K] :
    ¬ ∃ L : MvPolynomial (Fin 2) K⸨X⸩,
        L.IsHomogeneous 1 ∧ Approximates (L ^ 2) (X 0 * X 1 : MvPolynomial (Fin 2) K) := by
  rintro ⟨L, hL, happrox⟩
  exact isSeparatingModule_discTestPoly.not_subset
    (Set.singleton_subset_iff.2 ⟨L ^ 2, ⟨L, hL, rfl⟩, happrox⟩)

end BinaryQuadraticDiscriminant

/-! ### Witness 2: Matrix-minor test polynomials and rank transfer across `Approximates` -/

section MatrixMinorTestPolys

variable {K R σ ι₁ ι₂ : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- The `(r + 1) × (r + 1)` minor test polynomial ([Grochow2015]) associated to a matrix `M` of
test polynomials and row/column index selections `ρ : Fin (r + 1) → ι₁`, `κ : Fin (r + 1) → ι₂`. -/
@[expose] noncomputable def matrixMinorTestPoly (M : Matrix ι₁ ι₂ (MvPolynomial (σ →₀ ℕ) K))
    {r : ℕ} (ρ : Fin (r + 1) → ι₁) (κ : Fin (r + 1) → ι₂) : MvPolynomial (σ →₀ ℕ) K :=
  (M.submatrix ρ κ).det

/-- Evaluating `matrixMinorTestPoly M ρ κ` at `f` computes the corresponding minor of
`M.map (fun T => evalTestAlg T f)`. -/
theorem evalTestAlg_matrixMinorTestPoly (M : Matrix ι₁ ι₂ (MvPolynomial (σ →₀ ℕ) K))
    {r : ℕ} (ρ : Fin (r + 1) → ι₁) (κ : Fin (r + 1) → ι₂) (f : MvPolynomial σ R) :
    evalTestAlg (matrixMinorTestPoly M ρ κ) f =
      ((M.map fun T => evalTestAlg T f).submatrix ρ κ).det := by
  rw [matrixMinorTestPoly, evalTestAlg, AlgHom.map_det]
  rfl

private theorem rank_le_iff_forall_submatrix_det_eq_zero {F : Type*} [Field F] [Finite ι₁]
    [Finite ι₂] (A : Matrix ι₁ ι₂ F) (r : ℕ) :
    A.rank ≤ r ↔ ∀ (ρ : Fin (r + 1) → ι₁) (κ : Fin (r + 1) → ι₂), (A.submatrix ρ κ).det = 0 := by
  classical
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  constructor
  · intro hr ρ κ
    by_contra hdet
    have hfull : (A.submatrix ρ κ).rank = r + 1 := by
      simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
    have hle : (A.submatrix ρ κ).rank ≤ A.rank := Matrix.rank_submatrix_le A ρ κ
    omega
  · intro hmin
    by_contra hgt
    have hr1 : r + 1 ≤ A.rank := by omega
    obtain ⟨r₀, c₀, _, _, hdet₀⟩ := Matrix.exists_submatrix_det_ne_zero A
    let B : Matrix (Fin A.rank) (Fin (r + 1)) F :=
      (A.submatrix r₀ c₀).submatrix id (Fin.castLE hr1)
    have hBrank : B.rank = r + 1 := by
      have hli_col : LinearIndependent F (A.submatrix r₀ c₀).col :=
        Matrix.linearIndependent_col_iff_isUnit.mpr
          ((Matrix.isUnit_iff_isUnit_det _).mpr hdet₀.isUnit)
      have hBcol : LinearIndependent F B.col :=
        hli_col.comp (Fin.castLE hr1) (Fin.castLE_injective hr1)
      rw [← Matrix.finrank_span_range_col, finrank_span_eq_card hBcol, Fintype.card_fin]
    obtain ⟨r₁, c₁, _, _, hdet₁⟩ := Matrix.exists_submatrix_det_ne_zero B
    let e : Fin (r + 1) ≃ Fin B.rank := finCongr hBrank.symm
    have hdet₂ : (A.submatrix (r₀ ∘ r₁ ∘ e) (c₀ ∘ Fin.castLE hr1 ∘ c₁ ∘ e)).det ≠ 0 := by
      have heq : A.submatrix (r₀ ∘ r₁ ∘ e) (c₀ ∘ Fin.castLE hr1 ∘ c₁ ∘ e) =
          (B.submatrix r₁ c₁).submatrix e e := rfl
      rw [heq, Matrix.det_submatrix_equiv_self]
      exact hdet₁
    exact hdet₂ (hmin _ _)

/-- **Minor test-polynomial characterization of matrix rank** ([Grochow2015]): over any field `F`,
the evaluated matrix `M.map (fun T => evalTest T f)` has rank at most `r` if and only if every
`(r + 1) × (r + 1)` minor test polynomial vanishes on `f`. -/
theorem rank_map_evalTest_le_iff_forall_minor_eq_zero {F : Type*} [Field F] [Finite ι₁]
    [Finite ι₂] (M : Matrix ι₁ ι₂ (MvPolynomial (σ →₀ ℕ) F)) (f : MvPolynomial σ F) (r : ℕ) :
    (M.map fun T => evalTest T f).rank ≤ r ↔
      ∀ (ρ : Fin (r + 1) → ι₁) (κ : Fin (r + 1) → ι₂),
        evalTest (matrixMinorTestPoly M ρ κ) f = 0 := by
  rw [rank_le_iff_forall_submatrix_det_eq_zero]
  refine forall₂_congr fun ρ κ => ?_
  rw [← evalTestAlg_self, evalTestAlg_matrixMinorTestPoly]
  rfl

/-- **Rank lower-semicontinuity for test-polynomial matrices under `Approximates`**: if
`Approximates Q f` over `F⸨X⸩` and `(M.map (fun T => evalTestAlg T Q)).rank ≤ r`, then
`(M.map (fun T => evalTest T f)).rank ≤ r` via border persistence of the `(r + 1) × (r + 1)` minor
test polynomials. -/
theorem rank_map_evalTest_le_of_approximates {F : Type*} [Field F] [Finite ι₁] [Finite ι₂]
    (M : Matrix ι₁ ι₂ (MvPolynomial (σ →₀ ℕ) F)) {Q : MvPolynomial σ F⸨X⸩}
    {f : MvPolynomial σ F} (hQ : Approximates Q f) {r : ℕ}
    (hr : (M.map fun T => evalTestAlg T Q).rank ≤ r) :
    (M.map fun T => evalTest T f).rank ≤ r := by
  rw [rank_map_evalTest_le_iff_forall_minor_eq_zero]
  intro ρ κ
  refine evalTest_eq_zero_of_approximates hQ ?_
  rw [evalTestAlg_matrixMinorTestPoly]
  exact (rank_le_iff_forall_submatrix_det_eq_zero _ r).1 hr ρ κ

end MatrixMinorTestPolys

end Cslib.Circuits.Arithmetic
