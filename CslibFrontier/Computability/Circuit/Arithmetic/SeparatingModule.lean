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
    φ (evalTestAlg T f) = evalTestAlg T (MvPolynomial.map φ.toRingHom f) :=
  AlgHom.congr_fun (φ₁ := φ.comp (MvPolynomial.aeval f.coeff))
    (MvPolynomial.algHom_ext fun e => by simp [coeff_map]) T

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
  have hps : evalTestAlg T Qps = 0 :=
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) <| by
      simpa [ofPowerSeriesAlgHom, hQps_eq, hT] using map_evalTestAlg (ofPowerSeriesAlgHom K) T Qps
  rw [← evalTestAlg_self, ← hQps_const]
  exact (map_evalTestAlg (constantCoeffAlgHom K) T Qps).symm.trans (by simp [hps])

/-- **Border circuit obstruction**: if a test polynomial `T` vanishes on every `K⸨X⸩`-polynomial
computed within `s` nodes and `evalTest T f ≠ 0`, then `¬ ApproximatedWithin f s`. -/
theorem not_approximatedWithin_of_testPoly {T : MvPolynomial (σ →₀ ℕ) K}
    {f : MvPolynomial σ K} {s : ℕ}
    (heasy : ∀ Q : MvPolynomial σ K⸨X⸩, ComputedWithin Q s → evalTestAlg T Q = 0)
    (hhard : evalTest T f ≠ 0) : ¬ ApproximatedWithin f s :=
  fun ⟨Q, hQ, hc⟩ => hhard (evalTest_eq_zero_of_approximates hQ (heasy Q hc))

/-- **Border determinantal obstruction**: if `T` vanishes on `A.det` for every `m × m` matrix `A`
of affine-linear polynomials over `K⸨X⸩` and `evalTest T f ≠ 0`, then
`¬ HasBorderDeterminantalRepresentation f m`. -/
theorem not_hasBorderDeterminantalRepresentation_of_testPoly {T : MvPolynomial (σ →₀ ℕ) K}
    {f : MvPolynomial σ K} {m : ℕ}
    (heasy : ∀ A : Matrix (Fin m) (Fin m) (MvPolynomial σ K⸨X⸩),
      (∀ i j, (A i j).totalDegree ≤ 1) → evalTestAlg T A.det = 0)
    (hhard : evalTest T f ≠ 0) : ¬ HasBorderDeterminantalRepresentation f m := fun hrep =>
  let ⟨A, hA, hQ⟩ := hasBorderDeterminantalRepresentation_iff_exists_matrix.1 hrep
  hhard (evalTest_eq_zero_of_approximates hQ (heasy A hA))

/-- Monotone `ℕ∞` lower-bound form of `not_hasBorderDeterminantalRepresentation_of_testPoly`. -/
theorem lt_borderDeterminantalComplexity_of_testPoly {T : MvPolynomial (σ →₀ ℕ) K}
    {f : MvPolynomial σ K} {m : ℕ}
    (heasy : ∀ A : Matrix (Fin m) (Fin m) (MvPolynomial σ K⸨X⸩),
      (∀ i j, (A i j).totalDegree ≤ 1) → evalTestAlg T A.det = 0)
    (hhard : evalTest T f ≠ 0) : (m : ℕ∞) < borderDeterminantalComplexity f :=
  lt_iff_not_ge.2 fun hle =>
    let ⟨_, hk, hkeq⟩ :=
      exists_hasBorderDeterminantalRepresentation_eq_borderDeterminantalComplexity f
    not_hasBorderDeterminantalRepresentation_of_testPoly heasy hhard
      (hk.mono (Nat.cast_le.mp (hkeq ▸ hle)))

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
  refine fun hsum => ⟨b, fun i => Nat.lt_succ_of_le ?_, Finsupp.equivFunOnFinite.symm_apply_apply b⟩
  rw [← hsum, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem coeff_linearSubst_eq_sum_homogeneousExponents (A : Matrix σ σ K)
    (f : MvPolynomial σ R) (e : σ →₀ ℕ) :
    (linearSubst (A.map (algebraMap K R)) f).coeff e =
      ∑ b ∈ homogeneousExponents σ (e.sum fun _ k => k),
        algebraMap K R ((linearSubst A (monomial b (1 : K))).coeff e) * f.coeff b := by
  classical
  trans ∑ b ∈ f.support,
      algebraMap K R ((linearSubst A (monomial b (1 : K))).coeff e) * f.coeff b
  · conv_lhs => rw [f.as_sum, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show monomial b (f.coeff b) = C (f.coeff b) * monomial b 1 by rw [C_mul_monomial, mul_one],
      map_mul, algHom_C, algebraMap_eq, coeff_C_mul, mul_comm, ← coeff_map]
    congr 2
    simp [linearSubst, aeval_monomial, Finsupp.prod, map_prod]
  · refine (Finset.sum_subset (s₂ := f.support ∪ homogeneousExponents σ (e.sum fun _ k => k))
      Finset.subset_union_left fun b _ hb => by simp [notMem_support_iff.1 hb]).trans
      (Finset.sum_subset Finset.subset_union_right fun b _ hb => ?_).symm
    have hhom : (linearSubst A (monomial b (1 : K))).IsHomogeneous (b.sum fun _ k => k) := by
      rw [linearSubst, aeval_monomial, map_one, one_mul, Finsupp.prod]
      simpa only [Finsupp.sum] using IsHomogeneous.prod b.support _ (fun i => b i) fun i _ => by
        simpa only [one_mul] using (IsHomogeneous.sum Finset.univ _ 1 fun j _ => by
          simpa only [zero_add] using
            (isHomogeneous_C σ (A i j)).mul (isHomogeneous_X K j)).pow (b i)
    simp [hhom.coeff_eq_zero (Ne.symm (mt mem_homogeneousExponents.2 hb))]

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
      evalTestAlg T (linearSubst (A.map (algebraMap K R)) f) :=
  AlgHom.congr_fun (φ₁ := (MvPolynomial.aeval f.coeff).comp (testLinearAct A))
    (MvPolynomial.algHom_ext fun e => by
      simp [testLinearAct, coeffLinearForm, coeff_linearSubst_eq_sum_homogeneousExponents]) T

/-- Base-ring specialization of `evalTestAlg_testLinearAct`. -/
theorem evalTest_testLinearAct (A : Matrix σ σ K) (T : MvPolynomial (σ →₀ ℕ) K)
    (f : MvPolynomial σ K) :
    evalTest (testLinearAct A T) f = evalTest T (linearSubst A f) := by
  simpa [evalTestAlg_self, Matrix.map_id'] using evalTestAlg_testLinearAct (R := K) A T f

/-- Identity law: `testLinearAct 1 = id`. -/
@[simp]
theorem testLinearAct_one (T : MvPolynomial (σ →₀ ℕ) K) :
    testLinearAct (1 : Matrix σ σ K) T = T := by
  refine AlgHom.congr_fun (φ₁ := testLinearAct (1 : Matrix σ σ K)) (φ₂ := AlgHom.id K _)
    (MvPolynomial.algHom_ext fun e => ?_) T
  simp [testLinearAct, coeffLinearForm, linearSubst_one, coeff_monomial, mem_homogeneousExponents]

/-- Left-action composition law: `testLinearAct A (testLinearAct B T) = testLinearAct (A * B) T`
holds as a formal polynomial identity over every commutative ring `K`. -/
theorem testLinearAct_mul (A B : Matrix σ σ K) (T : MvPolynomial (σ →₀ ℕ) K) :
    testLinearAct A (testLinearAct B T) = testLinearAct (A * B) T := by
  refine AlgHom.congr_fun (φ₁ := (testLinearAct A).comp (testLinearAct B))
    (φ₂ := testLinearAct (A * B)) (MvPolynomial.algHom_ext fun e => ?_) T
  simp only [AlgHom.comp_apply, testLinearAct, aeval_X, coeffLinearForm, map_sum, map_mul,
    algHom_C, algebraMap_eq]
  trans ∑ c ∈ homogeneousExponents σ (e.sum fun _ k => k),
      ∑ b ∈ homogeneousExponents σ (e.sum fun _ k => k),
        C ((linearSubst B (monomial c (1 : K))).coeff e *
          (linearSubst A (monomial b (1 : K))).coeff c) * X b
  · refine Finset.sum_congr rfl fun c hc => ?_
    simp [mem_homogeneousExponents.1 hc, Finset.mul_sum, mul_assoc]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    simpa only [Algebra.algebraMap_self, RingHom.id_apply, RingHom.coe_id, Matrix.map_id,
      linearSubst_linearSubst] using
      (coeff_linearSubst_eq_sum_homogeneousExponents (R := K) B
        (linearSubst A (monomial b (1 : K))) e).symm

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
    (h : IsSeparatingModule act M C_easy C_hard) : ¬ C_hard ⊆ C_easy := fun hsub =>
  let ⟨_, _, heasy, _, hf_hard, hf_not⟩ := h
  hf_not (heasy (hsub hf_hard))

/-- The `K`-linear span of all `G`-translates `{act g T | g ∈ G, T ∈ S}` ([Grochow2015]). -/
noncomputable def orbitSpan
    (act : G →* (MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K))
    (S : Set (MvPolynomial (σ →₀ ℕ) K)) : Submodule K (MvPolynomial (σ →₀ ℕ) K) :=
  Submodule.span K {U | ∃ (g : G) (T : MvPolynomial (σ →₀ ℕ) K), T ∈ S ∧ U = act g T}

/-- `orbitSpan act S` is always a test `G`-module. -/
theorem isTestModule_orbitSpan
    (act : G →* (MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K))
    (S : Set (MvPolynomial (σ →₀ ℕ) K)) : IsTestModule act (orbitSpan act S) := fun g _ hU =>
  Submodule.span_induction
    (fun _ ⟨h, T, hT, hU⟩ => Submodule.subset_span ⟨g * h, T, hT, by simp [hU, map_mul]⟩)
    (by simp)
    (fun _ _ _ _ ihu ihv => by simpa only [map_add] using Submodule.add_mem _ ihu ihv)
    (fun r _ _ ihu => by simpa only [map_smul] using Submodule.smul_mem _ r ihu) hU

/-- When `G` is finite and `s` is a finite set of test polynomials, `orbitSpan act s` is finitely
generated over `K` ([Grochow2015]). -/
theorem finite_orbitSpan_of_finite [Finite G]
    (act : G →* (MvPolynomial (σ →₀ ℕ) K →ₐ[K] MvPolynomial (σ →₀ ℕ) K))
    (s : Finset (MvPolynomial (σ →₀ ℕ) K)) :
    Module.Finite K (orbitSpan act (s : Set (MvPolynomial (σ →₀ ℕ) K))) :=
  Module.Finite.span_of_finite K <|
    ((Set.finite_univ.prod s.finite_toSet).image
      (fun p : G × MvPolynomial (σ →₀ ℕ) K => act p.1 p.2)).subset fun _ ⟨g, T, hT, hU⟩ =>
      ⟨(g, T), ⟨trivial, hT⟩, hU.symm⟩

/-- `evalTest` vanishing extends linearly from a set `S` to `Submodule.span K S`. -/
theorem vanishingSet_span (S : Set (MvPolynomial (σ →₀ ℕ) K)) :
    vanishingSet (Submodule.span K S : Set (MvPolynomial (σ →₀ ℕ) K)) = vanishingSet S := by
  ext f
  refine ⟨fun h T hT => h T (Submodule.subset_span hT), fun h T hT => ?_⟩
  refine Submodule.span_induction (fun U hU => h U hU) (map_zero _)
    (fun _ _ _ _ ihu ihv => by simpa [evalTest] using congrArg₂ (· + ·) ihu ihv)
    (fun r _ _ ihu => by
      simp [evalTest, smul_eq_C_mul, show MvPolynomial.eval f.coeff _ = 0 from ihu])
    hT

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
    inAct g f ∈ vanishingSet (M : Set (MvPolynomial (σ →₀ ℕ) K)) := fun T hT =>
  (hdual g T f).symm.trans (hf (act g T) (hM g T hT))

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
  exact ⟨fun h f hf T hT => h hf T ⟨1, T, hT, by simp⟩,
    fun h f hf _ ⟨g, T, hT, hU⟩ => hU.symm ▸ (hdual g T f).trans (h (hP g f hf) T hT)⟩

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
        vanishingSet (s : Set (MvPolynomial (σ →₀ ℕ) K)) :=
  ⟨orbitSpan act s, isTestModule_orbitSpan act s, finite_orbitSpan_of_finite act s,
    Set.Subset.antisymm
      (fun _ hf T hT => hf T (Submodule.subset_span ⟨1, T, hT, by simp⟩))
      ((subset_vanishingSet_orbitSpan_iff hdual s hinv).2 Set.Subset.rfl)⟩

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
  obtain ⟨hM, _, heasy, _, ⟨f, hf_hard, rfl⟩, hf_not⟩ := hsep
  exact ⟨fun g _ ⟨T, hT, hU⟩ => ⟨actτ g T, hM g T hT, hU ▸ (hequiv g T).symm⟩,
    Module.Finite.map M φStar.toLinearMap,
    fun g hg _ ⟨T, hT, hU⟩ => hU ▸ (hdual T g).trans (heasy ⟨g, hg, rfl⟩ T hT),
    f, hf_hard, fun hf_van => hf_not fun T hT => (hdual T f).symm.trans (hf_van _ ⟨T, hT, rfl⟩)⟩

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

private theorem coeff_mul_linear {R : Type*} [CommRing R] (u v w z : R) :
    ((C u * X 0 + C v * X 1 : MvPolynomial (Fin 2) R) * (C w * X 0 + C z * X 1)).coeff exp20 =
      u * w ∧
    ((C u * X 0 + C v * X 1 : MvPolynomial (Fin 2) R) * (C w * X 0 + C z * X 1)).coeff exp11 =
      u * z + v * w ∧
    ((C u * X 0 + C v * X 1 : MvPolynomial (Fin 2) R) * (C w * X 0 + C z * X 1)).coeff exp02 =
      v * z := by
  have heq : (C u * X 0 + C v * X 1 : MvPolynomial (Fin 2) R) * (C w * X 0 + C z * X 1) =
      monomial exp20 (u * w) + monomial exp11 (u * z + v * w) + monomial exp02 (v * z) := by
    simp only [monomial_eq, exp20, exp11, exp02, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun i e => (X i : MvPolynomial (Fin 2) R) ^ e) (pow_zero _),
      pow_one, map_add, map_mul]
    ring
  have h1 : exp20 ≠ exp11 := by simp [Finsupp.ext_iff, Fin.forall_fin_two, exp20, exp11]
  have h2 : exp20 ≠ exp02 := by simp [Finsupp.ext_iff, Fin.forall_fin_two, exp20, exp02]
  have h3 : exp11 ≠ exp02 := by simp [Finsupp.ext_iff, Fin.forall_fin_two, exp11, exp02]
  simp only [heq, AddMonoidAlgebra.coeff_add, add_apply, coeff_monomial,
    h1, h2, h3, h1.symm, h2.symm, h3.symm, ite_true, ite_false, add_zero, zero_add, and_self]

/-- **`GL_2(K)` relative-invariance of the binary quadratic discriminant** ([Grochow2015]):
as a formal polynomial identity over every commutative ring `K`,
`testLinearAct A (discTestPoly K) = C (A.det ^ 2) * discTestPoly K`. -/
theorem testLinearAct_discTestPoly (A : Matrix (Fin 2) (Fin 2) K) :
    testLinearAct A (discTestPoly K) = C (A.det ^ 2) * discTestPoly K := by
  have hhexp : homogeneousExponents (Fin 2) 2 = {exp20, exp11, exp02} := by
    ext b
    rw [mem_homogeneousExponents, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finsupp.ext_iff, Fin.forall_fin_two,
      exp20, exp11, exp02, add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero]
    omega
  have hcoeff (i j : Fin 2) :
      (linearSubst A (X i * X j : MvPolynomial (Fin 2) K)).coeff exp20 = A i 0 * A j 0 ∧
      (linearSubst A (X i * X j : MvPolynomial (Fin 2) K)).coeff exp11 =
        A i 0 * A j 1 + A i 1 * A j 0 ∧
      (linearSubst A (X i * X j : MvPolynomial (Fin 2) K)).coeff exp02 = A i 1 * A j 1 := by
    simpa [linearSubst, Fin.sum_univ_two] using coeff_mul_linear (A i 0) (A i 1) (A j 0) (A j 1)
  have hf (e : Fin 2 →₀ ℕ) (he : e.sum (fun _ k => k) = 2) :
      coeffLinearForm A e =
        C ((linearSubst A (X 0 * X 0 : MvPolynomial (Fin 2) K)).coeff e) * X exp20 +
        C ((linearSubst A (X 0 * X 1 : MvPolynomial (Fin 2) K)).coeff e) * X exp11 +
        C ((linearSubst A (X 1 * X 1 : MvPolynomial (Fin 2) K)).coeff e) * X exp02 := by
    rw [coeffLinearForm, he, hhexp,
      Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_two, exp20, exp11, exp02]),
      Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_two, exp11, exp02]),
      Finset.sum_singleton, add_assoc]
    simp [X, ← Finsupp.single_add, exp20, exp11, exp02]
  have hdisc : discTestPoly K = X exp11 ^ 2 - C 4 * X exp20 * X exp02 := rfl
  rw [hdisc, map_sub, map_pow, map_mul, map_mul, testLinearAct, algHom_C, algebraMap_eq,
    aeval_X, aeval_X, aeval_X, hf exp20 (by simp [exp20]),
    hf exp11 (by simp [exp11, Finsupp.sum_add_index']), hf exp02 (by simp [exp02]),
    (hcoeff 0 0).1, (hcoeff 0 0).2.1, (hcoeff 0 0).2.2,
    (hcoeff 0 1).1, (hcoeff 0 1).2.1, (hcoeff 0 1).2.2,
    (hcoeff 1 1).1, (hcoeff 1 1).2.1, (hcoeff 1 1).2.2, Matrix.det_fin_two]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  ring

/-- **Concrete separating `GL_2(K)`-module witness** ([Grochow2015]): over every nontrivial
commutative ring `K`, `K ∙ discTestPoly K` separates `{X 0 * X 1}` from the border closure of
squares of binary homogeneous linear forms. -/
theorem isSeparatingModule_discTestPoly [Nontrivial K] :
    IsSeparatingModule (glTestAct K (Fin 2)) (Submodule.span K {discTestPoly K})
      (borderClosure {Q : MvPolynomial (Fin 2) K⸨X⸩ | ∃ L, L.IsHomogeneous 1 ∧ Q = L ^ 2})
      {X 0 * X 1} := by
  refine IsSeparatingModule.of_vanishes_laurent ?_
    (Module.Finite.span_of_finite K (Set.finite_singleton _)) ?_ ?_
  · intro g T hT
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hT
    refine Submodule.mem_span_singleton.2 ⟨r * g.val.det ^ 2, ?_⟩
    change (r * g.val.det ^ 2) • discTestPoly K = testLinearAct g.val (r • discTestPoly K)
    rw [map_smul, testLinearAct_discTestPoly, ← smul_eq_C_mul, smul_smul, mul_comm]
  · rintro Q ⟨L, hL, rfl⟩ T hT
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hT
    have hL_eq : L =
        C (L.coeff (Finsupp.single 0 1)) * X 0 + C (L.coeff (Finsupp.single 1 1)) * X 1 := by
      conv_lhs => rw [L.as_sum]
      rw [Finset.sum_subset (s₂ := {Finsupp.single 0 1, Finsupp.single 1 1}) (fun d hd => by
          have hsum : 1 = d.sum (fun _ k => k) := hL.degree_eq_sum_deg_support hd
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hsum
          simp only [Finset.mem_insert, Finset.mem_singleton, Finsupp.ext_iff, Fin.forall_fin_two,
            Finsupp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
          omega) (fun d _ hd => by simp [notMem_support_iff.1 hd]),
        Finset.sum_pair (by simp [Finsupp.ext_iff, Fin.forall_fin_two]),
        X, X, C_mul_monomial, C_mul_monomial, mul_one, mul_one]
    have hc := coeff_mul_linear (L.coeff (Finsupp.single 0 1)) (L.coeff (Finsupp.single 1 1))
      (L.coeff (Finsupp.single 0 1)) (L.coeff (Finsupp.single 1 1))
    simp only [exp20, exp11, exp02] at hc
    rw [evalTestAlg, smul_eq_C_mul, map_mul, discTestPoly, hL_eq, sq]
    simp only [map_sub, map_pow, map_mul, aeval_X, hc.1, hc.2.1, hc.2.2, map_ofNat]
    ring
  · refine ⟨X 0 * X 1, Set.mem_singleton _, fun hvan => one_ne_zero (α := K) ?_⟩
    have hc := coeff_mul_linear (1 : K) 0 0 1
    simp only [exp20, exp11, exp02, C_1, one_mul, C_0, zero_mul, add_zero, zero_add] at hc
    simpa only [evalTest, discTestPoly, map_sub, map_pow, map_mul, eval_C, eval_X,
      hc.1, hc.2.1, hc.2.2, one_pow, mul_zero, sub_zero] using
      hvan (discTestPoly K) (Submodule.subset_span (Set.mem_singleton _))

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
      ((M.map fun T => evalTestAlg T f).submatrix ρ κ).det :=
  AlgHom.map_det (MvPolynomial.aeval f.coeff) (M.submatrix ρ κ)

private theorem rank_le_iff_forall_submatrix_det_eq_zero {F : Type*} [Field F] [Finite ι₁]
    [Finite ι₂] (A : Matrix ι₁ ι₂ F) (r : ℕ) :
    A.rank ≤ r ↔ ∀ (ρ : Fin (r + 1) → ι₁) (κ : Fin (r + 1) → ι₂), (A.submatrix ρ κ).det = 0 := by
  classical
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  refine ⟨fun hr ρ κ => Classical.byContradiction fun hdet => ?_, fun hmin => ?_⟩
  · have := Matrix.rank_of_det_ne_zero hdet
    have := Matrix.rank_submatrix_le_of_finite_width A ρ κ
    simp only [Fintype.card_fin] at *
    omega
  · by_contra hgt
    have hr1 : r + 1 ≤ A.rank := by omega
    obtain ⟨r₀, c₀, _, _, hdet₀⟩ := Matrix.exists_submatrix_det_ne_zero A
    let B := A.submatrix r₀ (c₀ ∘ Fin.castLE hr1)
    have hBrank : B.rank = r + 1 := by
      rw [← Matrix.finrank_span_range_col,
        show B.col = (A.submatrix r₀ c₀).col ∘ Fin.castLE hr1 from rfl,
        finrank_span_eq_card ((Matrix.linearIndependent_col_iff_isUnit.mpr
          ((Matrix.isUnit_iff_isUnit_det _).mpr hdet₀.isUnit)).comp _ (Fin.castLE_injective hr1)),
        Fintype.card_fin]
    obtain ⟨r₁, c₁, _, _, hdet₁⟩ := Matrix.exists_submatrix_det_ne_zero B
    exact hdet₁ <| (Matrix.det_submatrix_equiv_self (finCongr hBrank.symm) _).symm.trans
      (hmin (r₀ ∘ r₁ ∘ finCongr hBrank.symm) (c₀ ∘ Fin.castLE hr1 ∘ c₁ ∘ finCongr hBrank.symm))

/-- **Minor test-polynomial characterization of matrix rank** ([Grochow2015]): over any field `F`,
the evaluated matrix `M.map (fun T => evalTest T f)` has rank at most `r` if and only if every
`(r + 1) × (r + 1)` minor test polynomial vanishes on `f`. -/
theorem rank_map_evalTest_le_iff_forall_minor_eq_zero {F : Type*} [Field F] [Finite ι₁]
    [Finite ι₂] (M : Matrix ι₁ ι₂ (MvPolynomial (σ →₀ ℕ) F)) (f : MvPolynomial σ F) (r : ℕ) :
    (M.map fun T => evalTest T f).rank ≤ r ↔
      ∀ (ρ : Fin (r + 1) → ι₁) (κ : Fin (r + 1) → ι₂),
        evalTest (matrixMinorTestPoly M ρ κ) f = 0 := by
  simpa only [← evalTestAlg_self, evalTestAlg_matrixMinorTestPoly] using
    rank_le_iff_forall_submatrix_det_eq_zero (M.map fun T => evalTest T f) r

/-- **Rank lower-semicontinuity for test-polynomial matrices under `Approximates`**: if
`Approximates Q f` over `F⸨X⸩` and `(M.map (fun T => evalTestAlg T Q)).rank ≤ r`, then
`(M.map (fun T => evalTest T f)).rank ≤ r` via border persistence of the `(r + 1) × (r + 1)` minor
test polynomials. -/
theorem rank_map_evalTest_le_of_approximates {F : Type*} [Field F] [Finite ι₁] [Finite ι₂]
    (M : Matrix ι₁ ι₂ (MvPolynomial (σ →₀ ℕ) F)) {Q : MvPolynomial σ F⸨X⸩}
    {f : MvPolynomial σ F} (hQ : Approximates Q f) {r : ℕ}
    (hr : (M.map fun T => evalTestAlg T Q).rank ≤ r) :
    (M.map fun T => evalTest T f).rank ≤ r :=
  (rank_map_evalTest_le_iff_forall_minor_eq_zero M f r).2 fun ρ κ =>
    evalTest_eq_zero_of_approximates hQ <| (evalTestAlg_matrixMinorTestPoly M ρ κ Q).trans
      ((rank_le_iff_forall_submatrix_det_eq_zero _ r).1 hr ρ κ)

end MatrixMinorTestPolys

end Cslib.Circuits.Arithmetic
