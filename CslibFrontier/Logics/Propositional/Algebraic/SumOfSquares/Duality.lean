/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Parity
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Tactic.TotalDegree
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Converse pseudo-expectation duality for sum-of-squares and Positivstellensatz

Over `ℝ`, the easy direction of sum-of-squares duality says that a degree-`d` pseudo-expectation
(`SOS.PseudoExpectation` or `SOS.Psatz.PseudoExpectation`) rules out refutations of degree at most
`d` (`SOS.PseudoExpectation.not_refutableInDegree`,
`SOS.Psatz.PseudoExpectation.not_refutableInDegree`). This module formalizes the **converse**
direction using the algebraic cone `SOS.Psatz.cone` from `SumOfSquares.Positivstellensatz`:

1. **General-domain closure duality via Hahn–Banach separation:** For arbitrary inequality and
   equation constraints `I, E : Set (MvPolynomial σ ℝ)` over finitely many variables `[Finite σ]`,
   hyperplane separation (`geometric_hahn_banach_closed_point`) underlying [Barak and Steurer,
   lecture "The sos algorithm over general domains" (§5.2), Theorem 8, pp. 4–5][BarakSteurer2016]
   characterizes pseudo-expectation feasibility and universal nonnegativity via the coefficient-wise
   closure of `SOS.Psatz.cone I E d`:
   - A degree-`d` pseudo-expectation exists iff `-1` lies outside the coefficient-wise closure of
     `cone I E d` (`SOS.Psatz.exists_pseudoExpectation_iff_not_approx_refutable`).
   - Whenever a degree-`d` pseudo-expectation exists, an arbitrary polynomial `p` satisfies
     `0 ≤ P p` for all degree-`d` pseudo-expectations `P` iff `p` lies in the coefficient-wise
     closure of `cone I E d` (`SOS.Psatz.forall_pseudoExpectation_apply_nonneg_iff`).
   Without a boundedness/Archimedean condition, `-1` can lie in the closure of the cone without
   lying in the cone itself; for arbitrary sets `I, E`, `[Finite σ]` is likewise essential. For
   finite equation lists `F : List (MvPolynomial σ ℝ)`, restricting to the finitely many variables
   occurring in `F` (and `p`) yields the same closure duality over **arbitrary** variable types `σ`
   (`SOS.exists_pseudoExpectation_iff_not_approx_refutable`,
   `SOS.forall_pseudoExpectation_apply_nonneg_iff`).

2. **Exact refutation duality, minimum attainment, and `+ ε` certifiability via M. Riesz's
   cone-extension theorem:** Following the Archimedean `+ ε` duality theorem
   [Barak and Steurer, lecture "The sos algorithm over general domains" (§5.2), Theorem 8,
   pp. 4–5][BarakSteurer2016] and the order-unit / squared-variable-bound route of
   [Atserias and Hakoniemi, Section 5, Theorem 19 (p. 24:16), Lemmas 20–22 and Corollary 23
   (p. 24:17), and hypercube instantiations (p. 24:18)][AtseriasHakoniemi2019], M. Riesz's
   cone-extension theorem (`riesz_extension`) applies on an **arbitrary** variable type `σ`
   whenever a subspace `W` contains `cone I E d` and `1` is an order unit for `cone I E d` in `W`
   (`∀ w ∈ W, ∃ M : ℝ, C M - w ∈ cone I E d`):
   - `Nonempty (PseudoExpectation I E d) ↔ ¬ RefutableInDegree I E d`
     (`SOS.Psatz.exists_pseudoExpectation_iff_of_orderUnit`);
   - When a degree-`d` pseudo-expectation exists, every `p ∈ W` attains its minimum over
     degree-`d` pseudo-expectations at the supremum `IsLUB {r : ℝ | p - C r ∈ cone I E d} (P p)`
     (`SOS.Psatz.exists_pseudoExpectation_isLUB_of_orderUnit`, Atserias–Hakoniemi Theorem 19);
   - `(∀ P, 0 ≤ P p) ↔ ∀ ε > 0, p + C ε ∈ cone I E d` unconditionally for `p ∈ W` (without needing
     a feasibility premise, `SOS.Psatz.forall_pseudoExpectation_apply_nonneg_of_orderUnit`).
   Concrete instantiations without external subspace hypotheses cover:
   - **CNF box constraints** `X v, 1 - X v ∈ I` for every degree `d : ℕ` and arbitrary `σ`,
     including `SOS.Psatz.cnfIneqs φ` (`SOS.Psatz.exists_pseudoExpectation_iff_of_box`,
     `SOS.Psatz.exists_pseudoExpectation_cnfIneqs_iff`);
   - **Archimedean squared-variable bounds** `C R - X v ^ 2 ∈ cone I E 2` over arbitrary `σ` and
     **ball bounds** `C R - ∑ v, X v ^ 2 ∈ I` over `[Fintype σ]`, giving both exact refutation
     duality (whenever `Even d` or all `f ∈ I` have even total degree:
     `SOS.Psatz.exists_pseudoExpectation_iff_of_sq_bounded`,
     `SOS.Psatz.exists_pseudoExpectation_iff_of_ball`) and general-`p` `+ ε` duality (for `Even d`
     and `p.totalDegree ≤ d`: `SOS.Psatz.forall_pseudoExpectation_apply_nonneg_of_sq_bounded`,
     `SOS.Psatz.forall_pseudoExpectation_apply_nonneg_of_ball`);
   - **Equations-only `SOS` refutation duality (`f = -1` case)** for every `d : ℕ` (even or odd)
     over arbitrary `σ` under squared-variable bounds, and specifically for `{0, 1}` Boolean axioms
     `X v ^ 2 - X v ∈ F`, `±1` axioms `X v ^ 2 - 1 ∈ F`, and (for `[Fintype σ]`)
     `ParitySystem.toPolys ℝ P` (`SOS.exists_pseudoExpectation_iff_of_sq_bounded`,
     `SOS.exists_pseudoExpectation_iff_of_boolAxioms`,
     `SOS.exists_pseudoExpectation_iff_of_pmOne`,
     `ParitySystem.exists_pseudoExpectation_toPolys_iff`). Note that for the `{0, 1}` and `{±1}`
     hypercubes these prove the refutation case (`f = -1`), matching the duality gap noted in
     `SumOfSquares.Basic`, rather than exact `ε = 0` nonnegativity duality for arbitrary `f`
     ([Barak and Steurer, lecture "Mathematical definitions" (§1.2), Theorem 19,
     pp. 8–9][BarakSteurer2016]).

## Main results

* `Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_iff_not_approx_refutable`,
  `Cslib.Logic.PL.SOS.exists_pseudoExpectation_iff_not_approx_refutable`: general-domain closure
  duality for case `f = -1`.
* `Cslib.Logic.PL.SOS.Psatz.forall_pseudoExpectation_apply_nonneg_iff`,
  `Cslib.Logic.PL.SOS.forall_pseudoExpectation_apply_nonneg_iff`: general-domain closure duality
  for arbitrary polynomials.
* `Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_iff_of_orderUnit`,
  `Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_isLUB_of_orderUnit`,
  `Cslib.Logic.PL.SOS.Psatz.forall_pseudoExpectation_apply_nonneg_of_orderUnit`: exact refutation
  duality, minimum attainment (Atserias–Hakoniemi Theorem 19), and `+ ε` certifiability under an
  order unit over arbitrary variable types.
* `Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_iff_of_box`,
  `Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_cnfIneqs_iff`: exact refutation duality for
  box and CNF Positivstellensatz in every degree.
* `Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_iff_of_sq_bounded`,
  `Cslib.Logic.PL.SOS.Psatz.forall_pseudoExpectation_apply_nonneg_of_sq_bounded`,
  `Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_iff_of_ball`,
  `Cslib.Logic.PL.SOS.Psatz.forall_pseudoExpectation_apply_nonneg_of_ball`: Archimedean
  Positivstellensatz refutation and `+ ε` duality ([Barak and Steurer, lecture "The sos algorithm
  over general domains" (§5.2), Theorem 8, pp. 4–5][BarakSteurer2016]; [Atserias and Hakoniemi,
  Section 5, Theorem 19 (p. 24:16), Lemmas 20–22 and Corollary 23
  (p. 24:17)][AtseriasHakoniemi2019]).
* `Cslib.Logic.PL.SOS.exists_pseudoExpectation_iff_of_boolAxioms`,
  `Cslib.Logic.PL.SOS.exists_pseudoExpectation_iff_of_pmOne`,
  `Cslib.Logic.PL.ParitySystem.exists_pseudoExpectation_toPolys_iff`: exact `SOS` refutation
  duality (`f = -1` case) in every degree on `{0, 1}^n` and `{±1}^n` (compare [Atserias and
  Hakoniemi, Section 5, p. 24:18][AtseriasHakoniemi2019]).

## References

* [B. Barak, D. Steurer, *Proofs, beliefs, and algorithms through the lens of sum-of-squares*,
  lecture notes][BarakSteurer2016]
* [A. Atserias, T. Hakoniemi, *Size-Degree Trade-Offs for Sums-of-Squares and Positivstellensatz
  Proofs*, CCC 2019][AtseriasHakoniemi2019]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Finset

namespace SOS.Psatz

/-! ## General-domain duality via Hahn–Banach separation -/

section GeneralDomain

variable {σ : Type*}

private noncomputable def pseudoExpectationOfConeNonneg
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (hL1 : L 1 = 1)
    (hL_cone : ∀ p ∈ cone I E d, 0 ≤ L p) : PseudoExpectation I E d where
  toLinearMap := L
  map_one := hL1
  map_sq_mul_prod_nonneg S s hS hd := by
    classical
    simpa [Summand.toPoly_def] using
      hL_cone _ (summand_toPoly_mem_cone (I := I) (E := E) (t := ⟨S, 1, s⟩) hS zero_le_one
        (by simpa [Summand.degree_def] using hd))
  map_mul_eq_zero g hg q hqg := by
    have h1 := hL_cone (q * g) (mul_mem_cone_of_mem_E hg hqg)
    have h2 := hL_cone (-(q * g)) (by
      rw [← neg_mul]
      exact mul_mem_cone_of_mem_E hg (by simpa [neg_mul] using hqg))
    rw [map_neg] at h2
    linarith

private theorem PseudoExpectation.map_C {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (P : PseudoExpectation I E d) (c : ℝ) : P.toLinearMap (C c) = c := by
  rw [show C c = c • (1 : MvPolynomial σ ℝ) by rw [smul_eq_C_mul, mul_one],
    map_smul, P.map_one, smul_eq_mul, mul_one]

/-- Master Hahn–Banach separation lemma on a finite-dimensional subspace `W`: if `w₀ : W` lies
outside the closure of `cone I E d` inside `W` (in the finite basis `b`), then there exists a
linear functional `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` that is nonnegative on `cone I E d` and strictly
negative on `w₀`. -/
private theorem exists_linearMap_nonneg_of_notMem_closure {ι : Type*} [Finite ι]
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (W : Submodule ℝ (MvPolynomial σ ℝ)) (b : Module.Basis ι ℝ W)
    (hC_sub : ∀ p ∈ cone I E d, p ∈ W)
    {w₀ : W}
    (hw₀ : b.equivFun w₀ ∉
      closure (b.equivFun '' {w : W | (w : MvPolynomial σ ℝ) ∈ cone I E d})) :
    ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, (∀ p ∈ cone I E d, 0 ≤ L p) ∧ L w₀ < 0 := by
  have := Fintype.ofFinite ι
  let S : Set W := {w : W | (w : MvPolynomial σ ℝ) ∈ cone I E d}
  let C : Set (ι → ℝ) := b.equivFun '' S
  have hS_conv : Convex ℝ S := fun _ hx _ hy _ _ ha hb _ =>
    add_mem_cone (smul_mem_cone ha hx) (smul_mem_cone hb hy)
  have hC_conv : Convex ℝ C := hS_conv.linear_image b.equivFun.toLinearMap
  obtain ⟨f, s, hfC, hfw⟩ :=
    geometric_hahn_banach_closed_point hC_conv.closure isClosed_closure hw₀
  have hs_pos : 0 < s := by
    have h0f := hfC 0 (subset_closure ⟨0, zero_mem_cone, map_zero _⟩)
    rwa [map_zero] at h0f
  have hf_nonpos : ∀ y ∈ C, f y ≤ 0 := fun y hy => by
    by_contra hy_pos
    push Not at hy_pos
    rcases hy with ⟨w, hw, rfl⟩
    have hlt := hfC _ (subset_closure
      ⟨(s / f (b.equivFun w)) • w, smul_mem_cone (div_pos hs_pos hy_pos).le hw, map_smul _ _ _⟩)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy_pos.ne'] at hlt
    exact lt_irrefl s hlt
  let gW : W →ₗ[ℝ] ℝ := (-f.toLinearMap).comp b.equivFun.toLinearMap
  obtain ⟨L, hL⟩ := gW.exists_extend
  have hL_W (w : W) : L (w : MvPolynomial σ ℝ) = -f (b.equivFun w) := LinearMap.ext_iff.1 hL w
  refine ⟨L, fun p hp => ?_, by rw [hL_W]; linarith⟩
  rw [show p = ((⟨p, hC_sub p hp⟩ : W) : MvPolynomial σ ℝ) from rfl, hL_W, neg_nonneg]
  exact hf_nonpos _ ⟨⟨p, hC_sub p hp⟩, hp, rfl⟩

private noncomputable def scalePseudoExpectation
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (hL_cone : ∀ p ∈ cone I E d, 0 ≤ L p)
    (hL_one : 0 < L 1) : PseudoExpectation I E d :=
  pseudoExpectationOfConeNonneg ((L 1)⁻¹ • L) (by simp [hL_one.ne']) fun p hp => by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hL_one.le) (hL_cone p hp)

private theorem exists_shiftPseudoExpectation
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (P₀ : PseudoExpectation I E d)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (hL_cone : ∀ p ∈ cone I E d, 0 ≤ L p)
    {p : MvPolynomial σ ℝ} (hp : L p < 0) :
    ∃ P : PseudoExpectation I E d, P.toLinearMap p < 0 := by
  by_cases hL1 : 0 < L 1
  · refine ⟨scalePseudoExpectation L hL_cone hL1, ?_⟩
    simp only [scalePseudoExpectation, pseudoExpectationOfConeNonneg, LinearMap.smul_apply,
      smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hL1) hp
  · have hL1_eq : L 1 = 0 := le_antisymm (not_lt.1 hL1) (hL_cone 1 one_mem_cone)
    let t : ℝ := (|P₀.toLinearMap p| + 1) / (-L p)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.2 hp)
    refine ⟨pseudoExpectationOfConeNonneg (P₀.toLinearMap + t • L) (by simp [P₀.map_one, hL1_eq])
      fun q hq => add_nonneg (P₀.nonneg_of_mem_cone hq) (mul_nonneg ht_pos.le (hL_cone q hq)), ?_⟩
    simp only [pseudoExpectationOfConeNonneg, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]
    have hmul : t * L p = -(|P₀.toLinearMap p| + 1) := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_eq_iff (neg_pos.2 hp).ne']
      ring
    rw [hmul]
    linarith [le_abs_self (P₀.toLinearMap p)]

private theorem equivFun_mem_closure_iff {d : ℕ}
    [Finite {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d}]
    {I E : Set (MvPolynomial σ ℝ)}
    {p₀ : MvPolynomial σ ℝ} (hp₀ : p₀.totalDegree ≤ d) :
    let b : Module.Basis {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} ℝ
        (restrictTotalDegree σ ℝ d) := basisRestrictSupport ℝ _
    b.equivFun ⟨p₀, (mem_restrictTotalDegree σ d _).2 hp₀⟩ ∈
      closure (b.equivFun '' {w : restrictTotalDegree σ ℝ d |
        (w : MvPolynomial σ ℝ) ∈ cone I E d}) ↔
      ∀ ε : ℝ, 0 < ε → ∃ q ∈ cone I E d, ∀ m, |(p₀ - q).coeff m| < ε := by
  have : Fintype {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} := Fintype.ofFinite _
  dsimp only
  set b : Module.Basis {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} ℝ
      (restrictTotalDegree σ ℝ d) := basisRestrictSupport ℝ _
  rw [Metric.mem_closure_iff]
  constructor
  · intro hcl ε hε
    obtain ⟨_, ⟨w, hw_cone, rfl⟩, hy_dist⟩ := hcl ε hε
    refine ⟨w.val, hw_cone, fun m => ?_⟩
    by_cases hmB : m ∈ {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d}
    · have hpi : ‖b.equivFun ⟨p₀, (mem_restrictTotalDegree σ d _).2 hp₀⟩ - b.equivFun w‖ < ε := by
        simpa [dist_eq_norm] using hy_dist
      have hcoord := (pi_norm_lt_iff hε).1 hpi ⟨m, hmB⟩
      rw [Pi.sub_apply, Real.norm_eq_abs, Module.Basis.equivFun_apply,
        Module.Basis.equivFun_apply] at hcoord
      change |p₀.coeff m - w.val.coeff m| < ε at hcoord
      rwa [← AddMonoidAlgebra.coeff_sub_apply] at hcoord
    · have hlt : d < m.sum (fun _ e => e) := Nat.lt_of_not_le hmB
      have hw_deg : (w : MvPolynomial σ ℝ).totalDegree ≤ d :=
        (mem_restrictTotalDegree σ d _).1 w.property
      rw [AddMonoidAlgebra.coeff_sub_apply, coeff_eq_zero_of_totalDegree_lt (hp₀.trans_lt hlt),
        coeff_eq_zero_of_totalDegree_lt (hw_deg.trans_lt hlt), sub_zero, abs_zero]
      exact hε
  · intro happrox ε hε
    obtain ⟨q, hq_cone, hq_lt⟩ := happrox ε hε
    let w : restrictTotalDegree σ ℝ d :=
      ⟨q, (mem_restrictTotalDegree σ d _).2 (totalDegree_le_of_mem_cone hq_cone)⟩
    refine ⟨b.equivFun w, ⟨w, hq_cone, rfl⟩, ?_⟩
    rw [dist_eq_norm, pi_norm_lt_iff hε]
    intro m
    rw [Pi.sub_apply, Real.norm_eq_abs, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
    change |p₀.coeff m.val - q.coeff m.val| < ε
    rw [← AddMonoidAlgebra.coeff_sub_apply]
    exact hq_lt m.val

private theorem nonneg_of_forall_approx_mem_cone [Finite σ]
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (hL_cone : ∀ q ∈ cone I E d, 0 ≤ L q)
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ d)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ q ∈ cone I E d, ∀ m, |(p - q).coeff m| < ε) :
    0 ≤ L p := by
  classical
  have : Finite {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} :=
    (Finsupp.finite_of_degree_le (σ := σ) d).to_subtype
  have : Fintype {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} := Fintype.ofFinite _
  let b : Module.Basis {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} ℝ
      (restrictTotalDegree σ ℝ d) := basisRestrictSupport ℝ _
  let φ : ({m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} → ℝ) →ₗ[ℝ] ℝ :=
    (L.comp (restrictTotalDegree σ ℝ d).subtype).comp b.equivFun.symm.toLinearMap
  have hcl_sub : closure (b.equivFun '' {w : restrictTotalDegree σ ℝ d |
      (w : MvPolynomial σ ℝ) ∈ cone I E d}) ⊆ φ ⁻¹' Set.Ici (0 : ℝ) := by
    refine closure_minimal ?_ (isClosed_Ici.preimage φ.continuous_of_finiteDimensional)
    rintro _ ⟨w, hw, rfl⟩
    simpa [φ] using hL_cone w.val hw
  have h0 : 0 ≤ φ (b.equivFun ⟨p, (mem_restrictTotalDegree σ d _).2 hp⟩) :=
    hcl_sub ((equivFun_mem_closure_iff hp).2 happrox)
  simpa only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    Submodule.coe_subtype] using h0

private theorem abs_neg_one_sub_coeff {α : Type*} (q : MvPolynomial α ℝ) (m : α →₀ ℕ) :
    |((-1 : MvPolynomial α ℝ) - q).coeff m| = |(q + 1).coeff m| := by
  rw [show (-1 - q : MvPolynomial α ℝ).coeff m = -(q + 1).coeff m by
    simp [sub_eq_add_neg, add_comm], abs_neg]

/-- Over finitely many variables `σ`, **general-domain closure duality (case `f = -1`)**:
generalizing the hyperplane-separation step in [Barak and Steurer, lecture "The sos algorithm over
general domains" (§5.2), Theorem 8, pp. 4–5][BarakSteurer2016] to arbitrary constraints `(I, E)`
without an Archimedean bound, a degree-`d` Positivstellensatz pseudo-expectation exists iff `-1`
does not lie in the coefficient-wise closure of `cone I E d`. -/
theorem exists_pseudoExpectation_iff_not_approx_refutable [Finite σ]
    (I E : Set (MvPolynomial σ ℝ)) (d : ℕ) :
    Nonempty (PseudoExpectation I E d) ↔
      ¬ ∀ ε : ℝ, 0 < ε → ∃ q ∈ cone I E d, ∀ m, |(q + 1).coeff m| < ε := by
  classical
  have : Finite {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} :=
    (Finsupp.finite_of_degree_le (σ := σ) d).to_subtype
  constructor
  · rintro ⟨P⟩ happrox
    have hneg1 : 0 ≤ P.toLinearMap (-1) := nonneg_of_forall_approx_mem_cone P.toLinearMap
      (fun _ hq => P.nonneg_of_mem_cone hq) (by simp)
      (by simpa only [abs_neg_one_sub_coeff] using happrox)
    rw [map_neg, P.map_one] at hneg1
    linarith
  · intro hnot
    have hw₀ := (equivFun_mem_closure_iff (I := I) (E := E) (d := d) (p₀ := -1) (by simp)).not.2
      (by simpa only [abs_neg_one_sub_coeff] using hnot)
    obtain ⟨L, hL_cone, hLw₀⟩ :=
      exists_linearMap_nonneg_of_notMem_closure (restrictTotalDegree σ ℝ d)
        (basisRestrictSupport ℝ _)
        (fun _ hp => (mem_restrictTotalDegree σ d _).2 (totalDegree_le_of_mem_cone hp)) hw₀
    have hL1 : 0 < L 1 := by
      change L (-(1 : MvPolynomial σ ℝ)) < 0 at hLw₀
      rw [map_neg] at hLw₀
      linarith
    exact ⟨scalePseudoExpectation L hL_cone hL1⟩

/-- Over finitely many variables `σ`, **general-domain closure duality (general `p`)**:
generalizing the hyperplane-separation step in [Barak and Steurer, lecture "The sos algorithm over
general domains" (§5.2), Theorem 8, pp. 4–5][BarakSteurer2016] to arbitrary constraints `(I, E)`,
assuming a degree-`d` Positivstellensatz pseudo-expectation exists, any polynomial `p` satisfies
`0 ≤ P p` for all degree-`d` pseudo-expectations `P` iff `p` lies in the coefficient-wise closure of
`cone I E d`. -/
theorem forall_pseudoExpectation_apply_nonneg_iff [Finite σ]
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (hfeas : Nonempty (PseudoExpectation I E d))
    {p : MvPolynomial σ ℝ} :
    (∀ P : PseudoExpectation I E d, 0 ≤ P.toLinearMap p) ↔
      ∀ ε : ℝ, 0 < ε → ∃ q ∈ cone I E d, ∀ m, |(p - q).coeff m| < ε := by
  classical
  by_cases hp : p.totalDegree ≤ d
  · have : Finite {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} :=
      (Finsupp.finite_of_degree_le (σ := σ) d).to_subtype
    constructor
    · intro hall
      by_contra hnot
      have hw₀ := (equivFun_mem_closure_iff (I := I) (E := E) hp).not.2 hnot
      obtain ⟨L, hL_cone, hLw₀⟩ :=
        exists_linearMap_nonneg_of_notMem_closure (restrictTotalDegree σ ℝ d)
          (basisRestrictSupport ℝ _)
          (fun _ hq => (mem_restrictTotalDegree σ d _).2 (totalDegree_le_of_mem_cone hq)) hw₀
      obtain ⟨P₀⟩ := hfeas
      obtain ⟨P, hPp⟩ := exists_shiftPseudoExpectation P₀ L hL_cone (p := p) hLw₀
      exact (not_lt_of_ge (hall P)) hPp
    · intro happrox P
      exact nonneg_of_forall_approx_mem_cone P.toLinearMap
        (fun _ hq => P.nonneg_of_mem_cone hq) hp happrox
  · obtain ⟨m, hm_supp, hmd⟩ : ∃ m ∈ p.support, d < m.sum (fun _ e => e) := by
      simpa [totalDegree, Finset.sup_le_iff] using hp
    have hcm : p.coeff m ≠ 0 := mem_support_iff.1 hm_supp
    have hzero {r : MvPolynomial σ ℝ} (hr : r.totalDegree ≤ d) : lcoeff ℝ m r = 0 :=
      coeff_eq_zero_of_totalDegree_lt (hr.trans_lt hmd)
    refine iff_of_false (fun hall => ?_) (fun happrox => ?_)
    · obtain ⟨P₀⟩ := hfeas
      let P : PseudoExpectation I E d := pseudoExpectationOfConeNonneg
        (P₀.toLinearMap + (-(P₀.toLinearMap p + 1) / p.coeff m) • lcoeff ℝ m)
        (by simp [P₀.map_one, hzero (show (1 : MvPolynomial σ ℝ).totalDegree ≤ d by simp)])
        fun q hq => by
          simpa [hzero (totalDegree_le_of_mem_cone hq)] using P₀.nonneg_of_mem_cone hq
      have hPp : P.toLinearMap p = -1 := by
        simp only [P, pseudoExpectationOfConeNonneg, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, lcoeff_apply, div_mul_cancel₀ _ hcm]
        ring
      linarith [hall P]
    · obtain ⟨q, hq_cone, hq_lt⟩ := happrox |p.coeff m| (abs_pos.2 hcm)
      have hlt := hq_lt m
      rw [AddMonoidAlgebra.coeff_sub_apply,
        coeff_eq_zero_of_totalDegree_lt ((totalDegree_le_of_mem_cone hq_cone).trans_lt hmd),
        sub_zero] at hlt
      exact lt_irrefl _ hlt

end GeneralDomain

/-! ## Order-unit exact duality and minimum attainment via M. Riesz's extension theorem -/

section OrderUnit

variable {σ : Type*}

private theorem mem_cone_of_le_const {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    {M M' : ℝ} {p : MvPolynomial σ ℝ} (hMM' : M ≤ M') (h : C M - p ∈ cone I E d) :
    C M' - p ∈ cone I E d := by
  rw [show C M' - p = C (M' - M) + (C M - p) by rw [map_sub]; ring]
  exact add_mem_cone (C_nonneg_mem_cone (sub_nonneg.2 hMM')) h

private theorem exists_pseudoExpectation_of_riesz
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (W : Submodule ℝ (MvPolynomial σ ℝ))
    (hC_sub : ∀ p ∈ cone I E d, p ∈ W)
    (hunit : ∀ w ∈ W, ∃ M : ℝ, C M - w ∈ cone I E d)
    (f : W →ₗ.[ℝ] ℝ)
    (hu : (⟨1, hC_sub 1 one_mem_cone⟩ : W) ∈ f.domain)
    (hf1 : f ⟨⟨1, hC_sub 1 one_mem_cone⟩, hu⟩ = 1)
    (hnonneg : ∀ x : f.domain, ((x : W) : MvPolynomial σ ℝ) ∈ cone I E d → 0 ≤ f x) :
    ∃ P : PseudoExpectation I E d, ∀ x : f.domain, P.toLinearMap x.val = f x := by
  let s : PointedCone ℝ W :=
    { carrier := {w : W | (w : MvPolynomial σ ℝ) ∈ cone I E d}
      zero_mem' := zero_mem_cone
      add_mem' := fun hx hy => add_mem_cone hx hy
      smul_mem' := fun c _ hx => smul_mem_cone c.val_nonneg hx }
  have hdense : ∀ y : W, ∃ x : f.domain, (x : W) + y ∈ s := fun y => by
    obtain ⟨M, hM⟩ := hunit (-y) (W.neg_mem y.property)
    refine ⟨⟨M • ⟨1, hC_sub 1 one_mem_cone⟩, f.domain.smul_mem M hu⟩, ?_⟩
    change M • (1 : MvPolynomial σ ℝ) + (y : MvPolynomial σ ℝ) ∈ cone I E d
    simpa only [smul_eq_C_mul, mul_one, sub_neg_eq_add] using hM
  obtain ⟨g, hg_eq, hg_cone⟩ := riesz_extension s f hnonneg hdense
  obtain ⟨L, hL⟩ := g.exists_extend
  have hL_W (w : W) : L (w : MvPolynomial σ ℝ) = g w := LinearMap.ext_iff.1 hL w
  refine ⟨pseudoExpectationOfConeNonneg L ?_ ?_, fun x => (hL_W x.val).trans (hg_eq x)⟩
  · exact (hL_W ⟨1, hC_sub 1 one_mem_cone⟩).trans
      ((hg_eq ⟨⟨1, hC_sub 1 one_mem_cone⟩, hu⟩).trans hf1)
  · exact fun p hp => (hL_W ⟨p, hC_sub p hp⟩).symm ▸ hg_cone ⟨p, hC_sub p hp⟩ hp

/-- **Order-unit exact refutation duality:** over an arbitrary variable type `σ`, if `W` is a
subspace containing `cone I E d` on which `1` is an order unit
(`∀ w ∈ W, ∃ M : ℝ, C M - w ∈ cone I E d`), then a degree-`d` pseudo-expectation exists iff
`(I, E)` has no Positivstellensatz refutation of degree at most `d` (compare [Atserias and
Hakoniemi, Section 5, Theorem 19 (p. 24:16) and Lemmas 20–22 (p. 24:17)][AtseriasHakoniemi2019]). -/
theorem exists_pseudoExpectation_iff_of_orderUnit
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (W : Submodule ℝ (MvPolynomial σ ℝ))
    (hC_sub : ∀ p ∈ cone I E d, p ∈ W)
    (hunit : ∀ w ∈ W, ∃ M : ℝ, C M - w ∈ cone I E d) :
    Nonempty (PseudoExpectation I E d) ↔ ¬ RefutableInDegree I E d := by
  refine ⟨fun ⟨P⟩ => P.not_refutableInDegree, fun hnot => ?_⟩
  let u : W := ⟨1, hC_sub 1 one_mem_cone⟩
  have hu_ne : u ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  let f : W →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton u (1 : ℝ) hu_ne
  have hu_dom : u ∈ f.domain := Submodule.mem_span_singleton_self u
  obtain ⟨P, _⟩ := exists_pseudoExpectation_of_riesz W hC_sub hunit f hu_dom
    (LinearPMap.mkSpanSingleton_apply ℝ ℝ hu_ne (1 : ℝ)) fun x hx => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 x.property
      have hfx : f x = c := by
        rw [show x = c • ⟨u, hu_dom⟩ from Subtype.ext hc.symm, f.map_smul,
          LinearPMap.mkSpanSingleton_apply ℝ ℝ hu_ne (1 : ℝ), smul_eq_mul, mul_one]
      rw [hfx]
      by_contra hc_neg
      have hpos : 0 < -c := neg_pos.2 (lt_of_not_ge hc_neg)
      have hCc : C c ∈ cone I E d := by
        simpa [u, ← hc, smul_eq_C_mul] using hx
      have hcmul : (-c)⁻¹ * c = -1 := by
        rw [inv_neg, neg_mul, inv_mul_cancel₀ (by linarith)]
      have hneg1 : (-1 : MvPolynomial σ ℝ) ∈ cone I E d := by
        rw [show (-1 : MvPolynomial σ ℝ) = (-c)⁻¹ • C c by
          rw [smul_eq_C_mul, ← map_mul, hcmul, map_neg, map_one]]
        exact smul_mem_cone (inv_pos.2 hpos).le hCc
      exact hnot (neg_one_mem_cone_iff.1 hneg1)
  exact ⟨P⟩

/-- **Order-unit minimum attainment and supremum duality** ([Atserias and Hakoniemi, Section 5,
Theorem 19, p. 24:16][AtseriasHakoniemi2019]): over an arbitrary variable type `σ`, if `W` is a
subspace containing `cone I E d` on which `1` is an order unit and a degree-`d` pseudo-expectation
exists, then for every `p ∈ W` there is a degree-`d` pseudo-expectation `P` attaining the minimum
value of `Q p` and realizing the least upper bound of `{r : ℝ | p - C r ∈ cone I E d}`. -/
theorem exists_pseudoExpectation_isLUB_of_orderUnit
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (W : Submodule ℝ (MvPolynomial σ ℝ))
    (hC_sub : ∀ p ∈ cone I E d, p ∈ W)
    (hunit : ∀ w ∈ W, ∃ M : ℝ, C M - w ∈ cone I E d)
    (hfeas : Nonempty (PseudoExpectation I E d))
    {p : MvPolynomial σ ℝ} (hpW : p ∈ W) :
    ∃ P : PseudoExpectation I E d,
      IsLUB {r : ℝ | p - C r ∈ cone I E d} (P.toLinearMap p) ∧
      ∀ Q : PseudoExpectation I E d, P.toLinearMap p ≤ Q.toLinearMap p := by
  let S : Set ℝ := {r : ℝ | p - C r ∈ cone I E d}
  obtain ⟨M, hM⟩ := hunit (-p) (W.neg_mem hpW)
  have hS_ne : S.Nonempty := ⟨-M, by simpa [S, sub_eq_add_neg, add_comm] using hM⟩
  have hS_ub (Q : PseudoExpectation I E d) : Q.toLinearMap p ∈ upperBounds S := fun r hr => by
    linarith [Q.nonneg_of_mem_cone hr, map_sub Q.toLinearMap p (C r), Q.map_C r]
  obtain ⟨P₀⟩ := hfeas
  let α : ℝ := sSup S
  have hα : IsLUB S α := isLUB_csSup hS_ne ⟨P₀.toLinearMap p, hS_ub P₀⟩
  suffices ∃ P : PseudoExpectation I E d, P.toLinearMap p = α from
    let ⟨P, hPp⟩ := this
    ⟨P, hPp.symm ▸ hα, fun Q => hPp.symm ▸ hα.2 (hS_ub Q)⟩
  let u : W := ⟨1, hC_sub 1 one_mem_cone⟩
  let w : W := ⟨p, hpW⟩
  by_cases hw : w ∈ ℝ ∙ u
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hw
    have hp_eq : p = C c := by simpa [u, w, smul_eq_C_mul] using (congrArg Subtype.val hc).symm
    exact ⟨P₀, le_antisymm
      (by simpa [hp_eq, P₀.map_C] using hα.1 (by simp [S, hp_eq, zero_mem_cone]))
      (hα.2 (hS_ub P₀))⟩
  · have hu_ne : u ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
    let f₁ : W →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton u (1 : ℝ) hu_ne
    let f : W →ₗ.[ℝ] ℝ := f₁.supSpanSingleton w α hw
    have hu_dom : u ∈ f.domain := Submodule.mem_sup_left (Submodule.mem_span_singleton_self u)
    have hf1 : f ⟨u, hu_dom⟩ = 1 :=
      (LinearPMap.supSpanSingleton_apply_mk_of_mem f₁ α hw _).trans
        (LinearPMap.mkSpanSingleton_apply ℝ ℝ hu_ne 1)
    obtain ⟨P, hP⟩ := exists_pseudoExpectation_of_riesz W hC_sub hunit f hu_dom hf1 fun x hx => by
      rcases Submodule.mem_sup.1 x.property with ⟨x₁, hx₁, x₂, hx₂, hxeq⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hx₂
      have hfx : f x = a + b * α := by
        rw [show x = ⟨a • u + b • w, Submodule.mem_sup.2 ⟨a • u, hx₁, b • w, hx₂, rfl⟩⟩ from
          Subtype.ext hxeq.symm, LinearPMap.supSpanSingleton_apply_mk f₁ w α hw (a • u) hx₁ b,
          LinearPMap.mkSpanSingleton'_apply]
        simp [smul_eq_mul]
      have hpoly : C a + b • p ∈ cone I E d := by simpa [u, w, ← hxeq, smul_eq_C_mul] using hx
      rw [hfx]
      rcases lt_trichotomy b 0 with hb | rfl | hb
      · have hpos : 0 < -b := neg_pos.2 hb
        have hupper : C (a / (-b)) - p ∈ cone I E d := by
          have hid : (-b)⁻¹ • (C a + b • p) = C (a / (-b)) - p := by
            rw [smul_add, smul_smul, smul_eq_C_mul, ← map_mul, inv_neg, neg_mul, neg_mul,
              inv_mul_cancel₀ hb.ne, neg_one_smul, show -(b⁻¹ * a) = a / (-b) by ring,
              sub_eq_add_neg]
          exact hid ▸ smul_mem_cone (inv_pos.2 hpos).le hpoly
        have hα_le : α ≤ a / (-b) := hα.2 fun r hr => by
          have hC := P₀.nonneg_of_mem_cone (add_mem_cone hupper hr)
          rw [map_add, map_sub, map_sub, P₀.map_C, P₀.map_C] at hC
          linarith
        linarith [(le_div_iff₀ hpos).1 hα_le]
      · linarith [P₀.nonneg_of_mem_cone (by simpa using hpoly), P₀.map_C a]
      · have hmem : -(a / b) ∈ S := by
          have hid : b⁻¹ • (C a + b • p) = p - C (-(a / b)) := by
            rw [smul_add, smul_smul, inv_mul_cancel₀ hb.ne', one_smul, smul_eq_C_mul, ← map_mul,
              map_neg, sub_neg_eq_add, add_comm, show b⁻¹ * a = a / b by ring]
          exact show p - C (-(a / b)) ∈ cone I E d from hid ▸ smul_mem_cone (inv_pos.2 hb).le hpoly
        linarith [(le_div_iff₀ hb).1 (neg_le.1 (hα.1 hmem))]
    exact ⟨P, (hP ⟨w, Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)⟩).trans
      (LinearPMap.supSpanSingleton_apply_self f₁ α hw)⟩

/-- **Order-unit `+ ε` certifiability duality** ([Barak and Steurer, lecture "The sos algorithm
over general domains" (§5.2), Theorem 8, pp. 4–5][BarakSteurer2016]; [Atserias and Hakoniemi,
Section 5, Theorem 19 (p. 24:16) and Corollary 23 (p. 24:17)][AtseriasHakoniemi2019]): over an
arbitrary variable type `σ`, under the hypotheses of `exists_pseudoExpectation_iff_of_orderUnit`,
any `p ∈ W` is nonnegative under all degree-`d` pseudo-expectations iff `p + C ε ∈ cone I E d` for
every `ε > 0`. No feasibility hypothesis is needed: when no pseudo-expectation exists,
`-1 ∈ cone I E d` and the order unit yields `p + C ε ∈ cone I E d` directly. -/
theorem forall_pseudoExpectation_apply_nonneg_of_orderUnit
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (W : Submodule ℝ (MvPolynomial σ ℝ))
    (hC_sub : ∀ p ∈ cone I E d, p ∈ W)
    (hunit : ∀ w ∈ W, ∃ M : ℝ, C M - w ∈ cone I E d)
    {p : MvPolynomial σ ℝ} (hpW : p ∈ W) :
    (∀ P : PseudoExpectation I E d, 0 ≤ P.toLinearMap p) ↔
      ∀ ε : ℝ, 0 < ε → p + C ε ∈ cone I E d := by
  constructor
  · intro hall ε hε
    by_cases hfeas : Nonempty (PseudoExpectation I E d)
    · obtain ⟨P, hLUB, _⟩ :=
        exists_pseudoExpectation_isLUB_of_orderUnit W hC_sub hunit hfeas hpW
      obtain ⟨r, hr, hlt⟩ := hLUB.exists_between (by linarith [hall P] : -ε < P.toLinearMap p)
      rw [show p + C ε = (p - C r) + C (r + ε) by rw [map_add]; ring]
      exact add_mem_cone hr (C_nonneg_mem_cone (by linarith))
    · have hneg1 : (-1 : MvPolynomial σ ℝ) ∈ cone I E d :=
        neg_one_mem_cone_iff.2 (not_not.1 fun hn =>
          hfeas ((exists_pseudoExpectation_iff_of_orderUnit W hC_sub hunit).2 hn))
      obtain ⟨M, hMp⟩ := hunit (-p) (W.neg_mem hpW)
      let M' := max M 0
      have hid : p + C ε = (C M' - -p) + M' • (-1 : MvPolynomial σ ℝ) + C ε := by
        rw [smul_eq_C_mul]; ring
      rw [hid]
      exact add_mem_cone
        (add_mem_cone (mem_cone_of_le_const (le_max_left M 0) hMp)
          (smul_mem_cone (le_max_right M 0) hneg1))
        (C_nonneg_mem_cone hε.le)
  · intro hcert P
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hP0 := P.nonneg_of_mem_cone (hcert (ε / 2) (half_pos hε))
    rw [map_add, P.map_C] at hP0
    linarith

end OrderUnit

/-! ## Concrete instantiations: CNF box, Archimedean domains, Boolean cube, and `±1` cube -/

section ConcreteDomains

variable {σ : Type*}

private noncomputable def eqSpan (E : Set (MvPolynomial σ ℝ)) (d : ℕ) :
    Submodule ℝ (MvPolynomial σ ℝ) :=
  Submodule.span ℝ {p | ∃ g ∈ E, ∃ h : MvPolynomial σ ℝ, (h * g).totalDegree ≤ d ∧ h * g = p}

private theorem eqSpan_mem_cone (I : Set (MvPolynomial σ ℝ)) {E : Set (MvPolynomial σ ℝ)}
    {d : ℕ} {e : MvPolynomial σ ℝ} (he : e ∈ eqSpan E d) :
    e ∈ cone I E d ∧ -e ∈ cone I E d := by
  rw [eqSpan] at he
  induction he using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨g, hg, h, hdeg, rfl⟩
    refine ⟨mul_mem_cone_of_mem_E hg hdeg, ?_⟩
    rw [← neg_mul]
    exact mul_mem_cone_of_mem_E hg (by simpa [neg_mul] using hdeg)
  | zero => exact ⟨zero_mem_cone, by simpa using zero_mem_cone⟩
  | add _ _ _ _ ih₁ ih₂ =>
    exact ⟨add_mem_cone ih₁.1 ih₂.1, by rw [neg_add]; exact add_mem_cone ih₁.2 ih₂.2⟩
  | smul a x _ ih =>
    rcases le_total 0 a with ha | ha
    · exact ⟨smul_mem_cone ha ih.1, by rw [← smul_neg]; exact smul_mem_cone ha ih.2⟩
    · exact ⟨by rw [show a • x = (-a) • (-x) by simp]; exact smul_mem_cone (by linarith) ih.2,
        by rw [show -(a • x) = (-a) • x by simp]; exact smul_mem_cone (by linarith) ih.1⟩

private theorem mem_cone_sup_of_even_factors {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (hdeg : Even d ∨ ∀ f ∈ I, Even f.totalDegree) {p : MvPolynomial σ ℝ}
    (hp : p ∈ cone I E d) : p ∈ eqSpan E d ⊔ restrictTotalDegree σ ℝ (2 * (d / 2)) := by
  rcases hdeg with hd_even | hI_even
  · rw [Nat.mul_div_cancel' (even_iff_two_dvd.1 hd_even)]
    exact Submodule.mem_sup_right
      ((mem_restrictTotalDegree σ d _).2 (totalDegree_le_of_mem_cone hp))
  · obtain ⟨eqs, sums, rfl, heM, heD, hsF, _, hsD⟩ := hp
    refine Submodule.add_mem _ (list_sum_mem ?_) (list_sum_mem ?_)
    · simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ q hq rfl
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨q.2, heM q hq, q.1, heD q hq, rfl⟩)
    · simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ t ht rfl
      refine Submodule.mem_sup_right ((mem_restrictTotalDegree σ (2 * (d / 2)) _).2 ?_)
      have hsum_even : Even (∑ f ∈ t.factors, f.totalDegree) :=
        Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero fun f hf =>
          hI_even f (hsF t ht hf)
      have ht_even : Even t.degree := by
        rw [Summand.degree_def]
        exact Even.add (even_two_mul _) hsum_even
      obtain ⟨r, hr⟩ := ht_even
      exact t.totalDegree_toPoly_le.trans (by have := hsD t ht; omega)

private theorem exists_peel_of_degree_eq_succ {m : σ →₀ ℕ} {n : ℕ}
    (hm : m.degree = n + 1) :
    ∃ (v : σ) (m' : σ →₀ ℕ), m = Finsupp.single v 1 + m' ∧ m'.degree = n := by
  obtain ⟨g, hgm, hg⟩ := Finsupp.exists_le_degree_eq m 1 (by omega)
  obtain ⟨v, rfl⟩ : g ∈ Set.range (fun a : σ => Finsupp.single a 1) :=
    Finsupp.range_single_one.symm.subset hg
  obtain ⟨m', rfl⟩ := le_iff_exists_add.1 hgm
  exact ⟨v, m', rfl, by rw [map_add, Finsupp.degree_single] at hm; omega⟩

/-- **Box-constraint exact Positivstellensatz refutation duality:** over an arbitrary variable type
`σ`, if `X v ∈ I` and `1 - X v ∈ I` for every `v : σ`, then in every degree `d : ℕ`, a degree-`d`
Positivstellensatz pseudo-expectation exists iff `(I, E)` has no degree-`d` refutation. -/
theorem exists_pseudoExpectation_iff_of_box
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (hbox : ∀ v : σ, X v ∈ I ∧ 1 - X v ∈ I) :
    Nonempty (PseudoExpectation I E d) ↔ ¬ RefutableInDegree I E d :=
  exists_pseudoExpectation_iff_of_orderUnit (restrictTotalDegree σ ℝ d)
    (fun _ hp => (mem_restrictTotalDegree σ d _).2 (totalDegree_le_of_mem_cone hp))
    fun w hw =>
      let ⟨M, _, hM⟩ := exists_nonneg_const_sub_mem_cone_of_box (E := E) (p := w)
        fun _ _ v _ => hbox v
      ⟨M, cone_mono le_rfl le_rfl ((mem_restrictTotalDegree σ d w).1 hw) hM⟩

/-- **CNF Positivstellensatz refutation duality:** over an arbitrary variable type `σ`, for every
CNF `φ`, arbitrary equations `E` (such as `booleanAxioms σ ℝ`), and every degree `d : ℕ`, a
degree-`d` Positivstellensatz pseudo-expectation exists iff `(cnfIneqs φ, E)` has no degree-`d`
refutation. -/
theorem exists_pseudoExpectation_cnfIneqs_iff [DecidableEq σ]
    (φ : CNF σ) (E : Set (MvPolynomial σ ℝ)) (d : ℕ) :
    Nonempty (PseudoExpectation (cnfIneqs φ) E d) ↔ ¬ RefutableInDegree (cnfIneqs φ) E d :=
  exists_pseudoExpectation_iff_of_box fun v => ⟨X_mem_cnfIneqs φ v, one_sub_X_mem_cnfIneqs φ v⟩

private theorem sq_bounded_monomial_sq {I E : Set (MvPolynomial σ ℝ)} {d k : ℕ}
    (hk2 : 2 * k ≤ d)
    (hsq : ∀ v : σ, ∃ R : ℝ, C R - X v ^ 2 ∈ cone I E 2) :
    ∀ n : ℕ, n ≤ k → ∀ s : σ →₀ ℕ, s.degree = n →
      ∃ M : ℝ, C M - (monomial s 1) ^ 2 ∈ cone I E d
  | 0, _, s, hs => by
    obtain rfl := (Finsupp.degree_eq_zero_iff s).1 hs
    exact ⟨1, by simpa using zero_mem_cone⟩
  | n + 1, hn, s, hs => by
    obtain ⟨v, s', hs_split, hs'_sum⟩ := exists_peel_of_degree_eq_succ hs
    obtain ⟨M', hM'_cone⟩ := sq_bounded_monomial_sq hk2 hsq n (by omega) s' hs'_sum
    obtain ⟨R, hR_cone⟩ := hsq v
    let R' : ℝ := max R 0
    have hR'_nn : 0 ≤ R' := le_max_right R 0
    have hR'_cone : C R' - X v ^ 2 ∈ cone I E 2 := mem_cone_of_le_const (le_max_left R 0) hR_cone
    have hdeg_s' : (monomial s' (1 : ℝ)).totalDegree ≤ n :=
      (totalDegree_monomial_le s' 1).trans hs'_sum.le
    have hmul_cone : (monomial s' 1) ^ 2 * (C R' - X v ^ 2) ∈ cone I E d :=
      cone_mono le_rfl le_rfl (by omega) (sq_mul_mem_cone hR'_cone)
    have hs_mon : (monomial s (1 : ℝ)) = X v * monomial s' 1 := by
      rw [hs_split, X, monomial_mul_monomial, one_mul]
    refine ⟨R' * M', ?_⟩
    rw [show C (R' * M') - (monomial s 1) ^ 2 =
        R' • (C M' - (monomial s' 1) ^ 2) + (monomial s' 1) ^ 2 * (C R' - X v ^ 2) by
      rw [hs_mon, map_mul, smul_eq_C_mul]; ring]
    exact add_mem_cone (smul_mem_cone hR'_nn hM'_cone) hmul_cone

private theorem sq_bounded_monomial_two_sided {I E : Set (MvPolynomial σ ℝ)} {d k : ℕ}
    (hk2 : 2 * k ≤ d)
    (hsq : ∀ v : σ, ∃ R : ℝ, C R - X v ^ 2 ∈ cone I E 2)
    {m : σ →₀ ℕ} (hm : m.degree ≤ 2 * k) :
    ∃ M : ℝ, C M + monomial m 1 ∈ cone I E d ∧ C M - monomial m 1 ∈ cone I E d := by
  obtain ⟨a, ham, ha_eq⟩ := Finsupp.exists_le_degree_eq m (min m.degree k) (min_le_left _ _)
  obtain ⟨b, rfl⟩ := le_iff_exists_add.1 ham
  have hdeg_add : (a + b).degree = a.degree + b.degree := map_add Finsupp.degree a b
  have ha : a.degree ≤ k := by omega
  have hb : b.degree ≤ k := by omega
  obtain ⟨Ma, hMa_cone⟩ := sq_bounded_monomial_sq hk2 hsq a.degree ha a rfl
  obtain ⟨Mb, hMb_cone⟩ := sq_bounded_monomial_sq hk2 hsq b.degree hb b rfl
  have hdeg_a : (monomial a (1 : ℝ)).totalDegree ≤ k := (totalDegree_monomial_le _ _).trans ha
  have hdeg_b : (monomial b (1 : ℝ)).totalDegree ≤ k := (totalDegree_monomial_le _ _).trans hb
  have hhalf : (C (1 / 2 : ℝ) * 2 : MvPolynomial σ ℝ) = 1 := by
    rw [← map_ofNat (C : ℝ →+* MvPolynomial σ ℝ) 2, ← map_mul]; norm_num
  have hsign (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      C ((Ma + Mb) / 2) + C ε * monomial (a + b) 1 ∈ cone I E d := by
    have hε2 : (C ε : MvPolynomial σ ℝ) ^ 2 = 1 := by
      rcases hε with rfl | rfl <;> simp
    have hsq_mem : (monomial a 1 + C ε * monomial b 1) ^ 2 ∈ cone I E d := by
      have hsum_deg : (monomial a 1 + C ε * monomial b (1 : ℝ)).totalDegree ≤ k := by
        total_degree [hdeg_a, hdeg_b]
      exact sq_mem_cone (by omega)
    have hid : C ((Ma + Mb) / 2) + C ε * monomial (a + b) 1 =
        (1 / 2 : ℝ) • ((monomial a 1 + C ε * monomial b 1) ^ 2 +
          (C Ma - (monomial a 1) ^ 2) + (C Mb - (monomial b 1) ^ 2)) := by
      have hC : (C ((Ma + Mb) / 2) : MvPolynomial σ ℝ) = C (1 / 2 : ℝ) * (C Ma + C Mb) := by
        rw [show (Ma + Mb) / 2 = (1 / 2 : ℝ) * (Ma + Mb) by ring, map_mul, map_add]
      rw [hC, smul_eq_C_mul, show monomial (a + b) (1 : ℝ) = monomial a 1 * monomial b 1 by simp]
      linear_combination -(C (1 / 2 : ℝ) * (monomial b 1) ^ 2) * hε2 -
        (C ε * (monomial a 1 * monomial b 1)) * hhalf
    rw [hid]
    exact smul_mem_cone (by norm_num) (add_mem_cone (add_mem_cone hsq_mem hMa_cone) hMb_cone)
  refine ⟨(Ma + Mb) / 2, ?_, ?_⟩
  · simpa using hsign 1 (Or.inl rfl)
  · simpa [sub_eq_add_neg] using hsign (-1) (Or.inr rfl)

private theorem sq_bounded_orderUnit {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (hsq : ∀ v : σ, ∃ R : ℝ, C R - X v ^ 2 ∈ cone I E 2) :
    ∀ w ∈ eqSpan E d ⊔ restrictTotalDegree σ ℝ (2 * (d / 2)),
      ∃ M : ℝ, C M - w ∈ cone I E d := fun w hw => by
  rcases Submodule.mem_sup.1 hw with ⟨e, he, p, hp, rfl⟩
  obtain ⟨M, _, hMp⟩ := exists_nonneg_const_sub_mem_cone_of_monomial_two_sided (I := I) (E := E)
    (d := d) (p := p) fun m hm => sq_bounded_monomial_two_sided (Nat.mul_div_le d 2) hsq
      ((le_totalDegree hm).trans ((mem_restrictTotalDegree σ (2 * (d / 2)) p).1 hp))
  exact ⟨M, by
    rw [show C M - (e + p) = -e + (C M - p) by ring]
    exact add_mem_cone (eqSpan_mem_cone I he).2 hMp⟩

private theorem sq_bounded_of_ball [Fintype σ] {I E : Set (MvPolynomial σ ℝ)} {R : ℝ}
    (hball : C R - ∑ v, X v ^ 2 ∈ I) (v : σ) :
    ∃ R' : ℝ, C R' - X v ^ 2 ∈ cone I E 2 := by
  classical
  refine ⟨R, ?_⟩
  have hsum_deg : (C R - ∑ w, X w ^ 2 : MvPolynomial σ ℝ).totalDegree ≤ 2 := by total_degree
  have hrem : ∑ w ∈ Finset.univ.erase v, X w ^ 2 ∈ cone I E 2 :=
    sum_mem_cone _ fun w _ => sq_mem_cone (by simp)
  have hid : C R - X v ^ 2 = (C R - ∑ w, X w ^ 2) + ∑ w ∈ Finset.univ.erase v, X w ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun w : σ => (X w : MvPolynomial σ ℝ) ^ 2)
      (Finset.mem_univ v)]
    ring
  rw [hid]
  exact add_mem_cone (mem_cone_of_mem_I hball hsum_deg) hrem

/-- **Archimedean Positivstellensatz refutation duality** ([Atserias and Hakoniemi, Section 5,
Theorem 19 (p. 24:16) and Lemmas 20–22 (p. 24:17)][AtseriasHakoniemi2019]; compare [Barak and
Steurer, lecture "The sos algorithm over general domains" (§5.2), Theorem 8,
pp. 4–5][BarakSteurer2016]): over an arbitrary variable type `σ`, if every variable satisfies
`C R - X v ^ 2 ∈ cone I E 2` and either `Even d` or every `f ∈ I` has even total degree, then a
degree-`d` pseudo-expectation exists iff `(I, E)` has no degree-`d` Positivstellensatz refutation.
-/
theorem exists_pseudoExpectation_iff_of_sq_bounded
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (hsq : ∀ v : σ, ∃ R : ℝ, C R - X v ^ 2 ∈ cone I E 2)
    (hdeg : Even d ∨ ∀ f ∈ I, Even f.totalDegree) :
    Nonempty (PseudoExpectation I E d) ↔ ¬ RefutableInDegree I E d :=
  exists_pseudoExpectation_iff_of_orderUnit (eqSpan E d ⊔ restrictTotalDegree σ ℝ (2 * (d / 2)))
    (fun _ hp => mem_cone_sup_of_even_factors hdeg hp) (sq_bounded_orderUnit hsq)

/-- **Archimedean Positivstellensatz `+ ε` duality** ([Atserias and Hakoniemi, Section 5,
Theorem 19 (p. 24:16), Lemmas 20–22 and Corollary 23 (p. 24:17)][AtseriasHakoniemi2019]; compare
[Barak and Steurer, lecture "The sos algorithm over general domains" (§5.2), Theorem 8,
pp. 4–5][BarakSteurer2016]): over an arbitrary variable type `σ`, if every variable satisfies
`C R - X v ^ 2 ∈ cone I E 2`, `d` is even, and `p.totalDegree ≤ d`, then `0 ≤ P p` for every
degree-`d` pseudo-expectation `P` iff `p + C ε ∈ cone I E d` for every `ε > 0`. -/
theorem forall_pseudoExpectation_apply_nonneg_of_sq_bounded
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (hsq : ∀ v : σ, ∃ R : ℝ, C R - X v ^ 2 ∈ cone I E 2)
    (hd : Even d) {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ d) :
    (∀ P : PseudoExpectation I E d, 0 ≤ P.toLinearMap p) ↔
      ∀ ε : ℝ, 0 < ε → p + C ε ∈ cone I E d :=
  forall_pseudoExpectation_apply_nonneg_of_orderUnit
    (eqSpan E d ⊔ restrictTotalDegree σ ℝ (2 * (d / 2)))
    (fun _ h => mem_cone_sup_of_even_factors (Or.inl hd) h)
    (sq_bounded_orderUnit hsq)
    (Submodule.mem_sup_right ((mem_restrictTotalDegree σ _ p).2
      (by rwa [Nat.mul_div_cancel' (even_iff_two_dvd.1 hd)])))

/-- **Ball-constrained Archimedean Positivstellensatz refutation duality** ([Barak and Steurer,
lecture "The sos algorithm over general domains" (§5.2), Theorem 8, case `f = -1`,
pp. 4–5][BarakSteurer2016]): over finitely many variables `σ`, if `C R - ∑ v, X v ^ 2 ∈ I` and
either `Even d` or every `f ∈ I` has even total degree, then a degree-`d` pseudo-expectation exists
iff `(I, E)` has no degree-`d` refutation. -/
theorem exists_pseudoExpectation_iff_of_ball [Fintype σ]
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ} {R : ℝ}
    (hball : C R - ∑ v, X v ^ 2 ∈ I)
    (hdeg : Even d ∨ ∀ f ∈ I, Even f.totalDegree) :
    Nonempty (PseudoExpectation I E d) ↔ ¬ RefutableInDegree I E d :=
  exists_pseudoExpectation_iff_of_sq_bounded (sq_bounded_of_ball hball) hdeg

/-- **Ball-constrained Archimedean Positivstellensatz `+ ε` duality** ([Barak and Steurer, lecture
"The sos algorithm over general domains" (§5.2), Theorem 8, pp. 4–5][BarakSteurer2016]): over
finitely many variables `σ`, if `C R - ∑ v, X v ^ 2 ∈ I`, `d` is even, and `p.totalDegree ≤ d`,
then `0 ≤ P p` for every degree-`d` pseudo-expectation `P` iff `p + C ε ∈ cone I E d` for every
`ε > 0`. -/
theorem forall_pseudoExpectation_apply_nonneg_of_ball [Fintype σ]
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ} {R : ℝ}
    (hball : C R - ∑ v, X v ^ 2 ∈ I)
    (hd : Even d) {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ d) :
    (∀ P : PseudoExpectation I E d, 0 ≤ P.toLinearMap p) ↔
      ∀ ε : ℝ, 0 < ε → p + C ε ∈ cone I E d :=
  forall_pseudoExpectation_apply_nonneg_of_sq_bounded (sq_bounded_of_ball hball) hd hp

end ConcreteDomains

end SOS.Psatz

namespace SOS

open MvPolynomial

variable {σ : Type*}

private theorem exists_pseudoExpectation_psatz_iff {F : List (MvPolynomial σ ℝ)} {d : ℕ} :
    Nonempty (PseudoExpectation F d) ↔ Nonempty (Psatz.PseudoExpectation ∅ {g | g ∈ F} d) :=
  ⟨fun ⟨P⟩ => ⟨P.psatz⟩, fun ⟨P⟩ => ⟨P.sos⟩⟩

private theorem totalDegree_killCompl_le {S : Finset σ} (p : MvPolynomial σ ℝ) :
    (killCompl (Subtype.val_injective (p := (· ∈ S))) p).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rw [support_killCompl, Finset.mem_preimage] at hm
  change m.degree ≤ p.totalDegree
  rw [← Finsupp.degree_mapDomain Subtype.val m]
  exact le_totalDegree hm

private theorem rename_killCompl_eq {S : Finset σ} {f : MvPolynomial σ ℝ}
    (hf : (f.vars : Set σ) ⊆ S) :
    rename (Subtype.val : S → σ) (killCompl Subtype.val_injective f) = f := by
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range f (Subtype.val : S → σ)
    Subtype.val_injective (by simpa [Subtype.range_coe] using hf)
  exact congrArg (rename (Subtype.val : S → σ)) (killCompl_rename_app Subtype.val_injective q)

private theorem map_mem_cone_empty {α β : Type*}
    (φ : MvPolynomial α ℝ →ₐ[ℝ] MvPolynomial β ℝ)
    (hdeg : ∀ r, (φ r).totalDegree ≤ r.totalDegree)
    {E : Set (MvPolynomial α ℝ)} {E' : Set (MvPolynomial β ℝ)}
    (hE : ∀ g ∈ E, φ g ∈ E') {d : ℕ} {p : MvPolynomial α ℝ}
    (hp : p ∈ Psatz.cone ∅ E d) : φ p ∈ Psatz.cone ∅ E' d := by
  obtain ⟨eqs, sums, rfl, heM, heD, hsF, hsW, hsD⟩ := hp
  rw [map_add, map_list_sum, map_list_sum]
  refine Psatz.add_mem_cone (Psatz.list_sum_mem_cone ?_) (Psatz.list_sum_mem_cone ?_)
  · simp only [List.map_map, List.mem_map, Function.comp_apply, forall_exists_index, and_imp]
    rintro _ q hq rfl
    rw [map_mul]
    exact Psatz.mul_mem_cone_of_mem_E (hE q.2 (heM q hq)) <| by
      rw [← map_mul]; exact (hdeg _).trans (heD q hq)
  · simp only [List.map_map, List.mem_map, Function.comp_apply, forall_exists_index, and_imp]
    rintro _ t ht rfl
    have hfac : t.factors = ∅ := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 (hsF t ht))
    have hpoly : φ t.toPoly = C t.weight * (φ t.base) ^ 2 := by
      simp [Psatz.Summand.toPoly_def, hfac]
    rw [hpoly]
    refine Psatz.nonneg_mul_sq_mem_cone (hsW t ht) ?_
    have htd := hsD t ht
    simp only [Psatz.Summand.degree_def, hfac, Finset.sum_empty, add_zero] at htd
    have := hdeg t.base
    omega

private noncomputable def PseudoExpectation.comap {α β : Type*}
    (φ : MvPolynomial α ℝ →ₐ[ℝ] MvPolynomial β ℝ)
    (hdeg : ∀ r, (φ r).totalDegree ≤ r.totalDegree)
    {F : List (MvPolynomial α ℝ)} {F' : List (MvPolynomial β ℝ)}
    (hF : ∀ g ∈ F, φ g ∈ F') {d : ℕ}
    (P : PseudoExpectation F' d) : PseudoExpectation F d where
  toLinearMap := P.toLinearMap.comp φ.toLinearMap
  map_one := by simp [P.map_one]
  map_sq_nonneg s hs := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_pow]
    exact P.map_sq_nonneg (φ s) (by have := hdeg s; omega)
  map_mul_eq_zero g hg q hqg := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    exact P.map_mul_eq_zero (φ g) (hF g hg) (φ q) (by rw [← map_mul]; exact (hdeg _).trans hqg)

private theorem rename_mem_of_mem_map_killCompl {S : Finset σ} {F : List (MvPolynomial σ ℝ)}
    (hF : ∀ g ∈ F, (g.vars : Set σ) ⊆ S) {g' : MvPolynomial S ℝ}
    (hg' : g' ∈ F.map (killCompl (R := ℝ) (Subtype.val_injective (p := (· ∈ S))))) :
    rename (Subtype.val : S → σ) g' ∈ F := by
  rcases List.mem_map.1 hg' with ⟨g, hg, rfl⟩
  simpa [rename_killCompl_eq (hF g hg)] using hg

private theorem approx_mem_cone_empty_iff_killCompl {S : Finset σ}
    {F : List (MvPolynomial σ ℝ)} (hF : ∀ g ∈ F, (g.vars : Set σ) ⊆ S)
    {d : ℕ} {p : MvPolynomial σ ℝ} (hp : (p.vars : Set σ) ⊆ S) :
    (∀ ε : ℝ, 0 < ε → ∃ q ∈ Psatz.cone (∅ : Set (MvPolynomial σ ℝ)) {g | g ∈ F} d,
        ∀ m, |(p - q).coeff m| < ε) ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ q ∈ Psatz.cone (∅ : Set (MvPolynomial S ℝ))
          {g | g ∈ F.map (killCompl (R := ℝ) (Subtype.val_injective (p := (· ∈ S))))} d,
        ∀ m, |(killCompl (R := ℝ) (Subtype.val_injective (p := (· ∈ S))) p - q).coeff m| < ε := by
  set π := killCompl (R := ℝ) (Subtype.val_injective (p := (· ∈ S)))
  set ι := rename (R := ℝ) (Subtype.val : S → σ)
  constructor
  · intro h ε hε
    obtain ⟨q, hq_cone, hq_lt⟩ := h ε hε
    refine ⟨π q, map_mem_cone_empty π totalDegree_killCompl_le
      (fun g hg => List.mem_map_of_mem hg) hq_cone, fun m => ?_⟩
    rw [← map_sub, coeff_killCompl]
    exact hq_lt (m.mapDomain Subtype.val)
  · intro h ε hε
    obtain ⟨q, hq_cone, hq_lt⟩ := h ε hε
    refine ⟨ι q, map_mem_cone_empty ι (totalDegree_rename_le Subtype.val)
      (fun _ hg' => rename_mem_of_mem_map_killCompl hF hg') hq_cone, fun m => ?_⟩
    rw [show p - ι q = ι (π p - q) by rw [map_sub, rename_killCompl_eq hp]]
    by_cases hm : (ι (π p - q)).coeff m = 0
    · rw [hm, abs_zero]
      exact hε
    · obtain ⟨u, rfl, _⟩ := coeff_rename_ne_zero Subtype.val (π p - q) m hm
      rw [coeff_rename_mapDomain _ Subtype.val_injective]
      exact hq_lt u

/-- **General-domain closure duality (case `f = -1`) for `SOS` equation systems** (generalizing
the hyperplane-separation step of [Barak and Steurer, lecture "The sos algorithm over general
domains" (§5.2), Theorem 8, pp. 4–5][BarakSteurer2016]): over an arbitrary variable type `σ`,
`SOS.PseudoExpectation F d` exists iff `-1` does not lie in the coefficient-wise closure of the
degree-`≤ d` SoS cone. -/
theorem exists_pseudoExpectation_iff_not_approx_refutable
    (F : List (MvPolynomial σ ℝ)) (d : ℕ) :
    Nonempty (PseudoExpectation F d) ↔
      ¬ ∀ ε : ℝ, 0 < ε →
        ∃ q ∈ Psatz.cone (∅ : Set (MvPolynomial σ ℝ)) {g | g ∈ F} d,
          ∀ m, |(q + 1).coeff m| < ε := by
  classical
  let S : Finset σ := F.toFinset.biUnion MvPolynomial.vars
  have hF : ∀ g ∈ F, (g.vars : Set σ) ⊆ S := fun g hg =>
    Finset.coe_subset.2 (Finset.subset_biUnion_of_mem MvPolynomial.vars (List.mem_toFinset.2 hg))
  let π := killCompl (R := ℝ) (Subtype.val_injective (p := (· ∈ S)))
  let ι := rename (R := ℝ) (Subtype.val : S → σ)
  have hfeas : Nonempty (PseudoExpectation F d) ↔ Nonempty (PseudoExpectation (F.map π) d) :=
    ⟨fun ⟨P⟩ => ⟨P.comap ι (totalDegree_rename_le Subtype.val)
        (fun _ hg' => rename_mem_of_mem_map_killCompl hF hg')⟩,
      fun ⟨P'⟩ => ⟨P'.comap π totalDegree_killCompl_le fun g hg => List.mem_map_of_mem hg⟩⟩
  have happrox := approx_mem_cone_empty_iff_killCompl (d := d) (p := -1) hF (by simp)
  rw [map_neg, map_one] at happrox
  calc Nonempty (PseudoExpectation F d)
      ↔ Nonempty (PseudoExpectation (F.map π) d) := hfeas
    _ ↔ Nonempty (Psatz.PseudoExpectation ∅ {g | g ∈ F.map π} d) :=
        exists_pseudoExpectation_psatz_iff
    _ ↔ ¬ ∀ ε : ℝ, 0 < ε →
          ∃ q ∈ Psatz.cone (∅ : Set (MvPolynomial S ℝ)) {g | g ∈ F.map π} d,
            ∀ m, |(q + 1).coeff m| < ε :=
        Psatz.exists_pseudoExpectation_iff_not_approx_refutable ∅ {g | g ∈ F.map π} d
    _ ↔ ¬ ∀ ε : ℝ, 0 < ε →
          ∃ q ∈ Psatz.cone (∅ : Set (MvPolynomial σ ℝ)) {g | g ∈ F} d,
            ∀ m, |(q + 1).coeff m| < ε := by
        simpa only [π, Psatz.abs_neg_one_sub_coeff] using happrox.not.symm

/-- **General-domain closure duality (general `p`) for `SOS` equation systems**: over an arbitrary
variable type `σ`, assuming a degree-`d` pseudo-expectation exists, `0 ≤ E p` for all degree-`d`
pseudo-expectations iff `p` lies in the coefficient-wise closure of the degree-`≤ d` SoS cone. -/
theorem forall_pseudoExpectation_apply_nonneg_iff
    {F : List (MvPolynomial σ ℝ)} {d : ℕ}
    (hfeas : Nonempty (PseudoExpectation F d))
    {p : MvPolynomial σ ℝ} :
    (∀ E : PseudoExpectation F d, 0 ≤ E.toLinearMap p) ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ q ∈ Psatz.cone (∅ : Set (MvPolynomial σ ℝ)) {g | g ∈ F} d,
          ∀ m, |(p - q).coeff m| < ε := by
  classical
  let S : Finset σ := p.vars ∪ F.toFinset.biUnion MvPolynomial.vars
  have hpS : (p.vars : Set σ) ⊆ S := Finset.coe_subset.2 Finset.subset_union_left
  have hF : ∀ g ∈ F, (g.vars : Set σ) ⊆ S := fun g hg =>
    Finset.coe_subset.2
      ((Finset.subset_biUnion_of_mem MvPolynomial.vars (List.mem_toFinset.2 hg)).trans
        Finset.subset_union_right)
  let π := killCompl (R := ℝ) (Subtype.val_injective (p := (· ∈ S)))
  let ι := rename (R := ℝ) (Subtype.val : S → σ)
  have hfeas' : Nonempty (Psatz.PseudoExpectation ∅ {g | g ∈ F.map π} d) :=
    let ⟨P⟩ := hfeas
    ⟨(P.comap ι (totalDegree_rename_le Subtype.val)
      (fun _ hg' => rename_mem_of_mem_map_killCompl hF hg')).psatz⟩
  have hlhs : (∀ E : PseudoExpectation F d, 0 ≤ E.toLinearMap p) ↔
      ∀ P' : Psatz.PseudoExpectation ∅ {g | g ∈ F.map π} d, 0 ≤ P'.toLinearMap (π p) := by
    constructor
    · intro h P'
      simpa [PseudoExpectation.comap] using
        h (P'.sos.comap π totalDegree_killCompl_le fun g hg => List.mem_map_of_mem hg)
    · intro h E
      have := h (E.comap ι (totalDegree_rename_le Subtype.val)
        (fun _ hg' => rename_mem_of_mem_map_killCompl hF hg')).psatz
      simpa [PseudoExpectation.comap, ι, π, rename_killCompl_eq hpS] using this
  exact (hlhs.trans (Psatz.forall_pseudoExpectation_apply_nonneg_iff hfeas' (p := π p))).trans
    (approx_mem_cone_empty_iff_killCompl hF hpS).symm

/-- **Squared-variable-bounded exact `SOS` refutation duality (every degree `d : ℕ`, even or odd):**
over an arbitrary variable type `σ`, if `C R - X v ^ 2` lies in the degree-`2` SoS cone of `F` for
every `v : σ`, then `Nonempty (SOS.PseudoExpectation F d) ↔ ¬ SOS.RefutableInDegree F d`. -/
theorem exists_pseudoExpectation_iff_of_sq_bounded
    {F : List (MvPolynomial σ ℝ)} {d : ℕ}
    (hsq : ∀ v : σ, ∃ R : ℝ,
      C R - X v ^ 2 ∈ Psatz.cone (∅ : Set (MvPolynomial σ ℝ)) {g | g ∈ F} 2) :
    Nonempty (PseudoExpectation F d) ↔ ¬ RefutableInDegree F d := by
  rw [exists_pseudoExpectation_psatz_iff, ← Psatz.refutableInDegree_empty_iff]
  exact Psatz.exists_pseudoExpectation_iff_of_sq_bounded hsq (Or.inr fun _ h => by simp at h)

/-- **Exact `SOS` refutation duality (`f = -1` case) on `{0, 1}^n`:** over an arbitrary variable
type `σ`, if `X v ^ 2 - X v ∈ F` for every variable `v : σ`, then in every degree `d : ℕ`, a
degree-`d` pseudo-expectation exists iff `F` has no degree-`≤ d` SoS refutation (the refutation
case matching `SumOfSquares.Basic`; compare [Atserias and Hakoniemi, Section 5,
p. 24:18][AtseriasHakoniemi2019] and [Barak and Steurer, lecture "Mathematical definitions" (§1.2),
Theorem 19, pp. 8–9][BarakSteurer2016] for arbitrary `f`). -/
theorem exists_pseudoExpectation_iff_of_boolAxioms
    {F : List (MvPolynomial σ ℝ)} {d : ℕ}
    (hbool : ∀ v : σ, (X v ^ 2 - X v : MvPolynomial σ ℝ) ∈ F) :
    Nonempty (PseudoExpectation F d) ↔ ¬ RefutableInDegree F d := by
  refine exists_pseudoExpectation_iff_of_sq_bounded fun v => ⟨1, ?_⟩
  have hid : (C 1 - X v ^ 2 : MvPolynomial σ ℝ) =
      C (-2) * (X v ^ 2 - X v) + (X v - 1) ^ 2 := by
    simp only [map_one, map_neg, map_ofNat]
    ring
  rw [hid]
  refine Psatz.add_mem_cone (Psatz.mul_mem_cone_of_mem_E (hbool v) ?_) (Psatz.sq_mem_cone ?_)
  · total_degree
  · have h : (X v - 1 : MvPolynomial σ ℝ).totalDegree ≤ 1 := by total_degree
    exact Nat.mul_le_mul_left 2 h

/-- **Exact `SOS` refutation duality (`f = -1` case) on `{±1}^n`:** over an arbitrary variable
type `σ`, if `X v ^ 2 - 1 ∈ F` for every variable `v : σ`, then in every degree `d : ℕ`, a
degree-`d` pseudo-expectation exists iff `F` has no degree-`≤ d` SoS refutation (the refutation
case matching `SumOfSquares.Basic`; compare [Atserias and Hakoniemi, Section 5,
p. 24:18][AtseriasHakoniemi2019] and [Barak and Steurer, lecture "Mathematical definitions" (§1.2),
Theorem 19, pp. 8–9][BarakSteurer2016] for arbitrary `f`). -/
theorem exists_pseudoExpectation_iff_of_pmOne
    {F : List (MvPolynomial σ ℝ)} {d : ℕ}
    (hpm : ∀ v : σ, (X v ^ 2 - 1 : MvPolynomial σ ℝ) ∈ F) :
    Nonempty (PseudoExpectation F d) ↔ ¬ RefutableInDegree F d := by
  refine exists_pseudoExpectation_iff_of_sq_bounded fun v => ⟨1, ?_⟩
  have hid : (C 1 - X v ^ 2 : MvPolynomial σ ℝ) = (-1) * (X v ^ 2 - 1) := by
    simp only [map_one]
    ring
  rw [hid]
  refine Psatz.mul_mem_cone_of_mem_E (hpm v) ?_
  total_degree

end SOS

/-- **Converse refutation duality for parity systems:** for every finite parity system `P`, in
every degree `d : ℕ`, `P.toPolys ℝ` admits a degree-`d` sum-of-squares pseudo-expectation iff it has
no sum-of-squares refutation of degree at most `d`. -/
theorem ParitySystem.exists_pseudoExpectation_toPolys_iff {σ : Type*} [Fintype σ]
    (P : ParitySystem σ) (d : ℕ) :
    Nonempty (SOS.PseudoExpectation (P.toPolys ℝ) d) ↔
      ¬ SOS.RefutableInDegree (P.toPolys ℝ) d :=
  SOS.exists_pseudoExpectation_iff_of_pmOne (ParitySystem.X_sq_sub_one_mem_toPolys P)

end Cslib.Logic.PL
