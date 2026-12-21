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

private theorem exists_linearMap_nonneg_of_not_approx [Finite σ]
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ} {p₀ : MvPolynomial σ ℝ}
    (hnot : ¬ ∀ ε : ℝ, 0 < ε → ∃ q ∈ cone I E d, ∀ m, |(p₀ - q).coeff m| < ε) :
    ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, (∀ q ∈ cone I E d, 0 ≤ L q) ∧ L p₀ < 0 := by
  classical
  by_cases hp₀ : p₀.totalDegree ≤ d
  · have : Fintype {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} :=
      (Finsupp.finite_of_degree_le (σ := σ) d).fintype
    let ev := LinearMap.pi fun m : {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d} => lcoeff ℝ m.val
    have hnotMem : ev p₀ ∉ closure (ev '' cone I E d) := fun hcl => hnot fun ε hε => by
      obtain ⟨_, ⟨q, hq, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 hcl ε hε
      rw [dist_eq_norm, pi_norm_lt_iff hε] at hdist
      exact ⟨q, hq, fun m => if hm : m.sum (fun _ e => e) ≤ d then by
        simpa [ev, Real.norm_eq_abs, AddMonoidAlgebra.coeff_sub_apply] using hdist ⟨m, hm⟩
      else by
        simpa [AddMonoidAlgebra.coeff_sub_apply,
          coeff_eq_zero_of_totalDegree_lt (hp₀.trans_lt (Nat.lt_of_not_le hm)),
          coeff_eq_zero_of_totalDegree_lt
            ((totalDegree_le_of_mem_cone hq).trans_lt (Nat.lt_of_not_le hm))] using hε⟩
    obtain ⟨f, s, hfC, hfp⟩ := geometric_hahn_banach_closed_point
      (Convex.linear_image (fun _ hx _ hy _ _ ha hb _ =>
        add_mem_cone (smul_mem_cone ha hx) (smul_mem_cone hb hy)) ev).closure
      isClosed_closure hnotMem
    have hs : 0 < s := by simpa using hfC 0 (subset_closure ⟨0, zero_mem_cone, map_zero _⟩)
    exact ⟨(-f.toLinearMap).comp ev, fun q hq =>
        neg_nonneg.2 (le_of_not_gt fun (hpos : 0 < f (ev q)) =>
          lt_irrefl s (by
            simpa [smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] using hfC _
              (subset_closure ⟨(s / f (ev q)) • q, smul_mem_cone (div_pos hs hpos).le hq,
                map_smul _ _ _⟩))),
      by simpa using neg_lt_zero.2 (hs.trans hfp)⟩
  · obtain ⟨m, hm_supp, hmd⟩ : ∃ m ∈ p₀.support, d < m.sum (fun _ e => e) := by
      simpa [totalDegree, Finset.sup_le_iff] using hp₀
    exact ⟨(-p₀.coeff m) • lcoeff ℝ m, fun q hq => by
        simp [lcoeff_apply,
          coeff_eq_zero_of_totalDegree_lt ((totalDegree_le_of_mem_cone hq).trans_lt hmd)],
      by simpa [lcoeff_apply, neg_mul] using
        neg_lt_zero.2 (mul_self_pos.2 (mem_support_iff.1 hm_supp))⟩

private noncomputable def scalePseudoExpectation
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (hL_cone : ∀ p ∈ cone I E d, 0 ≤ L p)
    (hL_one : 0 < L 1) : PseudoExpectation I E d :=
  pseudoExpectationOfConeNonneg ((L 1)⁻¹ • L) (by simp [hL_one.ne']) fun p hp =>
    mul_nonneg (inv_nonneg.2 hL_one.le) (hL_cone p hp)

private theorem nonneg_of_forall_approx_mem_cone [Finite σ]
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (hL_cone : ∀ q ∈ cone I E d, 0 ≤ L q)
    {p : MvPolynomial σ ℝ}
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ q ∈ cone I E d, ∀ m, |(p - q).coeff m| < ε) :
    0 ≤ L p := by
  classical
  let B := (Finsupp.finite_of_degree_le (σ := σ) d).toFinset
  have hpB : p.support ⊆ B := fun m hm => (Set.Finite.mem_toFinset _).2 <| show m.degree ≤ d from
    le_of_not_gt fun hmd =>
      let ⟨q, hq, hlt⟩ := happrox |p.coeff m| (abs_pos.2 (mem_support_iff.1 hm))
      lt_irrefl |p.coeff m| (by simpa [AddMonoidAlgebra.coeff_sub_apply,
        coeff_eq_zero_of_totalDegree_lt ((totalDegree_le_of_mem_cone hq).trans_lt hmd)] using hlt m)
  let M : ℝ := 1 + ∑ m ∈ B, |L (monomial m 1)|
  have hM : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨q, hq, hlt⟩ := happrox (δ / M) (div_pos hδ hM)
  have hle : -(L p - L q) ≤ (δ / M) * ∑ m ∈ B, |L (monomial m 1)| := by
    rw [← map_sub, (p - q).as_sum, map_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm => (Set.Finite.mem_toFinset _).2 <| (le_totalDegree hm).trans <|
          totalDegree_sub_le (Finset.sup_le fun _ hm => (Set.Finite.mem_toFinset _).1 (hpB hm))
            (totalDegree_le_of_mem_cone hq))
        fun _ _ _ => by positivity).trans' <| Finset.sum_le_sum fun m _ => ?_
    rw [← mul_one ((p - q).coeff m), ← smul_eq_mul, ← smul_monomial, map_smul, smul_eq_mul]
    exact (neg_le_abs _).trans ((abs_mul ((p - q).coeff m) (L (monomial m 1))).symm ▸
      mul_le_mul_of_nonneg_right (hlt m).le (abs_nonneg _))
  nlinarith [hL_cone q hq, div_mul_cancel₀ δ hM.ne']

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
      ¬ ∀ ε : ℝ, 0 < ε → ∃ q ∈ cone I E d, ∀ m, |(q + 1).coeff m| < ε :=
  ⟨fun ⟨P⟩ happrox => by
      linarith [nonneg_of_forall_approx_mem_cone P.toLinearMap (fun _ => P.nonneg_of_mem_cone)
        (p := -1) (by simpa only [abs_neg_one_sub_coeff] using happrox),
        map_neg P.toLinearMap 1, P.map_one],
    fun hnot =>
      let ⟨L, hL_cone, hLw₀⟩ := exists_linearMap_nonneg_of_not_approx (I := I) (E := E) (d := d)
        (p₀ := -1) (by simpa only [abs_neg_one_sub_coeff] using hnot)
      ⟨scalePseudoExpectation L hL_cone (by linarith [map_neg L 1])⟩⟩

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
      ∀ ε : ℝ, 0 < ε → ∃ q ∈ cone I E d, ∀ m, |(p - q).coeff m| < ε :=
  ⟨fun hall => by_contra fun hnot => by
      obtain ⟨L, hL_cone, hLp⟩ := exists_linearMap_nonneg_of_not_approx hnot
      obtain ⟨P₀⟩ := hfeas
      by_cases hL1 : 0 < L 1
      · exact not_lt_of_ge (hall (scalePseudoExpectation L hL_cone hL1))
          (mul_neg_of_pos_of_neg (inv_pos.2 hL1) hLp)
      · let t : ℝ := (|P₀.toLinearMap p| + 1) / (-L p)
        have hPp := hall (pseudoExpectationOfConeNonneg (P₀.toLinearMap + t • L)
          (by simp [P₀.map_one, le_antisymm (not_lt.1 hL1) (hL_cone 1 one_mem_cone)])
          fun q hq => add_nonneg (P₀.nonneg_of_mem_cone hq)
            (mul_nonneg (div_pos (by positivity) (neg_pos.2 hLp)).le (hL_cone q hq)))
        simp only [pseudoExpectationOfConeNonneg, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, t, div_neg, neg_mul, div_mul_cancel₀ _ hLp.ne] at hPp
        linarith [le_abs_self (P₀.toLinearMap p)],
    fun happrox P =>
      nonneg_of_forall_approx_mem_cone P.toLinearMap (fun _ => P.nonneg_of_mem_cone) happrox⟩

end GeneralDomain

/-! ## Order-unit exact duality and minimum attainment via M. Riesz's extension theorem -/

section OrderUnit

variable {σ : Type*}

private theorem exists_pseudoExpectation_of_span_nonneg
    {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (W : Submodule ℝ (MvPolynomial σ ℝ))
    (hC_sub : ∀ p ∈ cone I E d, p ∈ W)
    (hunit : ∀ w ∈ W, ∃ M : ℝ, C M - w ∈ cone I E d)
    {p : MvPolynomial σ ℝ} (hpW : p ∈ W) (α : ℝ)
    (hnonneg : ∀ a b : ℝ, C a + b • p ∈ cone I E d → 0 ≤ a + b * α) :
    ∃ P : PseudoExpectation I E d, P.toLinearMap p = α := by
  let s : PointedCone ℝ W :=
    ⟨⟨⟨{x : W | (x : MvPolynomial σ ℝ) ∈ cone I E d}, fun hx hy => add_mem_cone hx hy⟩,
      zero_mem_cone⟩, fun c _ hx => smul_mem_cone c.val_nonneg hx⟩
  let φ : ℝ × ℝ →ₗ[ℝ] W := (LinearMap.fst ℝ ℝ ℝ).smulRight ⟨1, hC_sub 1 one_mem_cone⟩ +
    (LinearMap.snd ℝ ℝ ℝ).smulRight ⟨p, hpW⟩
  let ψ : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + α • LinearMap.snd ℝ ℝ ℝ
  have hker : LinearMap.ker φ ≤ LinearMap.ker ψ := fun x hx => LinearMap.mem_ker.2 <| by
    have h0 : C x.1 + x.2 • p = 0 := by simpa [φ, smul_eq_C_mul] using congrArg Subtype.val hx
    have hψ : ψ x = x.1 + x.2 * α := by simp [ψ, mul_comm]
    linarith [hnonneg x.1 x.2 (h0.symm ▸ zero_mem_cone),
      hnonneg (-x.1) (-x.2) (by simpa [map_neg, neg_smul, ← neg_add, h0] using zero_mem_cone)]
  let f₀ : LinearMap.range φ →ₗ[ℝ] ℝ :=
    ((LinearMap.ker φ).liftQ ψ hker).comp φ.quotKerEquivRange.symm.toLinearMap
  have hf_app (x : ℝ × ℝ) : f₀ ⟨φ x, LinearMap.mem_range_self φ x⟩ = x.1 + x.2 * α := by
    simp [f₀, LinearMap.quotKerEquivRange_symm_apply_image, ψ, mul_comm]
  obtain ⟨g, hg_eq, hg_cone⟩ := riesz_extension s ⟨LinearMap.range φ, f₀⟩
    (fun ⟨_, ⟨⟨a, b⟩, rfl⟩⟩ hx => show 0 ≤ f₀ ⟨φ (a, b), LinearMap.mem_range_self φ (a, b)⟩ from
      hf_app (a, b) ▸ hnonneg a b (by simpa [s, φ, smul_eq_C_mul] using hx))
    fun y => let ⟨M, hM⟩ := hunit (-y) (W.neg_mem y.property)
      ⟨⟨φ (M, 0), LinearMap.mem_range_self φ (M, 0)⟩,
        by simpa [s, φ, smul_eq_C_mul, sub_neg_eq_add] using hM⟩
  obtain ⟨L, hL⟩ := g.exists_extend
  have hL_eq (x : ℝ × ℝ) : L (φ x) = x.1 + x.2 * α :=
    (LinearMap.ext_iff.1 hL (φ x)).trans
      ((hg_eq ⟨φ x, LinearMap.mem_range_self φ x⟩).trans (hf_app x))
  exact ⟨pseudoExpectationOfConeNonneg L (by simpa [φ] using hL_eq (1, 0))
      fun q hq => (LinearMap.ext_iff.1 hL ⟨q, hC_sub q hq⟩).symm ▸ hg_cone ⟨q, hC_sub q hq⟩ hq,
    by simpa [pseudoExpectationOfConeNonneg, φ] using hL_eq (0, 1)⟩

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
    Nonempty (PseudoExpectation I E d) ↔ ¬ RefutableInDegree I E d :=
  ⟨fun ⟨P⟩ => P.not_refutableInDegree, fun hnot =>
    let ⟨P, _⟩ := exists_pseudoExpectation_of_span_nonneg W hC_sub hunit W.zero_mem 0
      fun a _ ha => by
      simp only [smul_zero, add_zero, mul_zero] at ha ⊢
      exact by_contra fun ha_neg => hnot <| neg_one_mem_cone_iff.1 <| by
        simpa [smul_eq_C_mul, ← map_mul, inv_neg, inv_mul_cancel₀ (by linarith : a ≠ 0)] using
          smul_mem_cone (inv_pos.2 (by linarith : 0 < -a)).le ha
    ⟨P⟩⟩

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
  obtain ⟨⟨M, hM⟩, ⟨P₀⟩⟩ := And.intro (hunit (-p) (W.neg_mem hpW)) hfeas
  have hS_ub (Q : PseudoExpectation I E d) : Q.toLinearMap p ∈ upperBounds S := fun r hr => by
    linarith [Q.nonneg_of_mem_cone hr, map_sub Q.toLinearMap p (C r), Q.map_C r]
  have hα : IsLUB S (sSup S) :=
    isLUB_csSup ⟨-M, by simpa [S, sub_eq_add_neg, add_comm] using hM⟩ ⟨P₀.toLinearMap p, hS_ub P₀⟩
  obtain ⟨P, hPp⟩ := exists_pseudoExpectation_of_span_nonneg W hC_sub hunit hpW (sSup S)
    fun a b hpoly => by
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · have hα_le : sSup S ≤ a / (-b) := hα.2 fun r hr => (le_div_iff₀ (by linarith)).2 <| by
        have h := P₀.nonneg_of_mem_cone
          (add_mem_cone (smul_mem_cone (by linarith : 0 ≤ -b) hr) hpoly)
        simp only [map_add, map_smul, map_sub, P₀.map_C, smul_eq_mul] at h
        linarith
      linarith [(le_div_iff₀ (by linarith : 0 < -b)).1 hα_le]
    · linarith [P₀.nonneg_of_mem_cone (by simpa using hpoly), P₀.map_C a]
    · linarith [(le_div_iff₀ hb).1 (neg_le.1 <| hα.1 <| by
        simpa [S, smul_add, smul_smul, inv_mul_cancel₀ hb.ne', div_eq_inv_mul, C_mul',
          sub_eq_add_neg, add_comm] using smul_mem_cone (inv_pos.2 hb).le hpoly)]
  exact ⟨P, hPp.symm ▸ hα, fun Q => hPp.symm ▸ hα.2 (hS_ub Q)⟩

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
  refine ⟨fun hall ε hε => ?_, fun hcert P => le_of_forall_pos_lt_add fun ε hε => by
    linarith [P.nonneg_of_mem_cone (hcert (ε / 2) (half_pos hε)),
      map_add P.toLinearMap p (C (ε / 2)), P.map_C (ε / 2)]⟩
  by_cases hfeas : Nonempty (PseudoExpectation I E d)
  · obtain ⟨P, hLUB, _⟩ := exists_pseudoExpectation_isLUB_of_orderUnit W hC_sub hunit hfeas hpW
    obtain ⟨r, hr, hlt⟩ := hLUB.exists_between (by linarith [hall P] : -ε < P.toLinearMap p)
    exact (by rw [map_add, ← add_assoc, sub_add_cancel] : (p - C r) + C (r + ε) = p + C ε) ▸
      add_mem_cone hr (C_nonneg_mem_cone (by linarith))
  · have hneg1 : (-1 : MvPolynomial σ ℝ) ∈ cone I E d := neg_one_mem_cone_iff.2 <|
      not_not.1 fun hn => hfeas ((exists_pseudoExpectation_iff_of_orderUnit W hC_sub hunit).2 hn)
    obtain ⟨M, hMp⟩ := hunit (-p) (W.neg_mem hpW)
    exact (show (C (max M 0) - -p) + (max M 0) • (-1 : MvPolynomial σ ℝ) + C ε = p + C ε by
        rw [sub_neg_eq_add, smul_eq_C_mul, mul_neg_one, add_comm (C _), add_neg_cancel_right]) ▸
      add_mem_cone (add_mem_cone (C_sub_mem_cone_of_le (le_max_left M 0) hMp)
        (smul_mem_cone (le_max_right M 0) hneg1)) (C_nonneg_mem_cone hε.le)

end OrderUnit

/-! ## Concrete instantiations: CNF box, Archimedean domains, Boolean cube, and `±1` cube -/

section ConcreteDomains

variable {σ : Type*}

private noncomputable def eqSpan (E : Set (MvPolynomial σ ℝ)) (d : ℕ) :
    Submodule ℝ (MvPolynomial σ ℝ) :=
  Submodule.span ℝ {p | ∃ g ∈ E, ∃ h : MvPolynomial σ ℝ, (h * g).totalDegree ≤ d ∧ h * g = p}

private theorem eqSpan_le_eqIdeal {E : Set (MvPolynomial σ ℝ)} {d : ℕ} {e : MvPolynomial σ ℝ}
    (he : e ∈ eqSpan E d) : e ∈ eqIdeal E d :=
  Submodule.span_induction (fun _ ⟨_, hg, _, hdeg, h⟩ => h ▸ mul_mem_eqIdeal_of_mem hg hdeg)
    (zero_mem _) (fun _ _ _ _ => add_mem)
    (fun a _ _ ih =>
      smul_eq_C_mul _ a ▸ eqIdeal_mono Set.Subset.rfl (by simp) (mul_mem_eqIdeal (C a) ih))
    he

private theorem mem_cone_sup_of_even_factors {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (hdeg : Even d ∨ ∀ f ∈ I, Even f.totalDegree) {p : MvPolynomial σ ℝ}
    (hp : p ∈ cone I E d) : p ∈ eqSpan E d ⊔ restrictTotalDegree σ ℝ (2 * (d / 2)) := by
  rcases hdeg with hd_even | hI_even
  · rw [Nat.mul_div_cancel' (even_iff_two_dvd.1 hd_even)]
    exact Submodule.mem_sup_right <|
      (mem_restrictTotalDegree σ d _).2 (totalDegree_le_of_mem_cone hp)
  · refine cone_induction (P := (· ∈ eqSpan E d ⊔ restrictTotalDegree σ ℝ (2 * (d / 2))))
      (Submodule.add_mem _)
      (fun {h g} hg hgd => Submodule.mem_sup_left (Submodule.subset_span ⟨g, hg, h, hgd, rfl⟩))
      (fun t hf _ htd => Submodule.mem_sup_right ((mem_restrictTotalDegree σ _ _).2 ?_)) hp
    obtain ⟨r, hr⟩ : Even t.degree := Summand.degree_def t ▸ (even_two_mul _).add
      (Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero fun f hft => hI_even f (hf hft))
    exact t.totalDegree_toPoly_le.trans (by omega)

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

private theorem sq_bounded_monomial_sq {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (hsq : ∀ v : σ, ∃ R : ℝ, C R - X v ^ 2 ∈ cone I E 2) (s : σ →₀ ℕ) (hs : 2 * s.degree ≤ d) :
    ∃ M : ℝ, C M - (monomial s 1) ^ 2 ∈ cone I E d := by
  classical
  have hmem : ∀ t : Multiset σ, 2 * t.card ≤ d →
      ∃ M : ℝ, C M - (monomial t.toFinsupp 1) ^ 2 ∈ cone I E d :=
    fun t => Multiset.induction_on t
      (fun _ => ⟨1, by simpa using zero_mem_cone⟩) fun v t ih ht => by
      obtain ⟨⟨M', hM'⟩, ⟨R, hR⟩⟩ := And.intro (ih (by linarith [Multiset.card_cons v t])) (hsq v)
      have hdeg_t : (monomial t.toFinsupp (1 : ℝ)).totalDegree ≤ t.card :=
        (totalDegree_monomial_le _ _).trans (by simp)
      refine ⟨max R 0 * M', (show C (max R 0 * M') - (monomial (v ::ₘ t).toFinsupp 1) ^ 2 =
          max R 0 • (C M' - (monomial t.toFinsupp 1) ^ 2) +
            (monomial t.toFinsupp 1) ^ 2 * (C (max R 0) - X v ^ 2) by
        rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
          (by rw [X, monomial_mul_monomial, one_mul] :
            monomial (Finsupp.single v 1 + t.toFinsupp) (1 : ℝ) = X v * monomial t.toFinsupp 1),
          map_mul, smul_eq_C_mul]
        ring) ▸ add_mem_cone (smul_mem_cone (le_max_right R 0) hM')
          (cone_mono le_rfl le_rfl (by linarith [Multiset.card_cons v t])
            (sq_mul_mem_cone (C_sub_mem_cone_of_le (le_max_left R 0) hR)))⟩
  simpa using hmem s.toMultiset (Finsupp.card_toMultiset s ▸ hs)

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
  obtain ⟨Ma, hMa⟩ := sq_bounded_monomial_sq (d := d) hsq a (by omega)
  obtain ⟨Mb, hMb⟩ := sq_bounded_monomial_sq (d := d) hsq b (by omega)
  have hprod (y : MvPolynomial σ ℝ) (hy : y.totalDegree ≤ k) (hMy : C Mb - y ^ 2 ∈ cone I E d) :
      C ((Ma + Mb) / 2) + monomial a 1 * y ∈ cone I E d :=
    (show C ((Ma + Mb) / 2) + monomial a 1 * y =
        (2⁻¹ : ℝ) • ((monomial a 1 + y) ^ 2 + (C Ma - (monomial a 1) ^ 2) + (C Mb - y ^ 2)) by
      rw [show (monomial a 1 + y) ^ 2 + (C Ma - (monomial a 1) ^ 2) + (C Mb - y ^ 2) =
          C (Ma + Mb) + (2 : ℝ) • (monomial a 1 * y) by
        rw [map_add, smul_eq_C_mul, map_ofNat]
        ring, smul_add, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul,
        smul_eq_C_mul, ← map_mul, mul_comm 2⁻¹, div_eq_mul_inv]) ▸
    smul_mem_cone (by norm_num) (add_mem_cone (add_mem_cone (sq_mem_cone <|
      (Nat.mul_le_mul_left 2
        (totalDegree_add_le ((totalDegree_monomial_le _ _).trans ha) hy)).trans hk2)
      hMa) hMy)
  have hdb : (monomial b (1 : ℝ)).totalDegree ≤ k := (totalDegree_monomial_le _ _).trans hb
  exact ⟨(Ma + Mb) / 2, by simpa using hprod _ hdb hMb,
    by simpa [sub_eq_add_neg] using hprod (-monomial b 1) (by simpa using hdb) (by simpa using hMb)⟩

private theorem sq_bounded_orderUnit {I E : Set (MvPolynomial σ ℝ)} {d : ℕ}
    (hsq : ∀ v : σ, ∃ R : ℝ, C R - X v ^ 2 ∈ cone I E 2) :
    ∀ w ∈ eqSpan E d ⊔ restrictTotalDegree σ ℝ (2 * (d / 2)),
      ∃ M : ℝ, C M - w ∈ cone I E d := fun w hw => by
  rcases Submodule.mem_sup.1 hw with ⟨e, he, p, hp, rfl⟩
  obtain ⟨M, _, hMp⟩ := exists_nonneg_const_sub_mem_cone_of_monomial_two_sided (I := I) (E := E)
    (d := d) (p := p) fun m hm => sq_bounded_monomial_two_sided (Nat.mul_div_le d 2) hsq
      ((le_totalDegree hm).trans ((mem_restrictTotalDegree σ (2 * (d / 2)) p).1 hp))
  exact ⟨M, (show C M - (e + p) = -e + (C M - p) by ring) ▸
    add_mem_cone (eqIdeal_le_cone (neg_mem (eqSpan_le_eqIdeal he))) hMp⟩

private theorem sq_bounded_of_ball [Fintype σ] {I E : Set (MvPolynomial σ ℝ)} {R : ℝ}
    (hball : C R - ∑ v, X v ^ 2 ∈ I) (v : σ) :
    ∃ R' : ℝ, C R' - X v ^ 2 ∈ cone I E 2 := by
  classical
  exact ⟨R, (show C R - X v ^ 2 = (C R - ∑ w, X w ^ 2) + ∑ w ∈ Finset.univ.erase v, X w ^ 2 by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      ring) ▸
    add_mem_cone (mem_cone_of_mem_I hball (by total_degree))
      (sum_mem_cone _ fun w _ => sq_mem_cone (by simp))⟩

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
  exact Finset.sup_le fun m hm => (Finsupp.degree_mapDomain Subtype.val m).symm.trans_le
    (le_totalDegree (Finset.mem_preimage.1 (support_killCompl (p := p) _ ▸ hm)))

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
    (hp : p ∈ Psatz.cone ∅ E d) : φ p ∈ Psatz.cone ∅ E' d :=
  Psatz.map_mem_cone φ hdeg (fun _ h => False.elim h) (fun hg hd => by
    rw [map_mul]
    exact Psatz.mul_mem_cone_of_mem_E (hE _ hg) ((map_mul φ _ _).symm ▸ (hdeg _).trans hd)) hp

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
    exact P.map_sq_nonneg (φ s) ((Nat.mul_le_mul_left 2 (hdeg s)).trans hs)
  map_mul_eq_zero g hg q hqg := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    exact P.map_mul_eq_zero (φ g) (hF g hg) (φ q) ((map_mul φ _ _).symm ▸ (hdeg _).trans hqg)

private theorem rename_mem_of_mem_map_killCompl {S : Finset σ} {F : List (MvPolynomial σ ℝ)}
    (hF : ∀ g ∈ F, (g.vars : Set σ) ⊆ S) {g' : MvPolynomial S ℝ}
    (hg' : g' ∈ F.map (killCompl (R := ℝ) (Subtype.val_injective (p := (· ∈ S))))) :
    rename (Subtype.val : S → σ) g' ∈ F := by
  rcases List.mem_map.1 hg' with ⟨g, hg, rfl⟩
  simpa [rename_killCompl_eq (hF g hg)] using hg

private noncomputable def PseudoExpectation.restrict {S : Finset σ} {F : List (MvPolynomial σ ℝ)}
    (hF : ∀ g ∈ F, (g.vars : Set σ) ⊆ S) {d : ℕ} (P : PseudoExpectation F d) :
    PseudoExpectation (F.map (killCompl (R := ℝ) (Subtype.val_injective (p := (· ∈ S))))) d :=
  P.comap (rename Subtype.val) (totalDegree_rename_le Subtype.val)
    fun _ hg' => rename_mem_of_mem_map_killCompl hF hg'

private noncomputable def PseudoExpectation.extend {S : Finset σ} {F : List (MvPolynomial σ ℝ)}
    {d : ℕ}
    (P : PseudoExpectation (F.map (killCompl (R := ℝ) (Subtype.val_injective (p := (· ∈ S))))) d) :
    PseudoExpectation F d :=
  P.comap (killCompl Subtype.val_injective) totalDegree_killCompl_le fun _ => List.mem_map_of_mem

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
  refine ⟨fun h ε hε =>
      let ⟨q, hq, hlt⟩ := h ε hε
      ⟨π q, map_mem_cone_empty π totalDegree_killCompl_le (fun _ => List.mem_map_of_mem) hq,
        fun m => by simpa only [π, ← map_sub, coeff_killCompl] using hlt (m.mapDomain Subtype.val)⟩,
    fun h ε hε =>
      let ⟨q, hq, hlt⟩ := h ε hε
      ⟨ι q, map_mem_cone_empty ι (totalDegree_rename_le Subtype.val)
        (fun _ => rename_mem_of_mem_map_killCompl hF) hq, fun m => by
          rw [show p - ι q = ι (π p - q) by rw [map_sub, rename_killCompl_eq hp]]
          exact if hm : (ι (π p - q)).coeff m = 0 then by simpa only [hm, abs_zero] using hε
          else let ⟨u, hu, _⟩ := coeff_rename_ne_zero Subtype.val (π p - q) m hm
            hu ▸ (coeff_rename_mapDomain _ Subtype.val_injective (π p - q) u).symm ▸ hlt u⟩⟩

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
  exact ((⟨Nonempty.map (·.restrict hF), Nonempty.map (·.extend)⟩ :
      Nonempty (PseudoExpectation F d) ↔ _).trans
    (exists_pseudoExpectation_psatz_iff.trans
      (Psatz.exists_pseudoExpectation_iff_not_approx_refutable ∅ _ d))).trans
    (by simpa only [map_neg, map_one, Psatz.abs_neg_one_sub_coeff] using
      (approx_mem_cone_empty_iff_killCompl (d := d) (p := -1) hF (by simp)).not.symm)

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
  have hF : ∀ g ∈ F, (g.vars : Set σ) ⊆ S := fun g hg => Finset.coe_subset.2 <|
    (Finset.subset_biUnion_of_mem MvPolynomial.vars (List.mem_toFinset.2 hg)).trans
      Finset.subset_union_right
  exact (Iff.trans
    ⟨fun h P' => by simpa [PseudoExpectation.extend, PseudoExpectation.comap] using h P'.sos.extend,
      fun h E => by
        simpa [PseudoExpectation.restrict, PseudoExpectation.comap,
          rename_killCompl_eq (Finset.coe_subset.2 Finset.subset_union_left)] using
          h (E.restrict hF).psatz⟩
    (Psatz.forall_pseudoExpectation_apply_nonneg_iff
      (hfeas.map fun P => (P.restrict hF).psatz))).trans
    (approx_mem_cone_empty_iff_killCompl hF (Finset.coe_subset.2 Finset.subset_union_left)).symm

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
    Nonempty (PseudoExpectation F d) ↔ ¬ RefutableInDegree F d :=
  exists_pseudoExpectation_iff_of_sq_bounded fun v => ⟨1,
    (show (C 1 - X v ^ 2 : MvPolynomial σ ℝ) = C (-2) * (X v ^ 2 - X v) + (X v - 1) ^ 2 by
      simp only [map_one, map_neg, map_ofNat]
      ring) ▸
    Psatz.add_mem_cone (Psatz.mul_mem_cone_of_mem_E (hbool v) (by total_degree))
      (Psatz.sq_mem_cone (Nat.mul_le_mul_left 2
        (by total_degree : (X v - 1 : MvPolynomial σ ℝ).totalDegree ≤ 1)))⟩

/-- **Exact `SOS` refutation duality (`f = -1` case) on `{±1}^n`:** over an arbitrary variable
type `σ`, if `X v ^ 2 - 1 ∈ F` for every variable `v : σ`, then in every degree `d : ℕ`, a
degree-`d` pseudo-expectation exists iff `F` has no degree-`≤ d` SoS refutation (the refutation
case matching `SumOfSquares.Basic`; compare [Atserias and Hakoniemi, Section 5,
p. 24:18][AtseriasHakoniemi2019] and [Barak and Steurer, lecture "Mathematical definitions" (§1.2),
Theorem 19, pp. 8–9][BarakSteurer2016] for arbitrary `f`). -/
theorem exists_pseudoExpectation_iff_of_pmOne
    {F : List (MvPolynomial σ ℝ)} {d : ℕ}
    (hpm : ∀ v : σ, (X v ^ 2 - 1 : MvPolynomial σ ℝ) ∈ F) :
    Nonempty (PseudoExpectation F d) ↔ ¬ RefutableInDegree F d :=
  exists_pseudoExpectation_iff_of_sq_bounded fun v => ⟨1,
    (show (-1) * (X v ^ 2 - 1) = (C 1 - X v ^ 2 : MvPolynomial σ ℝ) by
      simp only [map_one, neg_mul, one_mul, neg_sub]) ▸
      Psatz.mul_mem_cone_of_mem_E (hpm v) (by total_degree)⟩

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
