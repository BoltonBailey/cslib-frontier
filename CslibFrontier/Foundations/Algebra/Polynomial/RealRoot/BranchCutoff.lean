/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/
module
-- upstream: candidate (Mathlib, polynomial root bounds)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.CoeffNormBound
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Algebra.Polynomial

/-!
# Cutoffs, growth, and sign separation for algebraic root branches

View an integer bivariate polynomial as a polynomial in the parameter whose coefficients are
polynomials in the branch value. A bounded nondecreasing root branch converges to a root of the
leading coefficient (`eval₂_leadingCoeff_eq_zero_of_tendsto_atTop`). A continuous branch below a
cutoff stays below it once the polynomial specialized at that cutoff has no further roots in the
parameter (`bounded_root_branch_iff_lt`).

For a real bivariate polynomial of branch-value degree at most `D`, a divergent root at parameter
`v ^ (D + 1)` eventually exceeds `v` (`eventually_lt_of_eval₂_pow_eq_zero`). For a fixed-degree
family with continuous coefficients, all real roots admit a locally uniform upper bound
(`exists_eventually_eval_ne_zero_of_fixed_degree`), so a jointly continuous test with zeros
confined to the family has clopen eventual-sign pieces (`eventualSign_isClopen_of_fixed_degree`).

Adapted from `PolynomialBranchLimit`, `AlgebraicMinimumThreshold`, `IntegerAlgebraicThreshold`,
`PolynomialFilteredLimit`, `PolynomialGrowthLimits`, `AlgebraicBranchGrowth`,
`AlgebraicPowerScaleTest`, `LocalPolynomialRootBound`, and `DegreePieceSeparation` in lean-canny
at `970f28a5ecefc1327402ade16c068aa4b1b2c183`.
-/

public section

namespace Polynomial

open Filter Set
open Cslib.ForMathlib.Polynomial (abs_lt_coeffNorm1_add_one_of_eval₂_eq_zero)
open scoped Topology

/-- Along a nontrivial filter, a convergent family of roots limits to a root of the
leading parameter coefficient when the parameter tends to positive infinity. -/
theorem eval₂_leadingCoeff_eq_zero_of_tendsto_atTop {ι : Type*} {l : Filter ι} [NeBot l]
    (P : Polynomial (Polynomial ℤ)) {u m : ι → ℝ} {L : ℝ}
    (hu : Tendsto u l atTop) (hm : Tendsto m l (𝓝 L))
    (hroot : ∀ᶠ k in l, P.eval₂ (eval₂RingHom (Int.castRingHom ℝ) (m k)) (u k) = 0) :
    P.leadingCoeff.eval₂ (Int.castRingHom ℝ) L = 0 := by
  have hc : Tendsto (fun k => P.reverse.eval₂ (eval₂RingHom (Int.castRingHom ℝ) (m k)) (u k)⁻¹) l
      (𝓝 (P.reverse.eval₂ (eval₂RingHom (Int.castRingHom ℝ) L) 0)) := by
    simpa only [eval₂_eq_sum, Polynomial.sum, coe_eval₂RingHom, Function.comp_def] using
      tendsto_finsetSum P.reverse.support fun i _ =>
        (((P.reverse.coeff i).continuous_eval₂ _).continuousAt.tendsto.comp hm).mul
          ((tendsto_inv_atTop_zero.comp hu).pow i)
  simpa only [eval₂_at_zero, coeff_zero_reverse, coe_eval₂RingHom] using
    tendsto_nhds_unique hc (tendsto_const_nhds.congr' <| by
      filter_upwards [hu.eventually_gt_atTop 0, hroot] with k hpos hzero
      let := invertibleOfNonzero hpos.ne'
      simpa only [invOf_eq_inv] using
        ((eval₂_reverse_eq_zero_iff
          (eval₂RingHom (Int.castRingHom ℝ) (m k)) (u k) P).mpr hzero).symm)

/-- A continuous nondecreasing branch of real roots is bounded above on the nonnegative
half-line exactly when its value at `U` is below `R`. The cutoff `R` exceeds the absolute
values of the roots of the leading coefficient in the parameter. The parameter `U` exceeds
the absolute values of the roots after substituting `R` for the branch value. -/
theorem bounded_root_branch_iff_lt {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0)
    {m : ℝ → ℝ} (hm : MonotoneOn m (Ici 0)) (hc : ContinuousOn m (Ici 0))
    (hroot : ∀ u : ℝ, 0 < u → P.eval₂ (eval₂RingHom (Int.castRingHom ℝ) (m u)) u = 0)
    {R : ℤ} (hR : (P.leadingCoeff.coeffNorm1 : ℝ) + 1 ≤ (R : ℝ))
    {U : ℝ} (hU : ((P.map (evalRingHom R)).coeffNorm1 : ℝ) + 1 ≤ U) :
    (∃ B : ℝ, ∀ u : ℝ, 0 ≤ u → m u ≤ B) ↔ m U < (R : ℝ) := by
  have hpos : 0 < U := lt_of_lt_of_le (by positivity) hU
  constructor
  · rintro ⟨B, hB⟩
    have hf : Monotone (fun u => m (max u 0)) := fun _ _ huv =>
      hm (le_max_right _ 0) (le_max_right _ 0) (max_le_max huv le_rfl)
    have hb : BddAbove (range fun u => m (max u 0)) :=
      ⟨B, forall_mem_range.mpr fun u => hB _ (le_max_right u 0)⟩
    have hL := abs_lt_coeffNorm1_add_one_of_eval₂_eq_zero (leadingCoeff_ne_zero.mpr hP)
      (eval₂_leadingCoeff_eq_zero_of_tendsto_atTop P tendsto_id
        ((tendsto_atTop_ciSup hf hb).congr'
          ((eventually_ge_atTop 0).mono fun u hu => congrArg m (max_eq_left hu)))
        ((eventually_gt_atTop 0).mono hroot))
    exact ((max_eq_left hpos.le ▸ le_ciSup hb U : m U ≤ _)).trans_lt
      ((le_abs_self _).trans_lt (hL.trans_le hR))
  · intro hstart
    have hS : P.map (evalRingHom R) ≠ 0 := fun hz => by
      have habs : |(R : ℝ)| < P.leadingCoeff.coeffNorm1 + 1 := by
        simpa only [eq_intCast] using abs_lt_coeffNorm1_add_one_of_eval₂_eq_zero
          (leadingCoeff_ne_zero.mpr hP) (show P.leadingCoeff.eval₂ (Int.castRingHom ℝ)
            ((Int.castRingHom ℝ) R) = 0 by
            rw [eval₂_at_apply, show P.leadingCoeff.eval R = 0 by
              simpa only [coeff_map, coe_evalRingHom, coeff_natDegree, coeff_zero] using
                congrArg (·.coeff P.natDegree) hz, map_zero])
      linarith [le_abs_self (R : ℝ)]
    refine ⟨R, fun u hu => ?_⟩
    by_cases hle : u ≤ U
    · exact (hm hu hpos.le hle).trans hstart.le
    · by_contra! hgt
      obtain ⟨v, hv, he⟩ := intermediate_value_Icc (le_of_not_ge hle)
        (hc.mono fun _ hx => hpos.le.trans hx.1) ⟨hstart.le, hgt.le⟩
      have hsection : (P.map (evalRingHom R)).eval₂ (Int.castRingHom ℝ) v = 0 := by
        have hzero := hroot v (hpos.trans_le hv.1)
        rw [he] at hzero
        rw [eval₂_map, ← hzero]
        congr 1
        ext <;> simp
      linarith [le_abs_self v, hv.1, abs_lt_coeffNorm1_add_one_of_eval₂_eq_zero hS hsection]

section BranchGrowth

open Asymptotics

variable {ι : Type*} {l : Filter ι}

/-- A divergent branch of roots at parameter `v ^ (D + 1)` eventually exceeds `v`.
The degree in the branch value is bounded by `D` in every parameter coefficient. -/
theorem eventually_lt_of_eval₂_pow_eq_zero (P : Polynomial (Polynomial ℝ)) (hP : P ≠ 0)
    {D : ℕ} (hdegree : ∀ j, (P.coeff j).natDegree ≤ D)
    {v t : ι → ℝ} (hv : Tendsto v l atTop) (ht : Tendsto t l atTop)
    (hroot : ∀ᶠ x in l, P.eval₂ (evalRingHom (t x)) (v x ^ (D + 1)) = 0) :
    ∀ᶠ x in l, v x < t x := by
  by_contra hn
  let l' := l ⊓ 𝓟 {x | t x ≤ v x}
  have : NeBot l' := frequently_iff_neBot.mp ((not_eventually.mp hn).mono fun _ => le_of_not_gt)
  have hv' : Tendsto v l' atTop := hv.mono_left inf_le_left
  have ht' : Tendsto t l' atTop := ht.mono_left inf_le_left
  have htv : t =O[l'] v := IsBigO.of_bound' <| by
    filter_upwards [ht'.eventually_ge_atTop 0,
      mem_inf_of_right (mem_principal_self _)] with x h0 hle
    simpa only [Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)] using hle
  have hS : Tendsto (fun x => ∑ j ∈ Finset.range P.natDegree,
      (P.reverse.coeff (j + 1)).eval (t x) * ((v x ^ (D + 1))⁻¹) ^ (j + 1)) l' (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.range P.natDegree)]
    refine tendsto_finsetSum (Finset.range P.natDegree) fun j _ => ?_
    have hq : (P.reverse.coeff (j + 1)).eval =O[atTop] (fun x : ℝ => x ^ D) := by
      simpa only [eval_pow, eval_X] using (P.reverse.coeff (j + 1)).isBigO_atTop_of_degree_le
        (X ^ D : Polynomial ℝ) (degree_X_pow (R := ℝ) D ▸
          degree_le_of_natDegree_le (P.coeff_reverse (j + 1) ▸ hdegree _))
    simpa only [Function.comp_apply, div_eq_mul_inv, pow_mul, inv_pow] using
      (((hq.comp_tendsto ht').trans (htv.pow D)).trans_isLittleO
        ((isLittleO_pow_pow_atTop_of_lt (show D < (D + 1) * (j + 1) by nlinarith)).comp_tendsto
          hv')).tendsto_div_nhds_zero
  have hlead : Tendsto (fun x => P.leadingCoeff.eval (t x)) l' (𝓝 0) := by
    refine (neg_zero (G := ℝ) ▸ hS.neg).congr' ?_
    filter_upwards [hroot.filter_mono inf_le_left, hv'.eventually_gt_atTop 0] with x hx hvx
    let := invertibleOfNonzero (pow_ne_zero (D + 1) hvx.ne')
    have hr := (eval₂_reverse_eq_zero_iff (evalRingHom (t x)) (v x ^ (D + 1)) P).mpr hx
    rw [invOf_eq_inv, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le P.reverse_natDegree_le),
      Finset.sum_range_succ'] at hr
    simpa only [coeff_zero_reverse, pow_zero, mul_one, coe_evalRingHom] using
      (eq_neg_of_add_eq_zero_right hr).symm
  by_cases hd : 0 < P.leadingCoeff.degree
  · exact not_tendsto_nhds_of_tendsto_atTop ((P.leadingCoeff.abs_tendsto_atTop hd).comp ht') 0
      (by simpa only [abs_zero, Function.comp_def] using hlead.abs)
  · have hC := eq_C_of_degree_le_zero (le_of_not_gt hd)
    rw [hC] at hlead
    have hc : P.leadingCoeff.coeff 0 = 0 :=
      tendsto_nhds_unique tendsto_const_nhds (by simpa only [eval_C] using hlead)
    exact leadingCoeff_ne_zero.mpr hP (hC.trans (by rw [hc, C_0]))

end BranchGrowth

section DegreePieceSeparation

variable {A : Type*} [TopologicalSpace A]

/-- Near any parameter point a fixed-degree family with continuous coefficients has a common
upper bound on its real roots. The space of parameters can itself be a subtype. -/
theorem exists_eventually_eval_ne_zero_of_fixed_degree (P : A → Polynomial ℝ) (d : ℕ)
    (hcoeff : ∀ i, Continuous (fun x => (P x).coeff i))
    (hdegree : ∀ x, (P x).natDegree ≤ d) (hlead : ∀ x, (P x).coeff d ≠ 0) (x₀ : A) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ x in 𝓝 x₀, ∀ v : ℝ, R ≤ v → (P x).eval v ≠ 0 := by
  have hbound : Continuous (fun x => ((P x).cauchyBound : ℝ)) := by
    refine NNReal.continuous_coe.comp ?_
    simp only [cauchyBound, leadingCoeff,
      fun x => le_antisymm (hdegree x) (le_natDegree_of_ne_zero (hlead x))]
    exact ((Continuous.finset_sup_apply fun i _ => (hcoeff i).nnNorm).div
      (hcoeff d).nnNorm fun x => nnNorm_ne_zero_iff.mpr (hlead x)).add continuous_const
  refine ⟨((P x₀).cauchyBound : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hbound.continuousAt.eventually (Iio_mem_nhds (lt_add_one _))] with x hx v hv hz
  have hroot : |v| < (P x).cauchyBound := by
    exact_mod_cast IsRoot.norm_lt_cauchyBound (fun he => hlead x (by rw [he, coeff_zero])) hz
  linarith [le_abs_self v]

/-- A jointly continuous test with zeros confined to a fixed-degree polynomial family has
locally constant eventual sign. The parameter set with eventual positive sign is clopen
when its complement has eventual negative sign. -/
theorem eventualSign_isClopen_of_fixed_degree (P : A → Polynomial ℝ) (d : ℕ)
    (hcoeff : ∀ i, Continuous (fun x => (P x).coeff i))
    (hdegree : ∀ x, (P x).natDegree ≤ d) (hlead : ∀ x, (P x).coeff d ≠ 0)
    (f : A → ℝ → ℝ) (hf : Continuous (fun q : A × ℝ => f q.1 q.2)) (G : A → Prop)
    (hzero : ∀ x v, f x v = 0 → (P x).eval v = 0)
    (hpos : ∀ x, G x → ∀ᶠ v : ℝ in atTop, 0 < f x v)
    (hneg : ∀ x, ¬G x → ∀ᶠ v : ℝ in atTop, f x v < 0) :
    IsClopen {x | G x} := by
  have hsign (x : A) (R : ℝ) (havoid : ∀ v, R ≤ v → f x v ≠ 0) :
      (G x → 0 < f x R) ∧ (¬G x → f x R < 0) :=
    have hs (v : ℝ) (hv : R ≤ v) := isPreconnected_Ici.sign_eq_of_continuousOn
      (hf.comp (continuous_const.prodMk continuous_id)).continuousOn havoid self_mem_Ici hv
    ⟨fun hx => let ⟨v, hv, hfv⟩ := ((eventually_ge_atTop R).and (hpos x hx)).exists
        sign_eq_one_iff.mp ((hs v hv).trans (sign_pos hfv)),
      fun hx => let ⟨v, hv, hfv⟩ := ((eventually_ge_atTop R).and (hneg x hx)).exists
        sign_eq_neg_one_iff.mp ((hs v hv).trans (sign_neg hfv))⟩
  have hmem (x : A) : ∀ᶠ y in 𝓝 x, G y ↔ G x := by
    obtain ⟨R, _, hR⟩ := exists_eventually_eval_ne_zero_of_fixed_degree P d hcoeff hdegree hlead x
    have havoid : ∀ᶠ y in 𝓝 x, ∀ v, R ≤ v → f y v ≠ 0 :=
      hR.mono fun y hy v hv he => hy v hv (hzero y v he)
    have hfx : Continuous (fun y => f y R) := hf.comp (continuous_id.prodMk continuous_const)
    by_cases hx : G x
    · filter_upwards [havoid,
        hfx.continuousAt.eventually
          (Ioi_mem_nhds ((hsign x R havoid.self_of_nhds).1 hx))] with y hy hfy
      exact iff_of_true (by_contra fun hny => hfy.not_gt ((hsign y R hy).2 hny)) hx
    · filter_upwards [havoid,
        hfx.continuousAt.eventually
          (Iio_mem_nhds ((hsign x R havoid.self_of_nhds).2 hx))] with y hy hfy
      exact iff_of_false (fun hpy => hfy.not_gt ((hsign y R hy).1 hpy)) hx
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
      (hmem x).mono fun _ hy => mt hy.mp hx),
    isOpen_iff_mem_nhds.mpr fun x hx => (hmem x).mono fun _ hy => hy.mpr hx⟩

end DegreePieceSeparation

end Polynomial
