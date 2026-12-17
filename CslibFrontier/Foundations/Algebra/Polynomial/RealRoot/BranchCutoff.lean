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
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.MonotoneConvergence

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
open scoped Topology

private theorem continuous_eval₂_eval₂RingHom (P : Polynomial (Polynomial ℤ)) :
    Continuous (fun z : ℝ × ℝ =>
      P.eval₂ (eval₂RingHom (Int.castRingHom ℝ) z.1) z.2) := by
  simp only [eval₂_eq_sum, Polynomial.sum]
  apply continuous_finsetSum
  intro i _
  exact ((P.coeff i).continuous_eval₂ (Int.castRingHom ℝ)).comp continuous_fst |>.mul
    (continuous_snd.pow i)

/-- Along a nontrivial filter, a convergent family of roots limits to a root of the
leading parameter coefficient when the parameter tends to positive infinity. -/
theorem eval₂_leadingCoeff_eq_zero_of_tendsto_atTop {ι : Type*} {l : Filter ι} [NeBot l]
    (P : Polynomial (Polynomial ℤ)) {u m : ι → ℝ} {L : ℝ}
    (hu : Tendsto u l atTop) (hm : Tendsto m l (𝓝 L))
    (hroot : ∀ᶠ k in l, P.eval₂ (eval₂RingHom (Int.castRingHom ℝ) (m k)) (u k) = 0) :
    P.leadingCoeff.eval₂ (Int.castRingHom ℝ) L = 0 := by
  have ht : Tendsto (fun k => (m k, (u k)⁻¹)) l (𝓝 (L, 0)) :=
    hm.prodMk_nhds (tendsto_inv_atTop_zero.comp hu)
  have hc := (continuous_eval₂_eval₂RingHom P.reverse).continuousAt.tendsto.comp ht
  have hz : ∀ᶠ k in l,
      P.reverse.eval₂ (eval₂RingHom (Int.castRingHom ℝ) (m k)) (u k)⁻¹ = 0 := by
    filter_upwards [hu.eventually_gt_atTop (0 : ℝ), hroot] with k hpos hzero
    let := invertibleOfNonzero hpos.ne'
    simpa only [invOf_eq_inv] using
      (eval₂_reverse_eq_zero_iff (eval₂RingHom (Int.castRingHom ℝ) (m k)) (u k) P).mpr hzero
  have he := tendsto_nhds_unique hc (tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm))
  simpa only [eval₂_at_zero, coeff_zero_reverse, coe_eval₂RingHom] using he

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
    let f (u : ℝ) := m (max u 0)
    have hf : Monotone f := fun u v huv =>
      hm (le_max_right u 0) (le_max_right v 0) (max_le_max huv le_rfl)
    have hb : BddAbove (range f) := ⟨B, by
      rintro _ ⟨u, rfl⟩
      exact hB _ (le_max_right u 0)⟩
    let L := ⨆ u, f u
    have hlim : Tendsto m atTop (𝓝 L) := by
      apply (tendsto_atTop_ciSup hf hb).congr'
      exact (eventually_ge_atTop (0 : ℝ)).mono fun u hu => congrArg m (max_eq_left hu)
    have hz := eval₂_leadingCoeff_eq_zero_of_tendsto_atTop P tendsto_id hlim
      ((eventually_gt_atTop (0 : ℝ)).mono hroot)
    have hL := abs_lt_coeffNorm1_add_one_of_eval₂_eq_zero (leadingCoeff_ne_zero.mpr hP) hz
    have hle : m U ≤ L := by
      simpa only [f, max_eq_left hpos.le] using le_ciSup hb U
    exact hle.trans_lt ((le_abs_self L).trans_lt (hL.trans_le hR))
  · intro hstart
    let S := P.map (evalRingHom R)
    have hS : S ≠ 0 := by
      intro hz
      have hcoeff : P.leadingCoeff.eval R = 0 := by
        simpa only [S, coeff_map, coe_evalRingHom, coeff_natDegree, coeff_zero] using
          congrArg (fun p : Polynomial ℤ => p.coeff P.natDegree) hz
      have hr : P.leadingCoeff.eval₂ (Int.castRingHom ℝ) (R : ℝ) = 0 := by
        change P.leadingCoeff.eval₂ (Int.castRingHom ℝ) ((Int.castRingHom ℝ) R) = 0
        rw [eval₂_at_apply, hcoeff, map_zero]
      have habs := abs_lt_coeffNorm1_add_one_of_eval₂_eq_zero (leadingCoeff_ne_zero.mpr hP) hr
      exact (not_lt_of_ge hR) ((le_abs_self (R : ℝ)).trans_lt habs)
    refine ⟨(R : ℝ), fun u hu => ?_⟩
    by_cases hle : u ≤ U
    · exact (hm hu hpos.le hle).trans hstart.le
    · have hUu := (lt_of_not_ge hle).le
      by_contra! hgt
      obtain ⟨v, hv, he⟩ := intermediate_value_Icc hUu
        (hc.mono fun x hx => hpos.le.trans hx.1) ⟨hstart.le, hgt.le⟩
      have hzero := hroot v (hpos.trans_le hv.1)
      rw [he] at hzero
      have hsection : S.eval₂ (Int.castRingHom ℝ) v = 0 := by
        rw [show S = P.map (evalRingHom R) from rfl, eval₂_map, ← hzero]
        congr 1
        ext <;> simp
      have habs := abs_lt_coeffNorm1_add_one_of_eval₂_eq_zero hS hsection
      exact (not_lt_of_ge (hU.trans hv.1)) ((le_abs_self v).trans_lt habs)

section BranchGrowth

open Asymptotics

variable {ι : Type*} {l : Filter ι}

private theorem eval_div_pow_tendsto_zero (q : Polynomial ℝ) {D k : ℕ}
    (hD : q.natDegree ≤ D) (hk : D < k) {v t : ι → ℝ}
    (hv : Tendsto v l atTop) (ht : Tendsto t l atTop)
    (hbound : ∀ᶠ x in l, 0 ≤ t x ∧ t x ≤ v x) :
    Tendsto (fun x => q.eval (t x) / v x ^ k) l (𝓝 0) := by
  have htv : t =O[l] v := IsBigO.of_bound' (hbound.mono fun x hx => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1, abs_of_nonneg (hx.1.trans hx.2)] using hx.2)
  have hq : q.eval =O[atTop] (fun x : ℝ => x ^ D) := by
    have hd : q.degree ≤ (X ^ D : Polynomial ℝ).degree := by
      rw [degree_X_pow]
      exact degree_le_of_natDegree_le hD
    simpa only [eval_pow, eval_X] using q.isBigO_atTop_of_degree_le _ hd
  have hqv : (fun x => q.eval (t x)) =O[l] (fun x => v x ^ D) :=
    (hq.comp_tendsto ht).trans (htv.pow D)
  have hsmall := (isLittleO_pow_pow_atTop_of_lt hk).comp_tendsto hv
  exact (hqv.trans_isLittleO hsmall).tendsto_div_nhds_zero

private theorem not_tendsto_eval_zero [NeBot l] (q : Polynomial ℝ) (hq : q ≠ 0)
    {t : ι → ℝ} (ht : Tendsto t l atTop) :
    ¬Tendsto (fun x => q.eval (t x)) l (𝓝 0) := by
  intro hz
  by_cases hd : 0 < q.degree
  · exact not_tendsto_nhds_of_tendsto_atTop ((q.abs_tendsto_atTop hd).comp ht) 0
      (by simpa only [abs_zero, Function.comp_def] using hz.abs)
  · have hC : q = C (q.coeff 0) := eq_C_of_degree_le_zero (le_of_not_gt hd)
    rw [hC] at hz
    have hc : q.coeff 0 = 0 := tendsto_nhds_unique tendsto_const_nhds
      (by simpa only [eval_C] using hz)
    exact hq (hC.trans (by rw [hc, C_0]))

/-- A divergent branch of roots at parameter `v ^ (D + 1)` eventually exceeds `v`.
The degree in the branch value is bounded by `D` in every parameter coefficient. -/
theorem eventually_lt_of_eval₂_pow_eq_zero (P : Polynomial (Polynomial ℝ)) (hP : P ≠ 0)
    {D : ℕ} (hdegree : ∀ j, (P.coeff j).natDegree ≤ D)
    {v t : ι → ℝ} (hv : Tendsto v l atTop) (ht : Tendsto t l atTop)
    (hroot : ∀ᶠ x in l, P.eval₂ (evalRingHom (t x)) (v x ^ (D + 1)) = 0) :
    ∀ᶠ x in l, v x < t x := by
  by_contra hn
  have hfreq : ∃ᶠ x in l, t x ≤ v x :=
    (not_eventually.mp hn).mono fun _ hx => le_of_not_gt hx
  let l' := l ⊓ 𝓟 {x | t x ≤ v x}
  let : NeBot l' := frequently_iff_neBot.mp hfreq
  have hv' : Tendsto v l' atTop := hv.mono_left inf_le_left
  have ht' : Tendsto t l' atTop := ht.mono_left inf_le_left
  have hsmall : ∀ᶠ x in l', t x ≤ v x :=
    (eventually_principal.mpr fun _ hx => hx).filter_mono inf_le_right
  have hbound : ∀ᶠ x in l', 0 ≤ t x ∧ t x ≤ v x :=
    (ht'.eventually_ge_atTop 0).and hsmall
  let term (j : ℕ) (x : ι) := (P.reverse.coeff (j + 1)).eval (t x) *
    ((v x ^ (D + 1))⁻¹) ^ (j + 1)
  have hterm (j : ℕ) : Tendsto (term j) l' (𝓝 (0 : ℝ)) := by
    have hd : (P.reverse.coeff (j + 1)).natDegree ≤ D := by
      rw [coeff_reverse]
      exact hdegree _
    have hk : D < (D + 1) * (j + 1) := by
      calc
        D < D + 1 := Nat.lt_succ_self _
        _ = (D + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (D + 1) * (j + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
    simpa only [term, div_eq_mul_inv, pow_mul, inv_pow] using
      eval_div_pow_tendsto_zero _ hd hk hv' ht' hbound
  let S (x : ι) := ∑ j ∈ Finset.range P.natDegree, term j x
  have hS : Tendsto S l' (𝓝 (0 : ℝ)) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range P.natDegree) (fun j _ => hterm j)
  have hform (x : ι) : P.reverse.eval₂ (evalRingHom (t x)) ((v x ^ (D + 1))⁻¹) =
      S x + P.leadingCoeff.eval (t x) := by
    rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le P.reverse_natDegree_le) _,
      Finset.sum_range_succ']
    simp only [coeff_zero_reverse, pow_zero, mul_one, coe_evalRingHom]
    rfl
  have hlead : Tendsto (fun x => P.leadingCoeff.eval (t x)) l' (𝓝 (0 : ℝ)) := by
    have hneg : Tendsto (fun x => -S x) l' (𝓝 (0 : ℝ)) :=
      by simpa only [neg_zero] using hS.neg
    apply hneg.congr'
    filter_upwards [hroot.filter_mono (show l' ≤ l from inf_le_left),
      hv'.eventually_gt_atTop (0 : ℝ)] with x hx hvx
    let := invertibleOfNonzero (pow_ne_zero (D + 1) hvx.ne')
    have hr : P.reverse.eval₂ (evalRingHom (t x)) ((v x ^ (D + 1))⁻¹) = 0 := by
      simpa only [invOf_eq_inv] using
        (eval₂_reverse_eq_zero_iff (evalRingHom (t x)) (v x ^ (D + 1)) P).mpr hx
    rw [hform] at hr
    exact (eq_neg_of_add_eq_zero_right hr).symm
  exact not_tendsto_eval_zero _ (leadingCoeff_ne_zero.mpr hP) ht' hlead

end BranchGrowth

section DegreePieceSeparation

variable {A : Type*} [TopologicalSpace A]

/-- Near any parameter point a fixed-degree family with continuous coefficients has a common
upper bound on its real roots. The space of parameters can itself be a subtype. -/
theorem exists_eventually_eval_ne_zero_of_fixed_degree (P : A → Polynomial ℝ) (d : ℕ)
    (hcoeff : ∀ i, Continuous (fun x => (P x).coeff i))
    (hdegree : ∀ x, (P x).natDegree ≤ d) (hlead : ∀ x, (P x).coeff d ≠ 0) (x₀ : A) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ x in 𝓝 x₀, ∀ v : ℝ, R ≤ v → (P x).eval v ≠ 0 := by
  have hd (x : A) : (P x).natDegree = d :=
    le_antisymm (hdegree x) (le_natDegree_of_ne_zero (hlead x))
  have hsup : Continuous (fun x => (Finset.range d).sup (fun i => ‖(P x).coeff i‖₊)) :=
    Continuous.finset_sup_apply fun i _ => (hcoeff i).nnNorm
  have hbound : Continuous (fun x => (P x).cauchyBound) := by
    simp only [cauchyBound, leadingCoeff, hd]
    exact (hsup.div (hcoeff d).nnNorm (fun x => nnNorm_ne_zero_iff.mpr (hlead x))).add
      continuous_const
  have hreal : Continuous (fun x => ((P x).cauchyBound : ℝ)) :=
    NNReal.continuous_coe.comp hbound
  let R := ((P x₀).cauchyBound : ℝ) + 1
  refine ⟨R, by dsimp only [R]; positivity, ?_⟩
  have hnear : ∀ᶠ x in 𝓝 x₀, ((P x).cauchyBound : ℝ) < R :=
    hreal.continuousAt.eventually (Iio_mem_nhds (lt_add_one _))
  filter_upwards [hnear] with x hx
  intro v hv hz
  have hne : P x ≠ 0 := by
    intro he
    exact hlead x (by rw [he, coeff_zero])
  have hroot := Polynomial.IsRoot.norm_lt_cauchyBound hne hz
  have habs : |v| < ((P x).cauchyBound : ℝ) := by exact_mod_cast hroot
  exact hv.not_gt ((le_abs_self v).trans_lt (habs.trans hx))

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
  have hclass (x : A) (R : ℝ) (havoid : ∀ v : ℝ, R ≤ v → f x v ≠ 0) :
      G x ↔ 0 < f x R := by
    have hc : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
    have hsign (v : ℝ) (hv : R ≤ v) : SignType.sign (f x R) = SignType.sign (f x v) :=
      isPreconnected_Ici.sign_eq_of_continuousOn hc.continuousOn havoid self_mem_Ici hv
    constructor
    · intro hx
      obtain ⟨v, hv, hfv⟩ := ((eventually_ge_atTop R).and (hpos x hx)).exists
      exact sign_eq_one_iff.mp ((hsign v hv).trans (sign_pos hfv))
    · intro hp
      by_contra hx
      obtain ⟨v, hv, hfv⟩ := ((eventually_ge_atTop R).and (hneg x hx)).exists
      exact (sign_eq_neg_one_iff.mp ((hsign v hv).trans (sign_neg hfv))).not_gt hp
  have hlocal (x : A) : ∀ᶠ y in 𝓝 x, G y ↔ G x := by
    obtain ⟨R, _, hR⟩ := exists_eventually_eval_ne_zero_of_fixed_degree P d hcoeff hdegree hlead x
    have havoid : ∀ᶠ y in 𝓝 x, ∀ v : ℝ, R ≤ v → f y v ≠ 0 :=
      hR.mono fun y hy v hv he => hy v hv (hzero y v he)
    have hxavoid : ∀ v : ℝ, R ≤ v → f x v ≠ 0 := havoid.self_of_nhds
    have hfx : Continuous (fun y => f y R) := hf.comp (continuous_id.prodMk continuous_const)
    by_cases hx : G x
    · have hp := (hclass x R hxavoid).mp hx
      have hnear : ∀ᶠ y in 𝓝 x, 0 < f y R := hfx.continuousAt.eventually (Ioi_mem_nhds hp)
      filter_upwards [havoid, hnear] with y hy hfy
      exact iff_of_true ((hclass y R hy).mpr hfy) hx
    · have hn : f x R < 0 := lt_of_le_of_ne
        (le_of_not_gt (hx ∘ (hclass x R hxavoid).mpr)) (hxavoid R le_rfl)
      have hnear : ∀ᶠ y in 𝓝 x, f y R < 0 := hfx.continuousAt.eventually (Iio_mem_nhds hn)
      filter_upwards [havoid, hnear] with y hy hfy
      exact iff_of_false (fun h => hfy.not_gt ((hclass y R hy).mp h)) hx
  have hopen : IsOpen {x | G x} :=
    isOpen_iff_mem_nhds.mpr fun x hx => (hlocal x).mono fun _ hy => hy.mpr hx
  have hcompl : IsOpen {x | ¬G x} :=
    isOpen_iff_mem_nhds.mpr fun x hx => (hlocal x).mono fun _ hy h => hx (hy.mp h)
  exact ⟨by simpa only [Set.compl_ofPred, not_not] using hcompl.isClosed_compl, hopen⟩

end DegreePieceSeparation

end Polynomial
