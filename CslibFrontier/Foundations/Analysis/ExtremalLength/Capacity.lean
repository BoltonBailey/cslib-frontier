/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Foundations.Analysis.Complex.AreaMultiplicity
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Condenser capacity and the pull-back lemma

A *condenser* in the plane is a pair of plates `E` and `F`. Its capacity is the least Dirichlet
energy `∫ ‖∇v‖ ^ 2` of a test function `v` that is `0` on `E` and `1` on `F`. Here the test
functions are `C¹` functions `ℂ → ℝ` that are `≡ 0` on a neighbourhood of `E`, `≡ 1` on a
neighbourhood of `F` and `≡ 1` outside a large disc, so the point `∞` always belongs to the outer
plate (`Cslib.ForMathlib.Complex.condenserCap`). The plates are arbitrary sets: nothing requires
them to be closed, nonempty or disjoint. If no test function exists, for instance when `E` meets
`F`, the capacity is `∞`.

The main result is the pull-back lemma
(`Cslib.ForMathlib.Complex.condenserCap_le_mul_of_rational`): a rational function `f = p / q` of
degree at most `d ≠ 0`, with no common zero of `p` and `q`, that maps the plates `E'`, `F'` into
`E`, `F ∪ {∞}` (and `∞` into `F ∪ {∞}`) satisfies

  `condenserCap E' F' ≤ d * condenserCap E F`.

If `v` is admissible for `(E, F)`, then `v ∘ f`, extended by `1` at the poles of `f`, is
admissible for `(E', F')`; the chain rule gives `‖∇(v ∘ f)‖ ≤ ‖∇v ∘ f‖ * ‖f'‖`, and the weighted
area inequality with multiplicity
(`Polynomial.lintegral_enorm_deriv_sq_mul_comp_div_le`) bounds its energy by `d` times that of
`v`. Only this one-sided energy estimate is proved: no equality or converse is claimed.

This is the extremal-length core of #10482, milestone 6: a filter of degree `d` meeting a
magnitude specification gives a rational function mapping one two-slit ring into another, and
the pull-back lemma compares their capacities.

## Main definitions

* `Cslib.ForMathlib.Complex.CapAdmissible E F v`: `v` is a test function for the condenser
  `(E, F ∪ {∞})`.
* `Cslib.ForMathlib.Complex.condenserCap E F`: the capacity, the infimum of the Dirichlet energies
  of the test functions.

## Main results

* `Cslib.ForMathlib.Complex.condenserCap_mono`: the capacity grows with the plates.
* `Cslib.ForMathlib.Complex.condenserCap_le_mul_of_rational`: the pull-back lemma.

## Implementation notes

[Dubinin2014] (§1.2, p. 6) defines the capacity of a condenser whose plates are disjoint closed
nonempty subsets of the Riemann sphere, with Lipschitz test functions equal to `0` and `1` on the
plates. He notes (pp. 6–7, and Exercise 1.2(2), p. 12) that test functions that are smooth in
the field, or constant on neighbourhoods of the plates, give the same value. This file uses `C¹`
test functions that are constant on neighbourhoods of the plates, over arbitrary sets; that
equivalence is not used or proved here, and every result in this file is proved for this
definition directly. Enlarging the plates shrinks the class of test functions, so capacity
cannot decrease (cf. [Dubinin2014], Theorem 1.8, p. 7). [Ahlfors2010]
(Definition 4-1, p. 51) defines the extremal length of a curve family; it does not identify the
modulus of the curves joining the plates with this Dirichlet infimum, and that identification is
not needed here.

The pull-back lemma is proved here. It does not appear in this form in either text; compare the
degree-2 squaring map in [Ahlfors2010] (§4-8, p. 63) and the full-preimage identity for rational
maps used in the proof of Dubinin's Theorem 8.5, p. 284.

The behaviour of `f` at `∞` is a filter hypothesis,
`Tendsto f (cocompact ℂ) (𝓝ˢ F ⊔ cocompact ℂ)`: for every neighbourhood `U` of `F` and every
compact `K`, `f z` lies in `U ∪ Kᶜ` once `z` is large. If `F` is not closed, this does not make
the limit points of `f` at `∞` lie in `F`: for `f z = 1 / z` and `F` the punctured unit disc,
`f z → 0 ∉ F`, yet every neighbourhood of `F` contains a punctured neighbourhood of `0` and the
hypothesis holds. The common zeros of `p` and `q` are excluded by
`∀ z, q.eval z = 0 → p.eval z ≠ 0`, which over `ℂ` says that `p` and `q` are coprime.
-/

public section

open MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal

namespace Cslib.ForMathlib.Complex

open _root_.Complex

/-- A test function for the condenser with plates `E` and `F ∪ {∞}`: a `C¹` function that is
`≡ 0` on a neighbourhood of `E`, and `≡ 1` on a neighbourhood of `F` and outside a large disc. -/
structure CapAdmissible (E F : Set ℂ) (v : ℂ → ℝ) : Prop where
  /-- The test function is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 v
  /-- The test function vanishes on a neighbourhood of the inner plate. -/
  zero_near : ∀ᶠ z in 𝓝ˢ E, v z = 0
  /-- The test function is `1` on a neighbourhood of the outer plate and near `∞`. -/
  one_near : ∀ᶠ z in 𝓝ˢ F ⊔ cocompact ℂ, v z = 1

/-- The **capacity of the condenser** with plates `E` and `F ∪ {∞}`: the infimum of the Dirichlet
energies `∫ ‖∇v‖ ^ 2` of its test functions (`Cslib.ForMathlib.Complex.CapAdmissible`). It is `∞`
if there is no test function, for instance if `E` meets `F`. -/
@[expose] noncomputable def condenserCap (E F : Set ℂ) : ℝ≥0∞ :=
  ⨅ (v : ℂ → ℝ) (_ : CapAdmissible E F v), ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2

/-- The capacity is at most the energy of any test function. -/
theorem condenserCap_le_lintegral {E F : Set ℂ} {v : ℂ → ℝ} (hv : CapAdmissible E F v) :
    condenserCap E F ≤ ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 :=
  iInf₂_le v hv

/-- A test function for larger plates is a test function for smaller ones. -/
theorem CapAdmissible.mono {E F E₂ F₂ : Set ℂ} {v : ℂ → ℝ} (hv : CapAdmissible E₂ F₂ v)
    (hE : E ⊆ E₂) (hF : F ⊆ F₂) : CapAdmissible E F v :=
  ⟨hv.contDiff, hv.zero_near.filter_mono (nhdsSet_mono hE),
    hv.one_near.filter_mono (sup_le_sup_right (nhdsSet_mono hF) _)⟩

/-- Capacity is monotone in both plates for test functions constant near the plates
(cf. [Dubinin2014], Theorem 1.8, p. 7). -/
theorem condenserCap_mono {E F E₂ F₂ : Set ℂ} (hE : E ⊆ E₂) (hF : F ⊆ F₂) :
    condenserCap E F ≤ condenserCap E₂ F₂ :=
  le_iInf₂ fun _ hv => condenserCap_le_lintegral (hv.mono hE hF)

/-- A test function vanishes on the inner plate. -/
theorem CapAdmissible.eq_zero {E F : Set ℂ} {v : ℂ → ℝ} (hv : CapAdmissible E F v) {z : ℂ}
    (hz : z ∈ E) : v z = 0 :=
  hv.zero_near.self_of_nhdsSet z hz

/-- A test function is `1` on the outer plate. -/
theorem CapAdmissible.eq_one {E F : Set ℂ} {v : ℂ → ℝ} (hv : CapAdmissible E F v) {z : ℂ}
    (hz : z ∈ F) : v z = 1 :=
  (eventually_sup.mp hv.one_near).1.self_of_nhdsSet z hz

/-- A test function is `1` outside some closed disc. -/
theorem CapAdmissible.exists_eq_one_of_lt_norm {E F : Set ℂ} {v : ℂ → ℝ}
    (hv : CapAdmissible E F v) : ∃ R, ∀ z : ℂ, R < ‖z‖ → v z = 1 := by
  obtain ⟨R, hR⟩ := (Metric.mem_cocompact_iff_closedBall_compl_subset 0).mp
    (eventually_sup.mp hv.one_near).2
  exact ⟨R, fun z hz => hR (by simpa using hz)⟩

section PullBack

variable {p q : ℂ[X]} {v : ℂ → ℝ}

/-- The pull-back of a test function `v` by the rational function `p / q`: `v (p z / q z)` off the
poles, and `1` at the poles. -/
private noncomputable def pullBack (p q : ℂ[X]) (v : ℂ → ℝ) : ℂ → ℝ := fun z =>
  if q.eval z = 0 then 1 else v (p.eval z / q.eval z)

/-- Off the poles, the pull-back is locally `v ∘ (p / q)`. -/
private theorem pullBack_eventuallyEq_of_ne_zero {z : ℂ} (hz : q.eval z ≠ 0) :
    pullBack p q v =ᶠ[𝓝 z] fun w => v (p.eval w / q.eval w) := by
  filter_upwards [q.continuous.continuousAt.eventually_ne hz] with w hw
  simp [pullBack, hw]

/-- Off the poles, an eventual property of `v` near `p z / q z` holds for the pull-back near `z`. -/
private theorem pullBack_eventually_of_ne_zero {P : ℝ → Prop} {z : ℂ} (hz : q.eval z ≠ 0)
    (h : ∀ᶠ w in 𝓝 (p.eval z / q.eval z), P (v w)) : ∀ᶠ w in 𝓝 z, P (pullBack p q v w) := by
  have hcont : ContinuousAt (fun w => p.eval w / q.eval w) z :=
    (p.continuous.continuousAt.div q.continuous.continuousAt hz)
  filter_upwards [pullBack_eventuallyEq_of_ne_zero (v := v) hz, hcont.eventually h] with w hw hw'
  rwa [hw]

/-- Near a pole of `p / q` that is not a zero of `p`, the pull-back of a test function that is
`1` outside a disc is constant. -/
private theorem pullBack_eventuallyEq_one {R : ℝ} (hv : ∀ w : ℂ, R < ‖w‖ → v w = 1) {z : ℂ}
    (hq : q.eval z = 0) (hp : p.eval z ≠ 0) : pullBack p q v =ᶠ[𝓝 z] fun _ => 1 := by
  set c := ‖p.eval z‖
  have hc : 0 < c := norm_pos_iff.mpr hp
  have hR' : 0 < |R| + 1 := by positivity
  have h1 : ∀ᶠ w in 𝓝 z, c / 2 < ‖p.eval w‖ :=
    continuousAt_const.eventually_lt (p.continuous.norm.continuousAt (x := z)) (by linarith)
  have h2 : ∀ᶠ w in 𝓝 z, ‖q.eval w‖ < c / 2 / (|R| + 1) := by
    refine (q.continuous.norm.continuousAt (x := z)).eventually_lt continuousAt_const ?_
    rw [hq, norm_zero]
    positivity
  filter_upwards [h1, h2] with w hw1 hw2
  unfold pullBack
  split_ifs with hw
  · rfl
  refine hv _ ?_
  have hqw : 0 < ‖q.eval w‖ := norm_pos_iff.mpr hw
  rw [norm_div, lt_div_iff₀ hqw]
  calc R * ‖q.eval w‖ ≤ |R| * ‖q.eval w‖ := by gcongr; exact le_abs_self R
    _ < (|R| + 1) * ‖q.eval w‖ := by gcongr; linarith
    _ < (|R| + 1) * (c / 2 / (|R| + 1)) := by gcongr
    _ = c / 2 := by field_simp
    _ < ‖p.eval w‖ := hw1

/-- The rational function `p / q` is smooth, as a map of the real plane, off the poles. -/
private theorem contDiffAt_eval_div {z : ℂ} (hz : q.eval z ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun w => p.eval w / q.eval w) z := by
  have hc (r : ℂ[X]) : ContDiff ℂ n fun w => r.eval w := by
    simpa using r.contDiff_aeval (𝕜 := ℂ) n
  exact ((hc p).contDiffAt.div (hc q).contDiffAt hz).restrict_scalars ℝ

/-- The rational function `p / q` is complex differentiable off the poles. -/
private theorem hasDerivAt_eval_div {z : ℂ} (hz : q.eval z ≠ 0) :
    HasDerivAt (fun w => p.eval w / q.eval w) (deriv (fun w => p.eval w / q.eval w) z) z :=
  (p.differentiable.differentiableAt.div q.differentiable.differentiableAt hz).hasDerivAt

variable (hv : ContDiff ℝ 1 v) {R : ℝ} (hR : ∀ w : ℂ, R < ‖w‖ → v w = 1)
  (hpq : ∀ z, q.eval z = 0 → p.eval z ≠ 0)
include hv hR hpq

/-- The pull-back of a `C¹` test function that is `1` outside a disc is `C¹`, also across the
poles. -/
private theorem contDiff_pullBack : ContDiff ℝ 1 (pullBack p q v) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : q.eval z = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (pullBack_eventuallyEq_one hR hz (hpq z hz))
  · exact (hv.contDiffAt.comp z (contDiffAt_eval_div hz)).congr_of_eventuallyEq
      (pullBack_eventuallyEq_of_ne_zero hz)

/-- **The chain rule bound.** The gradient of the pulled-back test function is at most the
gradient of `v` at `f z` times `‖f' z‖`. -/
private theorem norm_fderiv_pullBack_le (z : ℂ) :
    ‖fderiv ℝ (pullBack p q v) z‖ ≤
      ‖fderiv ℝ v (p.eval z / q.eval z)‖ * ‖deriv (fun w => p.eval w / q.eval w) z‖ := by
  by_cases hz : q.eval z = 0
  · rw [(pullBack_eventuallyEq_one hR hz (hpq z hz)).fderiv_eq, fderiv_const_apply, norm_zero]
    positivity
  rw [(pullBack_eventuallyEq_of_ne_zero hz).fderiv_eq]
  have hf := ((hasDerivAt_eval_div (p := p) hz).hasFDerivAt.restrictScalars ℝ)
  have hcomp : HasFDerivAt (fun w => v (p.eval w / q.eval w)) _ z :=
    ((hv.differentiable one_ne_zero) _).hasFDerivAt.comp z hf
  rw [hcomp.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr
  rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]

end PullBack

/-- **The pull-back lemma for condenser capacity.** Let `f = p / q` be a rational function of
degree at most `d ≠ 0`, with no common zero of `p` and `q`. If `f` maps `E'` into `E` (with no
poles on `E'`), maps `F'` into `F ∪ {∞}`, and `f z` tends to `F ∪ {∞}` as `z` tends to `∞` (in the
filter sense of the module docstring), then `condenserCap E' F' ≤ d * condenserCap E F`.

Proved here; cf. [Ahlfors2010], §4-8, p. 63, for the squaring map, and the proof of
[Dubinin2014], Theorem 8.5, p. 284. -/
theorem condenserCap_le_mul_of_rational {E F E' F' : Set ℂ} {p q : ℂ[X]} {d : ℕ} (hd : d ≠ 0)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hpq : ∀ z, q.eval z = 0 → p.eval z ≠ 0)
    (hE : ∀ z ∈ E', q.eval z ≠ 0 ∧ p.eval z / q.eval z ∈ E)
    (hF : ∀ z ∈ F', q.eval z = 0 ∨ p.eval z / q.eval z ∈ F)
    (hinf : Tendsto (fun z => p.eval z / q.eval z) (cocompact ℂ) (𝓝ˢ F ⊔ cocompact ℂ)) :
    condenserCap E' F' ≤ d * condenserCap E F := by
  have key : ∀ v, CapAdmissible E F v →
      condenserCap E' F' ≤ d * ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 := by
    intro v hv
    obtain ⟨R, hR⟩ := hv.exists_eq_one_of_lt_norm
    have hadm : CapAdmissible E' F' (pullBack p q v) := by
      refine ⟨contDiff_pullBack hv.contDiff hR hpq, ?_, ?_⟩
      · rw [eventually_nhdsSet_iff_forall]
        intro z hz
        obtain ⟨hqz, hfz⟩ := hE z hz
        exact pullBack_eventually_of_ne_zero (P := (· = 0)) hqz
          (hv.zero_near.filter_mono (nhds_le_nhdsSet hfz))
      · rw [eventually_sup, eventually_nhdsSet_iff_forall]
        refine ⟨fun z hz => ?_, ?_⟩
        · by_cases hqz : q.eval z = 0
          · exact pullBack_eventuallyEq_one hR hqz (hpq z hqz)
          · exact pullBack_eventually_of_ne_zero (P := (· = 1)) hqz
              ((eventually_sup.mp hv.one_near).1.filter_mono
                (nhds_le_nhdsSet ((hF z hz).resolve_left hqz)))
        · -- near `∞`, `f` lands where `v = 1`, and the pull-back is `1` at the poles
          filter_upwards [hinf.eventually hv.one_near] with z hz
          unfold pullBack
          split_ifs
          exacts [rfl, hz]
    refine (condenserCap_le_lintegral hadm).trans ?_
    refine le_trans ?_ (lintegral_enorm_deriv_sq_mul_comp_div_le hp hq _)
    refine lintegral_mono fun z => ?_
    rw [← mul_pow]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      mul_comm]
    exact ENNReal.ofReal_le_ofReal (norm_fderiv_pullBack_le hv.contDiff hR hpq z)
  calc condenserCap E' F'
      ≤ ⨅ (v : ℂ → ℝ) (_ : CapAdmissible E F v), (d : ℝ≥0∞) * ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 :=
        le_iInf₂ key
    _ = d * condenserCap E F := by
        simp only [condenserCap,
          ENNReal.mul_iInf_of_ne (by exact_mod_cast hd) (ENNReal.natCast_ne_top d)]

end Cslib.ForMathlib.Complex
