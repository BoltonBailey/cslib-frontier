/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.ModulusSwitch.Core
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import CslibFrontier.Probability.IID

import CslibFrontier.Foundations.MeasureTheory.Group.UnitAddCircle
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Mixture
import CslibFrontier.Foundations.Probability.Gaussian.Projection
import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-!
# Exact distributional modulus-dimension switching for LWE samples

This module builds on `CslibFrontier.Crypto.Computational.LWE.ModulusSwitch.Core` to provide exact
(`noncomputable`) distributional intermediate steps toward #16720, after Lemma 3.5 and Corollary 3.2
of Brakerski, Langlois, Peikert, Regev, and Stehlé (STOC 2013, Section 3), adapted natively to
`cslib-frontier`'s continuous torus LWE (`torusLWEMeasure`), rounded discrete LWE
(`discreteLWESample`, `roundedGaussian`), full-L¹ total variation (`tvDist`), and half-L¹
statistical distance (`CloseTo`), following `anthropics/formal-math` (module
`QL.Cited.BLPRS13.Switch`, commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`).

Given an integer matrix `G : Matrix (Fin n') (Fin n) ℤ`, moduli `q, q'`, discrete-Gaussian width
`r > 0`, and secret-norm bound `B`, the single-sample switching kernel `switchMeasure G q' r B hr`
maps a continuous sample `(a, b) : (Fin n → ZMod q) × UnitAddCircle` to `(a', b + e')` by drawing
`a' ~ switchCoeffPMF G q' r hr a` and `e' ~ torusGaussian (r * B)` independently:

1. Under `smoothingParameter (switchLattice G q') ε ≤ r` and
   `smoothingParameter (gridLattice n q) ε ≤ r`, uniform continuous samples `unifTorusMeasure n q`
   switch within full-L¹ total variation `8 * ε` of `unifTorusMeasure n' q'`
   (`tvDist_bind_switchMeasure_unif_le`).
2. For a fixed integer secret `s` with `‖toVecℤ s‖ ≤ B`, under
   `smoothingParameter (switchLattice G q') ε ≤ r` and
   `√2 * smoothingParameter (gridLattice n q) ε ≤ r`, continuous LWE samples
   `torusLWEMeasure q (s mod q) α` switch within full-L¹ total variation `12 * ε` of
   `torusLWEMeasure q' (G *ᵥ s mod q') β` where `β = √(α² + r² (‖toVecℤ s‖² + B²))`
   (`tvDist_bind_switchMeasure_lwe_le`).
3. Rounding the second coordinate modulo `q'` (`switchRoundedPMF`) contracts these bounds to
   half-L¹ `CloseTo` bounds `4 * ε` and `6 * ε`, tensorizing over `m` independent samples via
   `PMF.iid` to `4 * m * ε` and `6 * m * ε`.
4. Setting `G = 1` with `q' ≤ q` specializes these fixed-secret distributional bounds to pure
   modulus switching (an exact distributional step toward #16720 after BLPRS '13 Corollary 3.2)
   under a single abstract `smoothingParameter` condition on `gridLattice n q'`.

The results in this module are `noncomputable` exact-distribution bounds for a fixed integer secret
`s` under abstract `smoothingParameter` premises. They do not formalize a discrete-Gaussian
sampling algorithm or sampler efficiency, a Gram-Schmidt width bound, an LWE game reduction over a
`(B, δ)`-bounded secret distribution `D`, the explicit `(4 / π) ln(2n(1 + 1 / ε)) (B / q')²` noise
bound of BLPRS '13 Corollary 3.2, or an end-to-end worst-case lattice reduction; those remaining
components are tracked in #16720.

## Main definitions

* `Cslib.Crypto.LWE.ModulusSwitch.unifTorusMeasure`: uniform continuous sample distribution on
  `(Fin n → ZMod q) × UnitAddCircle`.
* `Cslib.Crypto.LWE.ModulusSwitch.switchMeasure`: exact distributional continuous switching kernel
  (after BLPRS '13 Lemma 3.5).
* `Cslib.Crypto.LWE.ModulusSwitch.switchRoundedPMF`: discrete `PMF` obtained by pushing a
  continuous sample distribution through `switchMeasure` and rounding via `roundUnitAddCircle q'`.

## Main results

* `Cslib.Crypto.LWE.ModulusSwitch.tvDist_bind_switchMeasure_unif_le` and
  `tvDist_bind_switchMeasure_lwe_le`: exact distributional steps toward #16720 (after BLPRS '13
  Lemma 3.5) giving continuous full-L¹ total-variation bounds (`8 * ε` on uniform, `12 * ε` on
  fixed-secret LWE under `‖toVecℤ s‖ ≤ B` and abstract `smoothingParameter` premises).
* `Cslib.Crypto.LWE.ModulusSwitch.closeTo_switchRoundedPMF_unif`, `closeTo_switchRoundedPMF_lwe`,
  `closeTo_iid_switchRoundedPMF_unif`, and `closeTo_iid_switchRoundedPMF_lwe`: single-sample and
  `m`-sample `PMF.iid` half-L¹ closeness after rounding to `ZMod q'`.
* `Cslib.Crypto.LWE.ModulusSwitch.tvDist_bind_switchMeasure_one_unif_le`,
  `tvDist_bind_switchMeasure_one_lwe_le`, and `closeTo_iid_switchRoundedPMF_one_lwe`: exact
  distributional pure modulus-switching steps toward #16720 (`G = 1`, `q' ≤ q`, after BLPRS '13
  Corollary 3.2) for a fixed secret under abstract `smoothingParameter` premises.

## References

* Z. Brakerski, A. Langlois, C. Peikert, O. Regev, and D. Stehlé, *Classical hardness of
  learning with errors*, STOC 2013, Section 3 (Lemma 3.5 and Corollary 3.2).
* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009], Corollary 3.10 and §4.
* `anthropics/formal-math`, `QL.Cited.BLPRS13.Switch`, commit
  `6bb031d7ecd6f25331359cd20e5d4333f389da9b`.
-/

public section

namespace Cslib.Crypto.LWE.ModulusSwitch

open MeasureTheory ProbabilityTheory ZLattice Cslib.Crypto.SIS.MR07 Cslib.Probability
open scoped _root_.Matrix BigOperators ENNReal NNReal RealInnerProductSpace Cslib.Probability.PMF

/-! ### Continuous switching kernel and distributional bounds -/

section ContinuousSwitch

variable {n n' q q' : ℕ} [NeZero q] [NeZero q']

local instance countable_gridLattice (n q : ℕ) : Countable (gridLattice n q) :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

/-- Uniform continuous sample distribution on `(Fin n → ZMod q) × UnitAddCircle`. -/
@[expose] noncomputable def unifTorusMeasure (n q : ℕ) [NeZero q] :
    Measure ((Fin n → ZMod q) × UnitAddCircle) :=
  (PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod (volume : Measure UnitAddCircle)

instance isProbabilityMeasure_unifTorusMeasure :
    IsProbabilityMeasure (unifTorusMeasure n q) := by
  have _ := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  unfold unifTorusMeasure
  infer_instance

/-- Exact distributional single-sample continuous switching kernel (an idealized step toward #16720
after BLPRS '13 Lemma 3.5, without a sampling algorithm): given `(a, b)`, sample
`a' ~ switchCoeffPMF G q' r hr a` and `e' ~ torusGaussian (r * B)` independently and return
`(a', b + e')`. -/
@[expose] noncomputable def switchMeasure (G : Matrix (Fin n') (Fin n) ℤ) (q' : ℕ) [NeZero q']
    (r B : ℝ) (hr : 0 < r) (x : (Fin n → ZMod q) × UnitAddCircle) :
    Measure ((Fin n' → ZMod q') × UnitAddCircle) :=
  ((switchCoeffPMF G q' r hr x.1).toMeasure.prod (torusGaussian (r * B))).map
    fun p => (p.1, x.2 + p.2)

/-- The continuous switching kernel `switchMeasure` is measurable in its input `(a, b)`. -/
theorem measurable_switchMeasure (G : Matrix (Fin n') (Fin n) ℤ) (q' : ℕ) [NeZero q']
    (r B : ℝ) (hr : 0 < r) :
    Measurable (switchMeasure (q := q) G q' r B hr) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have heq : (fun x : (Fin n → ZMod q) × UnitAddCircle => switchMeasure G q' r B hr x s) =
      fun x => ∑ a' : Fin n' → ZMod q',
        switchCoeffPMF G q' r hr x.1 a' *
          (torusGaussian (r * B)) {e' | (a', x.2 + e') ∈ s} := by
    funext ⟨a, b⟩
    have hmb : Measurable fun p : (Fin n' → ZMod q') × UnitAddCircle => (p.1, b + p.2) :=
      measurable_fst.prodMk ((measurable_const_add b).comp measurable_snd)
    rw [switchMeasure, Measure.map_apply hmb hs, Measure.prod_apply (hmb hs),
      PMF.lintegral_toMeasure _ (measurable_measure_prodMk_left (hmb hs)),
      tsum_fintype]
    rfl
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun a' _ => Measurable.mul
    ((measurable_of_countable fun a => switchCoeffPMF G q' r hr a a').comp measurable_fst) ?_
  have hs' : MeasurableSet {p : UnitAddCircle × UnitAddCircle | (a', p.1 + p.2) ∈ s} :=
    (measurable_const.prodMk measurable_add) hs
  exact (measurable_measure_prodMk_left hs').comp measurable_snd

instance isProbabilityMeasure_switchMeasure (G : Matrix (Fin n') (Fin n) ℤ) (q' : ℕ) [NeZero q']
    (r B : ℝ) (hr : 0 < r) (x : (Fin n → ZMod q) × UnitAddCircle) :
    IsProbabilityMeasure (switchMeasure G q' r B hr x) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk ((measurable_const_add x.2).comp measurable_snd)).aemeasurable).mpr
    inferInstance

instance isProbabilityMeasure_bind_switchMeasure (G : Matrix (Fin n') (Fin n) ℤ) (q' : ℕ)
    [NeZero q'] (r B : ℝ) (hr : 0 < r) (μ : Measure ((Fin n → ZMod q) × UnitAddCircle))
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.bind (switchMeasure G q' r B hr)) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (measurable_switchMeasure G q' r B hr).aemeasurable]
  simp

/-- Finite mixture with identical probability components contracts total variation to the
weight PMF's total variation. -/
private theorem tvDist_finsetSum_smul_same_le {ι X : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] [MeasurableSpace X]
    (p₁ p₂ : PMF ι) (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)] :
    tvDist (∑ i : ι, (p₁ i).toNNReal • ν i) (∑ i : ι, (p₂ i).toNNReal • ν i) ≤
      tvDist p₁.toMeasure p₂.toMeasure := by
  calc tvDist _ _
      ≤ ∑ i : ι, (((p₁ i).toNNReal : ℝ) * tvDist (ν i) (ν i) +
          |((p₁ i).toNNReal : ℝ) - ((p₂ i).toNNReal : ℝ)| * (ν i).real Set.univ) :=
        tvDist_finsetSum_smul_le Finset.univ _ _ _ _
    _ = 2 * dist p₁ p₂ := by
        simp only [tvDist_self, mul_zero, zero_add, Measure.real, measure_univ,
          ENNReal.toReal_one, mul_one, Cslib.Probability.PMF.dist_eq]
        change ∑ i : ι, |(p₁ i).toReal - (p₂ i).toReal| = _
        ring
    _ = tvDist p₁.toMeasure p₂.toMeasure := by
        rw [Cslib.Probability.PMF.dist_eq_tvDist_toMeasure_div_two]
        ring

/-- Rewrite pushing an `(a, shift a + φ)` mixture through `switchMeasure` as a finite sum over
`(a, a')` weighted by the marginal of `switchJointPMF`. -/
private theorem bind_switchMeasure_eq_sum (G : Matrix (Fin n') (Fin n) ℤ) (r B : ℝ) (hr : 0 < r)
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ]
    (shift : (Fin n → ZMod q) → UnitAddCircle) :
    (((PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod φ).map
      fun p => (p.1, shift p.1 + p.2)).bind (switchMeasure G q' r B hr) =
    ∑ p : (Fin n → ZMod q) × (Fin n' → ZMod q'),
      (((switchJointPMF q G q' r hr).map fun t => (t.1, t.2.2)) p).toNNReal •
        (φ.prod (torusGaussian (r * B))).map fun e => (p.2, shift p.1 + e.1 + e.2) := by
  have hm_in : Measurable fun p : (Fin n → ZMod q) × UnitAddCircle => (p.1, shift p.1 + p.2) :=
    measurable_fst.prodMk
      (((measurable_of_countable shift).comp measurable_fst).add measurable_snd)
  have hsw : Measurable (switchMeasure (q := q) G q' r B hr) :=
    measurable_switchMeasure G q' r B hr
  ext s hs
  have hmeas_s : Measurable fun x : (Fin n → ZMod q) × UnitAddCircle =>
      switchMeasure G q' r B hr x s := (Measure.measurable_coe hs).comp hsw
  have hmeas_c : Measurable fun p : (Fin n → ZMod q) × UnitAddCircle =>
      switchMeasure G q' r B hr (p.1, shift p.1 + p.2) s := hmeas_s.comp hm_in
  rw [Measure.bind_apply hs hsw.aemeasurable, lintegral_map hmeas_s hm_in,
    lintegral_prod _ hmeas_c.aemeasurable,
    PMF.lintegral_toMeasure _ (Measurable.lintegral_prod_right' hmeas_c),
    tsum_fintype, ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hinner : ∀ t : UnitAddCircle, switchMeasure G q' r B hr (a, shift a + t) s =
      ∑ a' : Fin n' → ZMod q', switchCoeffPMF G q' r hr a a' *
        (torusGaussian (r * B)) {e' | (a', shift a + t + e') ∈ s} := fun t => by
    have hmt : Measurable fun p : (Fin n' → ZMod q') × UnitAddCircle =>
        (p.1, shift a + t + p.2) :=
      measurable_fst.prodMk ((measurable_const_add _).comp measurable_snd)
    rw [switchMeasure, Measure.map_apply hmt hs, Measure.prod_apply (hmt hs),
      PMF.lintegral_toMeasure _ (measurable_measure_prodMk_left (hmt hs)),
      tsum_fintype]
    rfl
  have hm_slice (a' : Fin n' → ZMod q') : Measurable fun t : UnitAddCircle =>
      (torusGaussian (r * B)) {e' | (a', shift a + t + e') ∈ s} :=
    measurable_measure_prodMk_left ((measurable_const.prodMk
      (((measurable_const_add (shift a)).comp measurable_fst).add measurable_snd)) hs)
  simp_rw [hinner]
  rw [lintegral_finsetSum (f := fun a' t => switchCoeffPMF G q' r hr a a' *
        (torusGaussian (r * B)) {e' | (a', shift a + t + e') ∈ s}) Finset.univ
      fun a' _ => measurable_const.mul (hm_slice a'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [lintegral_const_mul _ (hm_slice a')]
  have hprob : ((switchJointPMF q G q' r hr).map fun t => (t.1, t.2.2)) (a, a') =
      PMF.uniformOfFintype (Fin n → ZMod q) a * switchCoeffPMF G q' r hr a a' := by
    simp only [switchJointPMF, switchCoeffPMF, PMF.map_bind, PMF.map_comp, Function.comp_def,
      PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single a (fun x hx => by simp [Ne.symm hx])]
    congr 1
    refine tsum_congr fun p => ?_
    by_cases h : a' = p.2 <;> simp [h]
  have hmap_eq : (∫⁻ t, (torusGaussian (r * B)) {e' | (a', shift a + t + e') ∈ s} ∂φ) =
      ((φ.prod (torusGaussian (r * B))).map fun e => (a', shift a + e.1 + e.2)) s := by
    have hme : Measurable fun e : UnitAddCircle × UnitAddCircle => (a', shift a + e.1 + e.2) :=
      measurable_const.prodMk (((measurable_const_add _).comp measurable_fst).add measurable_snd)
    rw [Measure.map_apply hme hs, Measure.prod_apply (hme hs)]
    rfl
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    hprob, ← mul_assoc, hmap_eq]

/-- Exact distributional step toward #16720 (after BLPRS '13 Lemma 3.5, uniform case; idealized
measure without a sampling algorithm or Gram-Schmidt width bound): under `0 < ε`,
`smoothingParameter (switchLattice G q') ε ≤ r`, and `smoothingParameter (gridLattice n q) ε ≤ r`,
switching uniform continuous samples lands within full-L¹ total variation distance `8 * ε`
(half-L¹ distance `4 * ε`) of uniform. -/
theorem tvDist_bind_switchMeasure_unif_le (G : Matrix (Fin n') (Fin n) ℤ) (r B : ℝ) (hr : 0 < r)
    {ε : ℝ} (hε : 0 < ε)
    (hΛ : smoothingParameter (switchLattice G q') ε ≤ r)
    (hG : smoothingParameter (gridLattice n q) ε ≤ r) :
    tvDist ((unifTorusMeasure n q).bind (switchMeasure G q' r B hr)) (unifTorusMeasure n' q') ≤
      8 * ε := by
  have _ := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  have hshift (a' : Fin n' → ZMod q') :
      ((volume : Measure UnitAddCircle).prod (torusGaussian (r * B))).map
        (fun e => (a', (0 : UnitAddCircle) + e.1 + e.2)) =
      (volume : Measure UnitAddCircle).map (fun t => (a', (0 : UnitAddCircle) + t)) := by
    ext s hs
    have hme : Measurable fun e : UnitAddCircle × UnitAddCircle =>
        (a', (0 : UnitAddCircle) + e.1 + e.2) :=
      measurable_const.prodMk (((measurable_const_add _).comp measurable_fst).add measurable_snd)
    rw [Measure.map_apply hme hs, Measure.map_apply (measurable_const.prodMk
      (measurable_const_add _)) hs, Measure.prod_apply_symm (hme hs)]
    refine (lintegral_congr (g := fun _ =>
      (volume : Measure UnitAddCircle) ((fun t => (a', (0 : UnitAddCircle) + t)) ⁻¹' s))
      fun e' => ?_).trans (by simp)
    have hpre : (fun t : UnitAddCircle => (t, e')) ⁻¹'
        ((fun e : UnitAddCircle × UnitAddCircle => (a', (0 : UnitAddCircle) + e.1 + e.2)) ⁻¹' s) =
        (· + e') ⁻¹' ((fun t : UnitAddCircle => (a', (0 : UnitAddCircle) + t)) ⁻¹' s) := by
      ext t
      simp
    rw [hpre]
    exact (measurePreserving_add_right volume e').measure_preimage
      ((measurable_const.prodMk (measurable_const_add _)) hs).nullMeasurableSet
  have hunif {k m : ℕ} [NeZero m] : unifTorusMeasure k m =
      ((PMF.uniformOfFintype (Fin k → ZMod m)).toMeasure.prod volume).map
        fun p => (p.1, (0 : UnitAddCircle) + p.2) := by
    simp [unifTorusMeasure]
  have hLHS : (unifTorusMeasure n q).bind (switchMeasure G q' r B hr) =
      ∑ a' : Fin n' → ZMod q',
        (((switchJointPMF q G q' r hr).map fun t => t.2.2) a').toNNReal •
          (volume : Measure UnitAddCircle).map (fun t => (a', (0 : UnitAddCircle) + t)) := by
    rw [hunif, bind_switchMeasure_eq_sum G r B hr volume (fun _ => 0)]
    simp_rw [hshift]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun a' _ => ?_
    dsimp only
    rw [← Finset.sum_smul]
    congr 1
    apply ENNReal.coe_injective
    have hmarg : ((switchJointPMF q G q' r hr).map fun t => t.2.2) a' =
        ∑ a : Fin n → ZMod q, ((switchJointPMF q G q' r hr).map fun t => (t.1, t.2.2)) (a, a') := by
      simp only [PMF.map_apply]
      rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
      exact tsum_congr fun t => by
        rw [Finset.sum_eq_single t.1 (fun a _ ha => by simp [ha]) (by simp)]
        simp
    push_cast
    rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), hmarg]
    exact Finset.sum_congr rfl fun a _ => ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)
  have htv : tvDist ((switchJointPMF q G q' r hr).map fun t => t.2.2).toMeasure
      (PMF.uniformOfFintype (Fin n' → ZMod q')).toMeasure ≤ 8 * ε := by
    have hL : (switchJointPMF q G q' r hr).map (fun t => t.2.2) =
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind (switchCoeffPMF G q' r hr) := by
      simp only [switchJointPMF, PMF.map_bind, PMF.map_comp]
      rfl
    have h := (closeTo_ofReal_iff_tvDist_le (by positivity)).mp
      (hL ▸ closeTo_bind_switchCoeffPMF_uniform G r hr hε hΛ hG)
    linarith
  rw [hLHS, hunif, pmfProd_map_shift_eq_sum _ volume (fun _ => 0)]
  exact (tvDist_finsetSum_smul_same_le _ _ _).trans htv

private noncomputable abbrev torusPhase (q : ℕ) (s : Fin n → ℤ) (a : Fin n → ZMod q) :
    UnitAddCircle :=
  ((((∑ j : Fin n, (a j).val * ((s j : ZMod q)).val : ℕ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)

omit [NeZero q] [NeZero q'] in
private theorem measurable_gridMod_shift (shiftQ : (Fin n → ZMod q) → UnitAddCircle)
    (a' : Fin n' → ZMod q') :
    Measurable fun p : gridLattice n q × UnitAddCircle =>
      (a', shiftQ (gridMod q (p.1 : EuclideanSpace ℝ (Fin n))) + p.2) :=
  measurable_const.prodMk (((measurable_of_countable
    fun v : gridLattice n q => shiftQ (gridMod q (v : EuclideanSpace ℝ (Fin n)))).comp
      measurable_fst).add measurable_snd)

/-- Conditional total-variation bound on a single `a'` slice of the model distribution via
Regev '09 Corollary 3.10. -/
private theorem tvDist_modelCond_torusLWECond_le (G : Matrix (Fin n') (Fin n) ℤ)
    (r B α : ℝ) (hr : 0 < r) (s : Fin n → ℤ) (hs : ‖toVecℤ s‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε) (hεhalf : ε < 1 / 2)
    (hG : Real.sqrt 2 * smoothingParameter (gridLattice n q) ε ≤ r)
    (a' : Fin n' → ZMod q') :
    tvDist
      (((discreteGaussian (gridLattice n q) r hr (switchImage G a')).toMeasure.prod
        (torusGaussian (Real.sqrt (α ^ 2 + (r * B) ^ 2)))).map fun p =>
          (a', torusPhase q s (gridMod q (p.1 : EuclideanSpace ℝ (Fin n))) + p.2))
      ((torusGaussian (Real.sqrt (α ^ 2 + r ^ 2 * (‖toVecℤ s‖ ^ 2 + B ^ 2)))).map fun t =>
        (a', torusPhase q' (G *ᵥ s) a' + t)) ≤ 4 * ε := by
  set σ := Real.sqrt (α ^ 2 + (r * B) ^ 2)
  set β := Real.sqrt (α ^ 2 + r ^ 2 * (‖toVecℤ s‖ ^ 2 + B ^ 2))
  by_cases hσ : σ = 0
  · have hsum0 : α ^ 2 + (r * B) ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hσ
    have hB0 : B = 0 := (mul_eq_zero.mp (by nlinarith [sq_nonneg α])).resolve_left hr.ne'
    have hv0 : toVecℤ s = 0 := norm_le_zero_iff.mp (hB0 ▸ hs)
    have hs0 : s = 0 := funext fun j => Int.cast_eq_zero.mp (congrArg (· j) hv0)
    have hβ0 : β = 0 := by simp [β, show α = 0 by nlinarith [sq_nonneg (r * B)], hB0, hv0]
    rw [hσ, hβ0, show torusGaussian 0 = Measure.dirac 0 by
        simp [torusGaussian, gaussianReal_zero_var, Measure.map_dirac' AddCircle.measurable_mk'],
      Measure.prod_dirac,
      Measure.map_map (measurable_gridMod_shift (torusPhase q s) a') measurable_prodMk_right,
      Measure.map_dirac' (measurable_const.prodMk (measurable_const_add _))]
    simp only [torusPhase, hs0, Pi.zero_apply, Int.cast_zero, ZMod.val_zero, mul_zero,
      Finset.sum_const_zero, Nat.cast_zero, zero_div, QuotientAddGroup.mk_zero, add_zero,
      Matrix.mulVec_zero, Function.comp_def, Measure.map_const, measure_univ, one_smul, tvDist_self]
    positivity
  have _ : IsZLattice ℝ (gridLattice n q) := isZLattice_gridLattice (NeZero.pos q)
  have hσ_pos : 0 < σ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hσ)
  have hσ_sq : σ ^ 2 = α ^ 2 + (r * B) ^ 2 := Real.sq_sqrt (by positivity)
  have hβ_sq : β ^ 2 = (r * ‖toVecℤ s‖) ^ 2 + σ ^ 2 := by
    rw [Real.sq_sqrt (by positivity), hσ_sq]
    ring
  have hη : smoothingParameter (gridLattice n q) ε ≤
      1 / Real.sqrt (1 / r ^ 2 + (‖toVecℤ s‖ / σ) ^ 2) := by
    have hsq : 1 / r ^ 2 + (‖toVecℤ s‖ / σ) ^ 2 ≤ 2 / r ^ 2 := by
      rw [div_pow, show (2 : ℝ) / r ^ 2 = 1 / r ^ 2 + 1 / r ^ 2 by ring, add_le_add_iff_left,
        div_le_div_iff₀ (sq_pos_of_pos hσ_pos) (sq_pos_of_pos hr), one_mul, hσ_sq]
      nlinarith [sq_nonneg α, sq_pos_of_pos hr,
        show ‖toVecℤ s‖ ^ 2 ≤ B ^ 2 by nlinarith [norm_nonneg (toVecℤ s), hs]]
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_div zero_le_two, Real.sqrt_sq hr.le]))
      (smoothingParameter_nonneg _ _)).trans ?_
    rwa [mul_div_assoc', div_le_iff₀ hr, mul_comm, one_mul]
  have hψ : Measurable fun t : UnitAddCircle => (a', torusPhase q' (G *ᵥ s) a' + t) :=
    measurable_const.prodMk (measurable_const_add _)
  refine le_of_eq_of_le ?_ ((Cslib.ForMathlib.MeasureTheory.tvDist_map_le _ _ hψ).trans
    (tvDist_map_mod_one_conv_map_inner_discreteGaussian_le_of_smoothingParameter_le
      (gridLattice n q) r σ hr hσ_pos (-switchImage G a') (toVecℤ s) ε hε hεhalf hη))
  congr 1
  · rw [neg_neg, Measure.conv, Measure.map_map hψ AddCircle.measurable_mk',
      Measure.map_map (hψ.comp AddCircle.measurable_mk') measurable_add,
      Measure.map_map (continuous_const.inner continuous_id :
        Continuous fun x : EuclideanSpace ℝ (Fin n) => ⟪toVecℤ s, x⟫).measurable
        (measurable_of_countable _),
      ← Measure.map_id (μ := gaussianReal 0 _),
      Measure.map_prod_map _ _ (measurable_of_countable _) measurable_id,
      Measure.map_map ((hψ.comp AddCircle.measurable_mk').comp measurable_add)
        ((measurable_of_countable _).prodMap measurable_id)]
    conv_lhs =>
      rw [torusGaussian, ← Measure.map_id (μ := (discreteGaussian _ _ _ _).toMeasure),
        Measure.map_prod_map _ _ measurable_id AddCircle.measurable_mk',
        Measure.map_map (measurable_gridMod_shift (torusPhase q s) a')
          (measurable_id.prodMap AddCircle.measurable_mk')]
    refine congrArg (Measure.map · _) (funext fun ⟨v, e⟩ => Prod.ext rfl ?_)
    simp only [Function.comp_def, Prod.map_apply, id_eq, ← sub_eq_add_neg, torusPhase,
      phase_eq_switched_add_inner G s a' v, add_assoc]
    rfl
  · simp only [torusGaussian, hβ_sq]

/-- Rewrite the `(a, a')`-marginal mixture of `switchModelPMF` as a uniform average over `a'` of
the conditional discrete-Gaussian slices. -/
private theorem modelMid_eq_sum (G : Matrix (Fin n') (Fin n) ℤ) (r σ : ℝ) (hr : 0 < r)
    (shiftQ : (Fin n → ZMod q) → UnitAddCircle) :
    (∑ p : (Fin n → ZMod q) × (Fin n' → ZMod q'),
      (((switchModelPMF q G q' r hr).map fun t => (t.1, t.2.2)) p).toNNReal •
        (torusGaussian σ).map fun t => (p.2, shiftQ p.1 + t)) =
    ∑ a' : Fin n' → ZMod q',
      (PMF.uniformOfFintype (Fin n' → ZMod q') a').toNNReal •
        (((discreteGaussian (gridLattice n q) r hr (switchImage G a')).toMeasure.prod
          (torusGaussian σ)).map fun p =>
            (a', shiftQ (gridMod q (p.1 : EuclideanSpace ℝ (Fin n))) + p.2)) := by
  ext s hs
  rw [← Measure.sum_fintype, ← Measure.sum_fintype, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
    tsum_fintype, tsum_fintype, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun a' _ => ?_
  have hma' := measurable_gridMod_shift shiftQ a'
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    Measure.map_apply hma' hs, Measure.prod_apply (hma' hs),
    PMF.lintegral_toMeasure _ (measurable_measure_prodMk_left (hma' hs))]
  have hmod_prob (a : Fin n → ZMod q) :
      ((switchModelPMF q G q' r hr).map fun t => (t.1, t.2.2)) (a, a') =
      PMF.uniformOfFintype (Fin n' → ZMod q') a' *
        ∑' v : gridLattice n q, if a = gridMod q (v : EuclideanSpace ℝ (Fin n)) then
          discreteGaussian (gridLattice n q) r hr (switchImage G a') v else 0 := by
    simp only [switchModelPMF, PMF.map_comp, PMF.map_bind, Function.comp_def, tripleMap,
      PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single a' (fun b' hb' => by simp [Ne.symm hb'])]
    exact congrArg _ (tsum_congr fun v => by simp)
  simp_rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    hmod_prob, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [← ENNReal.tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun v => ?_
  rw [Finset.sum_eq_single (gridMod q (v : EuclideanSpace ℝ (Fin n)))
    (fun a _ ha => by simp [ha]) (by simp)]
  simp only [ite_true, Measure.map_apply (measurable_const.prodMk (measurable_const_add _)) hs]
  rfl

/-- Exact distributional step toward #16720 (after BLPRS '13 Lemma 3.5, LWE case; idealized
measure for a fixed secret `s` without a sampling algorithm or Gram-Schmidt width bound): under
`‖toVecℤ s‖ ≤ B`, `0 < ε`, `smoothingParameter (switchLattice G q') ε ≤ r`, and
`√2 * smoothingParameter (gridLattice n q) ε ≤ r`, switching continuous torus LWE samples at
`(n, q, s, α)` lands within full-L¹ total variation distance `12 * ε` (half-L¹ distance `6 * ε`)
of continuous torus LWE samples at `(n', q', G *ᵥ s, √(α² + r² (‖toVecℤ s‖² + B²)))`. -/
theorem tvDist_bind_switchMeasure_lwe_le (G : Matrix (Fin n') (Fin n) ℤ) (r B α : ℝ)
    (hr : 0 < r) (s : Fin n → ℤ) (hs : ‖toVecℤ s‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε)
    (hΛ : smoothingParameter (switchLattice G q') ε ≤ r)
    (hG : Real.sqrt 2 * smoothingParameter (gridLattice n q) ε ≤ r) :
    tvDist
      ((torusLWEMeasure q (fun j => (s j : ZMod q)) α).bind (switchMeasure G q' r B hr))
      (torusLWEMeasure q' (fun i => ((G *ᵥ s) i : ZMod q'))
        (Real.sqrt (α ^ 2 + r ^ 2 * (‖toVecℤ s‖ ^ 2 + B ^ 2)))) ≤ 12 * ε := by
  by_cases hεhalf : ε < 1 / 2
  · have _ : IsZLattice ℝ (gridLattice n q) := isZLattice_gridLattice (NeZero.pos q)
    have hG1 : smoothingParameter (gridLattice n q) ε ≤ r :=
      (le_mul_of_one_le_left (smoothingParameter_nonneg _ _)
        (Real.one_le_sqrt.mpr one_le_two)).trans hG
    let σ := Real.sqrt (α ^ 2 + (r * B) ^ 2)
    let β := Real.sqrt (α ^ 2 + r ^ 2 * (‖toVecℤ s‖ ^ 2 + B ^ 2))
    let comp (p : (Fin n → ZMod q) × (Fin n' → ZMod q')) :=
      (torusGaussian σ).map fun t => (p.2, torusPhase q s p.1 + t)
    have _ (p) : IsProbabilityMeasure (comp p) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_const.prodMk (measurable_const_add _)).aemeasurable).mpr inferInstance
    let lhs := (torusLWEMeasure q (fun j => (s j : ZMod q)) α).bind (switchMeasure G q' r B hr)
    let mid := ∑ p : (Fin n → ZMod q) × (Fin n' → ZMod q'),
      (((switchModelPMF q G q' r hr).map fun t => (t.1, t.2.2)) p).toNNReal • comp p
    have hLHS : lhs = ∑ p : (Fin n → ZMod q) × (Fin n' → ZMod q'),
        (((switchJointPMF q G q' r hr).map fun t => (t.1, t.2.2)) p).toNNReal • comp p := by
      dsimp only [lhs]
      rw [torusLWEMeasure,
        bind_switchMeasure_eq_sum G r B hr (torusGaussian α) (torusPhase q s)]
      refine Finset.sum_congr rfl fun p _ => congrArg (_ • ·) ?_
      dsimp only [comp, σ]
      rw [← torusGaussian_prod_add α (r * B), Measure.map_map
        (measurable_const.prodMk (measurable_const_add _)) measurable_add]
      exact congrArg (Measure.map · _) (funext fun ⟨e₁, e₂⟩ => Prod.ext rfl (add_assoc _ _ _))
    have htv := (closeTo_ofReal_iff_tvDist_le (by positivity)).mp
      ((closeTo_switchJoint_switchModel G r hr hε hΛ hG1).map fun t => (t.1, t.2.2))
    have hstep1 : tvDist lhs mid ≤ 8 * ε :=
      hLHS ▸ (tvDist_finsetSum_smul_same_le _ _ comp).trans (by linarith)
    have hstep2 : tvDist mid (torusLWEMeasure q' (fun i => ((G *ᵥ s) i : ZMod q')) β) ≤ 4 * ε := by
      rw [show mid = _ from modelMid_eq_sum G r σ hr (torusPhase q s), torusLWEMeasure,
        pmfProd_map_shift_eq_sum _ (torusGaussian β) (torusPhase q' (G *ᵥ s))]
      refine (tvDist_finsetSum_smul_le Finset.univ _ _ _ _).trans ?_
      simp only [sub_self, abs_zero, zero_mul, add_zero]
      refine (Finset.sum_le_sum fun a' _ => mul_le_mul_of_nonneg_left
        (tvDist_modelCond_torusLWECond_le G r B α hr s hs hε hεhalf hG a')
        (NNReal.coe_nonneg _)).trans_eq ?_
      rw [← Finset.sum_mul]
      simp
    linarith [tvDist_triangle lhs mid (torusLWEMeasure q' (fun i => ((G *ᵥ s) i : ZMod q')) β)]
  · refine tvDist_le_add.trans ?_
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
    linarith

end ContinuousSwitch

/-! ### Rounded discrete switching and `m`-sample tensorization -/

section RoundedSwitch

variable {n n' q q' : ℕ} [NeZero q] [NeZero q']

/-- Push a probability measure on continuous torus samples through `switchMeasure` and round
the second coordinate modulo `q'` via `roundUnitAddCircle q'`, yielding a discrete `PMF`. -/
@[expose] noncomputable def switchRoundedPMF (G : Matrix (Fin n') (Fin n) ℤ) (q' : ℕ) [NeZero q']
    (r B : ℝ) (hr : 0 < r) (μ : Measure ((Fin n → ZMod q) × UnitAddCircle))
    [IsProbabilityMeasure μ] : PMF ((Fin n' → ZMod q') × ZMod q') :=
  haveI : IsProbabilityMeasure ((μ.bind (switchMeasure G q' r B hr)).map
      (Prod.map id (roundUnitAddCircle q'))) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_id.prodMap (measurable_roundUnitAddCircle q')).aemeasurable).mpr inferInstance
  ((μ.bind (switchMeasure G q' r B hr)).map (Prod.map id (roundUnitAddCircle q'))).toPMF

/-- Exact distributional single-sample rounded switching bound (uniform case, toward #16720): under
`0 < ε`, `smoothingParameter (switchLattice G q') ε ≤ r`, and
`smoothingParameter (gridLattice n q) ε ≤ r`, rounded switching of uniform continuous samples lies
within half-L¹ statistical distance `4 * ε` of uniform on `(Fin n' → ZMod q') × ZMod q'`. -/
theorem closeTo_switchRoundedPMF_unif (G : Matrix (Fin n') (Fin n) ℤ) (r B : ℝ) (hr : 0 < r)
    {ε : ℝ} (hε : 0 < ε)
    (hΛ : smoothingParameter (switchLattice G q') ε ≤ r)
    (hG : smoothingParameter (gridLattice n q) ε ≤ r) :
    CloseTo (switchRoundedPMF G q' r B hr (unifTorusMeasure n q))
      (PMF.uniformOfFintype ((Fin n' → ZMod q') × ZMod q')) (ENNReal.ofReal (4 * ε)) := by
  have _ := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  rw [closeTo_ofReal_iff_tvDist_le (by positivity), switchRoundedPMF, Measure.toPMF_toMeasure]
  have hunif_map : (unifTorusMeasure n' q').map (Prod.map id (roundUnitAddCircle q')) =
      (PMF.uniformOfFintype ((Fin n' → ZMod q') × ZMod q')).toMeasure := by
    unfold unifTorusMeasure
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_roundUnitAddCircle q'),
      Measure.map_id, map_roundUnitAddCircle_volume, ← Cslib.Probability.PMF.toMeasure_bind_pair,
      Cslib.Probability.PMF.uniformOfFintype_prod]
  rw [← hunif_map]
  have h1 := (Cslib.ForMathlib.MeasureTheory.tvDist_map_le _ _
    (measurable_id.prodMap (measurable_roundUnitAddCircle q'))).trans
    (tvDist_bind_switchMeasure_unif_le G r B hr hε hΛ hG)
  linarith

/-- Exact distributional single-sample rounded switching bound (fixed-secret LWE case, toward
#16720): under `‖toVecℤ s‖ ≤ B`, `0 < ε`, `smoothingParameter (switchLattice G q') ε ≤ r`, and
`√2 * smoothingParameter (gridLattice n q) ε ≤ r`, rounded switching of continuous torus LWE
samples lies within half-L¹ statistical distance `6 * ε` of `discreteLWESample` with
`roundedGaussian` noise. -/
theorem closeTo_switchRoundedPMF_lwe (G : Matrix (Fin n') (Fin n) ℤ) (r B α : ℝ)
    (hr : 0 < r) (s : Fin n → ℤ) (hs : ‖toVecℤ s‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε)
    (hΛ : smoothingParameter (switchLattice G q') ε ≤ r)
    (hG : Real.sqrt 2 * smoothingParameter (gridLattice n q) ε ≤ r) :
    CloseTo
      (switchRoundedPMF G q' r B hr (torusLWEMeasure q (fun j => (s j : ZMod q)) α))
      (discreteLWESample q' (fun i => ((G *ᵥ s) i : ZMod q'))
        (roundedGaussian q' (Real.sqrt (α ^ 2 + r ^ 2 * (‖toVecℤ s‖ ^ 2 + B ^ 2)))))
      (ENNReal.ofReal (6 * ε)) := by
  rw [closeTo_ofReal_iff_tvDist_le (by positivity), switchRoundedPMF, Measure.toPMF_toMeasure,
    ← map_roundUnitAddCircle_torusLWEMeasure]
  have h1 := (Cslib.ForMathlib.MeasureTheory.tvDist_map_le _ _
    (measurable_id.prodMap (measurable_roundUnitAddCircle q'))).trans
    (tvDist_bind_switchMeasure_lwe_le G r B α hr s hs hε hΛ hG)
  linarith

/-- `m`-sample `PMF.iid` tensorization of `closeTo_switchRoundedPMF_unif`. -/
theorem closeTo_iid_switchRoundedPMF_unif (G : Matrix (Fin n') (Fin n) ℤ) (m : ℕ)
    (r B : ℝ) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε)
    (hΛ : smoothingParameter (switchLattice G q') ε ≤ r)
    (hG : smoothingParameter (gridLattice n q) ε ≤ r) :
    CloseTo (PMF.iid (switchRoundedPMF G q' r B hr (unifTorusMeasure n q)) m)
      (PMF.iid (PMF.uniformOfFintype ((Fin n' → ZMod q') × ZMod q')) m)
      (ENNReal.ofReal (4 * m * ε)) := by
  have h := (closeTo_switchRoundedPMF_unif G r B hr hε hΛ hG).iid m
  rwa [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    show (m : ℝ) * (4 * ε) = 4 * m * ε by ring] at h

/-- `m`-sample `PMF.iid` tensorization of `closeTo_switchRoundedPMF_lwe`. -/
theorem closeTo_iid_switchRoundedPMF_lwe (G : Matrix (Fin n') (Fin n) ℤ) (m : ℕ)
    (r B α : ℝ) (hr : 0 < r) (s : Fin n → ℤ) (hs : ‖toVecℤ s‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε)
    (hΛ : smoothingParameter (switchLattice G q') ε ≤ r)
    (hG : Real.sqrt 2 * smoothingParameter (gridLattice n q) ε ≤ r) :
    CloseTo
      (PMF.iid (switchRoundedPMF G q' r B hr
        (torusLWEMeasure q (fun j => (s j : ZMod q)) α)) m)
      (PMF.iid (discreteLWESample q' (fun i => ((G *ᵥ s) i : ZMod q'))
        (roundedGaussian q' (Real.sqrt (α ^ 2 + r ^ 2 * (‖toVecℤ s‖ ^ 2 + B ^ 2))))) m)
      (ENNReal.ofReal (6 * m * ε)) := by
  have h := (closeTo_switchRoundedPMF_lwe G r B α hr s hs hε hΛ hG).iid m
  rwa [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    show (m : ℝ) * (6 * ε) = 6 * m * ε by ring] at h

end RoundedSwitch

/-! ### Pure modulus switching (`G = 1`, `q' ≤ q`, after BLPRS '13 Corollary 3.2) -/

section PureModulusSwitch

variable {n q q' : ℕ} [NeZero q] [NeZero q']

omit [NeZero q] in
private theorem smoothing_one_of_le (hq : q' ≤ q) {r ε : ℝ} (hε : 0 < ε)
    (hr' : Real.sqrt 2 * smoothingParameter (gridLattice n q') ε ≤ r) :
    smoothingParameter (switchLattice (1 : Matrix (Fin n) (Fin n) ℤ) q') ε ≤ r ∧
      Real.sqrt 2 * smoothingParameter (gridLattice n q) ε ≤ r := by
  have _ : IsZLattice ℝ (gridLattice n q') := isZLattice_gridLattice (NeZero.pos q')
  refine ⟨?_, (mul_le_mul_of_nonneg_left (smoothingParameter_gridLattice_le_of_le hq hε)
    (Real.sqrt_nonneg 2)).trans hr'⟩
  rw [switchLattice_one]
  exact (le_mul_of_one_le_left (smoothingParameter_nonneg _ _)
    (Real.one_le_sqrt.mpr one_le_two)).trans hr'

/-- Exact distributional pure modulus-switching step toward #16720 (`G = 1`, `q' ≤ q`, after
BLPRS '13 Corollary 3.2, uniform case; idealized measure without sampler efficiency or an LWE game
reduction): under `0 < ε` and `smoothingParameter (gridLattice n q') ε ≤ r`, switching preserves
uniform continuous samples within full-L¹ distance `8 * ε`. -/
theorem tvDist_bind_switchMeasure_one_unif_le (hq : q' ≤ q) (r B : ℝ) (hr : 0 < r)
    {ε : ℝ} (hε : 0 < ε) (hr' : smoothingParameter (gridLattice n q') ε ≤ r) :
    tvDist ((unifTorusMeasure n q).bind
        (switchMeasure (1 : Matrix (Fin n) (Fin n) ℤ) q' r B hr))
      (unifTorusMeasure n q') ≤ 8 * ε :=
  tvDist_bind_switchMeasure_unif_le 1 r B hr hε (switchLattice_one q' ▸ hr')
    ((smoothingParameter_gridLattice_le_of_le hq hε).trans hr')

/-- Exact distributional pure modulus-switching step toward #16720 (`G = 1`, `q' ≤ q`, after
BLPRS '13 Corollary 3.2, fixed-secret continuous LWE case; idealized measure without sampler
efficiency, a `(B, δ)`-bounded secret distribution, an LWE game reduction, or an explicit
logarithmic noise bound): under `‖toVecℤ s‖ ≤ B`, `0 < ε`, and
`√2 * smoothingParameter (gridLattice n q') ε ≤ r`, switching continuous torus LWE samples lands
within full-L¹ distance `12 * ε` of modulus-`q'` torus LWE samples with noise
`√(α² + r² (‖toVecℤ s‖² + B²))`. -/
theorem tvDist_bind_switchMeasure_one_lwe_le (hq : q' ≤ q) (r B α : ℝ)
    (hr : 0 < r) (s : Fin n → ℤ) (hs : ‖toVecℤ s‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε) (hr' : Real.sqrt 2 * smoothingParameter (gridLattice n q') ε ≤ r) :
    tvDist
      ((torusLWEMeasure q (fun j => (s j : ZMod q)) α).bind
        (switchMeasure (1 : Matrix (Fin n) (Fin n) ℤ) q' r B hr))
      (torusLWEMeasure q' (fun j => (s j : ZMod q'))
        (Real.sqrt (α ^ 2 + r ^ 2 * (‖toVecℤ s‖ ^ 2 + B ^ 2)))) ≤ 12 * ε := by
  obtain ⟨hΛ, hG⟩ := smoothing_one_of_le (n := n) hq hε hr'
  simpa only [Matrix.one_mulVec] using
    tvDist_bind_switchMeasure_lwe_le 1 r B α hr s hs hε hΛ hG

/-- Exact distributional pure modulus-switching step toward #16720 (`G = 1`, `q' ≤ q`, after
BLPRS '13 Corollary 3.2, fixed-secret `m`-sample rounded LWE case; idealized distribution without
sampler efficiency, a `(B, δ)`-bounded secret distribution, an LWE game reduction, or an explicit
logarithmic noise bound): under `‖toVecℤ s‖ ≤ B`, `0 < ε`, and
`√2 * smoothingParameter (gridLattice n q') ε ≤ r`, `m` independent switched rounded LWE samples
lie within half-L¹ statistical distance `6 * m * ε` of `discreteLWESample` at modulus `q'` with
`roundedGaussian` noise `√(α² + r² (‖toVecℤ s‖² + B²))`. -/
theorem closeTo_iid_switchRoundedPMF_one_lwe (hq : q' ≤ q) (m : ℕ) (r B α : ℝ)
    (hr : 0 < r) (s : Fin n → ℤ) (hs : ‖toVecℤ s‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε) (hr' : Real.sqrt 2 * smoothingParameter (gridLattice n q') ε ≤ r) :
    CloseTo
      (PMF.iid (switchRoundedPMF (1 : Matrix (Fin n) (Fin n) ℤ) q' r B hr
        (torusLWEMeasure q (fun j => (s j : ZMod q)) α)) m)
      (PMF.iid (discreteLWESample q' (fun j => (s j : ZMod q'))
        (roundedGaussian q' (Real.sqrt (α ^ 2 + r ^ 2 * (‖toVecℤ s‖ ^ 2 + B ^ 2))))) m)
      (ENNReal.ofReal (6 * m * ε)) := by
  obtain ⟨hΛ, hG⟩ := smoothing_one_of_le (n := n) hq hε hr'
  simpa only [Matrix.one_mulVec] using
    closeTo_iid_switchRoundedPMF_lwe 1 m r B α hr s hs hε hΛ hG

end PureModulusSwitch

/-! ### Concrete non-vacuity witnesses -/

/-- Non-vacuity witness for pure modulus switching of uniform continuous samples (`q = 4 → q' = 2`,
`n = 1`): full-L¹ total variation is at most `8 / 100 < 2`. -/
private example :
    ∃ (r : ℝ) (hr : 0 < r),
      tvDist ((unifTorusMeasure 1 4).bind
          (switchMeasure (1 : Matrix (Fin 1) (Fin 1) ℤ) 2 r 1 hr))
        (unifTorusMeasure 1 2) ≤ 8 / 100 := by
  have _ : IsZLattice ℝ (gridLattice 1 2) := isZLattice_gridLattice (by decide)
  let r : ℝ := smoothingParameter (gridLattice 1 2) (1 / 100) + 1
  have hr : 0 < r := by
    have hnn : 0 ≤ smoothingParameter (gridLattice 1 2) (1 / 100) := smoothingParameter_nonneg _ _
    linarith
  refine ⟨r, hr, ?_⟩
  have h := tvDist_bind_switchMeasure_one_unif_le (n := 1) (q := 4) (q' := 2) (by decide) r 1 hr
    (by norm_num : (0 : ℝ) < 1 / 100) (by
      dsimp only [r]
      linarith)
  linarith

/-- Non-vacuity witness for pure modulus switching from `q = 4` to `q' = 2` in dimension `1`
with `m = 2` rounded LWE samples, secret `s = ![1]`, and half-L¹ distance `12 / 100 < 1`. -/
private example :
    ∃ (r : ℝ) (hr : 0 < r),
      CloseTo
        (PMF.iid (switchRoundedPMF (1 : Matrix (Fin 1) (Fin 1) ℤ) 2 r 1 hr
          (torusLWEMeasure 4 (fun j => ((![(1 : ℤ)] j : ℤ) : ZMod 4)) 1)) 2)
        (PMF.iid (discreteLWESample 2 (fun j => ((![(1 : ℤ)] j : ℤ) : ZMod 2))
          (roundedGaussian 2 (Real.sqrt (1 ^ 2 + r ^ 2 * (‖toVecℤ ![(1 : ℤ)]‖ ^ 2 + 1 ^ 2))))) 2)
        (ENNReal.ofReal (12 / 100)) := by
  have _ : IsZLattice ℝ (gridLattice 1 2) := isZLattice_gridLattice (by decide)
  let r : ℝ := Real.sqrt 2 * smoothingParameter (gridLattice 1 2) (1 / 100) + 1
  have hr : 0 < r := by
    have hnn : 0 ≤ Real.sqrt 2 * smoothingParameter (gridLattice 1 2) (1 / 100) :=
      mul_nonneg (Real.sqrt_nonneg 2) (smoothingParameter_nonneg _ _)
    linarith
  have hs : ‖toVecℤ ![(1 : ℤ)]‖ ≤ 1 := by
    have hsq : ‖toVecℤ ![(1 : ℤ)]‖ ^ 2 = 1 := by
      rw [← norm_sq_toVecℤ]
      simp
    nlinarith [norm_nonneg (toVecℤ ![(1 : ℤ)])]
  refine ⟨r, hr, ?_⟩
  have h := closeTo_iid_switchRoundedPMF_one_lwe (n := 1) (q := 4) (q' := 2) (by decide) 2 r 1 1
    hr ![(1 : ℤ)] hs (by norm_num : (0 : ℝ) < 1 / 100) (by
      dsimp only [r]
      linarith)
  simpa only [show (6 : ℝ) * (2 : ℕ) * (1 / 100) = 12 / 100 by norm_num] using h

end Cslib.Crypto.LWE.ModulusSwitch
