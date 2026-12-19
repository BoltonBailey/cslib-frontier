/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.CompositeNormalForm.Submatrix
public import CslibFrontier.Crypto.Computational.LWE.ModulusSwitch
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.PMF
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import CslibFrontier.Foundations.MeasureTheory.Measure.ProdMap
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Bind
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Integral
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Mixture
import CslibFrontier.Foundations.Probability.Gaussian.PeikertCoupling
import CslibFrontier.Foundations.Probability.Gaussian.SuccessiveMinimum
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Composite-Modulus LWE Normal Form (BLPRS13 Lemma 2.12)

Unregistered exact (`noncomputable`) distributional and information-theoretic steps toward
`#16720`, after [BrakerskiLangloisPeikertRegevStehle2013] (STOC 2013 / arXiv:1306.0281,
Lemma 2.12 and Claim 2.13, pp. 7–9).

Given `m₀ + m'` LWE (or uniform) samples `(a_i, b_i)` over `(ZMod q)ⁿ × UnitAddCircle` with
`q ≥ 25` and `m₀ ≥ 16 * n + ⌈4 ln ln q⌉`, `compositeNormalFormKernel` extracts an invertible
`n × n` block `Abar` from the first `m₀` samples via `extractInvertibleSubmatrix` and,
conditioned on success, samples `w ← D_{q⁻¹ ℤⁿ, s, rep(bbar)}` to map each remaining sample
`(a, b)` to `(-(a ᵥ* Abar⁻¹), b + ⟨a', gridMod q w.val⟩ / q)` (where
`gridMod q w.val = (q w) mod q`). This file proves the exact measure-theoretic transformation and
distinguishing-advantage inequality in the idealized `ZLattice.discreteGaussian` / `Abar⁻¹` model;
it does not formalize an `IsPPT` or machine-model efficiency witness for sampling `w` or applying
the kernel, so the full computational reduction remains open in `#16720`.

## Main definitions

* `Cslib.Crypto.LWE.CompositeNormalForm.blprsPrefixM₁`,
  `Cslib.Crypto.LWE.CompositeNormalForm.blprsPrefixM₂`,
  `Cslib.Crypto.LWE.CompositeNormalForm.blprsPrefixLen`: prefix lengths `16 * n`, `⌈4 ln ln q⌉`,
  and their sum.
* `Cslib.Crypto.LWE.CompositeNormalForm.normalFormSecretPMF`: discrete Gaussian `D_{ℤⁿ, σ} mod q`.
* `Cslib.Crypto.LWE.CompositeNormalForm.lweSecretMixture`: `m'`-sample torus-LWE mixture over a
  secret distribution `secretPMF`.
* `Cslib.Crypto.LWE.CompositeNormalForm.abortProb`: abort probability of
  `extractInvertibleSubmatrix` on uniform `(ZMod q)^(m₀ × n)`.
* `Cslib.Crypto.LWE.CompositeNormalForm.compositeNormalFormKernel`: measurable transformation
  kernel returning `Sum.inl ()` on abort and `Sum.inr` on transformed samples.

## Main results

* `Cslib.Crypto.LWE.CompositeNormalForm.prob_extractInvertibleSubmatrix_default_fail_le` and
  `prob_extractInvertibleSubmatrix_default_fail_le_three_fourths`:
  abort probability at most `2 * exp (-1) ≤ 3 / 4` for `m₀ ≥ blprsPrefixLen n q`.
* `Cslib.Crypto.LWE.CompositeNormalForm.smoothingParameter_gridLattice_le`: concrete
  smoothing-parameter upper bound for `gridLattice n q = q⁻¹ • ℤⁿ` obtained by specializing
  `ZLattice.smoothingParameter_le_sqrt_log_mul_successiveMinimum` ([MicciancioRegev2007],
  Lemma 3.3).
* `Cslib.Crypto.LWE.CompositeNormalForm.isProbabilityMeasure_lweSecretMixture`,
  `Cslib.Crypto.LWE.CompositeNormalForm.isProbabilityMeasure_compositeNormalFormKernel`, and
  `Cslib.Crypto.LWE.CompositeNormalForm.isProbabilityMeasure_bind_compositeNormalFormKernel`:
  probability-measure instances for downstream `MeasureTheory.tvDist` and integral composition.
* `Cslib.Crypto.LWE.CompositeNormalForm.measurable_compositeNormalFormKernel`: measurability of
  `compositeNormalFormKernel`.
* `Cslib.Crypto.LWE.CompositeNormalForm.bind_compositeNormalFormKernel_unif`: exact preservation of
  `Measure.pi (fun _ ↦ unifTorusMeasure n q)` conditioned on non-abort.
* `Cslib.Crypto.LWE.CompositeNormalForm.tvDist_bind_compositeNormalFormKernel_lwe_le` and
  `Cslib.Crypto.LWE.CompositeNormalForm.tvDist_bind_compositeNormalFormKernel_lwe_self_le`:
  `(1 - abortProb) * (4 * ε)` full-L¹ total variation closeness to `lweSecretMixture` with secret
  `D_{ℤⁿ, q √(α² + s²)} mod q` (or `D_{ℤⁿ, √2 q α} mod q` when `s = α`), sharper by a factor
  of `4` than [BrakerskiLangloisPeikertRegevStehle2013]'s `16 * ε` bound (same `ε < 1 / 2`
  nontriviality threshold).
* `Cslib.Crypto.LWE.CompositeNormalForm.distinguishing_advantage_compositeNormalFormKernel` and
  `Cslib.Crypto.LWE.CompositeNormalForm.distinguishing_advantage_compositeNormalFormKernel_self`:
  idealized (`noncomputable`) information-theoretic advantage steps toward `#16720`
  `(|advNormal| - 2 * ε) / 4 ≤ |advReduced|` (sharper than BLPRS13's
  `(|advNormal| - 8 * ε) / 4`, without a concrete sampler or `IsPPT`/runtime witnesses).

## References

* [BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.12 and Claim 2.13 (pp. 7–9).
-/

public section

namespace Cslib.Crypto.LWE.CompositeNormalForm

open MeasureTheory ProbabilityTheory Cslib.Crypto.LWE.ModulusSwitch Cslib.Crypto.SIS.MR07
open Cslib.ForMathlib.MeasureTheory Cslib.ForMathlib.ProbabilityTheory Cslib.ForMathlib.ZLattice
open ZLattice
open scoped Matrix NNReal ENNReal

section PrefixBounds

/-- Phase-1 sample count `16 * n` in [BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13. -/
@[expose] def blprsPrefixM₁ (n : ℕ) : ℕ := 16 * n

/-- Phase-2 sample count `⌈4 ln ln q⌉` in [BrakerskiLangloisPeikertRegevStehle2013],
Claim 2.13. -/
@[expose] noncomputable def blprsPrefixM₂ (q : ℕ) : ℕ := Nat.ceil (4 * Real.log (Real.log q))

/-- Total prefix length `m₀ = 16 * n + ⌈4 ln ln q⌉` for composite normal form. -/
@[expose] noncomputable def blprsPrefixLen (n q : ℕ) : ℕ := blprsPrefixM₁ n + blprsPrefixM₂ q

/-- Default abort probability of `extractInvertibleSubmatrix` is at most `2 * exp (-1)`. -/
theorem prob_extractInvertibleSubmatrix_default_fail_le {q n m₀ : ℕ} [NeZero q]
    (hq : 25 ≤ q) (hm₀ : blprsPrefixLen n q ≤ m₀) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toOuterMeasure
      {A | extractInvertibleSubmatrix m₀ n q A = none}).toReal ≤
      2 * Real.exp (-1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : {A : Fin m₀ → Fin 0 → ZMod q | extractInvertibleSubmatrix m₀ 0 q A = none} = ∅ :=
      Set.eq_empty_of_forall_notMem fun A h ↦ by simp [extractInvertibleSubmatrix_zero] at h
    rw [h0]
    simp only [measure_empty, ENNReal.toReal_zero]
    positivity
  · have hfail := prob_extractInvertibleSubmatrix_fail_le (n := n) hq (t₁ := 16) (t₂ := 4)
      (by norm_num) (by simp only [blprsPrefixM₁]; cast_linarith)
      (Nat.le_ceil (4 * Real.log (Real.log q))) hm₀
    have hexp1 : Real.exp (-(16 : ℝ) * n / 16) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by cast_linarith)
    have hexp2 : Real.exp (-(4 : ℝ) / 4) = Real.exp (-1) := by ring_nf
    linarith

/-- Default abort probability of `extractInvertibleSubmatrix` is at most `3 / 4` (so success
probability is at least `1 / 4`). -/
theorem prob_extractInvertibleSubmatrix_default_fail_le_three_fourths {q n m₀ : ℕ} [NeZero q]
    (hq : 25 ≤ q) (hm₀ : blprsPrefixLen n q ≤ m₀) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toOuterMeasure
      {A | extractInvertibleSubmatrix m₀ n q A = none}).toReal ≤ (3 / 4 : ℝ) := by
  have hexp_neg1 : Real.exp (-1) ≤ (3 / 8 : ℝ) := by
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_gt_d9])
  linarith [prob_extractInvertibleSubmatrix_default_fail_le hq hm₀]

end PrefixBounds

section GridSmoothing

private lemma successiveMinimum_intLattice_one_le_one (n : ℕ) :
    ZLattice.successiveMinimum (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) n ≤ 1 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  refine ZLattice.successiveMinimum_le_of_linearIndependent
    b.orthonormal.linearIndependent
    (fun i ↦ Submodule.subset_span (Set.mem_range.mpr ⟨i, by
      ext j
      simp [b, intCol, EuclideanSpace.basisFun_apply, Matrix.one_apply, eq_comm]⟩))
    zero_le_one (fun i ↦ (b.orthonormal.norm_eq_one i).le)

/-- Concrete smoothing-parameter upper bound for `gridLattice n q = q⁻¹ • ℤⁿ`, specializing
`ZLattice.smoothingParameter_le_sqrt_log_mul_successiveMinimum` ([MicciancioRegev2007], Lemma 3.3,
via `λ_n(ℤⁿ) ≤ 1`) rather than general [BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.5. -/
theorem smoothingParameter_gridLattice_le (n q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε) :
    ZLattice.smoothingParameter (gridLattice n q) ε ≤
      Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi) / q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ZLattice.smoothingParameter_eq_zero_of_subsingleton _ hε.le]
    positivity
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
    have : IsZLattice ℝ (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) :=
      isZLattice_intLattice (by simp)
    rw [gridLattice_eq_smul_intLattice (n := n) q,
      ZLattice.smoothingParameter_smul _ (inv_ne_zero hq_pos.ne') hε,
      abs_of_pos (inv_pos.mpr hq_pos), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hq_pos.le
    have hmr := ZLattice.smoothingParameter_le_sqrt_log_mul_successiveMinimum
      (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) ε hε
    rw [finrank_euclideanSpace_fin] at hmr
    exact hmr.trans <| mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (successiveMinimum_intLattice_one_le_one n)

end GridSmoothing

section UnitCircleLiftAndAlgebra

private instance countable_gridLattice (n q : ℕ) : Countable (gridLattice n q) :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

private noncomputable def unitCircleRep (u : UnitAddCircle) : ℝ :=
  letI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0 u : Set.Ico (0 : ℝ) (0 + 1)).val

private lemma measurable_unitCircleRep : Measurable unitCircleRep := by
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact measurable_subtypeVal.comp (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable

private lemma exists_int_unitCircleRep_coe (x : ℝ) :
    ∃ k : ℤ, unitCircleRep (x : UnitAddCircle) = x + k := by
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hcoe : ((unitCircleRep (x : UnitAddCircle) - x : ℝ) : UnitAddCircle) = 0 := by
    have h1 : (unitCircleRep (x : UnitAddCircle) : UnitAddCircle) = (x : UnitAddCircle) :=
      (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).symm_apply_apply (x : UnitAddCircle)
    rw [AddCircle.coe_sub, h1, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hcoe
  exact ⟨k, by rw [zsmul_eq_mul, mul_one] at hk; linarith⟩

private noncomputable def normalFormSample {n q : ℕ} (Abar : Matrix (Fin n) (Fin n) (ZMod q))
    (z : Fin n → ZMod q) (p : (Fin n → ZMod q) × UnitAddCircle) :
    (Fin n → ZMod q) × UnitAddCircle :=
  let a' : Fin n → ZMod q := -(p.1 ᵥ* Abar⁻¹)
  (a', p.2 + (↑(((∑ i : Fin n, (a' i).val * (z i).val : ℕ) : ℝ) / (q : ℝ)) : UnitAddCircle))

private lemma measurable_normalFormSample {n q : ℕ} [NeZero q]
    (Abar : Matrix (Fin n) (Fin n) (ZMod q)) (z : Fin n → ZMod q) :
    Measurable (normalFormSample Abar z) :=
  ((measurable_of_countable (f := fun a : Fin n → ZMod q ↦ -(a ᵥ* Abar⁻¹))).comp
    measurable_fst).prodMk <| measurable_snd.add <| (measurable_of_countable (f := fun a ↦
    (↑(((∑ i : Fin n, (-(a ᵥ* Abar⁻¹) i).val * (z i).val : ℕ) : ℝ) / (q : ℝ)) :
      UnitAddCircle))).comp measurable_fst

private lemma coe_div_zmod_eq {q : ℕ} [NeZero q] (m : ℕ) :
    (↑((m : ℝ) / (q : ℝ)) : UnitAddCircle) = ↑(((m : ZMod q).val : ℝ) / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hsplit : (m : ℝ) / q = ((m : ZMod q).val : ℝ) / q + (((m / q : ℕ) : ℤ) : ℝ) := by
    rw [ZMod.val_natCast, show (m : ℝ) = ((m % q : ℕ) : ℝ) + (q : ℝ) * ((m / q : ℕ) : ℝ) by
      exact_mod_cast (by rw [add_comm]; exact (Nat.div_add_mod m q).symm),
      add_div, mul_div_cancel_left₀ _ hq0, Int.cast_natCast]
  have hz : ((((m / q : ℕ) : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨(m / q : ℕ), by simp⟩
  rw [hsplit, AddCircle.coe_add, hz, add_zero]

private lemma coe_div_dotProduct_eq {n q : ℕ} [NeZero q] (u v : Fin n → ZMod q) :
    (↑(((∑ i : Fin n, (u i).val * (v i).val : ℕ) : ℝ) / (q : ℝ)) : UnitAddCircle) =
      ↑(((dotProduct u v).val : ℝ) / (q : ℝ)) := by
  rw [coe_div_zmod_eq]
  congr 3
  simp [dotProduct]

private lemma normalFormSample_lwe_cancel {n q : ℕ} [NeZero q]
    {Abar : Matrix (Fin n) (Fin n) (ZMod q)} (hAbar : IsUnit Abar.det)
    (a secret z' : Fin n → ZMod q) (e : UnitAddCircle) :
    normalFormSample Abar (z' + Abar *ᵥ secret)
        (a, ↑(((∑ i : Fin n, (a i).val * (secret i).val : ℕ) : ℝ) / (q : ℝ)) + e) =
      (-(a ᵥ* Abar⁻¹),
        ↑(((∑ i : Fin n, (-(a ᵥ* Abar⁻¹) i).val * (z' i).val : ℕ) : ℝ) / (q : ℝ)) + e) := by
  refine Prod.ext rfl ?_
  set a' := -(a ᵥ* Abar⁻¹)
  have hsum_eq : ((((∑ i, (a i).val * (secret i).val) +
      ∑ i, (a' i).val * ((z' + Abar *ᵥ secret) i).val : ℕ) : ZMod q)) = a' ⬝ᵥ z' := by
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
    change a ⬝ᵥ secret + a' ⬝ᵥ (z' + Abar *ᵥ secret) = a' ⬝ᵥ z'
    rw [dotProduct_add, show a' = -(a ᵥ* Abar⁻¹) from rfl, Matrix.dotProduct_mulVec,
      Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hAbar, Matrix.vecMul_one,
      neg_dotProduct, neg_dotProduct]
    abel
  dsimp only [normalFormSample]
  rw [add_assoc, add_comm e _, ← add_assoc, ← AddCircle.coe_add, ← add_div, ← Nat.cast_add,
    coe_div_zmod_eq, hsum_eq, ← coe_div_dotProduct_eq a' z']
  rfl

private noncomputable def negVecMulEquiv {n q : ℕ} {Abar : Matrix (Fin n) (Fin n) (ZMod q)}
    (hAbar : IsUnit Abar.det) : (Fin n → ZMod q) ≃ (Fin n → ZMod q) where
  toFun a := -(a ᵥ* Abar⁻¹)
  invFun a' := -(a' ᵥ* Abar)
  left_inv a := by
    simp [Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hAbar]
  right_inv a' := by
    simp [Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hAbar]

private lemma map_normalFormSample_unif {n q : ℕ} [NeZero q]
    {Abar : Matrix (Fin n) (Fin n) (ZMod q)} (hAbar : IsUnit Abar.det) (z : Fin n → ZMod q) :
    (unifTorusMeasure n q).map (normalFormSample Abar z) = unifTorusMeasure n q := by
  let e := negVecMulEquiv hAbar
  have hmeas := measurable_normalFormSample Abar z
  ext S hS
  rw [Measure.map_apply hmeas hS, unifTorusMeasure, Measure.prod_apply (hmeas hS),
    Measure.prod_apply hS, lintegral_fintype, lintegral_fintype]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Cslib.Probability.PMF.uniformOfFintype_apply]
  refine Fintype.sum_equiv e _ _ fun a ↦ congrArg (· * _) ?_
  set c : UnitAddCircle := ↑(((∑ i : Fin n, (e a i).val * (z i).val : ℕ) : ℝ) / q)
  have hset : Prod.mk a ⁻¹' (normalFormSample Abar z ⁻¹' S) =
      (· + c) ⁻¹' (Prod.mk (e a) ⁻¹' S) := by
    ext b; simp [normalFormSample, e, negVecMulEquiv, c]
  rw [hset]
  exact (measurePreserving_add_right (volume : Measure UnitAddCircle) c).measure_preimage
    (hS.preimage measurable_prodMk_left).nullMeasurableSet

private lemma map_normalFormSample_torusLWEMeasure {n q : ℕ} [NeZero q]
    {Abar : Matrix (Fin n) (Fin n) (ZMod q)} (hAbar : IsUnit Abar.det)
    (secret z' : Fin n → ZMod q) (α : ℝ) :
    (torusLWEMeasure q secret α).map (normalFormSample Abar (z' + Abar *ᵥ secret)) =
      torusLWEMeasure q z' α := by
  let ψ₀ (s : Fin n → ZMod q) (a : Fin n → ZMod q) : UnitAddCircle :=
    ↑(((∑ i : Fin n, (a i).val * (s i).val : ℕ) : ℝ) / q)
  have hmeas (s : Fin n → ZMod q) : Measurable fun p : (Fin n → ZMod q) × UnitAddCircle ↦
      (p.1, ψ₀ s p.1 + p.2) := measurable_fst.prodMk
    (((measurable_of_countable (f := ψ₀ s)).comp measurable_fst).add measurable_snd)
  dsimp only [torusLWEMeasure]
  rw [Measure.map_map (measurable_normalFormSample _ _) (hmeas secret),
    show normalFormSample Abar (z' + Abar *ᵥ secret) ∘ (fun p ↦ (p.1, ψ₀ secret p.1 + p.2)) =
        (fun p ↦ (p.1, ψ₀ z' p.1 + p.2)) ∘ Prod.map (negVecMulEquiv hAbar) id from
      funext fun ⟨a, u⟩ ↦ normalFormSample_lwe_cancel hAbar a secret z' u,
    ← Measure.map_map (hmeas z') ((measurable_of_countable _).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (measurable_of_countable _) measurable_id, Measure.map_id,
    PMF.toMeasure_map _ _ (measurable_of_countable _),
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (negVecMulEquiv hAbar)]

private lemma map_pi_normalFormSample {m' n q : ℕ} [NeZero q]
    (Abar : Matrix (Fin n) (Fin n) (ZMod q)) (z : Fin n → ZMod q)
    (μ : Measure ((Fin n → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin m' ↦ μ).map (fun s₁ ↦ Sum.inr (α := Unit) fun j ↦
        normalFormSample Abar z (s₁ j)) =
      (Measure.pi fun _ : Fin m' ↦ μ.map (normalFormSample Abar z)).map Sum.inr := by
  have hm : Measurable (fun (s₁ : Fin m' → _) (j : Fin m') ↦ normalFormSample Abar z (s₁ j)) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_normalFormSample Abar z).comp (measurable_pi_apply j)
  change Measure.map (Sum.inr ∘ fun (s₁ : Fin m' → _) (j : Fin m') ↦
    normalFormSample Abar z (s₁ j)) _ = _
  rw [← Measure.map_map measurable_inr hm,
    Measure.pi_map_pi fun _ ↦ (measurable_normalFormSample Abar z).aemeasurable]

end UnitCircleLiftAndAlgebra

section ProductAndTotalVariationTools

private lemma measure_map_countable_apply {γ δ : Type*}
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ] [MeasurableSpace δ]
    (ν : Measure γ) {g : γ → δ} (hg : Measurable g) {S : Set δ} (hS : MeasurableSet S) :
    (ν.map g) S = ∑' c : γ, ν {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g c) := by
  classical
  rw [Measure.map_apply hg hS, ← lintegral_indicator_one (hg hS),
    lintegral_countable' (f := (g ⁻¹' S).indicator 1)]
  exact tsum_congr fun c ↦ by simp [Set.indicator_apply, mul_comm]

private lemma bind_prod_map_kernel {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [Countable γ] [MeasurableSingletonClass γ]
    (ν : Measure α) (μ : Measure β) [IsProbabilityMeasure μ]
    (κ : α → Measure γ) (hκ : Measurable κ)
    (f : γ → β → δ) (hf : ∀ c, Measurable (f c)) :
    (ν.prod μ).bind (fun p ↦ (κ p.1).map fun c ↦ f c p.2) =
      (ν.bind κ).bind fun c ↦ μ.map fun b ↦ f c b := by
  classical
  have hLHS (S : Set δ) (hS : MeasurableSet S) (p : α × β) :=
    measure_map_countable_apply (κ p.1) (g := fun c ↦ f c p.2) (measurable_of_countable _) hS
  have hm_c (c : γ) : Measurable (fun a : α ↦ (κ a) {c}) :=
    (Measure.measurable_coe (measurableSet_singleton c)).comp hκ
  have hm_term (S : Set δ) (hS : MeasurableSet S) (c : γ) :
      Measurable (fun p : α × β ↦
        (κ p.1) {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f c p.2)) :=
    ((hm_c c).comp measurable_fst).mul ((measurable_one.indicator (hf c hS)).comp measurable_snd)
  have hmap_meas : Measurable (fun p : α × β ↦ (κ p.1).map fun c ↦ f c p.2) :=
    Measure.measurable_of_measurable_coe _ fun S hS ↦ by
      simp_rw [hLHS S hS]
      exact Measurable.tsum (hm_term S hS)
  ext S hS
  rw [Measure.bind_apply hS hmap_meas.aemeasurable,
    Measure.bind_apply hS (measurable_of_countable _).aemeasurable]
  simp_rw [hLHS S hS]
  rw [lintegral_prod _ (Measurable.tsum (hm_term S hS)).aemeasurable]
  have hinner (a : α) :
      ∫⁻ b, ∑' c : γ, (κ a) {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f c b) ∂μ =
        ∑' c : γ, (κ a) {c} * (μ.map fun b ↦ f c b) S := by
    rw [lintegral_tsum (f := fun c b ↦ (κ a) {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f c b))
      fun c ↦ (measurable_const.mul (measurable_one.indicator (hf c hS))).aemeasurable]
    exact tsum_congr fun c ↦ by
      rw [show (fun b ↦ (κ a) {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f c b)) =
            fun b ↦ (κ a) {c} * (f c ⁻¹' S).indicator 1 b from rfl,
        lintegral_const_mul _ (measurable_one.indicator (hf c hS)),
        lintegral_indicator_one (hf c hS), Measure.map_apply (hf c) hS]
  simp_rw [hinner]
  rw [lintegral_tsum fun c ↦ ((hm_c c).mul_const _).aemeasurable,
    lintegral_countable' (f := fun c ↦ (μ.map fun b ↦ f c b) S)]
  exact tsum_congr fun c ↦ by
    rw [lintegral_mul_const _ (hm_c c), ← Measure.bind_apply (measurableSet_singleton c)
      hκ.aemeasurable, mul_comm]

private lemma measurable_append {m₀ m' : ℕ} {X : Type*} [MeasurableSpace X] :
    Measurable (fun p : (Fin m₀ → X) × (Fin m' → X) ↦ Fin.append p.1 p.2) :=
  measurable_pi_iff.mpr <| Fin.addCases
    (fun i ↦ by simpa [Fin.append_left, Function.comp_def] using
      (measurable_pi_apply i).comp measurable_fst)
    (fun j ↦ by simpa [Fin.append_right, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_snd)

private lemma map_split_pi {m₀ m' : ℕ} {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] :
    Measure.pi (fun _ : Fin (m₀ + m') ↦ μ₀) =
      ((Measure.pi fun _ : Fin m₀ ↦ μ₀).prod (Measure.pi fun _ : Fin m' ↦ μ₀)).map
        (fun p ↦ Fin.append p.1 p.2) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply measurable_append (MeasurableSet.univ_pi hs),
    show (fun p : (Fin m₀ → X) × (Fin m' → X) ↦ Fin.append p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i ↦ s (Fin.castAdd m' i)) ×ˢ (Set.univ.pi fun j ↦ s (Fin.natAdd m₀ j)) by
      ext ⟨u, v⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      exact ⟨fun h ↦ ⟨fun i ↦ by simpa using h (Fin.castAdd m' i),
        fun j ↦ by simpa using h (Fin.natAdd m₀ j)⟩, fun ⟨hu, hv⟩ ↦ Fin.addCases
        (fun i ↦ by simpa using hu i) (fun j ↦ by simpa using hv j)⟩,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

private lemma bind_uniform_prod_eq_sum {α β Y : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace Y]
    (R : Measure β) [IsProbabilityMeasure R]
    (K : α × β → Measure Y) (hK : Measurable K) :
    ((Cslib.Probability.PMF.uniformOfFintype α).toMeasure.prod R).bind K =
      ∑ a : α, ((Fintype.card α : ℝ≥0)⁻¹) • (R.bind fun b ↦ K (a, b)) := by
  ext S hS
  rw [Measure.bind_apply hS hK.aemeasurable,
    lintegral_prod (f := fun z ↦ K z S) ((Measure.measurable_coe hS).comp hK).aemeasurable,
    lintegral_fintype]
  simp only [sum_apply, smul_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Cslib.Probability.PMF.uniformOfFintype_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.bind_apply hS (f := fun b ↦ K (a, b))
      (hK.comp (measurable_const.prodMk measurable_id)).aemeasurable,
    mul_comm, ← ENNReal.coe_natCast (Fintype.card α),
    ← ENNReal.coe_inv (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card α : ℝ≥0) ≠ 0)]
  rfl

end ProductAndTotalVariationTools

section GaussianEquivalenceAndScaling

open scoped Pointwise in
private noncomputable def gridLatticeToIntEquiv (n q : ℕ) [NeZero q] :
    ↥(gridLattice n q) ≃ ↥(intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) where
  toFun w := ⟨(q : ℝ) • w.val, by
    have hw := (SetLike.ext_iff.mp (gridLattice_eq_smul_intLattice (n := n) q) w.val).mp w.property
    obtain ⟨y, hy, hyw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have heq : (q : ℝ) • w.val = y := by rw [← hyw, smul_smul, mul_inv_cancel₀ hq0, one_smul]
    rwa [heq]⟩
  invFun y := ⟨(q : ℝ)⁻¹ • y.val, by
    rw [gridLattice_eq_smul_intLattice (n := n) q]
    exact Submodule.smul_mem_pointwise_smul _ _ _ y.property⟩
  left_inv w := Subtype.ext <| by simp [smul_smul, (by exact_mod_cast NeZero.ne q : (q : ℝ) ≠ 0)]
  right_inv y := Subtype.ext <| by simp [smul_smul, (by exact_mod_cast NeZero.ne q : (q : ℝ) ≠ 0)]

/-- Discrete Gaussian over `ℤⁿ` reduced modulo `q`: `D_{ℤⁿ, σ} mod q`. -/
@[expose] noncomputable def normalFormSecretPMF (n q : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    PMF (Fin n → ZMod q) :=
  (ZLattice.discreteGaussian (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) σ hσ 0).map
    fun y j ↦ (gridCoord 1 y.val j : ZMod q)

private lemma map_gridMod_discreteGaussian_gridLattice {n q : ℕ} [NeZero q]
    (β : ℝ) (hβ : 0 < β) :
    (ZLattice.discreteGaussian (gridLattice n q) β hβ 0).map (fun w ↦ gridMod q w.val) =
      normalFormSecretPMF n q ((q : ℝ) * β)
        (mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) hβ) := by
  let e := gridLatticeToIntEquiv n q
  have hwt (w) : gaussianWeight β w.val = gaussianWeight ((q : ℝ) * β) (e w).val := by
    simp only [gaussianWeight, show ‖(e w).val‖ = (q : ℝ) * ‖w.val‖ from
      (norm_smul (q : ℝ) w.val).trans (by rw [Real.norm_of_nonneg (Nat.cast_nonneg q)])]
    exact congrArg Real.exp (by field_simp [Nat.cast_ne_zero.mpr (NeZero.ne q)])
  dsimp only [normalFormSecretPMF]
  rw [show (fun w : ↥(gridLattice n q) ↦ gridMod q w.val) =
        (fun y j ↦ (gridCoord 1 y.val j : ZMod q)) ∘ e from
      funext fun _ ↦ funext fun _ ↦ by simp [gridMod, gridCoord, e, gridLatticeToIntEquiv],
    ← PMF.map_comp]
  refine congrArg (PMF.map _) (PMF.ext fun y ↦ by
    simp only [Cslib.Probability.PMF.map_equiv_apply, ZLattice.discreteGaussian_apply, sub_zero,
      hwt, e.apply_symm_apply, ZLattice.gaussianMass,
      e.tsum_eq fun y' ↦ gaussianWeight ((q : ℝ) * β) y'.val])

private lemma normalFormSecretPMF_self_eq {n q : ℕ} [NeZero q] {α : ℝ} (hα : 0 < α) :
    normalFormSecretPMF n q ((q : ℝ) * √(α ^ 2 + α ^ 2))
        (mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) (Real.sqrt_pos.mpr (by positivity))) =
      normalFormSecretPMF n q (√2 * (q : ℝ) * α)
        (mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num))
          (Nat.cast_pos.mpr (NeZero.pos q))) hα) := by
  have hσ : (q : ℝ) * √(α ^ 2 + α ^ 2) = √2 * (q : ℝ) * α := by
    rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq hα.le]
    ring
  congr 1

end GaussianEquivalenceAndScaling

section CompositeNormalFormKernelAndTheorem

/-- Ideal `m'`-sample LWE distribution with secret sampled from `secretPMF`. -/
@[expose] noncomputable def lweSecretMixture (m' q : ℕ) [NeZero q] {n : ℕ}
    (secretPMF : PMF (Fin n → ZMod q)) (α : ℝ) :
    Measure (Fin m' → (Fin n → ZMod q) × UnitAddCircle) :=
  secretPMF.toMeasure.bind fun z ↦ Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q z α

/-- Abort probability of `extractInvertibleSubmatrix` on uniform `(ZMod q)^(m₀ × n)`. -/
@[expose] noncomputable def abortProb (m₀ n q : ℕ) [NeZero q] : ℝ≥0∞ :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toOuterMeasure
    {A | extractInvertibleSubmatrix m₀ n q A = none}

/-- Idealized (`noncomputable`) composite-modulus LWE normal-form transformation kernel toward
`#16720` (after [BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.12, pp. 7–8; idealized measure
using `ZLattice.discreteGaussian` and `Abar⁻¹` without a concrete sampler or `IsPPT`/runtime
witness). Aborts with `Sum.inl ()` if `extractInvertibleSubmatrix` fails, and otherwise samples
`w ← D_{q⁻¹ ℤⁿ, s, rep(bbar)}` to transform the `m'` remaining samples into `Sum.inr`. -/
@[expose] noncomputable def compositeNormalFormKernel {m₀ m' n q : ℕ} (s : ℝ) (hs : 0 < s)
    (samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle) :
    Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) :=
  let A₀ : Fin m₀ → Fin n → ZMod q := fun i ↦ (samples (Fin.castAdd m' i)).1
  let b₀ : Fin m₀ → UnitAddCircle := fun i ↦ (samples (Fin.castAdd m' i)).2
  match extractInvertibleSubmatrix m₀ n q A₀ with
  | none => Measure.dirac (Sum.inl ())
  | some idx =>
    letI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of (fun i ↦ A₀ (idx i))
    let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦
      (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0 (b₀ (idx i)) : Set.Ico (0 : ℝ) (0 + 1)).val)
    (ZLattice.discreteGaussian (gridLattice n q) s hs c).toMeasure.map
      fun (w : ↥(gridLattice n q)) ↦
        Sum.inr fun j : Fin m' ↦
          let sample := samples (Fin.natAdd m₀ j)
          let a' : Fin n → ZMod q := -(sample.1 ᵥ* Abar⁻¹)
          (a', sample.2 +
            (↑(((∑ i : Fin n, (a' i).val * (gridMod q w.val i).val : ℕ) : ℝ) / (q : ℝ)) :
              UnitAddCircle))

private lemma compositeNormalFormKernel_append_none {m₀ m' n q : ℕ} (s : ℝ) (hs : 0 < s)
    {A₀ : Fin m₀ → Fin n → ZMod q} (hnone : extractInvertibleSubmatrix m₀ n q A₀ = none)
    (b₀ : Fin m₀ → UnitAddCircle) (rest : Fin m' → (Fin n → ZMod q) × UnitAddCircle) :
    compositeNormalFormKernel s hs (Fin.append (fun i ↦ (A₀ i, b₀ i)) rest) =
      Measure.dirac (Sum.inl ()) := by
  simp [compositeNormalFormKernel, hnone]

private noncomputable def kernelBranch {m₀ m' n q : ℕ} (s : ℝ) (hs : 0 < s)
    (A₀ : Fin m₀ → Fin n → ZMod q)
    (samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle) :
    Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) :=
  match extractInvertibleSubmatrix m₀ n q A₀ with
  | none => Measure.dirac (Sum.inl ())
  | some idx =>
    (ZLattice.discreteGaussian (gridLattice n q) s hs
      (WithLp.toLp 2 fun i ↦ unitCircleRep (samples (Fin.castAdd m' (idx i))).2)).toMeasure.map
      fun w ↦ Sum.inr fun j ↦
        normalFormSample (Matrix.of fun i ↦ A₀ (idx i)) (gridMod q w.val)
          (samples (Fin.natAdd m₀ j))

/-- Every evaluation `compositeNormalFormKernel s hs samples` is a probability measure. -/
instance isProbabilityMeasure_compositeNormalFormKernel {m₀ m' n q : ℕ}
    (s : ℝ) (hs : 0 < s) (samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle) :
    IsProbabilityMeasure (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs samples) := by
  dsimp only [compositeNormalFormKernel]
  cases extractInvertibleSubmatrix m₀ n q (fun i ↦ (samples (Fin.castAdd m' i)).1) <;>
    infer_instance

private lemma measurable_kernelBranch {m₀ m' n q : ℕ} [NeZero q] (s : ℝ) (hs : 0 < s)
    (A₀ : Fin m₀ → Fin n → ZMod q)
    (S : Set (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle))) (hS : MeasurableSet S) :
    Measurable fun samples ↦ kernelBranch (m₀ := m₀) (m' := m') s hs A₀ samples S := by
  dsimp only [kernelBranch]
  cases extractInvertibleSubmatrix m₀ n q A₀ with
  | none => exact measurable_const
  | some idx =>
      let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of fun i ↦ A₀ (idx i)
      let c := fun samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle ↦
        WithLp.toLp 2 fun i ↦ unitCircleRep (samples (Fin.castAdd m' (idx i))).2
      have hc : Measurable c := (PiLp.continuous_toLp 2 _).measurable.comp <|
        measurable_pi_iff.mpr fun _ ↦
          measurable_unitCircleRep.comp (measurable_snd.comp (measurable_pi_apply _))
      have hsum : (fun samples ↦ ((ZLattice.discreteGaussian (gridLattice n q) s hs
          (c samples)).toMeasure.map fun w ↦ Sum.inr (α := Unit) fun j : Fin m' ↦
            normalFormSample Abar (gridMod q w.val) (samples (Fin.natAdd m₀ j))) S) =
          fun samples ↦ ∑' w : gridLattice n q,
            (ZLattice.discreteGaussian (gridLattice n q) s hs (c samples)) w *
              S.indicator 1 (Sum.inr fun j ↦
                normalFormSample Abar (gridMod q w.val) (samples (Fin.natAdd m₀ j))) :=
        funext fun samples ↦ by
          simpa [Pi.one_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using
            measure_map_countable_apply (ZLattice.discreteGaussian _ s hs (c samples)).toMeasure
              (measurable_of_countable _) hS
      change Measurable fun samples ↦ _
      rw [hsum]
      refine Measurable.tsum fun w ↦ ?_
      have hm1 : Measurable fun samples ↦
          (ZLattice.discreteGaussian (gridLattice n q) s hs (c samples)) w := by
        simpa [Function.comp_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w)]
          using (Measure.measurable_coe (measurableSet_singleton w)).comp
            ((measurable_discreteGaussian_toMeasure _ s hs).comp hc)
      have hf_w : Measurable fun samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle ↦
          Sum.inr (α := Unit) fun j : Fin m' ↦
            normalFormSample Abar (gridMod q w.val) (samples (Fin.natAdd m₀ j)) :=
        measurable_inr.comp <| measurable_pi_iff.mpr fun _ ↦
          (measurable_normalFormSample _ _).comp (measurable_pi_apply _)
      exact hm1.mul (measurable_one.indicator (hf_w hS))

/-- Measurability of `compositeNormalFormKernel`. -/
theorem measurable_compositeNormalFormKernel {m₀ m' n q : ℕ} [NeZero q] (s : ℝ) (hs : 0 < s) :
    Measurable (compositeNormalFormKernel (m₀ := m₀) (m' := m') (n := n) (q := q) s hs) := by
  let prefixA : (Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle) → Fin m₀ → Fin n → ZMod q :=
    fun samples i ↦ (samples (Fin.castAdd m' i)).1
  have hprefixA : Measurable prefixA :=
    measurable_pi_iff.mpr fun _ ↦ measurable_fst.comp (measurable_pi_apply _)
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have hsum (samples) : compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs samples S =
      ∑ A₀, if prefixA samples = A₀ then kernelBranch s hs A₀ samples S else 0 := by
    rw [Finset.sum_ite_eq]
    simp [compositeNormalFormKernel, kernelBranch, prefixA, unitCircleRep, normalFormSample]
  simp_rw [hsum]
  exact Finset.measurable_sum _ fun A₀ _ ↦
    Measurable.ite (hprefixA (measurableSet_singleton A₀))
      (measurable_kernelBranch s hs A₀ S hS) measurable_const

/-- Pushing any probability distribution through `compositeNormalFormKernel` yields a probability
measure. -/
instance isProbabilityMeasure_bind_compositeNormalFormKernel {m₀ m' n q : ℕ}
    (μ : Measure (Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle))
    [IsProbabilityMeasure μ] [NeZero q] (s : ℝ) (hs : 0 < s) :
    IsProbabilityMeasure (μ.bind (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs)) :=
  ⟨by rw [Measure.bind_apply MeasurableSet.univ
        (measurable_compositeNormalFormKernel s hs).aemeasurable]; simp⟩

/-- `lweSecretMixture m' q secretPMF α` is a probability measure for every `secretPMF` and
`α : ℝ`. -/
instance isProbabilityMeasure_lweSecretMixture (m' q : ℕ) [NeZero q] {n : ℕ}
    (secretPMF : PMF (Fin n → ZMod q)) (α : ℝ) :
    IsProbabilityMeasure (lweSecretMixture m' q secretPMF α) :=
  ⟨by rw [lweSecretMixture, Measure.bind_apply MeasurableSet.univ
        (measurable_of_countable _).aemeasurable]; simp⟩

private lemma bind_pi_prefix_suffix_sum {m₀ m' n q : ℕ} [NeZero q] {β Y : Type*}
    [MeasurableSpace β] [MeasurableSpace Y]
    (ν₀ : Measure β) [IsProbabilityMeasure ν₀]
    (ψ : (Fin n → ZMod q) → β → UnitAddCircle) (hψ : ∀ a, Measurable (ψ a))
    (K : (Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle) → Measure Y) (hK : Measurable K) :
    let μ₀ := ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod ν₀).map
      fun p ↦ (p.1, ψ p.1 p.2)
    (Measure.pi fun _ : Fin (m₀ + m') ↦ μ₀).bind K =
      ∑ A₀ : Fin m₀ → Fin n → ZMod q,
        ((Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹) •
          (((Measure.pi fun _ : Fin m₀ ↦ ν₀).prod (Measure.pi fun _ : Fin m' ↦ μ₀)).bind
            fun p ↦ K (Fin.append (fun i ↦ (A₀ i, ψ (A₀ i) (p.1 i))) p.2)) := by
  intro μ₀
  have hφ : Measurable (fun p : (Fin n → ZMod q) × β ↦ (p.1, ψ p.1 p.2)) :=
    measurable_fst.prodMk (measurable_from_prod_countable_right hψ)
  let eAP := (MeasurableEquiv.arrowProdEquivProdArrow (Fin n → ZMod q) β (Fin m₀)).symm
  have hpre_pi : Measure.pi (fun _ : Fin m₀ ↦ μ₀) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toMeasure.prod
        (Measure.pi fun _ : Fin m₀ ↦ ν₀)).map fun p i ↦ (p.1 i, ψ (p.1 i) (p.2 i)) := by
    rw [← Measure.pi_map_pi fun _ ↦ hφ.aemeasurable,
      (measurePreserving_arrowProdEquivProdArrow (Fin n → ZMod q) β (Fin m₀)
        (fun _ ↦ _) (fun _ ↦ ν₀)).symm.map_eq.symm,
      ← Cslib.Probability.PMF.toMeasure_pi, Cslib.Probability.PMF.pi_uniformOfFintype]
    rw [Measure.map_map (g := fun x i ↦ ((x i).1, ψ (x i).1 (x i).2)) (f := ⇑eAP)
      (measurable_pi_iff.mpr fun i ↦ hφ.comp (measurable_pi_apply i)) eAP.measurable]
    rfl
  have hm_pre : Measurable fun p : (Fin m₀ → Fin n → ZMod q) × (Fin m₀ → β) ↦
      fun i ↦ (p.1 i, ψ (p.1 i) (p.2 i)) :=
    (measurable_pi_iff.mpr fun i ↦ hφ.comp (measurable_pi_apply i)).comp eAP.measurable
  have hm_tot : Measurable fun q : (Fin m₀ → Fin n → ZMod q) ×
      ((Fin m₀ → β) × (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) ↦
      Fin.append (fun i ↦ (q.1 i, ψ (q.1 i) (q.2.1 i))) q.2.2 :=
    measurable_append.comp ((hm_pre.prodMap measurable_id).comp
      MeasurableEquiv.prodAssoc.symm.measurable)
  have hcomp : Measure.pi (fun _ : Fin (m₀ + m') ↦ μ₀) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toMeasure.prod
        ((Measure.pi fun _ : Fin m₀ ↦ ν₀).prod (Measure.pi fun _ : Fin m' ↦ μ₀))).map
        fun q ↦ Fin.append (fun i ↦ (q.1 i, ψ (q.1 i) (q.2.1 i))) q.2.2 := by
    let μA := (Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toMeasure
    have hm_fin : Measurable fun x : ((Fin m₀ → Fin n → ZMod q) × (Fin m₀ → β)) ×
        (Fin m' → (Fin n → ZMod q) × UnitAddCircle) ↦
        Fin.append (fun i ↦ (x.1.1 i, ψ (x.1.1 i) (x.1.2 i))) x.2 :=
      measurable_append.comp (hm_pre.prodMap measurable_id)
    rw [map_split_pi μ₀, hpre_pi,
      Measure.map_map_prod_left _ _ hm_pre measurable_append]
    dsimp only
    rw [← (measurePreserving_prodAssoc μA (Measure.pi fun _ : Fin m₀ ↦ ν₀)
        (Measure.pi fun _ : Fin m' ↦ μ₀)).symm.map_eq,
      Measure.map_map hm_fin MeasurableEquiv.prodAssoc.symm.measurable]
    rfl
  rw [hcomp, Measure.bind_map hm_tot.aemeasurable hK.aemeasurable]
  exact bind_uniform_prod_eq_sum _ _ (hK.comp hm_tot)

private lemma sum_abort_and_good {m₀ n q : ℕ} [NeZero q] {α : Type*} [MeasurableSpace α]
    (μ : (Fin m₀ → Fin n → ZMod q) → Measure (Unit ⊕ α)) (μGood : Measure (Unit ⊕ α))
    (hNone : ∀ A₀, extractInvertibleSubmatrix m₀ n q A₀ = none → μ A₀ = Measure.dirac (Sum.inl ()))
    (hGood : ∀ A₀, ∀ idx, extractInvertibleSubmatrix m₀ n q A₀ = some idx → μ A₀ = μGood) :
    (∑ A₀ : Fin m₀ → Fin n → ZMod q,
        ((Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹) • μ A₀) =
      abortProb m₀ n q • Measure.dirac (Sum.inl ()) + (1 - abortProb m₀ n q) • μGood := by
  classical
  let w : ℝ≥0 := (Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹
  have hw : (w : ℝ≥0∞) = ((Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0∞))⁻¹ := by
    rw [ENNReal.coe_inv (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card _ : ℝ≥0) ≠ 0),
      ENNReal.coe_natCast]
  set bad := Finset.univ.filter fun A₀ : Fin m₀ → Fin n → ZMod q ↦
    extractInvertibleSubmatrix m₀ n q A₀ = none
  set good := Finset.univ.filter fun A₀ : Fin m₀ → Fin n → ZMod q ↦
    extractInvertibleSubmatrix m₀ n q A₀ ≠ none
  have hab : abortProb m₀ n q =
      (bad.card : ℝ≥0∞) * (Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0∞)⁻¹ := by
    rw [abortProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
    congr 2
  have h1 : ∑ A₀ ∈ bad, w • μ A₀ = abortProb m₀ n q • Measure.dirac (Sum.inl ()) := by
    rw [Finset.sum_congr rfl fun A₀ h ↦ congrArg (w • ·) (hNone A₀ (Finset.mem_filter.mp h).2),
      Finset.sum_const, ← smul_assoc, nsmul_eq_mul]
    ext S hS
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
    push_cast
    rw [hab, hw]
  have h2 : ∑ A₀ ∈ good, w • μ A₀ = (1 - abortProb m₀ n q) • μGood := by
    have hcomp : good.card + bad.card = Fintype.card (Fin m₀ → Fin n → ZMod q) := by
      rw [← Finset.card_univ, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hsum : (good.card : ℝ≥0∞) * w + abortProb m₀ n q = 1 := by
      rw [hab, hw, ← add_mul, ← Nat.cast_add, hcomp,
        ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
    have hab_le : abortProb m₀ n q ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_le_one _ _
    rw [Finset.sum_congr rfl fun A₀ h ↦ by
        obtain ⟨idx, hi⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp h).2
        exact congrArg (w • ·) (hGood A₀ idx hi),
      Finset.sum_const, ← smul_assoc, nsmul_eq_mul]
    ext S hS
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
    push_cast
    rw [ENNReal.eq_sub_of_add_eq (hab_le.trans_lt ENNReal.one_lt_top).ne hsum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun A₀ ↦ extractInvertibleSubmatrix m₀ n q A₀ = none), h1, h2]

private lemma unif_good_branch_eq {m₀ m' n q : ℕ} [NeZero q] (s : ℝ) (hs : 0 < s)
    (A₀ : Fin m₀ → Fin n → ZMod q) {idx : Fin n → Fin m₀}
    (hsome : extractInvertibleSubmatrix m₀ n q A₀ = some idx) :
    (((Measure.pi fun _ : Fin m₀ ↦ (volume : Measure UnitAddCircle)).prod
        (Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q)).bind
      fun p ↦ compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs
        (Fin.append (fun i ↦ (A₀ i, p.1 i)) p.2)) =
      (Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q).map Sum.inr := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of fun i ↦ A₀ (idx i)
  have hAbar : IsUnit Abar.det := (isUnit_det_of_extractInvertibleSubmatrix A₀ hsome).2.2
  have hκ : Measurable fun b₀ : Fin m₀ → UnitAddCircle ↦
      (ZLattice.discreteGaussian (gridLattice n q) s hs
        (WithLp.toLp 2 fun i ↦ unitCircleRep (b₀ (idx i)))).toMeasure :=
    (measurable_discreteGaussian_toMeasure _ s hs).comp <|
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ measurable_unitCircleRep.comp (measurable_pi_apply (idx i)))
  have hbr (p : (Fin m₀ → UnitAddCircle) × (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) :
      compositeNormalFormKernel s hs (Fin.append (fun i ↦ (A₀ i, p.1 i)) p.2) =
        (ZLattice.discreteGaussian (gridLattice n q) s hs
          (WithLp.toLp 2 fun i ↦ unitCircleRep (p.1 (idx i)))).toMeasure.map
          fun w ↦ Sum.inr fun j ↦ normalFormSample Abar (gridMod q w.val) (p.2 j) := by
    simp [compositeNormalFormKernel, Abar, hsome, unitCircleRep, normalFormSample]
  simp_rw [hbr]
  rw [bind_prod_map_kernel _ _ _ hκ
    (fun (w : ↥(gridLattice n q)) (r : Fin m' → (Fin n → ZMod q) × UnitAddCircle) ↦
      Sum.inr fun j ↦ normalFormSample Abar (gridMod q w.val) (r j))
    fun _ ↦ measurable_inr.comp (measurable_pi_iff.mpr fun _ ↦
      (measurable_normalFormSample _ _).comp (measurable_pi_apply _))]
  simp_rw [map_pi_normalFormSample, map_normalFormSample_unif hAbar, Measure.bind_const]
  rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]
  simp

/-- Idealized (`noncomputable`) distributional uniform-preservation step toward `#16720`
(after [BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.12, pp. 7–8; uniform case without a
concrete Gaussian sampler or `IsPPT`/runtime certificate): conditioned on non-abort, pushing
uniform samples through `compositeNormalFormKernel` yields
`Measure.pi (fun _ ↦ unifTorusMeasure n q)`. -/
theorem bind_compositeNormalFormKernel_unif {m₀ m' n q : ℕ} [NeZero q] (s : ℝ) (hs : 0 < s) :
    (Measure.pi fun _ : Fin (m₀ + m') ↦ unifTorusMeasure n q).bind
        (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs) =
      abortProb m₀ n q • Measure.dirac (Sum.inl ()) +
        (1 - abortProb m₀ n q) •
          (Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q).map Sum.inr := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  have hsum := bind_pi_prefix_suffix_sum (m₀ := m₀) (m' := m') (n := n) (q := q)
    (volume : Measure UnitAddCircle) (fun _ u ↦ u) (fun _ ↦ measurable_id)
    (compositeNormalFormKernel s hs) (measurable_compositeNormalFormKernel s hs)
  rw [show ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod
      (volume : Measure UnitAddCircle)).map (fun p ↦ (p.1, p.2)) = unifTorusMeasure n q by
    exact Measure.map_id] at hsum
  rw [hsum]
  refine sum_abort_and_good _ _ (fun A₀ hnone ↦ ?_) (fun A₀ _ ↦ unif_good_branch_eq s hs A₀)
  simp_rw [compositeNormalFormKernel_append_none s hs hnone, Measure.bind_const, measure_univ,
    one_smul]

private lemma torusLWEMeasure_eq_map_real {n q : ℕ} [NeZero q] (secret : Fin n → ZMod q)
    (α : ℝ) :
    torusLWEMeasure q secret α =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod
        (gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal))).map
          fun p ↦ (p.1, ↑(((∑ i : Fin n, (p.1 i).val * (secret i).val : ℕ) : ℝ) / q) +
            (p.2 : UnitAddCircle)) := by
  let ψ (p : (Fin n → ZMod q) × UnitAddCircle) :=
    (p.1, ↑(((∑ i : Fin n, (p.1 i).val * (secret i).val : ℕ) : ℝ) / q) + p.2)
  have hψ : Measurable ψ := measurable_fst.prodMk <| ((measurable_of_countable
    (f := fun a : Fin n → ZMod q ↦
      (↑(((∑ i : Fin n, (a i).val * (secret i).val : ℕ) : ℝ) / q) : UnitAddCircle))).comp
        measurable_fst).add measurable_snd
  have hmk : Measurable (fun x : ℝ ↦ (x : UnitAddCircle)) := (AddCircle.continuous_mk' 1).measurable
  dsimp only [torusLWEMeasure, torusGaussian]
  rw [Measure.map_map_prod_right _ _ hmk hψ]

private lemma compositeNormalFormKernel_lwe_branch_eq {m₀ m' n q : ℕ} [NeZero q]
    (secret : Fin n → ZMod q) (s : ℝ) (hs : 0 < s)
    (A₀ : Fin m₀ → Fin n → ZMod q) {idx : Fin n → Fin m₀}
    (hsome : extractInvertibleSubmatrix m₀ n q A₀ = some idx)
    (p : (Fin m₀ → ℝ) × (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) :
    let ψ (a : Fin n → ZMod q) (e : ℝ) : UnitAddCircle :=
      ↑(((∑ i : Fin n, (a i).val * (secret i).val : ℕ) : ℝ) / q) + (e : UnitAddCircle)
    let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of fun i ↦ A₀ (idx i)
    compositeNormalFormKernel s hs (Fin.append (fun i ↦ (A₀ i, ψ (A₀ i) (p.1 i))) p.2) =
      (ZLattice.discreteGaussian (gridLattice n q) s hs
          (WithLp.toLp 2 fun i ↦ p.1 (idx i))).toMeasure.map
        fun w' ↦ Sum.inr fun j ↦
          normalFormSample Abar (gridMod q w'.val + Abar *ᵥ secret) (p.2 j) := by
  intro ψ Abar
  let r (i : Fin n) : ℝ := ((∑ j, (Abar i j).val * (secret j).val : ℕ) : ℝ) / q + p.1 (idx i)
  let shiftVec (i : Fin n) : ℤ := ((∑ j, (Abar i j).val * (secret j).val : ℕ) : ℤ) +
    q * (exists_int_unitCircleRep_coe (r i)).choose
  let shift : ↥(gridLattice n q) :=
    ⟨fracVecLin q shiftVec, (ModulusSwitch.mem_gridLattice_iff (q := q) _).mpr ⟨shiftVec, rfl⟩⟩
  have hc_eq : WithLp.toLp 2 (fun i ↦ ↑(AddCircle.measurableEquivIco 1 0 (ψ (A₀ (idx i))
      (p.1 (idx i))))) = (WithLp.toLp 2 fun i ↦ p.1 (idx i)) + shift.val := by
    ext i
    simp only [ψ, ← AddCircle.coe_add]
    change unitCircleRep ↑(r i) = _
    rw [(exists_int_unitCircleRep_coe (r i)).choose_spec]
    simp only [shift, fracVecLin, shiftVec, r, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.smul_apply, smul_eq_mul, toVecℤ, Abar, Matrix.of_apply]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne q)]
    ring
  have hfst : (fun i : Fin m₀ ↦ (Fin.append (fun j ↦ (A₀ j, ψ (A₀ j) (p.1 j))) p.2
      (Fin.castAdd m' i)).1) = A₀ := funext fun _ ↦ by simp
  simp_rw [compositeNormalFormKernel, hfst, hsome, Fin.append_left, Fin.append_right]
  rw [hc_eq, ← ZLattice.map_add_discreteGaussian _ s hs _ shift,
    ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  refine congrArg (Measure.map · _) (funext fun w' ↦ ?_)
  obtain ⟨u, hu⟩ := (ModulusSwitch.mem_gridLattice_iff (q := q) w'.val).mp w'.property
  have hmod : gridMod q (w'.val + fracVecLin q shiftVec) = gridMod q w'.val + Abar *ᵥ secret := by
    rw [hu, ← map_add, gridMod_fracVecLin, gridMod_fracVecLin]
    exact funext fun i ↦ by simp [shiftVec, Matrix.mulVec, dotProduct]
  simp [shift, hmod, Abar, normalFormSample]

private lemma torusLWEMeasure_neg {n q : ℕ} [NeZero q] (secret : Fin n → ZMod q) (α : ℝ) :
    torusLWEMeasure q secret (-α) = torusLWEMeasure q secret α := by
  simp [torusLWEMeasure, torusGaussian]

private lemma lweSecretMixture_neg {m' n q : ℕ} [NeZero q]
    (secretPMF : PMF (Fin n → ZMod q)) (α : ℝ) :
    lweSecretMixture m' q secretPMF (-α) = lweSecretMixture m' q secretPMF α := by
  simp [lweSecretMixture, torusLWEMeasure_neg]

private lemma pi_dirac_zero (m₀ : ℕ) :
    (Measure.pi fun _ : Fin m₀ ↦ Measure.dirac (0 : ℝ)) = Measure.dirac 0 := by
  refine Measure.pi_eq fun t ht ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi ht)]
  by_cases hmem : (0 : Fin m₀ → ℝ) ∈ Set.univ.pi t
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    symm
    exact Finset.prod_eq_one fun i _ ↦ by
      have hi : (0 : ℝ) ∈ t i := hmem i (Set.mem_univ i)
      simp [Measure.dirac_apply' _ (ht i), hi]
  · rw [Set.indicator_of_notMem hmem]
    obtain ⟨i, hi⟩ := not_forall.mp (mt Set.mem_univ_pi.mpr hmem)
    have hi0 : (0 : ℝ) ∉ t i := hi
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Measure.dirac_apply' _ (ht i), hi0])

private lemma lwe_bind_first_factor {m₀ n q : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (s : ℝ) (hs : 0 < s) (idx : Fin n → Fin m₀) (hidx : Function.Injective idx) :
    (Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).bind
      (fun e₀ ↦ (ZLattice.discreteGaussian (gridLattice n q) s hs
        (WithLp.toLp 2 fun i ↦ e₀ (idx i))).toMeasure) =
      if α = 0 then (ZLattice.discreteGaussian (gridLattice n q) s hs 0).toMeasure
      else gaussianAddDiscreteMeasure (gridLattice n q) α s hs := by
  have hproj : Measurable fun e₀ : Fin m₀ → ℝ ↦ fun i : Fin n ↦ e₀ (idx i) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hm : Measurable fun e₀ : Fin m₀ → ℝ ↦ WithLp.toLp 2 fun i : Fin n ↦ e₀ (idx i) :=
    (PiLp.continuous_toLp 2 _).measurable.comp hproj
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.toNNReal_zero, gaussianReal_zero_var, pi_dirac_zero]
    exact (Measure.dirac_bind ((measurable_discreteGaussian_toMeasure _ s hs).comp hm) 0).trans rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα_pos.ne', ← Measure.bind_map hm.aemeasurable
        (measurable_discreteGaussian_toMeasure _ s hs).aemeasurable]
    exact congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) ↦
        μ.bind fun x ↦ (ZLattice.discreteGaussian _ s hs x).toMeasure) <|
      (Measure.map_map (PiLp.continuous_toLp 2 _).measurable hproj).symm.trans <| by
        rw [map_proj_injective_pi _ hidx, ← continuousGaussianMeasure_eq_map_toLp n hα_pos]

private lemma lwe_good_branch_eq {m₀ m' n q : ℕ} [NeZero q] (secret : Fin n → ZMod q)
    {α s : ℝ} (hα : 0 ≤ α) (hs : 0 < s)
    (A₀ : Fin m₀ → Fin n → ZMod q) {idx : Fin n → Fin m₀}
    (hsome : extractInvertibleSubmatrix m₀ n q A₀ = some idx) :
    let ψ (a : Fin n → ZMod q) (e : ℝ) : UnitAddCircle :=
      ↑(((∑ i : Fin n, (a i).val * (secret i).val : ℕ) : ℝ) / q) + (e : UnitAddCircle)
    let μL : Measure (gridLattice n q) :=
      if α = 0 then (ZLattice.discreteGaussian (gridLattice n q) s hs 0).toMeasure
      else gaussianAddDiscreteMeasure (gridLattice n q) α s hs
    (((Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).prod
        (Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q secret α)).bind
      fun p ↦ compositeNormalFormKernel s hs
        (Fin.append (fun i ↦ (A₀ i, ψ (A₀ i) (p.1 i))) p.2)) =
      μL.bind fun w' ↦ (Measure.pi fun _ : Fin m' ↦
        torusLWEMeasure q (gridMod q w'.val) α).map Sum.inr := by
  intro ψ μL
  have ⟨_, hidx, hAbar⟩ := isUnit_det_of_extractInvertibleSubmatrix A₀ hsome
  let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of fun i ↦ A₀ (idx i)
  have hκ : Measurable fun e₀ : Fin m₀ → ℝ ↦
      (ZLattice.discreteGaussian (gridLattice n q) s hs
        (WithLp.toLp 2 fun i ↦ e₀ (idx i))).toMeasure :=
    (measurable_discreteGaussian_toMeasure _ s hs).comp <|
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  rw [funext <| compositeNormalFormKernel_lwe_branch_eq secret s hs A₀ hsome,
    bind_prod_map_kernel _ _ _ hκ
      (fun (w' : ↥(gridLattice n q)) (r : Fin m' → (Fin n → ZMod q) × UnitAddCircle) ↦
        Sum.inr fun j ↦ normalFormSample Abar (gridMod q w'.val + Abar *ᵥ secret) (r j))
      (fun _ ↦ measurable_inr.comp (measurable_pi_iff.mpr fun _ ↦
        (measurable_normalFormSample _ _).comp (measurable_pi_apply _))),
    lwe_bind_first_factor hα s hs idx hidx]
  exact congrArg (Measure.bind _) (funext fun w' ↦ by
    rw [map_pi_normalFormSample, map_normalFormSample_torusLWEMeasure hAbar secret])

/-- Rewrite the output of `compositeNormalFormKernel` on torus-LWE inputs as an abort/success
mixture. -/
private lemma lwe_bind_branch_eq {m₀ m' n q : ℕ} [NeZero q]
    (secret : Fin n → ZMod q) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 < s) :
    let μL : Measure (gridLattice n q) :=
      if α = 0 then (ZLattice.discreteGaussian (gridLattice n q) s hs 0).toMeasure
      else gaussianAddDiscreteMeasure (gridLattice n q) α s hs
    (Measure.pi fun _ : Fin (m₀ + m') ↦ torusLWEMeasure q secret α).bind
        (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs) =
      abortProb m₀ n q • Measure.dirac (Sum.inl ()) +
        (1 - abortProb m₀ n q) • (μL.bind fun w' ↦
          (Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q (gridMod q w'.val) α).map Sum.inr) := by
  let ψ (a : Fin n → ZMod q) (e : ℝ) : UnitAddCircle :=
    ↑(((∑ i : Fin n, (a i).val * (secret i).val : ℕ) : ℝ) / q) + (e : UnitAddCircle)
  have hsum := bind_pi_prefix_suffix_sum (m₀ := m₀) (m' := m') (n := n) (q := q)
    (gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)) ψ
    (fun _ ↦ measurable_const.add (AddCircle.continuous_mk' 1).measurable)
    (compositeNormalFormKernel s hs) (measurable_compositeNormalFormKernel s hs)
  rw [← torusLWEMeasure_eq_map_real secret α] at hsum
  rw [hsum]
  refine sum_abort_and_good _ _ (fun A₀ hnone ↦ ?_)
    (fun A₀ _ ↦ lwe_good_branch_eq secret hα hs A₀)
  simp_rw [compositeNormalFormKernel_append_none s hs hnone, Measure.bind_const, measure_univ,
    one_smul]

private lemma discreteGaussian_width_eq {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
    (h : s₁ = s₂) (c : EuclideanSpace ℝ (Fin n)) :
    ZLattice.discreteGaussian L s₁ h₁ c = ZLattice.discreteGaussian L s₂ h₂ c := by
  subst h
  rfl

/-- Idealized (`noncomputable`) distributional normal-form step toward `#16720` (after
[BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.12, pp. 7–8; fixed-secret LWE case without a
concrete sampler, `IsPPT`/runtime certificate, or asymptotic `DecisionLWE` game): running
`compositeNormalFormKernel` on `m₀ + m'` torus-LWE samples with arbitrary fixed secret `secret`
and any noise width `α : ℝ` produces an output within Mathlib full-L¹ total variation distance
`(1 - abortProb) * (4 * ε)` of the mixture that aborts with probability `abortProb` and
otherwise outputs `m'` LWE samples with secret distributed as `D_{ℤⁿ, q √(α² + s²)} mod q`
(sharper by a factor of `4` than BLPRS13's `16 * ε` bound, matching its `ε < 1 / 2`
nontriviality threshold). -/
theorem tvDist_bind_compositeNormalFormKernel_lwe_le {m₀ m' n q : ℕ} [NeZero q]
    (secret : Fin n → ZMod q) (α s ε : ℝ)
    (hs : 0 < s) (hε : 0 < ε)
    (hη : ZLattice.smoothingParameter (gridLattice n q) ε ≤ s) :
    let hσ : 0 < (q : ℝ) * √(α ^ 2 + s ^ 2) :=
      mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) (Real.sqrt_pos.mpr (by positivity))
    let νIdeal : Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) :=
      abortProb m₀ n q • Measure.dirac (Sum.inl ()) +
        (1 - abortProb m₀ n q) •
          (lweSecretMixture m' q
            (normalFormSecretPMF n q ((q : ℝ) * √(α ^ 2 + s ^ 2)) hσ) α).map Sum.inr
    tvDist ((Measure.pi fun _ : Fin (m₀ + m') ↦ torusLWEMeasure q secret α).bind
        (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs)) νIdeal ≤
      (1 - (abortProb m₀ n q).toReal) * (4 * ε) := by
  wlog hα : 0 ≤ α generalizing α
  · simpa only [neg_sq, torusLWEMeasure_neg, lweSecretMixture_neg] using
      this (-α) (neg_nonneg.mpr (le_of_not_ge hα))
  intro hσ νIdeal
  let L := gridLattice n q
  have _ : IsZLattice ℝ L := isZLattice_gridLattice (NeZero.pos q)
  have hβ : 0 < √(α ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  let μL : Measure L :=
    if α = 0 then (ZLattice.discreteGaussian L s hs 0).toMeasure
    else gaussianAddDiscreteMeasure L α s hs
  let κ : L → Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) := fun w' ↦
    (Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q (gridMod q w'.val) α).map Sum.inr
  have hId : (lweSecretMixture m' q
      (normalFormSecretPMF n q ((q : ℝ) * √(α ^ 2 + s ^ 2)) hσ) α).map Sum.inr =
      (ZLattice.discreteGaussian L √(α ^ 2 + s ^ 2) hβ 0).toMeasure.bind κ := by
    rw [lweSecretMixture, ← map_gridMod_discreteGaussian_gridLattice √(α ^ 2 + s ^ 2) hβ,
      ← PMF.toMeasure_map _ _ (measurable_of_countable _),
      Measure.map_bind (measurable_of_countable _).aemeasurable measurable_inr.aemeasurable,
      Measure.bind_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aemeasurable]
  let c : ℝ≥0 := (1 - abortProb m₀ n q).toNNReal
  have hc_coe : (c : ℝ≥0∞) = 1 - abortProb m₀ n q :=
    ENNReal.coe_toNNReal (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have hle : abortProb m₀ n q ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_le_one _ _
  have hc_real : (c : ℝ) = 1 - (abortProb m₀ n q).toReal := by
    change (1 - abortProb m₀ n q).toReal = 1 - (abortProb m₀ n q).toReal
    ennreal_to_real
  have _ : IsProbabilityMeasure μL := by
    dsimp only [μL]
    split_ifs with h0
    · infer_instance
    · exact isProbabilityMeasure_gaussianAddDiscreteMeasure L α s
        (lt_of_le_of_ne hα (Ne.symm h0)) hs
  have hbind (ν : Measure L) [IsProbabilityMeasure ν] : IsProbabilityMeasure (ν.bind κ) :=
    MeasureTheory.isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
      (.of_forall fun _ ↦ inferInstance)
  have _ := hbind μL
  have _ := hbind (ZLattice.discreteGaussian L √(α ^ 2 + s ^ 2) hβ 0).toMeasure
  have _ : IsFiniteMeasure (abortProb m₀ n q •
      Measure.dirac (Sum.inl () : Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle))) :=
    ⟨by simp [hle.trans_lt ENNReal.one_lt_top]⟩
  have hμL_tv : tvDist μL (ZLattice.discreteGaussian L √(α ^ 2 + s ^ 2) hβ 0).toMeasure ≤
      4 * ε := by
    dsimp only [μL]
    split_ifs with h0
    · rw [discreteGaussian_width_eq L hβ hs (by simp [h0, hs.le]), tvDist_self]
      positivity
    · exact tvDist_gaussianAddDiscreteMeasure_le L α s ε
        (lt_of_le_of_ne hα (Ne.symm h0)) hs hε hη
  rw [lwe_bind_branch_eq secret hα hs]
  dsimp only [νIdeal]
  rw [hId, ← hc_coe]
  change tvDist (_ + c • μL.bind κ) (_ + c • _) ≤ _
  refine (tvDist_add_le _ _ _ _).trans ?_
  rw [tvDist_self, zero_add, tvDist_nnreal_smul, hc_real]
  exact mul_le_mul_of_nonneg_left
    ((tvDist_bind_left_le _ _ κ (measurable_of_countable _)).trans hμL_tv)
    (hc_real ▸ c.coe_nonneg)

/-- Idealized (`noncomputable`) distributional step toward `#16720` (after
[BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.12, p. 8; self-parameter specialization
`s = α` with `0 < α` of `tvDist_bind_compositeNormalFormKernel_lwe_le`, without a concrete
sampler or `IsPPT`/runtime certificate), yielding secret law `D_{ℤⁿ, √2 q α} mod q`. -/
theorem tvDist_bind_compositeNormalFormKernel_lwe_self_le {m₀ m' n q : ℕ} [NeZero q]
    (secret : Fin n → ZMod q) (α ε : ℝ)
    (hα : 0 < α) (hε : 0 < ε)
    (hη : ZLattice.smoothingParameter (gridLattice n q) ε ≤ α) :
    let hσ : 0 < √2 * (q : ℝ) * α :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num))
        (Nat.cast_pos.mpr (NeZero.pos q))) hα
    let νIdeal : Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) :=
      abortProb m₀ n q • Measure.dirac (Sum.inl ()) +
        (1 - abortProb m₀ n q) •
          (lweSecretMixture m' q
            (normalFormSecretPMF n q (√2 * (q : ℝ) * α) hσ) α).map Sum.inr
    tvDist ((Measure.pi fun _ : Fin (m₀ + m') ↦ torusLWEMeasure q secret α).bind
        (compositeNormalFormKernel (m₀ := m₀) (m' := m') α hα)) νIdeal ≤
      (1 - (abortProb m₀ n q).toReal) * (4 * ε) := by
  simpa only [normalFormSecretPMF_self_eq hα] using
    tvDist_bind_compositeNormalFormKernel_lwe_le (m₀ := m₀) (m' := m') secret α α ε hα hε hη

private lemma isProbabilityMeasure_abortMixture {m₀ n q : ℕ} [NeZero q] {α : Type*}
    [MeasurableSpace α] (M : Measure α) [IsProbabilityMeasure M] :
    IsProbabilityMeasure
      (abortProb m₀ n q • Measure.dirac (Sum.inl ()) + (1 - abortProb m₀ n q) • M.map Sum.inr) := by
  have hle : abortProb m₀ n q ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_le_one _ _
  exact ⟨by simp [add_tsub_cancel_of_le hle]⟩

private lemma integral_abort_good_mixture {m₀ m' n q : ℕ} [NeZero q]
    (D : (Fin m' → (Fin n → ZMod q) × UnitAddCircle) → ℝ)
    (hD_meas : Measurable D) (hD01 : ∀ y, D y ∈ Set.Icc (0 : ℝ) 1)
    (M : Measure (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure M] :
    ∫ o, Sum.elim (fun _ : Unit ↦ (0 : ℝ)) D o ∂(abortProb m₀ n q • Measure.dirac (Sum.inl ()) +
        (1 - abortProb m₀ n q) • M.map Sum.inr) =
      (1 - (abortProb m₀ n q).toReal) * ∫ y, D y ∂M := by
  let D_opt := Sum.elim (fun _ : Unit ↦ (0 : ℝ)) D
  have hD_opt_meas : Measurable D_opt := measurable_const.sumElim hD_meas
  have hint (ρ : Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)))
      [IsProbabilityMeasure ρ] : Integrable D_opt ρ :=
    Integrable.of_bound hD_opt_meas.aestronglyMeasurable 1 <| ae_of_all ρ fun o ↦ by
      cases o with
      | inl _ => simp [D_opt]
      | inr y =>
          rw [show D_opt (Sum.inr y) = D y from rfl, Real.norm_eq_abs, abs_of_nonneg (hD01 y).1]
          exact (hD01 y).2
  have hle : abortProb m₀ n q ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_le_one _ _
  rw [integral_add_measure ((hint _).smul_measure (hle.trans_lt ENNReal.one_lt_top).ne)
      ((hint _).smul_measure (tsub_le_self.trans_lt ENNReal.one_lt_top).ne),
    integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hD_opt_meas.stronglyMeasurable,
    integral_map measurable_inr.aemeasurable hD_opt_meas.aestronglyMeasurable]
  simp only [D_opt, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_zero, zero_add]
  ennreal_to_real

/-- Idealized (`noncomputable`) information-theoretic distinguishing-advantage step toward
`#16720` (after [BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.12, pp. 7–8; over an
arbitrary measurable distinguisher and `compositeNormalFormKernel` without a concrete sampler,
`IsPPT`/runtime certificate, or asymptotic reduction): for any measurable `[0, 1]`-valued
distinguisher `D` against `lweSecretMixture` (`D_{ℤⁿ, q √(α² + s²)} mod q`) vs uniform and any
noise width `α : ℝ`, running `D` on non-abort outputs (`0` on abort) preserves advantage up to
`(|advNormal| - 2 * ε) / 4` (sharper than BLPRS13's `(|advNormal| - 8 * ε) / 4`). -/
theorem distinguishing_advantage_compositeNormalFormKernel {m₀ m' n q : ℕ} [NeZero q]
    (hq : 25 ≤ q) (hm₀ : blprsPrefixLen n q ≤ m₀)
    (secret : Fin n → ZMod q) (α s ε : ℝ)
    (hs : 0 < s) (hε : 0 < ε)
    (hη : ZLattice.smoothingParameter (gridLattice n q) ε ≤ s)
    (D : (Fin m' → (Fin n → ZMod q) × UnitAddCircle) → ℝ)
    (hD_meas : Measurable D) (hD01 : ∀ y, D y ∈ Set.Icc 0 1) :
    let hσ : 0 < (q : ℝ) * √(α ^ 2 + s ^ 2) :=
      mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) (Real.sqrt_pos.mpr (by positivity))
    let μTarget := lweSecretMixture m' q
      (normalFormSecretPMF n q ((q : ℝ) * √(α ^ 2 + s ^ 2)) hσ) α
    let μUnif' := Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q
    let D_opt : Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle) → ℝ :=
      Sum.elim (fun _ ↦ 0) D
    (|∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'| - 2 * ε) / 4 ≤
      |∫ o, D_opt o ∂((Measure.pi fun _ : Fin (m₀ + m') ↦ torusLWEMeasure q secret α).bind
          (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs)) -
        ∫ o, D_opt o ∂((Measure.pi fun _ : Fin (m₀ + m') ↦ unifTorusMeasure n q).bind
          (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs))| := by
  intro hσ μTarget μUnif' D_opt
  set p := (abortProb m₀ n q).toReal
  have hp_le : p ≤ 3 / 4 := prob_extractInvertibleSubmatrix_default_fail_le_three_fourths hq hm₀
  let νIdeal := abortProb m₀ n q • Measure.dirac (Sum.inl ()) +
    (1 - abortProb m₀ n q) • μTarget.map Sum.inr
  let μLWE_red := (Measure.pi fun _ : Fin (m₀ + m') ↦ torusLWEMeasure q secret α).bind
    (compositeNormalFormKernel s hs)
  have _ : IsProbabilityMeasure νIdeal := isProbabilityMeasure_abortMixture μTarget
  have hD_opt_01 (o) : D_opt o ∈ Set.Icc (0 : ℝ) 1 := by
    cases o with | inl _ => simp [D_opt] | inr y => exact hD01 y
  have htv_int : |∫ o, D_opt o ∂μLWE_red - ∫ o, D_opt o ∂νIdeal| ≤ (1 - p) * (2 * ε) := by
    have h1 := abs_integral_sub_le_tvDist_div_two μLWE_red νIdeal
      (measurable_const.sumElim hD_meas) hD_opt_01
    have h2 := tvDist_bind_compositeNormalFormKernel_lwe_le (m₀ := m₀) (m' := m')
      secret α s ε hs hε hη
    linarith
  have hUnif_int : ∫ o, D_opt o ∂((Measure.pi fun _ : Fin (m₀ + m') ↦ unifTorusMeasure n q).bind
      (compositeNormalFormKernel s hs)) = (1 - p) * ∫ y, D y ∂μUnif' := by
    rw [bind_compositeNormalFormKernel_unif]
    exact integral_abort_good_mixture D hD_meas hD01 μUnif'
  have hId_int : ∫ o, D_opt o ∂νIdeal = (1 - p) * ∫ y, D y ∂μTarget :=
    integral_abort_good_mixture D hD_meas hD01 μTarget
  have htri := abs_sub_le (∫ o, D_opt o ∂νIdeal) (∫ o, D_opt o ∂μLWE_red)
    (∫ o, D_opt o ∂((Measure.pi fun _ : Fin (m₀ + m') ↦ unifTorusMeasure n q).bind
      (compositeNormalFormKernel s hs)))
  rw [abs_sub_comm (∫ o, D_opt o ∂νIdeal) (∫ o, D_opt o ∂μLWE_red)] at htri
  have heq : |∫ o, D_opt o ∂νIdeal - ∫ o, D_opt o ∂((Measure.pi fun _ : Fin (m₀ + m') ↦
        unifTorusMeasure n q).bind (compositeNormalFormKernel s hs))| =
      (1 - p) * |∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'| := by
    rw [hId_int, hUnif_int, ← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
  by_cases hadv : 2 * ε ≤ |∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'|
  · nlinarith
  · exact (by linarith : (|∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'| - 2 * ε) / 4 ≤ 0).trans
      (abs_nonneg _)

/-- Idealized (`noncomputable`) information-theoretic distinguishing-advantage step toward
`#16720` (after [BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.12, p. 8; self-parameter
specialization `s = α` with `0 < α` of `distinguishing_advantage_compositeNormalFormKernel`,
without a concrete sampler or `IsPPT`/runtime certificate). -/
theorem distinguishing_advantage_compositeNormalFormKernel_self {m₀ m' n q : ℕ} [NeZero q]
    (hq : 25 ≤ q) (hm₀ : blprsPrefixLen n q ≤ m₀)
    (secret : Fin n → ZMod q) (α ε : ℝ)
    (hα : 0 < α) (hε : 0 < ε)
    (hη : ZLattice.smoothingParameter (gridLattice n q) ε ≤ α)
    (D : (Fin m' → (Fin n → ZMod q) × UnitAddCircle) → ℝ)
    (hD_meas : Measurable D) (hD01 : ∀ y, D y ∈ Set.Icc 0 1) :
    let hσ : 0 < √2 * (q : ℝ) * α :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num))
        (Nat.cast_pos.mpr (NeZero.pos q))) hα
    let μTarget := lweSecretMixture m' q
      (normalFormSecretPMF n q (√2 * (q : ℝ) * α) hσ) α
    let μUnif' := Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q
    let D_opt : Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle) → ℝ :=
      Sum.elim (fun _ ↦ 0) D
    (|∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'| - 2 * ε) / 4 ≤
      |∫ o, D_opt o ∂((Measure.pi fun _ : Fin (m₀ + m') ↦ torusLWEMeasure q secret α).bind
          (compositeNormalFormKernel (m₀ := m₀) (m' := m') α hα)) -
        ∫ o, D_opt o ∂((Measure.pi fun _ : Fin (m₀ + m') ↦ unifTorusMeasure n q).bind
          (compositeNormalFormKernel (m₀ := m₀) (m' := m') α hα))| := by
  simpa only [normalFormSecretPMF_self_eq hα] using
    distinguishing_advantage_compositeNormalFormKernel (m₀ := m₀) (m' := m') hq hm₀
      secret α α ε hα hε hη D hD_meas hD01

section Examples

private lemma blprsPrefixLen_2_30_le : blprsPrefixLen 2 30 ≤ 40 := by
  have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog30 : Real.log 30 < 4 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr <| by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    nlinarith [pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 4 ≠ 0)]
  have hloglog : Real.log (Real.log 30) < 2 :=
    (Real.log_lt_iff_lt_exp (Real.log_pos (by norm_num))).mpr <| by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
      nlinarith [pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 2 ≠ 0)]
  have hm2 : blprsPrefixM₂ 30 ≤ 8 := Nat.ceil_le.mpr (by norm_num; linarith)
  simp only [blprsPrefixLen, blprsPrefixM₁]
  omega

private example (m' : ℕ) (secret : Fin 2 → ZMod 30) (α s : ℝ) (hs : 0 < s)
    (hη : Real.sqrt (Real.log (4 * 65) / Real.pi) / 30 ≤ s)
    (D : (Fin m' → (Fin 2 → ZMod 30) × UnitAddCircle) → ℝ)
    (hD_meas : Measurable D) (hD01 : ∀ y, D y ∈ Set.Icc 0 1) :
    let hσ : 0 < (30 : ℝ) * √(α ^ 2 + s ^ 2) :=
      mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    let μTarget := lweSecretMixture m' 30
      (normalFormSecretPMF 2 30 ((30 : ℝ) * √(α ^ 2 + s ^ 2)) hσ) α
    let μUnif' := Measure.pi fun _ : Fin m' ↦ unifTorusMeasure 2 30
    let D_opt : Unit ⊕ (Fin m' → (Fin 2 → ZMod 30) × UnitAddCircle) → ℝ :=
      Sum.elim (fun _ ↦ 0) D
    (|∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'| - 1 / 32) / 4 ≤
      |∫ o, D_opt o ∂((Measure.pi fun _ : Fin (40 + m') ↦ torusLWEMeasure 30 secret α).bind
          (compositeNormalFormKernel (m₀ := 40) (m' := m') s hs)) -
        ∫ o, D_opt o ∂((Measure.pi fun _ : Fin (40 + m') ↦ unifTorusMeasure 2 30).bind
          (compositeNormalFormKernel (m₀ := 40) (m' := m') s hs))| := by
  have hsm := (smoothingParameter_gridLattice_le 2 30 (ε := 1 / 64) (by norm_num)).trans
    (by convert hη using 3; norm_num)
  simpa only [show (2 : ℝ) * (1 / 64) = 1 / 32 by norm_num, Nat.cast_ofNat] using
    distinguishing_advantage_compositeNormalFormKernel (m₀ := 40) (m' := m') (n := 2) (q := 30)
      (by norm_num) blprsPrefixLen_2_30_le secret α s (1 / 64) hs
      (by norm_num) hsm D hD_meas hD01

end Examples

end CompositeNormalFormKernelAndTheorem

end Cslib.Crypto.LWE.CompositeNormalForm
