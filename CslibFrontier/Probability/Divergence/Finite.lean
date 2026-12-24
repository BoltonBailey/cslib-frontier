/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.FDivergence.Basic
public import CslibFrontier.Probability.PMF.RealExpect
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Divergence.Mixture
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.InformationTheory.KullbackLeibler.ChainRule

/-!
# The Kullback–Leibler divergence of finite distributions in real form

For distributions `p` and `q` on a finite type, `efDiv InformationTheory.klFun ⊤ p q` is the
Kullback–Leibler divergence `klDiv p.toMeasure q.toMeasure`
(`Cslib.Probability.PMF.klDiv_toMeasure_eq_efDiv`), with no measurable structure to choose. It
is finite exactly when the support of `p` is contained in that of `q`, and then its real value is
the expected log-likelihood ratio. This file states, for such nested supports, the chain rule for
two-step experiments, the variational (Donsker–Varadhan) bound and the bound by the largest
likelihood ratio.

## Main results

* `Cslib.Probability.PMF.toReal_efDiv_klFun`: the divergence as an expectation.
* `Cslib.Probability.PMF.toReal_efDiv_klFun_map_le`: data processing.
* `Cslib.Probability.PMF.toReal_efDiv_klFun_bind_pair`: the chain rule.
* `Cslib.Probability.PMF.expect_log_le_toReal_efDiv_klFun_add_log`: the variational bound, for a
  function that may vanish outside the support of `p`.
* `Cslib.Probability.PMF.toReal_efDiv_klFun_le_log_expect`: the divergence is at most the logarithm
  of the mean likelihood ratio (Jensen's inequality).
* `Cslib.Probability.PMF.toReal_efDiv_klFun_le_log`: a likelihood ratio bounded by `C` gives a
  divergence of at most `log C`.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], Theorem 2.5.3
  (chain rule for relative entropy; here derived from Mathlib's measure-theoretic chain rule)
-/

public section

namespace Cslib.Probability.PMF

open InformationTheory Finset MeasureTheory ProbabilityTheory

variable {α β : Type*} {p q : PMF α}

/-- The divergence of distributions with nested supports is the expected log-likelihood ratio. -/
theorem toReal_efDiv_klFun [Fintype α] (h : p.support ⊆ q.support) :
    (efDiv klFun ⊤ p q).toReal = expect p fun a => Real.log ((p a).toReal / (q a).toReal) := by
  let _ : MeasurableSpace α := ⊤
  rw [← klDiv_toMeasure_eq_efDiv, toReal_klDiv_toMeasure h, expect]

/-- The divergence is finite exactly when the support of `p` is contained in that of `q`. -/
private theorem efDiv_klFun_ne_top_iff [Finite α] :
    efDiv klFun ⊤ p q ≠ ⊤ ↔ p.support ⊆ q.support := by
  let _ : MeasurableSpace α := ⊤
  rw [← klDiv_toMeasure_eq_efDiv]
  exact klDiv_toMeasure_ne_top_iff

/-- **Data processing** in real form: applying a function to both distributions does not
increase the divergence. -/
theorem toReal_efDiv_klFun_map_le [Finite α] (h : p.support ⊆ q.support) (f : α → β) :
    (efDiv klFun ⊤ (p.map f) (q.map f)).toReal ≤ (efDiv klFun ⊤ p q).toReal :=
  ENNReal.toReal_mono (efDiv_klFun_ne_top_iff.2 h) (by
    simpa only [PMF.bind_pure_comp] using efDiv_bind_le isFDivGen_klFun p q (PMF.pure ∘ f))

/-- **The chain rule** for two-step experiments: the divergence of the pairs is that of the first
steps plus the mean divergence of the second steps. This is Mathlib's
`InformationTheory.klDiv_compProd_eq_add`, with the conditional term averaged by
`Cslib.Probability.klDiv_compProd_right_eq_lintegral`. -/
theorem toReal_efDiv_klFun_bind_pair [Fintype α] [Finite β] {K L : α → PMF β}
    (h : p.support ⊆ q.support)
    (hK : ∀ a ∈ p.support, (K a).support ⊆ (L a).support) :
    (efDiv klFun ⊤ (p.bind fun a => (K a).map (a, ·)) (q.bind fun a => (L a).map (a, ·))).toReal =
      (efDiv klFun ⊤ p q).toReal + expect p fun a => (efDiv klFun ⊤ (K a) (L a)).toReal := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have := Fintype.ofFinite β
  let kernel (M : α → PMF β) : Kernel α β := Kernel.ofFunOfCountable fun a => (M a).toMeasure
  have markov (M : α → PMF β) : IsMarkovKernel (kernel M) := ⟨fun a => by
    change IsProbabilityMeasure (M a).toMeasure
    infer_instance⟩
  have := markov K
  have := markov L
  have joint (r : PMF α) (M : α → PMF β) :
      (r.bind fun a => (M a).map (a, ·)).toMeasure = r.toMeasure ⊗ₘ kernel M := by
    refine Measure.ext_of_singleton fun ⟨a, b⟩ => ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bind_map_prodMk_apply,
      ← Set.singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton a)
        (measurableSet_singleton b), lintegral_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
    exact (mul_comm _ _).trans
      (congrArg (· * r a) (PMF.toMeasure_apply_singleton (M a) b (measurableSet_singleton b)).symm)
  have term (a : α) : p a * efDiv klFun ⊤ (K a) (L a) ≠ ⊤ := by
    by_cases ha : a ∈ p.support
    · exact ENNReal.mul_ne_top (p.apply_ne_top a) (efDiv_klFun_ne_top_iff.2 (hK a ha))
    · rw [(p.apply_eq_zero_iff a).2 ha, zero_mul]
      exact ENNReal.zero_ne_top
  have conditional : (∫⁻ a, klDiv (kernel K a) (kernel L a) ∂p.toMeasure) =
      ∑ a, p a * efDiv klFun ⊤ (K a) (L a) := by
    rw [lintegral_fintype]
    refine sum_congr rfl fun a _ => ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
    exact (mul_comm _ _).trans (congrArg (p a * ·) (klDiv_toMeasure_eq_efDiv (K a) (L a)))
  have chain : efDiv klFun ⊤ (p.bind fun a => (K a).map (a, ·))
      (q.bind fun a => (L a).map (a, ·)) =
        efDiv klFun ⊤ p q + ∑ a, p a * efDiv klFun ⊤ (K a) (L a) := by
    rw [← klDiv_toMeasure_eq_efDiv, joint, joint, klDiv_compProd_eq_add,
      klDiv_compProd_right_eq_lintegral, conditional, klDiv_toMeasure_eq_efDiv]
  have := efDiv_klFun_ne_top_iff.2 h
  rw [chain]
  ennreal_to_real
  rfl

/-- **The variational bound** (Donsker–Varadhan, Gibbs): for `u` nonnegative on the support of `q`
and positive on the support of `p`, the mean of `log u` under `p` is at most the divergence plus the
logarithm of the mean of `u` under `q`. -/
theorem expect_log_le_toReal_efDiv_klFun_add_log [Fintype α] (h : p.support ⊆ q.support)
    {u : α → ℝ}
    (nonneg : ∀ a ∈ q.support, 0 ≤ u a) (pos : ∀ a ∈ p.support, 0 < u a) :
    (expect p fun a => Real.log (u a)) ≤ (efDiv klFun ⊤ p q).toReal + Real.log (expect q u) := by
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  have Z : 0 < expect q u := (mul_pos (toReal_apply_pos _ (h ha₀)) (pos a₀ ha₀)).trans_le
    (toReal_mul_le_expect q nonneg a₀)
  have tangent : ∀ a ∈ p.support, Real.log (u a) ≤ Real.log ((p a).toReal / (q a).toReal) +
      Real.log (expect q u) + ((q a).toReal / (p a).toReal * u a / expect q u - 1) := by
    intro a ha
    have r := div_pos (toReal_apply_pos _ (h ha)) (toReal_apply_pos _ ha)
    have flip : Real.log ((q a).toReal / (p a).toReal) = -Real.log ((p a).toReal / (q a).toReal) :=
      by rw [← Real.log_inv, inv_div]
    have := Real.log_le_sub_one_of_pos (div_pos (mul_pos r (pos a ha)) Z)
    rw [Real.log_div (mul_pos r (pos a ha)).ne' Z.ne', Real.log_mul r.ne' (pos a ha).ne', flip]
      at this
    linarith
  -- Without its support, `q` carries less of `u`.
  have reweighted : (expect p fun a => (q a).toReal / (p a).toReal * u a) ≤ expect q u :=
    sum_le_sum fun a _ => by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p a)) with zero | hp
      · rw [← zero, zero_mul]
        by_cases ha : a ∈ q.support
        · exact mul_nonneg ENNReal.toReal_nonneg (nonneg a ha)
        · simp [(q.apply_eq_zero_iff a).2 ha]
      · rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
  have sum : expect p _ ≤ expect p _ := sum_toReal_mul_mono_support p tangent
  rw [expect_add, expect_add, expect_sub, expect_const, expect_const, ← toReal_efDiv_klFun h]
    at sum
  have : (expect p fun a => (q a).toReal / (p a).toReal * u a / expect q u) ≤ 1 := by
    simp only [div_eq_mul_inv _ (expect q u), expect_mul_const]
    rw [← div_eq_mul_inv, div_le_one Z]
    exact reweighted
  linarith

/-- **Jensen's inequality** for the divergence: it is at most the logarithm of the mean likelihood
ratio. -/
theorem toReal_efDiv_klFun_le_log_expect [Fintype α] (h : p.support ⊆ q.support) :
    (efDiv klFun ⊤ p q).toReal ≤ Real.log (expect p fun a => (p a).toReal / (q a).toReal) := by
  rw [toReal_efDiv_klFun h]
  exact expect_comp_le_of_concaveOn strictConcaveOn_log_Ioi.concaveOn p fun a ha =>
    div_pos (toReal_apply_pos _ ha) (toReal_apply_pos _ (h ha))

/-- A likelihood ratio bounded by `C` keeps the support inside that of `q`. -/
private theorem support_subset_of_toReal_le_mul {C : ℝ} (h : ∀ a, (p a).toReal ≤ C * (q a).toReal) :
    p.support ⊆ q.support := fun a ha => (q.mem_support_iff a).2 fun zero => by
  have := h a
  rw [zero, ENNReal.toReal_zero, mul_zero] at this
  exact (toReal_apply_pos _ ha).not_ge this

/-- A likelihood ratio bounded by `C` gives a divergence of at most `log C`. -/
theorem toReal_efDiv_klFun_le_log [Finite α] {C : ℝ} (h : ∀ a, (p a).toReal ≤ C * (q a).toReal) :
    (efDiv klFun ⊤ p q).toReal ≤ Real.log C := by
  have := Fintype.ofFinite α
  have sub := support_subset_of_toReal_le_mul h
  rw [toReal_efDiv_klFun sub]
  exact sum_toReal_mul_le_of_support p fun a ha => Real.log_le_log
    (div_pos (toReal_apply_pos _ ha) (toReal_apply_pos _ (sub ha)))
    ((div_le_iff₀ (toReal_apply_pos _ (sub ha))).2 (h a))

end Cslib.Probability.PMF
