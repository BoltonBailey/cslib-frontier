/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Expect
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Probability.PMF.RealExpect

/-!
# Real expectation and measure bridges on probabilistic programs

Finite branching ensures finite support even for programs with infinite output types.
Signed scores therefore admit linear expectation (`expectReal`), the tower law, factorization on
independent coordinates (`expectReal_pi_coord`, `expectReal_pi_two_coords`), and direct Bochner /
Lebesgue integral and `ProbabilityMeasure` bridges (`integral_toMeasure_eval`,
`lintegral_toMeasure_eval`, `measureReal_toMeasure_eval`, `toProbabilityMeasure_eval_apply`)
without summability hypotheses on the score.

## Main definitions

* `Cslib.ProbComp.expectReal`: signed real expectation of a closed probabilistic program.

## Main results

* `Cslib.OracleComp.toMeasure_evalWith_bind`: `OracleComp.evalWith` measure-level bind bridge.
* `Cslib.ProbComp.lintegral_toMeasure_eval`, `Cslib.ProbComp.integrable_toMeasure_eval`,
  `Cslib.ProbComp.integral_toMeasure_eval`, `Cslib.ProbComp.measureReal_toMeasure_eval`,
  `Cslib.ProbComp.toProbabilityMeasure_eval_apply`: `ProbComp` Bochner/Lebesgue and
  `ProbabilityMeasure` bridges.
* `Cslib.ProbComp.expectReal_eq_tsum`, `Cslib.ProbComp.expectReal_eq_finset_sum`,
  `Cslib.ProbComp.expectReal_bind`, `Cslib.ProbComp.expectReal_pi_prod`,
  `Cslib.ProbComp.expectReal_pi_coord`, `Cslib.ProbComp.expectReal_pi_two_coords`: evaluation,
  linearity, tower law, and independent-coordinate expectation identities.
-/

public section

namespace Cslib

open MeasureTheory
open scoped ENNReal BigOperators

namespace OracleComp

universe u v w

/-- The measure induced by `OracleComp.evalWith` on a bind equals the measure-level bind whenever
the continuation kernel is measurable. -/
theorem toMeasure_evalWith_bind {ι : Type u} {spec : OracleSpec.{u, v} ι} {α β : Type w}
    [MeasurableSpace α] [MeasurableSpace β] (h : (q : ι) → PMF (spec q))
    (p : OracleComp spec α) (k : α → OracleComp spec β)
    (hk : Measurable fun a => (evalWith h (k a)).toMeasure) :
    (evalWith h (p >>= k)).toMeasure =
      (evalWith h p).toMeasure.bind (fun a => (evalWith h (k a)).toMeasure) := by
  rw [evalWith_bind, Probability.PMF.toMeasure_bind _ _ hk]

end OracleComp

namespace ProbComp

/-- Lebesgue integration against `p.eval.toMeasure` equals `p.expect f`. -/
theorem lintegral_toMeasure_eval {α : Type} [MeasurableSpace α] (p : ProbComp α) {f : α → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ a, f a ∂p.eval.toMeasure = p.expect f :=
  PMF.lintegral_toMeasure p.eval hf

/-- Every function is integrable against `p.eval.toMeasure` when singletons are measurable,
because closed programs have finite support. -/
theorem integrable_toMeasure_eval {α E : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] (p : ProbComp α) (f : α → E) : Integrable f p.eval.toMeasure :=
  Probability.PMF.integrable_toMeasure_of_finite_support p.eval (eval_support_finite p) f

/-- The expected positive score minus the expected negative score. Both expectations are
finite because a closed program has finite support. -/
noncomputable def expectReal {α : Type} (p : ProbComp α) (f : α → ℝ) : ℝ :=
  (p.expect fun a => ENNReal.ofReal (f a)).toReal -
    (p.expect fun a => ENNReal.ofReal (-f a)).toReal

/-- Real expectation is the mass-weighted sum of the signed scores. -/
theorem expectReal_eq_tsum {α : Type} (p : ProbComp α) (f : α → ℝ) :
    p.expectReal f = ∑' a, (p.eval a).toReal * f a := by
  let _ : MeasurableSpace α := ⊤
  rw [expectReal, ← lintegral_toMeasure_eval p measurable_from_top,
    ← lintegral_toMeasure_eval p measurable_from_top,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_toMeasure_eval p f),
    Probability.PMF.integral_toMeasure_of_finite_support p.eval (eval_support_finite p) f]

/-- Bochner integration against `p.eval.toMeasure` agrees with `p.expectReal` on any measurable
space with measurable singletons. -/
@[simp, scoped grind =]
theorem integral_toMeasure_eval {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : ProbComp α) (f : α → ℝ) : ∫ a, f a ∂p.eval.toMeasure = p.expectReal f :=
  (Probability.PMF.integral_toMeasure_of_finite_support p.eval (eval_support_finite p) f).trans
    (expectReal_eq_tsum p f).symm

/-- The real-valued measure of a measurable event under `p.eval.toMeasure` equals the real
expectation of its indicator. -/
theorem measureReal_toMeasure_eval {α : Type} [MeasurableSpace α]
    (p : ProbComp α) {s : Set α} (hs : MeasurableSet s) :
    p.eval.toMeasure.real s = p.expectReal (s.indicator 1) := by
  rw [Probability.PMF.measureReal_toMeasure_apply p.eval hs]
  let _ : MeasurableSpace α := ⊤
  rw [← Probability.PMF.measureReal_toMeasure_eq_toOuterMeasure,
    ← integral_indicator_one (μ := p.eval.toMeasure) trivial, integral_toMeasure_eval]

/-- Evaluating `toProbabilityMeasure p.eval` on a measurable event equals the real expectation of
its indicator. -/
theorem toProbabilityMeasure_eval_apply {α : Type} [MeasurableSpace α]
    (p : ProbComp α) {s : Set α} (hs : MeasurableSet s) :
    (Probability.PMF.toProbabilityMeasure p.eval s : ℝ) = p.expectReal (s.indicator 1) := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn,
    Probability.PMF.toProbabilityMeasure_toMeasure, measureReal_toMeasure_eval p hs]

/-- A finite cover of the support suffices to compute real expectation. -/
theorem expectReal_eq_finset_sum {α : Type} (p : ProbComp α) (s : Finset α)
    (hs : ∀ a ∈ p.support, a ∈ s) (f : α → ℝ) :
    p.expectReal f = ∑ a ∈ s, (p.eval a).toReal * f a := by
  let _ : MeasurableSpace α := ⊤
  rw [← integral_toMeasure_eval]
  exact Probability.PMF.integral_toMeasure_finset p.eval
    (fun a ha => (PMF.apply_eq_zero_iff _ _).mpr fun h => ha (hs a (support_eval p ▸ h))) f

/-- Pointwise comparison of scores on the support bounds their expectations. -/
theorem expectReal_mono_on_support {α : Type} {p : ProbComp α} {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a ≤ g a) : p.expectReal f ≤ p.expectReal g := by
  let _ : MeasurableSpace α := ⊤
  simp only [← integral_toMeasure_eval]
  exact integral_mono_ae (integrable_toMeasure_eval p f) (integrable_toMeasure_eval p g)
    ((Probability.PMF.ae_mem_support p.eval).mono fun a ha => h a (support_eval p ▸ ha))

/-- Real expectation depends on the scores at possible outputs. -/
theorem expectReal_congr_on_support {α : Type} {p : ProbComp α} {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a = g a) : p.expectReal f = p.expectReal g :=
  le_antisymm (expectReal_mono_on_support fun a ha => (h a ha).le)
    (expectReal_mono_on_support fun a ha => (h a ha).ge)

/-- Real expectation distributes over pointwise subtraction. -/
theorem expectReal_sub {α : Type} (p : ProbComp α) (f g : α → ℝ) :
    p.expectReal (fun a => f a - g a) = p.expectReal f - p.expectReal g := by
  let _ : MeasurableSpace α := ⊤
  grind [integral_sub (integrable_toMeasure_eval p f) (integrable_toMeasure_eval p g)]

/-- A real scalar can be moved outside the expectation. -/
theorem expectReal_mul_left {α : Type} (p : ProbComp α) (c : ℝ) (f : α → ℝ) :
    p.expectReal (fun a => c * f a) = c * p.expectReal f := by
  let _ : MeasurableSpace α := ⊤
  grind [integral_const_mul (μ := p.eval.toMeasure) c f]

/-- For a score finite on the support, the real and nonnegative expectations agree. -/
theorem expectReal_toReal {α : Type} (p : ProbComp α) (g : α → ℝ≥0∞)
    (h : ∀ a ∈ p.support, g a ≠ ⊤) :
    p.expectReal (fun a => (g a).toReal) = (p.expect g).toReal := by
  let _ : MeasurableSpace α := ⊤
  rw [← integral_toMeasure_eval, ← lintegral_toMeasure_eval p measurable_from_top]
  exact integral_toReal measurable_from_top.aemeasurable
    ((Probability.PMF.ae_mem_support p.eval).mono fun a ha => (h a (support_eval p ▸ ha)).lt_top)

/-- Average the conditional real expectations to evaluate a probabilistic bind. -/
theorem expectReal_bind {α β : Type} (p : ProbComp α) (k : α → ProbComp β) (f : β → ℝ) :
    (p >>= k).expectReal f = p.expectReal (fun a => (k a).expectReal f) := by
  simp only [expectReal_eq_tsum, eval_bind]
  exact Probability.PMF.tsum_bind_toReal_mul p.eval (eval_support_finite p)
    (fun a => (k a).eval) (fun a _ => eval_support_finite (k a)) f

/-- A deterministic postprocessing map composes into the score function. -/
theorem expectReal_map {α β : Type} (p : ProbComp α) (f : α → β) (g : β → ℝ) :
    (f <$> p).expectReal g = p.expectReal (fun a => g (f a)) := by
  simp only [expectReal, expect_map]

/-- The expectation of a point mass is its score. -/
theorem expectReal_pure {α : Type} (a : α) (f : α → ℝ) :
    (pure a : ProbComp α).expectReal f = f a := by
  let _ : MeasurableSpace α := ⊤
  rw [← integral_toMeasure_eval, eval_pure, PMF.toMeasure_pure, integral_dirac]

/-- Constant scores have the same expectation under every output law. -/
theorem expectReal_const {α : Type} (p : ProbComp α) (c : ℝ) :
    p.expectReal (fun _ => c) = c := by
  let _ : MeasurableSpace α := ⊤
  simp only [← integral_toMeasure_eval, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- An indicator score that never holds on the support has zero real expectation. -/
theorem expectReal_indicator_eq_zero {α : Type} {p : ProbComp α} {P : α → Prop}
    [DecidablePred P] (h : ∀ a ∈ p.support, ¬ P a) :
    p.expectReal (fun a => if P a then 1 else 0) = 0 :=
  (expectReal_congr_on_support fun a ha => ite_eq_right (h a ha)).trans (expectReal_const p 0)

/-- A product of coordinate scores on independent draws has the product expectation. -/
theorem expectReal_pi_prod :
    ∀ {k : ℕ} {α : Fin k → Type} (programs : ∀ i, ProbComp (α i)) (score : ∀ i, α i → ℝ),
      expectReal (OracleComp.pi programs) (fun values => ∏ i, score i (values i)) =
        ∏ i, (programs i).expectReal (score i)
  | 0, _, _, _ => by simp [expectReal_pure]
  | k + 1, α, programs, score => by
    simp only [OracleComp.pi_succ, expectReal_bind, expectReal_map, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, expectReal_mul_left,
      expectReal_pi_prod (fun j => programs j.succ) (fun j => score j.succ)]
    simp_rw [mul_comm ((programs 0).expectReal _), ← expectReal_mul_left, mul_comm]

/-- A score depending on one coordinate of independent draws has its coordinate expectation. -/
theorem expectReal_pi_coord {n : ℕ} {α : Fin n → Type} (programs : ∀ i, ProbComp (α i))
    (i : Fin n) (score : α i → ℝ) :
    expectReal (OracleComp.pi programs) (fun v => score (v i)) = (programs i).expectReal score := by
  rw [← expectReal_map]
  simp only [expectReal, expect, eval_map, eval_pi_eq_piFin, Probability.PMF.piFin_map_eval]

/-- The product of scores on two distinct independent coordinates has the product expectation. -/
theorem expectReal_pi_two_coords {n : ℕ} {α : Fin n → Type}
    (programs : ∀ i, ProbComp (α i)) {j1 j2 : Fin n} (hne : j1 ≠ j2)
    (f1 : α j1 → ℝ) (f2 : α j2 → ℝ) :
    expectReal (OracleComp.pi programs) (fun v => f1 (v j1) * f2 (v j2)) =
      (programs j1).expectReal f1 * (programs j2).expectReal f2 := by
  let sc : ∀ i, α i → ℝ := fun i a =>
    if h1 : i = j1 then f1 (h1 ▸ a) else if h2 : i = j2 then f2 (h2 ▸ a) else 1
  have hmul (g : Fin n → ℝ) (hg : ∀ i, i ≠ j1 ∧ i ≠ j2 → g i = 1) : ∏ i, g i = g j1 * g j2 :=
    Finset.prod_eq_mul j1 j2 hne (fun i _ h => hg i h) (by simp) (by simp)
  have hprod : (fun v : ∀ i, α i => ∏ i, sc i (v i)) = fun v => f1 (v j1) * f2 (v j2) :=
    funext fun v => by
      simpa only [sc, dite_true, hne.symm, dite_false] using
        hmul (fun i => sc i (v i)) fun i ⟨a, b⟩ => by simp [sc, a, b]
  simpa only [hprod, hmul (fun i => (programs i).expectReal (sc i)) fun i ⟨a, b⟩ => by
      simp [sc, a, b, expectReal_const], sc, dite_true, hne.symm, dite_false] using
    expectReal_pi_prod programs sc

/-- Real expectation distributes over pointwise addition. -/
theorem expectReal_add {α : Type} (p : ProbComp α) (f g : α → ℝ) :
    p.expectReal (fun a => f a + g a) = p.expectReal f + p.expectReal g := by
  let _ : MeasurableSpace α := ⊤
  grind [integral_add (integrable_toMeasure_eval p f) (integrable_toMeasure_eval p g)]

/-- Real expectation commutes with finite sums. -/
theorem expectReal_sum {α ι : Type} (p : ProbComp α) (s : Finset ι) (f : ι → α → ℝ) :
    p.expectReal (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, p.expectReal (f i) := by
  let _ : MeasurableSpace α := ⊤
  grind [integral_finsetSum s fun i _ => integrable_toMeasure_eval p (f i)]

/-- Nonnegative scores on the support have the same real and nonnegative expectations. -/
theorem ofReal_expectReal {α : Type} (p : ProbComp α) (f : α → ℝ)
    (hf : ∀ a ∈ p.support, 0 ≤ f a) :
    ENNReal.ofReal (p.expectReal f) = p.expect (fun a => ENNReal.ofReal (f a)) := by
  let _ : MeasurableSpace α := ⊤
  rw [← integral_toMeasure_eval, ← lintegral_toMeasure_eval p measurable_from_top]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_toMeasure_eval p f)
    ((Probability.PMF.ae_mem_support p.eval).mono fun a ha => hf a (support_eval p ▸ ha))

end ProbComp

end Cslib
