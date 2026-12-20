/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.LossMinimization.RLM
public import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Foundations.Probability.AzumaPi
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# High-probability uniform stability bounds

A learning rule `A : (Fin m → Z) → W` is *uniformly stable* at rate `β` (in the replace-one
sense) for a loss `ℓ : W → Z → ℝ` if replacing any single training example in any sample changes
the loss of the output on every example by at most `β`:
`|ℓ (A (Function.update S i z')) z - ℓ (A S) z| ≤ β`.

In [BousquetElisseeff2002, Definition 6], uniform stability `β_loo` is stated using leave-one-out
deletion `S^{\i}` in place of replacement `S^{(i)}`. Since `S` and `S^{(i)}` both reduce to
`S^{\i}` upon deleting coordinate `i`, the triangle inequality gives replace-one uniform stability
at rate `β ≤ 2 β_loo`, so every `2 β_loo` in [BousquetElisseeff2002, Theorem 12] corresponds to
`β` here.

## Generalization and concentration

When the loss of `A S` takes values in `[a, b]` and `m > 0`, replacing one example changes the
true risk by at most `β` and the empirical risk by at most `β + (b - a) / m`, so the
generalization gap `L_D(A S) - L_S(A S)` has bounded differences `2 β + (b - a) / m`
(`IsUniformlyStable.hasBoundedDifferences_trueRisk_sub_empiricalRisk`). Its expectation is at most
`β` via `integral_trueRisk_sub_empiricalRisk` and `IsUniformlyStable.isReplaceOneStable`. Applying
McDiarmid's bounded-differences inequality [McDiarmid1989, Lemma 1.2]
(`Cslib.Probability.hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi`) yields the
replace-one form of [BousquetElisseeff2002, Theorem 12]: for `m > 0` and `δ ∈ (0, 1]`, with
probability at least `1 - δ` over an i.i.d. sample `S`,

  `L_D(A S) ≤ L_S(A S) + β + (2 m β + (b - a)) √(ln (1 / δ) / (2 m))`

(`IsUniformlyStable.measureReal_trueRisk_sub_empiricalRisk_gt_le`).

Likewise, the true risk `S ↦ L_D(A S)` alone has bounded differences `β`
(`IsUniformlyStable.hasBoundedDifferences_trueRisk`) without requiring bounded losses, so it
concentrates above its expectation by at most `m β √(ln (1 / δ) / (2 m))` with probability at
least `1 - δ` (`IsUniformlyStable.measureReal_trueRisk_gt_le`).

## Regularized loss minimization

By `IsRLM.sub_le`, for `m > 0`, any RLM rule with a `σ`-strongly convex regularizer (`σ > 0`) and
convex `ρ`-Lipschitz losses is uniformly stable at rate `2 ρ² / (σ m)` (`IsRLM.isUniformlyStable`),
and Tikhonov RLM with regularizer `r ‖w‖²` (`r > 0`) is uniformly stable at rate `ρ² / (r m)`
(`IsRLM.isUniformlyStable_tikhonov`). Substituting this rate into Theorem 12 yields the empirical
generalization bound combining [BousquetElisseeff2002, Theorems 12 and 22] (Section 5.2.2,
Examples 1 and 3, with `ρ` playing the role of `σ κ`, `r` playing `λ`, and `b - a` playing `M`):

  `L_D(A S) ≤ L_S(A S) + ρ² / (r m) + (2 ρ² / r + (b - a)) √(ln (1 / δ) / (2 m))`

(`IsRLM.measureReal_trueRisk_sub_empiricalRisk_tikhonov_gt_le`). Combining the true-risk
concentration bound with the in-expectation oracle inequality `IsRLM.integral_trueRisk_le` gives a
high-probability excess-risk bound against every comparator `u ∈ K` with integrable loss (without
requiring bounded losses):

  `L_D(A S) ≤ L_D(u) + r ‖u‖² + ρ² / (r m) + (ρ² / r) √(ln (1 / δ) / (2 m))`

(`IsRLM.measureReal_trueRisk_tikhonov_gt_le`).

## Main definitions

* `Cslib.MachineLearning.IsUniformlyStable`: replace-one uniform stability at rate `β`.

## Main results

* `Cslib.MachineLearning.IsUniformlyStable.isReplaceOneStable`: uniform stability implies
  on-average replace-one stability at the same rate.
* `Cslib.MachineLearning.IsRLM.isUniformlyStable`,
  `Cslib.MachineLearning.IsRLM.isUniformlyStable_tikhonov`: strongly convex RLM and Tikhonov RLM
  are uniformly stable at rates `2 ρ² / (σ m)` and `ρ² / (r m)`.
* `Cslib.MachineLearning.IsUniformlyStable.hasBoundedDifferences_trueRisk`,
  `Cslib.MachineLearning.IsUniformlyStable.hasBoundedDifferences_trueRisk_sub_empiricalRisk`:
  bounded differences of the true risk and the generalization gap.
* `Cslib.MachineLearning.IsUniformlyStable.measureReal_trueRisk_gt_le`: high-probability
  concentration of the true risk of a uniformly stable rule above its mean.
* `Cslib.MachineLearning.IsUniformlyStable.measureReal_trueRisk_sub_empiricalRisk_gt_le`:
  high-probability generalization bound for uniformly stable rules
  [BousquetElisseeff2002, Theorem 12].
* `Cslib.MachineLearning.IsRLM.measureReal_trueRisk_sub_empiricalRisk_tikhonov_gt_le`:
  high-probability generalization bound for Tikhonov RLM combining
  [BousquetElisseeff2002, Theorems 12 and 22] (Section 5.2.2, Examples 1 and 3).
* `Cslib.MachineLearning.IsRLM.measureReal_trueRisk_tikhonov_gt_le`: high-probability excess-risk
  bound for Tikhonov RLM against any comparator with integrable loss.

## References

* [O. Bousquet, A. Elisseeff, *Stability and Generalization*][BousquetElisseeff2002],
  Definition 6, Theorem 12, Theorem 22, and Section 5.2.2 (Examples 1 and 3)
* [C. McDiarmid, *On the method of bounded differences*][McDiarmid1989], Lemma 1.2
-/

public section

open MeasureTheory ProbabilityTheory Real Finset Cslib.Probability
open Cslib.ForMathlib (strongConvexOn_mul_norm_sq)
open scoped BigOperators NNReal

namespace Cslib.MachineLearning

variable {W E Z : Type*}

/-! ### Uniform stability -/

/-- A learning rule `A` on `m` examples is **uniformly stable at rate `β`** (in the replace-one
sense) for the loss `ℓ` if replacing any single example in any sample changes the loss of the
output on every example by at most `β`:
`|ℓ (A (Function.update S i z')) z - ℓ (A S) z| ≤ β`.

In [BousquetElisseeff2002, Definition 6], uniform stability `β_loo` is defined via leave-one-out
deletion `S^{\i}` rather than replacement `S^{(i)}`. By the triangle inequality through `S^{\i}`,
leave-one-out uniform stability at rate `β_loo` implies replace-one uniform stability at rate
`β ≤ 2 β_loo`. -/
def IsUniformlyStable (ℓ : W → Z → ℝ) {m : ℕ} (A : (Fin m → Z) → W) (β : ℝ) : Prop :=
  ∀ (S : Fin m → Z) (i : Fin m) (z' z : Z), |ℓ (A (Function.update S i z')) z - ℓ (A S) z| ≤ β

theorem isUniformlyStable_iff (ℓ : W → Z → ℝ) {m : ℕ} (A : (Fin m → Z) → W) (β : ℝ) :
    IsUniformlyStable ℓ A β ↔
      ∀ (S : Fin m → Z) (i : Fin m) (z' z : Z),
        |ℓ (A (Function.update S i z')) z - ℓ (A S) z| ≤ β := by
  rw [IsUniformlyStable]

/-- Uniform stability at a rate implies uniform stability at every larger rate. -/
theorem IsUniformlyStable.mono {ℓ : W → Z → ℝ} {m : ℕ} {A : (Fin m → Z) → W} {β β' : ℝ}
    (hA : IsUniformlyStable ℓ A β) (h : β ≤ β') : IsUniformlyStable ℓ A β' :=
  fun S i z' z => (hA S i z' z).trans h

/-- Uniform stability at a nonnegative rate `β` implies on-average replace-one stability at rate
`β`. -/
theorem IsUniformlyStable.isReplaceOneStable [MeasurableSpace Z] {ℓ : W → Z → ℝ} {m : ℕ}
    {A : (Fin m → Z) → W} {β : ℝ} (hβ : 0 ≤ β) (hA : IsUniformlyStable ℓ A β) :
    IsReplaceOneStable ℓ A β :=
  isReplaceOneStable_of_forall_le hβ fun S i z' z => (le_abs_self _).trans (hA S i z' z)

/-- **RLM rules with a strongly convex regularizer are uniformly stable**: if `R` is `σ`-strongly
convex on `K` with `σ > 0` and every loss is convex and `ρ`-Lipschitz on `K`, then replacing one
of `m > 0` examples changes the loss on every example by at most `2 ρ² / (σ m)`. -/
theorem IsRLM.isUniformlyStable [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : E → Z → ℝ}
    {R : E → ℝ} {K : Set E} {m : ℕ} (_hm : 0 < m) {A : (Fin m → Z) → E} (hA : IsRLM ℓ R K A)
    {σ : ℝ} (hσ : 0 < σ) (hR : StrongConvexOn K σ R) (hconv : ∀ z, ConvexOn ℝ K fun w => ℓ w z)
    {ρ : NNReal} (hlip : ∀ z, LipschitzOnWith ρ (fun w => ℓ w z) K) :
    IsUniformlyStable ℓ A (2 * ρ ^ 2 / (σ * m)) := by
  intro S i z' z
  rw [abs_sub_le_iff]
  refine ⟨hA.sub_le hσ hR hconv hlip S i z' z, ?_⟩
  simpa only [Function.update_idem, Function.update_eq_self] using
    hA.sub_le hσ hR hconv hlip (Function.update S i z') i (S i) z

/-- **Tikhonov RLM is uniformly stable** (replace-one counterpart of
[BousquetElisseeff2002, Theorem 22]): for the regularizer `r ‖w‖²` with `r > 0` on `K` and convex
`ρ`-Lipschitz losses, an RLM rule on `m > 0` examples is uniformly stable at rate `ρ² / (r m)`. -/
theorem IsRLM.isUniformlyStable_tikhonov [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℓ : E → Z → ℝ} {K : Set E} {m : ℕ} (hm : 0 < m) {r : ℝ} {A : (Fin m → Z) → E}
    (hA : IsRLM ℓ (fun w => r * ‖w‖ ^ 2) K A) (hr : 0 < r)
    (hconv : ∀ z, ConvexOn ℝ K fun w => ℓ w z) {ρ : NNReal}
    (hlip : ∀ z, LipschitzOnWith ρ (fun w => ℓ w z) K) :
    IsUniformlyStable ℓ A (ρ ^ 2 / (r * m)) := by
  intro S i z' z
  have h := hA.isUniformlyStable hm (σ := 2 * r) (by positivity)
    (strongConvexOn_mul_norm_sq (hconv z).1 r) hconv hlip S i z' z
  rwa [mul_assoc, mul_div_mul_left _ _ two_ne_zero] at h

/-! ### Bounded differences -/

section BoundedDifferences

variable [MeasurableSpace Z]

/-- Replacing one training example changes the true risk of a `β`-uniformly stable rule by at
most `β`, provided `ℓ (A S)` is `D`-integrable for every sample `S`. -/
theorem IsUniformlyStable.hasBoundedDifferences_trueRisk {ℓ : W → Z → ℝ} {m : ℕ}
    {A : (Fin m → Z) → W} {β : ℝ} (hA : IsUniformlyStable ℓ A β) (D : Measure Z)
    [IsProbabilityMeasure D] (hint : ∀ S, Integrable (ℓ (A S)) D) :
    HasBoundedDifferences (fun S => trueRisk ℓ D (A S)) (fun _ => β) := by
  intro S i z'
  dsimp only
  rw [trueRisk_def, trueRisk_def, ← integral_sub (hint _) (hint _), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ z, ‖ℓ (A (Function.update S i z')) z - ℓ (A S) z‖ ∂D
      ≤ ∫ _, β ∂D :=
        integral_mono ((hint _).sub (hint _)).norm (integrable_const β) fun z => by
          simpa only [Real.norm_eq_abs] using hA S i z' z
    _ = β := by simp

/-- Replacing one of `m > 0` training examples changes the generalization gap
`L_D(A S) - L_S(A S)` of a `β`-uniformly stable rule with loss values in `[a, b]` by at most
`2 β + (b - a) / m` (compare the proof of [BousquetElisseeff2002, Theorem 12]; splitting out
coordinate `i` saves `β / m`, while `2 β + (b - a) / m` yields the source's exact
`(2 m β + (b - a))` constant). -/
theorem IsUniformlyStable.hasBoundedDifferences_trueRisk_sub_empiricalRisk {ℓ : W → Z → ℝ}
    {m : ℕ} {A : (Fin m → Z) → W} {β : ℝ} (hA : IsUniformlyStable ℓ A β) (D : Measure Z)
    [IsProbabilityMeasure D] (hm : 0 < m) (hint : ∀ S, Integrable (ℓ (A S)) D) {a b : ℝ}
    (hab : ∀ S z, ℓ (A S) z ∈ Set.Icc a b) :
    HasBoundedDifferences (fun S => trueRisk ℓ D (A S) - empiricalRisk ℓ S (A S))
      (fun _ => 2 * β + (b - a) / m) := by
  intro S i z'
  dsimp only
  set S' := Function.update S i z'
  have htrue : |trueRisk ℓ D (A S') - trueRisk ℓ D (A S)| ≤ β :=
    hA.hasBoundedDifferences_trueRisk D hint S i z'
  have hemp₁ : |empiricalRisk ℓ S' (A S') - empiricalRisk ℓ S' (A S)| ≤ β := by
    rw [empiricalRisk_def, empiricalRisk_def, ← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans <|
      Finset.expect_le ⟨i, mem_univ i⟩ fun j _ => hA S i z' (S' j)
  have hemp₂ : |empiricalRisk ℓ S' (A S) - empiricalRisk ℓ S (A S)| ≤ (b - a) / m := by
    rw [empiricalRisk_update, add_sub_cancel_left, abs_div, Nat.abs_cast]
    gcongr
    rw [abs_sub_le_iff]
    exact ⟨by linarith [(hab S z').2, (hab S (S i)).1],
      by linarith [(hab S (S i)).2, (hab S z').1]⟩
  calc |(trueRisk ℓ D (A S') - empiricalRisk ℓ S' (A S')) -
          (trueRisk ℓ D (A S) - empiricalRisk ℓ S (A S))|
      = |(trueRisk ℓ D (A S') - trueRisk ℓ D (A S)) -
          ((empiricalRisk ℓ S' (A S') - empiricalRisk ℓ S' (A S)) +
            (empiricalRisk ℓ S' (A S) - empiricalRisk ℓ S (A S)))| := by ring_nf
    _ ≤ |trueRisk ℓ D (A S') - trueRisk ℓ D (A S)| +
          |(empiricalRisk ℓ S' (A S') - empiricalRisk ℓ S' (A S)) +
            (empiricalRisk ℓ S' (A S) - empiricalRisk ℓ S (A S))| := abs_sub _ _
    _ ≤ β + (β + (b - a) / m) :=
          add_le_add htrue ((abs_add_le _ _).trans (add_le_add hemp₁ hemp₂))
    _ = 2 * β + (b - a) / m := by ring

/-! ### High-probability generalization bounds -/

private theorem measurable_trueRisk_comp {ℓ : W → Z → ℝ} (D : Measure Z) [SFinite D] {m : ℕ}
    {A : (Fin m → Z) → W} (hmeas : Measurable fun p : (Fin m → Z) × Z => ℓ (A p.1) p.2) :
    Measurable fun S : Fin m → Z => trueRisk ℓ D (A S) := by
  simpa only [funext fun S => trueRisk_def ℓ D (A S)] using
    hmeas.stronglyMeasurable.integral_prod_right'.measurable

/-- One-sided confidence-`δ` McDiarmid tail bound for a measurable function on `Fin m → Z` with
constant bounded differences `c ≥ 0`. -/
private theorem measureReal_sub_integral_gt_le_of_const_boundedDifferences (D : Measure Z)
    [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m) {f : (Fin m → Z) → ℝ} (hf : Measurable f)
    {c : ℝ} (hc : 0 ≤ c) (hdiff : HasBoundedDifferences f fun _ => c)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin m => D).real
      {S | (∫ S', f S' ∂Measure.pi fun _ : Fin m => D) +
        (m * c) * √(log (1 / δ) / (2 * m)) < f S} ≤ δ := by
  let c₀ : ℝ≥0 := ⟨c, hc⟩
  have hsub := hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi (μ := fun _ : Fin m => D)
    (c := fun _ => c₀) hf hdiff
  refine le_trans (measureReal_mono fun S hS => ?_) (hsub.measure_sqrt_lt_le hδ hδ1)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : √(2 * ((∑ _ : Fin m, (c₀ / 2) ^ 2 : ℝ≥0) : ℝ) * log (1 / δ)) =
      (m * c) * √(log (1 / δ) / (2 * m)) := by
    rw [show (m * c) * √(log (1 / δ) / (2 * m)) = √((m * c) ^ 2 * (log (1 / δ) / (2 * m))) by
      rw [sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]]
    congr 1
    have hc0 : ((c₀ / 2 : ℝ≥0) : ℝ) = c / 2 := by
      rw [NNReal.coe_div, NNReal.coe_ofNat]
      rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, hc0]
    field_simp [hmR.ne']
  simp only [Set.mem_ofPred_eq, hsq] at hS ⊢
  linarith

/-- **High-probability concentration of the true risk** of a uniformly stable rule above its mean:
for `m > 0` i.i.d. examples from `D` and `δ ∈ (0, 1]`, with probability at least `1 - δ`,
`L_D(A S) ≤ 𝔼_{S'}[L_D(A S')] + m β √(ln (1 / δ) / (2 m))`. No boundedness of the loss is
required beyond pointwise `D`-integrability. -/
theorem IsUniformlyStable.measureReal_trueRisk_gt_le {ℓ : W → Z → ℝ} {m : ℕ}
    {A : (Fin m → Z) → W} {β : ℝ} (hA : IsUniformlyStable ℓ A β) (D : Measure Z)
    [IsProbabilityMeasure D] (hm : 0 < m)
    (hmeas : Measurable fun p : (Fin m → Z) × Z => ℓ (A p.1) p.2)
    (hint : ∀ S, Integrable (ℓ (A S)) D) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin m => D).real
      {S | (∫ S', trueRisk ℓ D (A S') ∂Measure.pi fun _ : Fin m => D) +
        (m * β) * √(log (1 / δ) / (2 * m)) < trueRisk ℓ D (A S)} ≤ δ := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure D
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hA (fun _ => z₀) ⟨0, hm⟩ z₀ z₀)
  exact measureReal_sub_integral_gt_le_of_const_boundedDifferences D hm
    (measurable_trueRisk_comp D hmeas) hβ (hA.hasBoundedDifferences_trueRisk D hint) hδ hδ1

/-- **High-probability uniform stability generalization bound** (replace-one form of
[BousquetElisseeff2002, Theorem 12]): if `A` is uniformly stable at rate `β` and
`ℓ (A S) z ∈ [a, b]` for every sample `S` and example `z`, then for `m > 0` i.i.d. examples from
`D` and `δ ∈ (0, 1]`, with probability at least `1 - δ`,

  `L_D(A S) ≤ L_S(A S) + β + (2 m β + (b - a)) √(ln (1 / δ) / (2 m))`.

Under leave-one-out uniform stability `β_loo` [BousquetElisseeff2002, Definition 6], `β ≤ 2 β_loo`
and the bound becomes `L_S(A S) + 2 β_loo + (4 m β_loo + (b - a)) √(ln (1 / δ) / (2 m))`. -/
theorem IsUniformlyStable.measureReal_trueRisk_sub_empiricalRisk_gt_le {ℓ : W → Z → ℝ} {m : ℕ}
    {A : (Fin m → Z) → W} {β : ℝ} (hA : IsUniformlyStable ℓ A β) (D : Measure Z)
    [IsProbabilityMeasure D] (hm : 0 < m)
    (hmeas : Measurable fun p : (Fin m → Z) × Z => ℓ (A p.1) p.2)
    {a b : ℝ} (hab : ∀ S z, ℓ (A S) z ∈ Set.Icc a b) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin m => D).real
      {S | empiricalRisk ℓ S (A S) + β +
        (2 * m * β + (b - a)) * √(log (1 / δ) / (2 * m)) < trueRisk ℓ D (A S)} ≤ δ := by
  set μ := Measure.pi fun _ : Fin m => D
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure D
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hA (fun _ => z₀) ⟨0, hm⟩ z₀ z₀)
  have hab_le : a ≤ b := (hab (fun _ => z₀) z₀).1.trans (hab (fun _ => z₀) z₀).2
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hintD : ∀ S, Integrable (ℓ (A S)) D := fun S =>
    Integrable.of_mem_Icc a b (hmeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (Filter.Eventually.of_forall (hab S))
  have hint_prod : Integrable (fun p : (Fin m → Z) × Z => ℓ (A p.1) p.2) (μ.prod D) :=
    Integrable.of_mem_Icc a b hmeas.aemeasurable (Filter.Eventually.of_forall fun p => hab p.1 p.2)
  have hint_coord : ∀ i, Integrable (fun S => ℓ (A S) (S i)) μ := fun i =>
    Integrable.of_mem_Icc a b
      (hmeas.comp (measurable_id.prodMk (measurable_pi_apply i))).aemeasurable
      (Filter.Eventually.of_forall fun S => hab S (S i))
  have hf : Measurable fun S : Fin m → Z => trueRisk ℓ D (A S) - empiricalRisk ℓ S (A S) := by
    have hemp : Measurable fun S : Fin m → Z => empiricalRisk ℓ S (A S) := by
      simp only [empiricalRisk_eq_sum_div]
      exact (Finset.measurable_sum _ fun i _ =>
        hmeas.comp (measurable_id.prodMk (measurable_pi_apply i))).div_const _
    exact (measurable_trueRisk_comp D hmeas).sub hemp
  have hmean : ∫ S, (trueRisk ℓ D (A S) - empiricalRisk ℓ S (A S)) ∂μ ≤ β := by
    rw [integral_trueRisk_sub_empiricalRisk ℓ D hm A hint_prod hint_coord]
    exact (isReplaceOneStable_iff _ _ _).mp (hA.isReplaceOneStable hβ) D
  have htail := measureReal_sub_integral_gt_le_of_const_boundedDifferences D hm hf
    (add_nonneg (by positivity) (div_nonneg (sub_nonneg.2 hab_le) hmR.le))
    (hA.hasBoundedDifferences_trueRisk_sub_empiricalRisk D hm hintD hab) hδ hδ1
  have hmul : (m : ℝ) * (2 * β + (b - a) / m) = 2 * m * β + (b - a) := by
    field_simp [hmR.ne']
  refine le_trans (measureReal_mono fun S hS => ?_) htail
  simp only [Set.mem_ofPred_eq, hmul] at hS ⊢
  linarith

end BoundedDifferences

/-! ### Tikhonov RLM corollaries -/

section Tikhonov

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Z]

/-- **High-probability generalization bound for Tikhonov RLM** (combining
[BousquetElisseeff2002, Theorems 12 and 22]; Section 5.2.2, Examples 1 and 3): for the regularizer
`r ‖w‖²` (`r > 0`) on `K`, convex `ρ`-Lipschitz losses on `K` taking values in `[a, b]` along the
outputs of `A`, `m > 0` i.i.d. examples from `D`, and `δ ∈ (0, 1]`, with probability at least
`1 - δ`,

  `L_D(A S) ≤ L_S(A S) + ρ² / (r m) + (2 ρ² / r + (b - a)) √(ln (1 / δ) / (2 m))`.

In the RKHS formulation of [BousquetElisseeff2002, Section 5.2.2], `ρ = σ κ`, `r = λ`, and
`b - a = M`. -/
theorem IsRLM.measureReal_trueRisk_sub_empiricalRisk_tikhonov_gt_le {ℓ : E → Z → ℝ} {K : Set E}
    {m : ℕ} {r : ℝ} {A : (Fin m → Z) → E} (hA : IsRLM ℓ (fun w => r * ‖w‖ ^ 2) K A) (hr : 0 < r)
    (hconv : ∀ z, ConvexOn ℝ K fun w => ℓ w z) {ρ : NNReal}
    (hlip : ∀ z, LipschitzOnWith ρ (fun w => ℓ w z) K) (D : Measure Z) [IsProbabilityMeasure D]
    (hm : 0 < m) (hmeas : Measurable fun p : (Fin m → Z) × Z => ℓ (A p.1) p.2)
    {a b : ℝ} (hab : ∀ S z, ℓ (A S) z ∈ Set.Icc a b) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin m => D).real
      {S | empiricalRisk ℓ S (A S) + (ρ : ℝ) ^ 2 / (r * m) +
        (2 * (ρ : ℝ) ^ 2 / r + (b - a)) * √(log (1 / δ) / (2 * m)) <
        trueRisk ℓ D (A S)} ≤ δ := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h := (hA.isUniformlyStable_tikhonov hm hr hconv hlip)
    |>.measureReal_trueRisk_sub_empiricalRisk_gt_le D hm hmeas hab hδ hδ1
  have hcoef : 2 * (m : ℝ) * ((ρ : ℝ) ^ 2 / (r * m)) = 2 * (ρ : ℝ) ^ 2 / r := by
    field_simp [hmR.ne', hr.ne']
  simpa only [hcoef] using h

/-- **High-probability excess-risk oracle inequality for Tikhonov RLM**: under the hypotheses of
`IsRLM.isUniformlyStable_tikhonov`, for `m > 0` i.i.d. examples from `D`, `δ ∈ (0, 1]`, and any
comparator `u ∈ K` with `D`-integrable loss, with probability at least `1 - δ`,

  `L_D(A S) ≤ L_D(u) + r ‖u‖² + ρ² / (r m) + (ρ² / r) √(ln (1 / δ) / (2 m))`.

Unlike `IsRLM.measureReal_trueRisk_sub_empiricalRisk_tikhonov_gt_le`, no uniform boundedness of
the loss is required: uniform stability and Lipschitzness bound `|ℓ (A S) z - ℓ u z|` by a
constant independent of `S` and `z`, and `S ↦ L_D(A S)` concentrates via McDiarmid's inequality
with step bound `ρ² / (r m)`. -/
theorem IsRLM.measureReal_trueRisk_tikhonov_gt_le {ℓ : E → Z → ℝ} {K : Set E} {m : ℕ} {r : ℝ}
    {A : (Fin m → Z) → E} (hA : IsRLM ℓ (fun w => r * ‖w‖ ^ 2) K A) (hr : 0 < r)
    (hconv : ∀ z, ConvexOn ℝ K fun w => ℓ w z) {ρ : NNReal}
    (hlip : ∀ z, LipschitzOnWith ρ (fun w => ℓ w z) K) (D : Measure Z) [IsProbabilityMeasure D]
    (hm : 0 < m) (hmeas : Measurable fun p : (Fin m → Z) × Z => ℓ (A p.1) p.2)
    {u : E} (hu : u ∈ K) (huint : Integrable (ℓ u) D) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin m => D).real
      {S | trueRisk ℓ D u + r * ‖u‖ ^ 2 + (ρ : ℝ) ^ 2 / (r * m) +
        (ρ : ℝ) ^ 2 / r * √(log (1 / δ) / (2 * m)) < trueRisk ℓ D (A S)} ≤ δ := by
  set μ := Measure.pi fun _ : Fin m => D
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure D
  let S₀ : Fin m → Z := fun _ => z₀
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hstab := hA.isUniformlyStable_tikhonov hm hr hconv hlip
  let C : ℝ := m * ((ρ : ℝ) ^ 2 / (r * m)) + ρ * ‖A S₀ - u‖
  have hdom : ∀ S z, ‖ℓ (A S) z‖ ≤ ‖ℓ u z‖ + C := fun S z => by
    have hbd : HasBoundedDifferences (fun T : Fin m → Z => ℓ (A T) z)
        (fun _ => (ρ : ℝ) ^ 2 / (r * m)) := fun T i z' => hstab T i z' z
    have h1 : |ℓ (A S) z - ℓ (A S₀) z| ≤ m * ((ρ : ℝ) ^ 2 / (r * m)) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        hbd.abs_sub_le_sum S S₀
    have h2 : |ℓ (A S₀) z - ℓ u z| ≤ ρ * ‖A S₀ - u‖ := by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using
        (hlip z).dist_le_mul (A S₀) (hA.mem S₀) u hu
    have h3 : |ℓ (A S) z - ℓ u z| ≤ C := (abs_sub_le _ _ _).trans (add_le_add h1 h2)
    simp only [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (ℓ (A S) z) (ℓ u z)]
  have hintD : ∀ S, Integrable (ℓ (A S)) D := fun S =>
    (huint.norm.add (integrable_const C)).mono'
      (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hdom S z)
  have hint_prod : Integrable (fun p : (Fin m → Z) × Z => ℓ (A p.1) p.2) (μ.prod D) :=
    ((huint.comp_snd μ).norm.add (integrable_const C)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hdom p.1 p.2)
  have hint_coord : ∀ i, Integrable (fun S => ℓ (A S) (S i)) μ := fun i =>
    ((integrable_comp_eval (i := i) huint).norm.add (integrable_const C)).mono'
      (hmeas.comp (measurable_id.prodMk (measurable_pi_apply i))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun S => hdom S (S i))
  have hmean := hA.integral_trueRisk_le (fun _ _ => by positivity)
    (hstab.isReplaceOneStable (by positivity)) D hm hint_prod hint_coord hu huint
  have htail := hstab.measureReal_trueRisk_gt_le D hm hmeas hintD hδ hδ1
  have hcoef : (m : ℝ) * ((ρ : ℝ) ^ 2 / (r * m)) = (ρ : ℝ) ^ 2 / r := by
    field_simp [hmR.ne', hr.ne']
  refine le_trans (measureReal_mono fun S hS => ?_) htail
  simp only [Set.mem_ofPred_eq, hcoef] at hS ⊢
  linarith

end Tikhonov

/-! ### Non-vacuity and boundary witnesses -/

-- A constant learning rule is uniformly stable with rate `0`.
private example {W Z : Type*} (ℓ : W → Z → ℝ) (m : ℕ) (w₀ : W) :
    IsUniformlyStable ℓ (fun _ : Fin m → Z => w₀) 0 := by
  intro S i z' z
  simp

-- An input-reading rule (the empirical mean of two binary examples) is uniformly stable at rate
-- `1 / 2`, and fails uniform stability at any smaller rate such as `1 / 4`.
private example :
    let A : (Fin 2 → Bool) → ℝ :=
      fun S => empiricalRisk (fun (_ : Unit) (z : Bool) => if z then (1 : ℝ) else 0) S ()
    IsUniformlyStable (fun w (_ : Bool) => w) A (1 / 2) ∧
      ¬ IsUniformlyStable (fun w (_ : Bool) => w) A (1 / 4) := by
  intro A
  refine ⟨fun S i z' _ => ?_, fun h => ?_⟩
  · simp only [A, empiricalRisk_update, add_sub_cancel_left]
    cases z' <;> cases S i <;> norm_num
  · have hbad := h (fun _ => false) 0 true false
    simp only [A, empiricalRisk_update, add_sub_cancel_left] at hbad
    norm_num at hbad

-- Concrete non-vacuity of the Bousquet–Elisseeff Theorem 12 bound: at `m = 100`, `β = 1 / 100`,
-- `b - a = 1`, `δ = 1 / 10`, the additive generalization penalty is strictly less than `1`, and a
-- concrete input-reading rule satisfies every hypothesis of
-- `IsUniformlyStable.measureReal_trueRisk_sub_empiricalRisk_gt_le`.
private example :
    (1 / 100 : ℝ) + (2 * (100 : ℕ) * (1 / 100 : ℝ) + (1 - 0)) *
      √(log (1 / (1 / 10 : ℝ)) / (2 * (100 : ℕ))) < 1 := by
  have hlog : log (1 / (1 / 10 : ℝ)) ≤ 9 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 / 10 : ℝ) by norm_num)
    linarith
  have hdiv : log (1 / (1 / 10 : ℝ)) / (2 * (100 : ℕ)) ≤ (3 / 10 : ℝ) ^ 2 := by
    push_cast
    linarith
  have hsqrt : √(log (1 / (1 / 10 : ℝ)) / (2 * (100 : ℕ))) ≤ 3 / 10 :=
    (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by norm_num))
  calc (1 / 100 : ℝ) + (2 * (100 : ℕ) * (1 / 100 : ℝ) + (1 - 0)) *
        √(log (1 / (1 / 10 : ℝ)) / (2 * (100 : ℕ)))
      = 1 / 100 + 3 * √(log (1 / (1 / 10 : ℝ)) / (2 * (100 : ℕ))) := by
        push_cast
        ring
    _ ≤ 1 / 100 + 3 * (3 / 10) := by linarith
    _ < 1 := by norm_num

private example (D : Measure Bool) [IsProbabilityMeasure D] :
    let ℓ : ℝ → Bool → ℝ := fun w z => if z then w else 1 - w
    let A : (Fin 100 → Bool) → ℝ :=
      fun S => empiricalRisk (fun (_ : Unit) (z : Bool) => if z then (1 : ℝ) else 0) S ()
    (Measure.pi fun _ : Fin 100 => D).real
      {S | empiricalRisk ℓ S (A S) + (1 / 100 : ℝ) +
        (2 * (100 : ℕ) * (1 / 100 : ℝ) + (1 - 0)) *
          √(log (1 / (1 / 10 : ℝ)) / (2 * (100 : ℕ))) <
        trueRisk ℓ D (A S)} ≤ 1 / 10 := by
  intro ℓ A
  have hstab : IsUniformlyStable ℓ A (1 / 100) := by
    intro S i z' z
    have hupd : |A (Function.update S i z') - A S| ≤ 1 / 100 := by
      simp only [A, empiricalRisk_update, add_sub_cancel_left]
      cases z' <;> cases S i <;> norm_num
    cases z <;> simpa only [ℓ, ↓reduceIte, Bool.false_eq_true, sub_sub_sub_cancel_left,
      abs_sub_comm] using hupd
  have hA_Icc : ∀ S, A S ∈ Set.Icc (0 : ℝ) 1 := fun S =>
    empiricalRisk_mem_Icc _ S fun z => by cases z <;> norm_num
  have hmeas : Measurable fun p : (Fin 100 → Bool) × Bool => ℓ (A p.1) p.2 :=
    Measurable.of_discrete
  exact hstab.measureReal_trueRisk_sub_empiricalRisk_gt_le D
    (by decide) hmeas (a := 0) (b := 1)
    (fun S z => by
      cases z
      · simp only [ℓ, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
        exact ⟨by linarith [(hA_Icc S).2], by linarith [(hA_Icc S).1]⟩
      · simpa only [ℓ, ↓reduceIte] using hA_Icc S)
    (by norm_num) (by norm_num)

end Cslib.MachineLearning
