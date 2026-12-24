/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Probability.ChangeOfMeasure
import CslibFrontier.Probability.Divergence.Gaussian
import CslibFrontier.Probability.Divergence.Information
import CslibFrontier.Probability.Divergence.Mixture
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.UniformOn

/-!
# The Gaussian channel with feedback: converse bounds

A message `m` with law `π` is sent by `n` uses of a real channel with additive Gaussian noise. Use
`i` has the input `X i m (y 0, …, y (i - 1))`, which may depend on the message and on all earlier
outputs (**feedback**), and the output `y i` is this input plus independent noise of law
`𝓝(0, v)`. The joint law of the message and the `n` outputs is
`Cslib.Probability.GaussianChannel.jointLaw`.

The receiver also learns a symbol `s m y` of a finite set `W`, sent without noise, which may depend
on the message and on all `n` outputs. A decoder `g` guesses the message from the outputs and the
symbol. Let `p` be the probability that it is right, under the joint law. If

* every message has probability at most `1 / M`, for instance if there are `M` equally likely
  messages, and
* the mean energy `E ∑ i, (X i m y)²`, over the message and the noise, is at most `n P`,

then `p log (M / |W|) ≤ n / 2 · log (1 + P / v) + log 2`, with natural logarithms
(`Cslib.Probability.GaussianChannel.measureReal_jointLaw_mul_log_le`). In particular
`p log M ≤ log |W| + n / 2 · log (1 + P / v) + log 2`, because `p ≤ 1`. This is Fano's inequality
together with the bound `1 / 2 · log (1 + P / v)` on the information that one use carries
[Cover and Thomas, Chapter 9][CoverThomas2006]; feedback does not raise it.

## The proof

Compare the joint law with a law under which the outputs are independent of the message: the
message has law `π` and the outputs are independent with law `𝓝(0, v + P)`. By the chain rule the
divergence is a sum over the uses of the divergences of `𝓝(x, v)` from `𝓝(0, v + P)` for the
actual inputs `x`. This is where feedback does no harm: given the message and the earlier outputs,
the input is a constant. The sum depends on the inputs only through their mean energy, and is at
most `n / 2 · log (1 + P / v)`. Under the comparison law, a decoder that sees `|W|` symbols makes at
most `|W|` guesses for each value of the outputs, so it is right with probability at most
`|W| / M`. The change-of-measure inequality for this event gives the bound.

## The exponential bound

If the energy is at most `n P` almost surely, and not only on average, then also
`p ≤ √(|W| / M · exp (n r))` with
`r = log (1 + P / v) - 1 / 2 · log (1 + 2 P / v) + P / (v + 2 P) ≤ P / v`
(`Cslib.Probability.GaussianChannel.measureReal_jointLaw_le_sqrt`). So `p` decays exponentially in
`n` when `log (M / |W|)` exceeds `n r` by a multiple of `n`. For `P > 0` the exponent `r` is larger
than `1 / 2 · log (1 + P / v)`
(`Cslib.Probability.GaussianChannel.half_mul_log_lt_converseExponent`): between the two rates this
bound says nothing, so it is not the sharp strong converse.

The proof uses the same comparison law, with second moments instead of divergences. One use at a
time, the Cauchy–Schwarz inequality bounds a mean under `𝓝(x, v)` by a mean square under
`𝓝(0, v + P)`, at the cost of a factor that grows with `x²`
(`Cslib.Probability.sq_lintegral_gaussianReal_le`). The energy limit bounds the product of these
factors.

## Limits

* The first bound is not sharp. The term `log 2` does not vanish for small `n`: without any channel
  use and with one symbol, `p ≤ 1 / M` holds, but the bound only gives `p ≤ log 2 / log M`.
* It limits reliable transmission, not every guess: if `log (M / |W|)` is twice the right-hand
  side, it still allows `p = 1 / 2`. The exponential bound excludes this, but only for larger `M`.
* Nothing is said about codes that attain the bounds.

## Main definitions

* `Cslib.Probability.GaussianChannel.Encoder`: the inputs, with feedback.
* `Cslib.Probability.GaussianChannel.jointLaw`: the law of the message and the outputs.
* `Cslib.Probability.GaussianChannel.energy`: the energy of the inputs.
* `Cslib.Probability.GaussianChannel.converseExponent`: the exponent `r`.

## Main results

* `Cslib.Probability.GaussianChannel.jointLaw_const`: for inputs that depend neither on the message
  nor on the outputs, the outputs are independent Gaussians with these means.
* `Cslib.Probability.GaussianChannel.jointLaw_eq_map`: without feedback, the outputs are the inputs
  plus independent noise.
* `Cslib.Probability.GaussianChannel.measureReal_jointLaw_mul_log_le`: the converse in Fano's form.
* `Cslib.Probability.GaussianChannel.measureReal_jointLaw_le_sqrt`: the exponential bound.
* `Cslib.Probability.GaussianChannel.measureReal_jointLaw_mul_log_le_sum`,
  `Cslib.Probability.GaussianChannel.measureReal_jointLaw_le_sqrt_sum`: the same with a free choice
  of the comparison variances, one for each use. This allows inputs whose energy is distributed
  unevenly over the uses.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], 2nd ed.,
  Chapter 9.
-/

public section

namespace Cslib.Probability.GaussianChannel

open MeasureTheory ProbabilityTheory InformationTheory
open Real (log)
open scoped ENNReal NNReal

variable {α : Type*}

/-- **An encoder with feedback**: `X i m y` is the input of channel use `i` for the message `m` when
the earlier outputs are `y`. -/
abbrev Encoder (α : Type*) := (i : ℕ) → α → (Fin i → ℝ) → ℝ

/-- **The energy of the first `n` inputs**, the sum of their squares, when the message is `m` and
the outputs are `y`. -/
@[expose] noncomputable def energy (X : Encoder α) (n : ℕ) (m : α) (y : Fin n → ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, ‖X i m fun j => y (Fin.castLE i.isLt.le j)‖ₑ ^ 2

variable [MeasurableSpace α]

/-- **The joint law of the message and the first `n` outputs.** The message has law `π`; output `n`
is the input `X n m y`, where `y` are the earlier outputs, plus noise of law `𝓝(0, v)` that is
independent of the message and of the earlier outputs. -/
@[expose] noncomputable def jointLaw (π : Measure α) (v : ℝ≥0) (X : Encoder α) :
    (n : ℕ) → Measure (α × (Fin n → ℝ))
  | 0 => π.map fun m => (m, fun i => i.elim0)
  | n + 1 => ((jointLaw π v X n).prod (gaussianReal 0 v)).map fun ⟨⟨m, y⟩, z⟩ =>
      (m, Fin.snoc (α := fun _ => ℝ) y (X n m y + z))

variable {π : Measure α} [IsProbabilityMeasure π] {v w : ℝ≥0} {X : Encoder α}

instance isProbabilityMeasure_jointLaw : ∀ n, IsProbabilityMeasure (jointLaw π v X n)
  | 0 => by rw [jointLaw]; infer_instance
  | n + 1 => by
    have := isProbabilityMeasure_jointLaw n
    rw [jointLaw]
    infer_instance

/-! ### Appending an output -/

private theorem measurable_snoc {n : ℕ} : Measurable fun p : (Fin n → ℝ) × ℝ =>
    (Fin.snoc (α := fun _ => ℝ) p.1 p.2 : Fin (n + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa using measurable_snd
  · simp only [Fin.snoc_castSucc]
    fun_prop

private theorem measurable_append {n : ℕ} : Measurable fun p : (α × (Fin n → ℝ)) × ℝ =>
    (p.1.1, (Fin.snoc (α := fun _ => ℝ) p.1.2 p.2 : Fin (n + 1) → ℝ)) :=
  (by fun_prop : Measurable fun p : (α × (Fin n → ℝ)) × ℝ => p.1.1).prodMk
    (measurable_snoc.comp (by fun_prop :
      Measurable fun p : (α × (Fin n → ℝ)) × ℝ => (p.1.2, p.2)))

private theorem map_snoc_pi {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.pi fun i : Fin n => μ i.castSucc).prod (μ (Fin.last n))).map
      (fun p => (Fin.snoc (α := fun _ => ℝ) p.1 p.2 : Fin (n + 1) → ℝ)) = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hpre : (fun p : (Fin n → ℝ) × ℝ =>
      (Fin.snoc (α := fun _ => ℝ) p.1 p.2 : Fin (n + 1) → ℝ)) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => s (Fin.castSucc i)) ×ˢ s (Fin.last n) := by
    ext p
    simp [Set.mem_pi, Fin.forall_fin_succ']
  rw [Measure.map_apply measurable_snoc (.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
    Fin.prod_univ_castSucc]

/-- Appending an independent sample to independent samples. -/
private theorem prod_pi_succ {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    π.prod (Measure.pi μ) = ((π.prod (Measure.pi fun i : Fin n => μ i.castSucc)).prod
      (μ (Fin.last n))).map fun p => (p.1.1, Fin.snoc (α := fun _ => ℝ) p.1.2 p.2) := by
  have h := Measure.map_prod_map π ((Measure.pi fun i : Fin n => μ i.castSucc).prod
    (μ (Fin.last n))) measurable_id measurable_snoc
  rw [Measure.map_id, map_snoc_pi] at h
  rw [h, ← Measure.prodAssoc_prod,
    Measure.map_map (measurable_id.prodMap measurable_snoc) (by fun_prop)]
  rfl

private theorem jointLaw_zero (μ : Fin 0 → Measure ℝ) :
    jointLaw π v X 0 = π.prod (Measure.pi μ) := by
  rw [jointLaw, Measure.pi_of_empty, Measure.prod_dirac]
  congr 1

/-- **Inputs that carry nothing.** If the inputs `x i` are fixed numbers, the outputs are
independent of the message and of each other, and output `i` has law `𝓝(x i, v)`. -/
theorem jointLaw_const (x : ℕ → ℝ) : ∀ n, jointLaw π v (fun i _ _ => x i) n =
    π.prod (Measure.pi fun i : Fin n => gaussianReal (x i) v)
  | 0 => jointLaw_zero _
  | n + 1 => by
    have hg : (jointLaw π v (fun i _ _ => x i) n).prod (gaussianReal (x n) v) =
        ((jointLaw π v (fun i _ _ => x i) n).prod (gaussianReal 0 v)).map
          (Prod.map id (x n + ·)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
        gaussianReal_map_const_add, zero_add]
    rw [prod_pi_succ fun i : Fin (n + 1) => gaussianReal (x i) v]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← jointLaw_const x n, hg, Measure.map_map measurable_append (by fun_prop), jointLaw]
    rfl

/-- **A channel without feedback.** If the inputs `x i m` depend on the message only, the joint law
is the law of `(m, x · m + z)` for a message `m` with law `π` and independent noise samples `z i`
with law `𝓝(0, v)`. -/
theorem jointLaw_eq_map {x : ℕ → α → ℝ} : ∀ {n : ℕ}, (∀ i < n, Measurable (x i)) →
    jointLaw π v (fun i m _ => x i m) n =
      (π.prod (Measure.pi fun _ : Fin n => gaussianReal 0 v)).map
        fun p => (p.1, fun i : Fin n => x i p.1 + p.2 i)
  | 0, _ => by
    rw [jointLaw_zero fun _ => gaussianReal 0 v]
    refine Measure.map_id.symm.trans (congrArg (Measure.map · _) ?_)
    funext p
    exact Prod.ext rfl (Subsingleton.elim _ _)
  | n + 1, hx => by
    have hm {k : ℕ} (hk : k ≤ n + 1) : Measurable fun p : α × (Fin k → ℝ) =>
        (p.1, fun i : Fin k => x i p.1 + p.2 i) :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
        ((hx i (i.isLt.trans_le hk)).comp measurable_fst).add
          ((measurable_pi_apply i).comp measurable_snd))
    have h := Measure.map_prod_map (π.prod (Measure.pi fun _ : Fin n => gaussianReal 0 v))
      (gaussianReal 0 v) (hm n.le_succ) measurable_id
    rw [Measure.map_id] at h
    have ha : Measurable fun p : (α × (Fin n → ℝ)) × ℝ =>
        (p.1.1, (Fin.snoc (α := fun _ => ℝ) p.1.2 (x n p.1.1 + p.2) : Fin (n + 1) → ℝ)) :=
      measurable_append.comp (measurable_fst.prodMk
        (((hx n n.lt_succ_self).comp (measurable_fst.comp measurable_fst)).add measurable_snd))
    rw [jointLaw, jointLaw_eq_map fun i hi => hx i (hi.trans n.lt_succ_self), h,
      prod_pi_succ fun _ : Fin (n + 1) => gaussianReal 0 v,
      Measure.map_map (hm le_rfl) measurable_append]
    refine (Measure.map_map ha ((hm n.le_succ).prodMap measurable_id)).trans ?_
    congr 1
    funext p
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-! ### One channel use as a kernel -/

/-- The law of an output, given the message and the earlier outputs, for the input `x`. -/
private noncomputable def useKernel (v : ℝ≥0) {n : ℕ} (x : α × (Fin n → ℝ) → ℝ)
    (hx : Measurable x) : Kernel (α × (Fin n → ℝ)) ℝ :=
  ((Kernel.deterministic x hx) ×ₖ (Kernel.const _ (gaussianReal 0 v))).map fun p => p.1 + p.2

private instance {n : ℕ} (x : α × (Fin n → ℝ) → ℝ) (hx : Measurable x) :
    IsMarkovKernel (useKernel v x hx) :=
  Kernel.IsMarkovKernel.map _ measurable_add

private theorem useKernel_apply {n : ℕ} {x : α × (Fin n → ℝ) → ℝ} (hx : Measurable x)
    (p : α × (Fin n → ℝ)) : useKernel v x hx p = gaussianReal (x p) v := by
  rw [useKernel, Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_add (by fun_prop)]
  exact (gaussianReal_map_const_add (x p)).trans (by rw [zero_add])

private theorem jointLaw_succ {n : ℕ}
    (hX : Measurable fun p : α × (Fin n → ℝ) => X n p.1 p.2) :
    jointLaw π v X (n + 1) = (jointLaw π v X n ⊗ₘ useKernel v _ hX).map
      fun p => (p.1.1, Fin.snoc (α := fun _ => ℝ) p.1.2 p.2) := by
  have hm : Measurable fun p : (α × (Fin n → ℝ)) × ℝ => (p.1, X n p.1.1 p.1.2 + p.2) :=
    measurable_fst.prodMk ((hX.comp measurable_fst).add measurable_snd)
  have h : jointLaw π v X n ⊗ₘ useKernel v _ hX =
      ((jointLaw π v X n).prod (gaussianReal 0 v)).map
        fun p => (p.1, X n p.1.1 p.1.2 + p.2) := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
    refine lintegral_congr fun p => ?_
    rw [useKernel_apply, ← zero_add (X n p.1 p.2), ← gaussianReal_map_const_add,
      Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
    rfl
  rw [h, Measure.map_map measurable_append hm, jointLaw]
  rfl

/-- Integration over the first `n + 1` outputs, the last one first. -/
private theorem lintegral_jointLaw_succ {n : ℕ}
    (hX : Measurable fun p : α × (Fin n → ℝ) => X n p.1 p.2)
    {F : α × (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂jointLaw π v X (n + 1) = ∫⁻ p, ∫⁻ z, F (p.1, Fin.snoc (α := fun _ => ℝ) p.2 z)
      ∂gaussianReal (X n p.1 p.2) v ∂jointLaw π v X n := by
  rw [jointLaw_succ hX, lintegral_map hF measurable_append]
  refine (Measure.lintegral_compProd (hF.comp measurable_append)).trans ?_
  simp only [useKernel_apply]
  rfl

/-! ### Outputs without a message

The comparison law `π.prod (Measure.pi fun i => 𝓝(0, w i))` has the same message law, and
independent outputs that say nothing about the message. -/

private theorem lintegral_prod_pi_succ {n : ℕ} (w : Fin (n + 1) → ℝ≥0)
    {F : α × (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂π.prod (Measure.pi fun i => gaussianReal 0 (w i)) =
      ∫⁻ p, ∫⁻ z, F (p.1, Fin.snoc (α := fun _ => ℝ) p.2 z) ∂gaussianReal 0 (w (Fin.last n))
        ∂π.prod (Measure.pi fun i : Fin n => gaussianReal 0 (w i.castSucc)) := by
  rw [prod_pi_succ, lintegral_map hF measurable_append]
  exact lintegral_prod _ (hF.comp measurable_append).aemeasurable

/-- The part of the divergence of `𝓝(x, v)` from `𝓝(0, w)` that does not depend on `x`. -/
private noncomputable def base (v w : ℝ≥0) : ℝ := (log (w / v) + v / w - 1) / 2

private theorem base_nonneg (hv : v ≠ 0) (hw : w ≠ 0) : 0 ≤ base v w := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < w / v by positivity)
  rw [inv_div] at h
  rw [base]
  linarith

private theorem klDiv_gaussianReal_zero (hv : v ≠ 0) (hw : w ≠ 0) (x : ℝ) :
    klDiv (gaussianReal x v) (gaussianReal 0 w) =
      ENNReal.ofReal (base v w) + ‖x‖ₑ ^ 2 / (2 * w) := by
  have hw' : (0 : ℝ) < w := by positivity
  have hx : ‖x‖ₑ ^ 2 / (2 * w) = ENNReal.ofReal (x ^ 2 / (2 * w)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs, ENNReal.ofReal_mul zero_le_two]
    simp
  rw [klDiv_gaussianReal _ _ hv hw, hx, ← ENNReal.ofReal_add (base_nonneg hv hw) (by positivity),
    base]
  congr 1
  ring

private theorem measurable_input {n : ℕ}
    (hX : ∀ i < n, Measurable fun p : α × (Fin i → ℝ) => X i p.1 p.2) (i : Fin n) :
    Measurable fun p : α × (Fin n → ℝ) =>
      X i p.1 fun j => p.2 (Fin.castLE i.isLt.le j) :=
  (hX i i.isLt).comp (by fun_prop : Measurable fun p : α × (Fin n → ℝ) =>
    (p.1, fun j => p.2 (Fin.castLE i.isLt.le j)))

omit [MeasurableSpace α] in
/-- Input `i` does not depend on a later output. -/
private theorem input_snoc {n : ℕ} (p : α × (Fin n → ℝ)) (z : ℝ) {i : ℕ} (hi : i ≤ n) :
    (X i p.1 fun j => (Fin.snoc (α := fun _ => ℝ) p.2 z : Fin (n + 1) → ℝ)
      (Fin.castLE (hi.trans n.le_succ) j)) = X i p.1 fun j => p.2 (Fin.castLE hi j) := by
  congr 1
  funext j
  exact Fin.snoc_castSucc (α := fun _ => ℝ) (x := z) (p := p.2) (Fin.castLE hi j)

/-- The divergence from the comparison law is at most a sum over the uses. -/
private theorem klDiv_jointLaw_le (hv : v ≠ 0) : ∀ {n : ℕ} {w : Fin n → ℝ≥0},
    (∀ i, w i ≠ 0) → (∀ i < n, Measurable fun p : α × (Fin i → ℝ) => X i p.1 p.2) →
    klDiv (jointLaw π v X n) (π.prod (Measure.pi fun i : Fin n => gaussianReal 0 (w i))) ≤
      ∑ i : Fin n, ENNReal.ofReal (base v (w i)) + ∫⁻ p, ∑ i : Fin n,
        ‖X i p.1 fun j => p.2 (Fin.castLE i.isLt.le j)‖ₑ ^ 2 / (2 * w i) ∂jointLaw π v X n
  | 0, w, _, _ => by
    rw [jointLaw_zero fun i => gaussianReal 0 (w i), klDiv_self]
    exact zero_le
  | n + 1, w, hw, hX => by
    have hXn := hX n n.lt_succ_self
    have hm (i : Fin (n + 1)) : Measurable fun p : α × (Fin (n + 1) → ℝ) =>
        ‖X i p.1 fun j => p.2 (Fin.castLE i.isLt.le j)‖ₑ ^ 2 / (2 * w i : ℝ≥0∞) :=
      ((measurable_input hX i).eNorm.pow_const 2).div_const _
    have hx : Measurable fun p : α × (Fin n → ℝ) =>
        ‖X n p.1 p.2‖ₑ ^ 2 / (2 * w (Fin.last n) : ℝ≥0∞) :=
      (hXn.eNorm.pow_const 2).div_const _
    rw [lintegral_jointLaw_succ hXn (Finset.measurable_sum _ fun i _ => hm i)]
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hlast (p : α × (Fin n → ℝ)) (z : ℝ) := input_snoc (X := X) p z le_rfl
    simp only [Fin.castLE_rfl, id] at hlast
    simp only [fun (p : α × (Fin n → ℝ)) z (i : Fin n) => input_snoc (X := X) p z i.isLt.le, hlast,
      lintegral_const, measure_univ, mul_one]
    rw [lintegral_add_right _ hx, jointLaw_succ hXn, prod_pi_succ, ← Measure.compProd_const]
    refine (klDiv_map_le _ _ measurable_append).trans ?_
    rw [klDiv_compProd_eq_add, klDiv_compProd_right_eq_lintegral]
    simp only [useKernel_apply, Kernel.const_apply, klDiv_gaussianReal_zero hv (hw _)]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    refine (add_le_add_left (klDiv_jointLaw_le hv (fun i => hw i.castSucc)
      fun i hi => hX i (hi.trans n.lt_succ_self)) _).trans_eq ?_
    exact add_add_add_comm _ _ _ _

/-! ### The converse in Fano's form -/

private theorem measurableSet_success [MeasurableEq α] {W : Type*} [MeasurableSpace W] {n : ℕ}
    {s : α → (Fin n → ℝ) → W} (hs : Measurable fun p : α × (Fin n → ℝ) => s p.1 p.2)
    {g : (Fin n → ℝ) → W → α} (hg : Measurable fun p : (Fin n → ℝ) × W => g p.1 p.2) :
    MeasurableSet {p : α × (Fin n → ℝ) | g p.2 (s p.1 p.2) = p.1} :=
  measurableSet_eq_fun (hg.comp (measurable_snd.prodMk hs)) measurable_fst

/-- If the outputs carry nothing, a decoder that sees one of `|W|` symbols is right with probability
at most `|W| / M`. -/
private theorem measureReal_success_le [MeasurableEq α] {W : Type*} [Fintype W]
    [MeasurableSpace W] {n : ℕ} (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    {s : α → (Fin n → ℝ) → W} (hs : Measurable fun p : α × (Fin n → ℝ) => s p.1 p.2)
    {g : (Fin n → ℝ) → W → α}
    (hg : Measurable fun p : (Fin n → ℝ) × W => g p.1 p.2) {M : ℝ}
    (hπ : ∀ m, π.real {m} ≤ 1 / M) :
    (π.prod ν).real {p | g p.2 (s p.1 p.2) = p.1} ≤ Fintype.card W / M := by
  rw [← mul_one_div]
  refine measureReal_prod_le_mul π _ (measurableSet_success hs hg) (fun y => ?_) hπ
  calc _ ≤ (Set.range (g y)).encard := Set.encard_le_encard fun m hm => ⟨_, hm⟩
    _ ≤ (Set.univ : Set W).encard := by rw [← Set.image_univ]; exact Set.encard_image_le _ _
    _ = _ := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]

/-- **Fano's form for any comparison variances.** Let `w i ≠ 0` be variances for the outputs without
a message, one for each use. If the mean of `∑ i, (X i m y)² / (2 w i)` is at most `Q`, then
`p log (M / |W|) ≤ ∑ i, (log (w i / v) + v / w i - 1) / 2 + Q + log 2`. The choice of the `w i` is
free; `measureReal_jointLaw_mul_log_le` takes them all equal. -/
theorem measureReal_jointLaw_mul_log_le_sum [MeasurableEq α] {W : Type*} [Fintype W]
    [MeasurableSpace W] (hv : v ≠ 0) {n : ℕ} {w : Fin n → ℝ≥0} (hw : ∀ i, w i ≠ 0)
    (hX : ∀ i < n, Measurable fun p : α × (Fin i → ℝ) => X i p.1 p.2) {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hQ : ∫⁻ p, ∑ i : Fin n, ‖X i p.1 fun j => p.2 (Fin.castLE i.isLt.le j)‖ₑ ^ 2 / (2 * w i)
      ∂jointLaw π v X n ≤ ENNReal.ofReal Q)
    {s : α → (Fin n → ℝ) → W} (hs : Measurable fun p : α × (Fin n → ℝ) => s p.1 p.2)
    {g : (Fin n → ℝ) → W → α} (hg : Measurable fun p : (Fin n → ℝ) × W => g p.1 p.2)
    {M : ℝ} (hM : 0 < M) (hπ : ∀ m, π.real {m} ≤ 1 / M) :
    (jointLaw π v X n).real {p | g p.2 (s p.1 p.2) = p.1} * log (M / Fintype.card W) ≤
      ∑ i : Fin n, (log (w i / v) + v / w i - 1) / 2 + Q + log 2 := by
  have hW : (0 : ℝ) < Fintype.card W := by
    obtain ⟨m⟩ := nonempty_of_isProbabilityMeasure π
    exact_mod_cast Fintype.card_pos_iff.2 ⟨s m 0⟩
  have hb : 0 ≤ ∑ i : Fin n, base v (w i) := Finset.sum_nonneg fun i _ => base_nonneg hv (hw i)
  have hkl : klDiv (jointLaw π v X n)
      (π.prod (Measure.pi fun i : Fin n => gaussianReal 0 (w i))) ≤
        ENNReal.ofReal (∑ i : Fin n, base v (w i) + Q) := by
    rw [ENNReal.ofReal_add hb hQ0,
      ENNReal.ofReal_sum_of_nonneg (f := fun i : Fin n => base v (w i))
        fun i _ => base_nonneg hv (hw i)]
    exact (klDiv_jointLaw_le hv hw hX).trans (add_le_add_right hQ _)
  have h := measureReal_mul_log_one_div_le (hkl.trans_lt ENNReal.ofReal_lt_top).ne
    (measurableSet_success hs hg) (by positivity) (measureReal_success_le _ hs hg hπ)
  rw [one_div_div] at h
  exact h.trans (add_le_add_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hkl) _)

/-- **Converse for the Gaussian channel with feedback.** Let every message have probability at most
`1 / M` and let the mean energy of the `n` inputs, over the message and the noise, be at most `n P`.
The decoder `g` sees the outputs `y` and a symbol `s m y` of the finite set `W`, which may depend on
the message and on all outputs. If it finds the message with probability `p`, then
`p log (M / |W|) ≤ n / 2 · log (1 + P / v) + log 2`. -/
theorem measureReal_jointLaw_mul_log_le [MeasurableEq α] {W : Type*} [Fintype W]
    [MeasurableSpace W] (hv : v ≠ 0) {P : ℝ≥0} (n : ℕ)
    (hX : ∀ i < n, Measurable fun p : α × (Fin i → ℝ) => X i p.1 p.2)
    (hP : ∫⁻ p, energy X n p.1 p.2 ∂jointLaw π v X n ≤ n * P)
    {s : α → (Fin n → ℝ) → W} (hs : Measurable fun p : α × (Fin n → ℝ) => s p.1 p.2)
    {g : (Fin n → ℝ) → W → α} (hg : Measurable fun p : (Fin n → ℝ) × W => g p.1 p.2)
    {M : ℝ} (hM : 0 < M) (hπ : ∀ m, π.real {m} ≤ 1 / M) :
    (jointLaw π v X n).real {p | g p.2 (s p.1 p.2) = p.1} * log (M / Fintype.card W) ≤
      n / 2 * log (1 + P / v) + log 2 := by
  have hv' : (0 : ℝ) < v := by positivity
  have hw' : (0 : ℝ) < v + P := by positivity
  refine (measureReal_jointLaw_mul_log_le_sum hv (w := fun _ => v + P) (fun _ => by positivity) hX
    (Q := n * P / (2 * (v + P))) (by positivity) ?_ hs hg hM hπ).trans_eq ?_
  · simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [lintegral_mul_const' _ _ (by simp [hv]), ← div_eq_mul_inv]
    refine (ENNReal.div_le_div_right hP _).trans_eq ?_
    rw [← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two]
    simp [ENNReal.ofReal_add]
  · rw [show 1 + (P : ℝ) / v = (v + P) / v by field_simp, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, NNReal.coe_add]
    field_simp
    ring

/-! ### The exponential bound -/

/-- The factor `exp (-x² / (2 u i))` for each of the first `n` inputs `x`. -/
private noncomputable def discount {n : ℕ} (u : Fin n → ℝ) (X : Encoder α)
    (p : α × (Fin n → ℝ)) : ℝ≥0∞ :=
  ∏ i : Fin n, ENNReal.ofReal
    (Real.exp (-(X i p.1 fun j => p.2 (Fin.castLE i.isLt.le j)) ^ 2 / (2 * u i)))

private theorem measurable_discount {n : ℕ} (u : Fin n → ℝ)
    (hX : ∀ i < n, Measurable fun p : α × (Fin i → ℝ) => X i p.1 p.2) :
    Measurable (discount u X) :=
  Finset.measurable_prod _ fun i _ =>
    (((measurable_input hX i).pow_const 2).neg.div_const _).exp.ennreal_ofReal

omit [MeasurableSpace α] in
private theorem discount_snoc {n : ℕ} (u : Fin (n + 1) → ℝ) (p : α × (Fin n → ℝ)) (z : ℝ) :
    discount u X (p.1, Fin.snoc (α := fun _ => ℝ) p.2 z) = discount (u ∘ Fin.castSucc) X p *
      ENNReal.ofReal (Real.exp (-(X n p.1 p.2) ^ 2 / (2 * u (Fin.last n)))) := by
  have hlast := input_snoc (X := X) p z le_rfl
  simp only [Fin.castLE_rfl, id] at hlast
  rw [discount, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, fun i : Fin n => input_snoc (X := X) p z i.isLt.le,
    hlast]
  rfl

/-- One use: the last output is integrated out. -/
private theorem discount_mul_lintegral_le (hv : v ≠ 0) (hvw : v < 2 * w) (x : ℝ)
    (F : ℝ → ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * (2 * w - v)))) * ∫⁻ z, F z ∂gaussianReal x v ≤
      (ENNReal.ofReal (w / √(v * (2 * w - v))) * ∫⁻ z, F z ^ 2 ∂gaussianReal 0 w) ^
        (2⁻¹ : ℝ) := by
  rw [ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two, mul_pow,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  refine (mul_le_mul_right (sq_lintegral_gaussianReal_le hv hvw x F) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  generalize 2 * (w : ℝ) - v = u
  rw [show ((2 : ℕ) : ℝ) * (-x ^ 2 / (2 * u)) + x ^ 2 / u = 0 by push_cast; ring, Real.exp_zero,
    ENNReal.ofReal_one, one_mul]

/-- A discounted mean under the joint law, bounded by a mean square under a comparison law. -/
private theorem sq_lintegral_discount_le (hv : v ≠ 0) : ∀ {n : ℕ} {w : Fin n → ℝ≥0},
    (∀ i, v < 2 * w i) → (∀ i < n, Measurable fun p : α × (Fin i → ℝ) => X i p.1 p.2) →
    ∀ {F : α × (Fin n → ℝ) → ℝ≥0∞}, Measurable F →
    (∫⁻ p, discount (fun i => 2 * w i - v) X p * F p ∂jointLaw π v X n) ^ 2 ≤
      (∏ i, ENNReal.ofReal (w i / √(v * (2 * w i - v)))) *
        ∫⁻ p, F p ^ 2 ∂π.prod (Measure.pi fun i => gaussianReal 0 (w i))
  | 0, w, _, _, F, hF => by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (jointLaw π v X 0) Real.HolderConjugate.two_two
      hF.aemeasurable (g := 1) aemeasurable_const
    simp only [mul_one, Pi.one_apply, ENNReal.one_rpow, lintegral_const, measure_univ,
      one_div] at h
    simp only [ENNReal.rpow_two] at h
    rw [ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two] at h
    rw [← jointLaw_zero (v := v) (X := X)]
    simpa [discount] using h
  | n + 1, w, hvw, hX, F, hF => by
    have hXn := hX n n.lt_succ_self
    have hX' (i : ℕ) (hi : i < n) := hX i (hi.trans n.lt_succ_self)
    set c := ENNReal.ofReal (w (Fin.last n) / √(v * (2 * w (Fin.last n) - v)))
    have hFz (p : α × (Fin n → ℝ)) :
        Measurable fun z => F (p.1, Fin.snoc (α := fun _ => ℝ) p.2 z) :=
      hF.comp (measurable_append.comp measurable_prodMk_left)
    have hI : Measurable fun p : α × (Fin n → ℝ) =>
        ∫⁻ z, F (p.1, Fin.snoc (α := fun _ => ℝ) p.2 z) ^ 2 ∂gaussianReal 0 (w (Fin.last n)) :=
      ((hF.comp measurable_append).pow_const 2).lintegral_prod_right'
    rw [lintegral_jointLaw_succ (F := fun p => _ * _) hXn ((measurable_discount _ hX).mul hF),
      lintegral_prod_pi_succ w (hF.pow_const 2)]
    refine (pow_le_pow_left₀ zero_le (lintegral_mono
      (g := fun p => discount (fun i : Fin n => 2 * w i.castSucc - v) X p * (c * ∫⁻ z,
        F (p.1, Fin.snoc (α := fun _ => ℝ) p.2 z) ^ 2 ∂gaussianReal 0 (w (Fin.last n))) ^
          (2⁻¹ : ℝ))
      fun p => ?_) 2).trans ?_
    · simp only [discount_snoc, mul_assoc]
      rw [lintegral_const_mul _ ((hFz p).const_mul _), lintegral_const_mul _ (hFz p)]
      exact mul_le_mul_right (discount_mul_lintegral_le hv (hvw _) _ _) _
    · refine (sq_lintegral_discount_le hv (fun i => hvw i.castSucc) hX'
        ((hI.const_mul c).pow_const _)).trans_eq ?_
      have h2 (a : ℝ≥0∞) : (a ^ (2⁻¹ : ℝ)) ^ 2 = a := by
        rw [← ENNReal.rpow_two, ENNReal.rpow_inv_rpow two_ne_zero]
      simp only [h2]
      rw [lintegral_const_mul _ hI, Fin.prod_univ_castSucc, mul_assoc]

omit [MeasurableSpace α] in
/-- A limit on the inputs gives back what the discount takes away. -/
private theorem one_le_mul_discount {n : ℕ} {u : Fin n → ℝ} {p : α × (Fin n → ℝ)} {Q : ℝ}
    (hQ : ∑ i : Fin n, (X i p.1 fun j => p.2 (Fin.castLE i.isLt.le j)) ^ 2 / u i ≤ Q) :
    1 ≤ ENNReal.ofReal (Real.exp (Q / 2)) * discount u X p := by
  rw [discount, ← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.one_le_ofReal,
    Real.one_le_exp_iff]
  have e : ∀ i : Fin n, -(X i p.1 fun j => p.2 (Fin.castLE i.isLt.le j)) ^ 2 / (2 * u i) =
      -((X i p.1 fun j => p.2 (Fin.castLE i.isLt.le j)) ^ 2 / u i) / 2 := fun i => by
    rw [neg_div, neg_div, div_div, mul_comm]
  simp only [e]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  linarith

private theorem div_sqrt_eq_exp (hv : v ≠ 0) (hvw : v < 2 * w) :
    (w : ℝ) / √(v * (2 * w - v)) =
      Real.exp (log (w / v) - log (2 * (w / v) - 1) / 2) := by
  have hw : w ≠ 0 := fun h => by simp [h] at hvw
  have hv' : (0 : ℝ) < v := by positivity
  have hw' : (0 : ℝ) < w := by positivity
  have hvw' : (v : ℝ) < 2 * w := by exact_mod_cast hvw
  have h1 : 0 < 2 * ((w : ℝ) / v) - 1 := by
    rw [sub_pos, ← mul_div_assoc, one_lt_div hv']
    exact hvw'
  rw [← Real.log_sqrt h1.le, Real.exp_sub, Real.exp_log (by positivity),
    Real.exp_log (Real.sqrt_pos.2 h1), show (v : ℝ) * (2 * w - v) = v ^ 2 * (2 * (w / v) - 1) by
      field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv'.le]
  field_simp

/-- **The exponential bound for any comparison variances.** Let `w i` be variances for the outputs
without a message, one for each use, with `v < 2 w i`. If `∑ i, (X i m y)² / (2 w i - v) ≤ Q` almost
surely, then `p ≤ √(|W| / M · exp (∑ i, (log (w i / v) - log (2 w i / v - 1) / 2) + Q))`. The choice
of the `w i` is free; `measureReal_jointLaw_le_sqrt` takes them all equal. -/
theorem measureReal_jointLaw_le_sqrt_sum [MeasurableEq α] {W : Type*} [Fintype W]
    [MeasurableSpace W] (hv : v ≠ 0) {n : ℕ} {w : Fin n → ℝ≥0} (hvw : ∀ i, v < 2 * w i)
    (hX : ∀ i < n, Measurable fun p : α × (Fin i → ℝ) => X i p.1 p.2) {Q : ℝ}
    (hQ : ∀ᵐ p ∂jointLaw π v X n, ∑ i : Fin n,
      (X i p.1 fun j => p.2 (Fin.castLE i.isLt.le j)) ^ 2 / (2 * w i - v) ≤ Q)
    {s : α → (Fin n → ℝ) → W} (hs : Measurable fun p : α × (Fin n → ℝ) => s p.1 p.2)
    {g : (Fin n → ℝ) → W → α} (hg : Measurable fun p : (Fin n → ℝ) × W => g p.1 p.2)
    {M : ℝ} (hπ : ∀ m, π.real {m} ≤ 1 / M) :
    (jointLaw π v X n).real {p | g p.2 (s p.1 p.2) = p.1} ≤ √(Fintype.card W / M * Real.exp
      (∑ i : Fin n, (log (w i / v) - log (2 * (w i / v) - 1) / 2) + Q)) := by
  have hA := measurableSet_success hs hg
  have hq := measureReal_success_le (Measure.pi fun i : Fin n => gaussianReal 0 (w i)) hs hg hπ
  set A := {p : α × (Fin n → ℝ) | g p.2 (s p.1 p.2) = p.1}
  have h := sq_lintegral_discount_le (F := A.indicator 1) (π := π) hv hvw hX
    (measurable_one.indicator hA)
  have hsq : ∀ p, (A.indicator 1 p : ℝ≥0∞) ^ 2 = A.indicator 1 p := fun p => by
    by_cases hp : p ∈ A <;> simp [hp]
  simp only [hsq] at h
  rw [lintegral_indicator_one hA] at h
  have hJ : jointLaw π v X n A ≤ ENNReal.ofReal (Real.exp (Q / 2)) *
      ∫⁻ p, discount (fun i => 2 * w i - v) X p * A.indicator 1 p ∂jointLaw π v X n := by
    rw [← lintegral_indicator_one hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hQ.mono fun p hp => ?_)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left' (one_le_mul_discount hp)
  have h2 := (pow_le_pow_left₀ zero_le hJ 2).trans
    ((mul_pow _ _ 2).trans_le (mul_le_mul_right h _))
  simp only [div_sqrt_eq_exp hv (hvw _)] at h2
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum, ← mul_assoc,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_natCast_mul, ← Real.exp_add] at h2
  have h3 := ENNReal.toReal_mono (by finiteness) h2
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h3
  refine Real.le_sqrt_of_sq_le (h3.trans ?_)
  rw [mul_comm, show ((2 : ℕ) : ℝ) * (Q / 2) = Q by push_cast; ring, add_comm Q]
  gcongr
  exact hq

/-- The exponent for each use in the exponential bound, for the signal-to-noise ratio `P / v`. -/
@[expose] noncomputable def converseExponent (P v : ℝ) : ℝ :=
  log (1 + P / v) - log (1 + 2 * (P / v)) / 2 + P / (v + 2 * P)

/-- The exponent of the exponential bound is at most the signal-to-noise ratio. -/
theorem converseExponent_le {P v : ℝ} (hP : 0 ≤ P) (hv : 0 < v) : converseExponent P v ≤ P / v := by
  have hx : 0 ≤ P / v := by positivity
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + P / v by linarith)
  have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 2 * (P / v) by linarith)
  have e : P / (v + 2 * P) = (1 - (1 + 2 * (P / v))⁻¹) / 2 := by field_simp; ring
  rw [converseExponent, e]
  linarith

/-- For `P > 0` the exponent of the exponential bound is larger than `1 / 2 · log (1 + P / v)`, so
the bound says nothing about the rates between the two. -/
theorem half_mul_log_lt_converseExponent {P v : ℝ} (hP : 0 < P) (hv : 0 < v) :
    1 / 2 * log (1 + P / v) < converseExponent P v := by
  have hx : 0 < P / v := by positivity
  have h := Real.log_le_sub_one_of_pos (show 0 < (1 + 2 * (P / v)) / (1 + P / v) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  have e : (1 + 2 * (P / v)) / (1 + P / v) - 1 = P / (v + P) := by field_simp; ring
  have h' : P / (v + P) < 2 * (P / (v + 2 * P)) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [converseExponent]
  linarith

/-- **Beyond a larger rate, success is exponentially unlikely.** Let every message have probability
at most `1 / M` and let the energy of the `n` inputs be at most `n P` almost surely. The decoder
`g` sees the outputs `y` and a symbol `s m y` of the finite set `W`. It finds the message with
probability at most `√(|W| / M · exp (n r))`, where `r = converseExponent P v ≤ P / v`. This `r` is
larger than the capacity `1 / 2 · log (1 + P / v)` for `P > 0`, so this is not the sharp strong
converse. -/
theorem measureReal_jointLaw_le_sqrt [MeasurableEq α] {W : Type*} [Fintype W]
    [MeasurableSpace W] (hv : v ≠ 0) {P : ℝ≥0} (n : ℕ)
    (hX : ∀ i < n, Measurable fun p : α × (Fin i → ℝ) => X i p.1 p.2)
    (hP : ∀ᵐ p ∂jointLaw π v X n, energy X n p.1 p.2 ≤ n * P)
    {s : α → (Fin n → ℝ) → W} (hs : Measurable fun p : α × (Fin n → ℝ) => s p.1 p.2)
    {g : (Fin n → ℝ) → W → α} (hg : Measurable fun p : (Fin n → ℝ) × W => g p.1 p.2)
    {M : ℝ} (hπ : ∀ m, π.real {m} ≤ 1 / M) :
    (jointLaw π v X n).real {p | g p.2 (s p.1 p.2) = p.1} ≤
      √(Fintype.card W / M * Real.exp (n * converseExponent P v)) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hvw : v < 2 * (v + P) := by
    have : 0 < v := pos_iff_ne_zero.2 hv
    rw [mul_add, two_mul v, add_assoc]
    exact lt_add_of_pos_right v (add_pos_of_pos_of_nonneg this zero_le)
  have hu : 2 * ((v + P : ℝ≥0) : ℝ) - v = v + 2 * P := by push_cast; ring
  refine (measureReal_jointLaw_le_sqrt_sum hv (w := fun _ => v + P) (fun _ => hvw) hX
    (Q := n * P / (v + 2 * P)) (hP.mono fun p hp => ?_) hs hg hπ).trans_eq ?_
  · simp only [hu, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)
      (by positivity)
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, ENNReal.ofReal_mul (by positivity)]
    simpa [energy, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow] using hp
  · have e1 : ((v + P : ℝ≥0) : ℝ) / v = 1 + P / v := by push_cast; field_simp
    have e2 : 2 * (1 + (P : ℝ) / v) - 1 = 1 + 2 * (P / v) := by ring
    simp only [e1, e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [converseExponent, mul_add (n : ℝ), mul_div_assoc]

/-! ### A numerical instance

One of 16 equally likely messages is sent by one channel use with signal-to-noise ratio 1, as `1`
for the first 8 messages and `-1` for the others. This encoder meets the energy limit. The first
bound shows that every decoder is wrong with probability at least 5/8, the second one at least
2/3. -/

private abbrev signs : Encoder (Fin 16) := fun _ m _ => if m < 8 then 1 else -1

private theorem energy_signs (p : Fin 16 × (Fin 1 → ℝ)) : energy signs 1 p.1 p.2 = 1 := by
  by_cases hp : p.1 < 8 <;> simp [energy, signs, hp]

private theorem measurable_signs (i : ℕ) :
    Measurable fun p : Fin 16 × (Fin i → ℝ) => signs i p.1 p.2 :=
  (measurable_of_finite fun m : Fin 16 => if m < 8 then (1 : ℝ) else -1).comp measurable_fst

private theorem uniformOn_real_singleton (m : Fin 16) :
    (uniformOn (Set.univ : Set (Fin 16))).real {m} ≤ 1 / 16 := by
  simp [measureReal_def, uniformOn_univ]

private example {g : (Fin 1 → ℝ) → Unit → Fin 16}
    (hg : Measurable fun p : (Fin 1 → ℝ) × Unit => g p.1 p.2) :
    (jointLaw (uniformOn Set.univ) 1 signs 1).real {p | g p.2 () = p.1} ≤ 3 / 8 := by
  have h := measureReal_jointLaw_mul_log_le (v := 1) (P := 1) (M := 16) one_ne_zero 1
    (fun i _ => measurable_signs i) (by simp [energy_signs]) (s := fun _ _ => ())
    measurable_const hg (by norm_num)
    uniformOn_real_singleton
  have h2 : 0 < log 2 := Real.log_pos one_lt_two
  have e : log 16 = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  norm_num [e] at h
  nlinarith

private example {g : (Fin 1 → ℝ) → Unit → Fin 16}
    (hg : Measurable fun p : (Fin 1 → ℝ) × Unit => g p.1 p.2) :
    (jointLaw (uniformOn Set.univ) 1 signs 1).real {p | g p.2 () = p.1} ≤ 1 / 3 := by
  have h := measureReal_jointLaw_le_sqrt (v := 1) (P := 1) (M := 16) one_ne_zero 1
    (fun i _ => measurable_signs i) (by simp [energy_signs]) (s := fun _ _ => ())
    measurable_const hg
    uniformOn_real_singleton
  refine h.trans (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩)
  have h1 : converseExponent 1 1 ≤ log (16 / 9) := by
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    have h3 := Real.log_le_log (by norm_num) (show (3 : ℝ) ^ 5 ≤ 2 ^ 8 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h3
    rw [Real.log_div (by norm_num) (by norm_num)] at h2 ⊢
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow,
      Real.log_pow, converseExponent]
    norm_num at h2 h3 ⊢
    linarith
  have h4 := Real.exp_le_exp.2 h1
  rw [Real.exp_log (by norm_num)] at h4
  norm_num at h4 ⊢
  linarith

end Cslib.Probability.GaussianChannel
