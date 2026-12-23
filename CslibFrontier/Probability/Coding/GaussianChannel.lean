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
# The Gaussian channel with feedback: a converse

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

## Limits

* The bound is not sharp. The term `log 2` does not vanish for small `n`: without any channel use
  and with one symbol, `p ≤ 1 / M` holds, but the bound only gives `p ≤ log 2 / log M`.
* It limits reliable transmission, not every guess: if `log (M / |W|)` is twice the right-hand
  side, it still allows `p = 1 / 2`.
* Nothing is said about codes that attain the bound.

## Main definitions

* `Cslib.Probability.GaussianChannel.Encoder`: the inputs, with feedback.
* `Cslib.Probability.GaussianChannel.jointLaw`: the law of the message and the outputs.
* `Cslib.Probability.GaussianChannel.energy`: the energy of the inputs.

## Main results

* `Cslib.Probability.GaussianChannel.jointLaw_const`: for inputs that depend neither on the message
  nor on the outputs, the outputs are independent Gaussians with these means.
* `Cslib.Probability.GaussianChannel.measureReal_jointLaw_mul_log_le`: the converse.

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

/-- **Inputs that carry nothing.** If the inputs `x i` are fixed numbers, the outputs are
independent of the message and of each other, and output `i` has law `𝓝(x i, v)`. -/
theorem jointLaw_const (x : ℕ → ℝ) : ∀ n, jointLaw π v (fun i _ _ => x i) n =
    π.prod (Measure.pi fun i : Fin n => gaussianReal (x i) v)
  | 0 => by
    rw [jointLaw, Measure.pi_of_empty, Measure.prod_dirac]
    congr 1
  | n + 1 => by
    have hs : Measurable fun p : (Fin n → ℝ) × ℝ =>
        (Fin.snoc (α := fun _ => ℝ) p.1 (x n + p.2) : Fin (n + 1) → ℝ) :=
      measurable_snoc.comp (by fun_prop : Measurable fun p : (Fin n → ℝ) × ℝ => (p.1, x n + p.2))
    have hg : (Measure.pi fun i : Fin n => gaussianReal (x i) v).prod (gaussianReal (x n) v) =
        ((Measure.pi fun i : Fin n => gaussianReal (x i) v).prod (gaussianReal 0 v)).map
          (Prod.map id (x n + ·)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
        gaussianReal_map_const_add, zero_add]
    have hπ := Measure.map_prod_map π
      ((Measure.pi fun i : Fin n => gaussianReal (x i) v).prod (gaussianReal 0 v)) measurable_id hs
    rw [Measure.map_id] at hπ
    rw [← map_snoc_pi fun i : Fin (n + 1) => gaussianReal (x i) v, jointLaw, jointLaw_const x n]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hg, Measure.map_map measurable_snoc (by fun_prop)]
    refine Eq.trans ?_ hπ.symm
    rw [← Measure.prodAssoc_prod, Measure.map_map (measurable_id.prodMap hs) (by fun_prop)]
    rfl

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

private theorem jointLaw_succ (hX : ∀ i, Measurable fun p : α × (Fin i → ℝ) => X i p.1 p.2)
    (n : ℕ) : jointLaw π v X (n + 1) = (jointLaw π v X n ⊗ₘ useKernel v _ (hX n)).map
      fun p => (p.1.1, Fin.snoc (α := fun _ => ℝ) p.1.2 p.2) := by
  have hm : Measurable fun p : (α × (Fin n → ℝ)) × ℝ => (p.1, X n p.1.1 p.1.2 + p.2) :=
    measurable_fst.prodMk (((hX n).comp measurable_fst).add measurable_snd)
  have h : jointLaw π v X n ⊗ₘ useKernel v _ (hX n) =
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

private theorem lintegral_jointLaw_succ
    (hX : ∀ i, Measurable fun p : α × (Fin i → ℝ) => X i p.1 p.2) (n : ℕ)
    {F : α × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (p.1, fun i => p.2 i.castSucc) ∂jointLaw π v X (n + 1) =
      ∫⁻ p, F p ∂jointLaw π v X n := by
  rw [jointLaw_succ hX, lintegral_map (f := fun p : α × (Fin (n + 1) → ℝ) =>
    F (p.1, fun i => p.2 i.castSucc)) (hF.comp (by fun_prop)) measurable_append]
  simp only [Fin.snoc_castSucc, Prod.mk.eta]
  rw [Measure.lintegral_compProd (f := fun p : (α × (Fin n → ℝ)) × ℝ => F p.1)
    (hF.comp measurable_fst)]
  simp

/-! ### The divergence from outputs without a message -/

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

/-- The divergence from the law without a message is at most `base v w` for each use, plus the mean
energy over `2 w`. -/
private theorem klDiv_jointLaw_le (hv : v ≠ 0) (hw : w ≠ 0)
    (hX : ∀ i, Measurable fun p : α × (Fin i → ℝ) => X i p.1 p.2) : ∀ n,
    klDiv (jointLaw π v X n) (jointLaw π w (fun _ _ _ => 0) n) ≤
      n * ENNReal.ofReal (base v w) + ∫⁻ p, energy X n p.1 p.2 / (2 * w) ∂jointLaw π v X n
  | 0 => by simp [jointLaw, klDiv_self]
  | n + 1 => by
    have hE : Measurable fun p : α × (Fin n → ℝ) => energy X n p.1 p.2 / (2 * w : ℝ≥0∞) := by
      refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
      exact ((hX i).comp (by fun_prop : Measurable fun p : α × (Fin n → ℝ) =>
        (p.1, fun j => p.2 (Fin.castLE i.isLt.le j)))).eNorm.pow_const 2
    have hx : Measurable fun p : α × (Fin n → ℝ) => ‖X n p.1 p.2‖ₑ ^ 2 / (2 * w : ℝ≥0∞) :=
      ((hX n).eNorm.pow_const 2).div_const _
    have hsum : ∀ p : α × (Fin (n + 1) → ℝ), energy X (n + 1) p.1 p.2 / (2 * w) =
        energy X n p.1 (fun i => p.2 i.castSucc) / (2 * w) +
          ‖X n p.1 fun i => p.2 i.castSucc‖ₑ ^ 2 / (2 * w) := fun p => by
      rw [energy, Fin.sum_univ_castSucc, ENNReal.add_div]
      rfl
    have hint := lintegral_jointLaw_succ (π := π) (v := v) hX n (hE.add hx)
    simp only [Pi.add_apply] at hint
    rw [lintegral_congr hsum, hint, lintegral_add_left hE, jointLaw_succ hX,
      jointLaw_succ fun _ => measurable_const]
    refine (klDiv_map_le _ _ measurable_append).trans ?_
    rw [klDiv_compProd_eq_add, klDiv_compProd_right_eq_lintegral]
    simp only [useKernel_apply, klDiv_gaussianReal_zero hv hw]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    refine (add_le_add_left (klDiv_jointLaw_le hv hw hX n) _).trans_eq ?_
    push_cast
    ring

/-- With mean energy at most `n P`, the divergence from the outputs `𝓝(0, v + P)` without a message
is at most `n / 2 · log (1 + P / v)`. -/
private theorem klDiv_jointLaw_le_ofReal (hv : v ≠ 0) {P : ℝ≥0} (n : ℕ)
    (hX : ∀ i, Measurable fun p : α × (Fin i → ℝ) => X i p.1 p.2)
    (hP : ∫⁻ p, energy X n p.1 p.2 ∂jointLaw π v X n ≤ n * P) :
    klDiv (jointLaw π v X n) (jointLaw π (v + P) (fun _ _ _ => 0) n) ≤
      ENNReal.ofReal (n / 2 * log (1 + P / v)) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hw : v + P ≠ 0 := by positivity
  have hw' : (0 : ℝ) < v + P := by positivity
  have hb := base_nonneg hv hw
  refine (klDiv_jointLaw_le hv hw hX n).trans ?_
  simp only [div_eq_mul_inv (energy _ _ _ _)]
  rw [lintegral_mul_const' _ _ (by simp [hv]), ← div_eq_mul_inv]
  have hd : (n * P : ℝ≥0∞) / (2 * (v + P : ℝ≥0)) = ENNReal.ofReal (n * P / (2 * (v + P))) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul zero_le_two]
    simp [ENNReal.ofReal_add]
  refine (add_le_add_right (ENNReal.div_le_div_right hP _) _).trans_eq ?_
  rw [hd, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), base]
  congr 1
  push_cast
  rw [show 1 + (P : ℝ) / v = (v + P) / v by field_simp]
  field_simp
  ring

/-! ### The converse -/

/-- **Converse for the Gaussian channel with feedback.** Let every message have probability at most
`1 / M` and let the mean energy of the `n` inputs, over the message and the noise, be at most `n P`.
The decoder `g` sees the outputs `y` and a symbol `s m y` of the finite set `W`, which may depend on
the message and on all outputs. If it finds the message with probability `p`, then
`p log (M / |W|) ≤ n / 2 · log (1 + P / v) + log 2`. -/
theorem measureReal_jointLaw_mul_log_le [MeasurableEq α] {W : Type*} [Fintype W]
    [MeasurableSpace W] (hv : v ≠ 0) {P : ℝ≥0} (n : ℕ)
    (hX : ∀ i, Measurable fun p : α × (Fin i → ℝ) => X i p.1 p.2)
    (hP : ∫⁻ p, energy X n p.1 p.2 ∂jointLaw π v X n ≤ n * P)
    {s : α → (Fin n → ℝ) → W} (hs : Measurable fun p : α × (Fin n → ℝ) => s p.1 p.2)
    {g : (Fin n → ℝ) → W → α} (hg : Measurable fun p : (Fin n → ℝ) × W => g p.1 p.2)
    {M : ℝ} (hM : 0 < M) (hπ : ∀ m, π.real {m} ≤ 1 / M) :
    (jointLaw π v X n).real {p | g p.2 (s p.1 p.2) = p.1} * log (M / Fintype.card W) ≤
      n / 2 * log (1 + P / v) + log 2 := by
  have hA : MeasurableSet {p : α × (Fin n → ℝ) | g p.2 (s p.1 p.2) = p.1} :=
    measurableSet_eq_fun (hg.comp (measurable_snd.prodMk hs)) measurable_fst
  have hW : (0 : ℝ) < Fintype.card W := by
    obtain ⟨m⟩ := nonempty_of_isProbabilityMeasure π
    exact_mod_cast Fintype.card_pos_iff.2 ⟨s m 0⟩
  have hq : (jointLaw π (v + P) (fun _ _ _ => 0) n).real {p | g p.2 (s p.1 p.2) = p.1} ≤
      Fintype.card W * (1 / M) := by
    rw [jointLaw_const fun _ => 0]
    refine measureReal_prod_le_mul π _ hA (fun y => ?_) hπ
    calc _ ≤ (Set.range (g y)).encard := Set.encard_le_encard fun m hm => ⟨_, hm⟩
      _ ≤ (Set.univ : Set W).encard := by rw [← Set.image_univ]; exact Set.encard_image_le _ _
      _ = _ := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
  have hkl := klDiv_jointLaw_le_ofReal hv n hX hP
  have h := measureReal_mul_log_one_div_le (hkl.trans_lt ENNReal.ofReal_lt_top).ne hA
    (by positivity) hq
  rw [mul_one_div, one_div_div] at h
  have hlog : 0 ≤ log (1 + P / v) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  linarith [ENNReal.toReal_le_of_le_ofReal (by positivity) hkl]

/-- **A numerical instance.** One of 16 equally likely messages is sent by one channel use with
signal-to-noise ratio 1, as `1` for the first 8 messages and `-1` for the others. This encoder meets
the energy limit, and every decoder is wrong with probability at least 5/8. -/
private example {g : (Fin 1 → ℝ) → Unit → Fin 16}
    (hg : Measurable fun p : (Fin 1 → ℝ) × Unit => g p.1 p.2) :
    (jointLaw (uniformOn Set.univ) 1 (fun _ (m : Fin 16) _ => if m < 8 then 1 else -1) 1).real
      {p | g p.2 () = p.1} ≤ 3 / 8 := by
  have h := measureReal_jointLaw_mul_log_le (π := uniformOn (Set.univ : Set (Fin 16)))
    (X := fun _ m _ => if m < 8 then 1 else -1) (v := 1) (P := 1) (M := 16) one_ne_zero 1
    (fun i => (measurable_of_finite fun m : Fin 16 => if m < 8 then (1 : ℝ) else -1).comp
      measurable_fst) ?_ (s := fun _ _ => ())
    measurable_const hg (by norm_num) fun m => ?_
  · have h2 : 0 < log 2 := Real.log_pos one_lt_two
    have e : log 16 = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    norm_num [e] at h
    nlinarith
  · have he : ∀ p : Fin 16 × (Fin 1 → ℝ),
        energy (fun _ (m : Fin 16) _ => if m < 8 then 1 else -1) 1 p.1 p.2 = 1 := fun p => by
      by_cases hp : p.1 < 8 <;> simp [energy, hp]
    simp [he]
  · simp [measureReal_def, uniformOn_univ]

end Cslib.Probability.GaussianChannel
