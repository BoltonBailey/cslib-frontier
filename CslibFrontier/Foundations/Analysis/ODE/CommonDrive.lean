/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, beside `CslibFrontier/Foundations/Analysis/ODE/PeakGain.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Interconnection
public import CslibFrontier.Foundations.Analysis.ODE.StateSpace
import CslibFrontier.Foundations.Analysis.ODE.LinearFlow
import CslibFrontier.Foundations.Analysis.ODE.PeakGain
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Waveform distance under a common digital drive

Two LTI systems `S₁`, `S₂` (for instance a circuit and its reference model, or two revisions of a
board) are driven by the **same** input `u`. They may have different state spaces, but they have
the same input and output indices. The difference of their outputs is the output of the difference
system `S₁ - S₂` (`Cslib.ForMathlib.LTISystem.sub`), whose response kernel is `h₁ - h₂`
(`Cslib.ForMathlib.LTISystem.responseKernel_sub`). From rest,

  `|y₁ t i - y₂ t i| ≤ ∑ⱼ (|D₁ i j - D₂ i j| + ∫₀^∞ |h₁ τ i j - h₂ τ i j| dτ) U j`

at every `t ≥ 0` when `|u s j| ≤ U j`
(`Cslib.ForMathlib.LTISystem.IsSolutionOffCountable.abs_output_sub_apply_le`). One `L¹` certificate
for one realization of `S₁ - S₂`, such as the one checked by `Cslib.LinearAlgebra.L1Cert.sound`,
bounds the integral. This is usually much smaller than the sum of the two gains: the bound sees
only what differs between the systems.

## Held inputs

A digital drive is a **zero-order hold**: a DAC holds the word `w k` during the `k`-th clock
period `[k T, (k + 1) T)`, `T > 0`, so `u s = w ⌊s / T⌋₊`
(`Cslib.ForMathlib.LTISystem.zeroOrderHold`,
`Cslib.ForMathlib.LTISystem.zeroOrderHold_eq_of_mem_Ico`). Such an input jumps at the clock edges.
Where `B` does not map the jump `w k - w (k - 1)` to `0`, the right-hand side `A x + B u` of the
state equation jumps too, so no state curve has a derivative there and the classical solutions of
`LTISystem.IsSolutionOn` do not exist. A solution is then a continuous state curve that solves
the state equation away from a countable set of times, the clock edges
(`Cslib.ForMathlib.LTISystem.IsSolutionOffCountable`). For every initial state, the
variation-of-constants curve is one
(`Cslib.ForMathlib.LTISystem.isSolutionOffCountable_zeroOrderHold`). Conversely, every such
solution is the variation-of-constants curve of its initial state on `[0, ∞)` when the entries of
the input are interval integrable (`Cslib.ForMathlib.LTISystem.IsSolutionOffCountable.eq`,
`Cslib.ForMathlib.ContinuousLinearMap.eq_exp_smul_apply_add_integral_of_countable`), by the
fundamental theorem of calculus with a countable exceptional set
(`MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le`). Its output therefore has the
same formula as for a continuous input
(`Cslib.ForMathlib.LTISystem.IsSolutionOffCountable.output_eq`).

## Sampled traces

An observer samples output `i` at a rate `fs > 0`, `d` times from `t₀ ≥ 0`: at `t₀ + k / fs`.
If the pointwise bound is `ε`, the difference of the two sampled traces has squared Euclidean
norm at most `d ε²`
(`Cslib.ForMathlib.LTISystem.IsSolutionOffCountable.sum_sq_sampled_output_sub_le`). This is the
hypothesis `∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2` of
`Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le`, with `a = √d ε`. The sample rate only
places the samples: the pointwise bound holds at every time, so it bounds every sample. Whether
the noise is independent from sample to sample at that rate is a property of the noise model,
stated with its band, and not part of this bound.

## The observation band

An observer's front end, a filter `F` on the output, is included by composing it with both
systems: `Cslib.ForMathlib.LTISystem.series S₁ F` and `Cslib.ForMathlib.LTISystem.series S₂ F` are
again two systems driven by the same input, and the bound applies to them with the kernel of the
filtered difference.

## Main definitions

* `Cslib.ForMathlib.LTISystem.sub`: the difference of two systems with a common input.
* `Cslib.ForMathlib.LTISystem.IsSolutionOffCountable`: a continuous solution of the state equation
  away from a countable set of times.
* `Cslib.ForMathlib.LTISystem.zeroOrderHold`: the held input of a sequence of drive words.

## Main results

* `Cslib.ForMathlib.ContinuousLinearMap.eq_exp_smul_apply_add_integral_of_countable`: variation of
  constants for solutions away from a countable set, with an interval-integrable forcing.
* `Cslib.ForMathlib.LTISystem.responseKernel_sub`: the kernel of the difference system is
  `h₁ - h₂`.
* `Cslib.ForMathlib.LTISystem.isSolutionOffCountable_of_continuousAt`,
  `Cslib.ForMathlib.LTISystem.isSolutionOffCountable_zeroOrderHold`: existence, for an input that
  is continuous away from a countable set and for a held drive.
* `Cslib.ForMathlib.LTISystem.IsSolutionOffCountable.output_eq`: the output formula.
* `Cslib.ForMathlib.LTISystem.IsSolutionOffCountable.abs_output_sub_apply_le`: the pointwise bound.
* `Cslib.ForMathlib.LTISystem.IsSolutionOffCountable.sum_sq_sampled_output_sub_le`: the
  sampled-trace bound for a held drive.
-/

public section

open Set Matrix MeasureTheory NormedSpace

/-! ### Variation of constants away from a countable set -/

namespace Cslib.ForMathlib.ContinuousLinearMap

open _root_.ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Variation of constants away from a countable set.** Let `x` be continuous on `[0, t]` and
satisfy `ẋ s = A (x s) + f s` at every `s ∈ (0, t)` outside a countable set `C`, and let
`s ↦ exp (-s • A) (f s)` be interval integrable on `[0, t]`. Then
`x t = exp (t • A) (x 0) + ∫ s in 0..t, exp ((t - s) • A) (f s)`. The forcing need not be
continuous: it may jump at the points of `C`. -/
theorem eq_exp_smul_apply_add_integral_of_countable (A : E →L[ℝ] E) {x f : ℝ → E} {C : Set ℝ}
    (hC : C.Countable) {t : ℝ} (ht : 0 ≤ t) (hx : ContinuousOn x (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t \ C, HasDerivAt x (A (x s) + f s) s)
    (hf : IntervalIntegrable (fun s => exp ((-s) • A) (f s)) volume 0 t) :
    x t = exp (t • A) (x 0) + ∫ s in 0..t, exp ((t - s) • A) (f s) := by
  have hc : Continuous fun τ : ℝ => exp (τ • A) := (differentiable_exp_smul_const ℝ A).continuous
  have hD : ∀ s ∈ Ioo 0 t \ C, HasDerivAt (fun τ => exp ((-τ) • A) (x τ))
      (exp ((-s) • A) (f s)) s := by
    intro s hs
    have he : HasDerivAt (fun τ : ℝ => exp ((-τ) • A)) (-(exp ((-s) • A) * A)) s := by
      convert (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (-s)).scomp s (hasDerivAt_neg s) using 1
      · funext τ
        simp [neg_smul]
      · simp only [neg_smul, one_smul]
    refine (he.clm_apply (hd s hs)).congr_deriv ?_
    simp only [neg_apply, mul_apply_eq_comp, map_add]
    abel
  have hF := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun τ => exp ((-τ) • A) (x τ)) _ ht hC
    (((hc.comp continuous_neg).continuousOn).clm_apply hx) hD hf
  rw [exp_smul_apply_add_integral_eq A (x 0) hf, hF, neg_zero, zero_smul, exp_zero,
    one_apply_eq_self, add_sub_cancel, exp_smul_apply_exp_neg_smul_apply]

end Cslib.ForMathlib.ContinuousLinearMap

namespace Cslib.ForMathlib.LTISystem

open _root_.LTISystem

/-! ### The difference system -/

section Sub

variable {n₁ n₂ m p : Type*}

/-- The **difference** of two systems driven by a common input: the parallel connection of `S₁`
and `S₂` with the output of `S₂` negated, so that its output is `y₁ - y₂`. Its state is
`(x₁, x₂)`; the realization is `A = [[A₁, 0], [0, A₂]]`, `B = [[B₁], [B₂]]`, `C = [C₁, -C₂]`,
`D = D₁ - D₂`. -/
@[expose] def sub (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ m p) : LTISystem (n₁ ⊕ n₂) m p :=
  parallel S₁ { S₂ with C := -S₂.C, D := -S₂.D }

variable [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- **The kernel of the difference system** is the difference of the kernels, at every `t`. An
`L¹` certificate for any realization of `S₁ - S₂` therefore bounds `∫₀^∞ |h₁ - h₂|`. -/
theorem responseKernel_sub (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ m p) (t : ℝ) :
    (sub S₁ S₂).responseKernel t = S₁.responseKernel t - S₂.responseKernel t := by
  set V₁ : Matrix (n₁ ⊕ n₂) n₁ ℝ := fromRows 1 0
  set V₂ : Matrix (n₁ ⊕ n₂) n₂ ℝ := fromRows 0 1
  have h₁ : exp (t • fromBlocks S₁.A 0 0 S₂.A) * V₁ = V₁ * exp (t • S₁.A) :=
    exp_mul_of_mul_eq (by simp [V₁, fromBlocks_mul_fromRows, fromRows_mul])
  have h₂ : exp (t • fromBlocks S₁.A 0 0 S₂.A) * V₂ = V₂ * exp (t • S₂.A) :=
    exp_mul_of_mul_eq (by simp [V₂, fromBlocks_mul_fromRows, fromRows_mul])
  have hB : fromRows S₁.B S₂.B = V₁ * S₁.B + V₂ * S₂.B := by
    rw [show V₁ * S₁.B = fromRows S₁.B 0 by simp [V₁, fromRows_mul],
      show V₂ * S₂.B = fromRows 0 S₂.B by simp [V₂, fromRows_mul]]
    ext (i | i) j <;> simp
  simp only [responseKernel_eq, sub, parallel_A, parallel_B, parallel_C]
  rw [hB, Matrix.mul_add]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ _ V₁, h₁, Matrix.mul_assoc _ _ V₂, h₂]
  simp only [← Matrix.mul_assoc]
  simp [V₁, V₂, fromCols_mul_fromRows, sub_eq_add_neg]

end Sub

/-! ### Solutions away from a countable set -/

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]

variable (S : LTISystem n m p) in
/-- The state curve `x` solves the state equation `ẋ = A x + B u` of `S` with input `u` on
`[0, ∞)` **away from a countable set**: it is continuous on `[0, ∞)`, and at every `t > 0`
outside a countable set `C` it has derivative `A *ᵥ x t + B *ᵥ u t`. For a held input
(`LTISystem.zeroOrderHold`), `C` contains the clock edges, where the input jumps. -/
@[expose] def IsSolutionOffCountable (u : ℝ → m → ℝ) (x : ℝ → n → ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧
    ∃ C : Set ℝ, C.Countable ∧ ∀ t ∈ Ioi 0 \ C, HasDerivAt x (S.A *ᵥ x t + S.B *ᵥ u t) t

variable {S : LTISystem n m p} {u : ℝ → m → ℝ} {x : ℝ → n → ℝ}

omit [DecidableEq n] in
/-- A continuous matrix curve times an input with interval-integrable entries is interval
integrable. -/
private theorem intervalIntegrable_mulVec {k : Type*} [Fintype k] {M : ℝ → Matrix k m ℝ}
    (hM : Continuous M)
    {a b : ℝ} (hu : ∀ j, IntervalIntegrable (fun s => u s j) volume a b) :
    IntervalIntegrable (fun s => M s *ᵥ u s) volume a b := by
  have e : (fun s => M s *ᵥ u s) = fun s => ∑ j, u s j • fun i => M s i j := by
    funext s i
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hcol : ∀ j, Continuous fun s => (fun i => M s i j : k → ℝ) := fun j =>
    continuous_pi fun i => (continuous_apply j).comp ((continuous_apply i).comp hM)
  rw [e]
  convert IntervalIntegrable.sum Finset.univ fun j _ =>
    (hu j).smul_continuousOn (hcol j).continuousOn using 1
  funext s
  simp [Finset.sum_apply]

omit [DecidableEq n] in
/-- The entry `i` of `∫ M s *ᵥ u s` is `∑ⱼ ∫ M s i j * u s j`. -/
private theorem intervalIntegral_mulVec_apply {k : Type*} [Fintype k] {M : ℝ → Matrix k m ℝ}
    (hM : Continuous M) {a b : ℝ} (hu : ∀ j, IntervalIntegrable (fun s => u s j) volume a b)
    (i : k) : (∫ s in a..b, M s *ᵥ u s) i = ∑ j, ∫ s in a..b, M s i j * u s j := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : k => ℝ) i).intervalIntegral_comp_comm
    (intervalIntegrable_mulVec hM hu)
  simp only [ContinuousLinearMap.proj_apply] at h
  rw [← h]
  simp only [mulVec, dotProduct]
  exact intervalIntegral.integral_finsetSum fun j _ => (hu j).continuousOn_mul
    ((continuous_apply j).comp ((continuous_apply i).comp hM)).continuousOn

omit [Fintype m] in
/-- The flow times the input matrix, `s ↦ exp (g s • A) * B`, is continuous for continuous `g`. -/
private theorem continuous_exp_smul_mul {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous fun s => exp (g s • S.A) * S.B :=
  ((continuous_pi fun a => continuous_pi fun b => S.A.continuous_exp_smul_apply a b).comp
    hg).matrix_mul continuous_const

/-- In Euclidean coordinates, the forcing `s ↦ exp (-s • A) (B *ᵥ u s)` is interval integrable
when the entries of `u` are. -/
private theorem intervalIntegrable_exp_neg_smul_toLp {a b : ℝ}
    (hu : ∀ j, IntervalIntegrable (fun s => u s j) volume a b) :
    IntervalIntegrable (fun s => exp ((-s) • toEuclideanCLM (𝕜 := ℝ) S.A)
      (WithLp.toLp 2 (S.B *ᵥ u s))) volume a b := by
  have hexp : ∀ (τ : ℝ) (v : n → ℝ), exp (τ • toEuclideanCLM (𝕜 := ℝ) S.A) (WithLp.toLp 2 v) =
      WithLp.toLp 2 (exp (τ • S.A) *ᵥ v) := fun τ v => by
    rw [← ofLp_exp_smul_toEuclideanCLM_apply, WithLp.toLp_ofLp]
  simp only [hexp, mulVec_mulVec]
  have hi := intervalIntegrable_mulVec (continuous_exp_smul_mul (S := S) continuous_neg) hu
  exact ⟨(EuclideanSpace.equiv n ℝ).symm.toContinuousLinearMap.integrable_comp hi.1,
    (EuclideanSpace.equiv n ℝ).symm.toContinuousLinearMap.integrable_comp hi.2⟩

/-- **The state formula.** If `x` solves the state equation of `S` away from a countable set and
the entries of `u` are interval integrable on `[0, t]`, `t ≥ 0`, then
`x t = exp (t • A) *ᵥ x 0 + ∫ s in 0..t, exp ((t - s) • A) *ᵥ (B *ᵥ u s)`. -/
theorem IsSolutionOffCountable.eq (hx : IsSolutionOffCountable S u x) {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ j, IntervalIntegrable (fun s => u s j) volume 0 t) :
    x t = exp (t • S.A) *ᵥ x 0 + ∫ s in 0..t, exp ((t - s) • S.A) *ᵥ (S.B *ᵥ u s) := by
  obtain ⟨hc, C, hC, hd⟩ := hx
  have h := congrArg WithLp.ofLp <| ContinuousLinearMap.eq_exp_smul_apply_add_integral_of_countable
    (toEuclideanCLM (𝕜 := ℝ) S.A)
      (x := fun s => WithLp.toLp 2 (x s)) (f := fun s => WithLp.toLp 2 (S.B *ᵥ u s)) hC ht
      ((PiLp.continuous_toLp 2 _).comp_continuousOn (hc.mono Icc_subset_Ici_self))
      (fun s hs => by
        rw [toEuclideanCLM_toLp, ← WithLp.toLp_add]
        exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (E := fun _ : n => ℝ) _).comp_hasDerivAt s
          (hd s ⟨hs.1.1, hs.2⟩))
      (intervalIntegrable_exp_neg_smul_toLp hu)
  rwa [ofLp_variationOfConstants, WithLp.ofLp_toLp] at h

variable (S) in
/-- **Existence away from a countable set.** If the entries of `u` are interval integrable on
every interval and `u` is continuous at every `t > 0` outside a countable set `C`, then for every
initial state `x₀` the variation-of-constants curve
`t ↦ exp (t • A) *ᵥ x₀ + ∫ s in 0..t, exp ((t - s) • A) *ᵥ (B *ᵥ u s)` solves the state equation
of `S` away from `C`. -/
theorem isSolutionOffCountable_of_continuousAt (x₀ : n → ℝ)
    (hu : ∀ j a b, IntervalIntegrable (fun s => u s j) volume a b) {C : Set ℝ}
    (hC : C.Countable) (hc : ∀ t ∈ Ioi 0 \ C, ContinuousAt u t) :
    IsSolutionOffCountable S u
      (fun t => exp (t • S.A) *ᵥ x₀ + ∫ s in 0..t, exp ((t - s) • S.A) *ᵥ (S.B *ᵥ u s)) := by
  set L := toEuclideanCLM (𝕜 := ℝ) S.A
  have hk : ∀ a b, IntervalIntegrable (fun s => exp ((-s) • L) (WithLp.toLp 2 (S.B *ᵥ u s)))
      volume a b := fun a b => intervalIntegrable_exp_neg_smul_toLp fun j => hu j a b
  simp only [← ofLp_variationOfConstants]
  refine ⟨((PiLp.continuous_ofLp 2 _).comp
    (L.continuous_exp_smul_apply_add_integral _ hk)).continuousOn, C, hC, fun t ht => ?_⟩
  have h := (PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) 2 (E := fun _ : n => ℝ) _).comp_hasDerivAt t
    (L.hasDerivAt_exp_smul_apply_add_integral_of_continuousAt (WithLp.toLp 2 x₀) hk
      ((PiLp.continuous_toLp 2 _).continuousAt.comp
        ((continuous_const.matrix_mulVec continuous_id).continuousAt.comp (hc t ht))))
  exact h

variable [Fintype p]

/-- **The output formula.** If `x` solves the state equation of `S` away from a countable set and
the entries of `u` are interval integrable on `[0, t]`, `t ≥ 0`, then the output is
`y t = C *ᵥ (exp (t • A) *ᵥ x 0) + D *ᵥ u t + ∫ s in 0..t, h (t - s) *ᵥ u s`, as for a continuous
input (`LTISystem.IsSolutionOn.output_eq`). -/
theorem IsSolutionOffCountable.output_eq (hx : IsSolutionOffCountable S u x) {t : ℝ}
    (ht : 0 ≤ t) (hu : ∀ j, IntervalIntegrable (fun s => u s j) volume 0 t) :
    S.C *ᵥ x t + S.D *ᵥ u t = S.C *ᵥ (exp (t • S.A) *ᵥ x 0) + S.D *ᵥ u t +
      ∫ s in 0..t, S.responseKernel (t - s) *ᵥ u s := by
  have hint := intervalIntegrable_mulVec
    (continuous_exp_smul_mul (S := S) (g := fun s => t - s) (by fun_prop)) hu
  simp only [← mulVec_mulVec] at hint
  rw [hx.eq ht hu, mulVec_add, add_right_comm]
  congr 1
  simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Function.comp_apply,
    id, responseKernel_eq, ← mulVec_mulVec] using
    ((LinearMap.toContinuousLinearMap S.C.mulVecLin).intervalIntegral_comp_comm hint).symm

/-! ### The bound under a common input -/

variable {n₂ : Type*} [Fintype n₂] [DecidableEq n₂] {S₂ : LTISystem n₂ m p} {x₂ : ℝ → n₂ → ℝ}

omit [Fintype p] in
/-- The system `S` with only its output `i`. -/
private abbrev restrictOutput (S : LTISystem n m p) (i : p) : LTISystem n m Unit :=
  { S with C := of fun _ => S.C i, D := of fun _ => S.D i }

omit [Fintype m] [Fintype p] in
private theorem responseKernel_restrictOutput (S : LTISystem n m p) (i : p) (τ : ℝ) (j : m) :
    (restrictOutput S i).responseKernel τ () j = S.responseKernel τ i j := by
  simp [responseKernel_eq, Matrix.mul_apply]

omit [Fintype p] in
/-- **Waveform distance under a common input**, for finitely many outputs; see
`Cslib.ForMathlib.LTISystem.IsSolutionOffCountable.abs_output_sub_apply_le`. -/
private theorem IsSolutionOffCountable.abs_output_sub_apply_le_of_finite [Finite p]
    (hx : IsSolutionOffCountable S u x) (hx₂ : IsSolutionOffCountable S₂ u x₂) (h₀ : x 0 = 0)
    (h₂₀ : x₂ 0 = 0) {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ j, IntervalIntegrable (fun s => u s j) volume 0 t) {U : m → ℝ}
    (hU : ∀ s ∈ Icc 0 t, ∀ j, |u s j| ≤ U j) (i : p)
    (hi : ∀ j, IntegrableOn (fun τ => S.responseKernel τ i j - S₂.responseKernel τ i j)
      (Ioi 0)) :
    |(S.C *ᵥ x t + S.D *ᵥ u t) i - (S₂.C *ᵥ x₂ t + S₂.D *ᵥ u t) i| ≤
      ∑ j, (|S.D i j - S₂.D i j| +
        ∫ τ in Ioi 0, |S.responseKernel τ i j - S₂.responseKernel τ i j|) * U j := by
  have := Fintype.ofFinite p
  have hK : Continuous fun s => S.responseKernel (t - s) := continuous_pi fun a =>
    continuous_pi fun b =>
      (S.continuous_responseKernel_apply a b).comp (continuous_const.sub continuous_id)
  have hK₂ : Continuous fun s => S₂.responseKernel (t - s) := continuous_pi fun a =>
    continuous_pi fun b =>
      (S₂.continuous_responseKernel_apply a b).comp (continuous_const.sub continuous_id)
  rw [hx.output_eq ht hu, hx₂.output_eq ht hu, h₀, h₂₀]
  simp only [mulVec_zero, zero_add, Pi.add_apply, intervalIntegral_mulVec_apply hK hu,
    intervalIntegral_mulVec_apply hK₂ hu]
  simp only [mulVec, dotProduct, add_sub_add_comm, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hc : ContinuousOn (fun s => S.responseKernel (t - s) i j) (uIcc 0 t) :=
    ((S.continuous_responseKernel_apply i j).comp
      (continuous_const.sub continuous_id)).continuousOn
  have hc₂ : ContinuousOn (fun s => S₂.responseKernel (t - s) i j) (uIcc 0 t) :=
    ((S₂.continuous_responseKernel_apply i j).comp
      (continuous_const.sub continuous_id)).continuousOn
  rw [← intervalIntegral.integral_sub ((hu j).continuousOn_mul hc) ((hu j).continuousOn_mul hc₂),
    ← sub_mul]
  simp only [← sub_mul]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hU t ⟨ht, le_rfl⟩ j) (abs_nonneg _))
    (abs_intervalIntegral_mul_le (h := fun τ => S.responseKernel τ i j - S₂.responseKernel τ i j)
      ht ((S.continuous_responseKernel_apply i j).sub
        (S₂.continuous_responseKernel_apply i j)).continuousOn
      (hu j) (fun s hs => hU s hs j) (hi j).abs)

omit [Fintype p] in
/-- **Waveform distance under a common input.** Let `x` and `x₂` solve the state equations of `S`
and `S₂` from rest, away from countable sets, driven by the same input `u`, whose entries are
interval integrable on `[0, t]` with `|u s j| ≤ U j` there. If every kernel difference
`h τ i j - h₂ τ i j` is integrable on `(0, ∞)`, then the outputs at `i` and time `t ≥ 0` differ
by at most `∑ⱼ (|D i j - D₂ i j| + ∫₀^∞ |h τ i j - h₂ τ i j| dτ) U j`. -/
theorem IsSolutionOffCountable.abs_output_sub_apply_le
    (hx : IsSolutionOffCountable S u x) (hx₂ : IsSolutionOffCountable S₂ u x₂) (h₀ : x 0 = 0)
    (h₂₀ : x₂ 0 = 0) {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ j, IntervalIntegrable (fun s => u s j) volume 0 t) {U : m → ℝ}
    (hU : ∀ s ∈ Icc 0 t, ∀ j, |u s j| ≤ U j) (i : p)
    (hi : ∀ j, IntegrableOn (fun τ => S.responseKernel τ i j - S₂.responseKernel τ i j)
      (Ioi 0)) :
    |(S.C *ᵥ x t + S.D *ᵥ u t) i - (S₂.C *ᵥ x₂ t + S₂.D *ᵥ u t) i| ≤
      ∑ j, (|S.D i j - S₂.D i j| +
        ∫ τ in Ioi 0, |S.responseKernel τ i j - S₂.responseKernel τ i j|) * U j := by
  have h := abs_output_sub_apply_le_of_finite (S := restrictOutput S i)
    (S₂ := restrictOutput S₂ i) hx hx₂ h₀ h₂₀ ht hu hU ()
    (by simpa only [responseKernel_restrictOutput] using hi)
  simpa only [responseKernel_restrictOutput, of_apply, Pi.add_apply, mulVec] using h

/-! ### Held drives and sampled traces -/

/-- The **zero-order hold** of the drive words `w k : m → ℝ` with clock period `T`, the input
`s ↦ w ⌊s / T⌋₊`. For `T > 0` it is `w k` during the `k`-th period `[k T, (k + 1) T)`
(`LTISystem.zeroOrderHold_eq_of_mem_Ico`). For `T ≤ 0` it is `w 0` at every `s ≥ 0`, by the
conventions `⌊r⌋₊ = 0` for `r ≤ 0` and `s / 0 = 0`. -/
@[expose] noncomputable def zeroOrderHold (T : ℝ) (w : ℕ → m → ℝ) (s : ℝ) : m → ℝ := w ⌊s / T⌋₊

omit [Fintype m] [Fintype p] in
/-- **The held word.** For `T > 0`, during the `k`-th clock period `[k T, (k + 1) T)` the held
drive is `w k`; at the clock edge `k T` it already holds the new word. -/
theorem zeroOrderHold_eq_of_mem_Ico {T : ℝ} (hT : 0 < T) (w : ℕ → m → ℝ) {k : ℕ} {s : ℝ}
    (hs : s ∈ Ico (k * T) ((k + 1) * T)) : zeroOrderHold T w s = w k := by
  have h0 : 0 ≤ s / T := div_nonneg ((by positivity : (0 : ℝ) ≤ k * T).trans hs.1) hT.le
  rw [zeroOrderHold, (Nat.floor_eq_iff h0).2 ⟨(le_div_iff₀ hT).2 hs.1, (div_lt_iff₀ hT).2 hs.2⟩]

omit [Fintype m] [Fintype p] in
/-- Every entry of a held drive is interval integrable: on `[a, b]` it takes only the finitely
many values `w k j` with `k ≤ ⌊(|a| + |b|) / |T|⌋₊`. -/
theorem intervalIntegrable_zeroOrderHold (T : ℝ) (w : ℕ → m → ℝ) (j : m) (a b : ℝ) :
    IntervalIntegrable (fun s => zeroOrderHold T w s j) volume a b := by
  set K := ⌊(|a| + |b|) / |T|⌋₊
  refine IntervalIntegrable.mono_fun' (g := fun _ => ∑ k ∈ Finset.range (K + 1), |w k j|)
    intervalIntegrable_const ?_ ((ae_restrict_mem measurableSet_uIoc).mono fun s hs => ?_)
  · exact ((measurable_from_nat (f := fun k => w k j)).comp
      (Nat.measurable_floor.comp (measurable_id.div_const T))).aestronglyMeasurable
  have hs' : |s| ≤ |a| + |b| := by
    rcases le_total a b with h | h
    · rw [uIoc_of_le h] at hs
      exact abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b, hs.1],
        by linarith [le_abs_self b, abs_nonneg a, hs.2]⟩
    · rw [uIoc_of_ge h] at hs
      exact abs_le.2 ⟨by linarith [neg_abs_le b, abs_nonneg a, hs.1],
        by linarith [le_abs_self a, abs_nonneg b, hs.2]⟩
  have hk : ⌊s / T⌋₊ < K + 1 := Nat.lt_succ_of_le <| Nat.floor_le_floor <|
    (le_abs_self _).trans (by rw [abs_div]; exact div_le_div_of_nonneg_right hs' (abs_nonneg T))
  exact (Real.norm_eq_abs _).trans_le (Finset.single_le_sum (f := fun k => |w k j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hk))

omit [Fintype m] [Fintype p] in
/-- Away from the clock edges `k T`, a held drive is locally constant, hence continuous. -/
private theorem continuousAt_zeroOrderHold {T : ℝ} (w : ℕ → m → ℝ) {t : ℝ}
    (ht : t ∈ Ioi 0 \ range fun k : ℕ => (k : ℝ) * T) : ContinuousAt (zeroOrderHold T w) t := by
  rcases le_or_gt T 0 with hT | hT
  · refine continuousAt_const.congr (f := fun _ => w 0) ?_
    filter_upwards [Ioi_mem_nhds ht.1] with s hs
    rw [zeroOrderHold, Nat.floor_of_nonpos (div_nonpos_iff.2 (Or.inl ⟨le_of_lt hs, hT⟩))]
  · set k := ⌊t / T⌋₊
    have hk : t ∈ Ico (k * T) ((k + 1) * T) :=
      ⟨(le_div_iff₀ hT).1 (Nat.floor_le (div_nonneg (le_of_lt ht.1) hT.le)),
        (div_lt_iff₀ hT).1 (Nat.lt_floor_add_one _)⟩
    refine continuousAt_const.congr (f := fun _ => w k) ?_
    filter_upwards [Ioo_mem_nhds (hk.1.lt_of_ne fun h => ht.2 ⟨k, h⟩) hk.2] with s hs
    exact (zeroOrderHold_eq_of_mem_Ico hT w (Ioo_subset_Ico_self hs)).symm

omit [Fintype p] in
variable (S) in
/-- **Existence for a held drive.** For every clock period `T`, drive words `w` and initial state
`x₀`, the variation-of-constants curve solves the state equation of `S` for the held drive
`zeroOrderHold T w` away from the clock edges `k T`, with value `x₀` at `0`. -/
theorem isSolutionOffCountable_zeroOrderHold (x₀ : n → ℝ) (T : ℝ) (w : ℕ → m → ℝ) :
    IsSolutionOffCountable S (zeroOrderHold T w) (fun t => exp (t • S.A) *ᵥ x₀ +
      ∫ s in 0..t, exp ((t - s) • S.A) *ᵥ (S.B *ᵥ zeroOrderHold T w s)) :=
  isSolutionOffCountable_of_continuousAt S x₀ (intervalIntegrable_zeroOrderHold T w)
    (countable_range _) fun _ => continuousAt_zeroOrderHold w

omit [Fintype p] in
/-- **Sampled waveform distance under a common held drive.** Two systems `S`, `S₂` start from rest
and are driven by the same zero-order hold of the drive words `w k`, with clock period `T` and
`|w k j| ≤ W j`; their states solve the state equations away from countable sets (the clock
edges). If the kernel differences at `i` are integrable on `(0, ∞)` and
`∑ⱼ (|D i j - D₂ i j| + ∫₀^∞ |h τ i j - h₂ τ i j| dτ) W j ≤ ε`, then the outputs at `i`, sampled
at rate `fs > 0` at the `d` times `t₀ + k / fs` from `t₀ ≥ 0`, differ by at most `d ε²` in
squared Euclidean norm. This is the hypothesis of
`Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le` with `a = √d ε`. -/
theorem IsSolutionOffCountable.sum_sq_sampled_output_sub_le {T : ℝ} {w : ℕ → m → ℝ}
    (hx : IsSolutionOffCountable S (zeroOrderHold T w) x)
    (hx₂ : IsSolutionOffCountable S₂ (zeroOrderHold T w) x₂) (h₀ : x 0 = 0) (h₂₀ : x₂ 0 = 0)
    {W : m → ℝ} (hW : ∀ k j, |w k j| ≤ W j) (i : p)
    (hi : ∀ j, IntegrableOn (fun τ => S.responseKernel τ i j - S₂.responseKernel τ i j)
      (Ioi 0)) {ε : ℝ}
    (hε : ∑ j, (|S.D i j - S₂.D i j| +
        ∫ τ in Ioi 0, |S.responseKernel τ i j - S₂.responseKernel τ i j|) * W j ≤ ε)
    {fs : ℝ} (hfs : 0 < fs) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (d : ℕ) :
    ∑ k : Fin d, ((S.C *ᵥ x (t₀ + k / fs) + S.D *ᵥ zeroOrderHold T w (t₀ + k / fs)) i -
        (S₂.C *ᵥ x₂ (t₀ + k / fs) + S₂.D *ᵥ zeroOrderHold T w (t₀ + k / fs)) i) ^ 2 ≤
      d * ε ^ 2 := by
  have hk : ∀ k : Fin d, |(S.C *ᵥ x (t₀ + k / fs) + S.D *ᵥ zeroOrderHold T w (t₀ + k / fs)) i -
      (S₂.C *ᵥ x₂ (t₀ + k / fs) + S₂.D *ᵥ zeroOrderHold T w (t₀ + k / fs)) i| ≤ ε := fun k =>
    (hx.abs_output_sub_apply_le hx₂ h₀ h₂₀ (by positivity)
      (fun j => intervalIntegrable_zeroOrderHold T w j _ _)
      (fun s _ j => hW _ j) i hi).trans hε
  calc _ ≤ ∑ _k : Fin d, ε ^ 2 := Finset.sum_le_sum fun k _ => sq_le_sq' (abs_le.1 (hk k)).1
        (abs_le.1 (hk k)).2
    _ = d * ε ^ 2 := by simp

end Cslib.ForMathlib.LTISystem
