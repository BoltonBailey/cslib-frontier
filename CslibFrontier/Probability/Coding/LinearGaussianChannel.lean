/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Probability.Coding.GaussianChannel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.UniformOn

/-!
# Linear Gaussian channels: converse bounds

A message `m` with law `π` is sent as an input vector `x m`. The outputs are `y = H x m + z`, with a
real matrix `H` and independent noise samples `z i` of law `𝓝(0, v)`. The matrix can describe a
channel with memory, in which an output depends on several inputs, for instance a linear filter over
a window. The joint law of the message and the outputs is
`Cslib.Probability.GaussianChannel.linearJointLaw`. The decoder sees the outputs and a symbol of a
finite set `W`, as in `CslibFrontier.Probability.Coding.GaussianChannel`.

Let `t i` be the eigenvalues of `H Hᵀ` (`Cslib.Probability.GaussianChannel.gain`), let every message
have probability at most `1 / M`, and let `E` limit the mean of the total input energy `∑ j, x j ²`.
For every level `μ > 0`, a decoder that finds the message with probability `p` satisfies

`p log (M / |W|) ≤ ∑ i, levelCost (μ t i / v) + E / (2 μ) + log 2`,

where `levelCost t = (log (max 1 t) + 1 / max 1 t - 1) / 2`
(`Cslib.Probability.GaussianChannel.measureReal_linearJointLaw_mul_log_le`). Two choices of the
level explain the right-hand side:

* For the **water level**, at which the powers `max 0 (μ - v / t i)` add up to `E`, it is
  `∑ i, 1 / 2 · log (max 1 (μ t i / v)) + log 2`
  (`Cslib.Probability.GaussianChannel.sum_levelCost_add_eq`). The sum is the usual expression for
  the capacity of parallel Gaussian channels [Cover and Thomas, Chapter 9][CoverThomas2006].
* For every level it is at most `1 / 2 · log det (1 + (μ / v) H Hᵀ) + E / (2 μ) + log 2`
  (`Cslib.Probability.GaussianChannel.sum_levelCost_le_log_det`). This form needs no eigenvalues,
  but it can be much larger.

If `E` limits the energy almost surely, then `p` also satisfies the exponential bound
`p ≤ √(|W| / M · exp (∑ i, levelExponent (μ t i / v) + E / μ))`
(`Cslib.Probability.GaussianChannel.measureReal_linearJointLaw_le_sqrt`).

## The proof

White noise keeps its law under rotations, so in the basis of eigenvectors of `H Hᵀ` the channel is
one with independent uses and without feedback. The bounds for such a channel with a free comparison
variance for each use (`Cslib.Probability.GaussianChannel.measureReal_jointLaw_mul_log_le_sum`) are
applied with the variances `max v (μ t i)`. They leave at most `1 / μ` of the input energy, whatever
its distribution over the coordinates.

## Limits

* **No feedback.** The input `x m` depends on the message only. A rotation mixes the times of the
  outputs, so the proof does not extend to inputs that depend on earlier outputs. The same bound
  should not be expected for them when the channel has memory: a numerical example with two uses,
  which is not formalized, suggests that with feedback the outputs can carry more information about
  the message than the sum at the water level.
* The noise is white. Coloured noise of a known invertible covariance `B Bᵀ` is the case of the
  matrix `B⁻¹ H` and white noise, but this reduction is not carried out here.
* The first bound is not sharp because of the term `log 2`, and the exponent of the second one is
  above capacity, as for independent uses.

## Main definitions

* `Cslib.Probability.GaussianChannel.linearJointLaw`: the law of the message and the outputs.
* `Cslib.Probability.GaussianChannel.gain`: the eigenvalues of `H Hᵀ`.
* `Cslib.Probability.GaussianChannel.levelCost`, `Cslib.Probability.GaussianChannel.levelExponent`:
  the cost of one eigenvalue in the two bounds.

## Main results

* `Cslib.Probability.GaussianChannel.measureReal_linearJointLaw_mul_log_le`: the converse in Fano's
  form.
* `Cslib.Probability.GaussianChannel.measureReal_linearJointLaw_le_sqrt`: the exponential bound.
* `Cslib.Probability.GaussianChannel.sum_levelCost_le_log_det`: the determinant bound.
* `Cslib.Probability.GaussianChannel.sum_levelCost_add_eq`: the value at the water level.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], 2nd ed.,
  Chapter 9.
-/

public section

namespace Cslib.Probability.GaussianChannel

open MeasureTheory ProbabilityTheory Matrix
open Real (log)
open scoped ENNReal NNReal

variable {α κ : Type*} [Fintype κ] {n : ℕ}

/-- **The joint law of the message and the outputs of a linear Gaussian channel.** The message `m`
has law `π`, and the outputs are `H *ᵥ x m + z` with independent noise samples `z i` of law
`𝓝(0, v)`. The input vector `x m` depends only on the message: there is no feedback. -/
@[expose] noncomputable def linearJointLaw [MeasurableSpace α] (π : Measure α) (v : ℝ≥0)
    (H : Matrix (Fin n) κ ℝ) (x : α → κ → ℝ) : Measure (α × (Fin n → ℝ)) :=
  (π.prod (Measure.pi fun _ => gaussianReal 0 v)).map fun p => (p.1, H *ᵥ x p.1 + p.2)

/-! ### The cost of a gain -/

/-- The cost of an eigenvalue in Fano's form; `t` is the eigenvalue times the level over the noise
variance. It is `0` for `t ≤ 1`. -/
@[expose] noncomputable def levelCost (t : ℝ) : ℝ := (log (max 1 t) + (max 1 t)⁻¹ - 1) / 2

/-- The cost of an eigenvalue in the exponential bound, with `t` as in `levelCost`. -/
@[expose] noncomputable def levelExponent (t : ℝ) : ℝ := log (max 1 t) - log (2 * max 1 t - 1) / 2

private theorem levelCost_le {t : ℝ} (ht : 0 ≤ t) : levelCost t ≤ log (1 + t) / 2 := by
  have h : 1 ≤ max 1 t := le_max_left _ _
  have h2 : max 1 t ≤ 1 + t := max_le (by linarith) (by linarith)
  have h3 := inv_le_one_of_one_le₀ h
  have h4 := Real.log_le_log (by linarith) h2
  rw [levelCost]
  linarith

/-! ### Coordinates in which the channel is parallel -/

private theorem measurable_mulVec {ι : Type*} [Fintype ι] (B : Matrix (Fin n) ι ℝ) :
    Measurable fun z : ι → ℝ => B *ᵥ z :=
  (Continuous.matrix_mulVec continuous_const continuous_id).measurable

/-- If the rows of `N` are orthogonal with squared norms `t i`, then dividing output `i` by
`max 1 (μ t i)` leaves at most `1 / μ` of the energy of the input. -/
private theorem sum_mulVec_sq_div_le {N : Matrix (Fin n) κ ℝ} {t : Fin n → ℝ}
    (hN : N * Nᵀ = diagonal t) {μ : ℝ} (hμ : 0 < μ) (x : κ → ℝ) :
    ∑ i, (N *ᵥ x) i ^ 2 / max 1 (μ * t i) ≤ (∑ j, x j ^ 2) / μ := by
  have hw : ∀ i, 0 < max 1 (μ * t i) := fun i => lt_of_lt_of_le one_pos (le_max_left _ _)
  set a := fun i => (N *ᵥ x) i / max 1 (μ * t i) with ha
  set S := ∑ i, (N *ᵥ x) i ^ 2 / max 1 (μ * t i) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i).le
  have h1 : S = ∑ j, (Nᵀ *ᵥ a) j * x j := by
    have : S = a ⬝ᵥ N *ᵥ x := Finset.sum_congr rfl fun i _ => by simp only [ha]; ring
    rw [this, dotProduct_mulVec, ← mulVec_transpose]
    rfl
  have h2 : ∑ j, (Nᵀ *ᵥ a) j ^ 2 ≤ S / μ := by
    have h : ∑ j, (Nᵀ *ᵥ a) j ^ 2 = a ⬝ᵥ diagonal t *ᵥ a := by
      rw [← hN, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      exact Finset.sum_congr rfl fun j _ => sq _
    rw [h, dotProduct, hS, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := le_max_right 1 (μ * t i)
    have hi := hw i
    rw [mulVec_diagonal]
    simp only [ha]
    rw [div_div, show (N *ᵥ x) i / max 1 (μ * t i) * (t i * ((N *ᵥ x) i / max 1 (μ * t i))) =
      (N *ᵥ x) i ^ 2 * t i / max 1 (μ * t i) ^ 2 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg ((N *ᵥ x) i)) hi.le)]
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Nᵀ *ᵥ a) x
  rw [← h1] at h3
  have hX : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h4 : S ^ 2 ≤ S * ((∑ j, x j ^ 2) / μ) :=
    calc S ^ 2 ≤ _ := h3
      _ ≤ S / μ * ∑ j, x j ^ 2 := by gcongr
      _ = _ := by ring
  by_contra hc
  rw [not_le] at hc
  nlinarith [lt_of_le_of_lt (div_nonneg hX hμ.le) hc]

/-- The squared gains of the channel: the eigenvalues of `H Hᵀ`. -/
@[expose] noncomputable def gain (H : Matrix (Fin n) κ ℝ) : Fin n → ℝ :=
  (isHermitian_mul_conjTranspose_self H).eigenvalues

/-- The columns are orthonormal eigenvectors of `H Hᵀ`. -/
private noncomputable def rotation (H : Matrix (Fin n) κ ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (isHermitian_mul_conjTranspose_self H).eigenvectorUnitary

private theorem rotation_mul_transpose (H : Matrix (Fin n) κ ℝ) :
    rotation H * (rotation H)ᵀ = 1 := by
  simpa [rotation, star_eq_conjTranspose] using
    (Unitary.mem_iff.1 (isHermitian_mul_conjTranspose_self H).eigenvectorUnitary.property).2

private theorem transpose_rotation_mul_mul (H : Matrix (Fin n) κ ℝ) :
    (rotation H)ᵀ * (H * Hᵀ) * rotation H = diagonal (gain H) := by
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def, gain,
    rotation] using (isHermitian_mul_conjTranspose_self H).conjStarAlgAut_star_eigenvectorUnitary

/-- Independent Gaussian samples of a common variance keep their law under the rotation. -/
private theorem pi_gaussianReal_map_rotation (H : Matrix (Fin n) κ ℝ) (v : ℝ≥0) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 v).map (rotation H *ᵥ ·) =
      Measure.pi fun _ => gaussianReal 0 v := by
  set hA := isHermitian_mul_conjTranspose_self H
  have h1 : (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (rotation H *ᵥ ·) =
      Measure.pi fun _ => gaussianReal 0 1 := by
    have h := (stdGaussian_eq_map_pi_orthonormalBasis hA.eigenvectorBasis).symm.trans
      map_pi_eq_stdGaussian.symm
    have h' := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)) h
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
      at h'
    refine Eq.trans ?_ (h'.trans Measure.map_id)
    congr 1
    funext z i
    simp [rotation, mulVec, dotProduct, mul_comm, Matrix.IsHermitian.eigenvectorUnitary_apply]
  have h2 : (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun z i => √(v : ℝ) * z i) =
      Measure.pi fun _ => gaussianReal 0 v := by
    rw [Measure.pi_map_pi fun i => (measurable_const_mul _).aemeasurable]
    congr 1
    funext i
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
  have hs : Measurable fun (z : Fin n → ℝ) i => √(v : ℝ) * z i := by fun_prop
  rw [← h2, Measure.map_map (measurable_mulVec _) hs]
  nth_rewrite 2 [← h1]
  rw [Measure.map_map hs (measurable_mulVec _)]
  congr 1
  funext z
  exact mulVec_smul (rotation H) (√(v : ℝ)) z

variable [MeasurableSpace α] {π : Measure α} [IsProbabilityMeasure π] {v : ℝ≥0}
  {H : Matrix (Fin n) κ ℝ} {x : α → κ → ℝ}

instance : IsProbabilityMeasure (linearJointLaw π v H x) := by
  unfold linearJointLaw
  infer_instance

/-- The noiseless output in the coordinates of the eigenvectors of `H Hᵀ`, as an encoder without
feedback. -/
private noncomputable def rotated (H : Matrix (Fin n) κ ℝ) (x : α → κ → ℝ) (i : ℕ) (m : α) : ℝ :=
  if h : i < n then (((rotation H)ᵀ * H) *ᵥ x m) ⟨i, h⟩ else 0

private theorem measurable_rotated (hx : Measurable x) (i : ℕ) : Measurable (rotated H x i) := by
  unfold rotated
  split_ifs
  · exact (measurable_pi_apply _).comp ((measurable_mulVec _).comp hx)
  · exact measurable_const

private theorem measurable_coordinates (hx : Measurable x) :
    Measurable fun p : α × (Fin n → ℝ) => (p.1, fun i : Fin n => rotated H x i p.1 + p.2 i) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
    ((measurable_rotated hx i).comp measurable_fst).add
      ((measurable_pi_apply i).comp measurable_snd))

private theorem measurable_rotate (H : Matrix (Fin n) κ ℝ) :
    Measurable fun p : α × (Fin n → ℝ) => (p.1, rotation H *ᵥ p.2) :=
  measurable_fst.prodMk ((measurable_mulVec _).comp measurable_snd)

/-- The linear channel is a channel with independent uses, seen in rotated coordinates. -/
private theorem linearJointLaw_eq_map (hx : Measurable x) :
    linearJointLaw π v H x = (jointLaw π v (fun i m _ => rotated H x i m) n).map fun p =>
      (p.1, rotation H *ᵥ p.2) := by
  have h := Measure.map_prod_map π (Measure.pi fun _ : Fin n => gaussianReal 0 v) measurable_id
    (measurable_mulVec (rotation H))
  rw [Measure.map_id, pi_gaussianReal_map_rotation] at h
  have hH : Measurable fun p : α × (Fin n → ℝ) => (p.1, H *ᵥ x p.1 + p.2) :=
    measurable_fst.prodMk
      (((measurable_mulVec H).comp (hx.comp measurable_fst)).add measurable_snd)
  rw [linearJointLaw, jointLaw_eq_map fun i _ => measurable_rotated hx i,
    Measure.map_map (measurable_rotate H) (measurable_coordinates hx)]
  nth_rewrite 1 [h]
  rw [Measure.map_map hH (measurable_id.prodMap (measurable_mulVec _))]
  congr 1
  funext p
  refine Prod.ext rfl ?_
  have e : (fun i : Fin n => rotated H x i p.1 + p.2 i) =
      ((rotation H)ᵀ * H) *ᵥ x p.1 + p.2 := by
    funext i
    simp [rotated]
  simp only [Function.comp_apply]
  rw [e, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, rotation_mul_transpose, Matrix.one_mul]
  rfl

private theorem map_fst_jointLaw (hx : Measurable x) :
    (jointLaw π v (fun i m _ => rotated H x i m) n).map Prod.fst = π := by
  rw [jointLaw_eq_map fun i _ => measurable_rotated hx i,
    Measure.map_map measurable_fst (measurable_coordinates hx)]
  exact Measure.fst_prod

omit [MeasurableSpace α] in
private theorem sum_rotated_sq_div_le {μ : ℝ} (hμ : 0 < μ) (m : α) :
    ∑ i : Fin n, rotated H x i m ^ 2 / max 1 (μ * gain H i) ≤ (∑ j, x m j ^ 2) / μ := by
  have hN : ((rotation H)ᵀ * H) * ((rotation H)ᵀ * H)ᵀ = diagonal (gain H) := by
    rw [← transpose_rotation_mul_mul]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  refine le_trans (le_of_eq ?_) (sum_mulVec_sq_div_le hN hμ (x m))
  exact Finset.sum_congr rfl fun i _ => by simp [rotated]

/-- The comparison variance of output `i` in rotated coordinates. -/
private noncomputable def levelVariance (v : ℝ≥0) (μ : ℝ) (H : Matrix (Fin n) κ ℝ) (i : Fin n) :
    ℝ≥0 :=
  v * (max 1 (μ / v * gain H i)).toNNReal

private theorem levelVariance_eq (μ : ℝ) (i : Fin n) :
    (levelVariance v μ H i : ℝ) = v * max 1 (μ / v * gain H i) := by
  simp [levelVariance]

private theorem le_levelVariance (μ : ℝ) (i : Fin n) : v ≤ levelVariance v μ H i :=
  le_mul_of_one_le_right zero_le (Real.one_le_toNNReal.2 (le_max_left _ _))

omit [MeasurableSpace α] in
/-- The energy that the comparison variances leave. -/
private theorem sum_rotated_sq_div_levelVariance_le (hv : v ≠ 0) {μ : ℝ} (hμ : 0 < μ) (m : α) :
    ∑ i : Fin n, rotated H x i m ^ 2 / levelVariance v μ H i ≤ (∑ j, x m j ^ 2) / μ := by
  have hv' : (0 : ℝ) < v := by positivity
  have h := div_le_div_of_nonneg_right
    (sum_rotated_sq_div_le (H := H) (x := x) (div_pos hμ hv') m) hv'.le
  rw [Finset.sum_div] at h
  refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (h.trans_eq (by field_simp))
  rw [levelVariance_eq, div_div, mul_comm]

/-- The event that the decoder is right, in rotated coordinates. -/
private theorem measureReal_linearJointLaw_eq [MeasurableEq α] {W : Type*} [MeasurableSpace W]
    (hx : Measurable x) {s : α → (Fin n → ℝ) → W}
    (hs : Measurable fun p : α × (Fin n → ℝ) => s p.1 p.2) {g : (Fin n → ℝ) → W → α}
    (hg : Measurable fun p : (Fin n → ℝ) × W => g p.1 p.2) :
    (linearJointLaw π v H x).real {p | g p.2 (s p.1 p.2) = p.1} =
      (jointLaw π v (fun i m _ => rotated H x i m) n).real
        {p | g (rotation H *ᵥ p.2) (s p.1 (rotation H *ᵥ p.2)) = p.1} := by
  have hA : MeasurableSet {p : α × (Fin n → ℝ) | g p.2 (s p.1 p.2) = p.1} :=
    measurableSet_eq_fun (hg.comp (measurable_snd.prodMk hs)) measurable_fst
  rw [linearJointLaw_eq_map hx, map_measureReal_apply (measurable_rotate H) hA]
  rfl

/-- **Converse for a linear Gaussian channel.** Let every message have probability at most `1 / M`,
and let the mean of the total input energy `∑ j, (x m j)²` be at most `E`. The decoder `g` sees the
outputs `y = H x m + z` and a symbol `s m y` of the finite set `W`. If it finds the message with
probability `p`, then `p log (M / |W|) ≤ ∑ i, levelCost (μ / v · t i) + E / (2 μ) + log 2` for every
level `μ > 0`, where the `t i` are the eigenvalues of `H Hᵀ`. The input does not depend on the
outputs: there is no feedback. -/
theorem measureReal_linearJointLaw_mul_log_le [MeasurableEq α] {W : Type*} [Fintype W]
    [MeasurableSpace W] (hv : v ≠ 0) (hx : Measurable x) {E : ℝ≥0}
    (hE : ∫⁻ m, ∑ j, ‖x m j‖ₑ ^ 2 ∂π ≤ E) {μ : ℝ} (hμ : 0 < μ)
    {s : α → (Fin n → ℝ) → W} (hs : Measurable fun p : α × (Fin n → ℝ) => s p.1 p.2)
    {g : (Fin n → ℝ) → W → α} (hg : Measurable fun p : (Fin n → ℝ) × W => g p.1 p.2)
    {M : ℝ} (hM : 0 < M) (hπ : ∀ m, π.real {m} ≤ 1 / M) :
    (linearJointLaw π v H x).real {p | g p.2 (s p.1 p.2) = p.1} * log (M / Fintype.card W) ≤
      ∑ i, levelCost (μ / v * gain H i) + E / (2 * μ) + log 2 := by
  have hv' : (0 : ℝ) < v := by positivity
  have hw (i : Fin n) : levelVariance v μ H i ≠ 0 :=
    ((pos_iff_ne_zero.2 hv).trans_le (le_levelVariance μ i)).ne'
  have hr' : Measurable fun p : (Fin n → ℝ) × W => (rotation H *ᵥ p.1, p.2) :=
    ((measurable_mulVec _).comp measurable_fst).prodMk measurable_snd
  rw [measureReal_linearJointLaw_eq hx hs hg]
  refine (measureReal_jointLaw_mul_log_le_sum hv hw
    (fun i _ => (measurable_rotated hx i).comp measurable_fst) (Q := E / (2 * μ)) (by positivity) ?_
    (s := fun m y => s m (rotation H *ᵥ y)) (hs.comp (measurable_rotate H))
    (g := fun y => g (rotation H *ᵥ y)) (hg.comp hr') hM hπ).trans_eq ?_
  · have hF : Measurable fun m => (∑ j, ‖x m j‖ₑ ^ 2) * ENNReal.ofReal (1 / (2 * μ)) :=
      (Finset.measurable_sum _ fun j _ =>
        ((measurable_pi_apply j).comp hx).eNorm.pow_const 2).mul_const _
    calc _ ≤ ∫⁻ p, (∑ j, ‖x p.1 j‖ₑ ^ 2) * ENNReal.ofReal (1 / (2 * μ))
          ∂jointLaw π v (fun i m _ => rotated H x i m) n := lintegral_mono fun p => ?_
      _ = (∫⁻ m, ∑ j, ‖x m j‖ₑ ^ 2 ∂π) * ENNReal.ofReal (1 / (2 * μ)) := by
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        nth_rewrite 2 [← map_fst_jointLaw (π := π) (v := v) (H := H) hx]
        rw [lintegral_map hF measurable_fst]
      _ ≤ E * ENNReal.ofReal (1 / (2 * μ)) := mul_le_mul_left hE _
      _ = _ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), mul_one_div]
    have h := sum_rotated_sq_div_levelVariance_le (H := H) (x := x) hv hμ p.1
    have h2 := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h two_pos.le)
    rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity] at h2
    refine le_trans (Finset.sum_le_sum fun i _ => le_of_eq ?_) (h2.trans_eq ?_)
    · have hi : (0 : ℝ) < levelVariance v μ H i := by
        have := hw i
        positivity
      rw [div_div, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
        Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_comm (2 : ℝ≥0∞)]
      simp
    · rw [div_div, mul_comm μ, ← mul_one_div, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
      simp [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow]
  · congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (0 : ℝ) < max 1 (μ / v * gain H i) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [levelVariance_eq, levelCost, mul_div_cancel_left₀ _ hv'.ne', ← div_div,
      div_self hv'.ne', one_div]

/-- **The exponential bound for a linear Gaussian channel.** Let every message have probability at
most `1 / M`, and let the total input energy `∑ j, (x m j)²` be at most `E` almost surely. For every
level `μ > 0`, the decoder `g` finds the message with probability at most
`√(|W| / M · exp (∑ i, levelExponent (μ / v · t i) + E / μ))`, where the `t i` are the eigenvalues
of `H Hᵀ`. There is no feedback. -/
theorem measureReal_linearJointLaw_le_sqrt [MeasurableEq α] {W : Type*} [Fintype W]
    [MeasurableSpace W] (hv : v ≠ 0) (hx : Measurable x) {E : ℝ≥0}
    (hE : ∀ᵐ m ∂π, ∑ j, ‖x m j‖ₑ ^ 2 ≤ E) {μ : ℝ} (hμ : 0 < μ)
    {s : α → (Fin n → ℝ) → W} (hs : Measurable fun p : α × (Fin n → ℝ) => s p.1 p.2)
    {g : (Fin n → ℝ) → W → α} (hg : Measurable fun p : (Fin n → ℝ) × W => g p.1 p.2)
    {M : ℝ} (hπ : ∀ m, π.real {m} ≤ 1 / M) :
    (linearJointLaw π v H x).real {p | g p.2 (s p.1 p.2) = p.1} ≤ √(Fintype.card W / M *
      Real.exp (∑ i, levelExponent (μ / v * gain H i) + E / μ)) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hvw (i : Fin n) : v < 2 * levelVariance v μ H i := by
    have h1 := le_levelVariance (H := H) (v := v) μ i
    have h2 : 0 < v := pos_iff_ne_zero.2 hv
    rw [two_mul]
    exact h1.trans_lt (lt_add_of_pos_right _ (h2.trans_le h1))
  have hr' : Measurable fun p : (Fin n → ℝ) × W => (rotation H *ᵥ p.1, p.2) :=
    ((measurable_mulVec _).comp measurable_fst).prodMk measurable_snd
  rw [measureReal_linearJointLaw_eq hx hs hg]
  refine (measureReal_jointLaw_le_sqrt_sum hv hvw
    (fun i _ => (measurable_rotated hx i).comp measurable_fst) (Q := E / μ) ?_
    (s := fun m y => s m (rotation H *ᵥ y)) (hs.comp (measurable_rotate H))
    (g := fun y => g (rotation H *ᵥ y)) (hg.comp hr') hπ).trans_eq ?_
  · rw [← map_fst_jointLaw (π := π) (v := v) (H := H) hx] at hE
    refine (ae_of_ae_map measurable_fst.aemeasurable hE).mono fun p hp => ?_
    have hE' : ∑ j, x p.1 j ^ 2 ≤ E := by
      refine (ENNReal.ofReal_le_ofReal_iff E.coe_nonneg).1 ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
      simpa [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow] using hp
    refine le_trans (Finset.sum_le_sum fun i _ => ?_)
      ((sum_rotated_sq_div_levelVariance_le (H := H) (x := x) hv hμ p.1).trans (by gcongr))
    have h1 : (v : ℝ) ≤ levelVariance v μ H i := by exact_mod_cast le_levelVariance μ i
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  · congr 4
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [levelVariance_eq, levelExponent, mul_div_cancel_left₀ _ hv'.ne']

/-! ### The choice of the level -/

/-- **The determinant bound.** The costs of the eigenvalues of `H Hᵀ` are at most half the logarithm
of `det (1 + c H Hᵀ)`. -/
theorem sum_levelCost_le_log_det (H : Matrix (Fin n) κ ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ i, levelCost (c * gain H i) ≤ log (1 + c • (H * Hᵀ)).det / 2 := by
  have ht (i : Fin n) : 0 ≤ gain H i :=
    (posSemidef_self_mul_conjTranspose H).eigenvalues_nonneg i
  have h1 := rotation_mul_transpose H
  have hdet : (1 + c • (H * Hᵀ)).det = ∏ i, (1 + c * gain H i) := by
    have h : (rotation H)ᵀ * (1 + c • (H * Hᵀ)) * rotation H =
        diagonal fun i => 1 + c * gain H i := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, mul_eq_one_comm.1 h1, Matrix.mul_smul,
        Matrix.smul_mul, transpose_rotation_mul_mul, ← diagonal_one, ← diagonal_smul, diagonal_add]
      rfl
    have h2 := congrArg det h
    have h3 := congrArg det h1
    rw [det_mul, det_one] at h3
    rw [det_mul, det_mul, det_diagonal, mul_right_comm, mul_comm (rotation H)ᵀ.det, h3,
      one_mul] at h2
    exact h2
  rw [hdet, Real.log_prod fun i _ => by have := ht i; positivity, Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => levelCost_le (mul_nonneg hc (ht i))

/-- **The water level.** If the powers `μ (1 - 1 / max 1 (t i))` of the parallel channels add up to
`E`, then the costs and the term `E / (2 μ)` add up to `∑ i, 1 / 2 · log (max 1 (t i))`. With
`t i = μ / v · gain H i` these are the powers `max 0 (μ - v / gain H i)`. -/
theorem sum_levelCost_add_eq {t : Fin n → ℝ} {μ E : ℝ} (hμ : μ ≠ 0)
    (hE : ∑ i, μ * (1 - (max 1 (t i))⁻¹) = E) :
    ∑ i, levelCost (t i) + E / (2 * μ) = ∑ i, log (max 1 (t i)) / 2 := by
  rw [← hE, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [levelCost]
  field_simp
  ring

/-- **A numerical instance.** One of 16 equally likely messages is sent as the input `(1, 0)` or
`(-1, 0)`, and each of the two outputs is the sum of both inputs plus noise of variance 1. Every
decoder is wrong with probability at least 1/4. -/
private example {g : (Fin 2 → ℝ) → Unit → Fin 16}
    (hg : Measurable fun p : (Fin 2 → ℝ) × Unit => g p.1 p.2) :
    (linearJointLaw (uniformOn Set.univ) 1 !![1, 1; 1, 1]
      fun m : Fin 16 => if m < 8 then ![1, 0] else ![-1, 0]).real {p | g p.2 () = p.1} ≤ 3 / 4 := by
  have h := measureReal_linearJointLaw_mul_log_le (π := uniformOn (Set.univ : Set (Fin 16)))
    (H := !![1, 1; 1, 1]) (x := fun m => if m < 8 then ![1, 0] else ![-1, 0]) (v := 1) (E := 1)
    (M := 16) one_ne_zero (measurable_of_finite _) ?_ (μ := 1) one_pos (s := fun _ _ => ())
    measurable_const hg (by norm_num) (fun m => by simp [measureReal_def, uniformOn_univ])
  · have hd := sum_levelCost_le_log_det (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) zero_le_one
    have e : (1 + (1 : ℝ) • (!![1, 1; 1, 1] * !![1, 1; 1, 1]ᵀ) : Matrix (Fin 2) (Fin 2) ℝ).det =
        5 := by
      have ht : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![1, 1; 1, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      rw [ht]
      norm_num [det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    rw [e] at hd
    have h5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow] at h5
    have h16 : log 16 = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have h2 := Real.log_two_gt_d9
    norm_num [h16] at h hd h5
    nlinarith
  · refine (lintegral_mono (g := fun _ => 1) fun m => ?_).trans_eq (by simp)
    by_cases hm : m < 8 <;> simp [hm, Fin.sum_univ_two]

end Cslib.Probability.GaussianChannel
