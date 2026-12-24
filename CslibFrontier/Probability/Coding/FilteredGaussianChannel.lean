/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Coding.LinearGaussianChannel
import CslibFrontier.Computability.Circuit.Linear.FourierBlock
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A causal filter before a Gaussian channel, by its frequency response

A causal filter with coefficients `h 0, …, h r` turns inputs `x` into the outputs
`∑ j ≤ r, h j x (t - j)`, and independent noise of law `𝓝(0, v)` is added to them. A decoder sees
`n` consecutive outputs. They depend on the `n` inputs of the same times and on the `r` inputs
before. This is a linear Gaussian channel with the matrix
`Cslib.Probability.GaussianChannel.filterMatrix`, so the bounds of
`CslibFrontier.Probability.Coding.LinearGaussianChannel` hold with the eigenvalues of that matrix.
Here they are stated with the frequency response instead.

Let `N = r + n`, and let `R k = |∑ j ≤ r, h j exp (-2 π i j k / N)|²` be the squared absolute value
of the response at the frequency `k / N` (`Cslib.Probability.GaussianChannel.responseSq`). Let `E`
limit the energy of the `N` inputs. Then the two bounds hold with the sum over the `N` frequencies
in place of the sum over eigenvalues, for example

`p log (M / |W|) ≤ ∑ k < N, levelCost (μ / v · R k) + E / (2 μ) + log 2`

for every level `μ > 0` (`Cslib.Probability.GaussianChannel.measureReal_filterMatrix_mul_log_le`,
`Cslib.Probability.GaussianChannel.measureReal_filterMatrix_le_sqrt`). There is no limit `n → ∞` and
no error term: the edge of the window costs `r` further frequencies.

## The proof

The filter matrix consists of `n` rows of a circulant matrix of size `N`. A decoder that sees only
these outputs does not do better than one that sees all `N` outputs of the circulant matrix. The
discrete Fourier transform diagonalizes that matrix, so its squared gains are the numbers `R k`.

## Limits

* **No feedback**, as in `CslibFrontier.Probability.Coding.LinearGaussianChannel`.
* The filter has finitely many coefficients. An infinite impulse response is not covered.
* Time is discrete, and the noise is white.
* The bound for the circulant matrix can be larger than the one with the eigenvalues of the filter
  matrix itself.

## Main definitions

* `Cslib.Probability.GaussianChannel.filterMatrix`: a causal filter over a window.
* `Cslib.Probability.GaussianChannel.responseSq`: the squared absolute frequency response.

## Main results

* `Cslib.Probability.GaussianChannel.filterMatrix_mulVec`: the filter is a convolution.
* `Cslib.Probability.GaussianChannel.measureReal_filterMatrix_mul_log_le`: the converse in Fano's
  form.
* `Cslib.Probability.GaussianChannel.measureReal_filterMatrix_le_sqrt`: the exponential bound.
* `Cslib.Probability.GaussianChannel.levelCost_mono`: larger responses have larger costs, so upper
  bounds on `R k` can be used in the first bound.
-/

public section

namespace Cslib.Probability.GaussianChannel

open MeasureTheory ProbabilityTheory Matrix
open Real (log)
open scoped ENNReal NNReal

variable {n r : ℕ}

/-! ### The filter -/

/-- **A causal filter over a window of `n` outputs**, with the `r + 1` coefficients `h 0, …, h r`.
The window depends on the `r` inputs before it, so there are `r + n` inputs, and input `r + i` is
simultaneous with output `i`. Output `i` is `∑ j ≤ r, h j * x (r + i - j)`
(`filterMatrix_mulVec`). -/
@[expose] noncomputable def filterMatrix (r n : ℕ) (h : ℕ → ℝ) : Matrix (Fin n) (Fin (r + n)) ℝ :=
  Matrix.of fun i t => if (i : ℕ) ≤ t ∧ t ≤ r + (i : ℕ) then h (r + i - t) else 0

/-- **The filter is a convolution.** -/
theorem filterMatrix_mulVec (h : ℕ → ℝ) (x : ℕ → ℝ) (i : Fin n) :
    (filterMatrix r n h *ᵥ fun t => x t) i = ∑ j ∈ Finset.range (r + 1), h j * x (r + i - j) := by
  have e : (filterMatrix r n h *ᵥ fun t => x t) i = ∑ t ∈ Finset.range (r + n),
      if (i : ℕ) ≤ t ∧ t ≤ r + (i : ℕ) then h (r + i - t) * x t else 0 := by
    rw [← Fin.sum_univ_eq_sum_range fun t => if (i : ℕ) ≤ t ∧ t ≤ r + (i : ℕ) then
      h (r + i - t) * x t else 0]
    simp only [mulVec, dotProduct, filterMatrix, of_apply, ite_mul, zero_mul]
  rw [e, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun t => r + i - t) (fun j => r + i - j) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
    omega
  · intro j hj
    have := i.isLt
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · intro t ht
    simp only [Finset.mem_filter] at ht
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    omega
  · intro t ht
    simp only [Finset.mem_filter] at ht
    rw [show r + (i : ℕ) - (r + i - t) = t by omega]

/-- The squared absolute value of the frequency response `∑ j ≤ r, h j exp (-2 π i j k / N)` of the
filter at the frequency `k / N`. -/
@[expose] noncomputable def responseSq (r : ℕ) (h : ℕ → ℝ) (N k : ℕ) : ℝ :=
  ‖∑ j ∈ Finset.range (r + 1),
    (h j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I / N)) ^ (k * j)‖ ^ 2

/-! ### The filter as a part of a circulant matrix -/

/-- The coefficients on a cycle of length `r + n`. -/
private noncomputable def cycleCoeff (r n : ℕ) (h : ℕ → ℝ) (k : Fin (r + n)) : ℝ :=
  if (k : ℕ) ≤ r then h k else 0

private theorem filterMatrix_eq_submatrix (h : ℕ → ℝ) :
    filterMatrix r n h = (circulant (cycleCoeff r n h)).submatrix (Fin.natAdd r) id := by
  ext i t
  have hi := i.isLt
  have ht := t.isLt
  simp only [filterMatrix, of_apply, submatrix_apply, circulant_apply, id, cycleCoeff, Fin.val_sub,
    Fin.val_natAdd]
  by_cases htr : (t : ℕ) ≤ r + i
  · rw [show r + n - (t : ℕ) + (r + i) = (r + i - t) + (r + n) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
  · rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem dft_cycleCoeff (hn : 0 < n) (h : ℕ → ℝ) (ω : ℂ) (k : Fin (r + n)) :
    (Circuits.dftMatrix (r + n) ω *ᵥ fun d => (cycleCoeff r n h d : ℂ)) k =
      ∑ j ∈ Finset.range (r + 1), (h j : ℂ) * ω ^ ((k : ℕ) * j) := by
  have e : (Circuits.dftMatrix (r + n) ω *ᵥ fun d => (cycleCoeff r n h d : ℂ)) k =
      ∑ d ∈ Finset.range (r + n), if d ≤ r then (h d : ℂ) * ω ^ ((k : ℕ) * d) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun d => if d ≤ r then (h d : ℂ) * ω ^ ((k : ℕ) * d) else 0) (r + n)]
    simp only [mulVec, dotProduct, Circuits.dftMatrix, of_apply, cycleCoeff]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp [mul_comm]
  have hs : (Finset.range (r + n)).filter (· ≤ r) = Finset.range (r + 1) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, ← Finset.sum_filter, hs]

/-- The transform of the reversed coefficients is the conjugate. -/
private theorem dft_neg {N : ℕ} [NeZero N] {ω : ℂ} (hω : ω ^ N = 1) (g : Fin N → ℝ) (k : Fin N) :
    (Circuits.dftMatrix N ω *ᵥ fun d => (g (-d) : ℂ)) k =
      star ((Circuits.dftMatrix N ω *ᵥ fun d => (g d : ℂ)) k) := by
  have hnorm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω (NeZero.ne N)
  have hstar : star ω * ω = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    simp
  have hpow (d : Fin N) : ω ^ ((k : ℕ) * (-d : Fin N)) = star ω ^ ((k : ℕ) * d) := by
    have h1 : N ∣ ((-d : Fin N) : ℕ) + d := by
      have h := Fin.val_add (-d) d
      rw [neg_add_cancel] at h
      exact Nat.dvd_of_mod_eq_zero (by simpa using h.symm)
    have h2 : ω ^ ((k : ℕ) * (-d : Fin N)) * ω ^ ((k : ℕ) * d) = 1 := by
      obtain ⟨c, hc⟩ := h1
      rw [← pow_add, ← Nat.mul_add, hc, Nat.mul_left_comm, pow_mul, hω, one_pow]
    calc _ = ω ^ ((k : ℕ) * (-d : Fin N)) * (star ω * ω) ^ ((k : ℕ) * d) := by
          rw [hstar, one_pow, mul_one]
      _ = (ω ^ ((k : ℕ) * (-d : Fin N)) * ω ^ ((k : ℕ) * d)) * star ω ^ ((k : ℕ) * d) := by
          rw [mul_pow]; ring
      _ = _ := by rw [h2, one_mul]
  simp only [mulVec, dotProduct, star_sum, Circuits.dftMatrix, of_apply]
  refine Fintype.sum_equiv (Equiv.neg (Fin N)) _ _ fun d => ?_
  have h := hpow (-d)
  rw [neg_neg] at h
  simp only [Equiv.neg_apply, h, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]

/-- A symmetric function of the squared gains of a circulant matrix is the same function of the
squared absolute values of the discrete Fourier transform. -/
private theorem sum_gain_circulant {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    (g : Fin N → ℝ) (f : ℝ → ℝ) : ∑ i, f (gain (circulant g) i) =
      ∑ k, f (‖(Circuits.dftMatrix N ω *ᵥ fun d => (g d : ℂ)) k‖ ^ 2) := by
  set F := Circuits.dftMatrix N ω
  set c := F *ᵥ fun d => (g d : ℂ)
  set A := circulant g * (circulant g)ᴴ
  have hA : A.IsHermitian := isHermitian_mul_conjTranspose_self (circulant g)
  have hmap : A.map (algebraMap ℝ ℂ) =
      circulant (fun d => (g d : ℂ)) * circulant fun d => (g (-d) : ℂ) := by
    rw [Matrix.map_mul, conjTranspose_eq_transpose_of_trivial, transpose_circulant]
    rfl
  have hF : diagonal (fun k => ((‖c k‖ ^ 2 : ℝ) : ℂ)) * F = F * A.map (algebraMap ℝ ℂ) := by
    rw [hmap, ← Matrix.mul_assoc, Circuits.dftMatrix_mul_circulant hω.pow_eq_one, Matrix.mul_assoc,
      Circuits.dftMatrix_mul_circulant hω.pow_eq_one, ← Matrix.mul_assoc, diagonal_mul_diagonal]
    congr 2
    funext k
    rw [dft_neg hω.pow_eq_one, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hdet : F.det ≠ 0 := fun h0 => by
    have h := congrArg det (Circuits.dftMatrix_mul_inverseDftMatrix hω)
    rw [det_mul, det_one] at h
    simp [F, h0] at h
  have hc := charpoly_eq_of_mul_eq_mul hdet hF
  rw [charpoly_diagonal, charpoly_map, hA.charpoly_eq, Polynomial.map_prod] at hc
  have h4 (q : Fin N → ℂ) :
      (∏ i, (Polynomial.X - Polynomial.C (q i))).roots = Finset.univ.val.map q := by
    rw [← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map q), Multiset.map_map]
    rfl
  have h2 := congrArg Polynomial.roots hc
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at h2
  rw [h4, h4] at h2
  have h3 := congrArg (fun s => (s.map fun z : ℂ => f z.re).sum) h2
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, Complex.coe_algebraMap] at h3
  exact h3.symm

/-! ### A window of the outputs -/

variable {α : Type*} [MeasurableSpace α] {π : Measure α} [IsProbabilityMeasure π] {v : ℝ≥0}

/-- Some coordinates of independent samples of one law are independent samples. -/
private theorem pi_map_comp {N : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] {e : Fin n → Fin N}
    (he : Function.Injective e) :
    (Measure.pi fun _ : Fin N => ν).map (fun z => z ∘ e) = Measure.pi fun _ : Fin n => ν := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hm : Measurable fun z : Fin N → ℝ => z ∘ e :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (e i)
  let t : Fin N → Set ℝ := Function.extend e s fun _ => Set.univ
  have ht : (fun z : Fin N → ℝ => z ∘ e) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp, t]
    refine ⟨fun h k => ?_, fun h i => by simpa [he.extend_apply] using h (e i)⟩
    by_cases hk : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [he.extend_apply]
      exact h i
    · rw [Function.extend_apply' _ _ _ hk]
      trivial
  rw [Measure.map_apply hm (.univ_pi hs), ht, Measure.pi_pi,
    ← Finset.prod_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.prod_map]
  · exact Finset.prod_congr rfl fun i _ => by simp [t, he.extend_apply]
  · intro k _ hk
    have : ¬ ∃ i, e i = k := by simpa using hk
    simp [t, Function.extend_apply' _ _ _ this]

omit [IsProbabilityMeasure π] in
/-- Leaving out outputs: the joint law with the chosen outputs. -/
private theorem linearJointLaw_submatrix {κ : Type*} [Fintype κ] {N : ℕ} {e : Fin n → Fin N}
    (he : Function.Injective e) (H : Matrix (Fin N) κ ℝ) {x : α → κ → ℝ} (hx : Measurable x) :
    linearJointLaw π v (H.submatrix e id) x =
      (linearJointLaw π v H x).map fun p => (p.1, p.2 ∘ e) := by
  have hm : Measurable fun z : Fin N → ℝ => z ∘ e :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (e i)
  have hL {k : ℕ} (B : Matrix (Fin k) κ ℝ) :
      Measurable fun p : α × (Fin k → ℝ) => (p.1, B *ᵥ x p.1 + p.2) :=
    measurable_fst.prodMk ((((Continuous.matrix_mulVec continuous_const
      continuous_id).measurable).comp (hx.comp measurable_fst)).add measurable_snd)
  have h := Measure.map_prod_map π (Measure.pi fun _ : Fin N => gaussianReal 0 v) measurable_id hm
  rw [Measure.map_id, pi_map_comp _ he] at h
  have he' : Measurable fun p : α × (Fin N → ℝ) => (p.1, p.2 ∘ e) :=
    measurable_fst.prodMk (hm.comp measurable_snd)
  rw [linearJointLaw, linearJointLaw, h, Measure.map_map (hL _) (measurable_id.prodMap hm),
    Measure.map_map he' (hL _)]
  rfl

omit [IsProbabilityMeasure π] in
/-- The event that the decoder is right, on the cycle. -/
private theorem measureReal_filterMatrix_eq [MeasurableEq α] {W : Type*} [MeasurableSpace W]
    (h : ℕ → ℝ) {x : α → Fin (r + n) → ℝ} (hx : Measurable x) {s : α → (Fin n → ℝ) → W}
    (hs : Measurable fun p : α × (Fin n → ℝ) => s p.1 p.2) {g : (Fin n → ℝ) → W → α}
    (hg : Measurable fun p : (Fin n → ℝ) × W => g p.1 p.2) :
    (linearJointLaw π v (filterMatrix r n h) x).real {p | g p.2 (s p.1 p.2) = p.1} =
      (linearJointLaw π v (circulant (cycleCoeff r n h)) x).real
        {p | g (p.2 ∘ Fin.natAdd r) (s p.1 (p.2 ∘ Fin.natAdd r)) = p.1} := by
  have hA : MeasurableSet {p : α × (Fin n → ℝ) | g p.2 (s p.1 p.2) = p.1} :=
    measurableSet_eq_fun (hg.comp (measurable_snd.prodMk hs)) measurable_fst
  have he : Measurable fun p : α × (Fin (r + n) → ℝ) => (p.1, p.2 ∘ Fin.natAdd r) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
      (measurable_pi_apply (Fin.natAdd r i)).comp measurable_snd)
  rw [filterMatrix_eq_submatrix, linearJointLaw_submatrix (Fin.natAdd_injective n r) _ hx,
    map_measureReal_apply he hA]
  rfl

private theorem sum_gain_cycleCoeff (hn : 0 < n) (h : ℕ → ℝ) (f : ℝ → ℝ) :
    ∑ i, f (gain (circulant (cycleCoeff r n h)) i) =
      ∑ k : Fin (r + n), f (responseSq r h (r + n) k) := by
  have : NeZero (r + n) := ⟨by omega⟩
  have hω := (Complex.isPrimitiveRoot_exp (r + n) (NeZero.ne _)).inv
  rw [← Complex.exp_neg] at hω
  rw [sum_gain_circulant hω]
  simp only [dft_cycleCoeff hn, responseSq]

private theorem levelCost_nonneg (t : ℝ) : 0 ≤ levelCost t := by
  have h := Real.one_sub_inv_le_log_of_pos (lt_of_lt_of_le one_pos (le_max_left 1 t))
  rw [levelCost]
  linarith

private theorem levelExponent_nonneg (t : ℝ) : 0 ≤ levelExponent t := by
  have h : 1 ≤ max 1 t := le_max_left _ _
  have h2 := Real.log_le_log (by linarith) (show 2 * max 1 t - 1 ≤ max 1 t ^ 2 by
    nlinarith [sq_nonneg (max 1 t - 1)])
  rw [Real.log_pow] at h2
  push_cast at h2
  rw [levelExponent]
  linarith

/-- The cost of an eigenvalue or a frequency grows with its squared gain. -/
theorem levelCost_mono : Monotone levelCost := by
  intro a b hab
  have h1 : 1 ≤ max 1 a := le_max_left _ _
  have h2 : max 1 a ≤ max 1 b := max_le_max_left _ hab
  have ha : 0 < max 1 a := by linarith
  have hb : 0 < max 1 b := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h
  have h3 : (max 1 a)⁻¹ - (max 1 b)⁻¹ ≤ 1 - max 1 a / max 1 b := by
    rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ ha.ne' hb.ne', one_sub_div hb.ne',
      div_le_div_iff₀ (by positivity) hb]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (mul_nonneg hb.le (sub_nonneg.2 h1))]
  rw [levelCost, levelCost]
  linarith

/-! ### The bounds -/

/-- **Converse for a filter before a Gaussian channel, by its frequency response.** Let every
message have probability at most `1 / M`, and let the mean energy of the `r + n` inputs on which the
window depends be at most `E`. The decoder `g` sees the `n` outputs `y` of the filter with noise and
a symbol `s m y` of the finite set `W`. If it finds the message with probability `p`, then for every
level `μ > 0`
`p log (M / |W|) ≤ ∑ k, levelCost (μ / v · R k) + E / (2 μ) + log 2`,
where `R k` is the squared absolute response at the frequency `k / (r + n)`. There is no
feedback. -/
theorem measureReal_filterMatrix_mul_log_le [MeasurableEq α] {W : Type*} [Fintype W]
    [MeasurableSpace W] (hv : v ≠ 0) (h : ℕ → ℝ) {x : α → Fin (r + n) → ℝ} (hx : Measurable x)
    {E : ℝ≥0} (hE : ∫⁻ m, ∑ j, ‖x m j‖ₑ ^ 2 ∂π ≤ E) {μ : ℝ} (hμ : 0 < μ)
    {s : α → (Fin n → ℝ) → W} (hs : Measurable fun p : α × (Fin n → ℝ) => s p.1 p.2)
    {g : (Fin n → ℝ) → W → α} (hg : Measurable fun p : (Fin n → ℝ) × W => g p.1 p.2)
    {M : ℝ} (hM : 0 < M) (hπ : ∀ m, π.real {m} ≤ 1 / M) :
    (linearJointLaw π v (filterMatrix r n h) x).real {p | g p.2 (s p.1 p.2) = p.1} *
        log (M / Fintype.card W) ≤
      ∑ k : Fin (r + n), levelCost (μ / v * responseSq r h (r + n) k) + E / (2 * μ) + log 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · refine (measureReal_linearJointLaw_mul_log_le hv hx hE hμ hs hg hM hπ).trans ?_
    gcongr
    simpa using Finset.sum_nonneg fun (k : Fin (r + 0)) _ => levelCost_nonneg _
  have he : Measurable fun y : Fin (r + n) → ℝ => y ∘ Fin.natAdd r :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.natAdd r i)
  rw [measureReal_filterMatrix_eq h hx hs hg,
    ← sum_gain_cycleCoeff hn h fun t => levelCost (μ / v * t)]
  exact measureReal_linearJointLaw_mul_log_le hv hx hE hμ
    (s := fun m y => s m (y ∘ Fin.natAdd r))
    (hs.comp (measurable_fst.prodMk (he.comp measurable_snd)))
    (g := fun y => g (y ∘ Fin.natAdd r))
    (hg.comp ((he.comp measurable_fst).prodMk measurable_snd)) hM hπ

/-- **The exponential bound for a filter before a Gaussian channel, by its frequency response.** As
`measureReal_filterMatrix_mul_log_le`, for an energy of the `r + n` inputs that is at most `E`
almost surely: the decoder finds the message with probability at most
`√(|W| / M · exp (∑ k, levelExponent (μ / v · R k) + E / μ))`. There is no feedback. -/
theorem measureReal_filterMatrix_le_sqrt [MeasurableEq α] {W : Type*} [Fintype W]
    [MeasurableSpace W] (hv : v ≠ 0) (h : ℕ → ℝ) {x : α → Fin (r + n) → ℝ} (hx : Measurable x)
    {E : ℝ≥0} (hE : ∀ᵐ m ∂π, ∑ j, ‖x m j‖ₑ ^ 2 ≤ E) {μ : ℝ} (hμ : 0 < μ)
    {s : α → (Fin n → ℝ) → W} (hs : Measurable fun p : α × (Fin n → ℝ) => s p.1 p.2)
    {g : (Fin n → ℝ) → W → α} (hg : Measurable fun p : (Fin n → ℝ) × W => g p.1 p.2)
    {M : ℝ} (hπ : ∀ m, π.real {m} ≤ 1 / M) :
    (linearJointLaw π v (filterMatrix r n h) x).real {p | g p.2 (s p.1 p.2) = p.1} ≤
      √(Fintype.card W / M * Real.exp
        (∑ k : Fin (r + n), levelExponent (μ / v * responseSq r h (r + n) k) + E / μ)) := by
  have he : Measurable fun y : Fin (r + n) → ℝ => y ∘ Fin.natAdd r :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.natAdd r i)
  have hM : 0 ≤ (Fintype.card W : ℝ) / M := by
    obtain ⟨m⟩ := nonempty_of_isProbabilityMeasure π
    exact div_nonneg (Nat.cast_nonneg _) (one_div_nonneg.1 (measureReal_nonneg.trans (hπ m)))
  rcases n.eq_zero_or_pos with rfl | hn
  · refine (measureReal_linearJointLaw_le_sqrt hv hx hE hμ hs hg hπ).trans ?_
    gcongr
    simpa using Finset.sum_nonneg fun (k : Fin (r + 0)) _ => levelExponent_nonneg _
  rw [measureReal_filterMatrix_eq h hx hs hg,
    ← sum_gain_cycleCoeff hn h fun t => levelExponent (μ / v * t)]
  exact measureReal_linearJointLaw_le_sqrt hv hx hE hμ
    (s := fun m y => s m (y ∘ Fin.natAdd r))
    (hs.comp (measurable_fst.prodMk (he.comp measurable_snd)))
    (g := fun y => g (y ∘ Fin.natAdd r))
    (hg.comp ((he.comp measurable_fst).prodMk measurable_snd)) hπ

/-- **A numerical instance.** The filter adds the last two inputs, and the decoder sees one output,
with noise of variance 1. The two frequencies are `0`, with squared response 4, and `1 / 2`, which
the filter blocks; with `levelCost_mono`, upper bounds on these responses suffice. One of 16
equally likely messages is sent as the inputs `(1, 0)` or `(-1, 0)`.
Every decoder is wrong with probability at least 2/5. -/
private example {g : (Fin 1 → ℝ) → Unit → Fin 16}
    (hg : Measurable fun p : (Fin 1 → ℝ) × Unit => g p.1 p.2) :
    (linearJointLaw (uniformOn Set.univ) 1 (filterMatrix 1 1 1)
      fun m : Fin 16 => if m < 8 then ![1, 0] else ![-1, 0]).real {p | g p.2 () = p.1} ≤ 3 / 5 := by
  have h := measureReal_filterMatrix_mul_log_le (π := uniformOn (Set.univ : Set (Fin 16)))
    (r := 1) (n := 1) (h := 1) (x := fun m => if m < 8 then ![1, 0] else ![-1, 0]) (v := 1)
    (E := 1) (M := 16) one_ne_zero (measurable_of_finite _) ?_ (μ := 1) one_pos
    (s := fun _ _ => ()) measurable_const hg (by norm_num)
    (fun m => by simp [measureReal_def, uniformOn_univ])
  · have hexp : Complex.exp (-(2 * Real.pi * Complex.I / 2)) = -1 := by
      rw [Complex.exp_neg, mul_assoc, mul_div_cancel_left₀ _ two_ne_zero,
        Complex.exp_pi_mul_I]
      norm_num
    have h0 : responseSq 1 1 2 0 ≤ 4 := by
      norm_num [responseSq, Finset.sum_range_succ]
    have h1 : responseSq 1 1 2 1 ≤ 0 := by
      simp [responseSq, Finset.sum_range_succ, hexp]
    have hc4 : levelCost 4 = log 2 - 3 / 8 := by
      rw [levelCost, max_eq_right (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
      ring
    have hc0 : levelCost 0 = 0 := by simp [levelCost]
    have h16 : log 16 = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hb0 := (levelCost_mono h0).trans_eq hc4
    have hb1 := (levelCost_mono h1).trans_eq hc0
    rw [Fin.sum_univ_two] at h
    norm_num [h16] at h h2
    nlinarith
  · refine (lintegral_mono (g := fun _ => 1) fun m => ?_).trans_eq (by simp)
    by_cases hm : m < 8 <;> simp [hm, Fin.sum_univ_two]

end Cslib.Probability.GaussianChannel
