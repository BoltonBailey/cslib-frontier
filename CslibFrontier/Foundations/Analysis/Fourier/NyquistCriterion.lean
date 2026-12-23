/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CslibFrontier.Foundations.Analysis.Fourier.CoefficientUniqueness
import CslibFrontier.Foundations.Analysis.Lattice.Fourier

/-!
# Nyquist's criterion for zero intersymbol interference

A transmitter sends the symbols `a k` as the waveform `∑ k, a k * x (t - k T)`. The receiver reads
symbol `n` at time `n T`. The other symbols do not disturb the reading exactly when the pulse `x`
is one at time zero and zero at every other multiple of `T` (`IsNyquistPulse`). Nyquist's criterion
says which spectra give such pulses: the copies of the spectrum shifted by the multiples of `1 / T`
add up to the constant `T`.

The spectrum `X` is any integrable function and the pulse is its inverse Fourier transform. The
shifted copies of an integrable function add up at almost every frequency only, so the criterion is
stated for almost every frequency. The source states it for every frequency and names no hypothesis
on `X`.

This is not the theorem on thermal noise in `CslibFrontier.Languages.Electrical.NyquistNoise`.

## Main definitions

* `Cslib.Nyquist.IsNyquistPulse`: the condition for zero intersymbol interference.
* `Cslib.Nyquist.raisedCosine`: the raised cosine spectrum.

## Main results

* `Cslib.Nyquist.isNyquistPulse_iff_forall_sum`: the condition says that every symbol is read back.
* `Cslib.Nyquist.isNyquistPulse_fourierInv_iff`: Nyquist's criterion.
* `Cslib.Nyquist.IsNyquistPulse.one_le_two_mul_mul`: in the band `[-W, W]` the symbol period is at
  least `1 / (2 W)`.
* `Cslib.Nyquist.IsNyquistPulse.ae_eq_of_bandLimited`: at that period the spectrum is constant.
* `Cslib.Nyquist.isNyquistPulse_raisedCosine`: the raised cosine has zero intersymbol interference
  for every roll-off factor from `0` to `1`.

## References

* [J. G. Proakis and M. Salehi, *Digital Communications*, fifth edition][ProakisSalehi2008],
  Section 9.2-1, pp. 604-607: zero interference (9.2-11), Nyquist's theorem (9.2-12) and (9.2-13),
  the cases `T < 1 / (2 W)` and `T = 1 / (2 W)`, and the raised cosine spectrum (9.2-26).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped FourierTransform

namespace Cslib.Nyquist

/-- The pulse `x` is one at time zero and zero at every other multiple of the symbol period `T`. -/
def IsNyquistPulse (T : ℝ) (x : ℝ → ℂ) : Prop :=
  ∀ k : ℤ, x (k * T) = if k = 0 then 1 else 0

variable {X : ℝ → ℂ} {P T W β : ℝ}

/-- **Zero intersymbol interference.** Exactly the Nyquist pulses return every symbol of every
finite message at its own instant. -/
theorem isNyquistPulse_iff_forall_sum {x : ℝ → ℂ} :
    IsNyquistPulse T x ↔
      ∀ (a : ℤ →₀ ℂ) (n : ℤ), (a.sum fun k c => c * x (n * T - k * T)) = a n := by
  have shift (n k : ℤ) : (n * T - k * T : ℝ) = (n - k : ℤ) * T := by push_cast; ring
  refine ⟨fun h a n => ?_, fun h n => ?_⟩
  · simp only [shift, h _, sub_eq_zero, mul_ite, mul_one, mul_zero]
    rw [Finsupp.sum_ite_eq]
    split_ifs with hn
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hn).symm
  · have := h (.single 0 1) n
    rw [Finsupp.sum_single_index (zero_mul _)] at this
    simpa [Finsupp.single_apply, eq_comm] using this

private theorem periodic_tsum (X : ℝ → ℂ) (P : ℝ) :
    Function.Periodic (fun f => ∑' m : ℤ, X (f + m * P)) P := by
  intro f
  beta_reduce
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq fun m : ℤ => X (f + m * P)]
  refine tsum_congr fun m => congrArg X ?_
  rw [Equiv.coe_addRight]
  push_cast
  ring

/-- The integers, as the lattice of multiples of `P`. -/
private noncomputable def multiples (hP : 0 < P) : ℤ ≃ Submodule.span ℤ {P} :=
  Equiv.ofBijective (fun m => ⟨m • P, Submodule.mem_span_singleton.mpr ⟨m, rfl⟩⟩)
    ⟨fun _ _ h => (zsmul_left_strictMono hP).injective (congrArg Subtype.val h), fun ⟨_, h⟩ =>
      (Submodule.mem_span_singleton.mp h).imp fun _ h => Subtype.ext h⟩

private theorem coe_multiples (hP : 0 < P) (m : ℤ) : (multiples hP m : ℝ) = m * P :=
  zsmul_eq_mul P m

private theorem countable_multiples (hP : 0 < P) : Countable (Submodule.span ℤ {P}) :=
  (multiples hP).symm.injective.countable

private theorem isAddFundamentalDomain (hP : 0 < P) :
    IsAddFundamentalDomain (Submodule.span ℤ {P}) (Ioc 0 P) volume := by
  refine .mk' measurableSet_Ioc.nullMeasurableSet fun x => ?_
  rw [← (multiples hP).existsUnique_congr_right]
  have := existsUnique_add_zsmul_mem_Ioc hP x 0
  simpa only [Submodule.vadd_def, vadd_eq_add, coe_multiples, zsmul_eq_mul, zero_add,
    add_comm x] using this

/-- The Fourier coefficients of a sum of translates are samples of the Fourier transform. -/
private theorem fourierCoeff_lift [hP : Fact (0 < P)] (hX : Integrable X) (n : ℤ) :
    AddCircle.fourierCoeff (periodic_tsum X P).lift n = P⁻¹ * 𝓕 X (n / P) := by
  have := countable_multiples hP.out
  have hP' := hP.out.ne'
  have dual : (n / P : ℝ) ∈ LinearMap.BilinForm.dualSubmodule (innerₗ ℝ)
      (Submodule.span ℤ {P}) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine Submodule.mem_one.mpr ⟨m * n, ?_⟩
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, zsmul_eq_mul, innerₗ_apply_apply,
      RCLike.inner_apply, map_div₀, map_intCast, conj_trivial]
    field_simp
  rw [← Cslib.ForMathlib.ZLattice.integral_fourierChar_tsum_translate
    (isAddFundamentalDomain hP.out) hX dual, AddCircle.fourierCoeff_eq_intervalIntegral _ n 0,
    zero_add, intervalIntegral.integral_of_le hP.out.le, one_div, Complex.real_smul,
    Complex.ofReal_inv]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  beta_reduce
  rw [← (multiples hP.out).tsum_eq, Function.Periodic.lift_coe, smul_eq_mul,
    AddCircle.fourier_coe_apply, Real.fourierChar_apply]
  simp only [coe_multiples]
  congr 2
  simp only [Int.cast_neg, mul_neg, neg_mul, RCLike.inner_apply, conj_trivial, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_intCast]
  field_simp

private theorem integrable_tsum {F : ℤ → ℝ → ℂ} {μ : Measure ℝ} (hF : ∀ m, Integrable (F m) μ)
    (fin : ∫⁻ f, ∑' m, ‖F m f‖ₑ ∂μ < ⊤) : Integrable (fun f => ∑' m, F m f) μ := by
  have sum : ∀ᵐ f ∂μ, Summable fun m => F m f := by
    filter_upwards [ae_lt_top' (by fun_prop) fin.ne] with f hf
    exact .of_norm (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hf.ne))
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (s : Finset ℤ) f => ∑ m ∈ s, F m f)
    (fun s => (integrable_finsetSum s fun m _ => hF m).1) ?_, lt_of_le_of_lt ?_ fin⟩
  · filter_upwards [sum] with f hf using hf.hasSum
  · exact lintegral_mono fun f => eNorm_tsum_le_tsum_eNorm

/-- The sum of translates is integrable over one period. -/
private theorem integrableOn_tsum (hP : 0 < P) (hX : Integrable X) :
    IntegrableOn (fun f => ∑' m : ℤ, X (f + m * P)) (Ioc 0 P) := by
  have fin : ∫⁻ f in Ioc 0 P, ∑' m : ℤ, ‖X (f + m * P)‖ₑ < ⊤ := by
    have := countable_multiples hP
    have : VAddInvariantMeasure (Submodule.span ℤ {P}) ℝ volume :=
      inferInstanceAs (VAddInvariantMeasure (Submodule.span ℤ {P}).toAddSubgroup ℝ volume)
    have h := (isAddFundamentalDomain hP).lintegral_eq_tsum'' (‖X ·‖ₑ)
    rw [← (multiples hP).tsum_eq] at h
    simp only [Submodule.vadd_def, vadd_eq_add, coe_multiples, add_comm (_ * P)] at h
    rw [lintegral_tsum fun m => ?_, ← h]
    · exact hX.2
    · exact (((measurePreserving_add_right volume (m * P)).integrable_comp_of_integrable
        hX).1.eNorm).restrict
  have int (m : ℤ) : Integrable (fun f => X (f + m * P)) (volume.restrict (Ioc 0 P)) :=
    ((measurePreserving_add_right volume (m * P)).integrable_comp_of_integrable hX).restrict
  exact integrable_tsum int fin

/-- What holds almost everywhere on the circle holds almost everywhere on the line. -/
private theorem ae_coe [hP : Fact (0 < P)] {p : AddCircle P → Prop}
    (h : ∀ᵐ x ∂AddCircle.haarAddCircle, p x) : ∀ᵐ f : ℝ, p f := by
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← iUnion_Ioc_add_zsmul hP.out 0,
    ae_restrict_iUnion_iff]
  intro n
  rw [add_smul, one_smul, ← add_assoc]
  refine (AddCircle.measurePreserving_mk P (0 + n • P)).quasiMeasurePreserving.ae ?_
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  exact Measure.ae_smul_measure h _

/-- **Nyquist's criterion.** The pulse with the integrable spectrum `X` has zero intersymbol
interference at the symbol period `T` exactly when the copies of `X` shifted by the multiples of
`1 / T` add up to `T` at almost every frequency. -/
theorem isNyquistPulse_fourierInv_iff (hX : Integrable X) (hT : 0 < T) :
    IsNyquistPulse T (𝓕⁻ X) ↔ ∀ᵐ f : ℝ, ∑' m : ℤ, X (f + m / T) = T := by
  have hP : Fact (0 < T⁻¹) := ⟨inv_pos.mpr hT⟩
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  set B := (periodic_tsum X T⁻¹).lift with hB
  have const (n : ℤ) := congrFun (AddCircle.fourierCoeff_const (T := T⁻¹) (T : ℂ)) n
  have pulse : IsNyquistPulse T (𝓕⁻ X) ↔
      ∀ n : ℤ, AddCircle.fourierCoeff B n =
        AddCircle.fourierCoeff (fun _ : AddCircle T⁻¹ => (T : ℂ)) n := by
    have sample (n : ℤ) : AddCircle.fourierCoeff B n = T * 𝓕⁻ X ((-n : ℤ) * T) := by
      have arg : (n / T⁻¹ : ℝ) = -((-n : ℤ) * T) := by
        rw [div_inv_eq_mul, Int.cast_neg, neg_mul, neg_neg]
      rw [hB, fourierCoeff_lift hX, Real.fourierInv_eq_fourier_neg, arg, inv_inv]
    simp only [sample, const, Pi.single_apply]
    refine ⟨fun h n => by rw [h]; simp, fun h k => ?_⟩
    have := h (-k)
    rw [neg_neg] at this
    exact mul_left_cancel₀ hT' (this.trans (by simp))
  simp only [div_eq_mul_inv]
  rw [pulse]
  constructor <;> intro h
  · have int : Integrable B AddCircle.haarAddCircle := by
      have : MemLp (fun f => ∑' m : ℤ, X (f + m * T⁻¹)) 1
          (volume.restrict (Ioc 0 (0 + T⁻¹))) := by
        rw [memLp_one_iff_integrable, zero_add]
        exact integrableOn_tsum hP.out hX
      have := this.memLp_liftIoc.haarAddCircle
      rwa [memLp_one_iff_integrable, AddCircle.liftIoc_eq_periodicLift (periodic_tsum X _)] at this
    have zero := Cslib.ForMathlib.AddCircle.ae_eq_zero_of_fourierCoeff_eq_zero
      (int.sub (integrable_const (T : ℂ))) fun n => by
        have := h n
        rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff] at this
        rw [AddCircle.fourierCoeff]
        simp only [Pi.sub_apply, smul_sub]
        rw [integral_sub (int.fourier_smul _) ((integrable_const _).fourier_smul _), this, sub_self]
    exact ae_coe (zero.mono fun x hx => sub_eq_zero.mp hx)
  · intro n
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ n 0,
      AddCircle.fourierCoeff_eq_intervalIntegral _ n 0]
    congr 1
    refine intervalIntegral.integral_congr_ae (h.mono fun f hf _ => ?_)
    exact congrArg _ hf

/-- **The Nyquist rate.** If a pulse with spectrum in `[-W, W]` has zero intersymbol interference
at the symbol period `T`, then `T` is at least `1 / (2 W)`. -/
theorem IsNyquistPulse.one_le_two_mul_mul (h : IsNyquistPulse T (𝓕⁻ X)) (hX : Integrable X)
    (hT : 0 < T) (hW : ∀ f, W < |f| → X f = 0) : 1 ≤ 2 * W * T := by
  by_contra! lt
  have gap : W < 1 / T - W := by
    have : 2 * W < 1 / T := (lt_div_iff₀ hT).mpr lt
    linarith
  obtain ⟨f, hf, h₀, h₁⟩ :=
    (Measure.dense_of_ae ((isNyquistPulse_fourierInv_iff hX hT).mp h)).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr gap)
  have zero (m : ℤ) : X (f + m / T) = 0 := by
    refine hW _ (lt_abs.mpr ?_)
    rcases le_or_gt 0 m with hm | hm
    · have : (0 : ℝ) ≤ m / T := div_nonneg (by exact_mod_cast hm) hT.le
      exact .inl (by linarith)
    · have : (m : ℝ) / T ≤ -1 / T := by gcongr; exact_mod_cast Int.le_sub_one_of_lt hm
      rw [neg_div] at this
      exact .inr (by linarith)
  simp only [mem_ofPred_eq, zero, tsum_zero] at hf
  exact hT.ne' (by exact_mod_cast hf.symm)

/-- At the Nyquist rate the spectrum is constant on its band: only the ideal low-pass spectrum has
zero intersymbol interference. -/
theorem IsNyquistPulse.ae_eq_of_bandLimited (h : IsNyquistPulse T (𝓕⁻ X)) (hX : Integrable X)
    (hT : 0 < T) (hW : ∀ f, 1 / (2 * T) < |f| → X f = 0) :
    ∀ᵐ f : ℝ, |f| < 1 / (2 * T) → X f = T := by
  refine ((isNyquistPulse_fourierInv_iff hX hT).mp h).mono fun f hf lt => Eq.trans ?_ hf
  rw [tsum_eq_single 0, Int.cast_zero, zero_div, add_zero]
  intro m hm
  refine hW _ ?_
  have one : 1 / T ≤ |(m : ℝ) / T| := by
    rw [abs_div, abs_of_pos hT]
    gcongr
    exact_mod_cast Int.one_le_abs hm
  have half : 1 / T = 1 / (2 * T) + 1 / (2 * T) := by field_simp; norm_num
  have := abs_sub_abs_le_abs_sub ((m : ℝ) / T) (-f)
  rw [abs_neg, sub_neg_eq_add, add_comm (_ / T)] at this
  linarith

/-! ### The raised cosine -/

/-- The raised cosine spectrum with roll-off factor `β`, for the symbol period `T`. -/
noncomputable def raisedCosine (β T f : ℝ) : ℝ :=
  if |f| ≤ (1 - β) / (2 * T) then T
  else if |f| ≤ (1 + β) / (2 * T) then
    T / 2 * (1 + Real.cos (Real.pi * T / β * (|f| - (1 - β) / (2 * T))))
  else 0

private theorem raisedCosine_div (hT : 0 < T) (u : ℝ) :
    raisedCosine β T (u / T) = if |u| ≤ (1 - β) / 2 then T else if |u| ≤ (1 + β) / 2 then
      T / 2 * (1 + Real.cos (Real.pi / β * (|u| - (1 - β) / 2))) else 0 := by
  have edge (c : ℝ) : |u / T| ≤ c / (2 * T) ↔ |u| ≤ c / 2 := by
    rw [abs_div, abs_of_pos hT, ← div_div, div_le_div_iff_of_pos_right hT]
  have phase : Real.pi * T / β * (|u / T| - (1 - β) / (2 * T)) =
      Real.pi / β * (|u| - (1 - β) / 2) := by
    rw [abs_div, abs_of_pos hT]
    field_simp
  rw [raisedCosine, phase]
  simp only [edge]

/-- Beyond half the symbol rate, the band edge included, the spectrum vanishes. -/
private theorem raisedCosine_stop (hT : 0 < T) (hβ : 0 ≤ β) {u : ℝ} (h : (1 + β) / 2 ≤ |u|)
    (h' : 1 / 2 < |u|) : raisedCosine β T (u / T) = 0 := by
  rw [raisedCosine_div hT, ite_eq_right (by linarith)]
  split_ifs with le
  · have e : |u| = (1 + β) / 2 := le_antisymm le h
    have : β ≠ 0 := by rintro rfl; linarith
    rw [e, show Real.pi / β * ((1 + β) / 2 - (1 - β) / 2) = Real.pi by field_simp; ring,
      Real.cos_pi]
    ring
  · rfl

/-- Two shifted copies overlap, and they complement each other. -/
private theorem raisedCosine_fold (hT : 0 < T) (h₀ : 0 ≤ β) {u : ℝ} (hu : 0 ≤ u)
    (hu' : u < 1 / 2) :
    raisedCosine β T (u / T) + raisedCosine β T ((1 - u) / T) = T := by
  have a : |u| = u := abs_of_nonneg hu
  have b : |1 - u| = 1 - u := abs_of_nonneg (by linarith)
  rcases le_or_gt u ((1 - β) / 2) with h | h
  · rw [raisedCosine_stop (u := 1 - u) hT h₀ (by rw [b]; linarith) (by rw [b]; linarith),
      raisedCosine_div hT, ite_eq_left (by rwa [a]), add_zero]
  · have : β ≠ 0 := by rintro rfl; linarith
    rw [raisedCosine_div hT, raisedCosine_div hT, a, b, ite_eq_right h.not_ge,
      ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith),
      show Real.pi / β * (1 - u - (1 - β) / 2) =
        Real.pi - Real.pi / β * (u - (1 - β) / 2) by field_simp; ring, Real.cos_pi_sub]
    ring

private theorem tsum_raisedCosine (hT : 0 < T) (h₀ : 0 ≤ β) (h₁ : β ≤ 1) {f : ℝ}
    (hf : Int.fract (T * f) ≠ 1 / 2) : ∑' m : ℤ, raisedCosine β T (f + m / T) = T := by
  have even (u : ℝ) : raisedCosine β T (-u / T) = raisedCosine β T (u / T) := by
    rw [raisedCosine_div hT, raisedCosine_div hT, abs_neg]
  obtain ⟨u, hu⟩ : ∃ u, u = Int.fract (T * f) := ⟨_, rfl⟩
  have a : 0 ≤ u := hu ▸ Int.fract_nonneg _
  have b : u < 1 := hu ▸ Int.fract_lt_one _
  rw [← (Equiv.subRight ⌊T * f⌋).tsum_eq]
  have e (m : ℤ) : f + ((Equiv.subRight ⌊T * f⌋ m : ℤ) : ℝ) / T = (u + m) / T := by
    rw [Equiv.subRight_apply, hu, Int.fract]
    push_cast
    field_simp
    ring
  simp only [e]
  rw [tsum_eq_sum (s := {0, -1}), Finset.sum_pair (by decide), Int.cast_zero, add_zero,
    show u + ((-1 : ℤ) : ℝ) = -(1 - u) by push_cast; ring, even]
  · rcases lt_or_gt_of_ne (hu ▸ hf : u ≠ 1 / 2) with h | h
    · exact raisedCosine_fold hT h₀ a h
    · have := raisedCosine_fold hT h₀ (u := 1 - u) (by linarith) (by linarith)
      rwa [sub_sub_cancel, add_comm] at this
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have : 1 ≤ |u + m| := by
      rcases (by omega : 1 ≤ m ∨ m ≤ -2) with h | h
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h
        exact le_abs.mpr (.inl (by linarith))
      · have : (m : ℝ) ≤ -2 := by exact_mod_cast h
        exact le_abs.mpr (.inr (by linarith))
    exact raisedCosine_stop hT h₀ (by linarith) (by linarith)

/-- The raised cosine spectrum is integrable, so the criterion and its consequences apply. -/
theorem integrable_raisedCosine (β T : ℝ) : Integrable (raisedCosine β T) := by
  have bound (f : ℝ) : ‖raisedCosine β T f‖ ≤ |T| := by
    have h := Real.neg_one_le_cos (Real.pi * T / β * (|f| - (1 - β) / (2 * T)))
    have h' := Real.cos_le_one (Real.pi * T / β * (|f| - (1 - β) / (2 * T)))
    rw [raisedCosine, Real.norm_eq_abs]
    split_ifs
    · exact le_rfl
    · rw [abs_mul, abs_div, abs_two, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + _)]
      nlinarith [abs_nonneg T]
    · simp
  have meas : Measurable (raisedCosine β T) := by
    refine .ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
      (.ite (measurableSet_le (by fun_prop) measurable_const) ?_ measurable_const)
    fun_prop
  set R := max ((1 - β) / (2 * T)) ((1 + β) / (2 * T)) with hR
  refine (integrableOn_iff_integrable_of_support_subset (s := Icc (-R) R) fun f hf => ?_).mp
    (Measure.integrableOn_of_bounded (by simp) meas.aestronglyMeasurable (ae_of_all _ bound))
  by_contra out
  rw [mem_Icc, ← abs_le, not_le, hR, max_lt_iff] at out
  exact hf (by rw [raisedCosine, ite_eq_right out.1.not_ge, ite_eq_right out.2.not_ge])

/-- **The raised cosine spectrum** has zero intersymbol interference, for every roll-off factor. At
`β = 0` it is the ideal low-pass spectrum. -/
theorem isNyquistPulse_raisedCosine (hT : 0 < T) (h₀ : 0 ≤ β) (h₁ : β ≤ 1) :
    IsNyquistPulse T (𝓕⁻ fun f => (raisedCosine β T f : ℂ)) := by
  refine (isNyquistPulse_fourierInv_iff (integrable_raisedCosine β T).ofReal hT).mpr ?_
  have countable : {f : ℝ | Int.fract (T * f) = 1 / 2}.Countable := by
    refine (countable_range fun m : ℤ => ((m + 1 / 2) / T : ℝ)).mono ?_
    intro f hf
    refine ⟨⌊T * f⌋, ?_⟩
    have := Int.floor_add_fract (T * f)
    rw [show Int.fract (T * f) = 1 / 2 from hf] at this
    beta_reduce
    rw [this, mul_div_cancel_left₀ f hT.ne']
  filter_upwards [countable.ae_notMem volume] with f hf
  exact (Complex.ofReal_tsum _).symm.trans (congrArg _ (tsum_raisedCosine hT h₀ h₁ hf))

end Cslib.Nyquist
