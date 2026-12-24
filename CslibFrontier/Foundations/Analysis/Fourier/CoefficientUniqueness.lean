/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Fourier coefficients determine an integrable function

Mathlib reconstructs square-integrable functions on a circle from their Fourier coefficients. An
integrable function need not be square integrable, and its Fourier series need not converge, but its
coefficients still determine it almost everywhere.

## Main results

* `Cslib.ForMathlib.AddCircle.ae_eq_zero_of_fourierCoeff_eq_zero`: an integrable function whose
  Fourier coefficients all vanish is zero almost everywhere.
* `Cslib.ForMathlib.AddCircle.memLp_two_of_summable_sq_fourierCoeff`: an integrable function whose
  Fourier coefficients are square summable is square integrable.

## References

This is an original assembly of Mathlib's API: trigonometric polynomials are uniformly dense in the
continuous functions, and those approximate the indicator of a closed set.
-/

public section

open MeasureTheory Filter Topology Set

namespace Cslib.ForMathlib.AddCircle

/-- An integrable function on a circle whose Fourier coefficients all vanish is zero almost
everywhere. -/
theorem ae_eq_zero_of_fourierCoeff_eq_zero {P : ℝ} [hP : Fact (0 < P)] {f : AddCircle P → ℂ}
    (hf : Integrable f AddCircle.haarAddCircle) (h : ∀ n, AddCircle.fourierCoeff f n = 0) :
    f =ᵐ[AddCircle.haarAddCircle] 0 := by
  have bdd (g : C(AddCircle P, ℂ)) : Integrable (fun x => g x * f x) AddCircle.haarAddCircle :=
    hf.bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
  let L : C(AddCircle P, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ x, g x * f x ∂AddCircle.haarAddCircle
      map_add' := fun g₁ g₂ => by
        simp only [add_apply, add_mul]
        exact integral_add (bdd g₁) (bdd g₂)
      map_smul' := fun c g => by
        simp only [smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul _ _ }
  have hL : Continuous L := by
    refine AddMonoidHomClass.continuous_of_bound L (∫ x, ‖f x‖ ∂AddCircle.haarAddCircle) fun g => ?_
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [mul_comm, ← integral_const_mul]
    refine integral_mono (bdd g).norm (hf.norm.const_mul _) fun x => ?_
    beta_reduce
    rw [norm_mul]
    gcongr
    exact g.norm_coe_le_norm x
  have zero (g : C(AddCircle P, ℂ)) : ∫ x, g x * f x ∂AddCircle.haarAddCircle = 0 := by
    have le : (Submodule.span ℂ (range (@AddCircle.fourier P))).topologicalClosure ≤ L.ker := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨n, rfl⟩
        have := h (-n)
        rw [AddCircle.fourierCoeff, neg_neg] at this
        exact this
      · exact isClosed_singleton.preimage hL
    rw [AddCircle.span_fourier_closure_eq_top] at le
    exact le (Submodule.mem_top (x := g))
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf fun s hs => ?_
  rw [← integral_indicator hs.measurableSet]
  refine tendsto_nhds_unique (l := atTop)
    (f := fun n : ℕ => ∫ x, ((hs.apprSeq n x : ℝ) : ℂ) * f x ∂AddCircle.haarAddCircle) ?_ ?_
  · refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) (fun n => ?_) hf.norm
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact (bdd ⟨fun x => ((hs.apprSeq n x : ℝ) : ℂ), by fun_prop⟩).aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      have := HasOuterApproxClosed.apprSeq_apply_le_one hs n x
      simpa using this
    · have := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hs) x)
      have := ((Complex.continuous_ofReal.comp NNReal.continuous_coe).tendsto _).comp this
      have e : s.indicator f x =
          (Complex.ofReal ∘ NNReal.toReal) (s.indicator (fun _ => 1) x) * f x := by
        by_cases hx : x ∈ s
        · rw [indicator_of_mem hx, indicator_of_mem hx]
          simp
        · rw [indicator_of_notMem hx, indicator_of_notMem hx]
          simp
      rw [e]
      exact this.mul_const (f x)
  · refine tendsto_const_nhds.congr fun n => (zero ⟨fun x => ((hs.apprSeq n x : ℝ) : ℂ), ?_⟩).symm
    fun_prop

/-- An integrable function on a circle whose Fourier coefficients are square summable is square
integrable. -/
theorem memLp_two_of_summable_sq_fourierCoeff {P : ℝ} [hP : Fact (0 < P)] {f : AddCircle P → ℂ}
    (hf : Integrable f AddCircle.haarAddCircle)
    (h : Summable fun n => ‖AddCircle.fourierCoeff f n‖ ^ 2) :
    MemLp f 2 AddCircle.haarAddCircle := by
  have mem : Memℓp (AddCircle.fourierCoeff f) 2 := memℓp_gen (by simpa using h)
  set g := (AddCircle.fourierBasis (T := P)).repr.symm ⟨_, mem⟩ with hg
  have coeff (n : ℤ) : AddCircle.fourierCoeff g n = AddCircle.fourierCoeff f n := by
    rw [← AddCircle.fourierBasis_repr, hg, LinearIsometryEquiv.apply_symm_apply]
    rfl
  have int : Integrable g AddCircle.haarAddCircle := (Lp.memLp g).integrable one_le_two
  have zero := ae_eq_zero_of_fourierCoeff_eq_zero (hf.sub int) fun n => by
    have := coeff n
    rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff] at this
    rw [AddCircle.fourierCoeff]
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (hf.fourier_smul _) (int.fourier_smul _), this, sub_self]
  exact (Lp.memLp g).ae_eq (zero.mono fun x hx => (sub_eq_zero.mp hx).symm)

end Cslib.ForMathlib.AddCircle
