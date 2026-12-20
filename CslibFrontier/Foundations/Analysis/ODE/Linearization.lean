/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, beside `CslibFrontier/Foundations/Analysis/ODE/StateSpace.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.StateSpace
import CslibFrontier.Foundations.Topology.FirstContact
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Linearization over an operating range: the first-exit-time argument

A nonlinear loop `ẋ = A x + f(t) + B (d(t) + R(C x))` is a linear system whose disturbance
channel `B` is driven by a bounded disturbance `d` and by the remainder `R` of a device law,
evaluated at the controlling variable `v = C x`. Its *linear trajectory* solves
`ẋ_lin = A x_lin + f(t)` from the same initial state. The forcing `f` carries the external input
and the operating-point terms; the linear system itself is an `LTISystem` with state matrix
`A`, input matrix `B` (the disturbance channel) and output matrix `C`, whose feedthrough is not
used.

The hypotheses are:
* **the remainder bound** on a declared range `‖v - v₀‖ ≤ ρ` (with `R` continuous there);
* **the gain** `Cslib.ForMathlib.LTISystem.PeakGainLE S G`: every zero-state response with input
  bounded by `W` on `[0, T]` has `‖C x T‖ ≤ G W`. A bound `G` on the `L¹` norm of the response
  kernel (row sums of the entrywise `L¹` norms, for the sup norms used here) gives it;
* **the disturbance envelope** `‖d‖ ≤ U`;
* **the linear trajectory's range:** `‖C x_lin t - v₀‖ ≤ ρ₀` for `t ≥ 0`. For an input `u` with
  `|u| ≤ U_u` this follows from the gain from `u`, which is how the client derives it.

All norms on `m → ℝ` and `p → ℝ` are sup norms.

The proof is a first-exit-time argument (`ContinuousOn.lt_of_firstExit`, in
`CslibFrontier.Foundations.Topology.FirstContact`): suppose
`‖C x - C x_lin‖` first reaches `δ` at `T`. Up to `T` the controlling variable stays within
`ρ₀ + δ` of `v₀`, so the remainder is at most `K`, and the deviation `x - x_lin`, which is the
zero-state response to the disturbance `d + R(C x)`, has `‖C (x - x_lin) T‖ ≤ G (U + K) < δ`.

## Main results

* `Cslib.ForMathlib.LTISystem.norm_mulVec_sub_lt_of_firstExit`: the general form, with a uniform
  remainder bound `K` on the enlarged range.
* `Cslib.ForMathlib.LTISystem.firstExit_quadratic_lt`,
  `Cslib.ForMathlib.LTISystem.firstExit_quadratic`: the remainder bound
  `‖R v‖ ≤ (M/2) ‖v - v₀‖²`. If `G (U + (M/2)(ρ₀ + δ)²) < δ` and `ρ₀ + δ ≤ ρ`, the solution stays
  in the range and `‖C x - C x_lin‖ < δ`. The sharp form bounds the deviation by any `δ₀` with
  `G (U + (M/2)(ρ₀ + δ₀)²) ≤ δ₀`, such as the small root of the quadratic, provided a second
  radius `δ₁ > δ₀` satisfies the strict condition `G (U + (M/2)(ρ₀ + δ₁)²) < δ₁` and
  `ρ₀ + δ₁ ≤ ρ`.
* `Cslib.ForMathlib.LTISystem.firstExit_piecewiseLinear`: a remainder that vanishes on the range
  (`M = 0`): if the linear trajectory stays within `ρ₀ < ρ`, the solution is the linear trajectory.
  This needs no gain and holds for unstable `A` too.
* `Cslib.ForMathlib.abs_le_max_abs_mul_of_sector`, `Cslib.ForMathlib.LTISystem.firstExit_sector`: a
  sector `[k₁, k₂]` gives `|r(v)| ≤ max(|k₁|, |k₂|) |v - v₀|`, and a remainder bound
  `‖R v‖ ≤ k ‖v - v₀‖` with the small gain condition `G k < 1` gives invariance and the deviation
  bound `G (U + k ρ₀) / (1 - G k)`.

The circle-criterion form of the sector case (#9015) is not part of this file.
-/

public section

open Set Matrix Filter Topology Metric

namespace Cslib.ForMathlib.LTISystem

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- **A peak-to-peak gain bound on every horizon.** `S.PeakGainLE G` says that every zero-state
response of `ẋ = A x + B w` on `[0, T]`, for an input `w` continuous on `[0, T]` with
`‖w s‖ ≤ W` there, has `‖C x T‖ ≤ G W` (sup norms). The feedthrough `D` is not involved.

A bound `G` on the `L¹` norm of the response kernel `C exp (t A) B` gives it, through the output
formula `LTISystem.IsSolutionOn.output_eq`. -/
@[expose] def PeakGainLE (S : LTISystem n m p) (G : ℝ) : Prop :=
  ∀ T, 0 ≤ T → ∀ (w : ℝ → m → ℝ) (x : ℝ → n → ℝ) (W : ℝ), ContinuousOn w (Icc 0 T) →
    S.IsSolutionOn w x (Icc 0 T) → x 0 = 0 → (∀ s ∈ Icc 0 T, ‖w s‖ ≤ W) →
    ‖S.C *ᵥ x T‖ ≤ G * W

variable {S : LTISystem n m p} {G : ℝ}

/-- A peak-to-peak gain bound is nonnegative. -/
theorem PeakGainLE.nonneg (hG : PeakGainLE S G) : 0 ≤ G := by
  have h := hG 0 le_rfl (fun _ => 0) (fun _ => 0) 1 continuousOn_const
    (fun t _ => by simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 0) (0 : n → ℝ)) rfl
    (fun _ _ => by simp)
  simpa using h

variable {f : ℝ → n → ℝ} {d : ℝ → m → ℝ} {R : (p → ℝ) → m → ℝ} {x xl : ℝ → n → ℝ}
  {v₀ : p → ℝ} {U K ρ₀ ρ δ : ℝ}

omit [Fintype p] in
/-- The deviation from the linear trajectory solves the linear state equation, driven by the
disturbance `w`. -/
private theorem isSolutionOn_sub {w : ℝ → m → ℝ}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (S.A *ᵥ x t + f t + S.B *ᵥ w t) (Ici 0) t)
    (hxl : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt xl (S.A *ᵥ xl t + f t) (Ici 0) t) :
    S.IsSolutionOn w (x - xl) (Ici 0) := fun t ht =>
  HasDerivWithinAt.congr_deriv (HasDerivWithinAt.sub (hx t ht) (hxl t ht))
    (by rw [Pi.sub_apply, mulVec_sub]; abel)

omit [Fintype m] [Fintype p] in
/-- The controlling variable `C y` of a curve `y` differentiable within `[0, ∞)` is continuous
there. -/
private theorem continuousOn_mulVec {y y' : ℝ → n → ℝ}
    (hy : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' t) (Ici 0) t) :
    ContinuousOn (fun t => S.C *ᵥ y t) (Ici 0) :=
  ((continuous_const (y := S.C)).matrix_mulVec continuous_id).comp_continuousOn
    fun t ht => (hy t ht).continuousWithinAt

/-- The controlling variable stays within `ρ₀ + δ` of `v₀` while it stays within `δ` of the
linear trajectory's. -/
private theorem norm_sub_le_of_le {a b v₀ : p → ℝ} (h : ‖a - b‖ ≤ δ) (hb : ‖b - v₀‖ ≤ ρ₀) :
    ‖a - v₀‖ ≤ ρ₀ + δ := by
  linarith [norm_sub_le_norm_sub_add_norm_sub a b v₀]

section GainBased

/-! ### The gain-based forms

The loop `ẋ = A x + f(t) + B (d(t) + R(C x))` and the linear trajectory `ẋ_lin = A x_lin + f(t)`
on `[0, ∞)` from the same initial state, with the gain `S.PeakGainLE G`, a continuous
disturbance with `‖d‖ ≤ U` and the linear trajectory's range `‖C x_lin - v₀‖ ≤ ρ₀`. -/

variable (hG : PeakGainLE S G)
  (hx : ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt x (S.A *ᵥ x t + f t + S.B *ᵥ (d t + R (S.C *ᵥ x t))) (Ici 0) t)
  (hxl : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt xl (S.A *ᵥ xl t + f t) (Ici 0) t)
  (hx₀ : x 0 = xl 0) (hlin : ∀ t, 0 ≤ t → ‖S.C *ᵥ xl t - v₀‖ ≤ ρ₀)
  (hd : ContinuousOn d (Ici 0)) (hdU : ∀ t, 0 ≤ t → ‖d t‖ ≤ U)
include hG hx hxl hx₀ hlin hd hdU

/-- **The first-exit-time theorem, general form.** Let `x` solve the loop
`ẋ = A x + f(t) + B (d(t) + R(C x))` on `[0, ∞)` and `x_lin` the linear equation
`ẋ_lin = A x_lin + f(t)`, from the same initial state. Assume `S.PeakGainLE G`, a continuous
disturbance with `‖d‖ ≤ U`, a linear trajectory with `‖C x_lin - v₀‖ ≤ ρ₀`, and a remainder
continuous on the enlarged range `‖v - v₀‖ ≤ ρ₀ + δ` with `‖R v‖ ≤ K ≥ 0` there. If
`G (U + K) < δ`, then `‖C x t - C x_lin t‖ < δ` for every `t ≥ 0`. -/
theorem norm_mulVec_sub_lt_of_firstExit
    (hRc : ContinuousOn R (closedBall v₀ (ρ₀ + δ)))
    (hR : ∀ v, ‖v - v₀‖ ≤ ρ₀ + δ → ‖R v‖ ≤ K) (hK : 0 ≤ K) (hδ : G * (U + K) < δ) {t : ℝ}
    (ht : 0 ≤ t) : ‖S.C *ᵥ x t - S.C *ᵥ xl t‖ < δ := by
  have he := isSolutionOn_sub (w := fun t => d t + R (S.C *ᵥ x t)) hx hxl
  have hCx := continuousOn_mulVec (S := S) hx
  have hCxl := continuousOn_mulVec (S := S) hxl
  have hδ0 : 0 < δ := lt_of_le_of_lt
    (mul_nonneg hG.nonneg (add_nonneg ((norm_nonneg _).trans (hdU 0 le_rfl)) hK)) hδ
  refine ContinuousOn.lt_of_firstExit (hCx.sub hCxl).norm (by simpa [hx₀] using hδ0.le)
    (fun T hT hle => ?_) ht
  have hball : MapsTo (fun s => S.C *ᵥ x s) (Icc 0 T) (closedBall v₀ (ρ₀ + δ)) :=
    fun s hs => mem_closedBall_iff_norm.2 (norm_sub_le_of_le (hle s hs) (hlin s hs.1))
  have hw := hG T hT _ (x - xl) _ ((hd.mono Icc_subset_Ici_self).add
      (hRc.comp (hCx.mono Icc_subset_Ici_self) hball))
    (he.mono Icc_subset_Ici_self) (by simp [hx₀]) fun s hs =>
      (norm_add_le _ _).trans (add_le_add (hdU s hs.1)
        (hR _ (mem_closedBall_iff_norm.1 (hball hs))))
  rw [Pi.sub_apply, mulVec_sub] at hw
  exact hw.trans_lt hδ

/-- **The first-exit-time theorem with a quadratic remainder bound.** For the loop and the linear
trajectory of `LTISystem.norm_mulVec_sub_lt_of_firstExit`, let the remainder be continuous on
the range `‖v - v₀‖ ≤ ρ` with `‖R v‖ ≤ (M/2) ‖v - v₀‖²` there. If `δ` satisfies the rational
condition `G (U + (M/2)(ρ₀ + δ)²) < δ` and `ρ₀ + δ ≤ ρ`, then for every `t ≥ 0` the solution
stays within `δ` of the linear trajectory and inside the range:
`‖C x t - C x_lin t‖ < δ` and `‖C x t - v₀‖ < ρ₀ + δ ≤ ρ`. -/
theorem firstExit_quadratic_lt {M : ℝ}
    (hRc : ContinuousOn R (closedBall v₀ ρ)) (hM : 0 ≤ M)
    (hR : ∀ v, ‖v - v₀‖ ≤ ρ → ‖R v‖ ≤ M / 2 * ‖v - v₀‖ ^ 2)
    (hδ : G * (U + M / 2 * (ρ₀ + δ) ^ 2) < δ) (hρ : ρ₀ + δ ≤ ρ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.C *ᵥ x t - S.C *ᵥ xl t‖ < δ ∧ ‖S.C *ᵥ x t - v₀‖ < ρ₀ + δ := by
  have h := norm_mulVec_sub_lt_of_firstExit hG hx hxl hx₀ hlin hd hdU
    (hRc.mono (closedBall_subset_closedBall hρ))
    (fun v hv => (hR v (hv.trans hρ)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hv 2) (div_nonneg hM zero_le_two)))
    (mul_nonneg (div_nonneg hM zero_le_two) (sq_nonneg _)) hδ ht
  have h2 := norm_sub_le_norm_sub_add_norm_sub (S.C *ᵥ x t) (S.C *ᵥ xl t) v₀
  exact ⟨h, by linarith [hlin t ht]⟩

/-- **The first-exit-time theorem, sharp form.** Under the hypotheses of
`LTISystem.firstExit_quadratic_lt`, let `δ₀ < δ₁` with `G (U + (M/2)(ρ₀ + δ₀)²) ≤ δ₀`,
`G (U + (M/2)(ρ₀ + δ₁)²) < δ₁` and `ρ₀ + δ₁ ≤ ρ`. Then `‖C x t - C x_lin t‖ ≤ δ₀` and
`‖C x t - v₀‖ ≤ ρ₀ + δ₀` for every `t ≥ 0`. In particular `δ₀` may be the small root `δ*` of
`δ = G (U + (M/2)(ρ₀ + δ)²)` whenever `ρ₀ + δ* < ρ` and `δ*` is not a double root. -/
theorem firstExit_quadratic {M δ₀ δ₁ : ℝ}
    (hRc : ContinuousOn R (closedBall v₀ ρ)) (hM : 0 ≤ M)
    (hR : ∀ v, ‖v - v₀‖ ≤ ρ → ‖R v‖ ≤ M / 2 * ‖v - v₀‖ ^ 2)
    (h₀ : G * (U + M / 2 * (ρ₀ + δ₀) ^ 2) ≤ δ₀) (h₁ : G * (U + M / 2 * (ρ₀ + δ₁) ^ 2) < δ₁)
    (h01 : δ₀ < δ₁) (hρ : ρ₀ + δ₁ ≤ ρ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.C *ᵥ x t - S.C *ᵥ xl t‖ ≤ δ₀ ∧ ‖S.C *ᵥ x t - v₀‖ ≤ ρ₀ + δ₀ := by
  have hG0 := hG.nonneg
  have h : ‖S.C *ᵥ x t - S.C *ᵥ xl t‖ ≤ δ₀ := (isGLB_Ioc h01).2 fun δ ⟨hδ₀, hδ₁⟩ => le_of_lt <| by
    refine (firstExit_quadratic_lt hG hx hxl hx₀ hlin hd hdU hRc hM hR ?_ (by linarith) ht).1
    -- The function `g δ = G (U + (M/2)(ρ₀ + δ)²) - δ` is convex, nonpositive at `δ₀` and
    -- negative at `δ₁`, so negative on `(δ₀, δ₁]`.
    set g : ℝ → ℝ := fun δ => G * (U + M / 2 * (ρ₀ + δ) ^ 2) - δ
    have hid : (δ₁ - δ₀) * g δ = (δ₁ - δ) * g δ₀ + (δ - δ₀) * g δ₁ -
        G * (M / 2) * ((δ - δ₀) * (δ₁ - δ) * (δ₁ - δ₀)) := by
      simp only [g]
      ring
    have ha : (δ₁ - δ) * g δ₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by simp only [g]; linarith)
    have hb : (δ - δ₀) * g δ₁ < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by simp only [g]; linarith)
    have hc : 0 ≤ G * (M / 2) * ((δ - δ₀) * (δ₁ - δ) * (δ₁ - δ₀)) :=
      mul_nonneg (mul_nonneg hG0 (div_nonneg hM zero_le_two))
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    have hgδ : g δ < 0 :=
      neg_of_mul_neg_right (by rw [hid]; linarith) (sub_nonneg.2 h01.le)
    simp only [g] at hgδ
    linarith
  have h2 := norm_sub_le_norm_sub_add_norm_sub (S.C *ᵥ x t) (S.C *ᵥ xl t) v₀
  exact ⟨h, by linarith [hlin t ht]⟩

/-- **The sector form: small gain.** For the loop and the linear trajectory of
`LTISystem.norm_mulVec_sub_lt_of_firstExit`, let the remainder be continuous on the range
`‖v - v₀‖ ≤ ρ` with `‖R v‖ ≤ k ‖v - v₀‖` there (for a scalar sector `[k₁, k₂]`,
`k = max |k₁| |k₂|` by `abs_le_max_abs_mul_of_sector`). If `G k < 1` and
`ρ₀ + δ* < ρ` for `δ* = G (U + k ρ₀) / (1 - G k)`, then for every `t ≥ 0`
`‖C x t - C x_lin t‖ ≤ δ*` and `‖C x t - v₀‖ ≤ ρ₀ + δ*`. -/
theorem firstExit_sector {k : ℝ}
    (hRc : ContinuousOn R (closedBall v₀ ρ)) (hk : 0 ≤ k)
    (hR : ∀ v, ‖v - v₀‖ ≤ ρ → ‖R v‖ ≤ k * ‖v - v₀‖) (hGk : G * k < 1)
    (hρ : ρ₀ + G * (U + k * ρ₀) / (1 - G * k) < ρ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.C *ᵥ x t - S.C *ᵥ xl t‖ ≤ G * (U + k * ρ₀) / (1 - G * k) ∧
      ‖S.C *ᵥ x t - v₀‖ ≤ ρ₀ + G * (U + k * ρ₀) / (1 - G * k) := by
  set δs := G * (U + k * ρ₀) / (1 - G * k)
  have hGk' : 0 < 1 - G * k := sub_pos.2 hGk
  have hρ₀ : 0 ≤ ρ₀ := (norm_nonneg _).trans (hlin 0 le_rfl)
  have hU : 0 ≤ U := (norm_nonneg _).trans (hdU 0 le_rfl)
  have hδs : δs * (1 - G * k) = G * (U + k * ρ₀) := div_mul_cancel₀ _ hGk'.ne'
  have hδs0 : 0 ≤ δs := div_nonneg (mul_nonneg hG.nonneg (by positivity)) hGk'.le
  have h : ‖S.C *ᵥ x t - S.C *ᵥ xl t‖ ≤ δs :=
    (isGLB_Ioc (b := ρ - ρ₀) (by linarith)).2 fun δ ⟨hδ, hδρ⟩ => le_of_lt <| by
    refine norm_mulVec_sub_lt_of_firstExit (K := k * (ρ₀ + δ)) hG hx hxl hx₀ hlin hd hdU
      (hRc.mono (closedBall_subset_closedBall (by linarith)))
      (fun v hv => (hR v (by linarith)).trans (mul_le_mul_of_nonneg_left hv hk))
      (mul_nonneg hk (by linarith)) ?_ ht
    nlinarith [mul_lt_mul_of_pos_right hδ hGk']
  have h2 := norm_sub_le_norm_sub_add_norm_sub (S.C *ᵥ x t) (S.C *ᵥ xl t) v₀
  exact ⟨h, by linarith [hlin t ht]⟩

end GainBased

/-- **The piecewise-linear form: invariance.** Let the remainder vanish on the range
`‖v - v₀‖ ≤ ρ` (an exactly linear device law there, `M = 0`), and let `x` solve the loop
`ẋ = A x + f(t) + B R(C x)` on `[0, ∞)` from the initial state of the linear trajectory `x_lin`.
If `‖C x_lin t - v₀‖ ≤ ρ₀ < ρ` for every `t ≥ 0`, then `x t = x_lin t` for every `t ≥ 0`, so the
controlling variable never leaves the range. No gain is needed: up to the first exit time the
deviation solves the unforced equation from zero, so it vanishes by uniqueness. -/
theorem firstExit_piecewiseLinear
    (hx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x (S.A *ᵥ x t + f t + S.B *ᵥ R (S.C *ᵥ x t)) (Ici 0) t)
    (hxl : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt xl (S.A *ᵥ xl t + f t) (Ici 0) t)
    (hx₀ : x 0 = xl 0) (hlin : ∀ t, 0 ≤ t → ‖S.C *ᵥ xl t - v₀‖ ≤ ρ₀)
    (hR : ∀ v, ‖v - v₀‖ ≤ ρ → R v = 0) (hρ : ρ₀ < ρ) {t : ℝ} (ht : 0 ≤ t) :
    x t = xl t := by
  classical
  have he := isSolutionOn_sub (w := fun t => R (S.C *ᵥ x t)) hx hxl
  -- While `C x` stays within `ρ - ρ₀` of `C x_lin`, the deviation solves the unforced equation.
  have hstep : ∀ T, 0 ≤ T → (∀ s ∈ Icc 0 T, ‖S.C *ᵥ x s - S.C *ᵥ xl s‖ ≤ ρ - ρ₀) →
      x T = xl T := fun T hT hle => by
    have he0 : S.IsSolutionOn 0 (x - xl) (Icc 0 T) := fun s hs => by
      have h := (he.mono Icc_subset_Ici_self) s hs
      beta_reduce at h
      rw [hR _ (by linarith [norm_sub_le_of_le (hle s hs) (hlin s hs.1)])] at h
      exact h
    have h := he0.eq_Icc continuousOn_const ⟨hT, le_rfl⟩
    simp only [Pi.sub_apply, hx₀, sub_self, mulVec_zero, Pi.zero_apply,
      intervalIntegral.integral_zero, add_zero] at h
    exact sub_eq_zero.1 h
  have hCx := continuousOn_mulVec (S := S) hx
  have hCxl := continuousOn_mulVec (S := S) hxl
  have hlt : ∀ t, 0 ≤ t → ‖S.C *ᵥ x t - S.C *ᵥ xl t‖ < ρ - ρ₀ := fun t ht =>
    ContinuousOn.lt_of_firstExit (hCx.sub hCxl).norm (by simpa [hx₀] using hρ.le)
      (fun T hT hle => by simpa [hstep T hT hle] using hρ) ht
  exact hstep t ht fun s hs => (hlt s hs.1).le

end Cslib.ForMathlib.LTISystem

namespace Cslib.ForMathlib

/-- **A sector bound is a linear remainder bound.** If `r v₀ = 0` and the slope
`r v / (v - v₀)` lies in the sector `[k₁, k₂]` for `v ≠ v₀`, then
`|r v| ≤ max |k₁| |k₂| * |v - v₀|`. -/
theorem abs_le_max_abs_mul_of_sector {r : ℝ → ℝ} {v₀ k₁ k₂ v : ℝ} (h₀ : r v₀ = 0)
    (h : v ≠ v₀ → k₁ ≤ r v / (v - v₀) ∧ r v / (v - v₀) ≤ k₂) :
    |r v| ≤ max |k₁| |k₂| * |v - v₀| := by
  rcases eq_or_ne v v₀ with rfl | hv
  · simp [h₀]
  · have hv' : v - v₀ ≠ 0 := sub_ne_zero.2 hv
    obtain ⟨h₁, h₂⟩ := h hv
    calc |r v| = |r v / (v - v₀)| * |v - v₀| := by
          rw [← abs_mul, div_mul_cancel₀ _ hv']
      _ ≤ max |k₁| |k₂| * |v - v₀| :=
          mul_le_mul_of_nonneg_right (abs_le_max_abs_abs h₁ h₂) (abs_nonneg _)

end Cslib.ForMathlib
