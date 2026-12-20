/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, beside `CslibFrontier/Foundations/Analysis/ODE/StateSpace.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.ImpulseBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Order

/-!
# Step responses and Taylor enclosures of the matrix exponential

## Step responses

The *step response* of an LTI system `ẋ = A x + B u`, `y = C x + D u` to the constant input `v`
is the zero-state output `Cslib.ForMathlib.LTISystem.stepResponse S v t = D v + ∫₀ᵗ h (t - τ) v dτ`,
with the response kernel `h t = C exp (t A) B`. It is the output of every solution that starts at
rest (`Cslib.ForMathlib.LTISystem.IsSolutionOn.output_eq_stepResponse`), by the output formula
`LTISystem.IsSolutionOn.output_eq_Ici`. When `x∞` is an equilibrium for the input, `A x∞ + B v = 0`,
the step response is `C x∞ + D v - C exp (t A) x∞` (`Cslib.ForMathlib.LTISystem.stepResponse_eq`):
its distance from the final value is a free response. It tends to the final value `C x∞ + D v` when
`A` is exponentially stable (`Cslib.ForMathlib.LTISystem.tendsto_stepResponse`).

## Taylor enclosures

For a real `P ⪰ 0` with `Aᵀ P + P A ⪯ 0`, the flow `exp (t A)` does not increase the
seminorm `‖w‖_P = √(wᵀ P w)` for `t ≥ 0`. The Taylor remainder of `exp (s A) c` of order `K` is
then bounded by the first omitted term
(`Cslib.ForMathlib.Matrix.dotProduct_mulVec_exp_smul_sub_sum_le`):
`‖exp (s A) c - ∑_{j < K} (s ^ j / j!) A ^ j c‖_P ≤ ‖(s ^ K / K!) A ^ K c‖_P` for `s ≥ 0`. The
proof is by induction on `K`: the derivative of the remainder of order `K + 1` for `c` is the
remainder of order `K` for `A c`, and a fencing argument (the mean value inequality with a
variable bound) integrates the bound. No norm of `A` and no estimate of the exponential series
is used.

## Main results

* `Cslib.ForMathlib.Matrix.PosSemidef.exists_dotProduct_mulVec_eq_norm_sq`: `wᵀ P w = ‖F w‖₂²` for
  some `F`.
* `Cslib.ForMathlib.Matrix.dotProduct_mulVec_exp_smul_le`: the flow does not increase `wᵀ P w`.
* `Cslib.ForMathlib.Matrix.dotProduct_mulVec_exp_smul_sub_sum_le`: the Taylor remainder bound.
* `Cslib.ForMathlib.LTISystem.IsSolutionOn.output_eq_stepResponse`,
  `Cslib.ForMathlib.LTISystem.stepResponse_smul`, `Cslib.ForMathlib.LTISystem.stepResponse_eq`,
  `Cslib.ForMathlib.LTISystem.tendsto_stepResponse`.
* `Cslib.ForMathlib.LTISystem.IsSolutionOn.eq_add_exp_smul_mulVec`: a solution for a constant input
  is its equilibrium plus a free response.
-/

public section

open Set Matrix NormedSpace Filter Topology LTISystem

namespace Cslib.ForMathlib.Matrix

variable {n : Type*} [Fintype n]

/-- **A square root of a positive semidefinite quadratic form.** For a real `P ⪰ 0` there is a
matrix `F` with `wᵀ P w = ‖F w‖₂²` for every `w`, so `w ↦ √(wᵀ P w)` is a seminorm. -/
theorem PosSemidef.exists_dotProduct_mulVec_eq_norm_sq {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    ∃ F : Matrix n n ℝ, ∀ w, w ⬝ᵥ P *ᵥ w = ‖WithLp.toLp 2 (F *ᵥ w)‖ ^ 2 := by
  classical
  open scoped MatrixOrder in
  obtain ⟨X, hX, -, rfl⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hP.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hP.nonneg)
  have hXt : Xᵀ = X := by
    have := hX.star_eq
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨X, fun w => ?_⟩
  rw [EuclideanSpace.norm_sq_eq, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hXt]
  simp [dotProduct, sq]

variable [DecidableEq n] {A P : Matrix n n ℝ}

/-- **The flow does not increase a Lyapunov energy.** If `Aᵀ P + P A ⪯ 0`, then
`(exp (t A) w)ᵀ P (exp (t A) w) ≤ wᵀ P w` for every `w` and `t ≥ 0`. -/
theorem dotProduct_mulVec_exp_smul_le (hd : (-(Aᵀ * P + P * A)).PosSemidef) (w : n → ℝ) {t : ℝ}
    (ht : 0 ≤ t) : exp (t • A) *ᵥ w ⬝ᵥ P *ᵥ (exp (t • A) *ᵥ w) ≤ w ⬝ᵥ P *ᵥ w := by
  have h := dotProduct_mulVec_le_exp_mul (P := P) (hasDerivWithinAt_exp_smul_mulVec A w)
    (K := 0)
    (fun y => by
      have := hd.dotProduct_mulVec_nonneg y
      simp only [star_trivial, neg_mulVec, dotProduct_neg] at this
      rw [zero_mul]
      linarith) ht
  simpa using h

/-- The Taylor remainder `exp (s A) c - ∑_{j < K} (s ^ j / j!) A ^ j c`. -/
private noncomputable abbrev rem (A : Matrix n n ℝ) (K : ℕ) (c : n → ℝ) (s : ℝ) : n → ℝ :=
  exp (s • A) *ᵥ c - ∑ j ∈ Finset.range K, (s ^ j / j.factorial) • (A ^ j *ᵥ c)

/-- The derivative of the remainder of order `K + 1` for `c` is the remainder of order `K` for
`A c`. -/
private theorem hasDerivWithinAt_rem (A : Matrix n n ℝ) (K : ℕ) (c : n → ℝ) {σ : ℝ}
    (hσ : 0 ≤ σ) : HasDerivWithinAt (rem A (K + 1) c) (rem A K (A *ᵥ c) σ) (Ici 0) σ := by
  have he := hasDerivWithinAt_exp_smul_mulVec A c σ hσ
  have hcomm : A * exp (σ • A) = exp (σ • A) * A :=
    ((Commute.refl A).smul_right σ).exp_right.eq
  rw [mulVec_mulVec, hcomm, ← mulVec_mulVec] at he
  have hs : HasDerivAt
      (fun τ : ℝ => ∑ j ∈ Finset.range (K + 1), (τ ^ j / j.factorial) • (A ^ j *ᵥ c))
      (∑ j ∈ Finset.range K, (σ ^ j / j.factorial) • (A ^ j *ᵥ (A *ᵥ c))) σ := by
    have h := HasDerivAt.fun_sum (u := Finset.range (K + 1)) (x := σ)
      (fun j _ => ((hasDerivAt_pow j σ).div_const (j.factorial : ℝ)).smul_const (A ^ j *ᵥ c))
    convert h using 1
    rw [Finset.sum_range_succ']
    simp only [CharP.cast_eq_zero, zero_mul, zero_div, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_mulVec, ← pow_succ, Nat.factorial_succ, Nat.add_sub_cancel]
    congr 1
    push_cast
    field_simp
  exact he.sub hs.hasDerivWithinAt

/-- The remainder bound in norm form, for a factor `F` of `P`. -/
private theorem norm_rem_le {F : Matrix n n ℝ} (hF : ∀ w, w ⬝ᵥ P *ᵥ w =
    ‖WithLp.toLp 2 (F *ᵥ w)‖ ^ 2) (hd : (-(Aᵀ * P + P * A)).PosSemidef) (K : ℕ) :
    ∀ (c : n → ℝ) {s : ℝ}, 0 ≤ s → ‖WithLp.toLp 2 (F *ᵥ rem A K c s)‖ ≤
      s ^ K / K.factorial * ‖WithLp.toLp 2 (F *ᵥ (A ^ K *ᵥ c))‖ := by
  induction K with
  | zero =>
    intro c s hs
    have h := dotProduct_mulVec_exp_smul_le hd c hs
    rw [hF, hF] at h
    simpa [rem] using pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 h
  | succ K ih =>
    intro c s hs
    -- the linear map `w ↦ F w` into Euclidean space
    set L : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n :=
      (EuclideanSpace.equiv n ℝ).symm.toContinuousLinearMap.comp
        (Matrix.toLin' F).toContinuousLinearMap with hL
    have hLapp : ∀ w, L w = WithLp.toLp 2 (F *ᵥ w) := fun w => rfl
    have hder : ∀ σ, 0 ≤ σ → HasDerivWithinAt (fun τ => L (rem A (K + 1) c τ))
        (L (rem A K (A *ᵥ c) σ)) (Ici 0) σ := fun σ hσ =>
      L.hasFDerivAt.comp_hasDerivWithinAt σ (hasDerivWithinAt_rem A K c hσ)
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := s)
      (f := fun τ => L (rem A (K + 1) c τ)) (f' := fun σ => L (rem A K (A *ᵥ c) σ))
      (B := fun τ => τ ^ (K + 1) / (K + 1).factorial * ‖L (A ^ (K + 1) *ᵥ c)‖)
      (B' := fun τ => τ ^ K / K.factorial * ‖L (A ^ (K + 1) *ᵥ c)‖)
      (fun τ hτ => ((hder τ hτ.1).continuousWithinAt).mono Icc_subset_Ici_self)
      (fun σ hσ => (hder σ hσ.1).mono (Ici_subset_Ici.2 hσ.1))
      (by simp [rem, Finset.sum_range_succ'])
      (fun τ => by
        have h := ((hasDerivAt_pow (K + 1) τ).div_const ((K + 1).factorial : ℝ)).mul_const
          ‖L (A ^ (K + 1) *ᵥ c)‖
        convert h using 1
        rw [Nat.factorial_succ, Nat.add_sub_cancel]
        push_cast
        field_simp)
      (fun σ hσ => by
        have := ih (A *ᵥ c) hσ.1
        rwa [show A ^ K *ᵥ (A *ᵥ c) = A ^ (K + 1) *ᵥ c by rw [mulVec_mulVec, ← pow_succ]]
          at this)
      ⟨hs, le_rfl⟩
    simpa only [hLapp] using key

/-- **Taylor enclosure of the matrix exponential.** If `P ⪰ 0` and `Aᵀ P + P A ⪯ 0`, the Taylor
remainder of order `K` of `exp (s A) c` is bounded in the energy `wᵀ P w` by the first omitted
term `q = (s ^ K / K!) A ^ K c`: for `s ≥ 0` and
`r = exp (s A) c - ∑_{j < K} (s ^ j / j!) A ^ j c`, `rᵀ P r ≤ qᵀ P q`. -/
theorem dotProduct_mulVec_exp_smul_sub_sum_le (hP : P.PosSemidef)
    (hd : (-(Aᵀ * P + P * A)).PosSemidef) (c : n → ℝ) (K : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (exp (s • A) *ᵥ c - ∑ j ∈ Finset.range K, (s ^ j / j.factorial) • (A ^ j *ᵥ c)) ⬝ᵥ
        P *ᵥ (exp (s • A) *ᵥ c - ∑ j ∈ Finset.range K, (s ^ j / j.factorial) • (A ^ j *ᵥ c)) ≤
      ((s ^ K / K.factorial) • (A ^ K *ᵥ c)) ⬝ᵥ P *ᵥ ((s ^ K / K.factorial) • (A ^ K *ᵥ c)) := by
  obtain ⟨F, hF⟩ := PosSemidef.exists_dotProduct_mulVec_eq_norm_sq hP
  rw [hF, hF, mulVec_smul, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_rem_le hF hd K c hs) 2

end Cslib.ForMathlib.Matrix

namespace Cslib.ForMathlib.LTISystem

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
  (S : LTISystem n m p)

/-- The **step response** of `S` to the constant input `v`: the zero-state output
`D v + ∫₀ᵗ h (t - τ) v dτ` of the input that equals `v` from time `0` on, with the response
kernel `h t = C exp (t A) B`. It is the output of every solution that starts at rest
(`Cslib.ForMathlib.LTISystem.IsSolutionOn.output_eq_stepResponse`). -/
noncomputable def stepResponse (v : m → ℝ) (t : ℝ) : p → ℝ :=
  S.D *ᵥ v + ∫ τ in 0..t, S.responseKernel (t - τ) *ᵥ v

/-- The defining equation of the step response. -/
theorem stepResponse_def (v : m → ℝ) (t : ℝ) :
    stepResponse S v t = S.D *ᵥ v + ∫ τ in 0..t, S.responseKernel (t - τ) *ᵥ v := by
  rfl

variable {S}

/-- **The step response is linear in the input**: the response to `a v` is `a` times the response
to `v`. -/
theorem stepResponse_smul (a : ℝ) (v : m → ℝ) (t : ℝ) :
    stepResponse S (a • v) t = a • stepResponse S v t := by
  simp only [stepResponse_def, mulVec_smul, intervalIntegral.integral_smul, smul_add]

/-- **The step response is the output of the system started at rest.** Every solution on
`[0, ∞)` of `ẋ = A x + B v` with `x 0 = 0` has output `C x t + D v = stepResponse S v t` for
`t ≥ 0`. -/
theorem IsSolutionOn.output_eq_stepResponse {v : m → ℝ} {x : ℝ → n → ℝ}
    (hx : S.IsSolutionOn (fun _ => v) x (Ici 0)) (hx₀ : x 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    S.C *ᵥ x t + S.D *ᵥ v = stepResponse S v t := by
  rw [hx.output_eq_Ici continuousOn_const ht, hx₀, mulVec_zero, mulVec_zero, zero_add,
    stepResponse]

omit [Fintype p] in
/-- **Solutions for a constant input, from any initial state.** If `A x∞ + B v = 0`, every
solution on `[0, ∞)` of `ẋ = A x + B v` is `x t = x∞ + exp (t A) (x 0 - x∞)` for `t ≥ 0`: its
distance from the equilibrium is a free response. -/
theorem IsSolutionOn.eq_add_exp_smul_mulVec {v : m → ℝ} {xinf : n → ℝ}
    (h : S.A *ᵥ xinf + S.B *ᵥ v = 0) {x : ℝ → n → ℝ} (hx : S.IsSolutionOn (fun _ => v) x (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : x t = xinf + exp (t • S.A) *ᵥ (x 0 - xinf) := by
  have hz : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s => x s - xinf) (S.A *ᵥ (x τ - xinf)) (Ici 0) τ := by
    intro τ hτ
    have := (hx τ hτ).sub_const xinf
    convert this using 1
    change _ = S.A *ᵥ x τ + S.B *ᵥ v
    rw [mulVec_sub, eq_neg_of_add_eq_zero_right h, sub_eq_add_neg]
  rw [← eq_exp_smul_mulVec_of_hasDerivWithinAt hz ht]
  abel

/-- **The step response from an equilibrium.** If `A x∞ + B v = 0`, the step response is
`C x∞ + D v - C exp (t A) x∞` for `t ≥ 0`: its distance from `C x∞ + D v` is the free response
from the initial state `-x∞`. -/
theorem stepResponse_eq {v : m → ℝ} {xinf : n → ℝ} (h : S.A *ᵥ xinf + S.B *ᵥ v = 0) {t : ℝ}
    (ht : 0 ≤ t) :
    stepResponse S v t = S.C *ᵥ xinf + S.D *ᵥ v - S.C *ᵥ (exp (t • S.A) *ᵥ xinf) := by
  set x : ℝ → n → ℝ :=
    fun t => exp (t • S.A) *ᵥ 0 + ∫ s in 0..t, exp ((t - s) • S.A) *ᵥ (S.B *ᵥ v) with hxdef
  have hx : S.IsSolutionOn (fun _ => v) x (Ici 0) := S.isSolutionOn_Ici 0 continuousOn_const
  have hx₀ : x 0 = 0 := by simp [hxdef]
  have e := IsSolutionOn.eq_add_exp_smul_mulVec h hx ht
  rw [hx₀, zero_sub, mulVec_neg] at e
  rw [← IsSolutionOn.output_eq_stepResponse hx hx₀ ht, e, mulVec_add, mulVec_neg]
  abel

/-- **The final value of the step response.** If `ẋ = A x` is exponentially stable and
`A x∞ + B v = 0`, the step response tends to `C x∞ + D v`. -/
theorem tendsto_stepResponse
    (hA : (toEuclideanCLM (𝕜 := ℝ) S.A).IsExponentiallyStable) {v : m → ℝ} {xinf : n → ℝ}
    (h : S.A *ᵥ xinf + S.B *ᵥ v = 0) :
    Tendsto (stepResponse S v) atTop (𝓝 (S.C *ᵥ xinf + S.D *ᵥ v)) := by
  have hlim : Tendsto (fun t : ℝ => S.C *ᵥ xinf + S.D *ᵥ v - S.C *ᵥ (exp (t • S.A) *ᵥ xinf)) atTop
      (𝓝 (S.C *ᵥ xinf + S.D *ᵥ v)) := by
    have h0 := (Continuous.matrix_mulVec (continuous_const (y := S.C))
      (continuous_id (X := n → ℝ))).tendsto 0 |>.comp
      (tendsto_exp_smul_mulVec hA xinf)
    simpa using tendsto_const_nhds.sub h0
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (stepResponse_eq h ht).symm

end Cslib.ForMathlib.LTISystem
