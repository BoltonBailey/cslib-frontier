/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/ODE/PositiveReal.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Dissipation
public import CslibFrontier.Foundations.Analysis.ODE.Feedback
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Passivity and the positive-real lemma (soundness)

A square `LTISystem` `ẋ = A x + B u`, `y = C x + D u` (as many outputs as inputs) is **passive**
(`Cslib.ForMathlib.LTISystem.IsPassive`) if every solution on `[0, T]` from the zero initial state,
driven by an input continuous on `[0, T]`, satisfies `∫₀ᵀ ⟪u, y⟫ ≥ 0`: the system absorbs net
energy over every horizon. For a real `n × n` matrix `P`, the **positive-real matrix**
(`Cslib.ForMathlib.LTISystem.positiveRealMatrix`) is the block matrix

  `M = [[Aᵀ P + P A, P B - Cᵀ], [Bᵀ P - C, -(D + Dᵀ)]]`

indexed by `n ⊕ m`. It is symmetric when `P = Pᵀ`, as in the positive-real lemma; for a
nonsymmetric `P` the off-diagonal blocks need not be transposes of each other, and the definition
does not impose symmetry. Its quadratic form at `(x, u)` is `ẋᵀ P x + xᵀ P ẋ - 2 ⟪u, y⟫`
(`Cslib.ForMathlib.LTISystem.dotProduct_positiveRealMatrix_mulVec`), so `M ⪯ 0` is the dissipation
inequality `d/dt (xᵀ P x) ≤ 2 ⟪u, y⟫`
(`Cslib.ForMathlib.LTISystem.storage_rate_le_of_positiveReal`).

## Time domain

With `P ⪰ 0`, integrating from `x(0) = 0` gives `∫₀ᵀ ⟪u, y⟫ ≥ 0`: the system is passive
(`Cslib.ForMathlib.LTISystem.isPassive_of_positiveReal`). No stability hypothesis is needed.

## Frequency domain

At `s = i ω` with `i ω I - A` invertible, adding the dissipation inequality at the real and
imaginary parts of the phasor state cancels the storage terms (as for the bounded-real lemma), and
leaves `Re (v* H(i ω) v) ≥ 0` for every complex phasor `v`
(`Cslib.ForMathlib.LTISystem.re_star_dotProduct_transferFunction_mulVec_nonneg`). Equivalently, the
Hermitian part `H(i ω) + H(i ω)ᴴ` is positive semidefinite
(`Cslib.ForMathlib.LTISystem.posSemidef_transferFunction_add_conjTranspose_of_isUnit`); for a
Hurwitz `A` this holds at every real `ω`
(`Cslib.ForMathlib.LTISystem.posSemidef_transferFunction_add_conjTranspose`). Neither `P ⪰ 0` nor
the symmetry of `P` is needed here.

**Scope: the imaginary axis.** These statements are on the boundary `s = i ω`, `ω` real, of the
right half-plane. [BoydElGhaouiFeronBalakrishnan1994], §2.7.2, p. 25, defines positive realness
by `H(s) + H(s)* ≥ 0` for all `Re s > 0`. For a Hurwitz `A` the two agree: `H` is holomorphic and
bounded on a neighbourhood of the closed half-plane `Re s ≥ 0`, so the infimum of
`Re (v* H(s) v)` over `Re s ≥ 0` equals its infimum over the imaginary axis (for instance by
Phragmén–Lindelöf applied to `exp (-v* H(s) v)`; the infimum need not be attained, as for
`H(s) = 1 / (s + 1)`). That step is not formalized; the open half-plane form is not proved.

## Violation in the time domain

Conversely, if `A` is Hurwitz and a port phasor has `Re (v* H(i ω) v) < 0` (with `ω ≠ 0` or `v`
real), the sinusoid `u(t) = Re (v e^{i ω t})` (`Cslib.ForMathlib.LTISystem.sinusoid`) from rest has
`∫₀ᵀ ⟪u, y⟫ < 0` for every long enough `T`
(`Cslib.ForMathlib.LTISystem.exists_integral_lt_zero_of_re_lt_zero`). The response is the steady
state `Re (z e^{i ω t})`, `z = (i ω I - A)⁻¹ B v`, plus the free response `e^{t A} (-Re z)`
(`Cslib.ForMathlib.LTISystem.IsSolutionOn.eq_steady_add_exp_smul_mulVec`). The steady-state power
averages to `Re (v* H(i ω) v) / 2 < 0` (to `Re (v* H(0) v)` for `ω = 0`), and the free response
decays exponentially, so its cross power with the bounded input integrates to a bounded amount.
Hence the system is not passive (`Cslib.ForMathlib.LTISystem.not_isPassive_of_re_lt_zero`). That
needs no condition on `v`: at `ω = 0` the phasor power is the sum of the powers of the real
phasors `Re v` and `Im v`, and one of them is negative.

## Interconnection

Passivity is preserved by placing systems side by side
(`Cslib.ForMathlib.LTISystem.IsPassive.blockDiag`) and by static output feedback `u = J y + r`
through a skew `J` (`yᵀ J y = 0` for all `y`), which exchanges no energy
(`Cslib.ForMathlib.LTISystem.IsPassive.closeLoop`). Hence the negative-feedback loop
`u₁ = r₁ - y₂`, `u₂ = r₂ + y₁` of two passive systems, with input `(r₁, r₂)` and output
`(y₁, y₂)`, is passive (`Cslib.ForMathlib.LTISystem.IsPassive.feedback`): along the loop
`⟪r₁, y₁⟫ + ⟪r₂, y₂⟫ = ⟪u₁, y₁⟫ + ⟪u₂, y₂⟫`. The parallel connection is not treated here.

## The converse (not formalized)

The positive-real lemma is an equivalence. In the form of [BoydElGhaouiFeronBalakrishnan1994],
§2.7.2, LMI (2.35), pp. 25–26 (with `A` stable and `(A, B, C)` minimal), `P ≻ 0` with `M ⪯ 0` is
feasible iff the system is passive, iff `H` is positive-real (`H(s) + H(s)* ⪰ 0` for `Re s > 0`).
Only the soundness direction is proved here, for the possibly singular `P ⪰ 0`, without
minimality, and on the imaginary axis (see above), so a failed search for `P` refutes nothing; a
refutation is a frequency and a phasor with `Re (v* H(i ω) v) < 0`. The converse (for `A`
stable and `(A, B, C)` minimal, positive realness gives a real symmetric `P ≻ 0` satisfying the
LMI) is known but not formalized. Without minimality it fails: `A = -1`, `B = 0`, `C = 1`, `D = 0`
has `H ≡ 0`, which is positive real, yet `-M = [[2 P, 1], [1, 0]]` has determinant `-1` for every
real `P`.

## References

* [BoydElGhaouiFeronBalakrishnan1994], §2.7.2 "The positive-real lemma", LMI (2.35) and the
  definition of passivity that follows it, pp. 25–26; §6.3.3 "Dissipativity", (6.56) and (6.57),
  p. 93: integrating `dV/dt - 2 wᵀ z ≤ 0` from `x(0) = 0` and using `V(x(T)) ≥ 0` gives
  passivity, which is `Cslib.ForMathlib.LTISystem.isPassive_of_positiveReal` (there with `P ≻ 0`).

## Main definitions

* `Cslib.ForMathlib.LTISystem.positiveRealMatrix`, `Cslib.ForMathlib.LTISystem.IsPassive`,
  `Cslib.ForMathlib.LTISystem.sinusoid`

## Main results

* `Cslib.ForMathlib.LTISystem.dotProduct_positiveRealMatrix_mulVec`,
  `Cslib.ForMathlib.LTISystem.storage_rate_le_of_positiveReal`
* `Cslib.ForMathlib.LTISystem.isPassive_of_positiveReal`: the positive-real lemma, soundness, time
  domain.
* `Cslib.ForMathlib.LTISystem.re_star_dotProduct_transferFunction_mulVec_nonneg`,
  `Cslib.ForMathlib.LTISystem.posSemidef_transferFunction_add_conjTranspose_of_isUnit`,
  `Cslib.ForMathlib.LTISystem.posSemidef_transferFunction_add_conjTranspose`: soundness, frequency
  domain, on the imaginary axis.
* `Cslib.ForMathlib.Matrix.posSemidef_add_conjTranspose_iff`: `M + Mᴴ ⪰ 0` iff `Re (v* M v) ≥ 0`
  for all `v`.
* `Cslib.ForMathlib.LTISystem.IsSolutionOn.eq_steady_add_exp_smul_mulVec`: the sinusoidal steady
  state.
* `Cslib.ForMathlib.LTISystem.exists_integral_lt_zero_of_re_lt_zero`,
  `Cslib.ForMathlib.LTISystem.not_isPassive_of_re_lt_zero`
* `Cslib.ForMathlib.LTISystem.IsPassive.blockDiag`,
  `Cslib.ForMathlib.LTISystem.IsPassive.closeLoop`,
  `Cslib.ForMathlib.LTISystem.IsPassive.feedback`
-/

public section

open Set Matrix Complex MeasureTheory
open Cslib.ForMathlib.Matrix (IsHurwitz)
open Cslib.ForMathlib.ContinuousOn (matrix_mulVec)
open scoped ComplexOrder

namespace Cslib.ForMathlib.Matrix

/-- **The Hermitian part of a complex matrix.** `M + Mᴴ` is positive semidefinite iff
`Re (v* M v) ≥ 0` for every complex vector `v`. -/
theorem posSemidef_add_conjTranspose_iff {m : Type*} [Fintype m] (M : Matrix m m ℂ) :
    (M + Mᴴ).PosSemidef ↔ ∀ v : m → ℂ, 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re := by
  have hc : ∀ v : m → ℂ, star v ⬝ᵥ (Mᴴ *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ v)) := fun v => by
    rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  have hH : (M + Mᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  simp only [posSemidef_iff_dotProduct_mulVec, hH, true_and, add_mulVec, dotProduct_add, hc,
    Complex.nonneg_iff, add_re, add_im, star_def, conj_re, conj_im, add_neg_cancel, and_true]
  refine forall_congr' fun v => ?_
  constructor <;> intro h <;> linarith

end Cslib.ForMathlib.Matrix

namespace Cslib.ForMathlib.LTISystem

variable {n m : Type*} [Fintype n] [Fintype m] (S : LTISystem n m m)

/-- The **positive-real matrix** `[[Aᵀ P + P A, P B - Cᵀ], [Bᵀ P - C, -(D + Dᵀ)]]` of a square
system `S` for a storage matrix `P`. -/
@[expose] def positiveRealMatrix (P : Matrix n n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (S.Aᵀ * P + P * S.A) (P * S.B - S.Cᵀ) (S.Bᵀ * P - S.C) (-(S.D + S.Dᵀ))

/-- **The quadratic form of the positive-real matrix.** At `(x, u)`, with `ẋ = A x + B u` and
`y = C x + D u`, it is `ẋᵀ P x + xᵀ P ẋ - 2 ⟪u, y⟫`. -/
theorem dotProduct_positiveRealMatrix_mulVec (P : Matrix n n ℝ) (x : n → ℝ) (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ (positiveRealMatrix S P *ᵥ Sum.elim x u) =
      (S.A *ᵥ x + S.B *ᵥ u) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (S.A *ᵥ x + S.B *ᵥ u)) -
        2 * (u ⬝ᵥ (S.C *ᵥ x + S.D *ᵥ u)) := by
  rw [positiveRealMatrix, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, add_mulVec, sub_mulVec, neg_mulVec,
    mulVec_add, ← mulVec_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub,
    dotProduct_neg, Matrix.dotProduct_transpose_mulVec]
  rw [dotProduct_comm (S.A *ᵥ x), dotProduct_comm (S.B *ᵥ u)]
  ring

variable {S} {P : Matrix n n ℝ}

/-- **The passivity dissipation inequality.** If the positive-real matrix is negative
semidefinite, then for all `x` and `u`, with `ẋ = A x + B u` and `y = C x + D u`,
`ẋᵀ P x + xᵀ P ẋ ≤ 2 ⟪u, y⟫`: the storage `xᵀ P x` grows at most at the supplied power. -/
theorem storage_rate_le_of_positiveReal (hM : (-positiveRealMatrix S P).PosSemidef) (x : n → ℝ)
    (u : m → ℝ) :
    (S.A *ᵥ x + S.B *ᵥ u) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (S.A *ᵥ x + S.B *ᵥ u)) ≤
      2 * (u ⬝ᵥ (S.C *ᵥ x + S.D *ᵥ u)) := by
  have h := hM.dotProduct_mulVec_nonneg (Sum.elim x u)
  rw [star_trivial, neg_mulVec, dotProduct_neg, dotProduct_positiveRealMatrix_mulVec S] at h
  linarith

/-! ### Time domain -/

variable (S) in
/-- A square system is **passive** if every solution on `[0, T]`, `T ≥ 0`, from the zero initial
state, driven by an input `u` continuous on `[0, T]`, satisfies `∫₀ᵀ ⟪u, y⟫ ≥ 0` for its output
`y = C x + D u`. -/
@[expose] def IsPassive : Prop :=
  ∀ ⦃u : ℝ → m → ℝ⦄ ⦃x : ℝ → n → ℝ⦄ ⦃T : ℝ⦄, 0 ≤ T → S.IsSolutionOn u x (Icc 0 T) →
    ContinuousOn u (Icc 0 T) → x 0 = 0 → 0 ≤ ∫ t in 0..T, u t ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t)

/-- **The positive-real lemma, soundness direction, time domain.** If `P ⪰ 0` and the
positive-real matrix is negative semidefinite, the system is passive: `∫₀ᵀ ⟪u, y⟫ ≥ 0` for every
solution from the zero initial state driven by a continuous input. No stability hypothesis is
needed. -/
theorem isPassive_of_positiveReal (hP : P.PosSemidef) (hM : (-positiveRealMatrix S P).PosSemidef) :
    IsPassive S := by
  intro u x T hT hx hu hx₀
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have h := integral_nonneg_of_storage_rate_le hP hT hx hu hx₀
    ((ContinuousOn.dotProduct hu ((matrix_mulVec continuousOn_const hxc).add
      (matrix_mulVec continuousOn_const hu))).const_smul (2 : ℝ))
    fun t _ => storage_rate_le_of_positiveReal hM (x t) (u t)
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, intervalIntegral.integral_const_mul] at h
  linarith

/-! ### Frequency domain -/

omit [Fintype n] in
/-- The real part of `star v ⬝ᵥ w` from the real and imaginary parts of `v` and `w`. -/
private theorem re_star_dotProduct (v w : m → ℂ) :
    (star v ⬝ᵥ w).re = (fun j => (v j).re) ⬝ᵥ (fun j => (w j).re) +
      (fun j => (v j).im) ⬝ᵥ (fun j => (w j).im) := by
  sum_ring [dotProduct, Complex.re_sum, Pi.star_apply, mul_re, star_def, conj_re, conj_im]

variable [DecidableEq n]

/-- **Positive realness at one frequency.** If the positive-real matrix is negative semidefinite
and `i ω I - A` is invertible, then `Re (v* H(i ω) v) ≥ 0` for every complex port phasor `v`.
Neither `P ⪰ 0` nor stability is needed. -/
theorem re_star_dotProduct_transferFunction_mulVec_nonneg
    (hM : (-positiveRealMatrix S P).PosSemidef) {ω : ℝ}
    (hω : IsUnit (((ω : ℂ) * I) • (1 : Matrix n n ℂ) - S.A.map (algebraMap ℝ ℂ))) (v : m → ℂ) :
    0 ≤ (star v ⬝ᵥ (S.transferFunction (ω * I) *ᵥ v)).re := by
  obtain ⟨a, b, h₁, h₂, hre, him⟩ := exists_re_im_of_isUnit hω v
  have e₁ := storage_rate_le_of_positiveReal hM a (fun j => (v j).re)
  have e₂ := storage_rate_le_of_positiveReal hM b (fun j => (v j).im)
  have h₀ := storage_rate_add_storage_rate (P := P) h₁ h₂
  rw [re_star_dotProduct, hre, him]
  linarith

omit [Fintype m] in
/-- **Positive realness at one frequency, matrix form.** If the positive-real matrix is negative
semidefinite and `i ω I - A` is invertible, then the Hermitian part `H(i ω) + H(i ω)ᴴ` is positive
semidefinite. -/
theorem posSemidef_transferFunction_add_conjTranspose_of_isUnit [Finite m]
    (hM : (-positiveRealMatrix S P).PosSemidef) {ω : ℝ}
    (hω : IsUnit (((ω : ℂ) * I) • (1 : Matrix n n ℂ) - S.A.map (algebraMap ℝ ℂ))) :
    (S.transferFunction (ω * I) + (S.transferFunction (ω * I))ᴴ).PosSemidef := by
  have := Fintype.ofFinite m
  exact (Cslib.ForMathlib.Matrix.posSemidef_add_conjTranspose_iff _).2
    (re_star_dotProduct_transferFunction_mulVec_nonneg hM hω)

omit [Fintype m] in
/-- **The positive-real lemma, soundness direction, on the imaginary axis.** If `A` is Hurwitz and
the positive-real matrix is negative semidefinite, then `H(i ω) + H(i ω)ᴴ ⪰ 0` for every real
`ω`. The condition for `Re s > 0` used to define positive realness in
[BoydElGhaouiFeronBalakrishnan1994], §2.7.2, is not treated here. The hypothesis `P ⪰ 0` is not
needed for this conclusion. -/
theorem posSemidef_transferFunction_add_conjTranspose [Finite m] (hA : IsHurwitz S.A)
    (hM : (-positiveRealMatrix S P).PosSemidef) (ω : ℝ) :
    (S.transferFunction (ω * I) + (S.transferFunction (ω * I))ᴴ).PosSemidef :=
  posSemidef_transferFunction_add_conjTranspose_of_isUnit hM
    (isUnit_smul_one_sub_map_of_isHurwitz hA (by simp))

/-! ### Violation in the time domain -/

omit [Fintype n] [Fintype m] in
/-- The real sinusoidal input `Re (v e^{i ω t}) = c cos (ω t) - d sin (ω t)` built from a complex
port phasor `v = c + i d`. -/
@[expose] noncomputable def sinusoid (v : m → ℂ) (ω t : ℝ) : m → ℝ :=
  fun j => (v j).re * Real.cos (ω * t) - (v j).im * Real.sin (ω * t)

omit [Fintype n] [Fintype m] in
private theorem sinusoid_eq (v : m → ℂ) (ω t : ℝ) :
    sinusoid v ω t = Real.cos (ω * t) • (fun j => (v j).re) - Real.sin (ω * t) • fun j => (v j).im
    := by
  ext j; simp [sinusoid, mul_comm]

omit [Fintype n] [Fintype m] in
private theorem continuous_sinusoid (v : m → ℂ) (ω : ℝ) : Continuous (sinusoid v ω) :=
  continuous_pi fun j => by unfold sinusoid; fun_prop

omit [Fintype n] in
/-- `Re (v e^{i θ}) ⬝ Re (w e^{i θ}) = Re (v* w) / 2 + Re (vᵀ w e^{2 i θ}) / 2`, `θ = ω t`. -/
private theorem sinusoid_dotProduct_sinusoid (v w : m → ℂ) (ω t : ℝ) :
    sinusoid v ω t ⬝ᵥ sinusoid w ω t = (star v ⬝ᵥ w).re / 2 +
      (v ⬝ᵥ w).re / 2 * Real.cos (2 * ω * t) - (v ⬝ᵥ w).im / 2 * Real.sin (2 * ω * t) := by
  simp only [dotProduct, sinusoid, Complex.re_sum, Complex.im_sum, Finset.sum_div,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, star_def, mul_re, mul_im, conj_re, conj_im]
  rw [mul_assoc, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination ((v j).im * (w j).im) * Real.sin_sq_add_cos_sq (ω * t)

/-- The steady-state power `ρ / 2 + α cos (2 ω t) - β sin (2 ω t)`, `ω ≠ 0`, integrates over
`[0, T]` to at most `ρ T / 2 + (|α| + 2 |β|) / |2 ω|`. -/
private theorem integral_steady_le {ω : ℝ} (hω : ω ≠ 0) (ρ α β T : ℝ) :
    ∫ t in 0..T, (ρ / 2 + α * Real.cos (2 * ω * t) - β * Real.sin (2 * ω * t)) ≤
      ρ / 2 * T + (|α| + 2 * |β|) / |2 * ω| := by
  have hk : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hk,
    intervalIntegral.integral_comp_mul_left (fun t => Real.sin t) hk, integral_cos, integral_sin]
  have hb : |α * Real.sin (2 * ω * T) - β * (1 - Real.cos (2 * ω * T))| ≤ |α| + 2 * |β| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := Real.abs_sin_le_one (2 * ω * T)
    have h2 : |1 - Real.cos (2 * ω * T)| ≤ 2 := abs_le.2 ⟨by
      linarith [Real.cos_le_one (2 * ω * T)], by linarith [Real.neg_one_le_cos (2 * ω * T)]⟩
    nlinarith [abs_nonneg α, abs_nonneg β]
  have := (le_abs_self _).trans ((abs_div _ (2 * ω)).trans_le (div_le_div_of_nonneg_right hb
    (abs_nonneg _)))
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_zero, Real.sin_zero,
    Real.cos_zero]
  have e : α * ((2 * ω)⁻¹ * Real.sin (2 * ω * T)) - β * ((2 * ω)⁻¹ * (1 - Real.cos (2 * ω * T)))
      = (α * Real.sin (2 * ω * T) - β * (1 - Real.cos (2 * ω * T))) / (2 * ω) := by ring
  linarith

/-- `∫₀ᵀ e^{-α t} dt ≤ 1 / α` for `α > 0`. -/
theorem integral_exp_neg_mul_le {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∫ t in 0..T, Real.exp (-(α * t)) ≤ 1 / α := by
  simp_rw [← neg_mul]
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.exp t) (neg_ne_zero.2 hα.ne'),
    integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, inv_neg, one_div]
  nlinarith [mul_pos (inv_pos.2 hα) (Real.exp_pos (-α * T))]

/-- **The transient decays exponentially.** If `A` is Hurwitz, the power exchanged between the
sinusoid `Re (v e^{i ω t})` and the free output `C e^{t A} y` is at most `K e^{-α t}` for some
`α > 0`. -/
private theorem exists_sinusoid_dotProduct_exp_le (hA : IsHurwitz S.A) (v : m → ℂ) (ω : ℝ)
    (y : n → ℝ) : ∃ K α, 0 ≤ K ∧ 0 < α ∧ ∀ t, 0 ≤ t →
      sinusoid v ω t ⬝ᵥ S.C *ᵥ (NormedSpace.exp (t • S.A) *ᵥ y) ≤ K * Real.exp (-(α * t)) := by
  obtain ⟨M, α, hα, hM⟩ := hA.isExponentiallyStable
  refine ⟨(‖WithLp.toLp 2 (S.Cᵀ *ᵥ fun j => (v j).re)‖ +
    ‖WithLp.toLp 2 (S.Cᵀ *ᵥ fun j => (v j).im)‖) * (|M| * ‖WithLp.toLp 2 y‖), α, by positivity,
    hα, fun t ht => ?_⟩
  have hd : ‖WithLp.toLp 2 (NormedSpace.exp (t • S.A) *ᵥ y)‖ ≤
      |M| * Real.exp (-(α * t)) * ‖WithLp.toLp 2 y‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_abs_self M) (Real.exp_pos _).le) (norm_nonneg _))
    simpa using hM _ (isTrajectoryOn_toEuclideanCLM_iff.2
      (hasDerivWithinAt_exp_smul_mulVec S.A y)) t ht
  have hu : ‖WithLp.toLp 2 (S.Cᵀ *ᵥ sinusoid v ω t)‖ ≤
      ‖WithLp.toLp 2 (S.Cᵀ *ᵥ fun j => (v j).re)‖ +
        ‖WithLp.toLp 2 (S.Cᵀ *ᵥ fun j => (v j).im)‖ := by
    rw [sinusoid_eq, mulVec_sub, mulVec_smul, mulVec_smul, WithLp.toLp_sub, WithLp.toLp_smul,
      WithLp.toLp_smul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs] <;>
      exact mul_le_of_le_one_left (norm_nonneg _) (by simp [Real.abs_cos_le_one,
        Real.abs_sin_le_one])
  rw [dotProduct_mulVec, ← mulVec_transpose]
  have hi := real_inner_le_norm (WithLp.toLp 2 (NormedSpace.exp (t • S.A) *ᵥ y))
    (WithLp.toLp 2 (S.Cᵀ *ᵥ sinusoid v ω t))
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial] at hi
  refine hi.trans ((mul_le_mul hd hu (norm_nonneg _) ((norm_nonneg _).trans hd)).trans_eq ?_)
  ring

/-- **The sinusoidal steady state.** Let `a`, `b` satisfy `A a + B c = -ω b` and `A b + B d = ω a`,
where `c`, `d` are the real and imaginary parts of a port phasor `v` (so `a + i b` is the phasor
state `(i ω I - A)⁻¹ B v` when `i ω I - A` is invertible,
`Cslib.ForMathlib.LTISystem.exists_re_im_of_isUnit`).
Then every solution on `[0, ∞)` driven by `u(t) = Re (v e^{i ω t})` is the steady state
`Re ((a + i b) e^{i ω t}) = cos (ω t) a - sin (ω t) b` plus the free response
`e^{t A} (x(0) - a)`. -/
theorem IsSolutionOn.eq_steady_add_exp_smul_mulVec {ω : ℝ} {v : m → ℂ} {a b : n → ℝ}
    (h₁ : S.A *ᵥ a + S.B *ᵥ (fun j => (v j).re) = -ω • b)
    (h₂ : S.A *ᵥ b + S.B *ᵥ (fun j => (v j).im) = ω • a) {x : ℝ → n → ℝ}
    (hx : S.IsSolutionOn (sinusoid v ω) x (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    x t = Real.cos (ω * t) • a - Real.sin (ω * t) • b +
      NormedSpace.exp (t • S.A) *ᵥ (x 0 - a) := by
  set xs : ℝ → n → ℝ := fun t => Real.cos (ω * t) • a - Real.sin (ω * t) • b
  have hxs : ∀ t, HasDerivAt xs (S.A *ᵥ xs t + S.B *ᵥ sinusoid v ω t) t := fun t => by
    refine ((((hasDerivAt_id' t).const_mul ω).cos.smul_const a).sub
      (((hasDerivAt_id' t).const_mul ω).sin.smul_const b)).congr_deriv ?_
    ext i
    have e₁ := congrFun h₁ i
    have e₂ := congrFun h₂ i
    simp only [xs, sinusoid_eq, mulVec_sub, mulVec_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, mul_one] at e₁ e₂ ⊢
    linear_combination Real.sin (ω * t) * e₂ - Real.cos (ω * t) * e₁
  have he : S.IsSolutionOn 0 (fun t => x t - xs t) (Ici 0) := fun t ht => by
    convert (hx t ht).sub (hxs t).hasDerivWithinAt using 1
    simp only [Pi.zero_apply, mulVec_zero, add_zero, mulVec_sub]
    abel
  have h := he.eq_Ici continuousOn_const ht
  simp only [xs, Pi.zero_apply, mulVec_zero, intervalIntegral.integral_zero, add_zero, mul_zero,
    Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero] at h
  rw [← h]
  abel

/-- The core of `LTISystem.exists_integral_lt_zero_of_re_lt_zero`, stated with the real
steady-state data `a`, `b` of `LTISystem.IsSolutionOn.eq_steady_add_exp_smul_mulVec`: if the
steady-state power `c ⬝ (C a + D c) + d ⬝ (C b + D d)` is negative, the energy is eventually
negative. -/
private theorem exists_integral_lt_zero_of_steady (hA : IsHurwitz S.A) {ω : ℝ} {v : m → ℂ}
    {a b : n → ℝ} (h₁ : S.A *ᵥ a + S.B *ᵥ (fun j => (v j).re) = -ω • b)
    (h₂ : S.A *ᵥ b + S.B *ᵥ (fun j => (v j).im) = ω • a)
    (hρ : (fun j => (v j).re) ⬝ᵥ (S.C *ᵥ a + S.D *ᵥ fun j => (v j).re) +
      (fun j => (v j).im) ⬝ᵥ (S.C *ᵥ b + S.D *ᵥ fun j => (v j).im) < 0)
    (hω : ω ≠ 0 ∨ ∀ j, (v j).im = 0) {x : ℝ → n → ℝ}
    (hx : S.IsSolutionOn (sinusoid v ω) x (Ici 0)) (hx₀ : x 0 = 0) :
    ∃ T₀, ∀ T ≥ T₀, ∫ t in 0..T, sinusoid v ω t ⬝ᵥ
      (S.C *ᵥ x t + S.D *ᵥ sinusoid v ω t) < 0 := by
  -- the steady-state output is `Re (w e^{i ω t})`; the transient is `C e(t)`
  set w : m → ℂ := fun i => ⟨(S.C *ᵥ a + S.D *ᵥ fun j => (v j).re) i,
    (S.C *ᵥ b + S.D *ᵥ fun j => (v j).im) i⟩
  set e : ℝ → n → ℝ := fun t => NormedSpace.exp (t • S.A) *ᵥ (-a)
  have hy : ∀ t, 0 ≤ t → S.C *ᵥ x t + S.D *ᵥ sinusoid v ω t = sinusoid w ω t + S.C *ᵥ e t :=
    fun t ht => by
      rw [IsSolutionOn.eq_steady_add_exp_smul_mulVec h₁ h₂ hx ht, hx₀, zero_sub]
      simp only [sinusoid_eq, w, e, mulVec_add, mulVec_sub, mulVec_smul, smul_add]
      abel
  have hρ' : (star v ⬝ᵥ w).re < 0 := by rwa [re_star_dotProduct]
  set ρ := (star v ⬝ᵥ w).re
  -- the steady-state energy is at most `r T + K₁` with `r < 0`
  obtain ⟨r, K₁, hr, hg⟩ : ∃ r K₁, r < 0 ∧ ∀ T, ∫ t in 0..T, (ρ / 2 + (v ⬝ᵥ w).re / 2 *
      Real.cos (2 * ω * t) - (v ⬝ᵥ w).im / 2 * Real.sin (2 * ω * t)) ≤ r * T + K₁ := by
    rcases eq_or_ne ω 0 with h0 | h0
    · have hsv : star v = v := funext fun j => Complex.ext rfl (by
        simp [hω.resolve_left (not_not.2 h0) j])
      exact ⟨ρ, 0, hρ', fun T => by simp [h0, hsv, ρ]; linarith⟩
    · exact ⟨ρ / 2, _, by linarith, integral_steady_le h0 _ _ _⟩
  -- the transient decays exponentially: `u ⬝ C e ≤ K e^{-α t}`
  obtain ⟨K, α, hK, hα, htr⟩ := exists_sinusoid_dotProduct_exp_le hA v ω (-a)
  refine ⟨(|K₁| + K / α + 1) / -r, fun T hT => ?_⟩
  have hKα := div_nonneg hK hα.le
  have hT0 : 0 ≤ T := le_trans (div_nonneg (by positivity) (by linarith)) hT
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht =>
    (hx t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hu := (continuous_sinusoid v ω).continuousOn (s := Icc 0 T)
  calc ∫ t in 0..T, sinusoid v ω t ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ sinusoid v ω t)
      ≤ ∫ t in 0..T, ((ρ / 2 + (v ⬝ᵥ w).re / 2 * Real.cos (2 * ω * t) -
          (v ⬝ᵥ w).im / 2 * Real.sin (2 * ω * t)) + K * Real.exp (-(α * t))) := by
        refine intervalIntegral.integral_mono_on hT0 ((ContinuousOn.dotProduct hu
          ((matrix_mulVec continuousOn_const hxc).add (matrix_mulVec continuousOn_const hu))
          ).intervalIntegrable_of_Icc hT0) (by apply Continuous.intervalIntegrable; fun_prop)
          fun t ht => ?_
        rw [hy t ht.1, dotProduct_add, sinusoid_dotProduct_sinusoid]
        exact add_le_add le_rfl (htr t ht.1)
    _ = (∫ t in 0..T, (ρ / 2 + (v ⬝ᵥ w).re / 2 * Real.cos (2 * ω * t) -
          (v ⬝ᵥ w).im / 2 * Real.sin (2 * ω * t))) + K * ∫ t in 0..T, Real.exp (-(α * t)) := by
        rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul]
    _ ≤ r * T + K₁ + K * (1 / α) :=
        add_le_add (hg T) (mul_le_mul_of_nonneg_left (integral_exp_neg_mul_le hα T) hK)
    _ < 0 := by
        rw [ge_iff_le, div_le_iff₀ (by linarith)] at hT
        rw [mul_one_div]
        nlinarith [le_abs_self K₁]

/-- **A negative phasor power gives a violating input (time domain).** Let `A` be Hurwitz and let
`v` be a port phasor with `Re (v* H(i ω) v) < 0`, where `ω ≠ 0` or `v` is real. Then the solution
from the zero initial state driven by the real sinusoid `u(t) = Re (v e^{i ω t})`
(`Cslib.ForMathlib.LTISystem.sinusoid`) absorbs negative energy over every long horizon:
`∫₀ᵀ ⟪u, y⟫ < 0` for all `T ≥ T₀`. (At `ω = 0` with `v` not real, the input `Re v` sees only
part of the phasor power; `Cslib.ForMathlib.LTISystem.not_isPassive_of_re_lt_zero` needs no such
condition.) -/
theorem exists_integral_lt_zero_of_re_lt_zero (hA : IsHurwitz S.A) {ω : ℝ} {v : m → ℂ}
    (hv : (star v ⬝ᵥ (S.transferFunction (ω * I) *ᵥ v)).re < 0)
    (hω : ω ≠ 0 ∨ ∀ j, (v j).im = 0) {x : ℝ → n → ℝ}
    (hx : S.IsSolutionOn (sinusoid v ω) x (Ici 0)) (hx₀ : x 0 = 0) :
    ∃ T₀, ∀ T ≥ T₀, ∫ t in 0..T, sinusoid v ω t ⬝ᵥ
      (S.C *ᵥ x t + S.D *ᵥ sinusoid v ω t) < 0 := by
  obtain ⟨a, b, h₁, h₂, hre, him⟩ :=
    exists_re_im_of_isUnit (isUnit_smul_one_sub_map_of_isHurwitz hA (by simp)) v
  rw [re_star_dotProduct, hre, him] at hv
  exact exists_integral_lt_zero_of_steady hA h₁ h₂ hv hω hx hx₀

omit [DecidableEq n] in
/-- A sinusoid with eventually negative energy from rest refutes passivity. -/
private theorem not_isPassive_of_forall {ω : ℝ} {v : m → ℂ}
    (h : ∀ x : ℝ → n → ℝ, S.IsSolutionOn (sinusoid v ω) x (Ici 0) → x 0 = 0 →
      ∃ T₀, ∀ T ≥ T₀, ∫ t in 0..T, sinusoid v ω t ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ sinusoid v ω t) < 0) :
    ¬ IsPassive S := by
  classical
  intro hP
  have hu := (continuous_sinusoid v ω).continuousOn (s := Ici 0)
  have hx := S.isSolutionOn_Ici 0 hu
  have hx₀ : (fun t => NormedSpace.exp (t • S.A) *ᵥ (0 : n → ℝ) +
      ∫ s in 0..t, NormedSpace.exp ((t - s) • S.A) *ᵥ (S.B *ᵥ sinusoid v ω s)) 0 = 0 := by simp
  obtain ⟨T₀, hT⟩ := h _ hx hx₀
  have h := hP (le_max_right T₀ 0) (hx.mono Icc_subset_Ici_self)
    (hu.mono Icc_subset_Ici_self) hx₀
  linarith [hT _ (le_max_left T₀ 0)]

/-- **A negative phasor power refutes passivity.** If `A` is Hurwitz and some port phasor has
`Re (v* H(i ω) v) < 0`, then the system is not passive: the sinusoid `Re (v e^{i ω t})` from the
zero initial state, or at `ω = 0` the constant input `Re v` or `Im v`, violates `∫₀ᵀ ⟪u, y⟫ ≥ 0`
for long `T`. -/
theorem not_isPassive_of_re_lt_zero (hA : IsHurwitz S.A) {ω : ℝ} {v : m → ℂ}
    (hv : (star v ⬝ᵥ (S.transferFunction (ω * I) *ᵥ v)).re < 0) : ¬ IsPassive S := by
  obtain ⟨a, b, h₁, h₂, hre, him⟩ :=
    exists_re_im_of_isUnit (isUnit_smul_one_sub_map_of_isHurwitz hA (by simp)) v
  rw [re_star_dotProduct, hre, him] at hv
  rcases eq_or_ne ω 0 with rfl | hω
  · -- at `ω = 0` the phasor power splits between the real phasors `Re v` and `Im v`
    have h0 : ∀ (c : m → ℝ) (a : n → ℝ), S.A *ᵥ a + S.B *ᵥ c = 0 →
        c ⬝ᵥ (S.C *ᵥ a + S.D *ᵥ c) < 0 → ¬ IsPassive S := fun c a h₁ hc =>
      not_isPassive_of_forall (v := fun j => (c j : ℂ)) (ω := 0) fun x hx hx₀ =>
        exists_integral_lt_zero_of_steady hA (b := 0) (by simpa using h₁)
          (by ext; simp [mulVec, dotProduct])
          (by simpa using hc) (Or.inr fun j => by simp) hx hx₀
    simp only [neg_zero, zero_smul] at h₁ h₂
    by_cases hc : (fun j => (v j).re) ⬝ᵥ (S.C *ᵥ a + S.D *ᵥ fun j => (v j).re) < 0
    · exact h0 _ a h₁ hc
    · exact h0 _ b h₂ (by linarith)
  · exact not_isPassive_of_forall fun x hx hx₀ =>
      exists_integral_lt_zero_of_steady hA h₁ h₂ hv (Or.inl hω) hx hx₀

/-! ### Interconnection -/

omit [DecidableEq n] in
private theorem integral_dotProduct_sumElim {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {T : ℝ} (hT : 0 ≤ T) {f₁ g₁ : ℝ → m₁ → ℝ} {f₂ g₂ : ℝ → m₂ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hg₁ : ContinuousOn g₁ (Icc 0 T))
    (hf₂ : ContinuousOn f₂ (Icc 0 T)) (hg₂ : ContinuousOn g₂ (Icc 0 T)) :
    ∫ t in 0..T, Sum.elim (f₁ t) (f₂ t) ⬝ᵥ Sum.elim (g₁ t) (g₂ t) =
      (∫ t in 0..T, f₁ t ⬝ᵥ g₁ t) + ∫ t in 0..T, f₂ t ⬝ᵥ g₂ t := by
  simp only [sumElim_dotProduct_sumElim]
  exact intervalIntegral.integral_add ((ContinuousOn.dotProduct hf₁ hg₁).intervalIntegrable_of_Icc
    hT) ((ContinuousOn.dotProduct hf₂ hg₂).intervalIntegrable_of_Icc hT)

omit [DecidableEq n] in
/-- **Side by side.** Two passive systems placed side by side, with no connection, form a passive
system: the supplied power is the sum of the two. -/
theorem IsPassive.blockDiag {n₁ n₂ m₁ m₂ : Type*} [Fintype n₁] [Fintype n₂] [Fintype m₁]
    [Fintype m₂] {S₁ : LTISystem n₁ m₁ m₁} {S₂ : LTISystem n₂ m₂ m₂} (h₁ : IsPassive S₁)
    (h₂ : IsPassive S₂) : IsPassive (blockDiag S₁ S₂) := by
  intro u x T hT hx hu hx₀
  set x₁ : ℝ → n₁ → ℝ := fun t i => x t (Sum.inl i)
  set x₂ : ℝ → n₂ → ℝ := fun t i => x t (Sum.inr i)
  set u₁ : ℝ → m₁ → ℝ := fun t j => u t (Sum.inl j)
  set u₂ : ℝ → m₂ → ℝ := fun t j => u t (Sum.inr j)
  have hxe : ∀ t, x t = Sum.elim (x₁ t) (x₂ t) := fun t => (Sum.elim_comp_inl_inr (x t)).symm
  have hue : ∀ t, u t = Sum.elim (u₁ t) (u₂ t) := fun t => (Sum.elim_comp_inl_inr (u t)).symm
  have hsol : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt x₁ (S₁.A *ᵥ x₁ t + S₁.B *ᵥ u₁ t) (Icc 0 T) t ∧
        HasDerivWithinAt x₂ (S₂.A *ᵥ x₂ t + S₂.B *ᵥ u₂ t) (Icc 0 T) t := by
    intro t ht
    have h := hasDerivWithinAt_pi.1 (hx t ht)
    rw [hxe t, hue t] at h
    simp only [LTISystem.blockDiag, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add,
      Pi.add_apply] at h
    exact ⟨hasDerivWithinAt_pi.2 fun i => by simpa using h (Sum.inl i),
      hasDerivWithinAt_pi.2 fun i => by simpa using h (Sum.inr i)⟩
  have hu₁ : ContinuousOn u₁ (Icc 0 T) :=
    continuousOn_pi.2 fun i => (continuous_apply _).comp_continuousOn hu
  have hu₂ : ContinuousOn u₂ (Icc 0 T) :=
    continuousOn_pi.2 fun i => (continuous_apply _).comp_continuousOn hu
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have hx₁ : ContinuousOn x₁ (Icc 0 T) :=
    continuousOn_pi.2 fun i => (continuous_apply _).comp_continuousOn hxc
  have hx₂ : ContinuousOn x₂ (Icc 0 T) :=
    continuousOn_pi.2 fun i => (continuous_apply _).comp_continuousOn hxc
  have i₁ := h₁ hT (fun t ht => (hsol t ht).1) hu₁
    (funext fun i => by simp [x₁, hx₀])
  have i₂ := h₂ hT (fun t ht => (hsol t ht).2) hu₂
    (funext fun i => by simp [x₂, hx₀])
  have hout : ∀ t, (LTISystem.blockDiag S₁ S₂).C *ᵥ x t + (LTISystem.blockDiag S₁ S₂).D *ᵥ u t =
      Sum.elim (S₁.C *ᵥ x₁ t + S₁.D *ᵥ u₁ t) (S₂.C *ᵥ x₂ t + S₂.D *ᵥ u₂ t) := by
    intro t
    rw [hxe t, hue t]
    simp only [LTISystem.blockDiag, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    ext (i | i) <;> simp
  simp_rw [hout]
  conv => enter [2, 1, t]; rw [hue t]
  rw [integral_dotProduct_sumElim (g₁ := fun t => S₁.C *ᵥ x₁ t + S₁.D *ᵥ u₁ t)
    (g₂ := fun t => S₂.C *ᵥ x₂ t + S₂.D *ᵥ u₂ t) hT hu₁
    ((matrix_mulVec continuousOn_const hx₁).add (matrix_mulVec continuousOn_const hu₁)) hu₂
    ((matrix_mulVec continuousOn_const hx₂).add (matrix_mulVec continuousOn_const hu₂))]
  exact add_nonneg i₁ i₂

omit [DecidableEq n] in
/-- The closed loop of static output feedback, at the state `x` and the external input `r`,
equals the open loop at the input `u = (1 - J D)⁻¹ (J C x + r)`; that input satisfies
`u = J y + r` for the common output `y`. -/
private theorem closeLoop_eq [DecidableEq m] (J : Matrix m m ℝ)
    (hw : IsUnit (1 - J * S.D)) (x : n → ℝ) (r u : m → ℝ)
    (hu : u = (1 - J * S.D)⁻¹ *ᵥ (J *ᵥ (S.C *ᵥ x) + r)) :
    (closeLoop S J hw).A *ᵥ x + (closeLoop S J hw).B *ᵥ r = S.A *ᵥ x + S.B *ᵥ u ∧
      (closeLoop S J hw).C *ᵥ x + (closeLoop S J hw).D *ᵥ r = S.C *ᵥ x + S.D *ᵥ u ∧
      u = J *ᵥ (S.C *ᵥ x + S.D *ᵥ u) + r := by
  have hK : (1 - J * S.D) * (1 - J * S.D)⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hw)
  have h : (1 - J * S.D) *ᵥ u = J *ᵥ (S.C *ᵥ x) + r := by
    rw [hu, mulVec_mulVec, hK, one_mulVec]
  refine ⟨?_, ?_, ?_⟩
  · subst hu
    simp only [closeLoop, add_mulVec, mulVec_add, ← mulVec_mulVec]
    abel
  · subst hu
    simp only [closeLoop, add_mulVec, mulVec_add, ← mulVec_mulVec]
    abel
  · rw [sub_mulVec, one_mulVec, ← mulVec_mulVec] at h
    rw [mulVec_add]
    conv_lhs => rw [sub_eq_iff_eq_add.1 h]
    abel

omit [DecidableEq n] in
/-- **Lossless static output feedback preserves passivity.** If `S` is passive and the
interconnection `J` is skew in the sense that `⟪y, J y⟫ = 0` for every `y`, then every
well-posed static output feedback `u = J y + r` around `S` is passive from `r` to `y`. -/
theorem IsPassive.closeLoop [DecidableEq m] (hS : IsPassive S) {J : Matrix m m ℝ}
    (hJ : ∀ y, y ⬝ᵥ (J *ᵥ y) = 0) (hw : IsUnit (1 - J * S.D)) :
    IsPassive (closeLoop S J hw) := by
  intro r x T hT hx hr hx₀
  set u : ℝ → m → ℝ := fun t => (1 - J * S.D)⁻¹ *ᵥ (J *ᵥ (S.C *ᵥ x t) + r t)
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have hu : ContinuousOn u (Icc 0 T) := matrix_mulVec continuousOn_const
    ((matrix_mulVec continuousOn_const (matrix_mulVec continuousOn_const hxc)).add hr)
  have hsol : S.IsSolutionOn u x (Icc 0 T) := fun t ht => by
    rw [← (closeLoop_eq J hw (x t) (r t) (u t) rfl).1]
    exact hx t ht
  have h := hS hT hsol hu hx₀
  refine h.trans_eq (intervalIntegral.integral_congr fun t _ => ?_)
  obtain ⟨-, hy, hu'⟩ := closeLoop_eq J hw (x t) (r t) (u t) rfl
  rw [hy]
  nth_rewrite 1 [hu']
  rw [add_dotProduct, dotProduct_comm (J *ᵥ _), hJ, zero_add]

omit [DecidableEq n] in
/-- **Negative feedback of two passive systems is passive.** If `S₁` and `S₂` are passive and the
loop `u₁ = r₁ - y₂`, `u₂ = r₂ + y₁` is well-posed, the closed loop
(`Cslib.ForMathlib.LTISystem.feedback` with `σ = -1`) is passive from `(r₁, r₂)` to `(y₁, y₂)`:
`∫₀ᵀ (⟪r₁, y₁⟫ + ⟪r₂, y₂⟫) ≥ 0` from the zero initial state. -/
theorem IsPassive.feedback {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq m]
    {S₁ : LTISystem n₁ m m} {S₂ : LTISystem n₂ m m} (h₁ : IsPassive S₁) (h₂ : IsPassive S₂)
    (hw : WellPosed S₁ S₂ (-1)) : IsPassive (feedback S₁ S₂ (-1) hw) :=
  (h₁.blockDiag h₂).closeLoop (fun y => by
    rw [← Sum.elim_comp_inl_inr y, loopMatrix, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [zero_mulVec, zero_add, add_zero, smul_mulVec, one_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, dotProduct_smul, smul_eq_mul, dotProduct_comm (y ∘ Sum.inr)]
    ring) _

end Cslib.ForMathlib.LTISystem
