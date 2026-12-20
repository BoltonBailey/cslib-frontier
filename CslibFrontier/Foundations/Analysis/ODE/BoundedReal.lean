/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/ODE/BoundedReal.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Dissipation
public import CslibFrontier.Foundations.Analysis.ODE.Feedback
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The bounded-real lemma (soundness), on the imaginary axis

The frequency-domain conclusion here is the bound `∀ ω : ℝ, ‖H(i ω)‖ ≤ γ` on the imaginary axis,
not the supremum of `‖H(s)‖` over the open right half-plane (see *Scope* below).

For an `LTISystem` `ẋ = A x + B u`, `y = C x + D u`, a real `n × n` matrix `P` and a real `γ²`,
the **bounded-real matrix** (`Cslib.ForMathlib.LTISystem.boundedRealMatrix`) is the block matrix

  `M = [[Aᵀ P + P A + Cᵀ C, P B + Cᵀ D], [Bᵀ P + Dᵀ C, Dᵀ D - γ² I]]`

indexed by `n ⊕ m`. It is symmetric when `P = Pᵀ`, as in the bounded-real lemma; for a
nonsymmetric `P` the off-diagonal blocks need not be transposes of each other, and the definition
does not impose symmetry. Its quadratic form at `(x, u)` is
`ẋᵀ P x + xᵀ P ẋ + ‖y‖² - γ² ‖u‖²` with `ẋ = A x + B u` and `y = C x + D u`
(`Cslib.ForMathlib.LTISystem.dotProduct_boundedRealMatrix_mulVec`), so `M ⪯ 0` is the
*dissipation inequality* `d/dt (xᵀ P x) ≤ γ² ‖u‖² - ‖y‖²` for the storage function `xᵀ P x` and
the supply rate `γ² ‖u‖² - ‖y‖²` (`Cslib.ForMathlib.LTISystem.dissipation_le`). All norms here are
Euclidean.

## Frequency domain

At `s = i ω` with `i ω I - A` invertible, let `x = (s I - A)⁻¹ B v` for a complex input phasor
`v`, so that `s x = A x + B v` and `H(s) v = C x + D v`. The real and imaginary parts `(a, c)` and
`(b, d)` of `(x, v)` satisfy `A a + B c = -ω b` and `A b + B d = ω a`
(`Cslib.ForMathlib.LTISystem.exists_re_im_of_isUnit`); adding the dissipation inequality at both,
the storage terms cancel (`Cslib.ForMathlib.LTISystem.storage_rate_add_storage_rate`) and
`‖H(i ω) v‖² ≤ γ² ‖v‖²` (`Cslib.ForMathlib.LTISystem.sq_norm_transferFunction_mulVec_le`). In the
`ℓ²` operator (spectral) norm of the scoped instance `Matrix.Norms.L2Operator` this is
`‖H(i ω)‖ ≤ γ` (`Cslib.ForMathlib.LTISystem.norm_transferFunction_le_of_isUnit`), and for a
Hurwitz `A` it holds at every real `ω` (`Cslib.ForMathlib.LTISystem.norm_transferFunction_le`).
The frequency-domain bound uses neither `P ⪰ 0` nor the symmetry of `P`.

**Scope: the imaginary axis.** These bounds are stated on the boundary `s = i ω`, `ω` real, of
the right half-plane: `sup_ω ‖H(i ω)‖ ≤ γ`. [BoydElGhaouiFeronBalakrishnan1994], §2.7.3, p. 27,
defines `‖H‖∞ = sup {‖H(s)‖ | Re s > 0}` and mentions the plot of `‖H(i ω)‖` against `ω`
separately, as a graphical check. For a Hurwitz `A` the two suprema agree by the maximum principle
on the half-plane, but that step is not formalized here; the open half-plane form of the bound
is not proved.

## Time domain

With `P ⪰ 0` and zero initial state, integrating the dissipation inequality along a solution on
`[0, T]` driven by a continuous input
(`Cslib.ForMathlib.LTISystem.integral_nonneg_of_storage_rate_le`) gives the truncated `L²` gain
bound `∫₀ᵀ ‖y‖² ≤ γ² ∫₀ᵀ ‖u‖²` (`Cslib.ForMathlib.LTISystem.integral_output_le`), with no
stability hypothesis. On `[0, ∞)`, a square-integrable input then has a square-integrable output
with `∫₀^∞ ‖y‖² ≤ γ² ∫₀^∞ ‖u‖²`, i.e. `‖y‖₂ ≤ γ ‖u‖₂`
(`Cslib.ForMathlib.LTISystem.integrableOn_Ioi_and_integral_output_le`).

## The converse (not formalized)

The bounded-real lemma is an equivalence under hypotheses that the soundness direction does not
need. In the form of [BoydElGhaouiFeronBalakrishnan1994], §2.7.3, LMI (2.39), pp. 26–27
(normalized to `γ = 1`, with `A` stable and `(A, B, C)` minimal, and the variable `P = Pᵀ`),
`P > 0` with `M ≤ 0` is feasible iff the system is nonexpansive, `∫₀ᵀ ‖y‖² ≤ ∫₀ᵀ ‖u‖²` from
`x(0) = 0`, iff `H(s)* H(s) ≤ I` for `Re s > 0`. In the strict form of §10.1.2, p. 142 (with
`A` stable and `(A, B)` controllable, §10.1, p. 141), `‖H‖∞ < γ` iff some `P ⪰ 0` makes
`M ⪯ 0`. The nonstrict gain bound alone is not enough: for `A = -1`, `B = 0`, `C = D = 1` the
transfer function is identically `1`, but at `γ² = 1` the matrix `M` has off-diagonal entry `1`
and lower-right entry `0`, so it is not negative semidefinite for any `P`.

Only the soundness direction is proved here, for the possibly singular `P ⪰ 0`, without
minimality, and on the imaginary axis (see above), so a failed search for `P` refutes nothing; a
refutation is a frequency and input phasor with `‖H(i ω) v‖ > γ ‖v‖`
(`Cslib.LinearAlgebra.GainWitness`). The converse (the Kalman–Yakubovich–Popov lemma: under the
strict gain bound `‖H‖∞ < γ` for a stable, controllable `(A, B)`, or the nonstrict bound for a
stable minimal realization, a real symmetric storage matrix `P` satisfying the LMI exists) is
known but not formalized.

## References

* [BoydElGhaouiFeronBalakrishnan1994], §2.7.3 "The bounded-real lemma", LMI (2.39),
  pp. 26–27; §10.1.2 "H∞ norm", p. 142: the strict form; §6.3.2 "L2 and RMS gains", (6.51)
  and (6.52), p. 91: integrating the dissipation inequality `dV/dt + zᵀz - γ² wᵀw ≤ 0` from
  `x(0) = 0` and using `V(x(T)) ≥ 0` bounds the `L²` gain by `γ`, which is
  `Cslib.ForMathlib.LTISystem.integral_output_le` (there with `D = 0` and `P ≻ 0`).

## Main definitions

* `Cslib.ForMathlib.LTISystem.boundedRealMatrix`

## Main results

* `Cslib.ForMathlib.LTISystem.dotProduct_boundedRealMatrix_mulVec`,
  `Cslib.ForMathlib.LTISystem.dissipation_le`
* `Cslib.ForMathlib.LTISystem.sq_norm_transferFunction_mulVec_le`,
  `Cslib.ForMathlib.LTISystem.norm_transferFunction_le_of_isUnit`
* `Cslib.ForMathlib.LTISystem.norm_transferFunction_le`: the bounded-real lemma, soundness
  direction, on the imaginary axis.
* `Cslib.ForMathlib.LTISystem.integral_output_le`,
  `Cslib.ForMathlib.LTISystem.integrableOn_Ioi_and_integral_output_le`: the `L²` gain for zero
  initial state.
-/

public section

open Set Matrix Complex MeasureTheory Filter
open Cslib.ForMathlib.ContinuousOn (matrix_mulVec)

namespace Cslib.ForMathlib.LTISystem

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
  (S : LTISystem n m p)

/-- The **bounded-real matrix** `[[Aᵀ P + P A + Cᵀ C, P B + Cᵀ D], [Bᵀ P + Dᵀ C, Dᵀ D - γ² I]]` of
`S` for a storage matrix `P` and a squared gain `γsq = γ²`. -/
@[expose] def boundedRealMatrix (P : Matrix n n ℝ) (γsq : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (S.Aᵀ * P + P * S.A + S.Cᵀ * S.C) (P * S.B + S.Cᵀ * S.D)
    (S.Bᵀ * P + S.Dᵀ * S.C) (S.Dᵀ * S.D - γsq • 1)

omit [DecidableEq n] in
/-- **The quadratic form of the bounded-real matrix.** At `(x, u)`, with `ẋ = A x + B u` and
`y = C x + D u`, it is `ẋᵀ P x + xᵀ P ẋ + ‖y‖² - γ² ‖u‖²`. -/
theorem dotProduct_boundedRealMatrix_mulVec (P : Matrix n n ℝ) (γsq : ℝ) (x : n → ℝ)
    (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ (boundedRealMatrix S P γsq *ᵥ Sum.elim x u) =
      (S.A *ᵥ x + S.B *ᵥ u) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (S.A *ᵥ x + S.B *ᵥ u)) +
        (S.C *ᵥ x + S.D *ᵥ u) ⬝ᵥ (S.C *ᵥ x + S.D *ᵥ u) - γsq * (u ⬝ᵥ u) := by
  rw [boundedRealMatrix, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, add_mulVec, sub_mulVec, mulVec_add,
    ← mulVec_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, dotProduct_transpose_mulVec,
    smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct_comm]
  ring

variable {S} {P : Matrix n n ℝ} {γsq : ℝ}

omit [DecidableEq n] in
/-- **The dissipation inequality.** If the bounded-real matrix is negative semidefinite, then for
all `x` and `u`, with `ẋ = A x + B u` and `y = C x + D u`,
`ẋᵀ P x + xᵀ P ẋ + ‖y‖² ≤ γ² ‖u‖²`: the storage `xᵀ P x` grows at most at the supply rate
`γ² ‖u‖² - ‖y‖²`. -/
theorem dissipation_le (hM : (-boundedRealMatrix S P γsq).PosSemidef) (x : n → ℝ) (u : m → ℝ) :
    (S.A *ᵥ x + S.B *ᵥ u) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (S.A *ᵥ x + S.B *ᵥ u)) +
      (S.C *ᵥ x + S.D *ᵥ u) ⬝ᵥ (S.C *ᵥ x + S.D *ᵥ u) ≤ γsq * (u ⬝ᵥ u) := by
  have h := hM.dotProduct_mulVec_nonneg (Sum.elim x u)
  rw [star_trivial, neg_mulVec, dotProduct_neg, dotProduct_boundedRealMatrix_mulVec S] at h
  linarith

/-! ### Frequency domain -/

omit [DecidableEq n] in
/-- The squared Euclidean norm of a complex vector is that of its real part plus that of its
imaginary part. -/
private theorem sq_norm_toLp {k : Type*} [Fintype k] (z : k → ℂ) :
    ‖WithLp.toLp 2 z‖ ^ 2 =
      (fun j => (z j).re) ⬝ᵥ (fun j => (z j).re) + (fun j => (z j).im) ⬝ᵥ (fun j => (z j).im) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Complex.sq_norm, normSq_apply, dotProduct,
    ← Finset.sum_add_distrib]

/-- **Frequency-domain gain from the dissipation inequality.** If the bounded-real matrix is
negative semidefinite and `i ω I - A` is invertible, then `‖H(i ω) v‖² ≤ γ² ‖v‖²` for every
complex input phasor `v`, in the Euclidean norm. Neither `P ⪰ 0` nor stability is needed. -/
theorem sq_norm_transferFunction_mulVec_le (hM : (-boundedRealMatrix S P γsq).PosSemidef)
    {ω : ℝ} (hω : IsUnit (((ω : ℂ) * I) • (1 : Matrix n n ℂ) - S.A.map (algebraMap ℝ ℂ)))
    (v : m → ℂ) :
    ‖WithLp.toLp 2 (S.transferFunction (ω * I) *ᵥ v)‖ ^ 2 ≤ γsq * ‖WithLp.toLp 2 v‖ ^ 2 := by
  obtain ⟨a, b, h₁, h₂, hre, him⟩ := exists_re_im_of_isUnit hω v
  have e₁ := dissipation_le hM a (fun j => (v j).re)
  have e₂ := dissipation_le hM b (fun j => (v j).im)
  have h₀ := storage_rate_add_storage_rate (P := P) h₁ h₂
  rw [sq_norm_toLp, sq_norm_toLp, hre, him]
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **Operator-norm gain at one frequency.** If the bounded-real matrix for `γ²` is negative
semidefinite, `0 ≤ γ` and `i ω I - A` is invertible, then `‖H(i ω)‖ ≤ γ` in the `ℓ²` operator
norm. -/
theorem norm_transferFunction_le_of_isUnit {γ : ℝ}
    (hM : (-boundedRealMatrix S P (γ ^ 2)).PosSemidef) (hγ : 0 ≤ γ) {ω : ℝ}
    (hω : IsUnit (((ω : ℂ) * I) • (1 : Matrix n n ℂ) - S.A.map (algebraMap ℝ ℂ))) :
    ‖S.transferFunction (ω * I)‖ ≤ γ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hγ fun x => ?_
  have h := sq_norm_transferFunction_mulVec_le hM hω x.ofLp
  rw [WithLp.toLp_ofLp, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hγ (norm_nonneg _)) two_ne_zero).1
    (by simpa [toLpLin_apply] using h)

open scoped Matrix.Norms.L2Operator in
/-- **The bounded-real lemma, soundness direction, on the imaginary axis:
`∀ ω : ℝ, ‖H(i ω)‖ ≤ γ`.** Let `A` be Hurwitz and let the bounded-real matrix
`[[Aᵀ P + P A + Cᵀ C, P B + Cᵀ D], [Bᵀ P + Dᵀ C, Dᵀ D - γ² I]]` be negative semidefinite,
with `0 ≤ γ`. Then `‖H(i ω)‖ ≤ γ` in the `ℓ²` operator norm for every real `ω`, i.e.
`sup_ω ‖H(i ω)‖ ≤ γ`. The bound is stated on the boundary `s = i ω` only; the supremum
over `Re s > 0` used to define `‖H‖∞` in [BoydElGhaouiFeronBalakrishnan1994], §2.7.3, is not
treated here. The usual hypothesis `P ⪰ 0` is not needed for this conclusion; it is needed for
the time-domain form `Cslib.ForMathlib.LTISystem.integral_output_le`. -/
theorem norm_transferFunction_le (hA : Cslib.ForMathlib.Matrix.IsHurwitz S.A) {γ : ℝ}
    (hM : (-boundedRealMatrix S P (γ ^ 2)).PosSemidef) (hγ : 0 ≤ γ) (ω : ℝ) :
    ‖S.transferFunction (ω * I)‖ ≤ γ :=
  norm_transferFunction_le_of_isUnit hM hγ
    (isUnit_smul_one_sub_map_of_isHurwitz hA (by simp))

/-! ### Time domain -/

omit [DecidableEq n] in
/-- **Truncated `L²` gain.** If `P ⪰ 0` and the bounded-real matrix is negative semidefinite,
then every solution on `[0, T]` from the zero initial state, driven by an input continuous on
`[0, T]`, satisfies `∫₀ᵀ ‖y‖² ≤ γ² ∫₀ᵀ ‖u‖²` for the output `y = C x + D u`, with Euclidean
norms written as dot products. No stability hypothesis is needed. -/
theorem integral_output_le (hP : P.PosSemidef) (hM : (-boundedRealMatrix S P γsq).PosSemidef)
    {u : ℝ → m → ℝ} {x : ℝ → n → ℝ} {T : ℝ} (hT : 0 ≤ T) (hx : S.IsSolutionOn u x (Icc 0 T))
    (hu : ContinuousOn u (Icc 0 T)) (hx₀ : x 0 = 0) :
    ∫ t in 0..T, (S.C *ᵥ x t + S.D *ᵥ u t) ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t) ≤
      γsq * ∫ t in 0..T, u t ⬝ᵥ u t := by
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have hyc : ContinuousOn (fun t => S.C *ᵥ x t + S.D *ᵥ u t) (Icc 0 T) :=
    (matrix_mulVec continuousOn_const hxc).add (matrix_mulVec continuousOn_const hu)
  have hyy := (ContinuousOn.dotProduct hyc hyc).intervalIntegrable_of_Icc (μ := volume) hT
  have huu := (ContinuousOn.dotProduct hu hu).intervalIntegrable_of_Icc (μ := volume) hT
  have h := integral_nonneg_of_storage_rate_le hP hT hx hu hx₀
    (s := fun t => γsq * (u t ⬝ᵥ u t) -
      (S.C *ᵥ x t + S.D *ᵥ u t) ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t))
    (((ContinuousOn.dotProduct hu hu).const_smul γsq).sub (ContinuousOn.dotProduct hyc hyc))
    fun t _ => by linarith [dissipation_le hM (x t) (u t)]
  rw [intervalIntegral.integral_sub (huu.const_mul γsq) hyy, intervalIntegral.integral_const_mul]
    at h
  linarith

omit [DecidableEq n] in
/-- **`L²` gain on `[0, ∞)`.** If `P ⪰ 0`, the bounded-real matrix is negative semidefinite and
`0 ≤ γ²`, then for every solution on `[0, ∞)` from the zero initial state, driven by an input
continuous on `[0, ∞)` with `∫₀^∞ ‖u‖² < ∞`, the output `y = C x + D u` is square-integrable on
`(0, ∞)` and `∫₀^∞ ‖y‖² ≤ γ² ∫₀^∞ ‖u‖²`, that is `‖y‖₂ ≤ γ ‖u‖₂`. -/
theorem integrableOn_Ioi_and_integral_output_le (hP : P.PosSemidef)
    (hM : (-boundedRealMatrix S P γsq).PosSemidef) (hγ : 0 ≤ γsq) {u : ℝ → m → ℝ}
    {x : ℝ → n → ℝ} (hx : S.IsSolutionOn u x (Ici 0)) (hu : ContinuousOn u (Ici 0))
    (hx₀ : x 0 = 0) (hu₂ : IntegrableOn (fun t => u t ⬝ᵥ u t) (Ioi 0)) :
    IntegrableOn (fun t => (S.C *ᵥ x t + S.D *ᵥ u t) ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t)) (Ioi 0) ∧
      ∫ t in Ioi 0, (S.C *ᵥ x t + S.D *ᵥ u t) ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t) ≤
        γsq * ∫ t in Ioi 0, u t ⬝ᵥ u t := by
  set f : ℝ → ℝ := fun t => (S.C *ᵥ x t + S.D *ᵥ u t) ⬝ᵥ (S.C *ᵥ x t + S.D *ᵥ u t)
  have hf0 : ∀ t, 0 ≤ f t := fun t => by
    simpa [f, star_trivial] using dotProduct_star_self_nonneg (S.C *ᵥ x t + S.D *ᵥ u t)
  have hu0 : ∀ t, 0 ≤ u t ⬝ᵥ u t := fun t => by
    simpa [star_trivial] using dotProduct_star_self_nonneg (u t)
  have hxc : ContinuousOn x (Ici 0) := fun t ht => (hx t ht).continuousWithinAt
  have hyc : ContinuousOn (fun t => S.C *ᵥ x t + S.D *ᵥ u t) (Ici 0) :=
    (matrix_mulVec continuousOn_const hxc).add (matrix_mulVec continuousOn_const hu)
  have hfc : ContinuousOn f (Ici 0) := ContinuousOn.dotProduct hyc hyc
  -- the truncated bound, against the whole input energy
  have hT : ∀ T, 0 ≤ T → ∫ t in 0..T, f t ≤ γsq * ∫ t in Ioi 0, u t ⬝ᵥ u t := fun T hT0 => by
    refine (integral_output_le hP hM hT0 (hx.mono Icc_subset_Ici_self)
      (hu.mono Icc_subset_Ici_self) hx₀).trans (mul_le_mul_of_nonneg_left ?_ hγ)
    rw [intervalIntegral.integral_of_le hT0]
    exact setIntegral_mono_set hu₂ (Eventually.of_forall hu0)
      (Eventually.of_forall fun _ ht => Ioc_subset_Ioi_self ht)
  exact integrableOn_Ioi_and_integral_le_of_intervalIntegral_le hf0
    (fun T => ((hfc.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (Filter.eventually_atTop.2 ⟨0, hT⟩)

end Cslib.ForMathlib.LTISystem
