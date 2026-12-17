/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import CslibFrontier.Foundations.Data.MvPolynomial.MixedOperator
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical `t`-designs, harmonic polynomials, and zonal moments

A finite nonempty subset `X` of a sphere `{v : EuclideanSpace ℝ (Fin d) | ‖v‖ = r}` (`r > 0`) is
defined here as a spherical `t`-design (cf. [DelsarteGoethalsSeidel1977]) when every homogeneous
harmonic polynomial `P` of degree `1 ≤ m ≤ t` has vanishing sum `∑ v ∈ X, P(v) = 0`.

## Main definitions

* `Cslib.ForMathlib.SphericalDesign.laplacian`, `Cslib.ForMathlib.SphericalDesign.IsHarmonic`:
  formal Laplacian `∑ i, ∂²/∂xᵢ²` on `MvPolynomial (Fin d) ℝ`.
* `Cslib.ForMathlib.SphericalDesign.IsSphericalDesign`: spherical `t`-design predicate on a finite
  nonempty subset of a positive-radius sphere in `EuclideanSpace ℝ (Fin d)`.
* `Cslib.ForMathlib.SphericalDesign.sphericalZonalCoeff`: closed-form isotropic moment factor
  `r^m (∏_{i < m/2} (2i + 1)) / (∏_{i < m/2} (d + 2i))` for even `m` (`0` for odd `m`, and `0`
  at `d = 0` for even `m ≥ 2` by division by zero).

## Main results

* `Cslib.ForMathlib.SphericalDesign.IsSphericalDesign.mono` (interface API): downward
  monotonicity in design strength `t`.
* `Cslib.ForMathlib.SphericalDesign.isSphericalDesign_zero_of_on_sphere` (interface API): every
  nonempty subset on a positive-radius sphere is a `0`-design.
* `Cslib.ForMathlib.SphericalDesign.isSphericalDesign_image_smul_iff`: nonzero scalar rescaling
  invariance of `IsSphericalDesign`.
* `Cslib.ForMathlib.SphericalDesign.isSphericalDesign_of_even_zonalMoments`: constant-agnostic
  backward zonal-moment criterion (`0` for odd degrees `1 ≤ m ≤ t` and `c m * ‖u‖^m` for even
  degrees).
* `Cslib.ForMathlib.SphericalDesign.isSphericalDesign_iff_zonalMoments`: bidirectional equivalence
  between `IsSphericalDesign X t` and isotropic moments `∑ v ∈ X, ⟪u, v⟫^m =
  sphericalZonalCoeff d m r * |X| * ‖u‖^m` for all `m ≤ t`, proved via explicit harmonic zonal
  polynomials and the differential operator `MvPolynomial.mixedOp`.

## References

* P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), no. 3, 363–388 ([DelsarteGoethalsSeidel1977]; bibliographic metadata only, internal
  locators not inspected locally).
-/

public section

namespace Cslib.ForMathlib.SphericalDesign

open MvPolynomial

section Definitions

/-- Formal Laplacian `Δ P = ∑ i, ∂ᵢ (∂ᵢ P)` on `MvPolynomial (Fin d) ℝ`. -/
@[expose] noncomputable def laplacian {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, pderiv i (pderiv i P)

/-- A multivariate polynomial is harmonic if its formal Laplacian vanishes. -/
@[expose] def IsHarmonic {d : ℕ} (P : MvPolynomial (Fin d) ℝ) : Prop :=
  laplacian P = 0

/-- A finite nonempty subset `X` of a positive-radius sphere `{v | ‖v‖ = r}` (`r > 0`) is a
spherical `t`-design (harmonic-polynomial formulation) if every homogeneous harmonic polynomial of
degree `1 ≤ m ≤ t` sums to `0` over `X`. -/
@[expose] def IsSphericalDesign {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (t : ℕ) : Prop :=
  X.Nonempty ∧
    (∃ r : ℝ, 0 < r ∧ ∀ v ∈ X, ‖v‖ = r) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ t → ∀ P : MvPolynomial (Fin d) ℝ,
        P.IsHomogeneous m → IsHarmonic P → ∑ v ∈ X, eval v.ofLp P = 0

/-- Closed-form isotropic spherical moment factor
`r^m (∏_{i < m/2} (2i + 1)) / (∏_{i < m/2} (d + 2i))` for even `m` (`0` for odd `m`). At
`d = 0` and even `m ≥ 2`, Lean's division by zero returns `0`; equality with the normalized
surface-measure integral over the sphere is not proved here. -/
@[expose] noncomputable def sphericalZonalCoeff (d m : ℕ) (r : ℝ) : ℝ :=
  if Even m then
    r ^ m * (∏ i ∈ Finset.range (m / 2), ((2 * i + 1 : ℕ) : ℝ)) /
      (∏ i ∈ Finset.range (m / 2), ((d + 2 * i : ℕ) : ℝ))
  else 0

theorem IsSphericalDesign.mono {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))} {t t' : ℕ}
    (hX : IsSphericalDesign X t) (ht : t' ≤ t) : IsSphericalDesign X t' :=
  ⟨hX.1, hX.2.1, fun m hm1 hm2 P hhom hharm => hX.2.2 m hm1 (hm2.trans ht) P hhom hharm⟩

private theorem zero_lt_dim_of_on_sphere {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hne : X.Nonempty) (hsph : ∃ r : ℝ, 0 < r ∧ ∀ v ∈ X, ‖v‖ = r) : 0 < d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  subst hd0
  obtain ⟨v, hv⟩ := hne
  obtain ⟨r, hr, hvr⟩ := hsph
  have hvn := hvr v hv
  rw [Subsingleton.elim v 0, norm_zero] at hvn
  linarith

theorem isSphericalDesign_zero_of_on_sphere {d : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hne : X.Nonempty) (hsph : ∃ r : ℝ, 0 < r ∧ ∀ v ∈ X, ‖v‖ = r) :
    IsSphericalDesign X 0 :=
  ⟨hne, hsph, fun m hm1 hm0 => by omega⟩

end Definitions

section Scaling

/-- Rescaling a spherical configuration by any nonzero scalar `c ≠ 0` preserves spherical
`t`-designness (connecting radius-`r` shells to unit-sphere designs and reflections). -/
theorem isSphericalDesign_image_smul_iff {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    {t : ℕ} {c : ℝ} (hc : c ≠ 0) :
    IsSphericalDesign (X.image (c • ·)) t ↔ IsSphericalDesign X t := by
  have hinj : Function.Injective (fun v : EuclideanSpace ℝ (Fin d) => c • v) :=
    smul_right_injective _ hc
  have habs : 0 < |c| := abs_pos.2 hc
  constructor
  · rintro ⟨hne, ⟨r, hr, hnorm⟩, hharm⟩
    rcases hne with ⟨_, hy⟩
    rcases Finset.mem_image.1 hy with ⟨v₀, hv₀, _⟩
    refine ⟨⟨v₀, hv₀⟩, ⟨r / |c|, div_pos hr habs, fun v hv => ?_⟩, fun m hm1 hmt P hP hΔ => ?_⟩
    · have h1 := hnorm (c • v) (Finset.mem_image_of_mem _ hv)
      rw [norm_smul, Real.norm_eq_abs] at h1
      exact (eq_div_iff habs.ne').2 (by linarith)
    · have hsum := hharm m hm1 hmt P hP hΔ
      rw [Finset.sum_image (fun a _ b _ h => hinj h)] at hsum
      have hfac : ∀ v ∈ X, eval (c • v).ofLp P = c ^ m * eval v.ofLp P := fun v _ => by
        change eval (c • v.ofLp) P = _
        simpa only [smul_eq_mul] using hP.eval_smul c v.ofLp
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum] at hsum
      exact (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero m hc)
  · rintro ⟨hne, ⟨r, hr, hnorm⟩, hharm⟩
    refine ⟨hne.image _, ⟨|c| * r, mul_pos habs hr, ?_⟩, fun m hm1 hmt P hP hΔ => ?_⟩
    · intro y hy
      rcases Finset.mem_image.1 hy with ⟨v, hv, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, hnorm v hv]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      have hfac : ∀ v ∈ X, eval (c • v).ofLp P = c ^ m * eval v.ofLp P := fun v _ => by
        change eval (c • v.ofLp) P = _
        simpa only [smul_eq_mul] using hP.eval_smul c v.ofLp
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, hharm m hm1 hmt P hP hΔ, mul_zero]

end Scaling

section ZonalPolys

private noncomputable def linearFormPoly {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, C (u i) * X i

private noncomputable def sqNormPoly (d : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, X i ^ 2

private theorem eval_linearFormPoly {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    eval v.ofLp (linearFormPoly u) = inner ℝ u v := by
  simp only [linearFormPoly, map_sum, map_mul, eval_C, eval_X, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem eval_sqNormPoly {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    eval v.ofLp (sqNormPoly d) = ‖v‖ ^ 2 := by
  simp only [sqNormPoly, map_sum, map_pow, eval_X, EuclideanSpace.real_norm_sq_eq]

end ZonalPolys

section ApolarBackward

private noncomputable def diffOp {d : ℕ} :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] Module.End ℝ (MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.mixedOp (fun _ : Fin d => True)

private theorem diffOp_linearFormPoly {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (P : MvPolynomial (Fin d) ℝ) :
    diffOp (linearFormPoly u) P = ∑ i : Fin d, u i • pderiv i P := by
  simp only [diffOp, linearFormPoly, map_sum, map_mul, LinearMap.sum_apply, mul_apply_eq_comp,
    mixedOp_C, mixedOp_X_of_pos (s := fun _ : Fin d => True) trivial]

private theorem diffOp_sqNormPoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    diffOp (sqNormPoly d) P = laplacian P := by
  simp only [diffOp, sqNormPoly, laplacian, map_sum, sq, map_mul, LinearMap.sum_apply,
    mul_apply_eq_comp, mixedOp_X_of_pos (s := fun _ : Fin d => True) trivial]

private theorem eval_diffOp_linearFormPoly {d m : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous m) :
    eval u.ofLp (diffOp (linearFormPoly u) P) = (m : ℝ) * eval u.ofLp P := by
  rw [diffOp_linearFormPoly]
  have heuler := congrArg (eval u.ofLp) hP.sum_X_mul_pderiv
  simpa [map_sum, map_mul, eval_X, Algebra.smul_def, nsmul_eq_mul] using heuler

private theorem constantCoeff_diffOp_linearFormPoly_pow {d m : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous m) :
    constantCoeff (diffOp (linearFormPoly u ^ m) P) = (m.factorial : ℝ) * eval u.ofLp P := by
  induction m generalizing P with
  | zero =>
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP
    rw [hP, pow_zero, map_one, one_apply_eq_self, constantCoeff_C, eval_C, Nat.factorial_zero,
      Nat.cast_one, one_mul]
  | succ m ih =>
    have hhom : (diffOp (linearFormPoly u) P).IsHomogeneous m := by
      rw [diffOp_linearFormPoly]
      exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
        rw [smul_eq_C_mul]
        simpa only [zero_add, Nat.add_sub_cancel] using
          (isHomogeneous_C (Fin d) (u i)).mul (MvPolynomial.IsHomogeneous.pderiv hP)
    rw [pow_succ, map_mul, mul_apply_eq_comp, ih hhom, eval_diffOp_linearFormPoly u hP,
      Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Any finite nonempty configuration `X` on a positive-radius sphere whose odd zonal moments up to
degree `t` vanish and whose even zonal moments up to degree `t` have the isotropic form
`c m * ‖u‖ ^ m` (with `c m` independent of `u`) is a spherical `t`-design. -/
theorem isSphericalDesign_of_even_zonalMoments {d t : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hne : X.Nonempty) {r : ℝ} (hr : 0 < r) (hsph : ∀ v ∈ X, ‖v‖ = r) (c : ℕ → ℝ)
    (hmom : ∀ m : ℕ, 1 ≤ m → m ≤ t → ∀ u : EuclideanSpace ℝ (Fin d),
      ∑ v ∈ X, inner ℝ u v ^ m = if Even m then c m * ‖u‖ ^ m else 0) :
    IsSphericalDesign X t := by
  refine ⟨hne, ⟨r, hr, hsph⟩, fun m hm1 hmt P hP hharm => ?_⟩
  have hpoly : (∑ v ∈ X, linearFormPoly v ^ m) =
      if Even m then C (c m) * sqNormPoly d ^ (m / 2) else 0 := by
    refine MvPolynomial.funext fun u => ?_
    let u' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
    have hu' : u'.ofLp = u := rfl
    rw [map_sum, Finset.sum_congr rfl fun v _ => by
      rw [map_pow, ← hu', eval_linearFormPoly, real_inner_comm]]
    rw [hmom m hm1 hmt u']
    split_ifs with hev
    · rcases hev with ⟨k, rfl⟩
      rw [map_mul, eval_C, map_pow, ← hu', eval_sqNormPoly,
        show (k + k) / 2 = k by omega, show k + k = 2 * k by omega, ← pow_mul]
    · simp only [map_zero]
  have hap := congrArg (fun R => constantCoeff (diffOp R P)) hpoly
  simp only [map_sum, LinearMap.sum_apply] at hap
  rw [Finset.sum_congr rfl fun v _ => constantCoeff_diffOp_linearFormPoly_pow v hP,
    ← Finset.mul_sum] at hap
  have hrhs : constantCoeff (diffOp
      (if Even m then C (c m) * sqNormPoly d ^ (m / 2) else 0) P) = 0 := by
    split_ifs with hev
    · rcases hev with ⟨k, rfl⟩
      have hk1 : 1 ≤ (k + k) / 2 := by omega
      rw [← Nat.sub_add_cancel hk1, pow_succ, ← mul_assoc, map_mul, mul_apply_eq_comp,
        diffOp_sqNormPoly, hharm, map_zero, map_zero]
    · simp only [map_zero, LinearMap.zero_apply]
  rw [hrhs] at hap
  exact (mul_eq_zero.1 hap).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))

end ApolarBackward

section ZonalForward

private noncomputable def zonalCoeff (d m : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
      -(((m - 2 * j : ℕ) : ℝ) * ((m - 2 * j - 1 : ℕ) : ℝ)) /
          (2 * ((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * (m : ℝ) - 2 * (j : ℝ) - 4)) *
        zonalCoeff d m j

private noncomputable def zonalHarmonicPoly {d : ℕ} (m : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial (Fin d) ℝ :=
  ∑ j ∈ Finset.range (m / 2 + 1),
    C (zonalCoeff d m j * (‖u‖ ^ 2) ^ j) * linearFormPoly u ^ (m - 2 * j) * sqNormPoly d ^ j

private theorem zonalHarmonicPoly_isHomogeneous {d : ℕ} (m : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    (zonalHarmonicPoly m u).IsHomogeneous m := by
  have hL : (linearFormPoly u).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
      by simpa only [zero_add] using (isHomogeneous_C (Fin d) (u i)).mul (isHomogeneous_X ℝ i)
  have hQ : (sqNormPoly d).IsHomogeneous 2 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).pow 2
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => ?_
  have hjm : 2 * j ≤ m := by rw [Finset.mem_range] at hj; omega
  have h1 : (C (zonalCoeff d m j * (‖u‖ ^ 2) ^ j) * linearFormPoly u ^ (m - 2 * j)).IsHomogeneous
      (m - 2 * j) := by
    simpa only [zero_add, one_mul] using (isHomogeneous_C (Fin d) _).mul (hL.pow (m - 2 * j))
  simpa only [Nat.sub_add_cancel hjm] using h1.mul (hQ.pow j)

private theorem pderiv_linearFormPoly {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    pderiv i (linearFormPoly u) = C (u i) := by
  simp only [linearFormPoly, map_sum, MvPolynomial.pderiv_C_mul, pderiv_X, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem pderiv_sqNormPoly {d : ℕ} (i : Fin d) :
    pderiv i (sqNormPoly d) = C 2 * X i := by
  have hterm : ∀ j : Fin d,
      (2 : MvPolynomial (Fin d) ℝ) * X j ^ (2 - 1) * (if j = i then 1 else 0) =
        if j = i then C 2 * X i else 0 :=
    fun j => by split_ifs with hji <;> [rw [hji, pow_one, mul_one, map_ofNat]; rw [mul_zero]]
  simp only [sqNormPoly, map_sum, MvPolynomial.pderiv_pow, Nat.cast_ofNat, pderiv_X,
    Pi.single_apply, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem laplacian_linearForm_mul_sqNorm {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (a b : ℕ) :
    laplacian (linearFormPoly u ^ a * sqNormPoly d ^ b) =
      C ((a : ℝ) * (a - 1) * ‖u‖ ^ 2) * linearFormPoly u ^ (a - 2) * sqNormPoly d ^ b +
        C (2 * (b : ℝ) * (d + 2 * a + 2 * b - 2)) * linearFormPoly u ^ a *
          sqNormPoly d ^ (b - 1) := by
  have hp1 : ∀ i : Fin d, pderiv i (linearFormPoly u ^ a * sqNormPoly d ^ b) =
      C ((a : ℝ) * u i) * linearFormPoly u ^ (a - 1) * sqNormPoly d ^ b +
        C (2 * (b : ℝ)) * X i * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1) := fun i => by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
      pderiv_linearFormPoly, pderiv_sqNormPoly]
    simp only [← map_natCast (C : ℝ →+* MvPolynomial (Fin d) ℝ), map_mul, map_ofNat]
    ring
  have hp2 : ∀ i : Fin d,
      pderiv i (C ((a : ℝ) * u i) * linearFormPoly u ^ (a - 1) * sqNormPoly d ^ b) =
        C ((a * (a - 1 : ℝ)) * u i ^ 2) * linearFormPoly u ^ (a - 2) * sqNormPoly d ^ b +
          C (2 * (a : ℝ) * b) * (C (u i) * X i) * linearFormPoly u ^ (a - 1) *
            sqNormPoly d ^ (b - 1) := fun i => by
    by_cases ha : a = 0
    · subst ha
      simp
    · have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero ha), Nat.cast_one]
      have ha2 : a - 1 - 1 = a - 2 := by omega
      rw [mul_assoc, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_pow, pderiv_linearFormPoly, pderiv_sqNormPoly]
      simp only [← map_natCast (C : ℝ →+* MvPolynomial (Fin d) ℝ), hcast, ha2,
        map_mul, map_sub, map_one, map_ofNat, map_pow]
      ring
  have hp3 : ∀ i : Fin d,
      pderiv i (C (2 * (b : ℝ)) * X i * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1)) =
        C (2 * (b : ℝ)) * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1) +
          C (2 * (a : ℝ) * b) * (C (u i) * X i) * linearFormPoly u ^ (a - 1) *
              sqNormPoly d ^ (b - 1) +
            C (4 * (b : ℝ) * (b - 1)) * X i ^ 2 * linearFormPoly u ^ a *
              sqNormPoly d ^ (b - 2) := fun i => by
    by_cases hb : b = 0
    · subst hb
      simp
    · have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hb), Nat.cast_one]
      have hb2 : b - 1 - 1 = b - 2 := by omega
      rw [show C (2 * (b : ℝ)) * X i * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1) =
          C (2 * (b : ℝ)) * (X i * (linearFormPoly u ^ a * sqNormPoly d ^ (b - 1))) by ring,
        MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, pderiv_X_self, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow, pderiv_linearFormPoly, pderiv_sqNormPoly]
      simp only [← map_natCast (C : ℝ →+* MvPolynomial (Fin d) ℝ), hcast, hb2,
        map_mul, map_sub, map_one, map_ofNat]
      ring
  simp only [laplacian, hp1, map_add, hp2, hp3, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin d, C ((a * (a - 1 : ℝ)) * u i ^ 2) * linearFormPoly u ^ (a - 2) *
      sqNormPoly d ^ b) =
      C ((a : ℝ) * (a - 1) * ‖u‖ ^ 2) * linearFormPoly u ^ (a - 2) * sqNormPoly d ^ b := by
    have hsumC : (∑ i : Fin d, (C (u i ^ 2) : MvPolynomial (Fin d) ℝ)) = C (‖u‖ ^ 2) := by
      rw [← map_sum, EuclideanSpace.real_norm_sq_eq]
    simp_rw [show ∀ i : Fin d, C ((a * (a - 1 : ℝ)) * u i ^ 2) * linearFormPoly u ^ (a - 2) *
        sqNormPoly d ^ b = C (u i ^ 2) * (C ((a : ℝ) * (a - 1)) * linearFormPoly u ^ (a - 2) *
          sqNormPoly d ^ b) from fun _ => by rw [map_mul]; ring, ← Finset.sum_mul, hsumC]
    simp only [map_mul]
    ring
  have h2 : (∑ i : Fin d, C (2 * (a : ℝ) * b) * (C (u i) * X i) * linearFormPoly u ^ (a - 1) *
      sqNormPoly d ^ (b - 1)) =
      C (2 * (a : ℝ) * b) * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1) := by
    simp_rw [show ∀ i : Fin d, C (2 * (a : ℝ) * b) * (C (u i) * X i) *
        linearFormPoly u ^ (a - 1) * sqNormPoly d ^ (b - 1) = (C (u i) * X i) *
        (C (2 * (a : ℝ) * b) * linearFormPoly u ^ (a - 1) * sqNormPoly d ^ (b - 1)) from
        fun _ => by ring, ← Finset.sum_mul]
    cases a with
    | zero => simp
    | succ a =>
      change linearFormPoly u * _ = _
      rw [Nat.add_sub_cancel, show linearFormPoly u * (C (2 * ((a + 1 : ℕ) : ℝ) * b) *
        linearFormPoly u ^ a * sqNormPoly d ^ (b - 1)) = C (2 * ((a + 1 : ℕ) : ℝ) * b) *
        (linearFormPoly u ^ a * linearFormPoly u) * sqNormPoly d ^ (b - 1) by ring, ← pow_succ]
  have h3 : (∑ _i : Fin d, C (2 * (b : ℝ)) * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1)) =
      C (2 * (b : ℝ) * d) * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← map_natCast (C : ℝ →+* MvPolynomial (Fin d) ℝ), ← mul_assoc (C (d : ℝ)),
      ← mul_assoc (C (d : ℝ)), ← map_mul]
    congr 3
    ring
  have h4 : (∑ i : Fin d, C (4 * (b : ℝ) * (b - 1)) * X i ^ 2 * linearFormPoly u ^ a *
      sqNormPoly d ^ (b - 2)) =
      C (4 * (b : ℝ) * (b - 1)) * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1) := by
    simp_rw [show ∀ i : Fin d, C (4 * (b : ℝ) * (b - 1)) * X i ^ 2 * linearFormPoly u ^ a *
        sqNormPoly d ^ (b - 2) = X i ^ 2 * (C (4 * (b : ℝ) * (b - 1)) *
        linearFormPoly u ^ a * sqNormPoly d ^ (b - 2)) from fun _ => by ring, ← Finset.sum_mul]
    rcases b with _ | _ | b
    · simp
    · simp
    · change sqNormPoly d * _ = _
      rw [show b + 1 + 1 - 2 = b by omega, show b + 1 + 1 - 1 = b + 1 by omega]
      rw [show sqNormPoly d * (C (4 * ((b + 2 : ℕ) : ℝ) * (((b + 2 : ℕ) : ℝ) - 1)) *
          linearFormPoly u ^ a * sqNormPoly d ^ b) =
        C (4 * ((b + 2 : ℕ) : ℝ) * (((b + 2 : ℕ) : ℝ) - 1)) * linearFormPoly u ^ a *
          (sqNormPoly d ^ b * sqNormPoly d) by ring, ← pow_succ]
  rw [h1, h2, h3, h4, add_assoc]
  congr 1
  simp only [← add_mul, ← map_add]
  congr 3
  ring

private theorem laplacian_zonalHarmonicPoly {d m : ℕ} (hd : 0 < d)
    (u : EuclideanSpace ℝ (Fin d)) : IsHarmonic (zonalHarmonicPoly m u) := by
  let t₁ : ℕ → MvPolynomial (Fin d) ℝ := fun j =>
    if j < m / 2 then
      C (zonalCoeff d m j * ((m - 2 * j : ℕ) : ℝ) * ((m - 2 * j - 1 : ℕ) : ℝ) *
          (‖u‖ ^ 2) ^ (j + 1)) *
        linearFormPoly u ^ (m - 2 * (j + 1)) * sqNormPoly d ^ j
    else 0
  let t₂ : ℕ → MvPolynomial (Fin d) ℝ := fun j =>
    if j = 0 then 0
    else
      C (zonalCoeff d m j * 2 * (j : ℝ) * ((d : ℝ) + 2 * m - 2 * j - 2) * (‖u‖ ^ 2) ^ j) *
        linearFormPoly u ^ (m - 2 * j) * sqNormPoly d ^ (j - 1)
  have hlapC : ∀ c : ℝ, ∀ P : MvPolynomial (Fin d) ℝ,
      laplacian (C c * P) = C c * laplacian P := fun c P => by
    simp only [laplacian, MvPolynomial.pderiv_C_mul, Finset.mul_sum]
  have hsum_term : ∀ j ∈ Finset.range (m / 2 + 1),
      laplacian (C (zonalCoeff d m j * (‖u‖ ^ 2) ^ j) * linearFormPoly u ^ (m - 2 * j) *
        sqNormPoly d ^ j) = t₁ j + t₂ j := fun j hj => by
    have hjm : 2 * j ≤ m := by rw [Finset.mem_range] at hj; omega
    rw [mul_assoc (C _), hlapC, laplacian_linearForm_mul_sqNorm, mul_add]
    congr 1
    · by_cases hjlt : j < m / 2
      · have hsub1 : ((m - 2 * j : ℕ) : ℝ) - 1 = ((m - 2 * j - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ m - 2 * j), Nat.cast_one]
        simp only [t₁, hjlt, ↓reduceIte, show m - 2 * j - 2 = m - 2 * (j + 1) by omega]
        rw [hsub1, ← mul_assoc (C _), ← mul_assoc (C _), ← map_mul]
        congr 3
        rw [pow_succ]
        ring
      · have h0 : ((m - 2 * j : ℕ) : ℝ) * (((m - 2 * j : ℕ) : ℝ) - 1) = 0 := by
          rcases (by omega : m - 2 * j = 0 ∨ m - 2 * j = 1) with h | h <;> rw [h] <;> norm_num
        simp [t₁, hjlt, h0]
    · by_cases hj0 : j = 0
      · subst hj0
        simp [t₂]
      · have hconst : (d : ℝ) + 2 * ((m - 2 * j : ℕ) : ℝ) + 2 * j - 2 =
            (d : ℝ) + 2 * m - 2 * j - 2 := by
          rw [Nat.cast_sub hjm, Nat.cast_mul, Nat.cast_ofNat]
          ring
        simp only [t₂, hj0, ↓reduceIte]
        rw [hconst, ← mul_assoc (C _), ← mul_assoc (C _), ← map_mul]
        congr 3
        ring
  have hcancel : ∀ j ∈ Finset.range (m / 2), t₁ j + t₂ (j + 1) = 0 := fun j hj => by
    rw [Finset.mem_range] at hj
    have hj2 : 2 * j + 2 ≤ m := by omega
    have hpos : (0 : ℝ) < (d : ℝ) + 2 * m - 2 * j - 4 := by cast_linarith [hd, hj2]
    have hden : 2 * ((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * m - 2 * j - 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero j))) hpos.ne'
    have hsub : (d : ℝ) + 2 * m - 2 * ((j + 1 : ℕ) : ℝ) - 2 = (d : ℝ) + 2 * m - 2 * j - 4 := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    simp only [t₁, hj, ↓reduceIte, t₂, Nat.succ_ne_zero, hsub, zonalCoeff, Nat.add_sub_cancel,
      mul_assoc (C _)]
    rw [← add_mul, ← map_add]
    have h0 : zonalCoeff d m j * ((m - 2 * j : ℕ) : ℝ) * ((m - 2 * j - 1 : ℕ) : ℝ) *
          (‖u‖ ^ 2) ^ (j + 1) +
        -(((m - 2 * j : ℕ) : ℝ) * ((m - 2 * j - 1 : ℕ) : ℝ)) /
            (2 * ((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * m - 2 * j - 4)) *
          zonalCoeff d m j * 2 * ((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * m - 2 * j - 4) *
          (‖u‖ ^ 2) ^ (j + 1) = 0 := by
      field_simp
      ring
    rw [h0, map_zero, zero_mul]
  rw [IsHarmonic, zonalHarmonicPoly]
  change (∑ i : Fin d, pderiv i (pderiv i (∑ j ∈ Finset.range (m / 2 + 1), _))) = 0
  simp only [map_sum]
  rw [Finset.sum_comm]
  change (∑ j ∈ Finset.range (m / 2 + 1), laplacian _) = 0
  rw [Finset.sum_congr rfl hsum_term, Finset.sum_add_distrib, Finset.sum_range_succ t₁,
    Finset.sum_range_succ' t₂]
  simp only [t₁, lt_self_iff_false, ↓reduceIte, t₂, add_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero hcancel

private theorem sphericalZonalCoeff_step (d m : ℕ) :
    sphericalZonalCoeff d (2 * (m + 1)) 1 =
      (((2 * m + 1 : ℕ) : ℝ) / ((d : ℝ) + 2 * (m : ℝ))) *
        sphericalZonalCoeff d (2 * m) 1 := by
  simp only [sphericalZonalCoeff, even_two, Even.mul_right, ↓reduceIte, one_pow, one_mul,
    Nat.mul_div_right _ zero_lt_two, Finset.prod_range_succ, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, div_mul_div_comm]
  congr 1 <;> ring

private theorem zonalCoeff_sphericalZonalCoeff_eq_ratio {d k : ℕ} (hd : 0 < d) (hk : 1 ≤ k) :
    ∀ j : ℕ, j ≤ k →
      (∏ s ∈ Finset.range (2 * k - 1), ((d : ℝ) + 2 * (s : ℝ))) *
          (zonalCoeff d (2 * k) j * sphericalZonalCoeff d (2 * (k - j)) 1) =
        (∏ i ∈ Finset.range k, ((2 * i + 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          (∏ s ∈ Finset.range (k - 1), ((d : ℝ) + 2 * ((k - j : ℕ) : ℝ) + 2 * (s : ℝ)))
  | 0, _ => by
    have h2k : 2 * k - 1 = k + (k - 1) := by omega
    have hprod_split : (∏ s ∈ Finset.range (2 * k - 1), ((d : ℝ) + 2 * (s : ℝ))) =
        (∏ s ∈ Finset.range k, ((d : ℝ) + 2 * (s : ℝ))) *
          (∏ s ∈ Finset.range (k - 1), ((d : ℝ) + 2 * ((k : ℝ)) + 2 * (s : ℝ))) := by
      rw [h2k, Finset.prod_range_add]
      exact congrArg _ (Finset.prod_congr rfl fun s _ => by rw [Nat.cast_add]; ring)
    have hden : (∏ s ∈ Finset.range k, ((d : ℝ) + 2 * (s : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun s _ => by positivity
    simp only [Nat.sub_zero, zonalCoeff, one_mul, sphericalZonalCoeff, even_two, Even.mul_right,
      ↓reduceIte, one_pow, Nat.mul_div_right _ zero_lt_two, pow_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hprod_split]
    field_simp
  | j + 1, hjk => by
    have ih := zonalCoeff_sphericalZonalCoeff_eq_ratio hd hk j (by omega)
    have hj_lt : j < k := by omega
    have hn_ne : ((2 * (k - (j + 1)) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hd_ne : (d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hsph_inv : sphericalZonalCoeff d (2 * (k - (j + 1))) 1 =
        (((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ)) / ((2 * (k - (j + 1)) + 1 : ℕ) : ℝ)) *
          sphericalZonalCoeff d (2 * (k - j)) 1 := by
      have hstep := sphericalZonalCoeff_step d (k - (j + 1))
      rw [show k - (j + 1) + 1 = k - j by omega] at hstep
      rw [hstep]
      field_simp
    have h4k_pos : (0 : ℝ) < (d : ℝ) + 2 * (2 * k : ℕ) - 2 * j - 4 := by
      have hm4 : 2 * j + 4 ≤ 2 * (2 * k) := by omega
      cast_linarith [hd, hm4]
    have hzc_den : 2 * ((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * (2 * k : ℕ) - 2 * j - 4) ≠ 0 := by
      positivity
    have hfac_ne : (((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * (2 * k : ℕ) - 2 * j - 4)) ≠ 0 := by
      positivity
    have h2kj1 : (2 * k - 2 * j - 1 : ℕ) = 2 * (k - (j + 1)) + 1 := by omega
    have h2kj : ((2 * k - 2 * j : ℕ) : ℝ) = 2 * ((k - j : ℕ) : ℝ) := by
      rw [show 2 * k - 2 * j = 2 * (k - j) from (Nat.mul_sub 2 k j).symm, Nat.cast_mul,
        Nat.cast_ofNat]
    have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose k (j + 1) : ℝ) =
        ((k - j : ℕ) : ℝ) * (Nat.choose k j : ℝ) := by
      exact_mod_cast (mul_comm (k.choose (j + 1)) (j + 1) ▸
        mul_comm (k.choose j) (k - j) ▸ Nat.choose_succ_right_eq k j)
    have hshift :
        ((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ)) *
            (∏ s ∈ Finset.range (k - 1), ((d : ℝ) + 2 * ((k - j : ℕ) : ℝ) + 2 * (s : ℝ))) =
          ((d : ℝ) + 2 * (2 * k : ℕ) - 2 * j - 4) *
            (∏ s ∈ Finset.range (k - 1),
              ((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ) + 2 * (s : ℝ))) := by
      rcases k with _ | k
      · omega
      · simp only [Nat.add_sub_cancel]
        have hprod_l :
            ((d : ℝ) + 2 * ((k + 1 - (j + 1) : ℕ) : ℝ)) *
                (∏ s ∈ Finset.range k, ((d : ℝ) + 2 * ((k + 1 - j : ℕ) : ℝ) + 2 * (s : ℝ))) =
              ∏ s ∈ Finset.range (k + 1),
                ((d : ℝ) + 2 * ((k + 1 - (j + 1) : ℕ) : ℝ) + 2 * (s : ℝ)) := by
          rw [Finset.prod_range_succ', Nat.cast_zero, mul_zero, add_zero, mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [Nat.cast_sub hjk, Nat.cast_sub hj_lt.le]
          push_cast; ring
        rw [hprod_l, Finset.prod_range_succ, mul_comm]
        congr 1
        rw [Nat.cast_sub hjk]
        push_cast; ring
    refine mul_right_cancel₀ hfac_ne ?_
    have hlhs : (∏ s ∈ Finset.range (2 * k - 1), ((d : ℝ) + 2 * (s : ℝ))) *
          (zonalCoeff d (2 * k) (j + 1) * sphericalZonalCoeff d (2 * (k - (j + 1))) 1) *
          (((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * (2 * k : ℕ) - 2 * j - 4)) =
        -((k - j : ℕ) : ℝ) * ((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ)) *
          ((∏ s ∈ Finset.range (2 * k - 1), ((d : ℝ) + 2 * (s : ℝ))) *
            (zonalCoeff d (2 * k) j * sphericalZonalCoeff d (2 * (k - j)) 1)) := by
      rw [zonalCoeff, hsph_inv, h2kj1, h2kj]
      field_simp
    rw [hlhs, ih]
    calc
      -((k - j : ℕ) : ℝ) * ((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ)) *
          ((∏ i ∈ Finset.range k, ((2 * i + 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ j *
            (Nat.choose k j : ℝ) *
            (∏ s ∈ Finset.range (k - 1), ((d : ℝ) + 2 * ((k - j : ℕ) : ℝ) + 2 * (s : ℝ))))
          = (∏ i ∈ Finset.range k, ((2 * i + 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ (j + 1) *
              (((k - j : ℕ) : ℝ) * (Nat.choose k j : ℝ)) *
              (((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ)) *
                (∏ s ∈ Finset.range (k - 1),
                  ((d : ℝ) + 2 * ((k - j : ℕ) : ℝ) + 2 * (s : ℝ)))) := by
            rw [pow_succ]; ring
      _ = _ := by rw [← hch, hshift]; ring

private theorem zonal_moment_identity {d k : ℕ} (hd : 0 < d) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1),
      zonalCoeff d (2 * k) j * sphericalZonalCoeff d (2 * (k - j)) 1 = 0 := by
  have hden : (∏ s ∈ Finset.range (2 * k - 1), ((d : ℝ) + 2 * (s : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun s _ => by positivity
  refine mul_left_cancel₀ hden ?_
  rw [mul_zero, Finset.mul_sum]
  have hterm : ∑ j ∈ Finset.range (k + 1),
      (∏ s ∈ Finset.range (2 * k - 1), ((d : ℝ) + 2 * (s : ℝ))) *
        (zonalCoeff d (2 * k) j * sphericalZonalCoeff d (2 * (k - j)) 1) =
      (∏ i ∈ Finset.range k, ((2 * i + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          (∏ s ∈ Finset.range (k - 1), ((d : ℝ) + 2 * ((k : ℝ) - j) + 2 * (s : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [zonalCoeff_sphericalZonalCoeff_eq_ratio hd hk j hjk, Nat.cast_sub hjk]
    ring
  rw [hterm]
  let P : Polynomial ℝ := ∏ s ∈ Finset.range (k - 1),
    (Polynomial.C ((d : ℝ) + 2 * (s : ℝ)) + Polynomial.C 2 * Polynomial.X)
  have hdeg : P.natDegree < k := by
    have hle : P.natDegree ≤ ∑ _s ∈ Finset.range (k - 1), 1 :=
      (Polynomial.natDegree_prod_le _ _).trans <| Finset.sum_le_sum fun s _ =>
        Polynomial.natDegree_add_le_of_degree_le
          ((Polynomial.natDegree_C _).trans_le (Nat.zero_le 1))
          (by simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le (2 : ℝ) 1)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hle
    omega
  have hfwd : (_root_.fwdDiff (1 : ℝ))^[k] P.eval 0 = 0 := by
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg, Pi.zero_apply]
  rw [fwdDiff_iter_eq_sum_shift] at hfwd
  have hsum0 : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
      (∏ s ∈ Finset.range (k - 1), ((d : ℝ) + 2 * ((k : ℝ) - j) + 2 * (s : ℝ))) = 0 := by
    have hev : ∀ x : ℝ, P.eval x =
        ∏ s ∈ Finset.range (k - 1), ((d : ℝ) + 2 * x + 2 * (s : ℝ)) := fun x => by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X]
      exact Finset.prod_congr rfl fun s _ => by ring
    simp_rw [← hev]
    rw [← Finset.sum_range_reflect (fun j => (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
      P.eval ((k : ℝ) - j)) (k + 1)]
    rw [← hfwd]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp only [Nat.add_sub_cancel, Nat.choose_symm hjk, Nat.cast_sub hjk, zsmul_eq_mul,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, nsmul_eq_mul,
      zero_add, mul_one]
    congr 2; ring
  rw [hsum0, mul_zero]

private theorem eval_zonalHarmonicPoly {d m : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    eval v.ofLp (zonalHarmonicPoly m u) =
      ∑ j ∈ Finset.range (m / 2 + 1),
        zonalCoeff d m j * (‖u‖ ^ 2) ^ j * (‖v‖ ^ 2) ^ j * inner ℝ u v ^ (m - 2 * j) := by
  simp only [zonalHarmonicPoly, map_sum, map_mul, map_pow, eval_C, eval_linearFormPoly,
    eval_sqNormPoly]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem sphericalZonalCoeff_scale (d m : ℕ) (r : ℝ) :
    sphericalZonalCoeff d m r = r ^ m * sphericalZonalCoeff d m 1 := by
  by_cases hev : Even m <;> simp [sphericalZonalCoeff, hev, mul_div_assoc]

private theorem zonalMoments_step {d m : ℕ} (hd : 0 < d) (hm1 : 1 ≤ m)
    {X : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hsph : ∀ v ∈ X, ‖v‖ = r)
    (u : EuclideanSpace ℝ (Fin d))
    (hvan : ∑ v ∈ X, eval v.ofLp (zonalHarmonicPoly m u) = 0)
    (hprev : ∀ j ∈ Finset.range (m / 2),
      ∑ v ∈ X, inner ℝ u v ^ (m - 2 * (j + 1)) =
        sphericalZonalCoeff d (m - 2 * (j + 1)) r * X.card * ‖u‖ ^ (m - 2 * (j + 1))) :
    ∑ v ∈ X, inner ℝ u v ^ m = sphericalZonalCoeff d m r * X.card * ‖u‖ ^ m := by
  simp_rw [eval_zonalHarmonicPoly] at hvan
  rw [Finset.sum_comm] at hvan
  have hterm : ∀ j ∈ Finset.range (m / 2 + 1),
      (∑ v ∈ X, zonalCoeff d m j * (‖u‖ ^ 2) ^ j * (‖v‖ ^ 2) ^ j * inner ℝ u v ^ (m - 2 * j)) =
        zonalCoeff d m j * (‖u‖ ^ 2) ^ j * (r ^ 2) ^ j *
          ∑ v ∈ X, inner ℝ u v ^ (m - 2 * j) := fun j _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv => by rw [hsph v hv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ'] at hvan
  simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, mul_one, show zonalCoeff d m 0 = 1 from rfl,
    one_mul] at hvan
  have hbase_rem : ∑ j ∈ Finset.range (m / 2),
      zonalCoeff d m (j + 1) * (‖u‖ ^ 2) ^ (j + 1) * (r ^ 2) ^ (j + 1) *
        (∑ v ∈ X, inner ℝ u v ^ (m - 2 * (j + 1))) =
      ∑ j ∈ Finset.range (m / 2),
        zonalCoeff d m (j + 1) * sphericalZonalCoeff d (m - 2 * (j + 1)) 1 *
          ((X.card : ℝ) * (r * ‖u‖) ^ m) :=
    Finset.sum_congr rfl fun j hj => by
      have hjlt : 2 * (j + 1) ≤ m := by rw [Finset.mem_range] at hj; omega
      rw [hprev j hj, sphericalZonalCoeff_scale]
      have hpow : (‖u‖ ^ 2) ^ (j + 1) * (r ^ 2) ^ (j + 1) *
          (r ^ (m - 2 * (j + 1)) * ‖u‖ ^ (m - 2 * (j + 1))) = (r * ‖u‖) ^ m := by
        rw [← pow_mul, ← pow_mul]
        calc
          ‖u‖ ^ (2 * (j + 1)) * r ^ (2 * (j + 1)) *
                (r ^ (m - 2 * (j + 1)) * ‖u‖ ^ (m - 2 * (j + 1)))
              = (r ^ (2 * (j + 1)) * r ^ (m - 2 * (j + 1))) *
                  (‖u‖ ^ (2 * (j + 1)) * ‖u‖ ^ (m - 2 * (j + 1))) := by ring
          _ = (r * ‖u‖) ^ m := by
            rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hjlt, ← mul_pow]
      calc
        zonalCoeff d m (j + 1) * (‖u‖ ^ 2) ^ (j + 1) * (r ^ 2) ^ (j + 1) *
            (r ^ (m - 2 * (j + 1)) * sphericalZonalCoeff d (m - 2 * (j + 1)) 1 * X.card *
              ‖u‖ ^ (m - 2 * (j + 1)))
            = zonalCoeff d m (j + 1) * sphericalZonalCoeff d (m - 2 * (j + 1)) 1 *
                ((X.card : ℝ) * ((‖u‖ ^ 2) ^ (j + 1) * (r ^ 2) ^ (j + 1) *
                  (r ^ (m - 2 * (j + 1)) * ‖u‖ ^ (m - 2 * (j + 1))))) := by ring
        _ = _ := by rw [hpow]
  rw [hbase_rem] at hvan
  by_cases hev : Even m
  · obtain ⟨k, rfl⟩ := hev
    rw [← two_mul] at hvan ⊢
    have hk : 1 ≤ k := by omega
    have hid := zonal_moment_identity hd hk
    rw [Finset.sum_range_succ', show zonalCoeff d (2 * k) 0 = 1 from rfl, one_mul,
      Nat.sub_zero] at hid
    have htail : ∑ j ∈ Finset.range k,
        zonalCoeff d (2 * k) (j + 1) * sphericalZonalCoeff d (2 * k - 2 * (j + 1)) 1 *
          ((X.card : ℝ) * (r * ‖u‖) ^ (2 * k)) =
        -(sphericalZonalCoeff d (2 * k) 1 * ((X.card : ℝ) * (r * ‖u‖) ^ (2 * k))) := by
      rw [← Finset.sum_mul, Finset.sum_congr rfl fun j _ =>
        by rw [← Nat.mul_sub 2 k (j + 1)], eq_neg_iff_add_eq_zero.2 hid]
      ring
    rw [show (2 * k) / 2 = k by omega, htail] at hvan
    rw [sphericalZonalCoeff_scale]
    rw [mul_pow] at hvan
    linarith
  · have hzero : (∑ j ∈ Finset.range (m / 2),
        zonalCoeff d m (j + 1) * sphericalZonalCoeff d (m - 2 * (j + 1)) 1 *
          ((X.card : ℝ) * (r * ‖u‖) ^ m)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hjm : 2 * (j + 1) ≤ m := by rw [Finset.mem_range] at hj; omega
        have hne_ev : ¬ Even (m - 2 * (j + 1)) := fun ⟨a, ha⟩ => hev ⟨a + (j + 1), by omega⟩
        simp [sphericalZonalCoeff, hne_ev]
    rw [hzero, zero_add] at hvan
    simp [sphericalZonalCoeff, hev, hvan]

private theorem zonalMoments_of_isSphericalDesign {d t : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : IsSphericalDesign X t)
    {r : ℝ} (hr : 0 < r) (hsph : ∀ v ∈ X, ‖v‖ = r) :
    ∀ m : ℕ, m ≤ t → ∀ u : EuclideanSpace ℝ (Fin d),
      ∑ v ∈ X, inner ℝ u v ^ m = sphericalZonalCoeff d m r * X.card * ‖u‖ ^ m := by
  intro m hm u
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
    · simp [sphericalZonalCoeff]
    · have hd : 0 < d := zero_lt_dim_of_on_sphere hX.1 ⟨r, hr, hsph⟩
      exact zonalMoments_step hd hm1 hsph u
        (hX.2.2 m hm1 hm (zonalHarmonicPoly m u) (zonalHarmonicPoly_isHomogeneous m u)
          (laplacian_zonalHarmonicPoly hd u))
        fun j hj => ih (m - 2 * (j + 1)) (by omega) (by omega) u

end ZonalForward

section MainEquivalence

/-- Zonal-moment characterization of `IsSphericalDesign` (cf. [DelsarteGoethalsSeidel1977]):
a finite nonempty subset `X` on a positive-radius sphere of radius `r` in `ℝ^d` satisfies
`IsSphericalDesign X t` if and only if every `m ≤ t` satisfies the isotropic moment identity
`∑ v ∈ X, ⟪u, v⟫^m = sphericalZonalCoeff d m r * |X| * ‖u‖^m` for all `u`. -/
theorem isSphericalDesign_iff_zonalMoments {d t : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hne : X.Nonempty)
    {r : ℝ} (hr : 0 < r) (hsph : ∀ v ∈ X, ‖v‖ = r) :
    IsSphericalDesign X t ↔
      ∀ m : ℕ, m ≤ t → ∀ u : EuclideanSpace ℝ (Fin d),
        ∑ v ∈ X, inner ℝ u v ^ m = sphericalZonalCoeff d m r * X.card * ‖u‖ ^ m :=
  ⟨fun hX => zonalMoments_of_isSphericalDesign hX hr hsph,
   fun hmom => isSphericalDesign_of_even_zonalMoments hne hr hsph
     (fun m => sphericalZonalCoeff d m r * X.card) fun m _ hmt u => by
       rw [hmom m hmt u]
       by_cases hev : Even m <;> simp [sphericalZonalCoeff, hev]⟩

end MainEquivalence

end Cslib.ForMathlib.SphericalDesign
