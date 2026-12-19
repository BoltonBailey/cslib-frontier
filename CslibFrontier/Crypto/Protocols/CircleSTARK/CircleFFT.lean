/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.CircleSTARK.TwinCoset
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Tactic.NatDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Circle Polynomial Space `ℒ_N(F)` and Circle FFT over Twin-Coset Domains

This module formalizes the circle coordinate ring `CirclePoly F ≃ F[x, y] / (x² + y² - 1)`,
its integral-domain and circle root-counting properties, the Riemann–Roch and FFT spaces
`circleRRSpace` / `circleFFTSpace`, the univariate and bivariate Circle FFT basis reconstructions
`fftPolyX` / `fftCirclePoly`, and the computable forward/inverse butterfly transforms
`circleFFTX` / `circleIFFTX` and `circleFFT` / `circleIFFT` establishing an exact linear
interpolation bijection on every twin-coset domain ([HabockLevitPapini2024], locator not verified).

## Main definitions

* `Cslib.Crypto.Protocols.CircleSTARK.CirclePoly`: elements `f₀(x) + y · f₁(x)` of the coordinate
  ring `F[x, y] / (x² + y² - 1)`, equipped with `CommRing`, `Algebra F`, `eval`, `evalHom`,
  `conj`, `normPoly`, and the exact quotient isomorphism `CirclePoly.quotientRingEquiv`.
* `Cslib.Crypto.Protocols.CircleSTARK.circleFFTSpace`: the `2 * k`-dimensional FFT space
  `{f₀(x) + y · f₁(x) | deg f₀ < k ∧ deg f₁ < k}`.
* `Cslib.Crypto.Protocols.CircleSTARK.circleRRSpace`: the `(2 * d + 1)`-dimensional Riemann–Roch
  space `{f₀(x) + y · f₁(x) | deg f₀ ≤ d ∧ deg f₁ < d}` of total degree `≤ d`.
* `Cslib.Crypto.Protocols.CircleSTARK.fftPolyX`,
  `Cslib.Crypto.Protocols.CircleSTARK.fftCirclePoly`: recursive Circle FFT basis reconstructions
  (`1, y, x, xy, 2x² - 1, ...`).
* `Cslib.Crypto.Protocols.CircleSTARK.circleFFTX`,
  `Cslib.Crypto.Protocols.CircleSTARK.circleIFFTX`,
  `Cslib.Crypto.Protocols.CircleSTARK.circleFFT`,
  `Cslib.Crypto.Protocols.CircleSTARK.circleIFFT`: computable butterfly evaluation and inverse
  interpolation transforms on any twin-coset `TwinCoset F n`.
* `Cslib.Crypto.Protocols.CircleSTARK.circleFFTEquiv`,
  `Cslib.Crypto.Protocols.CircleSTARK.circleEvalEquiv`: linear equivalences identifying FFT
  coefficients, `circleFFTSpace F (2 ^ n)`, and evaluations on `TwinCoset F n`.

## Main results

* `Cslib.Crypto.Protocols.CircleSTARK.CirclePoly.ker_ofMvPoly`,
  `Cslib.Crypto.Protocols.CircleSTARK.CirclePoly.quotientRingEquiv`: exact ring isomorphism
  `MvPolynomial (Fin 2) F ⧸ Ideal.span {X 0 ^ 2 + X 1 ^ 2 - 1} ≃+* CirclePoly F`.
* `Cslib.Crypto.Protocols.CircleSTARK.CirclePoly.normPoly_eq_zero_iff`,
  `Cslib.Crypto.Protocols.CircleSTARK.CirclePoly.mul_eq_zero_iff`: `CirclePoly F` is an integral
  domain whenever `(2 : F) ≠ 0`.
* `Cslib.Crypto.Protocols.CircleSTARK.CirclePoly.card_roots_le_natDegree_normPoly`,
  `Cslib.Crypto.Protocols.CircleSTARK.CirclePoly.card_roots_le_of_degree_lt`: any nonzero circle
  polynomial with `deg f₀ < d, deg f₁ < d` (or `deg f₀ ≤ d, deg f₁ < d`) has at most `2 * d` roots
  on `CirclePoint F`.
* `Cslib.Crypto.Protocols.CircleSTARK.circleFFTX_eq_eval`,
  `Cslib.Crypto.Protocols.CircleSTARK.circleIFFTX_circleFFTX`,
  `Cslib.Crypto.Protocols.CircleSTARK.circleFFTX_circleIFFTX`: exactness and invertibility of the
  `x`-domain butterfly FFT.
* `Cslib.Crypto.Protocols.CircleSTARK.circleFFT_eq_eval`,
  `Cslib.Crypto.Protocols.CircleSTARK.circleIFFT_circleFFT`,
  `Cslib.Crypto.Protocols.CircleSTARK.circleFFT_circleIFFT`: exactness and invertibility of the
  full Circle FFT on every twin-coset domain `D`.

## References

* [U. Haböck, D. Levit, S. Papini, *Circle STARKs*][HabockLevitPapini2024] (IACR Cryptology
  ePrint Archive, Paper 2024/278, locator not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.CircleSTARK

open Polynomial Finset

/-! ### Section 1: Circle Coordinate Ring `CirclePoly F ≃ F[x, y] / (x² + y² - 1)` -/

/-- An element `evenY(x) + y · oddY(x)` of the circle coordinate ring `F[x, y] / (x² + y² - 1)`
([HabockLevitPapini2024], locator not verified). -/
@[ext]
structure CirclePoly (F : Type*) [CommRing F] where
  /-- The `y`-even component `f₀(x) ∈ F[X]`. -/
  evenY : F[X]
  /-- The `y`-odd component `f₁(x) ∈ F[X]`. -/
  oddY : F[X]

namespace CirclePoly

noncomputable section CommRing

variable {F : Type*} [CommRing F]

instance : Zero (CirclePoly F) where
  zero := ⟨0, 0⟩

instance : One (CirclePoly F) where
  one := ⟨1, 0⟩

instance : Add (CirclePoly F) where
  add f g := ⟨f.evenY + g.evenY, f.oddY + g.oddY⟩

instance : Neg (CirclePoly F) where
  neg f := ⟨-f.evenY, -f.oddY⟩

instance : Sub (CirclePoly F) where
  sub f g := ⟨f.evenY - g.evenY, f.oddY - g.oddY⟩

instance : Mul (CirclePoly F) where
  mul f g :=
    ⟨f.evenY * g.evenY + (1 - Polynomial.X ^ 2) * f.oddY * g.oddY,
      f.evenY * g.oddY + f.oddY * g.evenY⟩

instance : NatCast (CirclePoly F) where
  natCast n := ⟨n, 0⟩

instance : IntCast (CirclePoly F) where
  intCast z := ⟨z, 0⟩

@[simp, scoped grind =]
theorem zero_evenY : (0 : CirclePoly F).evenY = 0 := rfl

@[simp, scoped grind =]
theorem zero_oddY : (0 : CirclePoly F).oddY = 0 := rfl

@[simp, scoped grind =]
theorem one_evenY : (1 : CirclePoly F).evenY = 1 := rfl

@[simp, scoped grind =]
theorem one_oddY : (1 : CirclePoly F).oddY = 0 := rfl

@[simp, scoped grind =]
theorem add_evenY (f g : CirclePoly F) : (f + g).evenY = f.evenY + g.evenY := rfl

@[simp, scoped grind =]
theorem add_oddY (f g : CirclePoly F) : (f + g).oddY = f.oddY + g.oddY := rfl

@[simp, scoped grind =]
theorem neg_evenY (f : CirclePoly F) : (-f).evenY = -f.evenY := rfl

@[simp, scoped grind =]
theorem neg_oddY (f : CirclePoly F) : (-f).oddY = -f.oddY := rfl

@[simp, scoped grind =]
theorem sub_evenY (f g : CirclePoly F) : (f - g).evenY = f.evenY - g.evenY := rfl

@[simp, scoped grind =]
theorem sub_oddY (f g : CirclePoly F) : (f - g).oddY = f.oddY - g.oddY := rfl

@[simp, scoped grind =]
theorem mul_evenY (f g : CirclePoly F) :
    (f * g).evenY = f.evenY * g.evenY + (1 - Polynomial.X ^ 2) * f.oddY * g.oddY := rfl

@[simp, scoped grind =]
theorem mul_oddY (f g : CirclePoly F) :
    (f * g).oddY = f.evenY * g.oddY + f.oddY * g.evenY := rfl

instance : CommRing (CirclePoly F) where
  add_assoc a b c := by apply CirclePoly.ext <;> simp only [add_evenY, add_oddY] <;> ring
  zero_add a := by
    apply CirclePoly.ext <;> simp only [add_evenY, add_oddY, zero_evenY, zero_oddY] <;> ring
  add_zero a := by
    apply CirclePoly.ext <;> simp only [add_evenY, add_oddY, zero_evenY, zero_oddY] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    apply CirclePoly.ext <;>
      simp only [add_evenY, add_oddY, neg_evenY, neg_oddY, zero_evenY, zero_oddY] <;> ring
  add_comm a b := by apply CirclePoly.ext <;> simp only [add_evenY, add_oddY] <;> ring
  sub_eq_add_neg a b := by
    apply CirclePoly.ext <;>
      simp only [sub_evenY, sub_oddY, add_evenY, add_oddY, neg_evenY, neg_oddY] <;> ring
  mul_assoc a b c := by apply CirclePoly.ext <;> simp only [mul_evenY, mul_oddY] <;> ring
  zero_mul a := by
    apply CirclePoly.ext <;> simp only [mul_evenY, mul_oddY, zero_evenY, zero_oddY] <;> ring
  mul_zero a := by
    apply CirclePoly.ext <;> simp only [mul_evenY, mul_oddY, zero_evenY, zero_oddY] <;> ring
  one_mul a := by
    apply CirclePoly.ext <;> simp only [mul_evenY, mul_oddY, one_evenY, one_oddY] <;> ring
  mul_one a := by
    apply CirclePoly.ext <;> simp only [mul_evenY, mul_oddY, one_evenY, one_oddY] <;> ring
  left_distrib a b c := by
    apply CirclePoly.ext <;> simp only [mul_evenY, mul_oddY, add_evenY, add_oddY] <;> ring
  right_distrib a b c := by
    apply CirclePoly.ext <;> simp only [mul_evenY, mul_oddY, add_evenY, add_oddY] <;> ring
  mul_comm a b := by apply CirclePoly.ext <;> simp only [mul_evenY, mul_oddY] <;> ring
  natCast_zero := by apply CirclePoly.ext <;> simp [NatCast.natCast]
  natCast_succ n := by apply CirclePoly.ext <;> simp [NatCast.natCast]
  intCast_ofNat n := by
    apply CirclePoly.ext
    · exact Int.cast_natCast n
    · rfl
  intCast_negSucc n := by
    apply CirclePoly.ext
    · exact Int.cast_negSucc n
    · change (0 : F[X]) = -0; simp

/-- Embed a univariate polynomial `p(x) ∈ F[X]` into `CirclePoly F` as `(p, 0)`. -/
def ofPolyX (p : F[X]) : CirclePoly F :=
  ⟨p, 0⟩

/-- `ofPolyX` bundled as a ring homomorphism `F[X] →+* CirclePoly F`. -/
def ofPolyXHom : F[X] →+* CirclePoly F where
  toFun := ofPolyX
  map_one' := rfl
  map_mul' p q := by ext <;> simp [ofPolyX]
  map_zero' := rfl
  map_add' p q := by ext <;> simp [ofPolyX]

/-- Scalar embedding `F → CirclePoly F`. -/
def C (a : F) : CirclePoly F :=
  ⟨Polynomial.C a, 0⟩

/-- `CirclePoly F` as an `F`-algebra via `a ↦ (C a, 0)`. -/
instance : Algebra F (CirclePoly F) where
  algebraMap := ofPolyXHom.comp Polynomial.C
  smul a f := ⟨Polynomial.C a * f.evenY, Polynomial.C a * f.oddY⟩
  commutes' a f := mul_comm _ _
  smul_def' a f := by
    apply CirclePoly.ext
    · change Polynomial.C a * f.evenY =
        Polynomial.C a * f.evenY + (1 - Polynomial.X ^ 2) * 0 * f.oddY
      ring
    · change Polynomial.C a * f.oddY = Polynomial.C a * f.oddY + 0 * f.evenY
      ring

@[simp, scoped grind =]
theorem smul_evenY (a : F) (f : CirclePoly F) : (a • f).evenY = Polynomial.C a * f.evenY := rfl

@[simp, scoped grind =]
theorem smul_oddY (a : F) (f : CirclePoly F) : (a • f).oddY = Polynomial.C a * f.oddY := rfl

@[simp, scoped grind =]
theorem ofPolyX_evenY (p : F[X]) : (ofPolyX p).evenY = p := rfl

@[simp, scoped grind =]
theorem ofPolyX_oddY (p : F[X]) : (ofPolyX p).oddY = 0 := rfl

/-- The coordinate function `x ∈ CirclePoly F`. -/
def X : CirclePoly F :=
  ⟨Polynomial.X, 0⟩

/-- The coordinate function `y ∈ CirclePoly F`. -/
def Y : CirclePoly F :=
  ⟨0, 1⟩

@[simp, scoped grind =]
theorem X_evenY : (X : CirclePoly F).evenY = Polynomial.X := rfl

@[simp, scoped grind =]
theorem X_oddY : (X : CirclePoly F).oddY = 0 := rfl

@[simp, scoped grind =]
theorem Y_evenY : (Y : CirclePoly F).evenY = 0 := rfl

@[simp, scoped grind =]
theorem Y_oddY : (Y : CirclePoly F).oddY = 1 := rfl

/-- The defining circle relation `X² + Y² = 1` in `CirclePoly F`. -/
@[simp, scoped grind =]
theorem X_sq_add_Y_sq : (X : CirclePoly F) ^ 2 + Y ^ 2 = 1 := by
  apply CirclePoly.ext
  · simp only [add_evenY, sq, mul_evenY, X_evenY, X_oddY, Y_evenY, Y_oddY, one_evenY]
    ring
  · simp only [add_oddY, sq, mul_oddY, X_evenY, X_oddY, Y_evenY, Y_oddY, one_oddY]
    ring

/-- Evaluate `f = f₀(x) + y · f₁(x)` at a point `P : CirclePoint F`. -/
def eval (P : CirclePoint F) (f : CirclePoly F) : F :=
  f.evenY.eval P.x + P.y * f.oddY.eval P.x

@[simp, scoped grind =]
theorem eval_zero (P : CirclePoint F) : eval P (0 : CirclePoly F) = 0 := by
  simp [eval]

@[simp, scoped grind =]
theorem eval_one (P : CirclePoint F) : eval P (1 : CirclePoly F) = 1 := by
  simp [eval]

@[simp, scoped grind =]
theorem eval_add (P : CirclePoint F) (f g : CirclePoly F) :
    eval P (f + g) = eval P f + eval P g := by
  simp only [eval, add_evenY, add_oddY, Polynomial.eval_add]
  ring

@[simp, scoped grind =]
theorem eval_neg (P : CirclePoint F) (f : CirclePoly F) : eval P (-f) = -eval P f := by
  simp only [eval, neg_evenY, neg_oddY, Polynomial.eval_neg]
  ring

@[simp, scoped grind =]
theorem eval_sub (P : CirclePoint F) (f g : CirclePoly F) :
    eval P (f - g) = eval P f - eval P g := by
  simp only [eval, sub_evenY, sub_oddY, Polynomial.eval_sub]
  ring

@[simp, scoped grind =]
theorem eval_mul (P : CirclePoint F) (f g : CirclePoly F) :
    eval P (f * g) = eval P f * eval P g := by
  simp only [eval, mul_evenY, mul_oddY, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
  linear_combination -(f.oddY.eval P.x * g.oddY.eval P.x) * P.on_circle

@[simp, scoped grind =]
theorem eval_smul (P : CirclePoint F) (a : F) (f : CirclePoly F) :
    eval P (a • f) = a * eval P f := by
  simp only [eval, smul_evenY, smul_oddY, Polynomial.eval_mul, Polynomial.eval_C]
  ring

@[simp, scoped grind =]
theorem eval_X (P : CirclePoint F) : eval P (X : CirclePoly F) = P.x := by
  simp [eval]

@[simp, scoped grind =]
theorem eval_Y (P : CirclePoint F) : eval P (Y : CirclePoly F) = P.y := by
  simp [eval]

@[simp, scoped grind =]
theorem eval_ofPolyX (P : CirclePoint F) (p : F[X]) : eval P (ofPolyX p) = p.eval P.x := by
  simp [eval, ofPolyX]

@[simp, scoped grind =]
theorem eval_C (P : CirclePoint F) (a : F) : eval P (C a) = a := by
  simp [eval, C]

/-- Evaluation at `P : CirclePoint F` bundled as a ring homomorphism `CirclePoly F →+* F`. -/
def evalHom (P : CirclePoint F) : CirclePoly F →+* F where
  toFun := eval P
  map_one' := eval_one P
  map_mul' := eval_mul P
  map_zero' := eval_zero P
  map_add' := eval_add P

/-- Evaluation at `P : CirclePoint F` bundled as an `F`-linear map. -/
def evalLinear (P : CirclePoint F) : CirclePoly F →ₗ[F] F where
  toFun := eval P
  map_add' := eval_add P
  map_smul' a f := by simp [eval_smul]

/-- Circle conjugation `conj (f₀, f₁) = (f₀, -f₁)`, corresponding to composition with `J`. -/
def conj (f : CirclePoly F) : CirclePoly F :=
  ⟨f.evenY, -f.oddY⟩

@[simp, scoped grind =]
theorem eval_conj (P : CirclePoint F) (f : CirclePoly F) :
    eval P (conj f) = eval (CirclePoint.J P) f := by
  simp only [eval, conj, Polynomial.eval_neg, CirclePoint.J_x, CirclePoint.J_y]
  ring

/-- The univariate norm polynomial `N(f)(x) = f₀(x)² - (1 - x²) f₁(x)² ∈ F[X]`. -/
def normPoly (f : CirclePoly F) : F[X] :=
  f.evenY ^ 2 - (1 - Polynomial.X ^ 2) * f.oddY ^ 2

theorem mul_conj (f : CirclePoly F) : f * conj f = ofPolyX (normPoly f) := by
  apply CirclePoly.ext
  · simp only [mul_evenY, conj, ofPolyX_evenY, normPoly]
    ring
  · simp only [mul_oddY, conj, ofPolyX_oddY]
    ring

@[simp, scoped grind =]
theorem eval_normPoly (P : CirclePoint F) (f : CirclePoly F) :
    (normPoly f).eval P.x = eval P f * eval (CirclePoint.J P) f := by
  have h := congrArg (eval P) (mul_conj f)
  simpa only [eval_mul, eval_conj, eval_ofPolyX] using h.symm

theorem normPoly_mul (f g : CirclePoly F) : normPoly (f * g) = normPoly f * normPoly g := by
  simp only [normPoly, mul_evenY, mul_oddY]
  ring

/-! #### Exact Quotient Isomorphism `F[x, y] / (x² + y² - 1) ≃+* CirclePoly F` -/

/-- Canonical surjection `F[x, y] →+* CirclePoly F` mapping `X 0 ↦ X`, `X 1 ↦ Y`. -/
def ofMvPoly : MvPolynomial (Fin 2) F →+* CirclePoly F :=
  MvPolynomial.eval₂Hom (algebraMap F (CirclePoly F)) ![X, Y]

@[simp]
theorem ofMvPoly_X_zero : ofMvPoly (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) = X := by
  simp [ofMvPoly]

@[simp]
theorem ofMvPoly_X_one : ofMvPoly (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) = Y := by
  simp [ofMvPoly]

/-- The circle relation `x² + y² - 1` lies in the kernel of `ofMvPoly`. -/
theorem ofMvPoly_circleRel :
    ofMvPoly (MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) F) =
      0 := by
  simp only [map_sub, map_add, map_pow, map_one, ofMvPoly_X_zero, ofMvPoly_X_one, X_sq_add_Y_sq,
    sub_self]

/-- Evaluating `ofMvPoly p` on `P : CirclePoint F` equals bivariate evaluation at `(P.x, P.y)`. -/
theorem eval_ofMvPoly (P : CirclePoint F) (p : MvPolynomial (Fin 2) F) :
    eval P (ofMvPoly p) = MvPolynomial.eval ![P.x, P.y] p := by
  change evalHom P (ofMvPoly p) = _
  rw [ofMvPoly, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.eval]
  congr 1
  · exact RingHom.ext fun a => by
      change eval P ⟨Polynomial.C a, 0⟩ = a
      simp [eval]
  · ext i
    fin_cases i <;> simp [evalHom]

/-- Lift a univariate polynomial `p(x)` into `MvPolynomial (Fin 2) F` in variable `0`. -/
private def liftPolyX (p : F[X]) : MvPolynomial (Fin 2) F :=
  p.eval₂ MvPolynomial.C (MvPolynomial.X 0)

private theorem liftPolyX_add (p q : F[X]) :
    liftPolyX (p + q) = liftPolyX p + liftPolyX q := by
  simp [liftPolyX, Polynomial.eval₂_add]

private theorem liftPolyX_mul (p q : F[X]) :
    liftPolyX (p * q) = liftPolyX p * liftPolyX q := by
  simp [liftPolyX, Polynomial.eval₂_mul]

private theorem ofMvPoly_liftPolyX (p : F[X]) : ofMvPoly (liftPolyX p) = ofPolyX p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [liftPolyX_add, map_add, ihp, ihq]
    ext <;> simp [ofPolyX]
  | monomial n a =>
    have hmon : liftPolyX (Polynomial.monomial n a) =
        MvPolynomial.C a * (MvPolynomial.X (0 : Fin 2)) ^ n := by
      simp [liftPolyX, Polynomial.eval₂_monomial]
    rw [hmon, map_mul, map_pow, ofMvPoly_X_zero]
    have hC : ofMvPoly (MvPolynomial.C a) = ofPolyXHom (Polynomial.C a) :=
      MvPolynomial.eval₂Hom_C _ _ _
    have hX : (X : CirclePoly F) ^ n = ofPolyXHom (Polynomial.X ^ n) :=
      (map_pow ofPolyXHom Polynomial.X n).symm
    rw [hC, hX, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rfl

/-- `ofMvPoly : MvPolynomial (Fin 2) F →+* CirclePoly F` is surjective. -/
theorem ofMvPoly_surjective : Function.Surjective (ofMvPoly (F := F)) := by
  intro f
  refine ⟨liftPolyX f.evenY + MvPolynomial.X 1 * liftPolyX f.oddY, ?_⟩
  rw [map_add, map_mul, ofMvPoly_X_one, ofMvPoly_liftPolyX, ofMvPoly_liftPolyX]
  ext <;> simp [ofPolyX]

private theorem sub_normalForm_mem_circleIdeal (p : MvPolynomial (Fin 2) F) :
    p - (liftPolyX (ofMvPoly p).evenY + MvPolynomial.X 1 * liftPolyX (ofMvPoly p).oddY) ∈
      Ideal.span {(MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 - 1 :
        MvPolynomial (Fin 2) F)} := by
  set I := Ideal.span {(MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 - 1 :
    MvPolynomial (Fin 2) F)}
  have hgen : MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 - 1 ∈ I :=
    Ideal.subset_span rfl
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hca : ofMvPoly (MvPolynomial.C a) = ⟨Polynomial.C a, 0⟩ := by
      simp [ofMvPoly]; rfl
    rw [hca]
    simp [liftPolyX]
  | add p q ihp ihq =>
    have heq : (p + q) - (liftPolyX (ofMvPoly (p + q)).evenY +
        MvPolynomial.X 1 * liftPolyX (ofMvPoly (p + q)).oddY) =
        (p - (liftPolyX (ofMvPoly p).evenY + MvPolynomial.X 1 * liftPolyX (ofMvPoly p).oddY)) +
        (q - (liftPolyX (ofMvPoly q).evenY + MvPolynomial.X 1 * liftPolyX (ofMvPoly q).oddY)) := by
      simp only [map_add, add_evenY, add_oddY, liftPolyX_add]
      ring
    rw [heq]
    exact I.add_mem ihp ihq
  | mul_X p i ih =>
    fin_cases i
    · change p * MvPolynomial.X (0 : Fin 2) -
          (liftPolyX (ofMvPoly (p * MvPolynomial.X (0 : Fin 2))).evenY +
            MvPolynomial.X 1 * liftPolyX (ofMvPoly (p * MvPolynomial.X (0 : Fin 2))).oddY) ∈ I
      have hX : liftPolyX (Polynomial.X : F[X]) = MvPolynomial.X 0 := by simp [liftPolyX]
      have heq : p * MvPolynomial.X 0 - (liftPolyX (ofMvPoly (p * MvPolynomial.X 0)).evenY +
          MvPolynomial.X 1 * liftPolyX (ofMvPoly (p * MvPolynomial.X 0)).oddY) =
          (p - (liftPolyX (ofMvPoly p).evenY +
            MvPolynomial.X 1 * liftPolyX (ofMvPoly p).oddY)) * MvPolynomial.X 0 := by
        simp only [map_mul, ofMvPoly_X_zero, mul_evenY, mul_oddY, X_evenY, X_oddY, mul_zero,
          add_zero, zero_add, liftPolyX_mul, hX]
        ring
      rw [heq]
      exact I.mul_mem_right _ ih
    · change p * MvPolynomial.X (1 : Fin 2) -
          (liftPolyX (ofMvPoly (p * MvPolynomial.X (1 : Fin 2))).evenY +
            MvPolynomial.X 1 * liftPolyX (ofMvPoly (p * MvPolynomial.X (1 : Fin 2))).oddY) ∈ I
      have h1mX : liftPolyX (1 - Polynomial.X ^ 2 : F[X]) = 1 - MvPolynomial.X 0 ^ 2 := by
        simp [liftPolyX]
      have heq : p * MvPolynomial.X 1 - (liftPolyX (ofMvPoly (p * MvPolynomial.X 1)).evenY +
          MvPolynomial.X 1 * liftPolyX (ofMvPoly (p * MvPolynomial.X 1)).oddY) =
          (p - (liftPolyX (ofMvPoly p).evenY +
            MvPolynomial.X 1 * liftPolyX (ofMvPoly p).oddY)) * MvPolynomial.X 1 +
          (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) * liftPolyX (ofMvPoly p).oddY := by
        simp only [map_mul, ofMvPoly_X_one, mul_evenY, mul_oddY, Y_evenY, Y_oddY, mul_zero,
          zero_add, add_zero, mul_one, liftPolyX_mul, h1mX]
        ring
      rw [heq]
      exact I.add_mem (I.mul_mem_right _ ih) (I.mul_mem_right _ hgen)

/-- **Exact kernel characterization:** `ker ofMvPoly = Ideal.span {X 0 ^ 2 + X 1 ^ 2 - 1}`. -/
theorem ker_ofMvPoly :
    RingHom.ker (ofMvPoly (F := F)) =
      Ideal.span {(MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 - 1 :
        MvPolynomial (Fin 2) F)} := by
  refine le_antisymm ?_ ?_
  · intro p hp
    rw [RingHom.mem_ker] at hp
    have hmem := sub_normalForm_mem_circleIdeal p
    simpa only [hp, zero_evenY, zero_oddY, liftPolyX, Polynomial.eval₂_zero, mul_zero, add_zero,
      sub_zero] using hmem
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ofMvPoly_circleRel

/-- **Exact ring isomorphism `F[x, y] / (x² + y² - 1) ≃+* CirclePoly F`.** -/
def quotientRingEquiv :
    MvPolynomial (Fin 2) F ⧸
      Ideal.span {(MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 - 1 :
        MvPolynomial (Fin 2) F)} ≃+* CirclePoly F :=
  (Ideal.quotEquivOfEq ker_ofMvPoly.symm).trans
    (RingHom.quotientKerEquivOfSurjective ofMvPoly_surjective)

end CommRing

/-! ### Section 2: Integral Domain and Circle Root-Count Bound -/

noncomputable section Field

variable {F : Type*} [Field F]

private theorem rootMultiplicity_one_sub_X_sq (h2 : (2 : F) ≠ 0) :
    Polynomial.rootMultiplicity (1 : F) (1 - Polynomial.X ^ 2) = 1 := by
  have hfac : (1 - Polynomial.X ^ 2 : F[X]) =
      (Polynomial.X - Polynomial.C 1) * (-Polynomial.X - 1) := by
    rw [map_one]; ring
  have hne : (-Polynomial.X - 1 : F[X]) ≠ 0 := fun h => by
    have := congrArg (Polynomial.eval (1 : F)) h
    simp only [Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_zero] at this
    exact h2 (by linear_combination -this)
  have hnot : ¬ Polynomial.IsRoot (-Polynomial.X - 1 : F[X]) 1 := by
    intro h
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_X,
      Polynomial.eval_one] at h
    exact h2 (by linear_combination -h)
  rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) hne),
    Polynomial.rootMultiplicity_X_sub_C_self, Polynomial.rootMultiplicity_eq_zero hnot, add_zero]

/-- Over a field with `2 ≠ 0`, `normPoly f = 0 ↔ f = 0`. -/
theorem normPoly_eq_zero_iff (h2 : (2 : F) ≠ 0) (f : CirclePoly F) :
    normPoly f = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [normPoly]⟩
  have heq : f.evenY ^ 2 = (1 - Polynomial.X ^ 2) * f.oddY ^ 2 := sub_eq_zero.mp h
  have hodd : f.oddY = 0 := by
    by_contra hodd_ne
    have h1mX_ne : (1 - Polynomial.X ^ 2 : F[X]) ≠ 0 := fun h0 => by
      have := congrArg (Polynomial.eval (0 : F)) h0
      simp at this
    have hrhs_ne : (1 - Polynomial.X ^ 2) * f.oddY ^ 2 ≠ 0 :=
      mul_ne_zero h1mX_ne (pow_ne_zero 2 hodd_ne)
    have heven_ne : f.evenY ≠ 0 := fun h0 => hrhs_ne (by rw [← heq, h0, zero_pow (by decide)])
    have hm := congrArg (Polynomial.rootMultiplicity (1 : F)) heq
    rw [Polynomial.rootMultiplicity_mul hrhs_ne, sq f.evenY, sq f.oddY,
      Polynomial.rootMultiplicity_mul (mul_ne_zero heven_ne heven_ne),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hodd_ne hodd_ne),
      rootMultiplicity_one_sub_X_sq h2] at hm
    omega
  have heven : f.evenY = 0 := by
    rw [hodd, zero_pow (by decide), mul_zero] at heq
    exact sq_eq_zero_iff.mp heq
  ext <;> simp [heven, hodd]

/-- Over a field with `2 ≠ 0`, `CirclePoly F` has no zero divisors. -/
theorem mul_eq_zero_iff (h2 : (2 : F) ≠ 0) (f g : CirclePoly F) :
    f * g = 0 ↔ f = 0 ∨ g = 0 := by
  rw [← normPoly_eq_zero_iff h2, normPoly_mul, _root_.mul_eq_zero,
    normPoly_eq_zero_iff h2, normPoly_eq_zero_iff h2]

/-- **Circle root-counting bound:** over a field with `2 ≠ 0`, a nonzero `f : CirclePoly F`
vanishes on at most `(normPoly f).natDegree` points of `CirclePoint F`. -/
theorem card_roots_le_natDegree_normPoly (h2 : (2 : F) ≠ 0) {f : CirclePoly F}
    (hf : f ≠ 0) (S : Finset (CirclePoint F)) (hS : ∀ P ∈ S, eval P f = 0) :
    S.card ≤ (normPoly f).natDegree := by
  classical
  have hnorm_ne : normPoly f ≠ 0 := mt (normPoly_eq_zero_iff h2 f).mp hf
  have hfib : S.card = ∑ a ∈ S.image CirclePoint.x, (S.filter fun P => P.x = a).card := by
    rw [Finset.card_eq_sum_card_fiberwise fun P hP => Finset.mem_image_of_mem CirclePoint.x hP]
  have hterm : ∀ a ∈ S.image CirclePoint.x,
      (S.filter fun P => P.x = a).card ≤ (normPoly f).rootMultiplicity a := by
    intro a ha
    obtain ⟨P₀, hP₀S, rfl⟩ := Finset.mem_image.mp ha
    have hsub : S.filter (fun P => P.x = P₀.x) ⊆ {P₀, CirclePoint.J P₀} := by
      intro Q hQ
      have hQx := (Finset.mem_filter.mp hQ).2
      rcases (CirclePoint.x_eq_iff P₀ Q).mp hQx.symm with rfl | rfl <;> simp
    have hle2 : (S.filter fun P => P.x = P₀.x).card ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    have hroot1 : (normPoly f).IsRoot P₀.x := by
      rw [Polynomial.IsRoot.def, eval_normPoly, hS P₀ hP₀S, zero_mul]
    have hm1 : 1 ≤ (normPoly f).rootMultiplicity P₀.x :=
      (Polynomial.rootMultiplicity_pos hnorm_ne).mpr hroot1
    by_cases h2c : (S.filter fun P => P.x = P₀.x).card ≤ 1
    · exact h2c.trans hm1
    · have hcard2 : (S.filter fun P => P.x = P₀.x).card = 2 := by omega
      have hpair : P₀ ≠ CirclePoint.J P₀ ∧ CirclePoint.J P₀ ∈ S := by
        have hlt1 : 1 < (S.filter fun P => P.x = P₀.x).card := by omega
        obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hne⟩ := Finset.one_lt_card.mp hlt1
        have h1 := Finset.mem_insert.mp (hsub hQ₁)
        have h2' := Finset.mem_insert.mp (hsub hQ₂)
        simp only [Finset.mem_singleton] at h1 h2'
        rcases h1 with rfl | rfl <;> rcases h2' with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨hne, (Finset.mem_filter.mp hQ₂).1⟩
        · exact ⟨hne.symm, (Finset.mem_filter.mp hQ₁).1⟩
        · exact absurd rfl hne
      have hy_ne : P₀.y ≠ 0 := fun hy => hpair.1 ((CirclePoint.J_eq_self_iff h2 P₀).mpr hy).symm
      have hev1 : f.evenY.eval P₀.x + P₀.y * f.oddY.eval P₀.x = 0 := hS P₀ hP₀S
      have hev2 : f.evenY.eval P₀.x - P₀.y * f.oddY.eval P₀.x = 0 := by
        have := hS (CirclePoint.J P₀) hpair.2
        simpa only [eval, CirclePoint.J_x, CirclePoint.J_y, neg_mul, ← sub_eq_add_neg] using this
      have hf0 : f.evenY.eval P₀.x = 0 :=
        (mul_eq_zero.mp (by linear_combination hev1 + hev2 :
          (2 : F) * f.evenY.eval P₀.x = 0)).resolve_left h2
      have hf1 : f.oddY.eval P₀.x = 0 :=
        (mul_eq_zero.mp (by linear_combination hev1 - hf0 :
          P₀.y * f.oddY.eval P₀.x = 0)).resolve_left hy_ne
      have hdvd0 : Polynomial.X - Polynomial.C P₀.x ∣ f.evenY := Polynomial.dvd_iff_isRoot.mpr hf0
      have hdvd1 : Polynomial.X - Polynomial.C P₀.x ∣ f.oddY := Polynomial.dvd_iff_isRoot.mpr hf1
      have hdvd2 : (Polynomial.X - Polynomial.C P₀.x) ^ 2 ∣ normPoly f :=
        dvd_sub (pow_dvd_pow_of_dvd hdvd0 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdvd1 2) _)
      rw [hcard2]
      exact (Polynomial.le_rootMultiplicity_iff hnorm_ne).mpr hdvd2
  calc S.card
      = ∑ a ∈ S.image CirclePoint.x, (S.filter fun P => P.x = a).card := hfib
    _ ≤ ∑ a ∈ S.image CirclePoint.x, (normPoly f).rootMultiplicity a := Finset.sum_le_sum hterm
    _ ≤ (normPoly f).natDegree :=
        Cslib.ForMathlib.Polynomial.sum_rootMultiplicity_le_natDegree (normPoly f) _

/-- `natDegree` bound on `normPoly f` when `deg f₀ ≤ d` and `deg f₁ < d` (covering both
`circleFFTSpace F d` and `circleRRSpace F d`). -/
theorem natDegree_normPoly_le {d : ℕ} {f : CirclePoly F}
    (hf0 : f.evenY.degree ≤ d) (hf1 : f.oddY.degree < d) :
    (normPoly f).natDegree ≤ 2 * d := by
  have hd0 : f.evenY.natDegree ≤ d := Polynomial.natDegree_le_iff_degree_le.mpr hf0
  have hd1 : f.oddY.natDegree + 1 ≤ d ∨ f.oddY = 0 := by
    by_cases h0 : f.oddY = 0
    · exact Or.inr h0
    · left
      have := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hf1
      omega
  unfold normPoly
  rcases hd1 with h1 | h0
  · nat_degree
  · rw [h0, zero_pow (by decide), mul_zero, sub_zero]
    nat_degree

/-- **Circle root-count bound for degree-bounded circle polynomials:** any nonzero `f` with
`f.evenY.degree ≤ d` and `f.oddY.degree < d` vanishes on at most `2 * d` circle points. -/
theorem card_roots_le_of_degree_le (h2 : (2 : F) ≠ 0) {d : ℕ} {f : CirclePoly F}
    (hf : f ≠ 0) (hf0 : f.evenY.degree ≤ d) (hf1 : f.oddY.degree < d)
    (S : Finset (CirclePoint F)) (hS : ∀ P ∈ S, eval P f = 0) :
    S.card ≤ 2 * d :=
  (card_roots_le_natDegree_normPoly h2 hf S hS).trans (natDegree_normPoly_le hf0 hf1)

/-- Corollary for `circleFFTSpace F d`: any nonzero `f` with `deg f₀ < d` and `deg f₁ < d`
vanishes on at most `2 * d` circle points. -/
theorem card_roots_le_of_degree_lt (h2 : (2 : F) ≠ 0) {d : ℕ} {f : CirclePoly F}
    (hf : f ≠ 0) (hf0 : f.evenY.degree < d) (hf1 : f.oddY.degree < d)
    (S : Finset (CirclePoint F)) (hS : ∀ P ∈ S, eval P f = 0) :
    S.card ≤ 2 * d :=
  card_roots_le_of_degree_le h2 hf hf0.le hf1 S hS

end Field

end CirclePoly

/-! ### Section 3: Circle Polynomial Spaces `circleFFTSpace` and `circleRRSpace` -/

noncomputable section Spaces

variable (F : Type*) [Field F]

/-- The `2 * k`-dimensional Circle FFT polynomial space
`ℒ'_{2k}(F) = {f₀(x) + y · f₁(x) | deg f₀ < k ∧ deg f₁ < k}`
([HabockLevitPapini2024], locator not verified). -/
def circleFFTSpace (k : ℕ) : Submodule F (CirclePoly F) where
  carrier := {f | f.evenY.degree < k ∧ f.oddY.degree < k}
  zero_mem' := by simp [CirclePoly.zero_evenY, CirclePoly.zero_oddY]
  add_mem' := fun ⟨h0, h1⟩ ⟨g0, g1⟩ =>
    ⟨(Polynomial.degree_add_le _ _).trans_lt (max_lt h0 g0),
     (Polynomial.degree_add_le _ _).trans_lt (max_lt h1 g1)⟩
  smul_mem' a _ := fun ⟨h0, h1⟩ =>
    ⟨(Polynomial.smul_eq_C_mul a ▸ Polynomial.degree_smul_le a _).trans_lt h0,
     (Polynomial.smul_eq_C_mul a ▸ Polynomial.degree_smul_le a _).trans_lt h1⟩

/-- The `(2 * d + 1)`-dimensional Circle Riemann–Roch space
`ℒ_{2d}(F) = {f₀(x) + y · f₁(x) | deg f₀ ≤ d ∧ deg f₁ < d}` of total degree `≤ d`
([HabockLevitPapini2024], locator not verified). -/
def circleRRSpace (d : ℕ) : Submodule F (CirclePoly F) where
  carrier := {f | f.evenY.degree ≤ d ∧ f.oddY.degree < d}
  zero_mem' := by simp [CirclePoly.zero_evenY, CirclePoly.zero_oddY]
  add_mem' := fun ⟨h0, h1⟩ ⟨g0, g1⟩ =>
    ⟨(Polynomial.degree_add_le _ _).trans (max_le h0 g0),
     (Polynomial.degree_add_le _ _).trans_lt (max_lt h1 g1)⟩
  smul_mem' a _ := fun ⟨h0, h1⟩ =>
    ⟨(Polynomial.smul_eq_C_mul a ▸ Polynomial.degree_smul_le a _).trans h0,
     (Polynomial.smul_eq_C_mul a ▸ Polynomial.degree_smul_le a _).trans_lt h1⟩

@[simp, scoped grind =]
theorem mem_circleFFTSpace {k : ℕ} {f : CirclePoly F} :
    f ∈ circleFFTSpace F k ↔ f.evenY.degree < k ∧ f.oddY.degree < k := Iff.rfl

@[simp, scoped grind =]
theorem mem_circleRRSpace {d : ℕ} {f : CirclePoly F} :
    f ∈ circleRRSpace F d ↔ f.evenY.degree ≤ d ∧ f.oddY.degree < d := Iff.rfl

/-- `circleFFTSpace F k` is a submodule of `circleRRSpace F k`. -/
theorem circleFFTSpace_le_circleRRSpace (k : ℕ) :
    circleFFTSpace F k ≤ circleRRSpace F k := fun _ ⟨h0, h1⟩ => ⟨h0.le, h1⟩

end Spaces

/-! ### Section 4: Circle FFT Basis Polynomials -/

noncomputable section FFTPoly

/-- Recursive univariate Circle FFT polynomial reconstruction from `2 ^ n` FFT coefficients:
maps `c` to `fftPolyX n c ∈ F[X]` in the butterfly basis `{1, X} ⊗ {1, 2X² - 1} ⊗ …`. -/
def fftPolyX {F : Type*} [CommRing F] : (n : ℕ) → (Fin (2 ^ n) → F) → F[X]
  | 0, c => Polynomial.C (c ⟨0, by omega⟩)
  | n + 1, c =>
    (fftPolyX n fun j : Fin (2 ^ n) =>
      c ⟨2 * j.val, by rw [Nat.pow_succ']; omega⟩).comp (2 * Polynomial.X ^ 2 - 1) +
    Polynomial.X *
      (fftPolyX n fun j : Fin (2 ^ n) =>
        c ⟨2 * j.val + 1, by rw [Nat.pow_succ']; omega⟩).comp (2 * Polynomial.X ^ 2 - 1)

/-- Degree bound for `fftPolyX`: `(fftPolyX n c).degree < 2 ^ n`. -/
theorem degree_fftPolyX_lt {F : Type*} [Field F] (n : ℕ) (c : Fin (2 ^ n) → F) :
    (fftPolyX n c).degree < (2 ^ n : ℕ) := by
  induction n with
  | zero =>
    simp only [fftPolyX, pow_zero]
    exact Polynomial.degree_C_le.trans_lt (by decide)
  | succ n ih =>
    set p0 := fftPolyX n fun j : Fin (2 ^ n) => c ⟨2 * j.val, by rw [Nat.pow_succ']; omega⟩
    set p1 := fftPolyX n fun j : Fin (2 ^ n) => c ⟨2 * j.val + 1, by rw [Nat.pow_succ']; omega⟩
    have hcomp_lt : ∀ p : F[X], p.degree < (2 ^ n : ℕ) →
        (p.comp (2 * Polynomial.X ^ 2 - 1)).degree < ((2 * 2 ^ n - 1 : ℕ) : WithBot ℕ) := by
      intro p hp
      by_cases hc0 : p.comp (2 * Polynomial.X ^ 2 - 1) = 0
      · rw [hc0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · have hp0 : p ≠ 0 := fun h0 => hc0 (by rw [h0, Polynomial.zero_comp])
        have hpnat : p.natDegree < 2 ^ n := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
        have hqdeg : (2 * Polynomial.X ^ 2 - 1 : F[X]).natDegree ≤ 2 := by
          rw [show (2 : F[X]) = Polynomial.C 2 from rfl]
          nat_degree
        have hnat : (p.comp (2 * Polynomial.X ^ 2 - 1)).natDegree ≤ p.natDegree * 2 := by
          rw [Polynomial.natDegree_comp]
          exact Nat.mul_le_mul_left _ hqdeg
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have hlt : (p.comp (2 * Polynomial.X ^ 2 - 1)).natDegree < 2 * 2 ^ n - 1 := by omega
        exact (Polynomial.natDegree_lt_iff_degree_lt hc0).mp hlt
    have h2pow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hle_sub : 2 * 2 ^ n - 1 ≤ 2 ^ (n + 1) := by omega
    have hd0 : (p0.comp (2 * Polynomial.X ^ 2 - 1)).degree < ((2 ^ (n + 1) : ℕ) : WithBot ℕ) :=
      (hcomp_lt p0 (ih _)).trans_le (Nat.cast_le.mpr hle_sub)
    have hd1 :
        (Polynomial.X * p1.comp (2 * Polynomial.X ^ 2 - 1)).degree <
          ((2 ^ (n + 1) : ℕ) : WithBot ℕ) := by
      by_cases hc1 : p1.comp (2 * Polynomial.X ^ 2 - 1) = 0
      · rw [hc1, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · have hlt1 : (p1.comp (2 * Polynomial.X ^ 2 - 1)).natDegree < 2 * 2 ^ n - 1 :=
          (Polynomial.natDegree_lt_iff_degree_lt hc1).mpr (hcomp_lt p1 (ih _))
        rw [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hc1]
        have hlt2 : 1 + (p1.comp (2 * Polynomial.X ^ 2 - 1)).natDegree < 2 ^ (n + 1) := by omega
        exact_mod_cast hlt2
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hd0 hd1)

/-- `fftPolyX` is additive in the coefficient vector. -/
theorem fftPolyX_add {F : Type*} [CommRing F] (n : ℕ) (c₁ c₂ : Fin (2 ^ n) → F) :
    fftPolyX n (c₁ + c₂) = fftPolyX n c₁ + fftPolyX n c₂ := by
  induction n with
  | zero => simp [fftPolyX]
  | succ n ih =>
    simp only [fftPolyX, Pi.add_apply]
    change (fftPolyX n ((fun j => c₁ _) + (fun j => c₂ _))).comp _ +
        Polynomial.X * (fftPolyX n ((fun j => c₁ _) + (fun j => c₂ _))).comp _ = _
    rw [ih, ih, Polynomial.add_comp, Polynomial.add_comp]
    ring

/-- `fftPolyX` commutes with scalar multiplication. -/
theorem fftPolyX_smul {F : Type*} [CommRing F] (n : ℕ) (a : F) (c : Fin (2 ^ n) → F) :
    fftPolyX n (a • c) = Polynomial.C a * fftPolyX n c := by
  induction n with
  | zero => simp [fftPolyX]
  | succ n ih =>
    simp only [fftPolyX, Pi.smul_apply, smul_eq_mul]
    change (fftPolyX n (a • fun j => c _)).comp _ +
        Polynomial.X * (fftPolyX n (a • fun j => c _)).comp _ = _
    rw [ih, ih, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
    ring

/-- Bivariate Circle FFT polynomial reconstruction `fftCirclePoly n c ∈ CirclePoly F` from
`2 ^ (n + 1)` coefficients (`even` indices populate `evenY`, `odd` indices populate `oddY`,
yielding the exact basis `1, y, x, xy, 2x² - 1, …`). -/
def fftCirclePoly {F : Type*} [CommRing F] (n : ℕ) (c : Fin (2 ^ (n + 1)) → F) : CirclePoly F :=
  ⟨fftPolyX n fun j : Fin (2 ^ n) => c ⟨2 * j.val, by rw [Nat.pow_succ']; omega⟩,
   fftPolyX n fun j : Fin (2 ^ n) => c ⟨2 * j.val + 1, by rw [Nat.pow_succ']; omega⟩⟩

/-- `fftCirclePoly n c` always lies in `circleFFTSpace F (2 ^ n)`. -/
theorem fftCirclePoly_mem_circleFFTSpace {F : Type*} [Field F] (n : ℕ)
    (c : Fin (2 ^ (n + 1)) → F) :
    fftCirclePoly n c ∈ circleFFTSpace F (2 ^ n) :=
  ⟨degree_fftPolyX_lt n _, degree_fftPolyX_lt n _⟩

/-- `fftCirclePoly` is additive in the coefficient vector. -/
theorem fftCirclePoly_add {F : Type*} [CommRing F] (n : ℕ) (c₁ c₂ : Fin (2 ^ (n + 1)) → F) :
    fftCirclePoly n (c₁ + c₂) = fftCirclePoly n c₁ + fftCirclePoly n c₂ := by
  ext
  · simp only [fftCirclePoly, CirclePoly.add_evenY, ← fftPolyX_add]; rfl
  · simp only [fftCirclePoly, CirclePoly.add_oddY, ← fftPolyX_add]; rfl

/-- `fftCirclePoly` commutes with scalar multiplication. -/
theorem fftCirclePoly_smul {F : Type*} [CommRing F] (n : ℕ) (a : F)
    (c : Fin (2 ^ (n + 1)) → F) :
    fftCirclePoly n (a • c) = a • fftCirclePoly n c := by
  ext
  · simp only [fftCirclePoly, CirclePoly.smul_evenY, ← fftPolyX_smul]; rfl
  · simp only [fftCirclePoly, CirclePoly.smul_oddY, ← fftPolyX_smul]; rfl

end FFTPoly

/-! ### Section 5: Computable Butterfly Circle FFT and Exact Interpolation Bijection -/

section ButterflyFFT

variable {F : Type*} [Field F]

/-- **Computable `x`-domain Circle FFT:** evaluates `fftPolyX n c` on `D.xCoord` via `n` butterfly
layers `f(x) = f₀(2x² - 1) + x · f₁(2x² - 1)` ([HabockLevitPapini2024], locator not verified). -/
def circleFFTX : {n : ℕ} → TwinCoset F n → (Fin (2 ^ n) → F) → (Fin (2 ^ n) → F)
  | 0, _, c => fun _ => c ⟨0, by omega⟩
  | n + 1, D, c =>
    let v0 := circleFFTX D.halve fun j : Fin (2 ^ n) =>
      c ⟨2 * j.val, by rw [Nat.pow_succ']; omega⟩
    let v1 := circleFFTX D.halve fun j : Fin (2 ^ n) =>
      c ⟨2 * j.val + 1, by rw [Nat.pow_succ']; omega⟩
    fun i =>
      let j : Fin (2 ^ n) := ⟨i.val % 2 ^ n, Nat.mod_lt i.val (Nat.two_pow_pos n)⟩
      v0 j + D.xCoord i * v1 j

/-- **Computable `x`-domain Inverse Circle FFT:** recovers FFT coefficients from evaluations on
`D.xCoord` by inverting each butterfly layer on `{x_j, -x_j}`. -/
def circleIFFTX : {n : ℕ} → TwinCoset F n → (Fin (2 ^ n) → F) → (Fin (2 ^ n) → F)
  | 0, _, v => fun _ => v ⟨0, by omega⟩
  | n + 1, D, v =>
    let v0 : Fin (2 ^ n) → F := fun j =>
      (v ⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩ +
        v ⟨j.val + 2 ^ n, by rw [Nat.pow_succ']; omega⟩) / 2
    let v1 : Fin (2 ^ n) → F := fun j =>
      (v ⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩ -
        v ⟨j.val + 2 ^ n, by rw [Nat.pow_succ']; omega⟩) /
        (2 * D.xCoord ⟨j.val, lt_of_lt_of_le j.isLt
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩)
    let c0 := circleIFFTX D.halve v0
    let c1 := circleIFFTX D.halve v1
    fun k =>
      let j : Fin (2 ^ n) := ⟨k.val / 2, by
        have hk := k.isLt
        have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
        omega⟩
      if k.val % 2 = 0 then c0 j else c1 j

/-- **`circleFFTX` computes exact polynomial evaluation of `fftPolyX n c` on `D.xCoord`.** -/
theorem circleFFTX_eq_eval :
    ∀ {n : ℕ} (D : TwinCoset F n) (c : Fin (2 ^ n) → F) (i : Fin (2 ^ n)),
      circleFFTX D c i = (fftPolyX n c).eval (D.xCoord i)
  | 0, _, c, _ => by simp [circleFFTX, fftPolyX]
  | n + 1, D, c, i => by
    simp only [circleFFTX, fftPolyX, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    have hpi : 2 * D.xCoord i ^ 2 - 1 =
        D.halve.xCoord ⟨i.val % 2 ^ n, Nat.mod_lt i.val (Nat.two_pow_pos n)⟩ :=
      D.piX_xCoord i
    rw [hpi, circleFFTX_eq_eval D.halve, circleFFTX_eq_eval D.halve]

private theorem butterfly_left_inv {n : ℕ} (h2 : (2 : F) ≠ 0)
    (fwd₀ inv₀ : (Fin (2 ^ n) → F) → (Fin (2 ^ n) → F))
    (hinv₀ : ∀ c, inv₀ (fwd₀ c) = c)
    (t : Fin (2 ^ (n + 1)) → F) (tHalf : Fin (2 ^ n) → F)
    (ht_pos : ∀ j : Fin (2 ^ n),
      t ⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩ = tHalf j)
    (ht_neg : ∀ j : Fin (2 ^ n),
      t ⟨j.val + 2 ^ n, by rw [Nat.pow_succ']; omega⟩ = -tHalf j)
    (ht_ne : ∀ j : Fin (2 ^ n), tHalf j ≠ 0)
    (c : Fin (2 ^ (n + 1)) → F) :
    let fwd : Fin (2 ^ (n + 1)) → F := fun i =>
      let j : Fin (2 ^ n) := ⟨i.val % 2 ^ n, Nat.mod_lt i.val (Nat.two_pow_pos n)⟩
      fwd₀ (fun r => c ⟨2 * r.val, by rw [Nat.pow_succ']; omega⟩) j +
        t i * fwd₀ (fun r => c ⟨2 * r.val + 1, by rw [Nat.pow_succ']; omega⟩) j
    let v0 : Fin (2 ^ n) → F := fun j =>
      (fwd ⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩ +
        fwd ⟨j.val + 2 ^ n, by rw [Nat.pow_succ']; omega⟩) / 2
    let v1 : Fin (2 ^ n) → F := fun j =>
      (fwd ⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩ -
        fwd ⟨j.val + 2 ^ n, by rw [Nat.pow_succ']; omega⟩) / (2 * tHalf j)
    (fun k : Fin (2 ^ (n + 1)) =>
      let j : Fin (2 ^ n) := ⟨k.val / 2, by
        have hk := k.isLt
        have : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
        omega⟩
      if k.val % 2 = 0 then inv₀ v0 j else inv₀ v1 j) = c := by
  intro fwd v0 v1
  have hv0 : v0 = fwd₀ (fun r => c ⟨2 * r.val, by rw [Nat.pow_succ']; omega⟩) := by
    funext j
    simp only [v0, fwd, Nat.mod_eq_of_lt j.isLt, Nat.add_mod_right, ht_pos j, ht_neg j, Fin.eta]
    field_simp
    ring
  have hv1 : v1 = fwd₀ (fun r => c ⟨2 * r.val + 1, by rw [Nat.pow_succ']; omega⟩) := by
    funext j
    have ht := ht_ne j
    simp only [v1, fwd, Nat.mod_eq_of_lt j.isLt, Nat.add_mod_right, ht_pos j, ht_neg j, Fin.eta]
    field_simp
    ring
  funext k
  rw [hv0, hv1, hinv₀, hinv₀]
  split_ifs with hev
  · exact congrArg c (Fin.ext (by dsimp only; omega))
  · exact congrArg c (Fin.ext (by dsimp only; omega))

private theorem butterfly_right_inv {n : ℕ} (h2 : (2 : F) ≠ 0)
    (fwd₀ inv₀ : (Fin (2 ^ n) → F) → (Fin (2 ^ n) → F))
    (hinv₀ : ∀ v, fwd₀ (inv₀ v) = v)
    (t : Fin (2 ^ (n + 1)) → F) (tHalf : Fin (2 ^ n) → F)
    (ht_pos : ∀ j : Fin (2 ^ n),
      t ⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩ = tHalf j)
    (ht_neg : ∀ j : Fin (2 ^ n),
      t ⟨j.val + 2 ^ n, by rw [Nat.pow_succ']; omega⟩ = -tHalf j)
    (ht_ne : ∀ j : Fin (2 ^ n), tHalf j ≠ 0)
    (v : Fin (2 ^ (n + 1)) → F) :
    let v0 : Fin (2 ^ n) → F := fun j =>
      (v ⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩ +
        v ⟨j.val + 2 ^ n, by rw [Nat.pow_succ']; omega⟩) / 2
    let v1 : Fin (2 ^ n) → F := fun j =>
      (v ⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩ -
        v ⟨j.val + 2 ^ n, by rw [Nat.pow_succ']; omega⟩) / (2 * tHalf j)
    let inv : Fin (2 ^ (n + 1)) → F := fun k =>
      let j : Fin (2 ^ n) := ⟨k.val / 2, by
        have hk := k.isLt
        have : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
        omega⟩
      if k.val % 2 = 0 then inv₀ v0 j else inv₀ v1 j
    (fun i : Fin (2 ^ (n + 1)) =>
      let j : Fin (2 ^ n) := ⟨i.val % 2 ^ n, Nat.mod_lt i.val (Nat.two_pow_pos n)⟩
      fwd₀ (fun r => inv ⟨2 * r.val, by rw [Nat.pow_succ']; omega⟩) j +
        t i * fwd₀ (fun r => inv ⟨2 * r.val + 1, by rw [Nat.pow_succ']; omega⟩) j) = v := by
  intro v0 v1 inv
  have hsplit0 : (fun r : Fin (2 ^ n) =>
      inv ⟨2 * r.val, by rw [Nat.pow_succ']; omega⟩) = inv₀ v0 := by
    funext r
    simp only [inv, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_cancel_left r.val (by omega : 0 < 2), Fin.eta]
  have hsplit1 : (fun r : Fin (2 ^ n) =>
      inv ⟨2 * r.val + 1, by rw [Nat.pow_succ']; omega⟩) = inv₀ v1 := by
    funext r
    have hmod : (2 * r.val + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * r.val + 1) / 2 = r.val := by omega
    simp only [inv, hmod, ↓reduceIte, hdiv, Fin.eta]
  funext i
  dsimp only
  rw [hsplit0, hsplit1, hinv₀, hinv₀]
  by_cases hi : i.val < 2 ^ n
  · set j : Fin (2 ^ n) := ⟨i.val, hi⟩
    have hmod : (⟨i.val % 2 ^ n, Nat.mod_lt i.val (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = j :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    have hi_eq : (⟨j.val, lt_of_lt_of_le j.isLt
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩ : Fin (2 ^ (n + 1))) = i :=
      Fin.ext rfl
    have ht := ht_ne j
    have hti : t i = tHalf j := hi_eq ▸ ht_pos j
    rw [hmod, hti]
    simp only [v0, v1, hi_eq]
    field_simp
    ring
  · have hilt := i.isLt
    have h2pow : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
    set j : Fin (2 ^ n) := ⟨i.val - 2 ^ n, by omega⟩
    have hmod : (⟨i.val % 2 ^ n, Nat.mod_lt i.val (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = j := by
      apply Fin.ext
      dsimp only
      have heq : i.val = j.val + 2 ^ n := by dsimp [j]; omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hi_eq : (⟨j.val + 2 ^ n, by rw [Nat.pow_succ']; omega⟩ : Fin (2 ^ (n + 1))) = i :=
      Fin.ext (by dsimp [j]; omega)
    have ht := ht_ne j
    have hti : t i = -tHalf j := hi_eq ▸ ht_neg j
    rw [hmod, hti]
    simp only [v0, v1, hi_eq]
    field_simp
    ring

/-- **Left inverse of `circleFFTX`:** `circleIFFTX D (circleFFTX D c) = c`. -/
@[simp, scoped grind =]
theorem circleIFFTX_circleFFTX :
    ∀ {n : ℕ} (D : TwinCoset F n) (c : Fin (2 ^ n) → F),
      circleIFFTX D (circleFFTX D c) = c
  | 0, _, c => by
    funext k
    have hk : k = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hk; simp [circleIFFTX, circleFFTX]
  | n + 1, D, c =>
    butterfly_left_inv D.h2 (circleFFTX D.halve) (circleIFFTX D.halve)
      (circleIFFTX_circleFFTX D.halve) D.xCoord
      (fun j => D.xCoord ⟨j.val, lt_of_lt_of_le j.isLt
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩)
      (fun _ => rfl) (fun j => D.xCoord_add_half j)
      (fun j => D.xCoord_ne_zero _) c

/-- **Right inverse of `circleFFTX`:** `circleFFTX D (circleIFFTX D v) = v`. -/
@[simp, scoped grind =]
theorem circleFFTX_circleIFFTX :
    ∀ {n : ℕ} (D : TwinCoset F n) (v : Fin (2 ^ n) → F),
      circleFFTX D (circleIFFTX D v) = v
  | 0, _, v => by
    funext i
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi; simp [circleFFTX, circleIFFTX]
  | n + 1, D, v =>
    butterfly_right_inv D.h2 (circleFFTX D.halve) (circleIFFTX D.halve)
      (circleFFTX_circleIFFTX D.halve) D.xCoord
      (fun j => D.xCoord ⟨j.val, lt_of_lt_of_le j.isLt
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩)
      (fun _ => rfl) (fun j => D.xCoord_add_half j)
      (fun j => D.xCoord_ne_zero _) v

/-- **Computable full Circle FFT** on a twin-coset domain `D : TwinCoset F n` of size `2 ^ (n + 1)`:
evaluates `fftCirclePoly n c` on `D.point` via the top `y`-butterfly followed by two `circleFFTX`
calls ([HabockLevitPapini2024], locator not verified). -/
def circleFFT {n : ℕ} (D : TwinCoset F n) (c : Fin (2 ^ (n + 1)) → F) :
    Fin (2 ^ (n + 1)) → F :=
  let v0 := circleFFTX D fun j : Fin (2 ^ n) => c ⟨2 * j.val, by rw [Nat.pow_succ']; omega⟩
  let v1 := circleFFTX D fun j : Fin (2 ^ n) => c ⟨2 * j.val + 1, by rw [Nat.pow_succ']; omega⟩
  fun i =>
    let j : Fin (2 ^ n) := ⟨i.val % 2 ^ n, Nat.mod_lt i.val (Nat.two_pow_pos n)⟩
    v0 j + (D.point i).y * v1 j

/-- **Computable full Inverse Circle FFT** on a twin-coset domain `D : TwinCoset F n` of size
`2 ^ (n + 1)`: recovers the `2 ^ (n + 1)` FFT coefficients from evaluations on `D.point`. -/
def circleIFFT {n : ℕ} (D : TwinCoset F n) (v : Fin (2 ^ (n + 1)) → F) :
    Fin (2 ^ (n + 1)) → F :=
  let v0 : Fin (2 ^ n) → F := fun j =>
    (v ⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩ +
      v ⟨j.val + 2 ^ n, by rw [Nat.pow_succ']; omega⟩) / 2
  let v1 : Fin (2 ^ n) → F := fun j =>
    (v ⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩ -
      v ⟨j.val + 2 ^ n, by rw [Nat.pow_succ']; omega⟩) / (2 * D.yCoord j)
  let c0 := circleIFFTX D v0
  let c1 := circleIFFTX D v1
  fun k =>
    let j : Fin (2 ^ n) := ⟨k.val / 2, by
      have hk := k.isLt
      have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
      omega⟩
    if k.val % 2 = 0 then c0 j else c1 j

/-- **`circleFFT` computes exact evaluation of `fftCirclePoly n c` on `D.point`.** -/
theorem circleFFT_eq_eval {n : ℕ} (D : TwinCoset F n) (c : Fin (2 ^ (n + 1)) → F)
    (i : Fin (2 ^ (n + 1))) :
    circleFFT D c i = (fftCirclePoly n c).eval (D.point i) := by
  simp only [circleFFT, fftCirclePoly, CirclePoly.eval, D.point_x,
    circleFFTX_eq_eval D]

/-- **Left inverse of `circleFFT`:** `circleIFFT D (circleFFT D c) = c`. -/
@[simp, scoped grind =]
theorem circleIFFT_circleFFT {n : ℕ} (D : TwinCoset F n) (c : Fin (2 ^ (n + 1)) → F) :
    circleIFFT D (circleFFT D c) = c :=
  butterfly_left_inv D.h2 (circleFFTX D) (circleIFFTX D) (circleIFFTX_circleFFTX D)
    (fun i => (D.point i).y) D.yCoord
    (fun j => by rw [D.point_pos_idx]; rfl) (fun j => by rw [D.point_neg_idx]; rfl)
    D.yCoord_ne_zero c

/-- **Right inverse of `circleFFT`:** `circleFFT D (circleIFFT D v) = v`. -/
@[simp, scoped grind =]
theorem circleFFT_circleIFFT {n : ℕ} (D : TwinCoset F n) (v : Fin (2 ^ (n + 1)) → F) :
    circleFFT D (circleIFFT D v) = v :=
  butterfly_right_inv D.h2 (circleFFTX D) (circleIFFTX D) (circleFFTX_circleIFFTX D)
    (fun i => (D.point i).y) D.yCoord
    (fun j => by rw [D.point_pos_idx]; rfl) (fun j => by rw [D.point_neg_idx]; rfl)
    D.yCoord_ne_zero v

/-- **Computable Circle FFT linear equivalence** `(Fin (2 ^ (n + 1)) → F) ≃ₗ[F]
(Fin (2 ^ (n + 1)) → F)` on a twin-coset domain `D`. -/
def circleFFTEquiv {n : ℕ} (D : TwinCoset F n) :
    (Fin (2 ^ (n + 1)) → F) ≃ₗ[F] (Fin (2 ^ (n + 1)) → F) where
  toFun := circleFFT D
  invFun := circleIFFT D
  map_add' c₁ c₂ := by
    funext i
    change circleFFT D (c₁ + c₂) i = circleFFT D c₁ i + circleFFT D c₂ i
    rw [circleFFT_eq_eval, circleFFT_eq_eval, circleFFT_eq_eval, fftCirclePoly_add,
      CirclePoly.eval_add]
  map_smul' a c := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, circleFFT_eq_eval, fftCirclePoly_smul,
      CirclePoly.eval_smul]
  left_inv := circleIFFT_circleFFT D
  right_inv := circleFFT_circleIFFT D

/-- Any polynomial `f ∈ circleFFTSpace F (2 ^ n)` vanishing on all points of `D : TwinCoset F n`
is identically zero. -/
theorem eq_zero_of_eval_eq_zero_on_twinCoset {n : ℕ} (D : TwinCoset F n) {f : CirclePoly F}
    (hf : f ∈ circleFFTSpace F (2 ^ n)) (hzero : ∀ i : Fin (2 ^ (n + 1)), f.eval (D.point i) = 0) :
    f = 0 := by
  have h2 := D.h2
  have hxy : ∀ j : Fin (2 ^ n), f.evenY.eval (D.xCoord j) = 0 ∧ f.oddY.eval (D.xCoord j) = 0 := by
    intro j
    have hp := hzero ⟨j.val, lt_of_lt_of_le j.isLt
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩
    have hn := hzero ⟨j.val + 2 ^ n, by rw [Nat.pow_succ']; omega⟩
    rw [D.point_pos_idx] at hp
    rw [D.point_neg_idx] at hn
    simp only [CirclePoly.eval, D.pointPos_x, D.pointPos_y, D.pointNeg_x, D.pointNeg_y,
      neg_mul] at hp hn
    have h0 : f.evenY.eval (D.xCoord j) = 0 :=
      (mul_eq_zero.mp (by linear_combination hp + hn :
        (2 : F) * f.evenY.eval (D.xCoord j) = 0)).resolve_left h2
    have h1 : f.oddY.eval (D.xCoord j) = 0 :=
      (mul_eq_zero.mp (by linear_combination hp - h0 :
        D.yCoord j * f.oddY.eval (D.xCoord j) = 0)).resolve_left (D.yCoord_ne_zero j)
    exact ⟨h0, h1⟩
  have hkill : ∀ p : F[X], p.degree < (2 ^ n : ℕ) →
      (∀ j : Fin (2 ^ n), p.eval (D.xCoord j) = 0) → p = 0 := fun p hp hpe => by
    by_contra hp0
    have hroots := Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hp0
      (s := (Finset.univ : Finset (Fin (2 ^ n)))) D.xCoord_injective.injOn fun j _ => hpe j
    simp only [Finset.card_univ, Fintype.card_fin] at hroots
    have hlt := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
    omega
  apply CirclePoly.ext
  · exact hkill f.evenY hf.1 fun j => (hxy j).1
  · exact hkill f.oddY hf.2 fun j => (hxy j).2

/-- **Exact Circle Interpolation Bijection:** evaluation on any twin-coset `D : TwinCoset F n` of
size `2 ^ (n + 1)` induces an `F`-linear equivalence
`circleFFTSpace F (2 ^ n) ≃ₗ[F] (Fin (2 ^ (n + 1)) → F)` whose inverse is computed by
`fftCirclePoly n ∘ circleIFFT D` ([HabockLevitPapini2024], locator not verified). -/
noncomputable def circleEvalEquiv {n : ℕ} (D : TwinCoset F n) :
    circleFFTSpace F (2 ^ n) ≃ₗ[F] (Fin (2 ^ (n + 1)) → F) where
  toFun f i := f.val.eval (D.point i)
  invFun v := ⟨fftCirclePoly n (circleIFFT D v), fftCirclePoly_mem_circleFFTSpace n _⟩
  map_add' f g := by funext i; exact CirclePoly.eval_add (D.point i) f.val g.val
  map_smul' a f := by funext i; simp [CirclePoly.eval_smul]
  left_inv f := Subtype.ext <| by
    refine sub_eq_zero.mp <| eq_zero_of_eval_eq_zero_on_twinCoset D
      ((circleFFTSpace F (2 ^ n)).sub_mem (fftCirclePoly_mem_circleFFTSpace n _) f.property)
      fun i => ?_
    rw [CirclePoly.eval_sub, ← circleFFT_eq_eval, circleFFT_circleIFFT, sub_self]
  right_inv v := by
    funext i
    dsimp only
    rw [← circleFFT_eq_eval, circleFFT_circleIFFT]

end ButterflyFFT

end Cslib.Crypto.Protocols.CircleSTARK
