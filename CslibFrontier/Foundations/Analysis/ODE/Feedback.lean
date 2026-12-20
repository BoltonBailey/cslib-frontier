/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/ODE/Feedback.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.LaplaceTransferFunction
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Feedback loops of LTI systems and the small-gain theorem

Two `LTISystem`s `S₁ : u₁ ↦ y₁` and `S₂ : u₂ ↦ y₂` are closed into a **feedback loop** with sign
`σ` by `u₁ = σ y₂ + r₁`, `u₂ = y₁ + r₂` (`Cslib.ForMathlib.LTISystem.feedback`; `σ = -1` is
negative feedback). The loop is **well-posed** when `1 - σ D₂ D₁` is invertible
(`Cslib.ForMathlib.LTISystem.WellPosed`): then the algebraic loop through the direct feedthroughs
has a unique solution, and the closed loop is again an LTI system with inputs `(r₁, r₂)`, outputs
`(y₁, y₂)` and state `(x₁, x₂)`. The definition takes the proof of well-posedness, so an ill-posed
loop has no closed-loop system. *Internal stability* of the loop is the Hurwitz property of the
closed-loop state matrix, the one state matrix of this realization.

The construction is static output feedback `u = J y + r` (`Cslib.ForMathlib.LTISystem.closeLoop`)
around the two systems side by side (`Cslib.ForMathlib.LTISystem.blockDiag`), with
`J = [[0, σ], [1, 0]]` (`Cslib.ForMathlib.LTISystem.loopMatrix`).

## The characteristic equation

For static output feedback, off the spectrum of `A`,
`det (s I - A_cl) det (1 - J D) = det (s I - A) det (1 - J H(s))`
(`Cslib.ForMathlib.LTISystem.det_closeLoop`), by the Weinstein–Aronszajn identity
`det (1 - X Y) = det (1 - Y X)`. For the loop this reads
`det (s I - A_cl) det (1 - σ D₂ D₁) = det (s I - A₁) det (s I - A₂) det (1 - σ H₂(s) H₁(s))`
(`Cslib.ForMathlib.LTISystem.det_feedback`). So if `A₁` and `A₂` are Hurwitz and
`det (1 - σ H₂ H₁)` has no zero in `re s ≥ 0`, the closed loop is internally stable
(`Cslib.ForMathlib.LTISystem.feedback_isHurwitz_of_det_ne_zero`).

## Small gain, loop-gain form (SISO)

For single-input single-output parts with Hurwitz state matrices, the loop gain
`L(s) = σ H₂(s) H₁(s)` is holomorphic on a half-plane `re s > -α` and bounded on `re s ≥ 0`
(`Cslib.ForMathlib.LTISystem.exists_norm_transferFunction_le_of_isHurwitz`). The
Phragmén–Lindelöf principle for the right half-plane
(`PhragmenLindelof.right_half_plane_of_bounded_on_real`) then bounds `|L|` on `re s ≥ 0` by its
supremum on the imaginary axis. Hence `|L(iω)| ≤ ρ < 1` for every real `ω` gives `1 - L(s) ≠ 0` on
`re s ≥ 0`, and the closed loop is internally stable
(`Cslib.ForMathlib.LTISystem.feedback_isHurwitz_of_norm_loop_le`). The hypothesis is on the loop
transfer function itself, not on the product of the two peak gains, so the peaks of `|H₁|` and
`|H₂|` may lie at different frequencies.

**Small gain against a unit-bounded block**
(`Cslib.ForMathlib.LTISystem.feedback_isHurwitz_of_norm_le`): if `|H₁(iω)| ≤ ρ < 1` and
`|H₂(iω)| ≤ 1` for all `ω`, the supplied well-posed feedback realization has a Hurwitz state matrix
for every sign or gain `|σ| ≤ 1`. This is the small-gain step used in the sufficiency proof of
Doyle, Francis and Tannenbaum's robust stability theorem [DoyleFrancisTannenbaum1992], with
`H₁ = -W₂ T`, the transfer function that a multiplicative perturbation `(1 + Δ W₂) P` sees around
`Δ`, and `H₂ = Δ`. Their conclusion concerns every admissible perturbation of a nominal internally
stabilized plant; identifying a particular feedback realization here with that perturbed
plant–controller loop is left to clients.

## Main definitions

* `Cslib.ForMathlib.LTISystem.blockDiag`, `Cslib.ForMathlib.LTISystem.closeLoop`,
  `Cslib.ForMathlib.LTISystem.loopMatrix`
* `Cslib.ForMathlib.LTISystem.WellPosed`, `Cslib.ForMathlib.LTISystem.feedback`

## Main results

* `Cslib.ForMathlib.LTISystem.feedback_A_of_D_eq_zero`: the block form of the closed-loop state
  matrix when `S₁` has no direct feedthrough.
* `Cslib.ForMathlib.LTISystem.det_closeLoop`, `Cslib.ForMathlib.LTISystem.det_feedback`
* `Cslib.ForMathlib.LTISystem.feedback_isHurwitz_of_det_ne_zero`
* `Cslib.ForMathlib.LTISystem.feedback_isHurwitz_of_norm_loop_le` (small gain, loop-gain form, SISO)
* `Cslib.ForMathlib.LTISystem.feedback_isHurwitz_of_norm_le` (small gain against a unit-bounded
  block, SISO)

## References

* [DoyleFrancisTannenbaum1992], §4.2. Two paginations are cited: the Caltech CDS 110 copy of
  Chapter 4 (`dft92-ch4.pdf`) and, in brackets, the authors' full PDF (title page "Macmillan
  Publishing Co., 1990"). Theorem 1, p. 44 [p. 51]: for the multiplicative model
  `P̃ = (1 + Δ W₂) P` with `Δ` stable and `‖Δ‖∞ ≤ 1`, a controller that internally stabilizes the
  nominal plant `P` provides robust stability iff `‖W₂ T‖∞ < 1`. Its sufficiency proof,
  p. 45 [p. 51], rests on equation (4.1), `1 + (1 + Δ W₂) L = (1 + L) (1 + Δ W₂ T)`. On p. 46
  [pp. 52–53], Figures 4.4 and 4.5 collapse the perturbed loop to `Δ` in feedback with `-W₂ T`,
  and the special case of the small-gain theorem stated there is "if `L` is stable and
  `‖L‖∞ < 1`, then `(1 + L)⁻¹` is stable". The chapter notes, p. 55 [p. 62], attribute the
  sufficiency part of Theorem 1 to the small-gain theorem of Sandberg and Zames. Only the
  small-gain step of the sufficiency proof is proved here, for state-space realizations.
* [DesoerVidyasagar1975], cited in the pagination of the unabridged SIAM reprint (Classics in
  Applied Mathematics 55, 2009, DOI 10.1137/1.9780898719055): Chapter III, §2, Theorem (1),
  p. 41 (the section begins on p. 40, the proof is on pp. 42–43): the general input–output
  small-gain theorem. For maps `H₁`, `H₂` of an extended normed space with gains `γ₁`, `γ₂` (and
  offsets `β₁`, `β₂`) and `γ₁ γ₂ < 1`, every solution of `u₁ = e₁ + H₂ e₂`, `u₂ = e₂ - H₁ e₁` has
  truncated errors bounded by the inputs, so bounded inputs give bounded errors and outputs;
  existence and uniqueness of solutions are not addressed (Comment 9(b), p. 42). The statements
  here are related but not the same: they conclude that the state matrix of a specific
  well-posed SISO LTI feedback realization is Hurwitz, from a bound on the loop transfer function
  on the imaginary axis.
-/

public section

open Set Matrix Filter Complex LTISystem
open Cslib.ForMathlib.Matrix (IsHurwitz)

namespace Cslib.ForMathlib.LTISystem

section Construction

variable {n m p n₁ n₂ m₁ m₂ p₁ p₂ : Type*}

/-- Two systems **side by side**, with no connection: state `(x₁, x₂)`, input `(u₁, u₂)`, output
`(y₁, y₂)`, and block-diagonal matrices. -/
@[expose] def blockDiag (S₁ : LTISystem n₁ m₁ p₁) (S₂ : LTISystem n₂ m₂ p₂) :
    LTISystem (n₁ ⊕ n₂) (m₁ ⊕ m₂) (p₁ ⊕ p₂) where
  A := fromBlocks S₁.A 0 0 S₂.A
  B := fromBlocks S₁.B 0 0 S₂.B
  C := fromBlocks S₁.C 0 0 S₂.C
  D := fromBlocks S₁.D 0 0 S₂.D

variable [Fintype m] [DecidableEq m] [Fintype p]

/-- **Static output feedback** `u = J y + r` around `S`. Eliminating `u` from `y = C x + D u`
gives `u = K (J C x + r)` with `K = (1 - J D)⁻¹`, so the closed loop has state matrix
`A + B K J C`, input matrix `B K`, output matrix `C + D K J C` and feedthrough `D K`. The loop is
well-posed when `1 - J D` is invertible; the definition takes that proof. -/
@[expose] noncomputable def closeLoop (S : LTISystem n m p) (J : Matrix m p ℝ)
    (_ : IsUnit (1 - J * S.D)) : LTISystem n m p where
  A := S.A + S.B * (1 - J * S.D)⁻¹ * J * S.C
  B := S.B * (1 - J * S.D)⁻¹
  C := S.C + S.D * (1 - J * S.D)⁻¹ * J * S.C
  D := S.D * (1 - J * S.D)⁻¹

/-- The feedback loop of `S₁ : m → p` and `S₂ : p → m` with sign `σ` is **well-posed** when
`1 - σ D₂ D₁` is invertible. -/
@[expose] def WellPosed (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ p m) (σ : ℝ) : Prop :=
  IsUnit (1 - σ • (S₂.D * S₁.D))

/-- A loop in which `S₁` has no direct feedthrough is well-posed. -/
theorem wellPosed_of_D_eq_zero {S₁ : LTISystem n₁ m p} (S₂ : LTISystem n₂ p m) (σ : ℝ)
    (h : S₁.D = 0) : WellPosed S₁ S₂ σ := by
  simp [WellPosed, h]

variable [DecidableEq p]

/-- The interconnection of a feedback loop with sign `σ`, from the outputs `(y₁, y₂)` to the
inputs `(u₁, u₂) = (σ y₂, y₁)`. -/
@[expose] def loopMatrix (σ : ℝ) : Matrix (m ⊕ p) (p ⊕ m) ℝ := fromBlocks 0 (σ • 1) 1 0

/-- `det (1 - [[0, σ], [1, 0]] [[X, 0], [0, Y]]) = det (1 - σ Y X)`, over any commutative ring. -/
private theorem det_one_sub_loop {R : Type*} [CommRing R] (σ : R) (X : Matrix p m R)
    (Y : Matrix m p R) :
    det (1 - fromBlocks (0 : Matrix m p R) (σ • 1) 1 0 * fromBlocks X 0 0 Y) =
      det (1 - σ • (Y * X)) := by
  rw [fromBlocks_multiply, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul, neg_zero,
    Matrix.smul_mul, Matrix.one_mul]
  rw [det_fromBlocks_one₂₂]
  simp [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul]

/-- The loop is well-posed iff static output feedback with `loopMatrix σ` around the two
systems side by side is. -/
theorem isUnit_one_sub_loopMatrix_mul_iff (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ p m)
    (σ : ℝ) :
    IsUnit (1 - loopMatrix (m := m) (p := p) σ * (blockDiag S₁ S₂).D) ↔ WellPosed S₁ S₂ σ := by
  rw [WellPosed, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det (1 - _), blockDiag, loopMatrix,
    det_one_sub_loop]

/-- The **feedback loop** `u₁ = σ y₂ + r₁`, `u₂ = y₁ + r₂` of `S₁ : u₁ ↦ y₁` and `S₂ : u₂ ↦ y₂`,
for a well-posed loop: static output feedback with `loopMatrix σ` around `blockDiag S₁ S₂`. Its
state is `(x₁, x₂)`, its input `(r₁, r₂)` and its output `(y₁, y₂)`; `σ = -1` is negative
feedback. -/
@[expose] noncomputable def feedback (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ p m) (σ : ℝ)
    (h : WellPosed S₁ S₂ σ) : LTISystem (n₁ ⊕ n₂) (m ⊕ p) (p ⊕ m) :=
  closeLoop (blockDiag S₁ S₂) (loopMatrix σ) ((isUnit_one_sub_loopMatrix_mul_iff S₁ S₂ σ).2 h)

/-- **The closed-loop state matrix without feedthrough in `S₁`.** If `D₁ = 0`, the feedback loop
has state matrix `[[A₁ + σ B₁ D₂ C₁, σ B₁ C₂], [B₂ C₁, A₂]]`. -/
theorem feedback_A_of_D_eq_zero {S₁ : LTISystem n₁ m p} (S₂ : LTISystem n₂ p m) (σ : ℝ)
    (h : WellPosed S₁ S₂ σ) (hD : S₁.D = 0) :
    (feedback S₁ S₂ σ h).A =
      fromBlocks (S₁.A + σ • (S₁.B * S₂.D * S₁.C)) (σ • (S₁.B * S₂.C)) (S₂.B * S₁.C) S₂.A := by
  have hN : loopMatrix (m := m) (p := p) σ * (blockDiag S₁ S₂).D =
      fromBlocks (0 : Matrix m m ℝ) (σ • S₂.D) (0 : Matrix p m ℝ) (0 : Matrix p p ℝ) := by
    simp [loopMatrix, blockDiag, fromBlocks_multiply, hD]
  have hinv : (1 - loopMatrix (m := m) (p := p) σ * (blockDiag S₁ S₂).D)⁻¹ =
      1 + fromBlocks (0 : Matrix m m ℝ) (σ • S₂.D) (0 : Matrix p m ℝ) (0 : Matrix p p ℝ) := by
    rw [hN]
    refine Matrix.inv_eq_right_inv ?_
    rw [sub_mul, Matrix.one_mul, mul_add, Matrix.mul_one, fromBlocks_multiply]
    simp
  change (blockDiag S₁ S₂).A + (blockDiag S₁ S₂).B *
    (1 - loopMatrix (m := m) (p := p) σ * (blockDiag S₁ S₂).D)⁻¹ * loopMatrix σ *
      (blockDiag S₁ S₂).C = _
  rw [hinv]
  simp only [blockDiag, loopMatrix, ← fromBlocks_one, fromBlocks_add, fromBlocks_multiply]
  simp [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]

end Construction

/-! ### The characteristic equation -/

section Determinant

variable {n m p n₁ n₂ : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype p] [DecidableEq p] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- Reading a real matrix over `ℂ` commutes with the nonsingular inverse. -/
private theorem map_inv_algebraMap (M : Matrix n n ℝ) :
    (M⁻¹).map (algebraMap ℝ ℂ) = (M.map (algebraMap ℝ ℂ))⁻¹ := by
  have h1 : (M.map (algebraMap ℝ ℂ)).adjugate = M.adjugate.map (algebraMap ℝ ℂ) :=
    (RingHom.map_adjugate _ M).symm
  have h2 : (M.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ M.det := (RingHom.map_det _ M).symm
  rw [Matrix.inv_def, Matrix.inv_def, h1, h2]
  ext i j
  simp [Ring.inverse_eq_inv']

omit [DecidableEq p] in
/-- The algebra behind `det_closeLoop`, over any field: if `X` and `W` are invertible,
`det (X - B W⁻¹ J C) det W = det X det (W - J C X⁻¹ B)`. -/
private theorem det_sub_mul_inv_mul {K : Type*} [Field K] (X : Matrix n n K) (B : Matrix n m K)
    (W : Matrix m m K) (J : Matrix m p K) (C : Matrix p n K) (hX : IsUnit X) (hW : IsUnit W) :
    det (X - B * W⁻¹ * J * C) * det W = det X * det (W - J * (C * X⁻¹ * B)) := by
  have hX' : X * X⁻¹ = 1 := mul_nonsing_inv X ((isUnit_iff_isUnit_det X).1 hX)
  have hW' : W * W⁻¹ = 1 := mul_nonsing_inv W ((isUnit_iff_isUnit_det W).1 hW)
  have e1 : X - B * W⁻¹ * J * C = X * (1 - (X⁻¹ * B) * (W⁻¹ * J * C)) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    congr 1
    simp only [← Matrix.mul_assoc, hX', Matrix.one_mul]
  have e2 : W - J * (C * X⁻¹ * B) = W * (1 - W⁻¹ * J * C * (X⁻¹ * B)) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, hW', Matrix.one_mul]
  rw [e1, e2, det_mul, det_mul, det_one_sub_mul_comm]
  ring

omit [DecidableEq p] in
/-- **The characteristic equation of static output feedback.** Off the spectrum of `A`,
`det (s I - A_cl) det (1 - J D) = det (s I - A) det (1 - J H(s))`, with every real matrix read
over `ℂ`. -/
theorem det_closeLoop (S : LTISystem n m p) (J : Matrix m p ℝ) (hJ : IsUnit (1 - J * S.D))
    {s : ℂ} (hs : IsUnit (s • (1 : Matrix n n ℂ) - S.A.map (algebraMap ℝ ℂ))) :
    det (s • (1 : Matrix n n ℂ) - (closeLoop S J hJ).A.map (algebraMap ℝ ℂ)) *
        det (1 - J.map (algebraMap ℝ ℂ) * S.D.map (algebraMap ℝ ℂ)) =
      det (s • (1 : Matrix n n ℂ) - S.A.map (algebraMap ℝ ℂ)) *
        det (1 - J.map (algebraMap ℝ ℂ) * S.transferFunction s) := by
  have hW' : (1 - J * S.D).map (algebraMap ℝ ℂ) =
      1 - J.map (algebraMap ℝ ℂ) * S.D.map (algebraMap ℝ ℂ) := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hW : IsUnit (1 - J.map (algebraMap ℝ ℂ) * S.D.map (algebraMap ℝ ℂ)) := by
    rw [← hW']
    exact (RingHom.mapMatrix (m := m) (algebraMap ℝ ℂ)).isUnit_map hJ
  have hA : (closeLoop S J hJ).A.map (algebraMap ℝ ℂ) =
      S.A.map (algebraMap ℝ ℂ) + S.B.map (algebraMap ℝ ℂ) *
        (1 - J.map (algebraMap ℝ ℂ) * S.D.map (algebraMap ℝ ℂ))⁻¹ * J.map (algebraMap ℝ ℂ) *
          S.C.map (algebraMap ℝ ℂ) := by
    rw [show (closeLoop S J hJ).A = S.A + S.B * (1 - J * S.D)⁻¹ * J * S.C from rfl,
      Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      map_inv_algebraMap, hW']
  rw [hA, sub_add_eq_sub_sub, det_sub_mul_inv_mul _ _ _ _ _ hs hW, transferFunction,
    Matrix.mul_add]
  congr 2
  abel

/-- `s I - A` is invertible on the closed right half-plane when `A` is Hurwitz. -/
theorem isUnit_smul_one_sub_map_of_isHurwitz {A : Matrix n n ℝ} (hA : IsHurwitz A) {s : ℂ}
    (hs : 0 ≤ s.re) : IsUnit (s • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ)) := by
  by_contra h
  have hmem : s ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
    rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  exact absurd (hA s hmem) (not_lt.2 hs)

omit [DecidableEq p] in
/-- **Internal stability of static output feedback from its characteristic equation.** If `A` is
Hurwitz and `det (1 - J H(s)) ≠ 0` on `re s ≥ 0`, the closed loop is internally stable. -/
theorem closeLoop_isHurwitz_of_det_ne_zero (S : LTISystem n m p) (J : Matrix m p ℝ)
    (hJ : IsUnit (1 - J * S.D)) (hA : IsHurwitz S.A)
    (hL : ∀ s : ℂ, 0 ≤ s.re → det (1 - J.map (algebraMap ℝ ℂ) * S.transferFunction s) ≠ 0) :
    IsHurwitz (closeLoop S J hJ).A := by
  intro μ hμ
  by_contra hre
  have hre : 0 ≤ μ.re := not_lt.1 hre
  have hs := isUnit_smul_one_sub_map_of_isHurwitz hA hre
  have h0 : det (μ • (1 : Matrix n n ℂ) - (closeLoop S J hJ).A.map (algebraMap ℝ ℂ)) = 0 := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not] at hμ
    exact hμ
  have e := det_closeLoop S J hJ hs
  rw [h0, zero_mul] at e
  exact mul_ne_zero ((isUnit_iff_isUnit_det _).1 hs).ne_zero (hL μ hre) e.symm

omit [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] in
/-- The state matrix of two systems side by side is block diagonal, a block lower-triangular
matrix with zero coupling, so the shared resolvent identities of
`CslibFrontier.Foundations.Analysis.ODE.TransferFunction` apply. -/
private theorem blockDiag_A {m₁ m₂ p₁ p₂ : Type*} (S₁ : LTISystem n₁ m₁ p₁)
    (S₂ : LTISystem n₂ m₂ p₂) : (blockDiag S₁ S₂).A = fromBlocks S₁.A 0 0 S₂.A :=
  rfl

omit [Fintype m] [Fintype p] in
/-- `loopMatrix σ` read over `ℂ`. -/
private theorem map_loopMatrix (σ : ℝ) :
    (loopMatrix (m := m) (p := p) σ).map (algebraMap ℝ ℂ) = fromBlocks 0 ((σ : ℂ) • 1) 1 0 := by
  rw [loopMatrix, fromBlocks_map]
  congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

/-- The state matrix of two systems side by side is Hurwitz when both are. -/
private theorem isHurwitz_blockDiag {m₁ m₂ p₁ p₂ : Type*} {S₁ : LTISystem n₁ m₁ p₁}
    {S₂ : LTISystem n₂ m₂ p₂} (h₁ : IsHurwitz S₁.A) (h₂ : IsHurwitz S₂.A) :
    IsHurwitz (blockDiag S₁ S₂).A := by
  intro μ hμ
  by_contra hre
  have hre : 0 ≤ μ.re := not_lt.1 hre
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not] at hμ
  rw [blockDiag_A, det_smul_one_sub_map_fromBlocks_zero₁₂] at hμ
  exact mul_ne_zero
    ((isUnit_iff_isUnit_det _).1 (isUnit_smul_one_sub_map_of_isHurwitz h₁ hre)).ne_zero
    ((isUnit_iff_isUnit_det _).1 (isUnit_smul_one_sub_map_of_isHurwitz h₂ hre)).ne_zero hμ

/-- The transfer function of two systems side by side is block diagonal, off both spectra. -/
private theorem transferFunction_blockDiag {m₁ m₂ p₁ p₂ : Type*}
    (S₁ : LTISystem n₁ m₁ p₁) (S₂ : LTISystem n₂ m₂ p₂) {s : ℂ}
    (h₁ : IsUnit (s • (1 : Matrix n₁ n₁ ℂ) - S₁.A.map (algebraMap ℝ ℂ)))
    (h₂ : IsUnit (s • (1 : Matrix n₂ n₂ ℂ) - S₂.A.map (algebraMap ℝ ℂ))) :
    (blockDiag S₁ S₂).transferFunction s =
      fromBlocks (S₁.transferFunction s) 0 0 (S₂.transferFunction s) := by
  rw [transferFunction, blockDiag_A, inv_smul_one_sub_map_fromBlocks_zero₁₂ _ _ _ _ h₁ h₂]
  simp [blockDiag, fromBlocks_map, fromBlocks_multiply, fromBlocks_add, transferFunction]

/-- **The characteristic equation of the feedback loop.** Off the spectra of `A₁` and `A₂`,
`det (s I - A_cl) det (1 - σ D₂ D₁) = det (s I - A₁) det (s I - A₂) det (1 - σ H₂(s) H₁(s))`. -/
theorem det_feedback (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ p m) (σ : ℝ)
    (h : WellPosed S₁ S₂ σ) {s : ℂ}
    (h₁ : IsUnit (s • (1 : Matrix n₁ n₁ ℂ) - S₁.A.map (algebraMap ℝ ℂ)))
    (h₂ : IsUnit (s • (1 : Matrix n₂ n₂ ℂ) - S₂.A.map (algebraMap ℝ ℂ))) :
    det (s • (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ) - (feedback S₁ S₂ σ h).A.map (algebraMap ℝ ℂ)) *
        det (1 - (σ : ℂ) • (S₂.D.map (algebraMap ℝ ℂ) * S₁.D.map (algebraMap ℝ ℂ))) =
      det (s • (1 : Matrix n₁ n₁ ℂ) - S₁.A.map (algebraMap ℝ ℂ)) *
        det (s • (1 : Matrix n₂ n₂ ℂ) - S₂.A.map (algebraMap ℝ ℂ)) *
        det (1 - (σ : ℂ) • (S₂.transferFunction s * S₁.transferFunction s)) := by
  have hs : IsUnit (s • (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ) -
      (blockDiag S₁ S₂).A.map (algebraMap ℝ ℂ)) := by
    rw [isUnit_iff_isUnit_det, blockDiag_A, det_smul_one_sub_map_fromBlocks_zero₁₂]
    exact ((isUnit_iff_isUnit_det _).1 h₁).mul ((isUnit_iff_isUnit_det _).1 h₂)
  have e := det_closeLoop (blockDiag S₁ S₂) (loopMatrix σ)
    ((isUnit_one_sub_loopMatrix_mul_iff S₁ S₂ σ).2 h) hs
  rw [transferFunction_blockDiag S₁ S₂ h₁ h₂, map_loopMatrix, det_one_sub_loop] at e
  have eD : (blockDiag S₁ S₂).D.map (algebraMap ℝ ℂ) =
      fromBlocks (S₁.D.map (algebraMap ℝ ℂ)) 0 0 (S₂.D.map (algebraMap ℝ ℂ)) := by
    simp [blockDiag, fromBlocks_map]
  rw [eD, det_one_sub_loop] at e
  rwa [blockDiag_A, det_smul_one_sub_map_fromBlocks_zero₁₂] at e

/-- **Internal stability of a feedback loop from its characteristic equation.** If `A₁` and
`A₂` are Hurwitz, the loop is well-posed and `det (1 - σ H₂(s) H₁(s)) ≠ 0` on `re s ≥ 0`, then
every eigenvalue of the closed-loop state matrix has negative real part. -/
theorem feedback_isHurwitz_of_det_ne_zero {S₁ : LTISystem n₁ m p} {S₂ : LTISystem n₂ p m}
    {σ : ℝ} (h : WellPosed S₁ S₂ σ) (h₁ : IsHurwitz S₁.A) (h₂ : IsHurwitz S₂.A)
    (hL : ∀ s : ℂ, 0 ≤ s.re →
      det (1 - (σ : ℂ) • (S₂.transferFunction s * S₁.transferFunction s)) ≠ 0) :
    IsHurwitz (feedback S₁ S₂ σ h).A := by
  refine closeLoop_isHurwitz_of_det_ne_zero _ _ _ (isHurwitz_blockDiag h₁ h₂) fun s hs => ?_
  rw [transferFunction_blockDiag S₁ S₂ (isUnit_smul_one_sub_map_of_isHurwitz h₁ hs)
    (isUnit_smul_one_sub_map_of_isHurwitz h₂ hs), map_loopMatrix, det_one_sub_loop]
  exact hL s hs

end Determinant

/-! ### Small gain for SISO loops -/

section SmallGain

variable {n₁ n₂ m p : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  [Fintype m] [DecidableEq m] [Unique m] [Fintype p] [DecidableEq p] [Unique p]

/-- **Maximum modulus on the right half-plane.** A function holomorphic on `re s > -α` for some
`α > 0` and bounded on `re s ≥ 0` is bounded on `re s ≥ 0` by any bound on the imaginary axis. -/
private theorem norm_le_of_forall_norm_mul_I_le {f : ℂ → ℂ} {α K C : ℝ} (hα : 0 < α)
    (hd : DifferentiableOn ℂ f {s | -α < s.re}) (hK : ∀ s : ℂ, 0 ≤ s.re → ‖f s‖ ≤ K)
    (hC : ∀ ω : ℝ, ‖f (ω * I)‖ ≤ C) {s : ℂ} (hs : 0 ≤ s.re) : ‖f s‖ ≤ C := by
  have hcl : DiffContOnCl ℂ f {s : ℂ | 0 < s.re} := by
    refine DifferentiableOn.diffContOnCl (hd.mono ?_)
    rw [closure_setOfPred_lt_re]
    intro z (hz : 0 ≤ z.re)
    change -α < z.re
    linarith
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real hcl
    ⟨0, two_pos, 0, Asymptotics.IsBigO.of_bound K ?_⟩ ?_ hC hs
  · refine Filter.eventually_inf_principal.2 (Eventually.of_forall fun z (hz : 0 < z.re) => ?_)
    simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
    exact hK z hz.le
  · exact isBoundedUnder_of_eventually_le (a := K)
      ((eventually_ge_atTop (0 : ℝ)).mono fun x hx => hK x (by simpa using hx))

omit [DecidableEq p] in
/-- For SISO parts, `det (1 - σ H₂ H₁)` is the scalar `1 - σ h₂ h₁`. -/
private theorem det_one_sub_smul_mul_unique (σ : ℂ) (X : Matrix p m ℂ) (Y : Matrix m p ℂ) :
    det (1 - σ • (Y * X)) = 1 - σ * (Y default default * X default default) := by
  rw [det_unique]
  simp [Matrix.mul_apply]

/-- **Small-gain theorem, loop-gain form, for SISO loops.** Let `S₁` and `S₂` be
single-input single-output systems with Hurwitz state matrices in a well-posed feedback loop with
sign (or gain) `σ`. If the loop gain `L(iω) = σ H₂(iω) H₁(iω)` satisfies `|L(iω)| ≤ ρ` for every
real `ω`, with `ρ < 1`, then the closed loop is internally stable: its state matrix is Hurwitz.

The hypothesis bounds the loop transfer function on the imaginary axis, which is weaker than
bounding the product of the two peak gains. -/
theorem feedback_isHurwitz_of_norm_loop_le {S₁ : LTISystem n₁ m p} {S₂ : LTISystem n₂ p m}
    {σ ρ : ℝ} (h : WellPosed S₁ S₂ σ) (h₁ : IsHurwitz S₁.A) (h₂ : IsHurwitz S₂.A) (hρ : ρ < 1)
    (hL : ∀ ω : ℝ, ‖(σ : ℂ) * (S₂.transferFunction (ω * I) default default *
      S₁.transferFunction (ω * I) default default)‖ ≤ ρ) :
    IsHurwitz (feedback S₁ S₂ σ h).A := by
  obtain ⟨α₁, hα₁, hd₁, K₁, hK₁⟩ :=
    exists_norm_transferFunction_le_of_isHurwitz S₁ h₁ (default : p) (default : m)
  obtain ⟨α₂, hα₂, hd₂, K₂, hK₂⟩ :=
    exists_norm_transferFunction_le_of_isHurwitz S₂ h₂ (default : m) (default : p)
  set f : ℂ → ℂ := fun s => (σ : ℂ) * (S₂.transferFunction s default default *
    S₁.transferFunction s default default)
  have hd : DifferentiableOn ℂ f {s | -min α₁ α₂ < s.re} := by
    refine DifferentiableOn.const_mul (DifferentiableOn.mul (hd₂.mono ?_) (hd₁.mono ?_)) _ <;>
      intro s (hs : -min α₁ α₂ < s.re) <;> change _ < s.re
    · linarith [min_le_right α₁ α₂]
    · linarith [min_le_left α₁ α₂]
  have hK : ∀ s : ℂ, 0 ≤ s.re → ‖f s‖ ≤ ‖(σ : ℂ)‖ * (K₂ * K₁) := fun s hs => by
    simp only [f, norm_mul]
    gcongr
    · exact (norm_nonneg _).trans (hK₂ s hs)
    · exact hK₂ s hs
    · exact hK₁ s hs
  refine feedback_isHurwitz_of_det_ne_zero h h₁ h₂ fun s hs => ?_
  have hfs := norm_le_of_forall_norm_mul_I_le (lt_min hα₁ hα₂) hd hK hL hs
  rw [det_one_sub_smul_mul_unique, sub_ne_zero]
  intro e
  have : ‖f s‖ = 1 := by simp only [f]; rw [← e, norm_one]
  linarith

/-- **Small gain against a unit-bounded block, for SISO loops.** If `S₁` and `S₂` have Hurwitz
state matrices, `|H₁(iω)| ≤ ρ < 1` and `|H₂(iω)| ≤ 1` for every real `ω`, then every well-posed
feedback loop of `S₁` and `S₂` with `|σ| ≤ 1` is internally stable: the supplied realization
`S₁.feedback S₂ σ h` has a Hurwitz state matrix.

This is the small-gain step used in the sufficiency proof of
[DoyleFrancisTannenbaum1992], §4.2, Theorem 1. For a multiplicative perturbation
`P̃ = (1 + Δ W₂) P` of a plant in a loop with controller `C`, take `S₂` a realization of `Δ` and
`S₁` one of the transfer function `-W₂ T` that `Δ` sees, `T = P C / (1 + P C)` (Figures 4.4 and
4.5 there); then `|W₂ T(iω)| ≤ ρ < 1` and `‖Δ‖∞ ≤ 1` give internal stability of this `Δ`-loop.
The cited theorem concludes internal stability for every admissible perturbation of a nominal
internally stabilized plant. Identifying a particular feedback realization with that perturbed
plant–controller loop, up to a similarity of state and an exchange of signals, is client work
and is not done here; nor is the converse half of the cited theorem. -/
theorem feedback_isHurwitz_of_norm_le {S₁ : LTISystem n₁ m p} {S₂ : LTISystem n₂ p m}
    {σ ρ : ℝ} (h : WellPosed S₁ S₂ σ) (h₁ : IsHurwitz S₁.A) (h₂ : IsHurwitz S₂.A)
    (hσ : |σ| ≤ 1) (hρ : ρ < 1)
    (hS₁ : ∀ ω : ℝ, ‖S₁.transferFunction (ω * I) default default‖ ≤ ρ)
    (hS₂ : ∀ ω : ℝ, ‖S₂.transferFunction (ω * I) default default‖ ≤ 1) :
    IsHurwitz (feedback S₁ S₂ σ h).A := by
  refine feedback_isHurwitz_of_norm_loop_le h h₁ h₂ hρ fun ω => ?_
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hS₁ 0)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |σ| * (‖S₂.transferFunction (ω * I) default default‖ *
        ‖S₁.transferFunction (ω * I) default default‖) ≤ 1 * (1 * ρ) := by
        gcongr
        exacts [hS₂ ω, hS₁ ω]
    _ = ρ := by ring

end SmallGain

end Cslib.ForMathlib.LTISystem
