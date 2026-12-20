/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.BoundedRealCertificate
public import CslibFrontier.Foundations.Analysis.ODE.PositiveReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Kernel-checked passivity: positive-real certificates and passivity violation witnesses

For a square rational model `G : Cslib.LinearAlgebra.RatLTI n m m` (as many outputs as inputs,
for instance port voltages and currents of an `m`-port), a `Cslib.LinearAlgebra.PositiveRealCert`
lists

* a storage matrix `P` with an `LDLᵀ` witness for `P ⪰ 0`;
* an `LDLᵀ` witness for the negated positive-real matrix
  `-[[Aᵀ P + P A, P B - Cᵀ], [Bᵀ P - C, -(D + Dᵀ)]] ⪰ 0`, of size `n + m`.

The checker `PositiveRealCert.check` recomputes the four blocks of the negated matrix from `G` and
`P` (`Cslib.LinearAlgebra.RatLTI.positiveRealRows`, laid out with `Matrix.fromBlocks` as in
`Cslib.LinearAlgebra.submatrix_ofLists_ofFn`) and runs the dense checkers of
`CslibFrontier.Algorithms.LinearAlgebra.LDLCertificate` on them. Acceptance gives, through the
positive-real lemma of `CslibFrontier.Foundations.Analysis.ODE.PositiveReal`:

* **passivity**: `∫₀ᵀ ⟪u, y⟫ ≥ 0` for every solution from the zero initial state driven by a
  continuous input (`PositiveRealCert.isPassive`), with no stability hypothesis;
* **positive realness**: `H(i ω) + H(i ω)ᴴ ⪰ 0` wherever `i ω I - A` is invertible
  (`PositiveRealCert.posSemidef_transferFunction_add_conjTranspose_of_isUnit`), so at every
  real `ω` when `A` is Hurwitz (`PositiveRealCert.posSemidef_transferFunction_add_conjTranspose`);
* **feedback**: the negative-feedback loop of two certified models is passive
  (`PositiveRealCert.isPassive_feedback`).

## Passivity violation witnesses

The positive-real lemma is only proved in the soundness direction, so a rejected certificate
refutes nothing. A frequency `ω ∈ ℚ` and a port phasor `v ∈ ℚ(i)ᵐ`, given as a
`Cslib.LinearAlgebra.GainWitness`, refute positive realness directly.
`GainWitness.checkPassivity` evaluates `z = v* χ(i ω) H(i ω) v` exactly in
`ℚ(i) = QuadraticAlgebra ℚ (-1) 0` (`GainWitness.portValue`, from the response
`GainWitness.response` of the gain witness check), and the value `χ(i ω)` of the
characteristic polynomial (`Cslib.LinearAlgebra.evalImag`). It accepts when
`i ω I - A` is invertible (`RatLTI.pointOk`) and `Re (z conj χ(i ω)) < 0`. Since
`Re (v* H(i ω) v) = Re (z conj χ(i ω)) / |χ(i ω)|²`, then `Re (v* H(i ω) v) < 0`
(`GainWitness.re_star_dotProduct_transferFunction_mulVec_lt_zero`), the Hermitian part of
`H(i ω)` is not positive semidefinite
(`GainWitness.not_posSemidef_transferFunction_add_conjTranspose`) and no positive-real
certificate is accepted (`PositiveRealCert.check_eq_false_of_checkPassivity`). None of this needs
a stability hypothesis. For an admittance model, with port voltages as inputs and inward port
currents as outputs, the model then delivers net power to its environment when its ports are
driven at `ω` by the phasor `v`. If moreover `A` is Hurwitz, the model is not passive
(`GainWitness.not_isPassive`); when `ω ≠ 0` or `v` is real, the sinusoidal input
`u(t) = Re (v e^{i ω t})` from rest itself has `∫₀ᵀ ⟪u, y⟫ < 0` for every long enough `T`
(`GainWitness.exists_integral_lt_zero`). Witnesses are supplied by an untrusted tool (for
instance an eigenvector of the Hermitian part for its most negative eigenvalue); no search is
done here.

## Scope

Only the dense checker is used. Positive realness is concluded on the imaginary axis `s = i ω`,
`ω` real (see `CslibFrontier.Foundations.Analysis.ODE.PositiveReal` for how this relates to the
condition on `Re s > 0`). The converse of the positive-real lemma, the existence of a real
symmetric storage matrix `P` satisfying the LMI for a passive minimal model, is not formalized,
nor is the existence of accepted rational witness data. The parallel connection of passive
systems is not treated.

## Main definitions

* `Cslib.LinearAlgebra.RatLTI.positiveRealRows`
* `Cslib.LinearAlgebra.PositiveRealCert`, `PositiveRealCert.check`
* `Cslib.LinearAlgebra.GainWitness.portValue`, `Cslib.LinearAlgebra.GainWitness.checkPassivity`

## Main results

* `Cslib.LinearAlgebra.RatLTI.map_ofLists_positiveRealRows`: the recomputed rows are the negated
  positive-real matrix.
* `PositiveRealCert.sound`, `PositiveRealCert.isPassive`,
  `PositiveRealCert.posSemidef_transferFunction_add_conjTranspose_of_isUnit`,
  `PositiveRealCert.posSemidef_transferFunction_add_conjTranspose`,
  `PositiveRealCert.isPassive_feedback`
* `GainWitness.re_star_dotProduct_transferFunction_mulVec_lt_zero`,
  `GainWitness.not_posSemidef_transferFunction_add_conjTranspose`,
  `PositiveRealCert.check_eq_false_of_checkPassivity`
* `GainWitness.exists_integral_lt_zero`, `GainWitness.not_isPassive`: the time-domain violation
  for a stable model.
-/

public section

open Matrix Mathlib.Tactic.Matrix Polynomial Complex
open Cslib.ForMathlib.Matrix (IsHurwitz)
open Cslib.ForMathlib.LTISystem (IsPassive positiveRealMatrix WellPosed feedback sinusoid)
open scoped ComplexOrder

namespace Cslib.LinearAlgebra

/-! ### The positive-real rows -/

namespace RatLTI

variable {n m : ℕ} (G : RatLTI n m m)

/-- The rows of the negated positive-real matrix
`-[[Aᵀ P + P A, P B - Cᵀ], [Bᵀ P - C, -(D + Dᵀ)]]` of a square model `G` for the storage matrix
with rows `P`, recomputed blockwise. -/
@[expose] def positiveRealRows (P : List (List ℚ)) : List (List ℚ) :=
  List.ofFn fun i : Fin (n + m) => List.ofFn fun j : Fin (n + m) =>
    fromBlocks (ofLists n n (lyapunovResidual n G.A P))
      (ofLists n m (rowsMap₂ (· - ·) n m (ListMatrix.transpose n G.C) (rowsMul n n m P G.B)))
      (ofLists m n (rowsMap₂ (· - ·) m n G.C (rowsMul m n n (ListMatrix.transpose m G.B) P)))
      (ofLists m m (rowsMap₂ (· + ·) m m G.D (ListMatrix.transpose m G.D)))
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

/-- **The recomputed rows are the negated positive-real matrix**, over `ℝ`, read through
`finSumFinEquiv`. -/
theorem map_ofLists_positiveRealRows (P : List (List ℚ)) :
    ((ofLists (n + m) (n + m) (G.positiveRealRows P)).map ((↑) : ℚ → ℝ)).submatrix
        finSumFinEquiv finSumFinEquiv =
      -positiveRealMatrix G.toSystem ((ofLists n n P).map (↑)) := by
  rw [submatrix_map, positiveRealRows, submatrix_ofLists_ofFn, fromBlocks_map,
    positiveRealMatrix, fromBlocks_neg]
  simp only [ofLists_rowsMap₂, ofLists_lyapunovResidual, ofLists_rowsMul, ofLists_transpose]
  congr 1 <;> ext i j <;> simp [toSystem, Matrix.mul_apply]

end RatLTI

/-! ### Positive-real certificates -/

/-- A **positive-real certificate** for a square rational model: a storage matrix `P` with an
`LDLᵀ` witness for `P ⪰ 0`, and an `LDLᵀ` witness for the negated positive-real matrix. -/
structure PositiveRealCert where
  /-- The rows of the storage matrix `P`. -/
  P : List (List ℚ)
  /-- A witness for `P ⪰ 0`. -/
  storage : LDLCert
  /-- A witness for `-[[Aᵀ P + P A, P B - Cᵀ], [Bᵀ P - C, -(D + Dᵀ)]] ⪰ 0`. -/
  lmi : LDLCert

namespace PositiveRealCert

variable {n m : ℕ} (c : PositiveRealCert) (G : RatLTI n m m)

/-- Whether `c` certifies passivity of `G`: `P ⪰ 0` and the negated positive-real matrix,
recomputed from `G` and `P`, is positive semidefinite. -/
@[expose] def check : Bool :=
  c.storage.checkPosSemidef n c.P && c.lmi.checkPosSemidef (n + m) (G.positiveRealRows c.P)

variable {c G}

/-- **Soundness of the checker.** An accepted certificate gives `P ⪰ 0` and a negative
semidefinite positive-real matrix, over `ℝ`. -/
theorem sound (h : c.check G = true) :
    ((ofLists n n c.P).map ((↑) : ℚ → ℝ)).PosSemidef ∧
      (-positiveRealMatrix G.toSystem ((ofLists n n c.P).map (↑))).PosSemidef := by
  simp only [check, Bool.and_eq_true] at h
  refine ⟨c.storage.posSemidef_of_checkPosSemidef h.1, ?_⟩
  rw [← G.map_ofLists_positiveRealRows]
  exact (c.lmi.posSemidef_of_checkPosSemidef h.2).submatrix _

/-- **Passivity from an accepted certificate.** If the kernel accepts `c` for `G`, then
`∫₀ᵀ ⟪u, y⟫ ≥ 0` for every solution from the zero initial state driven by a continuous input. -/
theorem isPassive (h : c.check G = true) : IsPassive G.toSystem :=
  have ⟨hP, hM⟩ := sound h
  Cslib.ForMathlib.LTISystem.isPassive_of_positiveReal hP hM

/-- **Positive realness at one frequency from an accepted certificate**: `H(i ω) + H(i ω)ᴴ ⪰ 0`
wherever `i ω I - A` is invertible. No stability hypothesis is needed. -/
theorem posSemidef_transferFunction_add_conjTranspose_of_isUnit (h : c.check G = true) {ω : ℝ}
    (hω : IsUnit (((ω : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      G.toSystem.A.map (algebraMap ℝ ℂ))) :
    (G.toSystem.transferFunction (ω * I) + (G.toSystem.transferFunction (ω * I))ᴴ).PosSemidef :=
  Cslib.ForMathlib.LTISystem.posSemidef_transferFunction_add_conjTranspose_of_isUnit (sound h).2 hω

/-- **Positive realness on the whole axis from an accepted certificate.** If the kernel accepts
`c` for `G` and `A` is Hurwitz, then `H(i ω) + H(i ω)ᴴ ⪰ 0` for every real `ω`. -/
theorem posSemidef_transferFunction_add_conjTranspose (h : c.check G = true)
    (hA : IsHurwitz G.toSystem.A) (ω : ℝ) :
    (G.toSystem.transferFunction (ω * I) + (G.toSystem.transferFunction (ω * I))ᴴ).PosSemidef :=
  Cslib.ForMathlib.LTISystem.posSemidef_transferFunction_add_conjTranspose hA (sound h).2 ω

/-- **Negative feedback of two certified models is passive.** If positive-real certificates are
accepted for `G₁` and `G₂`, every well-posed loop `u₁ = r₁ - y₂`, `u₂ = r₂ + y₁` is passive from
`(r₁, r₂)` to `(y₁, y₂)`. -/
theorem isPassive_feedback {n₁ n₂ : ℕ} {G₁ : RatLTI n₁ m m} {G₂ : RatLTI n₂ m m}
    {c₁ c₂ : PositiveRealCert} (h₁ : c₁.check G₁ = true) (h₂ : c₂.check G₂ = true)
    (hw : WellPosed G₁.toSystem G₂.toSystem (-1)) :
    IsPassive (feedback G₁.toSystem G₂.toSystem (-1) hw) :=
  (isPassive h₁).feedback (isPassive h₂) hw

end PositiveRealCert

/-! ### Passivity violation witnesses -/

namespace GainWitness

variable {n m : ℕ} (w : GainWitness) (G : RatLTI n m m)

/-- `z = v* χ(i ω) H(i ω) v = Σᵢ conj vᵢ Σⱼ num_ij(i ω) vⱼ`, exactly in `ℚ(i)`. -/
@[expose] def portValue : QuadraticAlgebra ℚ (-1) 0 :=
  ((List.finRange m).map fun i : Fin m => star (w.entry i) * w.response G i).sum

/-- **The passivity witness check**: `i ω I - A` is invertible (`RatLTI.pointOk` on the whole
axis) and `Re (z conj χ(i ω)) < 0` for `z = v* χ(i ω) H(i ω) v`, i.e. `Re (v* H(i ω) v) < 0`. -/
@[expose] def checkPassivity : Bool :=
  G.pointOk ⟨0, none⟩ w.ω &&
    decide ((w.portValue G * star (evalImag G.charCoeffs w.ω)).re < 0)

variable {w G}

private theorem portValue_eq :
    w.portValue G = ∑ i : Fin m, star (w.entry i) * w.response G i := by
  rw [portValue, Fin.sum_univ_def]

/-- **An accepted passivity witness has negative power.** If the kernel accepts `w` for `G`, then
`i ω I - A` is invertible and `Re (v* H(i ω) v) < 0` for the witness phasor `v`. -/
theorem re_star_dotProduct_transferFunction_mulVec_lt_zero (h : w.checkPassivity G = true) :
    IsUnit ((((w.ω : ℝ) : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        G.toSystem.A.map (algebraMap ℝ ℂ)) ∧
      (star (w.vec m) ⬝ᵥ
        (G.toSystem.transferFunction (((w.ω : ℝ) : ℂ) * I) *ᵥ w.vec m)).re < 0 := by
  simp only [checkPassivity, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, -, hχ, -, hU⟩ := G.pointOk_sound h.1
  refine ⟨hU, ?_⟩
  set χ := aeval (((w.ω : ℝ) : ℂ) * I) (ofCoeffList G.charCoeffs)
  have hz : star (w.vec m) ⬝ᵥ (G.toSystem.transferFunction (((w.ω : ℝ) : ℂ) * I) *ᵥ w.vec m) =
      toComplex (w.portValue G) / χ := by
    sum_ring [dotProduct, transferFunction_mulVec_apply h.1, Pi.star_apply, portValue_eq,
      map_sum, map_mul, div_eq_mul_inv, vec_eq, toComplex_star]
  have hχe : χ = toComplex (evalImag G.charCoeffs w.ω) := aeval_evalImag _ _
  have hQ : (0 : ℝ) < normSq χ := normSq_pos.2 hχ
  have hlt := h.2
  rw [hz, div_re, ← add_div]
  refine div_neg_of_neg_of_pos ?_ hQ
  rw [hχe, toComplex_apply, toComplex_apply]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at hlt
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, zero_add, add_zero]
  cast_linarith only [hlt]

/-- **An accepted passivity witness refutes positive realness**: at the witness frequency, where
`i ω I - A` is invertible, the Hermitian part `H(i ω) + H(i ω)ᴴ` is not positive semidefinite. -/
theorem not_posSemidef_transferFunction_add_conjTranspose (h : w.checkPassivity G = true) :
    ¬ (G.toSystem.transferFunction (((w.ω : ℝ) : ℂ) * I) +
      (G.toSystem.transferFunction (((w.ω : ℝ) : ℂ) * I))ᴴ).PosSemidef := by
  rw [Cslib.ForMathlib.Matrix.posSemidef_add_conjTranspose_iff, not_forall]
  exact ⟨w.vec m, not_le.2 (re_star_dotProduct_transferFunction_mulVec_lt_zero h).2⟩

/-- **An accepted passivity witness rules out every positive-real certificate**: if the kernel
accepts `w` for `G`, it rejects every `c : PositiveRealCert`. -/
theorem _root_.Cslib.LinearAlgebra.PositiveRealCert.check_eq_false_of_checkPassivity
    (h : w.checkPassivity G = true) (c : PositiveRealCert) : c.check G = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  obtain ⟨hU, hlt⟩ := re_star_dotProduct_transferFunction_mulVec_lt_zero h
  exact (not_posSemidef_transferFunction_add_conjTranspose h)
    (c.posSemidef_transferFunction_add_conjTranspose_of_isUnit hc hU)

private theorem real_or_ne_zero (hω : w.ω ≠ 0 ∨ ∀ j : Fin m, w.im.getD j 0 = 0) :
    ((w.ω : ℝ) ≠ 0 ∨ ∀ j, (w.vec m j).im = 0) := by
  rcases hω with h | h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr fun j => by simpa [vec] using h j

/-- **An accepted passivity witness gives a violating input.** If the kernel accepts `w` for `G`,
`A` is Hurwitz, and `ω ≠ 0` or the witness phasor `v` is real (every `w.im.getD j 0` is `0`),
then the solution from the zero initial state driven by `u(t) = Re (v e^{i ω t})`
(`Cslib.ForMathlib.LTISystem.sinusoid`) has `∫₀ᵀ ⟪u, y⟫ < 0` for every long enough horizon `T`. -/
theorem exists_integral_lt_zero (h : w.checkPassivity G = true) (hA : IsHurwitz G.toSystem.A)
    (hω : w.ω ≠ 0 ∨ ∀ j : Fin m, w.im.getD j 0 = 0) {x : ℝ → Fin n → ℝ}
    (hx : G.toSystem.IsSolutionOn (sinusoid (w.vec m) w.ω) x (Set.Ici 0))
    (hx₀ : x 0 = 0) :
    ∃ T₀, ∀ T ≥ T₀, ∫ t in 0..T, sinusoid (w.vec m) w.ω t ⬝ᵥ
      (G.toSystem.C *ᵥ x t + G.toSystem.D *ᵥ sinusoid (w.vec m) w.ω t) < 0 :=
  Cslib.ForMathlib.LTISystem.exists_integral_lt_zero_of_re_lt_zero hA
    (re_star_dotProduct_transferFunction_mulVec_lt_zero h).2 (real_or_ne_zero hω) hx hx₀

/-- **An accepted passivity witness refutes passivity** of a model with Hurwitz `A`. -/
theorem not_isPassive (h : w.checkPassivity G = true) (hA : IsHurwitz G.toSystem.A) :
    ¬ IsPassive G.toSystem :=
  Cslib.ForMathlib.LTISystem.not_isPassive_of_re_lt_zero hA
    (re_star_dotProduct_transferFunction_mulVec_lt_zero h).2

end GainWitness

end Cslib.LinearAlgebra
