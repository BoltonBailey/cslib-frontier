/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ScatteringChecks
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Scattering data between the listed frequencies: passivity of interpolants

A Touchstone file lists scattering matrices at finitely many frequencies, and a point check
(`CslibFrontier.Languages.Electrical.ScatteringChecks`) says nothing between them. A statement
about a band is therefore about a stated **interpolation class**. This file treats the two
classes in use:

* **Real and imaginary parts, linearly** (`Cslib.Electrical.riInterp`): between listed points
  `(f₀, S₀)` and `(f₁, S₁)` the matrix at `f` is `S₀ + τ (S₁ - S₀)` with
  `τ = (f - f₀) / (f₁ - f₀)`. Passivity `1 - Sᴴ S ⪰ 0` is preserved: the passive matrices form a
  convex set, the unit ball of the spectral norm (`Cslib.Electrical.convex_passive`), so a matrix
  on the segment between two passive matrices is passive
  (`Cslib.Electrical.passive_riInterp`). With the exact checks over `ℚ(i)`, two `pass` verdicts
  at consecutive points give passivity on the whole segment
  (`Cslib.Electrical.passive_riInterp_of_passivityVerdict`).
* **Magnitude and phase, linearly** (`Cslib.Electrical.maInterp`, angles in radians): the entry
  `m e^{iθ}` interpolates `m` and `θ` separately. This does **not** preserve passivity
  even for valid (nonnegative) magnitudes
  (`Cslib.Electrical.exists_maInterp_not_passive`): the two-port with `|S₁₁| = |S₂₂| = 1/2`,
  `|S₂₁| = |S₁₂| = 7/10`, reflection phase `0` and transmission phase `+90°` at `f₀` and
  `-90°` at `f₁` has `1 - Sᴴ S = (13/50) 1` at both points (passive with margin), but at the
  midpoint the transmission phase is `0` and `S (1, 1) = (6/5)(1, 1)`. Linear interpolation of
  real and imaginary parts gives transmission `0` there instead.

A file's band statements must say which class they use; nothing here says anything about the
device between the points.

## Main definitions

* `Cslib.Electrical.riInterp`, `Cslib.Electrical.maInterp`.

## Main results

* `Cslib.Electrical.convex_passive`, `Cslib.Electrical.passive_riInterp`,
  `Cslib.Electrical.passive_riInterp_of_passivityVerdict`.
* `Cslib.Electrical.exists_maInterp_not_passive`.

## References

The convexity of the spectral-norm unit ball is standard; the proofs and the counterexample
here do not follow a source. The issue that motivates them
(cslib-community/cslib-frontier#10004) notes that LibreVNA interpolates its calibration terms in
magnitude and phase; no LibreVNA data is used.
-/

public section

open Matrix Complex ComplexConjugate
open scoped ComplexOrder

namespace Cslib.Electrical

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The passive scattering matrices form a convex set**: if `1 - Aᴴ A ⪰ 0` and `1 - Bᴴ B ⪰ 0`
then `1 - Sᴴ S ⪰ 0` for every convex combination `S = a A + b B`. -/
theorem convex_passive : Convex ℝ {S : Matrix n n ℂ | (1 - Sᴴ * S).PosSemidef} := by
  intro A hA B hB a b ha hb hab
  simp only [Set.mem_ofPred_eq, Cslib.LinearAlgebra.posSemidef_one_sub_iff] at hA hB ⊢
  intro v
  rw [add_mulVec, smul_mulVec, smul_mulVec, WithLp.toLp_add, WithLp.toLp_smul,
    WithLp.toLp_smul]
  calc _ ≤ ‖a • WithLp.toLp 2 (A *ᵥ v)‖ + ‖b • WithLp.toLp 2 (B *ᵥ v)‖ := norm_add_le _ _
    _ = a * ‖WithLp.toLp 2 (A *ᵥ v)‖ + b * ‖WithLp.toLp 2 (B *ᵥ v)‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ‖WithLp.toLp 2 v‖ + b * ‖WithLp.toLp 2 v‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (hA v) ha) (mul_le_mul_of_nonneg_left (hB v) hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

/-- **Linear interpolation of real and imaginary parts** between the listed points `(f₀, S₀)` and
`(f₁, S₁)`: `S₀ + τ (S₁ - S₀)` at `f`, with `τ = (f - f₀) / (f₁ - f₀)`. -/
@[expose] noncomputable def riInterp (f₀ f₁ : ℝ) (S₀ S₁ : Matrix n n ℂ) (f : ℝ) : Matrix n n ℂ :=
  S₀ + ((f - f₀) / (f₁ - f₀)) • (S₁ - S₀)

/-- **Passivity at two consecutive points gives passivity between them** for linear
interpolation of real and imaginary parts. -/
theorem passive_riInterp {f₀ f₁ f : ℝ} (hf : f₀ < f₁) (h₀ : f₀ ≤ f) (h₁ : f ≤ f₁)
    {S₀ S₁ : Matrix n n ℂ} (hS₀ : (1 - S₀ᴴ * S₀).PosSemidef) (hS₁ : (1 - S₁ᴴ * S₁).PosSemidef) :
    (1 - (riInterp f₀ f₁ S₀ S₁ f)ᴴ * riInterp f₀ f₁ S₀ S₁ f).PosSemidef := by
  have hd : 0 < f₁ - f₀ := sub_pos.2 hf
  set τ := (f - f₀) / (f₁ - f₀)
  have hτ0 : 0 ≤ τ := div_nonneg (by linarith) hd.le
  have hτ1 : τ ≤ 1 := (div_le_one hd).2 (by linarith)
  have e : riInterp f₀ f₁ S₀ S₁ f = (1 - τ) • S₀ + τ • S₁ := by
    rw [riInterp, smul_sub, sub_smul, one_smul]
    abel
  rw [e]
  exact convex_passive hS₀ hS₁ (by linarith) hτ0 (by ring)

local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

/-- **Exact checks at two consecutive points certify the segment**: if the passivity verdicts on
the Gaussian-rational matrices listed at `f₀` and `f₁` are `pass`, every linear interpolant of
real and imaginary parts between them is passive. -/
theorem passive_riInterp_of_passivityVerdict {k : ℕ} {f₀ f₁ f : ℝ} (hf : f₀ < f₁)
    (h₀ : f₀ ≤ f) (h₁ : f ≤ f₁) {S₀ S₁ : Matrix (Fin k) (Fin k) ℚi}
    (hS₀ : passivityVerdict S₀ = .pass) (hS₁ : passivityVerdict S₁ = .pass) :
    let S := riInterp f₀ f₁ (S₀.map LinearAlgebra.toComplex) (S₁.map LinearAlgebra.toComplex) f
    (1 - Sᴴ * S).PosSemidef :=
  passive_riInterp hf h₀ h₁ (norm_mulVec_le_of_passivityVerdict hS₀).1
    (norm_mulVec_le_of_passivityVerdict hS₁).1

/-- **Linear interpolation of magnitude and phase** between the listed points: the entry at `f`
is `m e^{iθ}` with `m = M₀ + τ (M₁ - M₀)` and `θ = Θ₀ + τ (Θ₁ - Θ₀)` (radians), with
`τ = (f - f₀) / (f₁ - f₀)`. -/
@[expose] noncomputable def maInterp (f₀ f₁ : ℝ) (M₀ M₁ Θ₀ Θ₁ : Matrix n n ℝ) (f : ℝ) :
    Matrix n n ℂ :=
  Matrix.of fun i j =>
    ((M₀ i j + (f - f₀) / (f₁ - f₀) * (M₁ i j - M₀ i j) : ℝ) : ℂ) *
      exp (((Θ₀ i j + (f - f₀) / (f₁ - f₀) * (Θ₁ i j - Θ₀ i j) : ℝ) : ℂ) * I)

/-- The magnitudes of the counterexample. -/
private noncomputable def cexM : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 7 / 10; 7 / 10, 1 / 2]

/-- The phases of the counterexample at `f₀` (transmission `+90°`). -/
private noncomputable def cexΘ₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, Real.pi / 2; Real.pi / 2, 0]

/-- The phases of the counterexample at `f₁` (transmission `-90°`). -/
private noncomputable def cexΘ₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -(Real.pi / 2); -(Real.pi / 2), 0]

private theorem one_sub_cex (c : ℂ) (hc : c * conj c = 1) (hr : conj c = -c) :
    1 - (!![1 / 2, 7 / 10 * c; 7 / 10 * c, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        !![1 / 2, 7 / 10 * c; 7 / 10 * c, 1 / 2] =
      (13 / 50 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hc' : conj c * c = 1 := by rw [mul_comm]; exact hc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [one_div, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.sub_apply, Nat.reduceAdd,
      ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_eq, one_apply_ne,
      Matrix.mul_apply, conjTranspose_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, RCLike.star_def, Fin.sum_univ_two, map_inv₀, map_ofNat, map_mul, map_div₀,
      zero_sub, neg_add_rev, Matrix.smul_apply, smul_eq_mul, mul_one, mul_zero] <;>
    first
    | linear_combination (-(49 / 100 : ℂ)) * hc'
    | linear_combination (-(7 / 20 : ℂ)) * hr

/-- **Magnitude/phase interpolation does not preserve passivity.** There are two listed points,
with entrywise nonnegative magnitudes and passive with margin (`1 - Sᴴ S = (13/50) 1` at both),
whose magnitude/phase interpolant is not passive at the midpoint. -/
theorem exists_maInterp_not_passive :
    ∃ M₀ M₁ Θ₀ Θ₁ : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 ≤ M₀ i j) ∧ (∀ i j, 0 ≤ M₁ i j) ∧
      1 - (maInterp 0 2 M₀ M₁ Θ₀ Θ₁ 0)ᴴ * maInterp 0 2 M₀ M₁ Θ₀ Θ₁ 0 =
          (13 / 50 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
        1 - (maInterp 0 2 M₀ M₁ Θ₀ Θ₁ 2)ᴴ * maInterp 0 2 M₀ M₁ Θ₀ Θ₁ 2 =
          (13 / 50 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
        ¬ (1 - (maInterp 0 2 M₀ M₁ Θ₀ Θ₁ 1)ᴴ * maInterp 0 2 M₀ M₁ Θ₀ Θ₁ 1).PosSemidef := by
  have hM : ∀ i j, 0 ≤ cexM i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [cexM]
  refine ⟨cexM, cexM, cexΘ₀, cexΘ₁, hM, hM, ?_, ?_, ?_⟩
  · have e : maInterp 0 2 cexM cexM cexΘ₀ cexΘ₁ 0 = !![1 / 2, 7 / 10 * I; 7 / 10 * I, 1 / 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [maInterp, cexM, cexΘ₀, cexΘ₁, exp_pi_div_two_mul_I]
    rw [e]
    exact one_sub_cex I (by simp) (by simp)
  · have e : maInterp 0 2 cexM cexM cexΘ₀ cexΘ₁ 2 =
        !![1 / 2, 7 / 10 * (-I); 7 / 10 * (-I), 1 / 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [maInterp, cexM, cexΘ₀, cexΘ₁, exp_neg, exp_pi_div_two_mul_I, inv_I]
    rw [e]
    exact one_sub_cex (-I) (by simp) (by simp)
  · have e : maInterp 0 2 cexM cexM cexΘ₀ cexΘ₁ 1 = !![1 / 2, 7 / 10; 7 / 10, 1 / 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [maInterp, cexM, cexΘ₀, cexΘ₁] <;> ring_nf <;> simp
    rw [e]
    intro h
    have := h.dotProduct_mulVec_nonneg ![1, 1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, map_div₀, map_ofNat] at this
    norm_num [Complex.le_def] at this

end Cslib.Electrical
