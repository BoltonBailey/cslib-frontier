/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ReflectometerCalibration.TwoPortUncertainty
import CslibFrontier.Foundations.Analysis.Normed.Perturbation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# SOLT calibration with noisy readings: term errors and the two-port bound

`TwoPortUncertainty` bounds every entry of a corrected two-port matrix from *declared* bounds
`dD, dS, dR, dL, dT, dI` on the errors of the twelve estimated terms (`TwoPortTol`). This file
produces those bounds for an SOLT calibration whose standards are only known up to tolerances and
whose readings (of the standards and of the through) are noisy, and chains them with
`norm_correct_sub_le_twoPortBound`. Everything is a posteriori: the bounds are computed from the
recorded readings, the definitions, the estimate and the declared tolerances only (`SOLTTol`).

## Port terms

The true one-port box `e` of a port, the TRUE standards `x` and the EXACT readings `μ` satisfy the
linear OSL system `oslRow x μ * oslUnknowns e = μ` in the unknowns `(D, S, D S - R)`
(`OnePortError.oslRow_mul_oslUnknowns`, from `OnePortError.measure_linear`). The estimate's
unknowns are compared with them by an a posteriori bound for a perturbed `3 × 3` linear system
(`norm_sub_le_of_approxInverse`): with any approximate inverse `N` of the computed system,
entrywise bounds on the perturbations of the matrix (`|x μ - c m| ≤ (|c| + r) η + |m| r` for a
standard within `r` of its definition `c` and a reading within `η`) and of the right-hand side,
and a fixed point `a + Λ ε ≤ ε` with `Λ < 1`, each unknown is within `a + Λ ε`. The tracking
error follows from those of `D`, `S` and `D S - R`.

## Receiver match and transmission tracking

The through is defined as flush (`[[0, 1], [1, 0]]`), and the true through is within declared
tolerances of it: `|St_ii| ≤ tR`, `|St_ji - 1| ≤ tT`. Driving port `i`, the through's input
reflection `Γ_in` (the through terminated by the receiver match `L_i`) is read at port `i`, and
correcting that reading with the estimated box gives `Γ̂`. Then
* `|Γ_in - Γ̂|` is bounded by `OnePortError.norm_sub_correct_le`, an a posteriori bound for a
  correction with an estimated box that needs no bound on `|Γ_in|`;
* `|L_i - Γ_in|` is bounded by the through's mismatch alone (`norm_sub_terminate_le`);
* `T_i = (μ_ji - I_i) (1 - S_i Γ_in) (1 - St_jj L_i) / St_ji` (`measure_rev`) is compared with
  `T̂_i = (M_ji - Î_i) (1 - Ŝ_i Γ̂)`, the SOLT solve for a flush through, term by term.

## Rational evaluation and the end-to-end bound

`SOLTData` holds the estimate, the definitions and the recorded readings (Gaussian rationals) and
the certificates `N`, `ε` (any values are sound); `SOLTTol` the declared tolerances, including a
bound `ι` on the isolation, at calibration and at measurement (the solve takes `Î = 0` when no
isolation standard is measured), and a bound `sw` on the change of every other term between
calibration and measurement. `SOLTData.tol` is the resulting `TwoPortTol` and `soltCheck` decides
the side conditions, moduli rounded outward by `Cslib.LinearAlgebra.gaussNormAbove` and
`Cslib.LinearAlgebra.gaussNormBelow`. `norm_correct_sub_le_soltBound`: if `soltCheck` and
`twoPortCheck` accept, then for every true model at calibration and at measurement, true standards
and through within the tolerances (`SOLTSetting`) and every device `A` with `|A_rs| ≤ 1` read within
`ηm` without a resonance, every entry of the corrected matrix is within
`twoPortBound (d.tol q) (ofData Ê M)` of the device's.

## Main definitions

* `Cslib.Electrical.Reflectometer.oslUnknowns`, `Cslib.Electrical.Reflectometer.oslRow`.
* `Cslib.Electrical.Reflectometer.SOLTTol`, `Cslib.Electrical.Reflectometer.SOLTData`,
  `Cslib.Electrical.Reflectometer.SOLTData.tol`, `Cslib.Electrical.Reflectometer.soltCheck`,
  `Cslib.Electrical.Reflectometer.SOLTSetting`.

## Main results

* `Cslib.Electrical.Reflectometer.norm_sub_le_of_approxInverse`: the perturbed linear solve.
* `Cslib.Electrical.Reflectometer.OnePortError.norm_sub_correct_le`: the a posteriori correction.
* `Cslib.Electrical.Reflectometer.norm_sub_terminate_le`: the through's mismatch.
* `Cslib.Electrical.Reflectometer.norm_correct_sub_le_soltBound`: the end-to-end bound.

## References

* [Hewlett-Packard, *Applying Error Correction to Network Analyzer
  Measurements*][HewlettPackard1997], for the forward and reverse 12-term model (p. 6, Figure 5)
  and the short, open, load and through standards of the full two-port calibration (p. 7,
  Figure 6). The bounds and their proofs are original.
-/

public section

namespace Cslib.Electrical.Reflectometer

open Cslib.ForMathlib (norm_div_le_of_le norm_le_add_of_le sub_le_norm_of_le)
open Cslib.LinearAlgebra
  (gaussNormAbove gaussNormBelow toComplex norm_toComplex_le_sqrtAbove sqrtBelow_le_norm_toComplex)

/-! ## The OSL system -/

section Field

variable {K : Type*} [Field K]

/-- The unknowns `(D, S, D S - R)` of the linear OSL system of a box. -/
@[expose] def oslUnknowns (e : OnePortError K) : Fin 3 → K := ![e.D, e.S, e.D * e.S - e.R]

/-- Row `k` of the linear OSL system for standards `x` read as `μ`: `(1, x_k μ_k, -x_k)`. -/
@[expose] def oslRow (x μ : Fin 3 → K) (k : Fin 3) : Fin 3 → K := ![1, x k * μ k, -x k]

/-- The box solves its OSL system with the true standards and their exact readings. -/
theorem OnePortError.oslRow_mul_oslUnknowns (e : OnePortError K) {x : Fin 3 → K} {k : Fin 3}
    (hx : 1 - e.S * x k ≠ 0) :
    ∑ l, oslRow x (fun k => e.measure (x k)) k l * oslUnknowns e l = e.measure (x k) := by
  have h := e.measure_linear hx
  simp only [oslRow, oslUnknowns, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination -h

end Field

/-! ## Norm bounds over a normed field -/

section Norm

variable {𝕜 : Type*} [NormedField 𝕜]

/-- **A posteriori error of a `3 × 3` linear solve.** The true `u` solves `V u = y`; `û` is any
candidate, `V'` and `ŷ` the computed system and `N` any approximate inverse of `V'`. If
`|V - V'| ≤ Δ` and `|y - ŷ| ≤ η` entrywise, `a` bounds `N` applied to the residual, `Λ` bounds
`1 - N V` and `a + Λ ε ≤ ε` with `Λ < 1`, then `|u_j - û_j| ≤ a_j + Λ_j ε`. -/
theorem norm_sub_le_of_approxInverse {V V' N : Fin 3 → Fin 3 → 𝕜} {u û y ŷ : Fin 3 → 𝕜}
    (hu : ∀ k, ∑ l, V k l * u l = y k) {Δ : Fin 3 → Fin 3 → ℝ}
    (hΔ : ∀ k l, ‖V k l - V' k l‖ ≤ Δ k l) {η : Fin 3 → ℝ} (hy : ∀ k, ‖y k - ŷ k‖ ≤ η k)
    {a Λ : Fin 3 → ℝ} {ε : ℝ}
    (ha : ∀ j, ∑ k, ‖N j k‖ * (η k + ‖ŷ k - ∑ l, V' k l * û l‖ + ∑ l, Δ k l * ‖û l‖) ≤ a j)
    (hΛ : ∀ j, ∑ k, (‖(if j = k then 1 else 0) - ∑ l, N j l * V' l k‖ +
      ∑ l, ‖N j l‖ * Δ l k) ≤ Λ j)
    (hΛ1 : ∀ j, Λ j < 1) (hε : ∀ j, a j + Λ j * ε ≤ ε) (j : Fin 3) :
    ‖u j - û j‖ ≤ a j + Λ j * ε := by
  have hres (k : Fin 3) : ‖y k - ∑ l, V k l * û l‖ ≤
      η k + ‖ŷ k - ∑ l, V' k l * û l‖ + ∑ l, Δ k l * ‖û l‖ := by
    have e : y k - ∑ l, V k l * û l = (y k - ŷ k) + (ŷ k - ∑ l, V' k l * û l) -
        ∑ l, (V k l - V' k l) * û l := by
      simp only [Fin.sum_univ_three]
      ring
    rw [e]
    exact norm_sub_le_of_le (norm_add_le_of_le (hy k) le_rfl)
      (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le (hΔ k l) le_rfl)
  have hM (j k : Fin 3) : ‖(if j = k then (1 : 𝕜) else 0) - ∑ l, N j l * V l k‖ ≤
      ‖(if j = k then 1 else 0) - ∑ l, N j l * V' l k‖ + ∑ l, ‖N j l‖ * Δ l k := by
    have e : (if j = k then (1 : 𝕜) else 0) - ∑ l, N j l * V l k =
        ((if j = k then 1 else 0) - ∑ l, N j l * V' l k) - ∑ l, N j l * (V l k - V' l k) := by
      simp only [Fin.sum_univ_three]
      ring
    rw [e]
    exact norm_sub_le_of_le le_rfl
      (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le le_rfl (hΔ l k))
  have hid (j : Fin 3) : u j - û j = ∑ k, N j k * (y k - ∑ l, V k l * û l) +
      ∑ k, ((if j = k then 1 else 0) - ∑ l, N j l * V l k) * (u k - û k) := by
    simp only [← hu, Fin.sum_univ_three]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] <;> ring
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun k => ‖u k - û k‖)
    Finset.univ_nonempty
  have hΛ0 (j : Fin 3) : 0 ≤ Λ j := le_trans (Finset.sum_nonneg fun k _ => add_nonneg
    (norm_nonneg _) (Finset.sum_nonneg fun l _ => mul_nonneg (norm_nonneg _)
      ((norm_nonneg _).trans (hΔ l k)))) (hΛ j)
  have hg (j : Fin 3) : ‖u j - û j‖ ≤ a j + Λ j * ‖u j0 - û j0‖ := by
    rw [hid j]
    refine norm_add_le_of_le ((norm_sum_le_of_le _ fun k _ =>
      norm_mul_le_of_le le_rfl (hres k)).trans (ha j)) ((norm_sum_le_of_le _ fun k _ =>
        norm_mul_le_of_le (hM j k) (hj0 k (Finset.mem_univ _))).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hΛ j) (norm_nonneg _)
  have hG : ‖u j0 - û j0‖ ≤ ε := by
    nlinarith [hg j0, hε j0, hΛ1 j0]
  exact (hg j).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hG (hΛ0 j)))

/-- The row perturbation of the OSL system: `|x μ - c m| ≤ (|c| + r) η + |m| r`. -/
private theorem norm_mul_sub_mul_le {x c μ m : 𝕜} {r η cn mn : ℝ} (hx : ‖x - c‖ ≤ r)
    (hμ : ‖μ - m‖ ≤ η) (hc : ‖c‖ ≤ cn) (hm : ‖m‖ ≤ mn) :
    ‖x * μ - c * m‖ ≤ (cn + r) * η + mn * r := by
  rw [show x * μ - c * m = x * (μ - m) + m * (x - c) by ring]
  exact norm_add_le_of_le
    (norm_mul_le_of_le (norm_le_add_of_le hc ((norm_sub_rev _ _).trans_le hx)) hμ)
    (norm_mul_le_of_le hm hx)

/-- The tracking error from the errors of `D`, `S` and `D S - R`. -/
private theorem norm_R_sub_le {e ê : OnePortError 𝕜} {dD dS dδ sn dn : ℝ}
    (hD : ‖e.D - ê.D‖ ≤ dD) (hS : ‖e.S - ê.S‖ ≤ dS)
    (hδ : ‖(e.D * e.S - e.R) - (ê.D * ê.S - ê.R)‖ ≤ dδ) (hsn : ‖ê.S‖ ≤ sn) (hdn : ‖ê.D‖ ≤ dn) :
    ‖e.R - ê.R‖ ≤ dD * (sn + dS) + dn * dS + dδ := by
  rw [show e.R - ê.R = (e.D * e.S - ê.D * ê.S) -
    ((e.D * e.S - e.R) - (ê.D * ê.S - ê.R)) by ring]
  exact (norm_sub_le_of_le (norm_mul_sub_mul_le hD hS hdn hsn) hδ).trans_eq (by ring)

/-- **A posteriori correction error.** A load `Γ` is read through the true box `e`, the
recorded reading `w` is within `η` of that reading, and the estimate `ê` is within `dD`, `dS`,
`dR` of `e`. With `Δ = dR + dS |w - D̂| + (|Ŝ| + dS) (η + dD)` below a lower bound `dlo` of the
correction's denominator `|R̂ + Ŝ (w - D̂)|`,
`|Γ - ê.correct w| ≤ ((η + dD) + |ê.correct w| Δ) / (dlo - Δ)`. No bound on `|Γ|` is needed. -/
theorem OnePortError.norm_sub_correct_le {e ê : OnePortError 𝕜} {Γ w : 𝕜}
    (hΓ : 1 - e.S * Γ ≠ 0) {η dD dS dR sn gn nn dlo : ℝ} (hw : ‖w - e.measure Γ‖ ≤ η)
    (hD : ‖ê.D - e.D‖ ≤ dD) (hS : ‖ê.S - e.S‖ ≤ dS) (hRr : ‖ê.R - e.R‖ ≤ dR) (hsn : ‖ê.S‖ ≤ sn)
    (hnn : ‖w - ê.D‖ ≤ nn) (hgn : ‖ê.correct w‖ ≤ gn) (hdlo : dlo ≤ ‖ê.R + ê.S * (w - ê.D)‖)
    (hlt : dR + dS * nn + (sn + dS) * (η + dD) < dlo) :
    ‖Γ - ê.correct w‖ ≤ ((η + dD) + gn * (dR + dS * nn + (sn + dS) * (η + dD))) /
      (dlo - (dR + dS * nn + (sn + dS) * (η + dD))) := by
  set μ := e.measure Γ
  set Δ := dR + dS * nn + (sn + dS) * (η + dD)
  have hn : ‖(μ - e.D) - (w - ê.D)‖ ≤ η + dD := by
    rw [show (μ - e.D) - (w - ê.D) = (ê.D - e.D) - (w - μ) by ring, add_comm η]
    exact norm_sub_le_of_le hD hw
  have hd : ‖(ê.R + ê.S * (w - ê.D)) - (e.R + e.S * (μ - e.D))‖ ≤ Δ := by
    rw [show (ê.R + ê.S * (w - ê.D)) - (e.R + e.S * (μ - e.D)) = (ê.R - e.R) +
      (ê.S - e.S) * (w - ê.D) - e.S * ((μ - e.D) - (w - ê.D)) by ring]
    exact norm_sub_le_of_le (norm_add_le_of_le hRr (norm_mul_le_of_le hS hnn))
      (norm_mul_le_of_le (norm_le_add_of_le hsn hS) hn)
  have hdpos : 0 < dlo - Δ := sub_pos.2 hlt
  have hd0 : dlo - Δ ≤ ‖e.R + e.S * (μ - e.D)‖ := sub_le_norm_of_le hdlo hd
  have hdne : e.R + e.S * (μ - e.D) ≠ 0 := norm_pos_iff.1 (hdpos.trans_le hd0)
  have hdhne : ê.R + ê.S * (w - ê.D) ≠ 0 :=
    norm_pos_iff.1 (((norm_nonneg _).trans_lt (hd.trans_lt hlt)).trans_le hdlo)
  have hR : e.R ≠ 0 := fun h => hdne (by simp [μ, OnePortError.measure_eq, h])
  have hΓeq : Γ = (μ - e.D) / (e.R + e.S * (μ - e.D)) := by
    rw [← OnePortError.correct_eq, OnePortError.correct_measure hR hΓ]
  have key : Γ - ê.correct w = (((μ - e.D) - (w - ê.D)) + ê.correct w *
      ((ê.R + ê.S * (w - ê.D)) - (e.R + e.S * (μ - e.D)))) / (e.R + e.S * (μ - e.D)) := by
    rw [hΓeq, OnePortError.correct_eq]
    generalize e.R + e.S * (μ - e.D) = dd at hdne ⊢
    generalize ê.R + ê.S * (w - ê.D) = ddh at hdhne ⊢
    field_simp
    ring
  rw [key]
  exact norm_div_le_of_le (norm_add_le_of_le hn (norm_mul_le_of_le hgn hd)) hdpos hd0

/-- **The through's own mismatch.** If `Γ = terminate S L` with `|S₀₀|, |S₁₁| ≤ tR`,
`|1 - S₀₁ S₁₀| ≤ tP`, `|Γ| ≤ ρ` and `tP + tR (ρ + tR) < 1`, then
`|L - Γ| ≤ (tR + ρ tP + ρ tR (ρ + tR)) / (1 - tP - tR (ρ + tR))`. -/
theorem norm_sub_terminate_le {S : Matrix (Fin 2) (Fin 2) 𝕜} {L : 𝕜} (hl : 1 - S 1 1 * L ≠ 0)
    {tR tP ρ : ℝ} (h00 : ‖S 0 0‖ ≤ tR) (h11 : ‖S 1 1‖ ≤ tR) (hP : ‖1 - S 0 1 * S 1 0‖ ≤ tP)
    (hρ : ‖TwoPort.terminate S L‖ ≤ ρ) (hden : tP + tR * (ρ + tR) < 1) :
    ‖L - TwoPort.terminate S L‖ ≤ (tR + ρ * tP + ρ * tR * (ρ + tR)) /
      (1 - tP - tR * (ρ + tR)) := by
  set Γ := TwoPort.terminate S L
  have hΓ : Γ * (1 - S 1 1 * L) = S 0 0 * (1 - S 1 1 * L) + S 0 1 * S 1 0 * L := by
    simp only [Γ, TwoPort.terminate, add_mul, div_mul_cancel₀ _ hl]
  set den := S 0 1 * S 1 0 + S 1 1 * (Γ - S 0 0)
  have hL : L * den = Γ - S 0 0 := by
    simp only [den]
    linear_combination -hΓ
  have hGs : ‖Γ - S 0 0‖ ≤ ρ + tR := norm_sub_le_of_le hρ h00
  have hd : ‖1 - den‖ ≤ tP + tR * (ρ + tR) := by
    rw [show 1 - den = (1 - S 0 1 * S 1 0) - S 1 1 * (Γ - S 0 0) from sub_add_eq_sub_sub _ _ _]
    exact norm_sub_le_of_le hP (norm_mul_le_of_le h11 hGs)
  have hden' : 1 - (tP + tR * (ρ + tR)) ≤ ‖den‖ := sub_le_norm_of_le norm_one.ge hd
  have hdne : den ≠ 0 := norm_pos_iff.1 ((sub_pos.2 hden).trans_le hden')
  have key : L - Γ = (-S 0 0 + Γ * (1 - S 0 1 * S 1 0) - Γ * S 1 1 * (Γ - S 0 0)) / den := by
    rw [eq_div_iff hdne, sub_mul, hL]
    simp only [den]
    ring
  rw [key, sub_sub]
  exact norm_div_le_of_le (norm_sub_le_of_le
    (norm_add_le_of_le ((norm_neg _).trans_le h00) (norm_mul_le_of_le hρ hP))
    (norm_mul_le_of_le (norm_mul_le_of_le hρ h11) hGs)) (sub_pos.2 hden) hden'

/-- The transmission tracking in closed form from the through's transmission reading. -/
private theorem T_eq_of_reading {μ I T b c a : 𝕜} (hb : b ≠ 0) (hc : c ≠ 0) (ha : a ≠ 0)
    (hμ : μ = I + T * (a / (b * c))) : T = (μ - I) * b * (c / a) := by
  rw [hμ]
  field_simp
  ring

/-- `|A B C - Â B̂| ≤ dA (|B̂| + dB) (1 + dC) + |Â| dB (1 + dC) + |Â| |B̂| dC`. -/
private theorem norm_mul3_sub_le {A Ah B Bh C : 𝕜} {dA dB dC an bn : ℝ} (hA : ‖A - Ah‖ ≤ dA)
    (hB : ‖B - Bh‖ ≤ dB) (hC : ‖C - 1‖ ≤ dC) (han : ‖Ah‖ ≤ an) (hbn : ‖Bh‖ ≤ bn) :
    ‖A * B * C - Ah * Bh‖ ≤ dA * (bn + dB) * (1 + dC) + an * dB * (1 + dC) + an * bn * dC := by
  have h := norm_mul_sub_mul_le (norm_mul_sub_mul_le hA hB han hbn) hC
    (norm_mul_le_of_le han hbn) norm_one.le
  rw [mul_one] at h
  exact h.trans_eq (by ring)

/-- `|(1 - s L) / t - 1| ≤ (tR ρL + tT) / (1 - tT)` for a through entry `t` within `tT` of `1`. -/
private theorem norm_thru_ratio_sub_one_le {s t L : 𝕜} {tR tT ρL : ℝ} (hs : ‖s‖ ≤ tR)
    (ht : ‖t - 1‖ ≤ tT) (hL : ‖L‖ ≤ ρL) (hT1 : tT < 1) :
    ‖(1 - s * L) / t - 1‖ ≤ (tR * ρL + tT) / (1 - tT) := by
  have htn : 1 - tT ≤ ‖t‖ := sub_le_norm_of_le norm_one.ge ((norm_sub_rev _ _).trans_le ht)
  have ht0 : t ≠ 0 := norm_pos_iff.1 ((sub_pos.2 hT1).trans_le htn)
  rw [show (1 - s * L) / t - 1 = -(s * L + (t - 1)) / t by field_simp; ring]
  exact norm_div_le_of_le ((norm_neg _).trans_le
    (norm_add_le_of_le (norm_mul_le_of_le hs hL) ht)) (sub_pos.2 hT1) htn

/-- `|1 - a b| ≤ 2 t + t²` for `a`, `b` within `t` of `1`. -/
private theorem norm_one_sub_mul_le {a b : 𝕜} {t : ℝ} (ha : ‖a - 1‖ ≤ t) (hb : ‖b - 1‖ ≤ t) :
    ‖1 - a * b‖ ≤ 2 * t + t ^ 2 := by
  have h := norm_mul_sub_mul_le ha hb norm_one.le norm_one.le
  rw [mul_one, norm_sub_rev] at h
  exact h.trans_eq (by ring)

end Norm

/-! ## Rational evaluation -/

local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

open scoped Cslib.LinearAlgebra.GaussianRational

private theorem gaussNormAbove_nonneg (q : ℚi) : 0 ≤ gaussNormAbove q := by
  unfold gaussNormAbove sqrtAbove
  positivity

/-- The declared inputs of an SOLT calibration with a flush through: the standards' tolerances
`r`, bounds `η` and `ηm` on the perturbation of each reading at calibration and at measurement,
the true through's tolerances `|St_ii| ≤ tR` and `|St_ji - 1| ≤ tT`, a bound `ι` on the isolation
terms, and a bound `sw` on the change of every term except the isolation between calibration and
measurement. -/
structure SOLTTol where
  /-- Tolerances of the three standards (the same at both ports). -/
  r : Fin 3 → ℚ
  /-- Perturbation of each calibration reading. -/
  η : ℚ
  /-- Perturbation of each measurement reading. -/
  ηm : ℚ
  /-- Reflection tolerance of the through. -/
  tR : ℚ
  /-- Transmission tolerance of the through. -/
  tT : ℚ
  /-- Bound on the isolation terms. -/
  ι : ℚ
  /-- Bound on the change of each non-isolation term between calibration and measurement. -/
  sw : ℚ

/-- SOLT calibration data at one frequency: the estimate `Ê`, the definitions `c` of the three
standards (both ports), the recorded readings `m i` of the standards at port `i`, the recorded
through `Mt`, and per port an approximate inverse `N i` of the OSL system and a fixed-point value
`ε i` (certificates: every choice is sound, a poor one only fails the check). -/
structure SOLTData where
  /-- The estimated twelve terms. -/
  Ê : TwoPortError ℚi
  /-- The definitions of the standards. -/
  c : Fin 3 → ℚi
  /-- The recorded readings of the standards. -/
  m : Fin 2 → Fin 3 → ℚi
  /-- The recorded through. -/
  Mt : Matrix (Fin 2) (Fin 2) ℚi
  /-- Approximate inverses of the OSL systems. -/
  N : Fin 2 → Fin 3 → Fin 3 → ℚi
  /-- Fixed-point values of the port bounds. -/
  ε : Fin 2 → ℚ

/-- The bound `2 tT + tT²` on `|1 - St₀₁ St₁₀|`. -/
@[expose] def SOLTTol.prodTol (q : SOLTTol) : ℚ := 2 * q.tT + q.tT ^ 2

namespace SOLTData

variable (q : SOLTTol) (d : SOLTData)

/-- The entrywise perturbation bound of the OSL system at port `i`, row `k`. -/
@[expose] def rowErr (i : Fin 2) (k : Fin 3) : Fin 3 → ℚ :=
  ![0, (gaussNormAbove (d.c k) + q.r k) * q.η + gaussNormAbove (d.m i k) * q.r k, q.r k]

/-- `N` applied to the residual bound at port `i`. -/
@[expose] def resBound (i : Fin 2) (j : Fin 3) : ℚ :=
  ∑ k, gaussNormAbove (d.N i j k) * (q.η + gaussNormAbove (d.m i k -
    ∑ l, oslRow d.c (d.m i) k l * oslUnknowns (d.Ê.port i) l) +
    ∑ l, d.rowErr q i k l * gaussNormAbove (oslUnknowns (d.Ê.port i) l))

/-- The bound on `1 - N V` at port `i`. -/
@[expose] def contraction (i : Fin 2) (j : Fin 3) : ℚ :=
  ∑ k, (gaussNormAbove ((if j = k then 1 else 0) - ∑ l, d.N i j l * oslRow d.c (d.m i) l k) +
    ∑ l, gaussNormAbove (d.N i j l) * d.rowErr q i l k)

/-- The error bound on the unknown `j` of port `i`. -/
@[expose] def unkErr (i : Fin 2) (j : Fin 3) : ℚ :=
  d.resBound q i j + d.contraction q i j * d.ε i

/-- The tracking error bound of port `i`. -/
@[expose] def trackErr (i : Fin 2) : ℚ :=
  d.unkErr q i 0 * (gaussNormAbove (d.Ê.port i).S + d.unkErr q i 1) +
    gaussNormAbove (d.Ê.port i).D * d.unkErr q i 1 + d.unkErr q i 2

/-- The through's reflection reading at port `i` minus the estimated directivity. -/
@[expose] def thruNum (i : Fin 2) : ℚi := d.Mt i i - (d.Ê.port i).D

/-- The denominator of the correction of that reading. -/
@[expose] def thruDen (i : Fin 2) : ℚi := (d.Ê.port i).R + (d.Ê.port i).S * d.thruNum i

/-- The corrected through reflection `Γ̂` at port `i`. -/
@[expose] def thruRefl (i : Fin 2) : ℚi := (d.Ê.port i).correct (d.Mt i i)

/-- The bound on the error of that denominator. -/
@[expose] def denErr (i : Fin 2) : ℚ :=
  d.trackErr q i + d.unkErr q i 1 * gaussNormAbove (d.thruNum i) +
    (gaussNormAbove (d.Ê.port i).S + d.unkErr q i 1) * (q.η + d.unkErr q i 0)

/-- The bound on `|Γ_in - Γ̂|` at port `i`. -/
@[expose] def reflErrThru (i : Fin 2) : ℚ :=
  ((q.η + d.unkErr q i 0) + gaussNormAbove (d.thruRefl i) * d.denErr q i) /
    (gaussNormBelow (d.thruDen i) - d.denErr q i)

/-- The bound on `|Γ_in|` at port `i`. -/
@[expose] def inputBound (i : Fin 2) : ℚ := gaussNormAbove (d.thruRefl i) + d.reflErrThru q i

/-- The bound on `|L_i - Γ_in|` from the through's mismatch. -/
@[expose] def matchErr (i : Fin 2) : ℚ :=
  (q.tR + d.inputBound q i * q.prodTol + d.inputBound q i * q.tR * (d.inputBound q i + q.tR)) /
    (1 - q.prodTol - q.tR * (d.inputBound q i + q.tR))

/-- The bound on the receiver-match error at calibration. -/
@[expose] def loadErr (i : Fin 2) : ℚ :=
  gaussNormAbove (d.Ê.L i - d.thruRefl i) + d.reflErrThru q i + d.matchErr q i

/-- The through's transmission reading minus the estimated isolation. -/
@[expose] def thruTrans (i : Fin 2) : ℚi := d.Mt i.rev i - d.Ê.I i

/-- `1 - Ŝ_i Γ̂`. -/
@[expose] def thruLoop (i : Fin 2) : ℚi := 1 - (d.Ê.port i).S * d.thruRefl i

/-- The bound on `|(1 - S_i Γ_in) - (1 - Ŝ_i Γ̂)|`. -/
@[expose] def loopErr (i : Fin 2) : ℚ :=
  gaussNormAbove (d.Ê.port i).S * d.reflErrThru q i + d.inputBound q i * d.unkErr q i 1

/-- The bound on `|(1 - St_jj L_i) / St_ji - 1|`. -/
@[expose] def ratioErr (i : Fin 2) : ℚ :=
  (q.tR * (d.inputBound q i + d.matchErr q i) + q.tT) / (1 - q.tT)

/-- The bound on the transmission-tracking error at calibration. -/
@[expose] def transErr (i : Fin 2) : ℚ :=
  gaussNormAbove (d.Ê.T i - d.thruTrans i * d.thruLoop i) +
    ((q.η + q.ι + gaussNormAbove (d.Ê.I i)) * (gaussNormAbove (d.thruLoop i) + d.loopErr q i) *
      (1 + d.ratioErr q i) + gaussNormAbove (d.thruTrans i) * d.loopErr q i * (1 + d.ratioErr q i) +
      gaussNormAbove (d.thruTrans i) * gaussNormAbove (d.thruLoop i) * d.ratioErr q i)

/-- **The term-error bounds** of the estimate against the measurement-time model, for a device with
`|A_rs| ≤ 1` read within `ηm`. -/
@[expose] def tol : TwoPortTol ℚ :=
  ⟨fun i => d.unkErr q i 0 + q.sw, fun i => d.unkErr q i 1 + q.sw, fun i => d.trackErr q i + q.sw,
    fun i => d.loadErr q i + q.sw, fun i => d.transErr q i + q.sw,
    fun i => gaussNormAbove (d.Ê.I i) + q.ι, Matrix.of fun _ _ => q.ηm, 1⟩

end SOLTData

/-- The side conditions the data decide: nonnegative tolerances, `tT < 1`, the fixed points of
both port bounds, and positive denominators of the receiver-match bounds. -/
@[expose] def soltCheck (q : SOLTTol) (d : SOLTData) : Bool :=
  decide (0 ≤ q.η ∧ 0 ≤ q.tR ∧ 0 ≤ q.tT ∧ q.tT < 1 ∧ 0 ≤ q.ι ∧ (∀ k, 0 ≤ q.r k) ∧
    ∀ i, (∀ j, d.contraction q i j < 1 ∧ d.resBound q i j + d.contraction q i j * d.ε i ≤ d.ε i) ∧
      d.denErr q i < gaussNormBelow (d.thruDen i) ∧
      q.prodTol + q.tR * (d.inputBound q i + q.tR) < 1)

/-- The declared setting: the true model `E₀` at calibration, the true standards `x` within `r` of
the definitions, read within `η`; the true through `St` within its tolerances, read within `η`; no
resonance of `E₀` with a standard or the through; isolations within `ι` at both times; and every
other term of the model `E` at measurement within `sw` of that of `E₀`. The trackings are not
assumed nonzero. -/
structure SOLTSetting (q : SOLTTol) (d : SOLTData) (E₀ E : TwoPortError ℂ)
    (x : Fin 2 → Fin 3 → ℂ) (St : Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  /-- The source match does not resonate with a standard. -/
  src : ∀ i k, 1 - (E₀.port i).S * x i k ≠ 0
  /-- The standards are within their tolerances. -/
  std : ∀ i k, ‖x i k - toComplex (d.c k)‖ ≤ q.r k
  /-- The recorded readings of the standards. -/
  rd : ∀ i k, ‖toComplex (d.m i k) - (E₀.port i).measure (x i k)‖ ≤ q.η
  /-- The source match does not resonate with the loaded through at calibration. -/
  source_loop : ∀ i, 1 - (E₀.port i).S * E₀.loadedInput i St ≠ 0
  /-- The through's output does not resonate with the receiver match at calibration. -/
  load_loop : ∀ i, 1 - St i.rev i.rev * E₀.L i ≠ 0
  /-- The through's reflections. -/
  thrR : ∀ p, ‖St p p‖ ≤ q.tR
  /-- The through's transmissions. -/
  thrT : ‖St 0 1 - 1‖ ≤ q.tT ∧ ‖St 1 0 - 1‖ ≤ q.tT
  /-- The recorded through. -/
  rdt : ∀ r s, ‖toComplex (d.Mt r s) - E₀.measure St r s‖ ≤ q.η
  /-- The isolation at calibration. -/
  iso0 : ∀ i, ‖E₀.I i‖ ≤ q.ι
  /-- The isolation at measurement. -/
  iso : ∀ i, ‖E.I i‖ ≤ q.ι
  /-- The change of the directivities. -/
  swD : ∀ i, ‖(E.port i).D - (E₀.port i).D‖ ≤ q.sw
  /-- The change of the source matches. -/
  swS : ∀ i, ‖(E.port i).S - (E₀.port i).S‖ ≤ q.sw
  /-- The change of the reflection trackings. -/
  swR : ∀ i, ‖(E.port i).R - (E₀.port i).R‖ ≤ q.sw
  /-- The change of the receiver matches. -/
  swL : ∀ i, ‖E.L i - E₀.L i‖ ≤ q.sw
  /-- The change of the transmission trackings. -/
  swT : ∀ i, ‖E.T i - E₀.T i‖ ≤ q.sw

/-! ## Soundness -/

namespace SOLTData

variable {q : SOLTTol} {d : SOLTData} {E₀ E : TwoPortError ℂ} {x : Fin 2 → Fin 3 → ℂ}
  {St : Matrix (Fin 2) (Fin 2) ℂ}

private theorem soltCheck_spec (hc : soltCheck q d = true) :
    0 ≤ q.η ∧ 0 ≤ q.tR ∧ 0 ≤ q.tT ∧ q.tT < 1 ∧ 0 ≤ q.ι ∧ (∀ k, 0 ≤ q.r k) ∧
      ∀ i, (∀ j, d.contraction q i j < 1 ∧
        d.resBound q i j + d.contraction q i j * d.ε i ≤ d.ε i) ∧
        d.denErr q i < gaussNormBelow (d.thruDen i) ∧
        q.prodTol + q.tR * (d.inputBound q i + q.tR) < 1 := by
  unfold soltCheck at hc
  exact of_decide_eq_true hc

private theorem rowErr_nonneg (hη : 0 ≤ q.η) (hr : ∀ k, 0 ≤ q.r k) (i : Fin 2) (k l : Fin 3) :
    (0 : ℝ) ≤ d.rowErr q i k l := by
  have h1 := gaussNormAbove_nonneg (d.c k)
  have h2 := gaussNormAbove_nonneg (d.m i k)
  have h3 := hr k
  rw [Rat.cast_nonneg]
  fin_cases l
  · exact le_rfl
  · change 0 ≤ (gaussNormAbove (d.c k) + q.r k) * q.η + gaussNormAbove (d.m i k) * q.r k
    positivity
  · exact h3

private theorem norm_res_le (m : ℚi) (V u : Fin 3 → ℚi) :
    ‖toComplex m - ∑ l, toComplex (V l) * toComplex (u l)‖ ≤
      gaussNormAbove (m - ∑ l, V l * u l) := by
  simpa only [map_sub, map_sum, map_mul] using norm_toComplex_le_sqrtAbove (m - ∑ l, V l * u l)

private theorem norm_eye_le (j k : Fin 3) (N V : Fin 3 → ℚi) :
    ‖(if j = k then (1 : ℂ) else 0) - ∑ l, toComplex (N l) * toComplex (V l)‖ ≤
      gaussNormAbove ((if j = k then 1 else 0) - ∑ l, N l * V l) := by
  have h := norm_toComplex_le_sqrtAbove ((if j = k then 1 else 0) - ∑ l, N l * V l)
  rw [map_sub, apply_ite toComplex, map_one, map_zero, map_sum] at h
  simpa only [map_mul] using h

/-- The port unknowns `D`, `S`, `D S - R` at calibration are within `unkErr`. -/
private theorem norm_oslUnknowns_sub_le (hc : soltCheck q d = true)
    (T : SOLTSetting q d E₀ E x St) (i : Fin 2) (j : Fin 3) :
    ‖oslUnknowns (E₀.port i) j - toComplex (oslUnknowns (d.Ê.port i) j)‖ ≤ d.unkErr q i j := by
  obtain ⟨hη, -, -, -, -, hr, hi⟩ := soltCheck_spec hc
  have hj := (hi i).1
  have hΔ0 := rowErr_nonneg (d := d) hη hr i
  have hΔ : ∀ k l, ‖oslRow (x i) (fun k => (E₀.port i).measure (x i k)) k l -
      toComplex (oslRow d.c (d.m i) k l)‖ ≤ (d.rowErr q i k l : ℝ) := by
    intro k l
    fin_cases l
    · simp [oslRow, rowErr]
    · change ‖x i k * (E₀.port i).measure (x i k) - toComplex (d.c k * d.m i k)‖ ≤
        (((gaussNormAbove (d.c k) + q.r k) * q.η + gaussNormAbove (d.m i k) * q.r k : ℚ) : ℝ)
      push_cast
      rw [map_mul]
      exact norm_mul_sub_mul_le (T.std i k) ((norm_sub_rev _ _).trans_le (T.rd i k))
        (norm_toComplex_le_sqrtAbove _) (norm_toComplex_le_sqrtAbove _)
    · change ‖-x i k - toComplex (-d.c k)‖ ≤ ((q.r k : ℚ) : ℝ)
      rw [map_neg, neg_sub_neg, norm_sub_rev]
      exact T.std i k
  have ha (j : Fin 3) : ∑ k, ‖toComplex (d.N i j k)‖ * ((q.η : ℝ) + ‖toComplex (d.m i k) -
      ∑ l, toComplex (oslRow d.c (d.m i) k l) * toComplex (oslUnknowns (d.Ê.port i) l)‖ +
      ∑ l, (d.rowErr q i k l : ℝ) * ‖toComplex (oslUnknowns (d.Ê.port i) l)‖) ≤
        (d.resBound q i j : ℝ) := by
    simp only [resBound, Rat.cast_sum, Rat.cast_mul, Rat.cast_add]
    refine Finset.sum_le_sum fun k _ => mul_le_mul (norm_toComplex_le_sqrtAbove _)
      (add_le_add (add_le_add le_rfl (norm_res_le _ _ _)) (Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (norm_toComplex_le_sqrtAbove _) (hΔ0 k l))) ?_
      ((norm_nonneg _).trans (norm_toComplex_le_sqrtAbove _))
    have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) =>
      mul_nonneg (hΔ0 k l) (norm_nonneg (toComplex (oslUnknowns (d.Ê.port i) l)))
    have : (0 : ℝ) ≤ q.η := by exact_mod_cast hη
    positivity
  have hΛ (j : Fin 3) : ∑ k, (‖(if j = k then 1 else 0) - ∑ l, toComplex (d.N i j l) *
      toComplex (oslRow d.c (d.m i) l k)‖ + ∑ l, ‖toComplex (d.N i j l)‖ *
        (d.rowErr q i l k : ℝ)) ≤ (d.contraction q i j : ℝ) := by
    simp only [contraction, Rat.cast_sum, Rat.cast_mul, Rat.cast_add]
    exact Finset.sum_le_sum fun k _ => add_le_add (norm_eye_le _ _ _ _)
      (Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_right (norm_toComplex_le_sqrtAbove _) (hΔ0 l k))
  have key := norm_sub_le_of_approxInverse (u := oslUnknowns (E₀.port i))
    (û := fun l => toComplex (oslUnknowns (d.Ê.port i) l)) (ŷ := fun k => toComplex (d.m i k))
    (η := fun _ => (q.η : ℝ)) (ε := (d.ε i : ℝ))
    (fun k => OnePortError.oslRow_mul_oslUnknowns _ (T.src i k)) hΔ
    (fun k => (norm_sub_rev _ _).trans_le (T.rd i k)) ha hΛ
    (fun j => by exact_mod_cast (hj j).1) (fun j => by exact_mod_cast (hj j).2) j
  rw [unkErr]
  push_cast
  exact key

/-- The port terms at calibration. -/
private theorem port_terms (hc : soltCheck q d = true) (T : SOLTSetting q d E₀ E x St)
    (i : Fin 2) :
    ‖toComplex (d.Ê.port i).D - (E₀.port i).D‖ ≤ d.unkErr q i 0 ∧
      ‖toComplex (d.Ê.port i).S - (E₀.port i).S‖ ≤ d.unkErr q i 1 ∧
      ‖toComplex (d.Ê.port i).R - (E₀.port i).R‖ ≤ d.trackErr q i := by
  have h0 : ‖(E₀.port i).D - toComplex (d.Ê.port i).D‖ ≤ d.unkErr q i 0 :=
    norm_oslUnknowns_sub_le hc T i 0
  have h1 : ‖(E₀.port i).S - toComplex (d.Ê.port i).S‖ ≤ d.unkErr q i 1 :=
    norm_oslUnknowns_sub_le hc T i 1
  have h2 : ‖((E₀.port i).D * (E₀.port i).S - (E₀.port i).R) -
      (toComplex (d.Ê.port i).D * toComplex (d.Ê.port i).S - toComplex (d.Ê.port i).R)‖ ≤
      d.unkErr q i 2 := by
    simpa only [oslUnknowns, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_sub,
      map_mul] using norm_oslUnknowns_sub_le hc T i 2
  refine ⟨(norm_sub_rev _ _).trans_le h0, (norm_sub_rev _ _).trans_le h1, ?_⟩
  rw [norm_sub_rev, trackErr]
  push_cast
  exact norm_R_sub_le (ê := (d.Ê.map (toComplex : ℚi →+* ℂ)).port i) h0 h1 h2
    (norm_toComplex_le_sqrtAbove _) (norm_toComplex_le_sqrtAbove _)

/-- The corrected through reflection is within `reflErrThru` of the true input reflection,
which is within `inputBound`. -/
private theorem thru_input (hc : soltCheck q d = true) (T : SOLTSetting q d E₀ E x St)
    (i : Fin 2) :
    ‖E₀.loadedInput i St - toComplex (d.thruRefl i)‖ ≤ d.reflErrThru q i ∧
      ‖E₀.loadedInput i St‖ ≤ d.inputBound q i := by
  obtain ⟨hD, hS, hR⟩ := port_terms hc T i
  obtain ⟨-, -, -, -, -, -, hi⟩ := soltCheck_spec hc
  have hw : ‖toComplex (d.Mt i i) - (E₀.port i).measure (E₀.loadedInput i St)‖ ≤ q.η := by
    simpa only [TwoPortError.measure_diag] using T.rdt i i
  have hlt : ((d.trackErr q i : ℚ) : ℝ) + d.unkErr q i 1 * gaussNormAbove (d.thruNum i) +
      (gaussNormAbove (d.Ê.port i).S + d.unkErr q i 1) * (q.η + d.unkErr q i 0) <
        gaussNormBelow (d.thruDen i) := by
    exact_mod_cast (hi i).2.1
  have hcor : ((d.Ê.map (toComplex : ℚi →+* ℂ)).port i).correct (toComplex (d.Mt i i)) =
      toComplex (d.thruRefl i) := by
    simp [thruRefl, OnePortError.correct_eq, TwoPortError.map]
  have h1 := OnePortError.norm_sub_correct_le (ê := (d.Ê.map (toComplex : ℚi →+* ℂ)).port i)
    (gn := gaussNormAbove (d.thruRefl i)) (T.source_loop i) hw hD hS hR
    (norm_toComplex_le_sqrtAbove _)
    ((congrArg _ (map_sub _ _ _).symm).trans_le (norm_toComplex_le_sqrtAbove (d.thruNum i)))
    (hcor ▸ norm_toComplex_le_sqrtAbove _)
    ((sqrtBelow_le_norm_toComplex (d.thruDen i)).trans_eq (by
      simp [thruDen, thruNum, TwoPortError.map])) hlt
  rw [hcor] at h1
  have h2 : ‖E₀.loadedInput i St - toComplex (d.thruRefl i)‖ ≤ d.reflErrThru q i := by
    rw [reflErrThru, denErr]
    push_cast
    exact h1
  refine ⟨h2, ?_⟩
  rw [inputBound]
  push_cast
  exact norm_le_add_of_le (norm_toComplex_le_sqrtAbove _) ((norm_sub_rev _ _).trans_le h2)

/-- The true receiver match is within `matchErr` of the true input reflection. -/
private theorem thru_match (hc : soltCheck q d = true) (T : SOLTSetting q d E₀ E x St)
    (i : Fin 2) : ‖E₀.L i - E₀.loadedInput i St‖ ≤ d.matchErr q i := by
  obtain ⟨-, -, -, -, -, -, hi⟩ := soltCheck_spec hc
  have hP : ‖1 - (orient i St) 0 1 * (orient i St) 1 0‖ ≤ q.prodTol := by
    rw [SOLTTol.prodTol]
    push_cast
    fin_cases i
    · simpa [orient] using norm_one_sub_mul_le T.thrT.1 T.thrT.2
    · simpa [orient, mul_comm] using norm_one_sub_mul_le T.thrT.1 T.thrT.2
  have hden : ((q.prodTol : ℚ) : ℝ) + q.tR * (d.inputBound q i + q.tR) < 1 := by
    exact_mod_cast (hi i).2.2
  rw [matchErr]
  push_cast
  exact norm_sub_terminate_le (T.load_loop i) (T.thrR i) (T.thrR i.rev) hP
    (thru_input hc T i).2 hden

/-- The receiver match at calibration. -/
private theorem load_term (hc : soltCheck q d = true) (T : SOLTSetting q d E₀ E x St)
    (i : Fin 2) : ‖toComplex (d.Ê.L i) - E₀.L i‖ ≤ d.loadErr q i := by
  rw [loadErr, show toComplex (d.Ê.L i) - E₀.L i = toComplex (d.Ê.L i - d.thruRefl i) -
    (E₀.loadedInput i St - toComplex (d.thruRefl i)) - (E₀.L i - E₀.loadedInput i St) by
      rw [map_sub]
      ring]
  push_cast
  exact norm_sub_le_of_le (norm_sub_le_of_le (norm_toComplex_le_sqrtAbove _)
    (thru_input hc T i).1) (thru_match hc T i)

/-- The transmission tracking at calibration. -/
private theorem trans_term (hc : soltCheck q d = true) (T : SOLTSetting q d E₀ E x St)
    (i : Fin 2) : ‖toComplex (d.Ê.T i) - E₀.T i‖ ≤ d.transErr q i := by
  obtain ⟨-, hS, -⟩ := port_terms hc T i
  obtain ⟨-, -, -, htT1, -, -, -⟩ := soltCheck_spec hc
  obtain ⟨hu, hρ⟩ := thru_input hc T i
  have hT1 : ‖St i.rev i - 1‖ ≤ q.tT := by fin_cases i <;> [exact T.thrT.2; exact T.thrT.1]
  have hT1' : (q.tT : ℝ) < 1 := by exact_mod_cast htT1
  have hji : St i.rev i ≠ 0 := norm_pos_iff.1 ((sub_pos.2 hT1').trans_le
    (sub_le_norm_of_le norm_one.ge ((norm_sub_rev _ _).trans_le hT1)))
  have hA : ‖(E₀.measure St i.rev i - E₀.I i) - toComplex (d.thruTrans i)‖ ≤
      (q.η : ℝ) + q.ι + gaussNormAbove (d.Ê.I i) := by
    rw [show (E₀.measure St i.rev i - E₀.I i) - toComplex (d.thruTrans i) =
      -(toComplex (d.Mt i.rev i) - E₀.measure St i.rev i) - E₀.I i + toComplex (d.Ê.I i) by
        rw [thruTrans, map_sub]
        ring]
    exact norm_add_le_of_le (norm_sub_le_of_le ((norm_neg _).trans_le (T.rdt _ _)) (T.iso0 i))
      (norm_toComplex_le_sqrtAbove _)
  have hB : ‖(1 - (E₀.port i).S * E₀.loadedInput i St) - toComplex (d.thruLoop i)‖ ≤
      d.loopErr q i := by
    have h := norm_mul_sub_mul_le hu ((norm_sub_rev _ _).trans_le hS)
      (norm_toComplex_le_sqrtAbove (d.thruRefl i)) (norm_toComplex_le_sqrtAbove (d.Ê.port i).S)
    rw [thruLoop, loopErr, inputBound, map_sub, map_one, map_mul, sub_sub_sub_cancel_left,
      norm_sub_rev, mul_comm (E₀.port i).S, mul_comm (toComplex _)]
    push_cast
    exact h.trans_eq (add_comm _ _)
  have hLn : ‖E₀.L i‖ ≤ d.inputBound q i + d.matchErr q i :=
    norm_le_add_of_le hρ ((norm_sub_rev _ _).trans_le (thru_match hc T i))
  have hm := norm_mul3_sub_le hA hB (norm_thru_ratio_sub_one_le (T.thrR i.rev) hT1 hLn hT1')
    (norm_toComplex_le_sqrtAbove _) (norm_toComplex_le_sqrtAbove _)
  rw [← T_eq_of_reading (T.source_loop i) (T.load_loop i) hji
    (E₀.measure_rev St i), ← map_mul] at hm
  simp only [transErr, ratioErr]
  push_cast
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    ((congrArg _ (map_sub _ _ _).symm).trans_le (norm_toComplex_le_sqrtAbove _))
    ((norm_sub_rev _ _).trans_le hm))

end SOLTData

open SOLTData in
/-- **SOLT with noisy readings and toleranced standards, end to end.** If `soltCheck` and
`twoPortCheck` accept the data, then for the declared setting (`SOLTSetting`) and every device
`A` with `|A_rs| ≤ 1` read within `ηm`, where the two loops of the measurement-time model at `A` are
not resonant, every entry of the corrected matrix is within `twoPortBound (d.tol q) (ofData Ê M)` of
the device's. The checks imply that the trackings of `E` are nonzero. -/
theorem norm_correct_sub_le_soltBound {q : SOLTTol} {d : SOLTData} {E₀ E : TwoPortError ℂ}
    {x : Fin 2 → Fin 3 → ℂ} {St : Matrix (Fin 2) (Fin 2) ℂ} (hc : soltCheck q d = true)
    (T : SOLTSetting q d E₀ E x St) {M : Matrix (Fin 2) (Fin 2) ℚi}
    {A : Matrix (Fin 2) (Fin 2) ℂ} (h2 : twoPortCheck d.Ê M (d.tol q) = true)
    (hs : ∀ i, 1 - (E.port i).S * E.loadedInput i A ≠ 0)
    (hl : ∀ i, 1 - A i.rev i.rev * E.L i ≠ 0)
    (hM : ∀ r s, ‖toComplex (M r s) - E.measure A r s‖ ≤ q.ηm)
    (hρ : ∀ r s, ‖A r s‖ ≤ 1) (r j : Fin 2) :
    ‖toComplex (d.Ê.correct M r j) - A r j‖ ≤
      twoPortBound (d.tol q) (TwoPortMag.ofData d.Ê M) r j := by
  have tri {a b c : ℂ} {u v : ℝ} (h1 : ‖a - b‖ ≤ u) (h2 : ‖c - b‖ ≤ v) : ‖a - c‖ ≤ u + v :=
    (norm_sub_le_norm_sub_add_norm_sub a b c).trans (add_le_add h1 (by rwa [norm_sub_rev]))
  have hR (i : Fin 2) := tri (port_terms hc T i).2.2 (T.swR i)
  have hT (i : Fin 2) := tri (trans_term hc T i) (T.swT i)
  have hτ := h2
  simp only [twoPortCheck, Bool.and_eq_true, decide_eq_true_eq] at hτ
  have hne {t : ℂ} {t' : ℚi} {δ : ℚ} {b : ℝ} (hb : b = δ) (h : ‖toComplex t' - t‖ ≤ b)
      (hlt : δ < gaussNormBelow t') : t ≠ 0 :=
    norm_pos_iff.1 ((sub_pos.2 (Rat.cast_lt.2 hlt)).trans_le
      (sub_le_norm_of_le (sqrtBelow_le_norm_toComplex t') (hb ▸ h)))
  have hA : E.Regular A := ⟨fun i => hne (by simp [tol]) (hR i) (hτ.2 i).1,
    fun i => hne (by simp [tol]) (hT i) (hτ.2 i).2, hs, hl⟩
  refine norm_correct_sub_le_twoPortBound h2 hA ⟨fun i => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_, fun i => ?_, fun i => ?_, fun r s => ?_, fun r s => ?_⟩ r j <;>
    simp only [TwoPortTol.map, tol, Rat.coe_castHom, Rat.cast_add, Matrix.map_apply,
      Matrix.of_apply, Rat.cast_one]
  · exact tri (port_terms hc T i).1 (T.swD i)
  · exact tri (port_terms hc T i).2.1 (T.swS i)
  · exact hR i
  · exact tri (load_term hc T i) (T.swL i)
  · exact hT i
  · exact (norm_sub_le _ _).trans (add_le_add (norm_toComplex_le_sqrtAbove _) (T.iso i))
  · exact hM r s
  · exact hρ r s

/-! ### Client

Synthetic values, not taken from a measurement or from any instrument: the made-up twelve terms of
the `TwoPortUncertainty` client as the true model, standards within `0.002`, readings within
`0.001`, the through within `0.002`, isolation `0.001`, terms changing by `0.001` between
calibration and measurement. -/

/-- A made-up true model. -/
private def trueModel : TwoPortError ℚi :=
  ⟨![⟨⟨0.031, -0.012⟩, ⟨0.08, 0.045⟩, ⟨0.92, -0.21⟩⟩,
      ⟨⟨-0.02, 0.025⟩, ⟨0.06, -0.07⟩, ⟨0.88, 0.3⟩⟩],
    ![⟨0.05, 0.03⟩, ⟨-0.04, 0.06⟩], ![⟨0.9, -0.25⟩, ⟨0.87, 0.28⟩], ![0, 0]⟩

/-- Ideal short, open and load. -/
private def defs : Fin 3 → ℚi := ![⟨-1, 0⟩, ⟨1, 0⟩, 0]

/-- The flush through. -/
private def flush : Matrix (Fin 2) (Fin 2) ℚi := !![0, 1; 1, 0]

/-- The SOLT calibration from the readings of the standards and of the through. -/
private def data : SOLTData :=
  ⟨solt (fun _ => defs) (fun i k => (trueModel.port i).measure (defs k)) flush
      (trueModel.measure flush) 0,
    defs, fun i k => (trueModel.port i).measure (defs k), trueModel.measure flush,
    ![![![0, 0, 1], ![⟨0.5152, 0.1137⟩, ⟨0.5152, 0.1137⟩, ⟨-1.0303, -0.2274⟩],
        ![⟨0.5573, 0.0198⟩, ⟨-0.4427, 0.0198⟩, ⟨-0.1147, -0.0397⟩]],
      ![![0, 0, 1], ![⟨0.5111, -0.1695⟩, ⟨0.5111, -0.1695⟩, ⟨-1.0223, 0.339⟩],
        ![⟨0.524, -0.0188⟩, ⟨-0.476, -0.0188⟩, ⟨-0.048, 0.0377⟩]]],
    ![0.007, 0.007]⟩

/-- Made-up declared tolerances. -/
private def tolerances : SOLTTol :=
  ⟨![0.002, 0.002, 0.002], 0.001, 0.001, 0.002, 0.002, 0.001, 0.001⟩

/-- A made-up device with `|A_rs| ≤ 1`, read through the true model. -/
private def reading : Matrix (Fin 2) (Fin 2) ℚi :=
  trueModel.measure !![⟨0.3, -0.45⟩, ⟨0.02, 0.01⟩; ⟨0.85, -0.3⟩, ⟨0.25, 0.4⟩]

/-- The checks accept, every corrected entry is certified to within `0.025`, and the transmission
`S₂₁` to within `0.021` (while `0.02` is not reached). -/
private example : soltCheck tolerances data = true ∧
    twoPortCheck data.Ê reading (data.tol tolerances) = true ∧
    (∀ r j, twoPortBound (data.tol tolerances) (TwoPortMag.ofData data.Ê reading) r j ≤ 1 / 40) ∧
    twoPortBound (data.tol tolerances) (TwoPortMag.ofData data.Ê reading) 1 0 ≤ 21 / 1000 ∧
    1 / 50 < twoPortBound (data.tol tolerances) (TwoPortMag.ofData data.Ê reading) 1 0 := by
  decide +kernel

/-- The setting is satisfiable: the exact data come from the true model without drift, the ideal
standards and the flush through. -/
private example : SOLTSetting tolerances data (trueModel.map (toComplex : ℚi →+* ℂ))
    (trueModel.map (toComplex : ℚi →+* ℂ)) (fun _ k => toComplex (defs k))
    (flush.map (toComplex : ℚi →+* ℂ)) := by
  have hne {z : ℚi} (h : z ≠ 0) : toComplex z ≠ 0 := (map_ne_zero _).2 h
  have hin (i : Fin 2) : (trueModel.map (toComplex : ℚi →+* ℂ)).loadedInput i
      (flush.map (toComplex : ℚi →+* ℂ)) = toComplex (trueModel.loadedInput i flush) := by
    simp [TwoPortError.loadedInput, TwoPort.terminate, orient, TwoPortError.map]
  have h0 : (0 : ℝ) ≤ ((0.001 : ℚ) : ℝ) := by norm_num
  have hsw (z : ℂ) : ‖z - z‖ ≤ ((0.001 : ℚ) : ℝ) := by simpa using h0
  have hI (i : Fin 2) : ‖(trueModel.map (toComplex : ℚi →+* ℂ)).I i‖ ≤ ((0.001 : ℚ) : ℝ) := by
    fin_cases i <;> simpa [trueModel, TwoPortError.map] using h0
  exact {
    src := fun i k => by
      simpa [TwoPortError.map] using
        hne (show 1 - (trueModel.port i).S * defs k ≠ 0 by revert i k; decide +kernel)
    std := fun i k => by fin_cases k <;> norm_num [data, tolerances]
    rd := fun i k => by
      have h : toComplex ((trueModel.port i).measure (defs k)) =
          ((trueModel.map (toComplex : ℚi →+* ℂ)).port i).measure (toComplex (defs k)) := by
        simp [OnePortError.measure_eq, TwoPortError.map]
      rw [← h]
      exact hsw _
    source_loop := fun i => by
      rw [hin]
      simpa [TwoPortError.map] using hne (show
        1 - (trueModel.port i).S * trueModel.loadedInput i flush ≠ 0 by revert i; decide +kernel)
    load_loop := fun i => by fin_cases i <;> simp [flush]
    thrR := fun p => by fin_cases p <;> norm_num [flush, tolerances]
    thrT := by norm_num [flush, tolerances]
    rdt := fun r s => by
      have h : toComplex (trueModel.measure flush r s) =
          (trueModel.map (toComplex : ℚi →+* ℂ)).measure
            (flush.map (toComplex : ℚi →+* ℂ)) r s := by
        simp only [TwoPortError.measure, TwoPortError.transmitted, hin]
        by_cases hrs : r = s <;> simp [hrs, OnePortError.measure_eq, TwoPortError.map]
      rw [← h]
      exact hsw _
    iso0 := hI
    iso := hI
    swD := fun _ => hsw _
    swS := fun _ => hsw _
    swR := fun _ => hsw _
    swL := fun _ => hsw _
    swT := fun _ => hsw _ }

end Cslib.Electrical.Reflectometer
