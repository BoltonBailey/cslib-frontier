/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SchurStable
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Exponential
import Mathlib.Tactic.FieldSimp

/-!
# The impulse model of a charge-pump loop, and Gardner's stability limit

A charge-pump phase detector does not output a continuous current. Once per reference period `T`
it turns the pump current on for a time proportional to the phase error. Around lock, the
**impulse model** ([Gardner1980], Appendix, pp. 1856–1857; #9896) replaces each pump pulse by an
impulse of the same charge. This module states that model
(`Cslib.Electrical.ChargePump.impulseMap`) and proves Gardner's stability limit of the sampled
second-order loop for it.

## The modelling step

Let the loop be broken at the charge pump: `ẋ = A x + B u`, `y = C x`, where `u` is the pump
current (as an input, for instance the test input of the loop netlist of
`Cslib.Electrical.Netlist.loopNetlist` at the pump), and `y` is the pump current that the averaged
(continuous-time) loop would draw, `u = -y` when the loop is closed (the sign convention of the
return ratio `Cslib.Electrical.Netlist.returnRatio`). The impulse model assumes:

1. the loop is linearized at lock: small phase error, no cycle slips, no saturation;
2. at each reference edge `t_k = k T`, the pump delivers the charge `T · (-y (t_k⁻))`, that is,
   the current `-y` for a pulse of width `|θₑ| / ωᵢ` of a full period's worth of charge,
   instantly, as an impulse: `x (t_k⁺) = x (t_k⁻) - T B C x (t_k⁻)`. This drops the pulse width
   against `T` (Gardner's (A6) and the last term of (A13), p. 1857), and it ignores that the pulse
   width depends on the state, which matters at first order on the two sides of lock (Kuznetsov,
   Matveev, Yuldashev and Yuldashev, *IEEE Trans. Circuits Syst. I* 68(10), 2021; see #9896);
3. between edges the pump is off and the loop evolves freely, `ẋ = A x`.

The state just before one edge then maps to the state just before the next by
`Φ = exp (T A) (1 - T B C)` (`impulseMap`). These are statements about this model, not about the
exact, piecewise-smooth charge-pump loop.

## Gardner's second-order loop

For the series-RC filter `Z (s) = R₂ + 1 / (s C)` driving a VCO of gain `K₀` (rad/s/V), with pump
current `Iₚ` and input frequency `ωᵢ = 2 π / T`, the state `(θₑ, vₓ)` (phase error in radians and
capacitor voltage) gives `A = !![0, -K₀; 0, 0]`, `B = (-K₀ R₂, 1 / C)` (the pump current through
`R₂` jumps the VCO phase, into `C` it charges the capacitor) and `C = (-Iₚ / (2 π), 0)`. The impulse
map is exactly Gardner's linearized difference equations (A14)–(A15), p. 1857, with `ΔΩ = 0`
(`impulseMap_seriesRC`), and it is Schur stable exactly when Gardner's Eq. (14), p. 1852, holds:

  `K τ₂ < (ωᵢ τ₂)² / (π (π + ωᵢ τ₂))`, with `K = K₀ Iₚ R₂ / (2 π)` and `τ₂ = R₂ C`

(Eqs. 9–10, p. 1851), for positive parameters (`isSchurStable_gardnerMap_iff`). The proof is the
Jury criterion for `2 × 2` matrices (`Cslib.ForMathlib.Matrix.isSchurStable_fin_two_iff`): the
determinant is `1 - K₀ Iₚ R₂ / ωᵢ` and the trace `2 - K₀ Iₚ R₂ / ωᵢ - 2 π K₀ Iₚ / (ωᵢ² C)`.

## Main definitions

* `Cslib.Electrical.ChargePump.impulseMap`: the one-period map of the impulse model.
* `Cslib.Electrical.ChargePump.gardnerMap`: Gardner's (A14)–(A15).

## Main results

* `Cslib.Electrical.ChargePump.impulseMap_seriesRC`: the impulse model of the series-RC loop is
  Gardner's linearized difference equation.
* `Cslib.Electrical.ChargePump.isSchurStable_gardnerMap_iff`: Gardner's stability limit, Eq. (14).

## References

* [F. M. Gardner, *Charge-Pump Phase-Lock Loops*][Gardner1980]: Eqs. (9)–(10), p. 1851;
  Eqs. (13)–(14), p. 1852; Appendix, Eqs. (A6), (A13)–(A15), p. 1857.
-/

public section

open Matrix NormedSpace Real

namespace Cslib.Electrical.ChargePump

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The impulse model of a loop closed through a sampling charge pump.** For the loop broken at
the pump, `ẋ = A x + B u` and `y = C x` with `u = -y` when closed, and the reference period `T`:
between reference edges the pump is off and `ẋ = A x`; at each edge the pump delivers the charge
`-T y` as an impulse, `x ↦ x - T B C x`. The map from the state just before one edge to the state
just before the next is `exp (T A) (1 - T B C)`. This is a modelling assumption, stated in the
module documentation: the pulse width is neglected against `T`, and the loop is linearized at
lock. -/
@[expose] noncomputable def impulseMap (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (C : Matrix (Fin 1) n ℝ) (T : ℝ) : Matrix n n ℝ :=
  exp (T • A) * (1 - T • (B * C))

/-- **Gardner's linearized difference equations** (A14)–(A15), p. 1857, with `ΔΩ = 0`: the map of
the state `(θₑ, vₓ)` (phase error in radians, capacitor voltage) over one period of the sampled
second-order charge-pump loop with the series-RC filter `R₂ + 1 / (s C)`, VCO gain `K₀`, pump
current `Iₚ` and input frequency `ωᵢ`. -/
@[expose] noncomputable def gardnerMap (K₀ Iₚ R₂ C ωᵢ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - K₀ * Iₚ / ωᵢ * (R₂ + 2 * π / (ωᵢ * C)), -(2 * π * K₀ / ωᵢ); Iₚ / (ωᵢ * C), 1]

/-- **The impulse model of the series-RC loop is Gardner's (A14)–(A15).** For the state
`(θₑ, vₓ)`, the free dynamics `A = !![0, -K₀; 0, 0]` (`θ̇ₑ = -K₀ vₓ`), the pump input
`B = (-K₀ R₂, 1 / C)` and the averaged pump current `-C x = Iₚ θₑ / (2 π)`, the impulse map over
`T = 2 π / ωᵢ` is `gardnerMap`. -/
theorem impulseMap_seriesRC {K₀ Iₚ R₂ C ωᵢ : ℝ} (hC : C ≠ 0) (hω : ωᵢ ≠ 0) :
    impulseMap !![0, -K₀; 0, 0] !![-(K₀ * R₂); 1 / C] !![-(Iₚ / (2 * π)), 0] (2 * π / ωᵢ) =
      gardnerMap K₀ Iₚ R₂ C ωᵢ := by
  have hsq : ((2 * π / ωᵢ) • !![(0 : ℝ), -K₀; 0, 0]) * ((2 * π / ωᵢ) • !![(0 : ℝ), -K₀; 0, 0]) =
      0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [impulseMap, exp_eq_one_add_of_mul_self_eq_zero hsq]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gardnerMap, smul_of, smul_cons, smul_eq_mul, mul_zero, mul_neg, smul_empty, one_div,
      cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, neg_smul, neg_cons,
      neg_neg, neg_zero, neg_empty, tail_cons, empty_vecMul, add_zero, Matrix.symm_of, empty_mul,
      coe_rowEquiv, row_of, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.sub_apply, of_apply, cons_val', cons_val_fin_one,
      cons_val_zero, cons_val_one, Fin.sum_univ_two, ↓reduceIte, one_mul, zero_mul, mul_one,
      zero_ne_one, one_ne_zero, zero_add, sub_self, sub_zero, sub_neg_eq_add, neg_mul, neg_inj]
  all_goals field_simp
  ring

/-- **Gardner's stability limit, Eq. (14), p. 1852, for the impulse model.** For positive VCO
gain `K₀`, pump current `Iₚ`, resistance `R₂`, capacitance `C` and input frequency `ωᵢ`, the
sampled second-order loop (`gardnerMap`, equal to the impulse model by `impulseMap_seriesRC`) is
Schur stable exactly when the normalized loop gain `K τ₂`, with `K = K₀ Iₚ R₂ / (2 π)` and
`τ₂ = R₂ C` (Eqs. 9–10, p. 1851), is below `(ωᵢ τ₂)² / (π (π + ωᵢ τ₂))`. This is a theorem about
the impulse model, not about the exact charge-pump loop, whose pulse width depends on the
state (#9896). -/
theorem isSchurStable_gardnerMap_iff {K₀ Iₚ R₂ C ωᵢ : ℝ} (hK₀ : 0 < K₀) (hIₚ : 0 < Iₚ)
    (hR₂ : 0 < R₂) (hC : 0 < C) (hω : 0 < ωᵢ) :
    Cslib.ForMathlib.Matrix.IsSchurStable (gardnerMap K₀ Iₚ R₂ C ωᵢ) ↔
      K₀ * Iₚ * R₂ / (2 * π) * (R₂ * C) < (ωᵢ * (R₂ * C)) ^ 2 / (π * (π + ωᵢ * (R₂ * C))) := by
  have hπ := Real.pi_pos
  set α := K₀ * Iₚ * R₂ / ωᵢ with hα
  set β := 2 * π * K₀ * Iₚ / (ωᵢ ^ 2 * C) with hβ
  have hα0 : 0 < α := by positivity
  have hβ0 : 0 < β := by positivity
  have hdet : (gardnerMap K₀ Iₚ R₂ C ωᵢ).det = 1 - α := by
    rw [gardnerMap, det_fin_two_of, hα]
    field_simp
    ring
  have htr : (gardnerMap K₀ Iₚ R₂ C ωᵢ).trace = 2 - α - β := by
    rw [gardnerMap, trace_fin_two_of, hα, hβ]
    field_simp
    ring
  -- both sides are equivalent to `K₀ Iₚ (π + ωᵢ R₂ C) < 2 ωᵢ² C`
  have hkey : 2 * α + β = 2 * (K₀ * Iₚ * (π + ωᵢ * R₂ * C)) / (ωᵢ ^ 2 * C) := by
    rw [hα, hβ]
    field_simp
    ring
  have hrhs : K₀ * Iₚ * R₂ / (2 * π) * (R₂ * C) < (ωᵢ * (R₂ * C)) ^ 2 / (π * (π + ωᵢ * (R₂ * C)))
      ↔ K₀ * Iₚ * (π + ωᵢ * R₂ * C) < 2 * (ωᵢ ^ 2 * C) := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpos : 0 < π * (R₂ ^ 2 * C) := by positivity
    rw [show K₀ * Iₚ * R₂ * (R₂ * C) * (π * (π + ωᵢ * (R₂ * C))) =
        π * (R₂ ^ 2 * C) * (K₀ * Iₚ * (π + ωᵢ * R₂ * C)) by ring,
      show (ωᵢ * (R₂ * C)) ^ 2 * (2 * π) = π * (R₂ ^ 2 * C) * (2 * (ωᵢ ^ 2 * C)) by ring]
    exact mul_lt_mul_iff_right₀ hpos
  rw [Cslib.ForMathlib.Matrix.isSchurStable_fin_two_iff, hdet, htr, hrhs, abs_lt, abs_lt]
  have h4 : 2 * α + β < 4 ↔ K₀ * Iₚ * (π + ωᵢ * R₂ * C) < 2 * (ωᵢ ^ 2 * C) := by
    rw [hkey, div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [← h4]
  constructor
  · rintro ⟨-, h1, -⟩
    linarith
  · intro h
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end Cslib.Electrical.ChargePump
