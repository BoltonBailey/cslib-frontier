/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.Mismatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The transducer gain of a two-port between uncertain terminations

A two-port with scattering matrix `S` (reference impedance `z0 > 0`) is driven at port 1 by a
source with reflection coefficient `Γ_s` and loaded at port 2 by `Γ_L`. Its **transducer gain**,
the power delivered to the load as a fraction of the power available from the source, is

`G_T = |S₂₁|² (1 - |Γ_s|²)(1 - |Γ_L|²) / |D|²`, with
`D = (1 - S₁₁ Γ_s)(1 - S₂₂ Γ_L) - S₁₂ S₂₁ Γ_s Γ_L = 1 - S₁₁ Γ_s - S₂₂ Γ_L + det S · Γ_s Γ_L`

(`Cslib.Electrical.TwoPort.transducerGain`, `Cslib.Electrical.TwoPort.gainDenom`). This file
proves:

* **Meaning.** For every port behaviour `(V, I)` satisfying `S`
  (`Cslib.Electrical.SatisfiesScattering`) with `V₁ = V_s - Z_s I₁` and `V₂ = -Z_L I₂`, the
  power `Re (V₂ conj (-I₂))` delivered to the load is the available power `|V_s|² / (4 Re Z_s)`
  times `G_T` at `Γ_s = reflection z0 Z_s`, `Γ_L = reflection z0 Z_L`
  (`Cslib.Electrical.TwoPort.re_mul_conj_eq_transducerGain`). `D` factors as
  `(1 - S₂₂ Γ_L)(1 - Γ_s Γ_in)` with `Γ_in = TwoPort.terminate S Γ_L`
  (`Cslib.Electrical.TwoPort.gainDenom_eq_mul_terminate`), Pozar's form, and for a through
  connection `G_T` is the mismatch ratio of `CslibFrontier.Languages.Electrical.Mismatch`
  (`Cslib.Electrical.TwoPort.transducerGain_through`).
* **The two-port mismatch interval.** For `|Γ_s| ≤ ρ_s` and `|Γ_L| ≤ ρ_L`, with the loop bound
  `X = |S₁₁| ρ_s + |S₂₂| ρ_L + |det S| ρ_s ρ_L` (`Cslib.Electrical.TwoPort.loopBound`),
  `1 - X ≤ |D| ≤ 1 + X` (`Cslib.Electrical.TwoPort.norm_gainDenom_mem_Icc`). If moreover
  `ρ_s ≤ 1`, `ρ_L ≤ 1` and `X < 1`, then
  `|S₂₁|² (1 - ρ_s²)(1 - ρ_L²) / (1 + X)² ≤ G_T ≤ |S₂₁|² / (1 - X)²`
  (`Cslib.Electrical.TwoPort.transducerGain_mem_Icc`). When `S₁₁ = 0` or `S₂₂ = 0` (for
  example, a nominally matched pad) and `0 ≤ ρ_s, ρ_L`, both `D = 1 + X` and `D = 1 - X` occur on
  the circles `|Γ_s| = ρ_s`, `|Γ_L| = ρ_L` (`Cslib.Electrical.TwoPort.exists_gainDenom_eq`), so
  for `X ≤ 1` both ends of `|D|` are attained, and the lower end
  of `G_T` is the least transducer gain over the disks
  (`Cslib.Electrical.TwoPort.isLeast_transducerGains`). The upper end of `G_T` is only a bound:
  when `X > 0` and `S₂₁ ≠ 0` it is not attained (it needs `Γ_s = Γ_L = 0`, where `D = 1`).

For a through connection (`S₁₁ = S₂₂ = 0`, `S₁₂ = S₂₁ = 1`), `X = ρ_s ρ_L` and the interval for
`1 / |D|²` is the mismatch-factor interval of `Cslib.Electrical.isLeast_mismatchFactor` and
`Cslib.Electrical.isGreatest_mismatchFactor`. A cascade is covered by taking `S` to be a star
product (`Cslib.Electrical.TwoPort.star`). Every statement holds for all reflection coefficients
in the disks; rational instances are inline examples at the end.

## Main definitions

* `Cslib.Electrical.TwoPort.gainDenom`, `Cslib.Electrical.TwoPort.transducerGain`,
  `Cslib.Electrical.TwoPort.loopBound`, `Cslib.Electrical.TwoPort.transducerGains`.

## Main results

* `Cslib.Electrical.TwoPort.re_mul_conj_eq_transducerGain`: the delivered power.
* `Cslib.Electrical.TwoPort.transducerGain_mem_Icc`,
  `Cslib.Electrical.TwoPort.transducerGain_mem_Icc_of_le`: an enclosing transducer-gain
  interval.
* `Cslib.Electrical.TwoPort.exists_gainDenom_eq`,
  `Cslib.Electrical.TwoPort.isLeast_transducerGains`: attainment when `S₁₁ S₂₂ = 0` (a
  sufficient condition).

## References

The transducer gain is [D. M. Pozar, *Microwave Engineering*, 4th ed., Wiley, 2012][Pozar2012],
(12.13) (p. 561), written there as `|S₂₁|² (1 - |Γ_s|²)(1 - |Γ_L|²) / (|1 - Γ_s Γ_in|²
|1 - S₂₂ Γ_L|²)`, with `Γ_in` his (12.3a) (p. 560). His powers are `Re (V conj I) / 2`, half of
the quantity used here; the ratio is the same. Pozar does not state the interval under uncertain
terminations, which is proved here; the proofs do not follow a source.
-/

public section

open Complex ComplexConjugate

namespace Cslib.Electrical

namespace TwoPort

section Field

variable {K : Type*} [Field K]

/-- The **loop determinant** of a two-port between a source `Γ_s` and a load `Γ_L`:
`(1 - S₁₁ Γ_s)(1 - S₂₂ Γ_L) - S₁₂ S₂₁ Γ_s Γ_L`. -/
@[expose] def gainDenom (S : Matrix (Fin 2) (Fin 2) K) (Γs ΓL : K) : K :=
  (1 - S 0 0 * Γs) * (1 - S 1 1 * ΓL) - S 0 1 * S 1 0 * Γs * ΓL

/-- The loop determinant expanded: `D = 1 - S₁₁ Γ_s - S₂₂ Γ_L + det S · Γ_s Γ_L`. -/
theorem gainDenom_eq_det (S : Matrix (Fin 2) (Fin 2) K) (Γs ΓL : K) :
    gainDenom S Γs ΓL = 1 - S 0 0 * Γs - S 1 1 * ΓL + S.det * (Γs * ΓL) := by
  rw [gainDenom, Matrix.det_fin_two]
  ring

/-- The factorization `D = (1 - S₂₂ Γ_L)(1 - Γ_s Γ_in)` (Pozar's form of the denominator), with
`Γ_in = TwoPort.terminate S Γ_L`, when `1 - S₂₂ Γ_L ≠ 0`. -/
theorem gainDenom_eq_mul_terminate (S : Matrix (Fin 2) (Fin 2) K) {Γs ΓL : K}
    (h : 1 - S 1 1 * ΓL ≠ 0) :
    gainDenom S Γs ΓL = (1 - S 1 1 * ΓL) * (1 - Γs * terminate S ΓL) := by
  rw [gainDenom, terminate]
  field_simp
  ring

end Field

/-- The **transducer gain** `|S₂₁|² (1 - |Γ_s|²)(1 - |Γ_L|²) / |D|²` of a two-port between a
source `Γ_s` and a load `Γ_L`, with `D = TwoPort.gainDenom S Γ_s Γ_L`. -/
@[expose] noncomputable def transducerGain (S : Matrix (Fin 2) (Fin 2) ℂ) (Γs ΓL : ℂ) : ℝ :=
  ‖S 1 0‖ ^ 2 * (1 - ‖Γs‖ ^ 2) * (1 - ‖ΓL‖ ^ 2) / ‖gainDenom S Γs ΓL‖ ^ 2

/-- For a **through connection** the transducer gain is the mismatch ratio. At `Γ_s Γ_L = 1` both
sides are `0` by Lean's convention `x / 0 = 0`. -/
theorem transducerGain_through (Γs ΓL : ℂ) :
    transducerGain !![0, 1; 1, 0] Γs ΓL = mismatchRatio Γs ΓL := by
  simp [transducerGain, gainDenom, mismatchRatio, mismatchFactor, div_eq_mul_inv, mul_comm]

/-- The waves of a source: with `V = V_s - Z_s I`, `(V + z0 I) - Γ_s (V - z0 I) = V_s (1 - Γ_s)`
for `Γ_s = reflection z0 Z_s`. -/
private theorem source_wave {z0 : ℝ} {Vs Zs V I : ℂ} (hs : Zs + z0 ≠ 0) (hV : V = Vs - Zs * I) :
    V + z0 * I - reflection z0 Zs * (V - z0 * I) = Vs * (1 - reflection z0 Zs) := by
  rw [reflection, hV]
  field_simp
  ring

/-- The waves of a load: with `V = -Z_L I`, `V + z0 I = Γ_L (V - z0 I)`. -/
private theorem load_wave {z0 : ℝ} {ZL V I : ℂ} (hl : ZL + z0 ≠ 0) (hV : V = -(ZL * I)) :
    V + z0 * I = reflection z0 ZL * (V - z0 * I) := by
  rw [reflection, hV]
  field_simp
  ring

/-- **Delivered power.** A two-port `S` (real reference `z0 > 0`) is driven at port 1 by a source
`V_s` with internal impedance `Z_s` (`Re Z_s > 0`) and loaded at port 2 by `Z_L`. For every port
behaviour satisfying `S` (currents into the ports), the power `Re (V₂ conj (-I₂))` delivered to
the load is the available power `|V_s|² / (4 Re Z_s)` times the transducer gain, provided
`Z_L + z0 ≠ 0` and `D ≠ 0`. -/
theorem re_mul_conj_eq_transducerGain {z0 : ℝ} (hz0 : 0 < z0) {S : Matrix (Fin 2) (Fin 2) ℂ}
    {Vs Zs ZL : ℂ} {V I : Fin 2 → ℂ} (hS : SatisfiesScattering (z0 : ℂ) S V I)
    (hsrc : V 0 = Vs - Zs * I 0) (hload : V 1 = -(ZL * I 1)) (hRs : 0 < Zs.re)
    (hl : ZL + z0 ≠ 0) (hD : gainDenom S (reflection z0 Zs) (reflection z0 ZL) ≠ 0) :
    (V 1 * conj (-I 1)).re =
      ‖Vs‖ ^ 2 / (4 * Zs.re) * transducerGain S (reflection z0 Zs) (reflection z0 ZL) := by
  have hs : Zs + z0 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [add_re, ofReal_re, zero_re] at this
    linarith
  have hw0 := source_wave hs hsrc
  have hw1 := load_wave hl hload
  set Γs := reflection z0 Zs
  set ΓL := reflection z0 ZL
  have h0 := congrFun hS 0
  have h1 := congrFun hS 1
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two] at h0 h1
  -- The outgoing wave at the load solves `b₂ D = S₂₁ V_s (1 - Γ_s)`.
  have key : (V 1 - z0 * I 1) * gainDenom S Γs ΓL = S 1 0 * (Vs * (1 - Γs)) := by
    rw [gainDenom]
    linear_combination (1 - S 0 0 * Γs) * h1 + (S 1 0 * Γs) * h0 + S 1 0 * hw0 +
      ((1 - S 0 0 * Γs) * S 1 1 + S 1 0 * S 0 1 * Γs) * hw1
  have hb : V 1 - z0 * I 1 = -((ZL + z0) * I 1) := by rw [hload]; ring
  have h1s : 1 - Γs = 2 * z0 / (Zs + z0) := by
    simp only [Γs, reflection]; field_simp; ring
  rw [hb, h1s] at key
  have hn := congrArg (fun z : ℂ => ‖z‖ ^ 2) key
  simp only [norm_mul, norm_neg, norm_div, norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hz0.le, mul_pow, div_pow] at hn
  have hlhs : (V 1 * conj (-I 1)).re = ZL.re * ‖I 1‖ ^ 2 := by
    rw [hload, map_neg, neg_mul_neg, mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal,
      Complex.normSq_eq_norm_sq]
  have hs' : ‖Zs + z0‖ ≠ 0 := norm_ne_zero_iff.2 hs
  have hl' : ‖ZL + z0‖ ≠ 0 := norm_ne_zero_iff.2 hl
  have hD' : ‖gainDenom S Γs ΓL‖ ≠ 0 := norm_ne_zero_iff.2 hD
  rw [hlhs, transducerGain, one_sub_sq_norm_reflection hs, one_sub_sq_norm_reflection hl]
  field_simp
  field_simp at hn
  linear_combination ZL.re * hn

/-! ### The interval under uncertain terminations -/

/-- The **loop bound** `X = |S₁₁| ρ_s + |S₂₂| ρ_L + |det S| ρ_s ρ_L`. -/
@[expose] noncomputable def loopBound (S : Matrix (Fin 2) (Fin 2) ℂ) (ρs ρL : ℝ) : ℝ :=
  ‖S 0 0‖ * ρs + ‖S 1 1‖ * ρL + ‖S.det‖ * (ρs * ρL)

private theorem loopBound_nonneg (S : Matrix (Fin 2) (Fin 2) ℂ) {ρs ρL : ℝ} (hs : 0 ≤ ρs)
    (hl : 0 ≤ ρL) : 0 ≤ loopBound S ρs ρL :=
  add_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) hs) (mul_nonneg (norm_nonneg _) hl))
    (mul_nonneg (norm_nonneg _) (mul_nonneg hs hl))

/-- `1 - X ≤ |D| ≤ 1 + X` for `|Γ_s| ≤ ρ_s`, `|Γ_L| ≤ ρ_L`. -/
theorem norm_gainDenom_mem_Icc (S : Matrix (Fin 2) (Fin 2) ℂ) {ρs ρL : ℝ} {Γs ΓL : ℂ}
    (hs : ‖Γs‖ ≤ ρs) (hl : ‖ΓL‖ ≤ ρL) :
    ‖gainDenom S Γs ΓL‖ ∈ Set.Icc (1 - loopBound S ρs ρL) (1 + loopBound S ρs ρL) := by
  have hρs : 0 ≤ ρs := (norm_nonneg _).trans hs
  have e : ‖-(S 0 0 * Γs) - S 1 1 * ΓL + S.det * (Γs * ΓL)‖ ≤ loopBound S ρs ρL := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_neg, norm_mul]; exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hs hl (norm_nonneg _) hρs) (norm_nonneg _)
  have hD : gainDenom S Γs ΓL = 1 + (-(S 0 0 * Γs) - S 1 1 * ΓL + S.det * (Γs * ΓL)) := by
    rw [gainDenom_eq_det]; ring
  rw [hD]
  constructor
  · have := norm_sub_norm_le (1 : ℂ) (-(-(S 0 0 * Γs) - S 1 1 * ΓL + S.det * (Γs * ΓL)))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  · have := norm_add_le (1 : ℂ) (-(S 0 0 * Γs) - S 1 1 * ΓL + S.det * (Γs * ΓL))
    rw [norm_one] at this
    linarith

/-- **An enclosing transducer-gain interval**: for `|Γ_s| ≤ ρ_s ≤ 1`, `|Γ_L| ≤ ρ_L ≤ 1` and loop
bound `X < 1`, `|S₂₁|² (1 - ρ_s²)(1 - ρ_L²) / (1 + X)² ≤ G_T ≤ |S₂₁|² / (1 - X)²`. -/
theorem transducerGain_mem_Icc (S : Matrix (Fin 2) (Fin 2) ℂ) {ρs ρL : ℝ} {Γs ΓL : ℂ}
    (hs : ‖Γs‖ ≤ ρs) (hl : ‖ΓL‖ ≤ ρL) (hs1 : ρs ≤ 1) (hl1 : ρL ≤ 1)
    (hX : loopBound S ρs ρL < 1) :
    transducerGain S Γs ΓL ∈ Set.Icc
      (‖S 1 0‖ ^ 2 * (1 - ρs ^ 2) * (1 - ρL ^ 2) / (1 + loopBound S ρs ρL) ^ 2)
      (‖S 1 0‖ ^ 2 / (1 - loopBound S ρs ρL) ^ 2) := by
  obtain ⟨hD1, hD2⟩ := norm_gainDenom_mem_Icc S hs hl
  have hd : 0 < 1 - loopBound S ρs ρL := by linarith
  have hn : 0 < ‖gainDenom S Γs ΓL‖ := hd.trans_le hD1
  have hsq1 : (1 - loopBound S ρs ρL) ^ 2 ≤ ‖gainDenom S Γs ΓL‖ ^ 2 :=
    pow_le_pow_left₀ hd.le hD1 2
  have hsq2 : ‖gainDenom S Γs ΓL‖ ^ 2 ≤ (1 + loopBound S ρs ρL) ^ 2 :=
    pow_le_pow_left₀ hn.le hD2 2
  have hρs : 0 ≤ ρs := (norm_nonneg _).trans hs
  have hρL : 0 ≤ ρL := (norm_nonneg _).trans hl
  have ha : 1 - ρs ^ 2 ≤ 1 - ‖Γs‖ ^ 2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hs 2]
  have hb : 1 - ρL ^ 2 ≤ 1 - ‖ΓL‖ ^ 2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hl 2]
  have ha0 : 0 ≤ 1 - ρs ^ 2 := by nlinarith
  have hb0 : 0 ≤ 1 - ρL ^ 2 := by nlinarith
  have ha1 : 1 - ‖Γs‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖Γs‖]
  have hb1 : 1 - ‖ΓL‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖ΓL‖]
  have hg : 0 ≤ ‖S 1 0‖ ^ 2 := sq_nonneg _
  have hX0 := loopBound_nonneg S hρs hρL
  rw [transducerGain]
  constructor
  · rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos hn 2)]
    have hnum : ‖S 1 0‖ ^ 2 * (1 - ρs ^ 2) * (1 - ρL ^ 2) ≤
        ‖S 1 0‖ ^ 2 * (1 - ‖Γs‖ ^ 2) * (1 - ‖ΓL‖ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha hg) hb hb0 (mul_nonneg hg (ha0.trans ha))
    exact mul_le_mul hnum hsq2 (by positivity)
      (mul_nonneg (mul_nonneg hg (ha0.trans ha)) (hb0.trans hb))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : ‖S 1 0‖ ^ 2 * (1 - ‖Γs‖ ^ 2) * (1 - ‖ΓL‖ ^ 2) ≤ ‖S 1 0‖ ^ 2 := by
      have := mul_le_mul ha1 hb1 (hb0.trans hb) zero_le_one
      rw [one_mul] at this
      calc _ = ‖S 1 0‖ ^ 2 * ((1 - ‖Γs‖ ^ 2) * (1 - ‖ΓL‖ ^ 2)) := by ring
        _ ≤ ‖S 1 0‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left this hg
        _ = _ := mul_one _
    exact mul_le_mul hnum hsq1 (by positivity) hg

/-- The interval with any bound `x` on the loop bound, for rational instances: if `X ≤ x < 1`,
then `|S₂₁|² (1 - ρ_s²)(1 - ρ_L²) / (1 + x)² ≤ G_T ≤ |S₂₁|² / (1 - x)²`. -/
theorem transducerGain_mem_Icc_of_le (S : Matrix (Fin 2) (Fin 2) ℂ) {ρs ρL x : ℝ} {Γs ΓL : ℂ}
    (hs : ‖Γs‖ ≤ ρs) (hl : ‖ΓL‖ ≤ ρL) (hs1 : ρs ≤ 1) (hl1 : ρL ≤ 1)
    (hX : loopBound S ρs ρL ≤ x) (hx : x < 1) :
    transducerGain S Γs ΓL ∈ Set.Icc
      (‖S 1 0‖ ^ 2 * (1 - ρs ^ 2) * (1 - ρL ^ 2) / (1 + x) ^ 2)
      (‖S 1 0‖ ^ 2 / (1 - x) ^ 2) := by
  obtain ⟨h1, h2⟩ := transducerGain_mem_Icc S hs hl hs1 hl1 (hX.trans_lt hx)
  have hX0 := loopBound_nonneg S ((norm_nonneg _).trans hs) ((norm_nonneg _).trans hl)
  have hρs : 0 ≤ 1 - ρs ^ 2 := by nlinarith [norm_nonneg Γs]
  have hρL : 0 ≤ 1 - ρL ^ 2 := by nlinarith [norm_nonneg ΓL]
  refine ⟨le_trans ?_ h1, h2.trans ?_⟩
  · exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (sq_nonneg _) hρs) hρL)
      (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (by linarith) 2)
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)

/-! ### Attainment when one port is matched -/

/-- For `z` and `r ≥ 0` there is `w` on the circle `|w| = r` with `z w = |z| r`. -/
private theorem exists_mul_eq_norm_mul (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ w : ℂ, ‖w‖ = r ∧ z * w = ((‖z‖ * r : ℝ) : ℂ) := by
  obtain ⟨c, hc, hcz⟩ := Complex.exists_norm_eq_mul_self z
  refine ⟨(r : ℂ) * c, ?_, ?_⟩
  · rw [norm_mul, hc, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
  · rw [ofReal_mul, hcz]
    ring

/-- `1 - p x + d x y` takes the value `1 + e (|p| ρ₁ + |d| ρ₁ ρ₂)` on the circles
`|x| = ρ₁`, `|y| = ρ₂`, for either sign `e = ±1`. -/
private theorem exists_one_sub_add_eq (p d : ℂ) {ρ₁ ρ₂ e : ℝ} (h₁ : 0 ≤ ρ₁) (h₂ : 0 ≤ ρ₂)
    (he : e * e = 1) :
    ∃ x y : ℂ, ‖x‖ = ρ₁ ∧ ‖y‖ = ρ₂ ∧
      1 - p * x + d * x * y = ((1 + e * (‖p‖ * ρ₁ + ‖d‖ * (ρ₁ * ρ₂)) : ℝ) : ℂ) := by
  have hen : ‖(e : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have : |e| * |e| = 1 := by rw [← abs_mul, he, abs_one]
    nlinarith [abs_nonneg e]
  have hee : (e : ℂ) * e = 1 := by exact_mod_cast he
  obtain ⟨x, hx, ex⟩ := exists_mul_eq_norm_mul (-(e : ℂ) * p) h₁
  obtain ⟨y, hy, ey⟩ := exists_mul_eq_norm_mul ((e : ℂ) * d * x) h₂
  refine ⟨x, y, hx, hy, ?_⟩
  rw [norm_mul, norm_neg, hen, one_mul] at ex
  rw [norm_mul, norm_mul, hen, one_mul, hx] at ey
  push_cast at ex ey ⊢
  linear_combination (e : ℂ) * ex + (e : ℂ) * ey +
    (p * x - d * x * y) * hee

/-- **Attainment.** When `S₁₁ = 0` or `S₂₂ = 0` and `0 ≤ ρ_s, ρ_L`, for either sign `e = ±1`
there are `Γ_s`, `Γ_L` on the circles `|Γ_s| = ρ_s`, `|Γ_L| = ρ_L` with `D = 1 + e X`. So the
upper end of `1 - X ≤ |D| ≤ 1 + X` is attained, and when `X ≤ 1` so is the lower end. -/
theorem exists_gainDenom_eq (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S 0 0 = 0 ∨ S 1 1 = 0)
    {ρs ρL e : ℝ} (hs : 0 ≤ ρs) (hl : 0 ≤ ρL) (he : e * e = 1) :
    ∃ Γs ΓL : ℂ, ‖Γs‖ = ρs ∧ ‖ΓL‖ = ρL ∧
      gainDenom S Γs ΓL = ((1 + e * loopBound S ρs ρL : ℝ) : ℂ) := by
  rcases hS with h0 | h0
  · obtain ⟨x, y, hx, hy, exy⟩ := exists_one_sub_add_eq (S 1 1) S.det hl hs he
    refine ⟨y, x, hy, hx, ?_⟩
    rw [gainDenom_eq_det, loopBound, h0, norm_zero,
      show 1 + e * (0 * ρs + ‖S 1 1‖ * ρL + ‖S.det‖ * (ρs * ρL)) =
        1 + e * (‖S 1 1‖ * ρL + ‖S.det‖ * (ρL * ρs)) by ring, ← exy]
    ring
  · obtain ⟨x, y, hx, hy, exy⟩ := exists_one_sub_add_eq (S 0 0) S.det hs hl he
    refine ⟨x, y, hx, hy, ?_⟩
    rw [gainDenom_eq_det, loopBound, h0, norm_zero,
      show 1 + e * (‖S 0 0‖ * ρs + 0 * ρL + ‖S.det‖ * (ρs * ρL)) =
        1 + e * (‖S 0 0‖ * ρs + ‖S.det‖ * (ρs * ρL)) by ring, ← exy]
    ring

/-- The transducer gains of `S` over all reflection coefficients in the disks `|Γ_s| ≤ ρ_s`,
`|Γ_L| ≤ ρ_L`. -/
@[expose] def transducerGains (S : Matrix (Fin 2) (Fin 2) ℂ) (ρs ρL : ℝ) : Set ℝ :=
  {g | ∃ Γs ΓL : ℂ, ‖Γs‖ ≤ ρs ∧ ‖ΓL‖ ≤ ρL ∧ g = transducerGain S Γs ΓL}

/-- **The least transducer gain** over the disks, when `S₁₁ = 0` or `S₂₂ = 0`,
`0 ≤ ρ_s ≤ 1`, `0 ≤ ρ_L ≤ 1` and `X < 1`, is
`|S₂₁|² (1 - ρ_s²)(1 - ρ_L²) / (1 + X)²`: the worst case of a gain specification. -/
theorem isLeast_transducerGains (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S 0 0 = 0 ∨ S 1 1 = 0)
    {ρs ρL : ℝ} (hs : 0 ≤ ρs) (hl : 0 ≤ ρL) (hs1 : ρs ≤ 1) (hl1 : ρL ≤ 1)
    (hX : loopBound S ρs ρL < 1) :
    IsLeast (transducerGains S ρs ρL)
      (‖S 1 0‖ ^ 2 * (1 - ρs ^ 2) * (1 - ρL ^ 2) / (1 + loopBound S ρs ρL) ^ 2) := by
  refine ⟨?_, fun _ ⟨Γs, ΓL, h1, h2, hg⟩ => hg ▸ (transducerGain_mem_Icc S h1 h2 hs1 hl1 hX).1⟩
  obtain ⟨Γs, ΓL, h1, h2, hD⟩ := exists_gainDenom_eq S hS hs hl (e := 1) (one_mul 1)
  have hX0 := loopBound_nonneg S hs hl
  refine ⟨Γs, ΓL, h1.le, h2.le, ?_⟩
  rw [transducerGain, hD, h1, h2, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-! ### Rational instances -/

/-- A matched 6 dB pad `S = [[0, 1/2], [1/2, 0]]` between terminations with `|Γ| ≤ 1/5`
(VSWR at most `1.5`) has transducer gain in `[0.22, 0.27]`, for every such source and load. -/
private example (Γs ΓL : ℂ) (hs : ‖Γs‖ ≤ 1 / 5) (hl : ‖ΓL‖ ≤ 1 / 5) :
    transducerGain !![0, 1 / 2; 1 / 2, 0] Γs ΓL ∈ Set.Icc (22 / 100) (27 / 100) := by
  have hX : loopBound !![0, 1 / 2; 1 / 2, 0] (1 / 5) (1 / 5) = 1 / 100 := by
    rw [loopBound, Matrix.det_fin_two]
    norm_num
  obtain ⟨h1, h2⟩ := transducerGain_mem_Icc _ hs hl (by norm_num) (by norm_num)
    (by rw [hX]; norm_num)
  rw [hX] at h1 h2
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

/-- A failing specification: the same pad does **not** keep `G_T ≥ 0.23` for every source and
load with `|Γ| ≤ 1/5`, since the least gain over the disks is
`(1/4)(24/25)² / (101/100)² < 0.23`, attained on the circles. -/
private example : ¬ ∀ Γs ΓL : ℂ, ‖Γs‖ ≤ 1 / 5 → ‖ΓL‖ ≤ 1 / 5 →
    23 / 100 ≤ transducerGain !![0, 1 / 2; 1 / 2, 0] Γs ΓL := by
  intro h
  have hX : loopBound !![0, 1 / 2; 1 / 2, 0] (1 / 5) (1 / 5) = 1 / 100 := by
    rw [loopBound, Matrix.det_fin_two]
    norm_num
  obtain ⟨⟨Γs, ΓL, h1, h2, hg⟩, -⟩ := isLeast_transducerGains !![0, 1 / 2; 1 / 2, 0]
    (Or.inl rfl) (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by norm_num) (by norm_num) (by rw [hX]; norm_num)
  have := h Γs ΓL h1 h2
  rw [← hg, hX] at this
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at this
  norm_num at this

end TwoPort

end Cslib.Electrical
