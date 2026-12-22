/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Kitaev's phase refinement

Kitaev's phase estimation ([Kitaev, Shen, Vyalyi][KitaevShenVyalyi2002], §13.5) measures, for an
unknown phase `x` and `j = 0, …, m - 1`, the angle of `2^j x` on the unit circle `ℝ / ℤ` to
constant precision only, and recovers `x` to precision `2^{-(m+2)}` classically. Starting from the
estimate `a_{m-1}` of `2^{m-1} x`, each step halves the current estimate `y` of `2^{j+1} x`: the
two halves `y / 2` and `y / 2 + 1 / 2` are the candidates for `2^j x`, half a turn apart, and the
one closer to the estimate `aⱼ` of `2^j x` is kept (`Cslib.Quantum.halveToward`,
`Cslib.Quantum.refinePhase`). If every `aⱼ` is within `1 / 8` of `2^j x`, each step keeps the
right candidate and halves the error, so the result is within `2^{-(m+2)}` of `x`
(`Cslib.Quantum.norm_refinePhase_sub_le`). Distances are norms on `UnitAddCircle`.

**Scope.** This is the classical part of step 4c of the Shor plan (issue 20506). The estimates
`aⱼ` themselves come from Hadamard tests (`CslibFrontier/Algorithms/Quantum/HadamardTest.lean`)
and are not constructed here.

## Main definitions

* `Cslib.Quantum.halveToward`: one refinement step.
* `Cslib.Quantum.refinePhase`: Kitaev's refinement of a list of estimates.

## Main results

* `Cslib.Quantum.norm_refinePhase_sub_le`: the refinement is within `2^{-(m+2)}` of the phase.

## References

* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
-/

public section

namespace Cslib.Quantum

open UnitAddCircle

/-- The distance of `x` to the nearest integer: the norm of `x` on the unit circle. -/
local notation "‖" x "‖ₒ" => ‖((x : ℝ) : UnitAddCircle)‖

/-- One refinement step: of the two halves `y / 2` and `y / 2 + 1 / 2` of an estimate `y` of
`2 x`, the one closer to the estimate `a` of `x` on the circle. -/
@[expose] noncomputable def halveToward (y a : ℝ) : ℝ :=
  if ‖y / 2 - a‖ₒ ≤ ‖y / 2 + 1 / 2 - a‖ₒ then y / 2 else y / 2 + 1 / 2

private theorem norm_add_half_ge (t : ℝ) : 1 / 2 - ‖t‖ₒ ≤ ‖t + 1 / 2‖ₒ := by
  have h := norm_sub_le (((t + 1 / 2 : ℝ) : UnitAddCircle)) ((t : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_sub, add_sub_cancel_left,
    show (1 / 2 : ℝ) = 1 / 2 by rfl] at h
  have hhalf : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
    simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  linarith

private theorem coe_add_intCast (u : ℝ) (k : ℤ) :
    ((u + k : ℝ) : UnitAddCircle) = (u : UnitAddCircle) := by
  rw [AddCircle.coe_add]
  simp

/-- The two candidates of a refinement step, `g` within `|δ| / 2` of `x` and `b` half a turn
further: `g` is closer to an estimate `a` of `x` within `1 / 8`. -/
private theorem halve_candidates {x a g b δ : ℝ} (hδ : |δ| < 1 / 4) (ha : ‖a - x‖ₒ < 1 / 8)
    (hg : ((g - x : ℝ) : UnitAddCircle) = ((δ / 2 : ℝ) : UnitAddCircle))
    (hb : ((b - x : ℝ) : UnitAddCircle) = ((δ / 2 + 1 / 2 : ℝ) : UnitAddCircle)) :
    ‖g - a‖ₒ < 1 / 4 ∧ 1 / 4 < ‖b - a‖ₒ ∧ ‖g - x‖ₒ ≤ |δ| / 2 := by
  have hδ2 : ‖δ / 2‖ₒ ≤ |δ| / 2 := by
    rw [UnitAddCircle.norm_eq]
    simpa [abs_div] using round_le (δ / 2) 0
  have hga : ((g - a : ℝ) : UnitAddCircle) = ((δ / 2 - (a - x) : ℝ) : UnitAddCircle) := by
    rw [show g - a = (g - x) - (a - x) by ring, AddCircle.coe_sub, hg, ← AddCircle.coe_sub]
  have hba : ((b - a : ℝ) : UnitAddCircle) = ((δ / 2 - (a - x) + 1 / 2 : ℝ) : UnitAddCircle) := by
    rw [show b - a = (b - x) - (a - x) by ring, AddCircle.coe_sub, hb, ← AddCircle.coe_sub]
    ring_nf
  have hsub : ‖δ / 2 - (a - x)‖ₒ ≤ |δ| / 2 + ‖a - x‖ₒ := by
    rw [AddCircle.coe_sub]
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [hga]; linarith
  · rw [hba]; have := norm_add_half_ge (δ / 2 - (a - x)); linarith
  · rw [hg]; exact hδ2

/-- **A refinement step.** If `y` is within `ε < 1 / 4` of `2 x` and `a` is within `1 / 8` of
`x` on the circle, then `halveToward y a` is within `ε / 2` of `x`. -/
private theorem norm_halveToward_sub_le {x y a ε : ℝ} (hε : ε < 1 / 4)
    (hy : ‖y - 2 * x‖ₒ ≤ ε) (ha : ‖a - x‖ₒ < 1 / 8) :
    ‖halveToward y a - x‖ₒ ≤ ε / 2 := by
  set n := round (y - 2 * x)
  set δ := y - 2 * x - n with hδdef
  have hδε : |δ| ≤ ε := by rw [← UnitAddCircle.norm_eq]; exact hy
  have hδ : |δ| < 1 / 4 := hδε.trans_lt hε
  have hyx : y / 2 - x = n / 2 + δ / 2 := by rw [hδdef]; ring
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' n
  · obtain ⟨h1, h2, h3⟩ := halve_candidates (g := y / 2) (b := y / 2 + 1 / 2) hδ ha
      (by rw [hyx, hk]; push_cast; rw [show 2 * (k : ℝ) / 2 + δ / 2 = δ / 2 + k by ring,
        coe_add_intCast])
      (by rw [show y / 2 + 1 / 2 - x = (y / 2 - x) + 1 / 2 by ring, hyx, hk]; push_cast
          rw [show 2 * (k : ℝ) / 2 + δ / 2 + 1 / 2 = δ / 2 + 1 / 2 + k by ring, coe_add_intCast])
    rw [halveToward, ite_eq_left (by linarith)]
    linarith
  · obtain ⟨h1, h2, h3⟩ := halve_candidates (g := y / 2 + 1 / 2) (b := y / 2) hδ ha
      (by rw [show y / 2 + 1 / 2 - x = (y / 2 - x) + 1 / 2 by ring, hyx, hk]; push_cast
          rw [show (2 * (k : ℝ) + 1) / 2 + δ / 2 + 1 / 2 = δ / 2 + ((k + 1 : ℤ) : ℝ) by
            push_cast; ring, coe_add_intCast])
      (by rw [hyx, hk]; push_cast
          rw [show (2 * (k : ℝ) + 1) / 2 + δ / 2 = δ / 2 + 1 / 2 + k by ring, coe_add_intCast])
    rw [halveToward, ite_eq_right (by linarith)]
    linarith

/-- **Kitaev's phase refinement.** From estimates `a₀, …, a_{m-1}` of `x, 2x, …, 2^{m-1} x` on the
circle, the last estimate is refined downward by `halveToward`. -/
@[expose] noncomputable def refinePhase : List ℝ → ℝ
  | [] => 0
  | [a] => a
  | a :: b :: rest => halveToward (refinePhase (b :: rest)) a

/-- **Precision of Kitaev's phase refinement** ([Kitaev, Shen, Vyalyi][KitaevShenVyalyi2002],
§13.5): if every estimate `aⱼ` is within `1 / 8` of `2^j x` on the circle, the refinement is
within `2^{-(m + 2)}` of `x`, for `m ≥ 1` estimates. -/
theorem norm_refinePhase_sub_le {as : List ℝ} (hne : as ≠ []) {x : ℝ}
    (has : ∀ j (hj : j < as.length), ‖as[j] - 2 ^ j * x‖ₒ < 1 / 8) :
    ‖refinePhase as - x‖ₒ ≤ 1 / 2 ^ (as.length + 2) := by
  induction as generalizing x with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      have := has 0 (by simp)
      simp only [List.getElem_cons_zero, pow_zero, one_mul] at this
      simp only [refinePhase, List.length_singleton]
      exact this.le.trans (by norm_num)
    | cons b rest =>
      have hrest := ih (List.cons_ne_nil b rest) (x := 2 * x) fun j hj => by
        have := has (j + 1) (by simp at hj ⊢; omega)
        rwa [List.getElem_cons_succ, pow_succ, mul_assoc] at this
      have ha := has 0 (by simp)
      simp only [List.getElem_cons_zero, pow_zero, one_mul] at ha
      have hpow : (1 : ℝ) / 2 ^ ((b :: rest).length + 2) ≤ 1 / 8 := by
        rw [div_le_div_iff_of_pos_left one_pos (by positivity) (by norm_num)]
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ ((b :: rest).length + 2) := pow_le_pow_right₀ (by norm_num) (by simp)
      have := norm_halveToward_sub_le (by linarith) hrest ha
      rw [refinePhase]
      refine this.trans (le_of_eq ?_)
      simp only [List.length_cons]
      rw [show rest.length + 1 + 1 + 2 = rest.length + 1 + 2 + 1 by ring, pow_succ]
      ring

end Cslib.Quantum
