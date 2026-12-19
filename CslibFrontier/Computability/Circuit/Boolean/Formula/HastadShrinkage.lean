/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.SizeTail
import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Internal.ExcessSize
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogbSqrt

/-!
# Håstad's `p²` De Morgan Formula Shrinkage Theorem

This file formalizes Håstad's `p²` shrinkage theorem for De Morgan formulas under random
restrictions `R_p` [Hastad1998, Theorem 7.1, author's PDF p. 9]. The proof is split across
focused submodules:
- `HastadShrinkage.SizeTail` defines `sizeGe` and proves Lemma 6.1 (`rpCondProb_sizeGe_two_le`).
- `HastadShrinkage.Internal.BadCases` develops the nine-case excess-size decomposition and
  Lemmas 7.3–7.4.
- `HastadShrinkage.Internal.ExcessSize` proves the Lemma 7.2 expected excess-size induction.
- This barrel re-exports `SizeTail` (and transitively `Khrapchenko` and `Simplification`) and
  assembles Theorem 7.1 (`expected_formulaSize_restrict_le`).

## Main definitions

- `Cslib.Circuits.Formula.Hastad.sizeGe`: the event `{ρ | s ≤ L(φ|_ρ)}` of restrictions
  leaving at least `s` leaves in a simplified De Morgan formula.

## Main results

- `Cslib.Circuits.Formula.Hastad.rpCondProb_sizeGe_two_le`: a size-tail estimate from
  [Hastad1998, Lemma 6.1, author's PDF p. 7] bounding
  `Pr[L(φ|_ρ) ≥ 2 | Δ] ≤ q² L √(log₂ L)` under any filter `Δ` when `2 q √(L log₂ L) ≤ 1`.
- `Cslib.Circuits.Formula.Hastad.expected_formulaSize_restrict_le`: Håstad (1998) Theorem 7.1
  bounding `E_{ρ ~ R_p}[L(f|_ρ)] ≤ 12000 p² L (log₂ max 2 (min (1/p) L))^(3/2) + 2 p √L`
  for all `0 < p ≤ 1`.

## Implementation notes

- All formula shrinkage inductions operate on the binary `DMFormula` representation (`const`,
  `lit`, `and`, `or`) introduced in `Simplification.lean`, and transfer back to `Formula` at
  the top level via `DMFormula.ofFormula` and `formulaSize_comp_fill_le_simplifyRestrict`.
- In Lemma 7.3, the case split uses Håstad's constant `20` [Hastad1998, Lemma 7.3, author's PDF
  p. 11], yielding `41 = 2 * 20 + 1` in the small-`q` conjunction recurrence.
- The small- and large-`q` branches use constants `60` and `600`, respectively, in place of
  `30` and `200` in [Hastad1998, Lemma 7.2, author's PDF p. 9]. The final theorem gives
  explicit constants `12000` and `2` for the two terms in the source's big-O bound.

## References

- [Hastad1998] J. Håstad, *The shrinkage exponent of De Morgan formulas is 2*,
  SIAM J. Comput. 27(1), 48–64 (1998).
-/

public section

namespace Cslib.Circuits.Formula.Hastad

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open Cslib.ForMathlib.Real (one_le_logb_two)
open Internal

variable {n : ℕ}

/-- **Håstad (1998) Theorem 7.1 (general `0 < p ≤ 1`):**
`E_{ρ ~ R_p}[L(f|_ρ)] ≤ 12000 * p² * L(f) *
  (log₂(max 2 (min (1 / p) L(f))))^(3/2) + 2 * p * √(L(f))`. -/
theorem expected_formulaSize_restrict_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (f : Formula signature n) :
    rpExpect p (fun ρ => (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ)) ≤
      12000 * p ^ 2 * (f.leafSize : ℝ) *
        Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ))) *
        Real.sqrt (Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ)))) +
      2 * p * Real.sqrt (f.leafSize : ℝ) := by
  let M := Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ)))
  have hM1 : 1 ≤ M := one_le_logb_two (le_max_left 2 _)
  let φ := DMFormula.ofFormula f
  have hφ_le := DMFormula.leafSize_ofFormula_le f
  have hdet : ∀ ρ : PartialAssignment (Fin n),
      (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ) ≤
        ((simplifyRestrict ρ φ).leafSize : ℝ) := fun ρ => by
    exact_mod_cast formulaSize_comp_fill_le_simplifyRestrict (DMFormula.eval_ofFormula f) ρ
  by_cases hp15 : p ≤ 1 / 5
  · have hexp_le : rpExpect p (fun ρ => (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ)) ≤
        E2 p φ + rpProb p (Cset φ Finset.univ) := by
      rw [← rpExpect_leafSize_eq_E2_add_Cset]
      exact rpExpect_mono hp0.le hp1 hdet
    rcases DMFormula.isConstOrNoConst_ofFormula f with ⟨b, hb⟩ | hnc
    · have hE2_0 : E2 p φ = 0 := by rw [show φ = .const b from hb, E2_const]
      have hC_0 : rpProb p (Cset φ Finset.univ) = 0 := by
        simp [show Cset φ Finset.univ = ∅ from Finset.ext fun _ => by
          simp [Cset, show φ = .const b from hb, simplifyRestrict_const], rpProb]
      linarith [show 0 ≤ 12000 * p ^ 2 * (f.leafSize : ℝ) * M * Real.sqrt M +
        2 * p * Real.sqrt (f.leafSize : ℝ) by positivity]
    · have hC : rpProb p (Cset φ Finset.univ) ≤ 2 * p * Real.sqrt (f.leafSize : ℝ) := by
        have h1 := rpCondProb_leafSize_eq_one_le_half hp0.le (by linarith) (φ := φ) isFilter_univ
        rw [rpCondProb_univ] at h1
        have hm := mul_le_mul (qParam_le_five_halves hp0.le hp15)
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr hφ_le)) (Real.sqrt_nonneg _) (by positivity)
        linarith [mul_nonneg hp0.le (Real.sqrt_nonneg (f.leafSize : ℝ))]
      linarith [E2_le_general hp0 hp15 hnc hφ_le]
  · have hp_gt : 1 / 5 < p := not_le.mp hp15
    have hdet_triv : ∀ ρ : PartialAssignment (Fin n),
        (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ) ≤ (f.leafSize : ℝ) := fun ρ =>
      (hdet ρ).trans (Nat.cast_le.mpr ((leafSize_simplifyRestrict_le ρ φ).trans hφ_le))
    have hexp_le := (rpExpect_mono hp0.le hp1 hdet_triv).trans_eq (rpExpect_const p _)
    have hsM1 : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
    have hL0 : 0 ≤ (f.leafSize : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg (sq_nonneg p) hL0, show (1 / 25 : ℝ) ≤ p ^ 2 by nlinarith,
      show 1 ≤ M * Real.sqrt M by nlinarith,
      mul_nonneg (by positivity : 0 ≤ 2 * p) (Real.sqrt_nonneg (f.leafSize : ℝ))]

end Cslib.Circuits.Formula.Hastad
