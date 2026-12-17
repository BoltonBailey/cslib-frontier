/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.KrichevskiiThreshold
import Mathlib.Tactic.FinCases

/-!
# Tests for Krichevskii–Hansel Exact Monotone Formula Complexity and Circuit Separation

Concrete witnesses for
`CslibFrontier.Computability.Circuit.Monotone.KrichevskiiThreshold`:

* Exact `krichevskiiBound` and extended-valued `Cslib.Circuits.Monotone.eformulaSize` evaluations
  at `n = 0, 1, 3, 16` (`eformulaSize_threshold_two`), plus the non-monotone boundary check
  `eformulaSize (fun x => !(x 0)) = ⊤` (`eformulaSize_ne_top_iff`);
* Explicit `th2Formula` evaluation and leaf-size checks on `BitString 3` via
  `th2Formula_computes` and `leafSize_th2Formula`;
* General `graphEdgeFn` lower-bound instantiations on the 5-cycle `C_5` (`α = 2`) and the complete
  graph `K_4` (`α = 1`) via `leafSize_ge_of_graphEdgeFn` and `eformulaSize_ge_of_graphEdgeFn`;
* General `threshold 5 3` averaging lower-bound instantiation (`leafSize_threshold_ge` and
  `n_mul_logb_le_leafSize_threshold`);
* Explicit `(3 * n - 5)`-gate binary monotone circuit `th2Circuit` evaluation, size, fan-in,
  same-unit gate-count separation at `n = 5` (`10 < F.size`) and `n = 16` (`43 < F.size`)
  (`th2Circuit_size_lt_formula_size`), quantitative logarithmic separation at `n = 16`
  (`th2Circuit_log_separation`), and super-constant multiplicative separation at `C = 10`
  (`th2Circuit_superconstant_separation`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Monotone.KrichevskiiThreshold

open Cslib Cslib.Circuits Cslib.Circuits.Monotone

/-! ### Exact `krichevskiiBound`, `th2Formula`, and `eformulaSize` witnesses -/

/-- Representative Krichevskii–Hansel monotone formula leaf-size values at `n = 0, 1, 3, 16`. -/
example :
    eformulaSize (threshold 0 2) = 0 ∧
    eformulaSize (threshold 1 2) = 0 ∧
    eformulaSize (threshold 3 2) = 5 ∧
    eformulaSize (threshold 16 2) = 64 := by
  simp only [eformulaSize_threshold_two, krichevskiiBound_zero, krichevskiiBound_one,
    krichevskiiBound_of_one_le (by decide : 1 ≤ 3),
    krichevskiiBound_of_one_le (by decide : 1 ≤ 16)]
  norm_cast

/-- Non-monotone boundary check: negation evaluates to `⊤` (never `0`) under canonical
`Formula.minLeafSize`, `Formula.minSizeWith`, `Formula.minCostWith`, and `eformulaSize`. -/
example :
    eformulaSize (fun x : BitString 1 => !(x 0)) = ⊤ ∧
    Formula.minLeafSize interpretation (fun x : BitString 1 => !(x 0)) = ⊤ ∧
    Formula.minSizeWith interpretation (fun _ => 1) (fun x : BitString 1 => !(x 0)) = ⊤ ∧
    Formula.minCostWith interpretation Formula.leafSize (fun x : BitString 1 => !(x 0)) = ⊤ := by
  have hnot : ¬ ∃ F : Formula signature 1, F.Computes interpretation (fun x => !(x 0)) := by
    rw [exists_computes_iff_monotone]
    intro hmono
    have hle : (![false] : BitString 1) ≤ ![true] := fun i => by fin_cases i; decide
    exact absurd (hmono hle) (by decide)
  exact ⟨Formula.minLeafSize_eq_top_iff.2 hnot, Formula.minLeafSize_eq_top_iff.2 hnot,
    Formula.minSizeWith_eq_top_iff.2 hnot, Formula.minCostWith_eq_top_iff.2 hnot⟩

/-- `th2Formula 3` has `5` leaves and agrees with `threshold 3 2` on concrete `BitString 3`
inputs of weight `1` and `2`. -/
example :
    (th2Formula 3).leafSize = 5 ∧
    (th2Formula 3).eval interpretation ![false, true, false] = false ∧
    (th2Formula 3).eval interpretation ![true, false, true] = true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [leafSize_th2Formula, krichevskiiBound_of_one_le (by decide)]
    decide
  · rw [th2Formula_computes 3]
    decide
  · rw [th2Formula_computes 3]
    decide

/-! ### General graph-edge (`C_5`, `K_4`) and `threshold 5 3` witnesses -/

/-- Decidable 5-cycle graph on `Fin 5`. -/
private def cycle5 : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> fin_cases u <;> simp at h⟩

private instance : DecidableRel cycle5.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val))

/-- Every independent set of `C_5` has cardinality at most `2`. -/
private theorem cycle5_indep_le_two (S : Finset (Fin 5))
    (hS : cycle5.IsIndepSet (S : Set (Fin 5))) : S.card ≤ 2 := by
  have hdec : ∀ T : Finset (Fin 5), (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬cycle5.Adj a b) → T.card ≤ 2 := by
    decide
  exact hdec S fun a ha b hb hab => hS ha hb hab

/-- Concrete `C_5` graph-edge lower bound `⌈5 * log₂(5 / 2)⌉ ≤ eformulaSize (graphEdgeFn cycle5)`
and direct `leafSize` bound for any monotone formula computing `graphEdgeFn cycle5`. -/
example (F : Formula signature 5) (hF : F.Computes interpretation (graphEdgeFn cycle5)) :
    (Nat.ceil ((5 : ℝ) * Real.logb 2 ((5 : ℝ) / 2)) : ℕ∞) ≤ eformulaSize (graphEdgeFn cycle5) ∧
    (5 : ℝ) * Real.logb 2 ((5 : ℝ) / 2) ≤ (F.leafSize : ℝ) := by
  refine ⟨?_, ?_⟩
  · simpa using eformulaSize_ge_of_graphEdgeFn cycle5 cycle5_indep_le_two
  · simpa using leafSize_ge_of_graphEdgeFn cycle5 cycle5_indep_le_two hF

/-- Every independent set of `K_4` (`⊤ : SimpleGraph (Fin 4)`) has cardinality at most `1`. -/
private theorem k4_indep_le_one (S : Finset (Fin 4))
    (hS : (⊤ : SimpleGraph (Fin 4)).IsIndepSet (S : Set (Fin 4))) : S.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  by_contra hab
  exact hS ha hb hab (by simp [hab])

/-- Concrete `K_4` graph-edge lower bound `⌈4 * log₂(4 / 1)⌉ ≤ eformulaSize (graphEdgeFn ⊤)`
and direct `leafSize` bound for any monotone formula computing `graphEdgeFn ⊤`. -/
example (F : Formula signature 4)
    (hF : F.Computes interpretation (graphEdgeFn (⊤ : SimpleGraph (Fin 4)))) :
    (Nat.ceil ((4 : ℝ) * Real.logb 2 ((4 : ℝ) / 1)) : ℕ∞) ≤
      eformulaSize (graphEdgeFn (⊤ : SimpleGraph (Fin 4))) ∧
    (4 : ℝ) * Real.logb 2 ((4 : ℝ) / 1) ≤ (F.leafSize : ℝ) := by
  refine ⟨?_, ?_⟩
  · simpa using eformulaSize_ge_of_graphEdgeFn (⊤ : SimpleGraph (Fin 4)) k4_indep_le_one
  · simpa using leafSize_ge_of_graphEdgeFn (⊤ : SimpleGraph (Fin 4)) k4_indep_le_one hF

/-- Concrete `threshold 5 3` lower bound (`n = 5, k = 3, m = 4`). -/
example (F : Formula signature 5) (hF : F.Computes interpretation (threshold 5 3)) :
    40 ≤ 4 * F.leafSize ∧ (5 : ℝ) * Real.logb 2 4 ≤ (F.leafSize : ℝ) := by
  refine ⟨?_, ?_⟩
  · have h := leafSize_threshold_ge (by decide : 2 ≤ 3) (by decide : 3 ≤ 5) hF
    have hk4 : krichevskiiBound 4 = 8 := by
      rw [krichevskiiBound_of_one_le (by decide)]
      decide
    simpa [hk4] using h
  · simpa using n_mul_logb_le_leafSize_threshold (by decide : 2 ≤ 3) (by decide : 3 ≤ 5) hF

/-! ### Linear `(3 * n - 5)`-gate circuit and same-unit separation witnesses -/

/-- Concrete `th2Circuit` checks at `n = 2, 3, 5, 16`: exact sizes `1, 4, 10, 43`, bounded
fan-in `2`, and evaluation on `BitString 3`. -/
example :
    (th2Circuit 2 (by decide)).size = 1 ∧
    (th2Circuit 3 (by decide)).size = 4 ∧
    (th2Circuit 5 (by decide)).size = 10 ∧
    (th2Circuit 16 (by decide)).size = 43 ∧
    (th2Circuit 16 (by decide)).FanInAtMost 2 ∧
    (th2Circuit 3 (by decide)).eval interpretation ![true, false, true] 0 = true ∧
    (th2Circuit 3 (by decide)).eval interpretation ![false, true, false] 0 = false := by
  refine ⟨th2Circuit_size 2 (by decide), th2Circuit_size 3 (by decide),
    th2Circuit_size 5 (by decide), th2Circuit_size 16 (by decide),
    th2Circuit_fanInAtMost 16 (by decide), ?_, ?_⟩
  · rw [th2Circuit_computes 3 (by decide)]
    decide
  · rw [th2Circuit_computes 3 (by decide)]
    decide

/-- Same-unit gate-count separation witness at the exact threshold `n = 5` (`10 < F.size`). -/
example (F : Formula signature 5) (hF : F.Computes interpretation (threshold 5 2)) :
    10 < F.size := by
  simpa [th2Circuit_size 5 (by decide)] using
    th2Circuit_size_lt_formula_size (by decide : 5 ≤ 5) hF

/-- Same-unit gate-count and quantitative logarithmic separation witnesses at `n = 16`, plus
super-constant multiplicative separation instantiation at `C = 10`. -/
example (F : Formula signature 16) (hF : F.Computes interpretation (threshold 16 2)) :
    43 < F.size ∧
    Real.logb 2 (16 : ℝ) * (43 : ℝ) < 3 * ((F.size : ℝ) + 1) ∧
    ∃ N : ℕ, ∀ (n : ℕ) (hn2 : 2 ≤ n), N ≤ n → ∀ (G : Formula signature n),
      G.Computes interpretation (threshold n 2) →
      (10 : ℝ) * ((th2Circuit n hn2).size : ℝ) < (G.size : ℝ) := by
  refine ⟨?_, ?_, th2Circuit_superconstant_separation 10⟩
  · simpa [th2Circuit_size 16 (by decide)] using
      th2Circuit_size_lt_formula_size (by decide : 5 ≤ 16) hF
  · simpa [th2Circuit_size 16 (by decide)] using
      th2Circuit_log_separation (by decide : 2 ≤ 16) hF

end CslibFrontierTests.Computability.Circuit.Monotone.KrichevskiiThreshold
