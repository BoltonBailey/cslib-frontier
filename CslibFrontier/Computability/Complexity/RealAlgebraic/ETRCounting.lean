/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.Space
public import CslibFrontier.Computability.Complexity.Classes.ExistsReal
import CslibFrontier.Computability.Complexity.RealAlgebraic.SingleEquationCounting
import CslibFrontier.Logics.RealArithmetic.FormulaEquation

/-!
# The encoded existential theory of the reals in C₂₆P

The native formula-word compiler reduces satisfiability to a single integer polynomial
equation. Every bit word has a compiled equation, with no real zero when the word is
malformed. The single-equation bound and closure under polynomial-time many-one reductions
give one fixed counting level for ETR and for all problems in ∃ℝ. Containment of that level
in PSPACE gives the space corollaries.

This is the frontier formula-word analogue of
`LeanCanny.CountingHierarchy.etr_mem_CountingLevel` and
`LeanCanny.CountingHierarchy.existsReal_subset_CountingLevel` in lean-canny revision
`970f28a5ecefc1327402ade16c068aa4b1b2c183`, in the file
`LeanCanny.CountingHierarchy.ExistentialUpperBound`. The input uses the native flat
constructor encoding of integer arithmetic terms and Boolean formulas.

## Main results

* `Cslib.Complexity.etr_mem_CountingLevel` places encoded ETR in C₂₆P.
* `Cslib.Complexity.existsReal_subset_CountingLevel` transfers the bound to ∃ℝ.
* `Cslib.Complexity.etr_mem_PSPACE` and `Cslib.Complexity.existsReal_subset_PSPACE`
  give the polynomial-space corollaries.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Logic.RealArithmetic

private theorem etr_reduces_realSingleEquation :
    PolyTimeReducible encBits encBits ETR RealSingleEquation := by
  refine ⟨fun word => encTerm (formulaEquationArity word) (formulaWordEquation true word),
    formulaWordEquation_polyTime true, ?_⟩
  intro word
  rw [mem_ETR_iff_ofWord, encTerm_mem_RealSingleEquation]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, _, hy⟩ := (formulaWordEquation_eval_zero_iff true word x).mpr hx
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, (formulaWordEquation_eval_zero_iff true word _).mp ⟨y, rfl, hy⟩⟩

/-- Encoded ETR is in the twenty-sixth counting level on all bit words. -/
theorem etr_mem_CountingLevel : ETR ∈ CountingLevel 26 encBits :=
  etr_reduces_realSingleEquation.mem_CountingLevel realSingleEquation_mem_countingLevel

/-- Every language polynomial-time many-one reducible to ETR is in C₂₆P. -/
theorem existsReal_subset_CountingLevel {α : Type} (enc : α ↪ List Bool) :
    ExistsReal enc ⊆ CountingLevel 26 enc :=
  fun _ h => h.mem_CountingLevel etr_mem_CountingLevel

/-- The encoded existential theory of the reals is decidable in polynomial space. -/
theorem etr_mem_PSPACE : ETR ∈ PSPACE encBits :=
  CountingLevel_subset_PSPACE 26 etr_mem_CountingLevel

/-- The class ∃ℝ is contained in PSPACE. -/
theorem existsReal_subset_PSPACE {α : Type} (enc : α ↪ List Bool) :
    ExistsReal enc ⊆ PSPACE enc :=
  (existsReal_subset_CountingLevel enc).trans (CountingLevel_subset_PSPACE 26)

end Cslib.Complexity
