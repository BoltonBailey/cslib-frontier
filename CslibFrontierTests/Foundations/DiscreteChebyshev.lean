/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Analysis.DiscreteChebyshev.GridsAndRodrigues
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-! Checked grid boundary examples distinguishing the inner grid `dinSet` and outer grid `doutSet`
for `Cslib.DiscreteChebyshev`. -/

namespace CslibFrontierTests.Foundations.DiscreteChebyshev

open Cslib.DiscreteChebyshev

/-- At `n = 2`, the outer grid `doutSet 2` has cardinality `3` while the inner grid `dinSet 2`
has cardinality `2`. -/
example : (doutSet 2).card = 3 ∧ (dinSet 2).card = 2 :=
  ⟨card_doutSet (by decide), card_dinSet (by decide)⟩

/-- At `n = 2`, `0` is an outer-grid point (`doutPoint 2 1 = 0`) while no inner-grid point
`dinPoint 2 i` equals `0` (`dinSet 2 = {-1/2, 1/2}`). -/
example : doutPoint 2 ⟨1, by decide⟩ = 0 ∧ ∀ i : Fin 2, dinPoint 2 i ≠ 0 := by
  refine ⟨by norm_num [doutPoint], fun i ↦ ?_⟩
  fin_cases i <;> norm_num [dinPoint]

end CslibFrontierTests.Foundations.DiscreteChebyshev
