/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeSymmetric
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Tests for `DepthThreeSymmetric`

Strict-module client tests exercising all 6 public theorems of
`CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeSymmetric`:
* polytabloid membership in `partialDerivatives 2 (esymm (Fin 4) ℤ 4)` over `ℤ`,
* all-characteristic partial-derivative rank lower bound `14 ≤ rank` for `esymm (Fin 7) (ZMod 2) 4`
  over `ZMod 2`,
* concrete homogeneous depth-three lower bounds (`esymm (Fin 7) (ZMod 2) 4` needing `≥ 3` and
  `esymm (Fin 40) (ZMod 2) 20` needing `≥ 512` product gates),
* Ben-Or's `(n + 1)`-gate non-homogeneous upper bound over `ℚ` (`5` gates for `esymm (Fin 4) ℚ 2`)
  and `esymm_depthThree_separation` (`≥ 512` homogeneous vs. `≤ 41` non-homogeneous at `k = 10`).
-/

namespace CslibFrontierTests.DepthThreeSymmetric

open Cslib.Circuits Cslib.Circuits.DepthThree MvPolynomial Cslib.ForMathlib.MvPolynomial

/-! ### Polytabloid membership and all-characteristic partial-derivative rank -/

example :
    (∏ j : Fin 2, (X (Sum.elim (![(0 : Fin 4), 2]) (![(1 : Fin 4), 3]) (.inr j)) -
      X (Sum.elim (![(0 : Fin 4), 2]) (![(1 : Fin 4), 3]) (.inl j)) : MvPolynomial (Fin 4) ℤ)) ∈
      LinearMap.range (partialDerivatives 2 (esymm (Fin 4) ℤ 4)) := by
  let pair : Fin 2 ⊕ Fin 2 ↪ Fin 4 :=
    ⟨Sum.elim ![0, 2] ![1, 3], by decide⟩
  exact esymm_polytabloid_mem_partialDerivatives pair

example :
    ((14 : ℕ) : Cardinal) ≤ (partialDerivatives 2 (esymm (Fin 7) (ZMod 2) 4)).rank := by
  have h := choose_sub_le_rank_partialDerivatives_esymm (K := ZMod 2) (n := 7) (k := 2)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

/-! ### Concrete depth-three lower bounds, Ben-Or upper bound, and separation -/

example (c : Circuit (SumOfTerms.signature (Term (ZMod 2) (Fin 7) 4)) 0 1)
    (h : c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 0 =
      esymm (Fin 7) (ZMod 2) 4) :
    3 ≤ c.program.cost SumOfTerms.termCost := by
  have hlb := choose_sub_le_mul_cost_esymm (n := 7) (k := 2) (by decide) (by decide) c 0 h
  have h1 : (7 : ℕ).choose 2 - (7 : ℕ).choose 1 = 14 := by decide
  have h2 : (4 : ℕ).choose 2 = 6 := by decide
  rw [h1, h2] at hlb
  omega

example (c : Circuit (SumOfTerms.signature (Term (ZMod 2) (Fin 40) 20)) 0 1)
    (h : c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 0 =
      esymm (Fin 40) (ZMod 2) 20) :
    512 ≤ c.program.cost SumOfTerms.termCost := by
  have hlb := two_pow_pred_le_cost_esymm (k := 10) (by decide) c 0 h
  norm_num at hlb
  exact hlb

example :
    ∃ c : Circuit (SumOfTerms.signature (Term ℚ (Fin 4) 4)) 0 1,
      c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 0 = esymm (Fin 4) ℚ 2 ∧
      c.program.cost SumOfTerms.termCost ≤ 5 := by
  let α : Fin 5 ↪ ℚ := ⟨fun i => (i.val : ℚ), fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  exact exists_cost_le_succ_esymm_benOr (n := 4) (d := 2) (by decide) α

example :
    (∀ {m : ℕ} (c : Circuit (SumOfTerms.signature (Term ℚ (Fin 40) 20)) 0 m) (j : Fin m),
      c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 j = esymm (Fin 40) ℚ 20 →
      512 ≤ c.program.cost SumOfTerms.termCost) ∧
    (∃ c : Circuit (SumOfTerms.signature (Term ℚ (Fin 40) 40)) 0 1,
      c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 0 = esymm (Fin 40) ℚ 20 ∧
      c.program.cost SumOfTerms.termCost ≤ 41) := by
  let α : Fin 41 ↪ ℚ := ⟨fun i => (i.val : ℚ), fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  simpa using esymm_depthThree_separation (K := ℚ) (k := 10) (by decide) α

end CslibFrontierTests.DepthThreeSymmetric
