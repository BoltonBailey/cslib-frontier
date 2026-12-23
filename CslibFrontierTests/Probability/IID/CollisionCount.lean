/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.IID.CrossCollisionCount

/-!
# Tests for collision counts of fixed samples

The bound `sq_le_card_mul_collisionCount` is attained when every value occurs equally often, so it
cannot be strengthened, and `collisionCount_append` is checked on a sample by evaluation.
-/

open Cslib.Probability.PMF

/-- Three distinct values from three: `3² = 3 · (2 · 0 + 3)`, so the bound is attained. -/
example : (3 : ℕ) ^ 2 = Fintype.card (Fin 3) * (2 * collisionCount (id : Fin 3 → Fin 3) + 3) := by
  decide

/-- `a b a b` from two values: `4² = 2 · (2 · 2 + 4)`, so the bound is also attained with
collisions. -/
example : (4 : ℕ) ^ 2 =
    Fintype.card (Fin 2) * (2 * collisionCount (![0, 1, 0, 1] : Fin 4 → Fin 2) + 4) := by
  decide

/-- `a a b` joined to `a b` gives `a a b a b`: one collision in the first, none in the second,
three pairs across, and four in all. -/
example : collisionCount (Fin.append ![0, 0, 1] ![0, 1] : Fin 5 → Fin 2) = 4 ∧
    collisionCount (![0, 0, 1] : Fin 3 → Fin 2) = 1 ∧
    collisionCount (![0, 1] : Fin 2 → Fin 2) = 0 ∧
    crossCollisionCount (![0, 0, 1] : Fin 3 → Fin 2) ![0, 1] = 3 := by
  decide
