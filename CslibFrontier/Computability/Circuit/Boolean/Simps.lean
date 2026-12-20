/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Circuit.Simps

/-!
# Normalizing and bounding Boolean circuits

Extends the generic circuit automation of `CslibFrontier.Computability.Circuit.Simps` to Boolean
formulas over `Cslib.Circuits.Boolean.signature`. It proves weighted-cost equations for the
primitive Boolean connectives (`const`, `not`, `and`, `or`) and registers the evaluation, size,
leaf-size, and depth lemmas for Boolean formulas in `circuit_simps`, together with
`Formula.depth_xor_le` in `circuit_bound`.

* `simp only [circuit_simps, ...]` normalizes `Formula.eval`, `Formula.size`, `Formula.leafSize`,
  `Formula.depth`, and weighted `Formula.cost` through Boolean connectives.
* `circuit_bound [...]` closes depth bounds that pass through `Formula.xor` via
  `Formula.depth_xor_le`.

## Main results

* `Cslib.Circuits.Formula.cost_const`, `Cslib.Circuits.Formula.cost_not`,
  `Cslib.Circuits.Formula.cost_and`, `Cslib.Circuits.Formula.cost_or`: weighted cost equations
  for the primitive Boolean connectives, tagged `@[simp, circuit_simps]`.

## Automation

* `circuit_simps`: registers `eval_*`, `size_*`, `leafSize_*`, `depth_*`, and `cost_*` lemmas for
  Boolean formula connectives.
* `circuit_bound`: registers `Cslib.Circuits.Formula.depth_xor_le`.
-/

public section

namespace Cslib.Circuits.Formula

open Boolean

variable {n : ℕ} {F G : Formula signature n}

/-- The weighted cost of `const c` is `cost (.const c)`. -/
@[simp, circuit_simps] theorem cost_const (cost : signature.Op → ℕ) (c : Bool) :
    (const c : Formula signature n).cost cost = cost (.const c) := by
  simp [const]

/-- The weighted cost of `F.not` adds `cost .not` to the weighted cost of `F`. -/
@[simp, circuit_simps] theorem cost_not (cost : signature.Op → ℕ) :
    F.not.cost cost = F.cost cost + cost .not := by
  simp [not]

/-- The weighted cost of `F.and G` adds `cost .and` to the weighted costs of `F` and `G`. -/
@[simp, circuit_simps] theorem cost_and (cost : signature.Op → ℕ) :
    (F.and G).cost cost = F.cost cost + G.cost cost + cost .and := by
  simp [and, Fin.sum_univ_two]

/-- The weighted cost of `F.or G` adds `cost .or` to the weighted costs of `F` and `G`. -/
@[simp, circuit_simps] theorem cost_or (cost : signature.Op → ℕ) :
    (F.or G).cost cost = F.cost cost + G.cost cost + cost .or := by
  simp [or, Fin.sum_univ_two]

end Cslib.Circuits.Formula

open Cslib.Circuits

attribute [circuit_simps]
  Formula.eval_const Formula.eval_not Formula.eval_and Formula.eval_or Formula.eval_xor
  Formula.size_const Formula.size_not Formula.size_and Formula.size_or Formula.size_xor
  Formula.leafSize_const Formula.leafSize_not Formula.leafSize_and Formula.leafSize_or
  Formula.leafSize_xor
  Formula.depth_const Formula.depth_not Formula.depth_and Formula.depth_or

attribute [circuit_bound] Formula.depth_xor_le

end
