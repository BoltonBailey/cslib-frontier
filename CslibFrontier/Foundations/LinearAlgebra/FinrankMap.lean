/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate (Mathlib, finrank form of `LinearMap.rank_map_add_rank_inf_ker`)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank–nullity for the restriction of a linear map to a submodule

`Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker` is the `Module.finrank` form of
Mathlib's `LinearMap.rank_map_add_rank_inf_ker`: for a linear map `f` over a ring satisfying
`HasRankNullity` and `StrongRankCondition` (in particular any field or integral domain such as
`ℤ`) and a finitely generated submodule `p`, `dim f(p) + dim (p ∩ ker f) = dim p`. Mathlib has only
the cardinal-valued versions (`LinearMap.rank_map_add_rank_inf_ker`,
`LinearMap.lift_rank_map_add_rank_inf_ker`).

## Main results

* `Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker`: rank–nullity for `f` restricted to
  `p`.
-/

public section

namespace Cslib.ForMathlib.LinearMap

universe u

variable {K : Type*} {M : Type u} {N : Type*}
  [Ring K] [HasRankNullity.{u} K] [StrongRankCondition K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Rank–nullity on a finitely generated submodule: `dim f(p) + dim (p ∩ ker f) = dim p`. -/
theorem finrank_map_add_finrank_inf_ker (f : M →ₗ[K] N) (p : Submodule K M)
    [Module.Finite K p] :
    Module.finrank K (p.map f) + Module.finrank K ↥(p ⊓ LinearMap.ker f) =
      Module.finrank K p := by
  have h := (f.domRestrict p).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq p, Submodule.map_comap_subtype] at h
  exact h

end Cslib.ForMathlib.LinearMap
