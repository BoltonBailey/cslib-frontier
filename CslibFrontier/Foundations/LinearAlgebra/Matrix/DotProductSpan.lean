/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Orthogonality of spans for the dot product

Orthogonality for `dotProduct` can be checked on generators: a vector orthogonal to every member
of a set is orthogonal to its span, and two spans are orthogonal as soon as their generating sets
are. Both are Mathlib's `Submodule.mem_orthogonalBilin_span` for the bilinear form
`dotProductBilin`, restated for `dotProduct` so that callers need not introduce the form or rely
on its unfolding.

## Restatements

* `Cslib.ForMathlib.dotProduct_eq_zero_of_mem_span_left`: a vector orthogonal to every member of
  a set is orthogonal to every member of its span.
* `Cslib.ForMathlib.dotProduct_eq_zero_of_mem_span`: if every member of `S` is orthogonal to
  every member of `T`, then every member of the span of `S` is orthogonal to every member of the
  span of `T`. With `S = T`: if the members of `S` are pairwise orthogonal, each also to itself,
  then so are the members of its span.
-/

assert_not_exists Real

public section

namespace Cslib.ForMathlib

open Matrix

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- A vector orthogonal to every member of a set is orthogonal to every member of its span. -/
theorem dotProduct_eq_zero_of_mem_span_left {S : Set (ι → R)} {v : ι → R}
    (h : ∀ u ∈ S, u ⬝ᵥ v = 0) {x : ι → R} (hx : x ∈ Submodule.span R S) : x ⬝ᵥ v = 0 :=
  (Submodule.mem_orthogonalBilin_span (B := dotProductBilin R R)).2 h x hx

/-- If every member of `S` is orthogonal to every member of `T`, then every member of the span of
`S` is orthogonal to every member of the span of `T`. -/
theorem dotProduct_eq_zero_of_mem_span {S T : Set (ι → R)}
    (h : ∀ u ∈ S, ∀ v ∈ T, u ⬝ᵥ v = 0) {x y : ι → R} (hx : x ∈ Submodule.span R S)
    (hy : y ∈ Submodule.span R T) : x ⬝ᵥ y = 0 :=
  dotProduct_comm y x ▸ dotProduct_eq_zero_of_mem_span_left
    (fun v hv => dotProduct_comm x v ▸ dotProduct_eq_zero_of_mem_span_left (h · · v hv) hx) hy

end Cslib.ForMathlib
