/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Int.Notation

/-!
# Exact Triangle on three integer weight matrices

The three parts have `t` vertices each. The matrices give the weights between the first and
second, second and third, and first and third parts. A triangle has weight zero when the sum of
its three edge weights is zero. A reduction can supply these matrices directly to a solver.

## Main definitions

* `ExactTriangle.HasZeroTriangleOver`: existence of a zero-weight triangle for weight matrices
  over any type `G` with `+` and `0`.
* `ExactTriangle.HasZeroTriangle`: existence of a zero-weight triangle for arbitrary integer
  matrices.

## Main results

Algorithmic correctness theorems are stated in consumer modules.

## References

* [V. Vassilevska Williams and R. Williams, *Finding, minimizing, and counting weighted
  subgraphs*][VassilevskaWilliamsWilliams2013]
-/

@[expose] public section

namespace Cslib.Algorithms.ExactTriangle

/-- A complete tripartite graph with `t` vertices per part and edge weights in a type `G` with `+`
and `0` has a zero-weight triangle. The entries `wAB a b`, `wBC b c`, and `wAC a c` weight the
edges between parts A–B, B–C, and A–C, respectively. -/
def HasZeroTriangleOver {G : Type*} [Add G] [Zero G] {t : ℕ}
    (wAB wBC wAC : Fin t → Fin t → G) : Prop :=
  ∃ a b c, wAB a b + wBC b c + wAC a c = 0

/-- A complete tripartite graph with `t` vertices per part has a zero-weight triangle.
The entries `wAB a b`, `wBC b c` and `wAC a c` weight the edges between parts A–B, B–C and A–C,
respectively. Some vertices `a`, `b`, `c` must satisfy `wAB a b + wBC b c + wAC a c = 0`. -/
def HasZeroTriangle {t : ℕ} (wAB wBC wAC : Fin t → Fin t → ℤ) : Prop :=
  ∃ a b c, wAB a b + wBC b c + wAC a c = 0

end Cslib.Algorithms.ExactTriangle
