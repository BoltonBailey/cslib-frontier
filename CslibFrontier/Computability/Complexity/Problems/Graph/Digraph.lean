/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Mathlib.Combinatorics.Digraph.Basic

/-!
# Encoded graphs as digraphs

The edges of an encoded graph, read with their directions.

## Main definitions

* `Cslib.Complexity.Graph.toDigraph`: simple digraph induced by `G` on `{v // v ∈ G.vertices}`.
-/

public section

namespace Cslib.Complexity.Graph

/-- The simple digraph induced by `G` on its declared vertices: `u → v` holds iff `(u.1, v.1)`
appears in `G.edges`. -/
@[expose]
def toDigraph (G : Graph) : Digraph {v // v ∈ G.vertices} where
  Adj u v := (u.val, v.val) ∈ G.edges

end Cslib.Complexity.Graph
