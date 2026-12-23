/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Dijkstra.FibonacciStatement
import CslibFrontier.Algorithms.Lean.Dijkstra.Native.Fibonacci

/-!
# Dijkstra's Algorithm with a Fibonacci Heap in `O(m + n (⌊log₂ n⌋ + 1))` Time

This module proves the Fredman–Tarjan running-time bounds (`FibonacciSpecStatement` and
`FibonacciStatement`) for single-source shortest paths on the exact-basis word RAM
(`Program .exact r`) via `Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci.exists_program_state`.

Given a weighted directed multigraph `G : ListInstance` (`n` vertices, `m` edges, maximum weight
`G.maxWeight`) in compressed-sparse-row adjacency-list form (`G.encode`) and any word width `w`
satisfying `Fits w (8 * (G.n + G.m + 2) * (G.maxWeight + 2))`, one fixed flat program and uniform
constant `K` halt within `K * (m + min n (m + 1) * (⌊log₂ n⌋ + 1))` instructions (including input
parsing and `halt`) and write `encodeDist (G.dist G.source v)` (`0` for `⊤`, `d + 1` for finite
`d`) to each `G.outAddr v`. Zero-initialized memory past the input yields `O(1)` workspace setup
and ≤ `min n (m + 1)` extractions; `FibonacciSpec.toLinearSpec` gives `O(m + n (⌊log₂ n⌋ + 1))`.

## Main results

* `Cslib.Algorithms.WordRAM.Dijkstra.fibonacciSpecStatement`: single-source shortest paths in
  `O(m + min(n, m + 1) (⌊log₂ n⌋ + 1))` instructions.
* `Cslib.Algorithms.WordRAM.Dijkstra.fibonacciStatement`: single-source shortest paths in
  `O(m + n (⌊log₂ n⌋ + 1))` instructions.

## References

* [E. W. Dijkstra, *A note on two problems in connexion with graphs*][Dijkstra1959]
* [M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network optimization
  algorithms*][FredmanTarjan1987], Section 4 (pp. 609–610).
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009], Section 24.3 (p. 662).
-/

public section

namespace Cslib.Algorithms.WordRAM.Dijkstra

/-- **Reachable-vertex Fibonacci-heap Dijkstra theorem.** -/
theorem fibonacciSpecStatement : FibonacciSpecStatement :=
  let ⟨r, C, pc, p, _, he⟩ := Lean.Dijkstra.Native.Fibonacci.exists_program_state
  ⟨r, p, C, fun G w hw =>
    let ⟨y, s, hr, hh, _, ht, hd⟩ := he G w hw
    ⟨⟨pc, y⟩, s, hr, ⟨0, hh⟩, ht, hd⟩⟩

/-- **Fibonacci-heap Dijkstra main theorem.** Some word-RAM program over the exact basis computes
all shortest-path distances from the source of a weighted directed graph with `n` vertices and `m`
edges, given by adjacency lists, within `O(m + n (⌊log₂ n⌋ + 1))` instructions. -/
theorem fibonacciStatement : FibonacciStatement :=
  fibonacciSpecStatement.imp fun _ h => h.imp fun _ h => h.imp fun _ => FibonacciSpec.toLinearSpec

end Cslib.Algorithms.WordRAM.Dijkstra
