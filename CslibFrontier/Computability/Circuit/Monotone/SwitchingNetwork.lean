/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.SwitchingNetwork.Basic
public import CslibFrontier.Computability.Circuit.Monotone.SwitchingNetwork.Simulations
public import CslibFrontier.Computability.Circuit.Monotone.SwitchingNetwork.LowerBound

/-!
# Monotone Switching Networks and Potechin's `mNL ⊄ mL` Separation

This module re-exports the public monotone switching network development establishing `mNC¹ ⊆ mL ⊊
mNL ⊆ mP/poly` [Potechin2010], [Potechin2017], [ChanPotechin2014]:

* `SwitchingNetwork.Basic`: bounded-step reachability (`reachIn`), undirected and directed monotone
  switching networks (`MonotoneSwitchingEdge`, `MonotoneSwitchingNetwork`), computable evaluation
  (`evalUndir`, `evalDir`), `toDir`, `const`, the classes `MonotoneL` / `MonotoneNL` with
  `MonotoneL_subset_MonotoneNL`, directed `s-t` connectivity (`dirAdj`, `dirStConnectivity`,
  `dirDistStConnectivity`), `dirStConnSwitchingNetwork`, and `dirStConnBitsLang_mem_MonotoneNL`.
* `SwitchingNetwork.Simulations`: series-parallel combinators (`input`, `series`, `parallel`),
  linear-size monotone formula translation (`ofFormula`), `MonotoneNC_one_subset_MonotoneL`, and
  `MonotoneNL_subset_MonotonePPoly` via iterated monotone Boolean matrix squaring.
* `SwitchingNetwork.LowerBound`: unconditional `N ^ Ω(log k)` and `N ^ Ω(log N)` undirected
  monotone switching network lower bounds (`pow_le_size_undir_dirDistStConnectivity`,
  `rpow_log_le_size_undir_dirDistStConnectivity`, `rpow_log_le_size_undir_dirStConnectivity`) and
  the separation `dirStConnBitsLang_notMem_MonotoneL` / `MonotoneL_ssubset_MonotoneNL`.

Internal submodule (privately imported by `SwitchingNetwork.LowerBound`, not re-exported here):

* `SwitchingNetwork.DualWitness`: original recursive degree-`(r + 2)` truncated Fourier dual
  witness (`dualWitness`, `dualEdgeInd`), low-degree orthogonality, and `L²` bound.

## Model comparison

`MonotoneSwitchingNetwork` is defined separately from `Cslib.BranchingPrograms.NBP` because `NBP`
models layered acyclic directed branching programs measured by labeled contact count
(`wires.countP (·.label.isSome)`), whereas `MonotoneSwitchingNetwork` models general (possibly
cyclic) multigraphs over `Fin size` with positive variable contacts and always-active (`none`)
rectifier edges, measured by vertex count `|V'| = size`, matching [Potechin2017]
(arXiv:0911.0664v7, Definition 1.3 and Definition 1.6, preprint pp. 39:3--39:4).

## References

* [A. Potechin, *Bounds on Monotone Switching Networks for Directed Connectivity*, FOCS
  2010][Potechin2010]
* [A. Potechin, *Bounds on Monotone Switching Networks for Directed Connectivity*, J. ACM 64(4),
  2017][Potechin2017]
* [S. M. Chan and A. Potechin, *Tight Bounds for Monotone Switching Networks via Fourier Analysis*,
  Theory of Computing 10(15), 2014][ChanPotechin2014]
* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*, SIDMA 1990][KarchmerWigderson1990]
-/
