/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.SpanningForestAndPRAM.ThresholdMSF
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.SpanningForestAndPRAM.LogSpaceMSF
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.SpanningForestAndPRAM.CREWToWordRAM
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.SpanningForestAndPRAM.BoolCREWToNC

/-!
# Deterministic Logspace / `L`-Uniform `NC²` MSF & `CREW`-to-`WordRAM`/`NC` Simulation

Deterministic parallel (`FL` / `L` / `LogspaceUniformNC 2`) minimum spanning forest search and
decision on arbitrary weighted multigraphs, together with write-conflict-free synchronous `CREW`
work-span scheduling ([Brent1974], Lemma 2), deterministic two-pass per-schedule lowering onto
`Cslib.WordRAM.Code Basis.standard`, `O(log n)`-round parallel pointer-jumping, and `L`-uniform
static-addressing 1-bit Boolean `CREW`-to-`LogspaceUniformNC` circuit compilation.

This module re-exports the four focused submodules:

* `SpanningForestAndPRAM.ThresholdMSF`: quadratic index tie-breaking (`msfTieWeight`),
  cycle-property threshold MSF characterization (`canonicalThresholdMSF_isMinSpanningForest`),
  raw multigraph `enc_structure` encodings, and the `2 * edges.length`-vertex `thresholdUSTCON`
  equivalence (`canonicalMSFMask_map_weightedEdges`) [Kruskal1956] [CLRS2009].
* `SpanningForestAndPRAM.LogSpaceMSF`: deterministic `FL` search
  (`computableInLogSpace_canonicalMSFMask`), `L` decision (`MinSpanningForestEdgeMem_mem_L`,
  `MinSpanningForestWeightLe_mem_L`), and `L`-uniform `NC²` membership
  (`MinSpanningForestEdgeMem_image_mem_LUniformNC_two`,
  `MinSpanningForestWeightLe_image_mem_LUniformNC_two`) via Reingold's `USTCON_mem_L`
  [Reingold2008] [NisanTaShma1995] [Borodin1977].
* `SpanningForestAndPRAM.CREWToWordRAM`: synchronous static-write `CREW` schedules (`CREWOp`,
  `CREWStage`, `CREWScheduleFits`), Brent work-span scheduling bounds
  (`greedy_makespan_le_of_crewSchedule`, `exists_brentSchedule_of_crewSchedule`), per-schedule
  two-pass `WordRAM` lowering (`size_compileCREWToWordRAM`, `execWithin_compileCREWToWordRAM`),
  and `O(log n)`-round parallel pointer-jumping (`crewRunMem_pointerJump_eq_iterate`,
  `pointerJump_converges_in_log_rounds`) [Brent1974] [ChongHanLam2001].
* `SpanningForestAndPRAM.BoolCREWToNC`: `L`-uniform polynomial-processor static-addressing 1-bit
  Boolean `CREW` schedules (`CREWIndex`, `UniformBoolCREWFamily`) and write-resolution OR-tree
  compilation into `LogspaceUniformNC (k + 1)` (`mem_LUniformNC_succ_of_uniformBoolCREWFamily`)
  [StockmeyerVishkin1984] [Vollmer1999].

## References

* [J. B. Kruskal, Jr., *On the Shortest Spanning Subtree of a Graph and the Traveling Salesman
  Problem*][Kruskal1956]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapters 23 and 27][CLRS2009]
* [O. Reingold, *Undirected connectivity in log-space*][Reingold2008]
* [N. Nisan and A. Ta-Shma, *Symmetric logspace is closed under complement*][NisanTaShma1995]
* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
* [R. P. Brent, *The parallel evaluation of general arithmetic expressions*][Brent1974]
* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum spanning
  trees algorithm*][ChongHanLam2001]
* [L. Stockmeyer and U. Vishkin, *Simulation of Parallel Random Access Machines by
  Circuits*][StockmeyerVishkin1984]
* [H. Vollmer, *Introduction to Circuit Complexity*, Chapter 4][Vollmer1999]
-/
