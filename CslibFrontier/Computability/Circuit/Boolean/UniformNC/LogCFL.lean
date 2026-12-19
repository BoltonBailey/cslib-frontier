/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL.Inclusions

/-!
# Venkateswaran–Ruzzo bounds for `LogCFL`: `L`-uniform `AC¹`, `L`-uniform `NC²`, `LogCFL ⊂ PolyL`

Re-exports the Venkateswaran–Ruzzo `L`-uniform circuit upper bounds and strict space inclusions
for `Cslib.Complexity.LogCFL` (defined via Sudborough's `AuxPDA(O(log n), poly)` machine
characterization [Sudborough1978]) from the three focused submodules under
`CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL`:

* `LogCFL.Gadgets`: flat radix-`S` 4-tuple indexing, tag/arity `Unbounded.signature` gate code
  evaluators and depth bounds, and fixed-depth semi-unbounded NNF 1-bit and 2-bit input-query
  gadgets.
* `LogCFL.Contraction`: single-source-of-truth balanced tree-contraction semi-unbounded NNF
  circuit compiler (`acCircuit`), depth `≤ 2 * R + 5`, exact `balancedCircuit` equivalence, and
  `isSemiUnboundedNNF_acCircuit`.
* `LogCFL.Inclusions`: deterministic logspace uniformity via
  `Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots`, `AuxPDA` instantiation, and the
  main complexity inclusions (`BalancedContraction.exists_logSpace_semiUnbounded_of_mem_LogCFL`,
  `LogCFL_subset_LogspaceUniformAC_one`, `LogCFL_subset_AC_one`, `LogCFL_subset_LUniformNC_two`,
  `LogCFL_subset_P_inter_PolyL`, `LogCFL_ssubset_PolyL`, `LogCFL_ssubset_DSPACE_id`,
  `LogCFL_ssubset_PSPACE`).

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
* [W. L. Ruzzo, *Tree-size bounded alternation*][Ruzzo1980]
* [I. H. Sudborough, *On the tape complexity of deterministic context-free
  languages*][Sudborough1978]
* [H. Venkateswaran, *Properties that characterize LOGCFL*][Venkateswaran1991]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
-/
