/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.RandomGraph
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Spread.Basic
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Spread.PairedJanson
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Spread.Shrink
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Spread.Branching

/-!
# Spread positive DNFs, pair DNFs, moment-method Janson, branching, and vertex shrinking

This umbrella module re-exports the four submodules implementing the gate approximators and core
combinatorial/probabilistic engines for Rossman's constant-depth `k`-clique lower
bound [Rossman2008]:

* `Spread.Basic`: positive DNFs (`PosDNF`), extension-spreadness (`extSum`, `weightSum`,
  `IsSpread`), conditioned reduction (`reduceDNF`), pair DNFs (`PairDNF`, `PairTerm`,
  `SignedPairDNF`), well-formedness (`PairDNF.WellFormed`), smallness (`SmallOn`,
  `PairDNF.SmallOn`), and fiberwise powerset peeling bounds.
* `Spread.PairedJanson`: heavy/light splitting (`heavyTerms`), spreadness preservation
  (`isSpread_heavyTerms`), the extended Janson lower tail (`bernProb_uniform_petal_le_half`),
  the moment-method paired Janson bound (`bernProb_pairJanson_bad_le`), and heavy-term witness
  bounds (`bernProb_heavy_witness_bad_le`).
* `Spread.Shrink`: vertex-subsampling DNF restriction (`restrictPosDNF`,
  `eval_restrictPosDNF_iff`) and the `m`-th moment shrink lemma (`shrinkConst`,
  `shrink_extSum_bad_prob_le`).
* `Spread.Branching`: canonical bounded-depth positive branching (`PosBranchOut`, `posBranch`,
  `posBranch_isSpread`, `posBranch_trunc_weight_le`, `posBranch_nodes_weight_le`,
  `posBranch_exists_high_potential`) and difference expansion (`diffExpand`, `diffExpandToPairDNF`,
  `diffExpand_isSpread`, `PairDNF.wellFormed_diffExpandToPairDNF`,
  `diffExpand_exists_high_potential`).

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/
