/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Basic
public import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Inclusion

/-!
# Cai's theorem: `S₂P ⊆ ZPP^NP`, `MA ⊆ ZPP^NP`, and fixed-polynomial circuit lower bounds

Public barrel re-exporting `Cslib.Complexity.ZPPNP`, its `SAT` collapse and closure properties,
and Cai's theorem `S₂P ⊆ ZPP^NP` ([Cai][Cai2007]):

* `CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Basic`: definition of
  `Cslib.Complexity.ZPPNP`, complement closure (`Cslib.Complexity.compl_mem_ZPPNP_iff`),
  Cook–Levin `SAT` collapse (`Cslib.Complexity.ZPPNP_eq_ZPPWithOracle_image_SAT`), and
  polynomial-time many-one reduction closure
  (`Cslib.Complexity.PolyTimeReducible.ZPPWithOracle_subset`,
  `Cslib.Complexity.PolyTimeReducible.mem_ZPPWithOracle`,
  `Cslib.Complexity.PolyTimeReducible.mem_ZPPNP`).
* `CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Inclusion`: relativized and
  unrelativized Cai's theorem
  (`Cslib.Complexity.exists_mem_NPWithOracle_and_mem_ZPPWithOracle_of_isS2PVerifier`,
  `Cslib.Complexity.S2P_subset_ZPPWithOracle_image_SAT`, `Cslib.Complexity.S2P_subset_ZPPNP`),
  `Cslib.Complexity.MA_subset_ZPPNP`, `Cslib.Complexity.BPP_subset_ZPPNP`,
  `Cslib.Complexity.ZPPNP_subset_SigmaP_two_inter_PiP_two`, and unconditional fixed-polynomial
  Boolean circuit lower bounds (`Cslib.Complexity.exists_mem_ZPPNP_notMem_SIZE`).

## References

* [J.-Y. Cai, *S₂^p ⊆ ZPP^{NP}*][Cai2007]
-/
