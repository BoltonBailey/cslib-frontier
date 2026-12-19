/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign.Basic
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign.Salted
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign.Det
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign.Conservation

/-!
# Classical ROM EUF-CMA for deterministic and salted hash-and-sign trapdoor signatures

Barrel module re-exporting the submodules under
`CslibFrontier/Crypto/Protocols/UOV/HashAndSign/`:

* `Basic`: `TrapdoorPreimageSystem`, `idealUOVSystem`, preimage simulatability (`PS`) experiments
  (`psExperimentReal`, `psExperimentSim`), `detScheme`, `saltedScheme`, completeness
  (`detScheme_correct`, `saltedScheme_correct`), forger lifting (`liftForger`), and lazy target
  sampling (`lookupOrSampleTarget`).
* `Salted`: salted ROM EUF-CMA reductions (`saltedPSDistinguisher`, `saltedInverter`) and
  classical-ROM EUF-CMA bounds (`saltedRomWorldEufCma_succProbability_le`,
  `eufCmaGame_saltedScheme_succProbability_le`) after `[KosugeXagawa2022]`, Theorem 1 (without
  retry).
* `Det`: deterministic unsalted ROM EUF-CMA reductions (`detPSDistinguisher`,
  `detPSOneDistinguisher`, `detInverter`) and classical-ROM EUF-CMA bounds
  (`detRomWorldEufCma_succProbability_le`, `eufCmaGame_detScheme_succProbability_le`, original to
  this library).
* `Conservation`: extracted-model single-issuer VOLE-ACT credit conservation in the lazy classical
  ROM at `tag = Prod.mk`, explicit target-forgery (`romTargetForger`) and commitment-binding
  (`detCommitmentBindingReduction`, `saltedCommitmentBindingReduction`) reductions, and end-to-end
  conservation bounds (`romExtractedConservationExperiment_succProbability_le`,
  `romExtractedConservationExperiment_detScheme_succProbability_le`,
  `romExtractedConservationExperiment_saltedScheme_succProbability_le`).

## References

* [W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting
  Documentation*, v3.0, Appendix A, Definition 2, p. 49][UOV2026].
* [*VOLE-ACT*][VOLEACT2026], Protocol Specification / Parameters / Tag and Spending.
* [Baum et al., *PoMFRIT*, USENIX prepublication, Definition 3.1][PoMFRIT2026].
* [H. Kosuge and K. Xagawa, *Probabilistic Hash-and-Sign with Retry in the Quantum Random Oracle
  Model*, ePrint 2022/1359, Figure 4, Theorem 1, and Proposition 3][KosugeXagawa2022].
-/
