/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Basic
public import CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Pack
public import CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.PackSecurity
public import CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Security

/-!
# HintlessPIR: Hintless Single-Server Computational PIR

Hub module for the HintlessPIR construction eliminating SimplePIR's query-independent offline hint
`H = D * A` (`r * n * w` bits) by homomorphically evaluating `H *ᵥ s` over the negacyclic ring
`R_Q = ℤ_Q[X] / (X^d + 1)` (`d = 2^m`, `1 ≤ m`, odd `Q > 2^w`):

* `CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Basic`: parameter bundle
  (`HintlessPIRParams`), deterministic query/answer/decode (`hintlessQuery`, `hintlessAnswer`,
  `hintlessDecodeHint`, `hintlessDecode`), exact correctness (`hintlessDecodeHint_eq`,
  `hintlessPIR_correct`), exact
  fixed-width online communication (`hintlessPIR_comm_bits`, `hintlessOnlineCommBits_le`), and
  sublinear IT-PIR separation against `Protocols.PIR.IndexedScheme` (`hintlessPIR_beats_itpir`).
* `CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Pack`: end-to-end InspiRING 2-KSK
  response-packing variant (`hintlessPackedQuery`, `hintSlotMask`, `hintSlotBody`,
  `hintlessPackedAnswer`, `phase_hintlessPackedAnswer_slot`, `hintlessPackedPIR_correct`).
* `CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.PackSecurity`: protocol bridge
  (`hintlessPackedViewLaw_eq_hintlessPackedQuery`) and fixed-index, single-query uniform strict-PPT
  query privacy for the InspiRING-packed variant
  (`hintlessPackedPIR_query_indistinguishable_uniform_of_automorphCircularSecure`,
  `hintlessPackedPIR_query_private_of_automorphCircularSecure`) under `DecisionLWE`, rank-1
  `DecisionModuleLWEWith`, and the novel assumption `InspiRING.AutomorphCircularSecure`.
* `CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Security`: protocol bridge
  (`hintlessQueryLaw_eq_hintlessQuery`), concrete two-hybrid advantage bound
  (`hintlessPIR_query_advantage_le`), and asymptotic uniform strict-PPT fixed-index query privacy
  (`hintlessQuery_indistinguishable_hybrid`, `hintlessHybrid_indistinguishable_uniform`,
  `hintlessPIR_query_indistinguishable_uniform`, `hintlessPIR_query_private`,
  `hintlessPIR_query_private_of_decisionModuleLWE`) under `DecisionLWE` and rank-1
  `DecisionModuleLWEWith` / `DecisionModuleLWE` with zero circular-security assumption.

## Scope

This development proves deterministic worst-case correctness, unframed fixed-width online wire
sizes with sublinear separation against single-server IT-PIR, end-to-end InspiRING packing
correctness, fixed-index uniform strict-PPT query privacy for the direct-RLWE query
`hintlessQuery` under `DecisionLWE` and rank-1 `DecisionModuleLWEWith` / `DecisionModuleLWE`
(`HintlessPIR.Security`, with no circular-security assumption), and fixed-index, single-query
uniform strict-PPT query privacy for the InspiRING-packed variant (`HintlessPIR.PackSecurity`:
`hintlessPackedPIR_query_indistinguishable_uniform_of_automorphCircularSecure`,
`hintlessPackedPIR_query_private_of_automorphCircularSecure`) under `DecisionLWE`, rank-1
`DecisionModuleLWEWith`, and the novel assumption `InspiRING.AutomorphCircularSecure`. For the
direct-RLWE variant, adaptive multi-query privacy in the `OfflineOnlineCPIR` model is proved in
`OfflineOnline.HintlessPIR.Privacy` (`isMultiQueryCompPrivate_hintlessPIROfflineOnline`). For the
packed variant, adaptive multi-query privacy in the `OfflineOnlineCPIR` model and a fair-coin
strict-PPT client sampler—together with sampled-noise decryption failure probabilities and
honest-party machine runtime certificates—remain open under #12909. No primary-source internal
theorem/section locators or `register_result` entries are claimed.

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009],
  J. ACM 2009.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
-/
