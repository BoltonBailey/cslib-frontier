/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.HintlessPIR.Protocol
public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.HintlessPIR.Privacy

/-!
# Zero-Hint HintlessPIR Instantiation of `OfflineOnlineCPIR`

Thin umbrella module re-exporting the scaled-parameter zero-hint HintlessPIR `OfflineOnlineCPIR`
instantiation (motivated by [LiMicciancioRaykovaSchultzWu2024], tracked under `#12909`), wrapping
the deterministic algebraic protocol, fixed-width codecs, and security infrastructure in
`HintlessPIR.Basic` and `HintlessPIR.Security` on a single shared sampler:

* `CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.HintlessPIR.Protocol`:
  parameter schedule `hintlessParams`, protocol definition `hintlessPIROfflineOnline`, exact
  unframed concrete wire bounds (`0` setup upload, `0` offline hint, `hintlessUploadBits` upload,
  `hintlessDownloadBits` download), unbounded-query zero-error correctness
  (`isCorrect_hintlessPIROfflineOnline`), and per-query wire / RLWE noise / simulator laws.
* `CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.HintlessPIR.Privacy`:
  concrete `2 * Q`-term `ModuleLWE.advantage + LWE.advantage` adaptive privacy bounds
  (`hintlessPIROfflineOnline_ideal_advantage_le`, `hintlessPIROfflineOnline_multiQueryAdvantage_le`)
  and asymptotic uniform strict-PPT multi-query adaptive privacy
  (`isMultiQueryCompPrivate_hintlessPIROfflineOnline`) under `DecisionLWE` and rank-1
  `DecisionModuleLWE` with zero circular-security assumptions (with word-level codecs and
  approximate `ProbComp.sampleModNat` samplers imported privately from
  `OfflineOnline.HintlessPIR.WordCodecs`).

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.hintlessParams`: per-`κ` `HintlessPIRParams` record for
  fixed `(r, c, B)` and parameter schedules `(n, w, m, Q)`.
* `Cslib.Crypto.Protocols.PIR.Computational.hintlessPIROfflineOnline`: scaled-parameter zero-hint
  HintlessPIR `OfflineOnlineCPIR (Fin r × Fin c) (Fin (2 ^ B))` protocol with centered LWE secret
  lift `s_int k = (s k).valMinAbs`.
* `Cslib.Crypto.Protocols.PIR.Computational.hintlessRLWEPolyNoise`,
  `hintlessRLWEErrorLaw`, `hintlessQueryWordLaw`, `hintlessSimOf`, `hintlessSimQueryWord`,
  `hintlessStepMLWEDist`, `hintlessStepLWEDist`: concrete and asymptotic two-hybrid reduction terms.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.hasSetupUploadBound_hintlessPIROfflineOnline`,
  `hasHintBound_hintlessPIROfflineOnline`, `hasUploadBound_hintlessPIROfflineOnline`,
  `hasDownloadBound_hintlessPIROfflineOnline`: exact unframed concrete wire bounds (`0` setup
  upload, `0` offline hint, `hintlessUploadBits` upload, `hintlessDownloadBits` download).
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_hintlessPIROfflineOnline`: unbounded-query
  zero-error correctness (`IsCorrect`, hence `IsCorrectFor Q` for every `Q`).
* `Cslib.Crypto.Protocols.PIR.Computational.hintlessPIROfflineOnline_ideal_advantage_le`,
  `hintlessPIROfflineOnline_multiQueryAdvantage_le`: concrete adaptive `Q`-query bounds on the
  shared CRS `A` with zero circular-security assumption.
* `Cslib.Crypto.Protocols.PIR.Computational.isMultiQueryCompPrivate_hintlessPIROfflineOnline`:
  asymptotic uniform strict-PPT `Q`-query adaptive privacy `IsMultiQueryCompPrivate` from
  `DecisionLWE` and rank-1 `DecisionModuleLWE`.

## Scope and modeling boundaries

* **Security model**: Models an honest-but-curious server observing `ServerView`
  `(A, [], [], (q_0, ..., q_{Q-1}))` on a single shared public matrix `A`, with zero
  circular-security assumption (covering direct-RLWE `hintlessQuery` without InspiRING
  key-switching keys).
* **Fixed parameters and deterministic strategies**: Database dimensions `(r, c, B)`, database `D`,
  and query count `Q` are fixed outside `κ`, and adaptive query selection uses deterministic
  `AdaptiveQueryStrategy` maps observing `(crs, setupUploadWire, hintWire, priorQueryWires)`
  without shared random coins with the server distinguisher.
* **Shared distribution**: Correctness (`isCorrect_hintlessPIROfflineOnline`) and adaptive
  multi-query privacy (`hintlessPIROfflineOnline_multiQueryAdvantage_le`,
  `isMultiQueryCompPrivate_hintlessPIROfflineOnline`) are proved on the exact same
  `hintlessPIROfflineOnline` execution trace.
* **Original formalization**: Fixed-width codecs, `OfflineOnlineCPIR` packaging, adaptive
  `Q`-query two-hybrid reduction, and uniform strict-PPT `sampleModNat` lifting are original
  formalizations (no internal theorem numbers from [LiMicciancioRaykovaSchultzWu2024] are claimed);
  growing database/query families and honest-party runtime certificates remain tracked under
  `#12909`.

## References

* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
-/
