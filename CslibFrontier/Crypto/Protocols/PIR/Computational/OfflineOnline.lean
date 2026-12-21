/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.Basic
public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.SimplePIR
public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.HintlessPIR

/-!
# Unified Offline-Online Single-Server Computational PIR

Public umbrella re-exporting the unified offline-online single-server cPIR interface and its
Layer 1 lattice instantiations, tracked under `#12909`:

* `CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.Core`:
  `OfflineOnlineCPIR` record with explicit `(sampleCRS, clientSetup, serverPreprocess, clientInit)`
  anti-smuggling wire separation, shared-distribution execution (`runAdaptiveTrace`, `runQueries`,
  `multiQueryServerView`), multi-query correctness (`IsCorrectFor`, `IsCorrectForOn`,
  `IsStatCorrectFor`, `IsCorrect`) with a generic per-round union bound for statistical
  correctness (`closeTo_runQueries_of_stepFailure_le`), uncheatable concrete wire bounds
  (`HasSetupUploadBound`, `HasHintBound`, `HasUploadBound`, `HasDownloadBound`,
  `totalComm_le_of_bounds`,
  `clientInit_db_indep_of_hintBound_zero`), multi-query adaptive privacy (`multiQueryAdvantage`,
  `IsMultiQueryCompPrivate`), and generic stateless `Q`-query adaptive hybrid lifting
  (`multiQueryAdvantage_ideal_le_sum`, `stateless_multiQueryAdvantage_le`).
* `CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.Basic`:
  stateless word-level adaptive suffix-list simulation helpers and the zero-setup, zero-hint
  `SingleServerCPIR.toOfflineOnline` bridge (correctness equivalence, wire bounds, concrete
  `Q`-term chosen-index advantage bound, and asymptotic `IsMultiQueryCompPrivate` lifting).
* `CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.SimplePIR`:
  true offline-hint SimplePIR (`simplePIROfflineOnline`) with `0` setup upload, `r * n κ * w κ`
  offline DB hint, `c * w κ` online upload, `r * w κ` online download, unbounded-query exact
  correctness under a worst-case noise margin, `Q`-query sampled-noise statistical correctness with
  no noise-margin hypothesis (`isStatCorrectFor_simplePIROfflineOnline`), concrete shared-CRS
  `Q`-query adaptive LWE privacy bound, and asymptotic uniform strict-PPT
  `IsMultiQueryCompPrivate` under `DecisionLWE`.
* `CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.HintlessPIR`:
  zero-hint HintlessPIR (`hintlessPIROfflineOnline`) with `0` setup upload, `0` offline DB hint
  (server-cached `simplePIRHint D A`), exact fixed-width wire codecs (`hintlessUploadBits`
  upload, `hintlessDownloadBits` download), unbounded-query exact correctness, concrete `2 * Q`-term
  `ModuleLWE.advantage + LWE.advantage` adaptive privacy bound, and asymptotic uniform strict-PPT
  `IsMultiQueryCompPrivate` under `DecisionLWE` and rank-1 `DecisionModuleLWE` with zero
  circular security.

## Scope and modeling boundaries

All definitions and theorems model an honest-but-curious (semi-honest) single server observing the
database-independent CRS, client offline setup upload `setupUploadWire`, offline database hint
`hintWire`, and online query wires. Database hints flow strictly through `hintWire : List Bool`,
distinct from both the public CRS and client setup upload. Correctness and privacy share the exact
same execution trace distribution. Sampled-noise statistical correctness is proved for SimplePIR;
for HintlessPIR (inner RLWE hint-decryption noise) it remains tracked under `#12909`, as do
growing-family asymptotic interfaces and honest-party machine runtime certificates.
-/
