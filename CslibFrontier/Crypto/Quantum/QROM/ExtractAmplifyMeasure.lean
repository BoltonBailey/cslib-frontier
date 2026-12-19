/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.Core
public import CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.RewoundO2H
public import CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.AmplifiedO2H

/-!
# Algebraic Rewound and Amplitude-Amplified O2H Bounds (Extract-Amplify-Measure)

Umbrella module re-exporting original algebraic rewound and amplitude-amplified One-Way to Hiding
(O2H) inequalities over `Cslib.Crypto.QROM.QuantumOracleAlg` and `Cslib.Crypto.QROM.GamePlaying`,
motivated by the abstract of Ge, Yang, and Yu ([GeYangYu2026], IACR ePrint 2026/2370; metadata
and abstract verified from `https://eprint.iacr.org/2026/2370`, raw PDF not inspected locally due
to anti-bot gating; no named theorem statements of `[GeYangYu2026]` are attributed here):

* `CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.Core`: finite-dimensional unitary
  rewinding (`isometryEquiv`, `runFromEquiv`, `rewindAfter`), exact subset telescoping
  (`runAt_sub_runPunctured_eq_sum`, `runAt_sub_runAt_eq_sum`), rewound extraction weights
  (`mrmTotalExtractProb`), coherent extractor states (`o2hCoherentState`, `mrmCoherentState`), and
  abstract `R`-round amplified probabilities (`amplifiedExtractProb`, `amplifiedMRMProb`) built
  over `CslibFrontier.Foundations.Quantum.AmplitudeAmplification`.
* `CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.RewoundO2H`: unamplified two-oracle
  rewound `O(q · ε)` MRM-O2H (`rewound_mrm_o2h_*`, `advantage_rewound_mrm_o2h`) and punctured
  rewound `O(√q · ε)` O2H (`rewound_punctured_o2h_*`, `advantage_rewound_punctured_o2h`).
* `CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.AmplifiedO2H`: abstract
  amplitude-amplified constant-factor `O(ε)` O2H bounds (`amplified_punctured_o2h_*`,
  `amplified_symmetric_o2h_*`, `advantage_amplified_punctured_o2h`,
  `advantage_amplified_symmetric_o2h`) with explicit `R`-round coherent reflection budgets
  (`ampO2HRounds`).

**Model scope:** All bounds in this directory involve both `G`-side and `H`-side extractors on the
right-hand side. The amplified bounds in `AmplifiedO2H` express extraction via abstract
Hilbert-space reflections (`ampIterate` = `stateReflection ∘ goodReflection (· ∈ S)`) using a
coherent `S`-membership reflection `O_S` (corresponding to `O(R · q)` calls to `G`/`H` and `O(R)`
coherent calls to `O_S`, without a `QuantumOracleAlg` compilation or query-bounded reduction
interface yet).
-/
