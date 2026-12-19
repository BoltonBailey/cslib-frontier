/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.PolyCompile.FrontEnd
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.PolyCompile.Streaming

/-!
# Native `MultiTapeTM` polynomial-time and streaming complexity certificates for Tal `#FormulaSAT`

Barrel module re-exporting the front-end polynomial-time certificates
(`PolyCompile.FrontEnd`) and streaming stage bounds (`PolyCompile.Streaming`) in
`Cslib.Circuits.Boolean.TalSubcubicSharpSAT`.

## Main results

* `pt_encDeMorgan_toks`, `pt_formulaTokensToNnf`, `pt_simplifyNnfToks`,
  `pt_talGuardBool`, `pt_buildMinNnfTable_talK`, `pt_leafCountToks`, `pt_talM`: native
  polynomial-time certificates for the front-end token and canonicalizer stages.
* `computableInO_bruteForceWeighted`, `computableInO_shrinkRound`,
  `computableInO_talFinalStage`: native `MultiTapeTM` streaming `ComputableInOWithOutput` bounds
  for the shrinking rounds and final stage.
-/
