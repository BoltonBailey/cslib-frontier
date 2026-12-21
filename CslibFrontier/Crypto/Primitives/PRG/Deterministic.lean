/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.SmallBias.DeterministicPRG

/-!
# Deterministic tests of generators

Facade re-exporting the Layer-0 deterministic PRG test lemmas from
`CslibFrontier.Probability.SmallBias.DeterministicPRG`.

## Main results

* `Cslib.Crypto.PRG.Generator.toReal_realExperiment_pure`,
  `Cslib.Crypto.PRG.Generator.toReal_idealExperiment_pure`: the experiments of a deterministic
  test are densities.
* `Cslib.Crypto.PRG.Generator.toReal_realExperiment_sub_toReal_idealExperiment_not`: a test that
  accepts no output of the generator gives its negation the advantage of its density.
* `Cslib.Crypto.PRG.Generator.advantage_pure_eq`: the advantage of a deterministic test on bit
  strings as a difference of counts.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 3.1
-/
