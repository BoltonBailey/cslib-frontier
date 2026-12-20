/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.ToPRG
import CslibFrontier.Crypto.Computational.OneWayToPRG
import CslibFrontier.Crypto.Computational.GGM.Security
import CslibFrontier.Crypto.Computational.PRGToOneWay

/-!
# Equivalence between one-way functions and pseudorandom functions

Combine the general OWF-to-PRG theorem with the GGM construction in the forward direction
(`OneWay.exists_pseudorandomFunction`), and compose the length-doubling two-block PRF-to-PRG
construction (`prfTwoBlockPRG`, `PseudorandomFunction.pseudorandomGenerator_prfTwoBlockPRG`) with
`PseudorandomGenerator.oneWay` in the reverse direction
(`PseudorandomFunction.oneWay_prfTwoBlockPRG`, `PseudorandomFunction.exists_oneWay`). In the
forward direction, the conclusion includes an efficient deterministic evaluator and security
against uniform adaptive oracle PPT adversaries, with existence of the one-way function as the sole
cryptographic assumption.

## Main results

* `Cslib.Crypto.OneWay.exists_pseudorandomFunction`: every uniform OWF implies an adaptive PRF.
* `Cslib.Crypto.PseudorandomFunction.oneWay_prfTwoBlockPRG`: `prfTwoBlockPRG family` is a uniform
  `OneWay` function whenever `family` is a `PseudorandomFunction`.
* `Cslib.Crypto.PseudorandomFunction.exists_oneWay`: every uniform `PseudorandomFunction` implies
  a uniform `OneWay` function.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §4.4.4 (Theorem 4.8, p. 138).
* [T. Holenstein, *Pseudorandom Generators from One-Way Functions*][Holenstein2006], Sections 4–5.
* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986],
  Sections 3.2–3.3.

Adapted from Crypto/Computational/OneWayToPRF.lean
on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using typed machine certificates and the
nonnegative game API.
-/

public section

namespace Cslib.Crypto

open Probability

/-- Every uniform one-way function implies a uniform pseudorandom function secure against
adaptive, strict polynomial-time oracle adversaries. -/
theorem OneWay.exists_pseudorandomFunction {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ family : List Bool → List Bool → List Bool, PseudorandomFunction family := by
  obtain ⟨generator, hgenerator⟩ := hf.exists_pseudorandomGenerator
  exact hgenerator.exists_pseudorandomFunction

/-- Because `prfTwoBlockPRG family` is length-doubling (`2 * n ≤ max 1 (2 * n)` for every `n`),
it is directly a uniform `OneWay` function whenever `family` is a `PseudorandomFunction`. -/
theorem PseudorandomFunction.oneWay_prfTwoBlockPRG
    {family : List Bool → List Bool → List Bool} (hfamily : PseudorandomFunction family) :
    OneWay (prfTwoBlockPRG family) :=
  hfamily.pseudorandomGenerator_prfTwoBlockPRG.oneWay fun n => le_max_right 1 (2 * n)

/-- Every uniform `PseudorandomFunction` implies the existence of a uniform `OneWay` function. -/
theorem PseudorandomFunction.exists_oneWay
    {family : List Bool → List Bool → List Bool} (hfamily : PseudorandomFunction family) :
    ∃ f : List Bool → List Bool, OneWay f :=
  ⟨prfTwoBlockPRG family, hfamily.oneWay_prfTwoBlockPRG⟩

end Cslib.Crypto
