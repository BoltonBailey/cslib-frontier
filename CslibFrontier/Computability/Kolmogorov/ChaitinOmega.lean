/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Kolmogorov.ChaitinOmega.BitIncompleteness
public import CslibFrontier.Computability.Kolmogorov.ChaitinOmega.HaltingProbability
public import CslibFrontier.Computability.Kolmogorov.ChaitinOmega.Randomness

/-!
# Chaitin's halting probability `Ω`, Martin-Löf randomness, and bit incompleteness

Public barrel re-exporting the formalization of Chaitin's halting probability `Ω`, Martin-Löf
randomness, and Chaitin's bit-incompleteness theorem [Chaitin1974], [LiVitanyi2019],
[ShenUspenskyVereshchagin2017]:

* `CslibFrontier.Computability.Kolmogorov.ChaitinOmega.HaltingProbability`: binary expansion
  (`realBit`, `realPrefix`), `chaitinOmega`, left-c.e. enumeration and dyadic approximation
  (`universalPrefixTable`, `universalPrefixApprox`, `tendsto_universalPrefixApprox`), halting
  reduction, irrationality, uncomputability, halting connection, and incompressibility of initial
  segments (`exists_le_complexity_realPrefix_chaitinOmega`).
* `CslibFrontier.Computability.Kolmogorov.ChaitinOmega.Randomness`: `prefixCylinderList`,
  `MartinLofTest`, `IsMartinLofRandom`, unrandomness of computable sequences, online
  disjointification proving incompressibility implies Martin-Löf randomness
  (`isMartinLofRandom_of_le_complexity`), and Martin-Löf randomness of `Ω`
  (`isMartinLofRandom_chaitinOmega`).
* `CslibFrontier.Computability.Kolmogorov.ChaitinOmega.BitIncompleteness`: Chaitin's
  bit-incompleteness theorem (`finite_of_rePred_of_sound_realBit_chaitinOmega`).

## References

* [G. J. Chaitin, *Information-Theoretic Limitations of Formal Systems*][Chaitin1974]
* [M. Li, P. Vitányi, *An Introduction to Kolmogorov Complexity and Its
  Applications*][LiVitanyi2019]
* [A. Shen, V. A. Uspensky, N. Vereshchagin, *Kolmogorov Complexity and Algorithmic
  Randomness*][ShenUspenskyVereshchagin2017]
-/
