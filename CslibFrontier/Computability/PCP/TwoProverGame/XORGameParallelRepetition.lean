/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.XORGameParallelRepetition.Defs
public import CslibFrontier.Computability.PCP.TwoProverGame.XORGameParallelRepetition.BilinearSDP
public import CslibFrontier.Computability.PCP.TwoProverGame.XORGameParallelRepetition.ParallelRepetition
public import CslibFrontier.Computability.PCP.TwoProverGame.XORGameParallelRepetition.CHSH

/-!
# Perfect parallel repetition for entangled XOR games (CSUU)

Re-exports the four focused submodules formalizing Theorems 1 and 2 of
[Cleve, Slofstra, Unger, Upadhyay][CleveSlofstraUngerUpadhyay2008] and the `CHSH` classical vs.
entangled parallel repetition separation:

* `XORGameParallelRepetition.Defs`: strict XOR games, entangled XOR bias, and XOR compositions.
* `XORGameParallelRepetition.BilinearSDP`: bipartite correlation SDP, strong duality, and Kronecker
  multiplicativity.
* `XORGameParallelRepetition.ParallelRepetition`: CSUU Theorem 1 (`xorBias_xorProd`,
  `xorBias_xorPow`), operational POVM pushforwards (`quantumValue_xorParityPow`), and CSUU Theorem 2
  (`quantumValue_pow_of_isStrictXORGame`).
* `XORGameParallelRepetition.CHSH`: classical values `3 / 4` (`CHSH ⊕ CHSH`) and `5 / 8` (`CHSH²`).

## Main results

* `Cslib.PCP.TwoProverGame.bilinearOpt_kronecker`: exact Kronecker multiplicativity of the XOR SDP.
* `Cslib.PCP.TwoProverGame.xorBias_xorProd`, `Cslib.PCP.TwoProverGame.xorBias_xorPow`,
  `Cslib.PCP.TwoProverGame.quantumValue_xorPow`: CSUU Theorem 1.
* `Cslib.PCP.TwoProverGame.quantumValue_xorParityPow`: multi-bit answer parity equivalence.
* `Cslib.PCP.TwoProverGame.quantumValue_pow_of_isStrictXORGame`: CSUU Theorem 2.

## References

* [R. Cleve, P. Høyer, B. Toner, J. Watrous, *Consequences and limits of nonlocal
  strategies*][CleveHoyerTonerWatrous2004]
* [R. Cleve, W. Slofstra, F. Unger, S. Upadhyay, *Perfect parallel repetition theorem for quantum
  XOR proof systems*][CleveSlofstraUngerUpadhyay2008]
-/
