/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic.Gates
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic.Addition
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic.Multiplication
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic.Modular

/-!
# Iterated integer addition, multiplication, and modular arithmetic in fixed-depth `TC⁰`

Umbrella re-export of the four fixed-depth unweighted threshold-circuit (`Threshold.signature`)
iterated-arithmetic modules:

* `IteratedArithmetic.Gates`: constant gates, elementary Boolean combinators, simultaneous
  depth/size/wire budgets (`HasBudget`), multi-word packing, and weighted symmetric circuits.
* `IteratedArithmetic.Addition`: depth-`≤ 14` iterated integer addition (`iteratedAddCircuit`,
  `exists_iteratedAdd_circuit`) [ChandraStockmeyerVishkin1984; Vollmer1999].
* `IteratedArithmetic.Multiplication`: depth-`≤ 48` nonuniform CRT iterated integer multiplication
  (`iteratedMulCircuit`, `exists_iteratedMul_circuit`) and `TC0Wires`/`TC0` membership of
  `iteratedMulLanguage` [BeameCookHoover1986; ReifTate1992].
* `IteratedArithmetic.Modular`: depth-`≤ 48` fixed-modulus Barrett reduction (`modConstCircuit`,
  `exists_modConst_circuit`) and depth-`≤ 97` fixed-modulus subset products
  (`modSubsetProdCircuit`, `exists_modSubsetProd_circuit`) [BeameCookHoover1986; ReifTate1992;
  NaorReingold2004].

## References

* [A. K. Chandra, L. Stockmeyer, U. Vishkin, *Constant Depth Reducibility*]
  [ChandraStockmeyerVishkin1984]
* [P. W. Beame, S. A. Cook, H. J. Hoover, *Log depth circuits for division and related problems*]
  [BeameCookHoover1986]
* [J. H. Reif, S. R. Tate, *On threshold circuits and polynomial computation*][ReifTate1992]
* [H. Vollmer, *Introduction to Circuit Complexity*, Chapter 4][Vollmer1999]
* [M. Naor, O. Reingold, *Number-theoretic constructions of efficient pseudo-random functions*]
  [NaorReingold2004]
-/
