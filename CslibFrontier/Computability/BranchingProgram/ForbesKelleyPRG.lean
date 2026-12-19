/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG.WidthTwo
public import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG.MultiRound
public import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG.Generator

/-!
# Forbes–Kelley (2018): Order-Invariant PRGs for Read-Once Branching Programs

Formalizes the distribution-level and algebraic pseudorandomness results of Michael A. Forbes and
Zander Kelley [ForbesKelley2018] for read-once branching programs (ROBPs) in arbitrary coordinate
order:

1. **Order-invariant level-`k` Fourier bound for width-2 ROBPs (`L_{1,k} ≤ 1`)**: for every
   length-`L` read-once branching program `P` of width at most `2` and every coordinate
   permutation `π : Equiv.Perm (Fin L)`, the `0/1` indicator `x ↦ bitVal ℝ (P.evalPerm π x)`
   has level-`k` Fourier `ℓ₁` weight `fourierLevelL1 ≤ 1` for every `k ≥ 1` (folklore; cf.
   [ForbesKelley2018], proved unconditionally for all `L` and `k ≥ 1` via a 1D forward affine
   recurrence). Consequently any `δ`-biased distribution fools every width-2 ROBP in any order
   within `L * δ` (`isSmallBias_fools_widthTwo_evalPerm`), giving seed length `O(log(L / ε))`
   via `Powering`.
2. **Order-invariant Forbes–Kelley construction for arbitrary width `w`**: `O(log L)` nested
   rounds of pseudorandom restrictions `(T_r ∧ ·) ⊕ X_r` using `k`-wise independent coordinate
   masks `T_r` and `δ`-biased shifts `X_r` fool every width-`w` ROBP in arbitrary order
   (`fkDist_fools_evalPerm`). Instantiating `T_r` and the base with `polynomialHash`
   (`polyKWiseGen`) and `X_r` with `Powering.powering` yields the concrete algebraic generator
   `fkGen` of seed length `fkSeedLen L w invEps = O(log(L + w + 1/ε) · log² L)`
   (`fkGen_fools_evalPerm`, `fkSeedLen_le`).

**Scope note on explicitness:** matching `CslibFrontier.Probability.SmallBias.Powering`, `fkGen`
is an algebraic generator parametrized by additive finite-field bit encodings `bitsK` and `bitsX`;
uniform machine-level polynomial-time computability requires explicit finite-field arithmetic and
is not certified here. The bare existential corollaries (`exists_widthTwoPRG_fools_evalPerm`,
`exists_forbesKelleyPRG`, `exists_forbesKelleyPRG_logBound`) merely witness field existence at
those degrees; taken as bare existentials alone, `exists_forbesKelleyPRG_logBound`'s seed
`O(log(Lw/ε) · log² L)` is larger than the folklore non-explicit counting bound `O(log(Lw/ε))`.

The implementation is organized into focused submodules re-exported here:

* `CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG.WidthTwo`: level-`k` Fourier
  `ℓ₁` properties and the unconditional width-`≤ 2` order-invariant fooling theorems.
* `CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG.MultiRound`: multi-round
  restriction composition (`fkStep`, `fkCompose`, `fkDist`, `fkGenOf`), `polyKWiseGen`, and the
  distribution-level theorem `fkDist_fools_evalPerm`.
* `CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG.Generator`: concrete parameter
  schedule, polylogarithmic seed-length bound (`fkSeedLen_le`), `fkGen`, `fkGen_fools_evalPerm`,
  and existential corollaries.

## Main definitions

* `Cslib.BranchingPrograms.fkStep`, `Cslib.BranchingPrograms.fkCompose`,
  `Cslib.BranchingPrograms.fkDist`: single-round restriction, iterated bit-string composition, and
  multi-round Forbes–Kelley distribution.
* `Cslib.BranchingPrograms.polyKWiseGen`, `Cslib.BranchingPrograms.fkGenOf`,
  `Cslib.BranchingPrograms.fkGen`, `Cslib.BranchingPrograms.fkSeedLen`: concrete algebraic
  `polynomialHash` + `Powering.powering` Forbes–Kelley generator and its seed-length formula.

## Main results

* `Cslib.BitString.fools_of_isSmallBias_of_fourierLevelL1`: small-bias fooling from level-`k`
  Fourier `ℓ₁` weight bounds.
* `Cslib.BranchingPrograms.fourierLevelL1_evalPerm_bitVal_le_one`: every width-`≤ 2` ROBP under
  any coordinate permutation has level-`k` Fourier `ℓ₁` mass at most `1` for all `k ≥ 1`.
* `Cslib.BranchingPrograms.isSmallBias_fools_widthTwo_evalPerm`: any `δ`-biased distribution
  `(L * δ)`-fools all width-`≤ 2` ROBPs in arbitrary coordinate order.
* `Cslib.BranchingPrograms.fkDist_fools_evalPerm`: distribution-level order-invariant
  Forbes–Kelley theorem for arbitrary `k`-wise independent masks/base and `δ`-biased shifts.
* `Cslib.BranchingPrograms.fkGen_fools_evalPerm` and `Cslib.BranchingPrograms.fkSeedLen_le`:
  order-invariant fooling for the concrete algebraic generator `fkGen` with seed length
  `O(log(L + w + 1 / ε) · log² L)`.
* `Cslib.BranchingPrograms.exists_widthTwoPRG_fools_evalPerm`,
  `Cslib.BranchingPrograms.exists_forbesKelleyPRG`, and
  `Cslib.BranchingPrograms.exists_forbesKelleyPRG_logBound`: non-explicit existential corollaries
  witnessing field existence (uniform machine-level polynomial-time computability is not certified
  here).

## References

* [M. A. Forbes and Z. Kelley, *Pseudorandom Generators for Read-Once Branching Programs, in Any
  Order*, FOCS 2018, pp. 946–955][ForbesKelley2018]
-/
