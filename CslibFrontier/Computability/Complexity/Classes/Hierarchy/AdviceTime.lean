/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime.Defs
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime.Diagonal
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime.Hierarchy

/-!
# Native `i.o.` time hierarchy theorem with `n + α(n)` advice via local `Missing-String`

Umbrella module re-exporting the deterministic time hierarchy theorem with `n + α(n)` bits of
advice from [Vyas and Williams][VyasWilliams2023] (ITCS 2023, LIPIcs vol. 251, pp. 99:1–99:26) on
canonical `Turing.MultiTapeTM`, `DTIME`, and slice-inhabited `InfinitelyOften` models:

* `AdviceTime.Defs`: input-first advice encoding `Cslib.Complexity.encWithAdvice`, exact-length
  advice class `Cslib.Complexity.DTIMEWithAdvice`, advice-ignoring and zero-advice inclusions, and
  candidate-evaluation primitives `AdviceTime.decodePaddedDesc`, `AdviceTime.universalAccepts`, and
  `AdviceTime.candEval`.
* `AdviceTime.Round`: internal dyadic greedy minority-bit round machine, single-candidate universal
  simulation, and geometric-sum native `MultiTapeTM` block-run complexity.
* `AdviceTime.Diagonal`: dyadic-block local `Missing-String` diagonal
  `Cslib.Complexity.adviceTimeDiagonal`, its equational interface, and its native `MultiTapeTM`
  complexity upper bound.
* `AdviceTime.Hierarchy`: infinitely-often diagonalization and the `i.o.` time hierarchy theorem
  with `n + α(n)` advice.

## Scope note

This development formalizes the **unrelativized (`A = ∅`)** case of [Vyas and
Williams][VyasWilliams2023], Theorem 1 on native `Turing.MultiTapeTM` (without an oracle tape).
Input-first `encWithAdvice` matches a separate advice-tape model in the standard regime `n ≤ t n`.
The native `MultiTapeTM` universal interpreter charges an explicit absolute polynomial factor
`(β n + 1) ^ k` in description length and `(α n + β n + 2) ^ k` in per-candidate bit-width.

## Main definitions

* `Cslib.Complexity.encWithAdvice`: input encoding pairing `x` with `advice x.length`.
* `Cslib.Complexity.DTIMEWithAdvice`: deterministic time `t(n)` with `length(n)` bits of advice.
* `Cslib.Complexity.adviceTimeDiagonal`: dyadic-block local `Missing-String` diagonal function.

## Main results

* `Cslib.Complexity.DTIME_subset_DTIMEWithAdvice`,
  `Cslib.Complexity.DTIMEWithAdvice_zero_eq_DTIME`: basic `DTIMEWithAdvice` properties.
* `Cslib.Complexity.exists_adviceTimeDiagonal_mem_DTIME`: native `MultiTapeTM` upper bound.
* `Cslib.Complexity.adviceTimeDiagonal_notMem_infinitelyOften_DTIMEWithAdvice`: `i.o.` separation.
* `Cslib.Complexity.exists_DTIME_not_subset_infinitelyOften_DTIMEWithAdvice`: general `i.o.`
  time hierarchy theorem with `n + α(n)` advice ([Vyas and Williams][VyasWilliams2023]).

## References

* [N. Vyas, R. R. Williams, *On Oracles and Algorithmic Methods for Proving Lower Bounds*,
  ITCS 2023, LIPIcs vol. 251, pp. 99:1–99:26][VyasWilliams2023]
-/
