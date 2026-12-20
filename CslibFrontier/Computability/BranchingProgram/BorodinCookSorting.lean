/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting.MultiOutput
public import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting.Counting
public import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting.LowerBound

/-!
# Strictly ordered write-only sorting time–space bounds on branching programs and `MultiTapeTM`

Barrel re-exporting the three submodules implementing multi-output `R`-way deterministic branching
programs and library-original unconditional quadratic time–space lower bounds `T · S = Ω(n²)` for
**strictly ordered write-only sorting** of `n` integers in `Fin R` (`4 * n ≤ R`, including the
canonical `R = n ^ 2` range) on both multi-output `R`-way branching programs and canonical
multi-tape Turing machines (`Turing.MultiTapeTM`), adapted from the phase-slicing method of
[BorodinCook1982] (*SIAM J. Comput.* 11(2):287–297).

This development **does not formalize** Borodin and Cook's Main Theorem (§2, p. 289), Theorem (§4,
p. 295), or sequential-machine extension (§5, pp. 295–296) for `R`-way branching programs emitting
`(index, rank)` pairs in **arbitrary order** (`T · S = Ω(n² / log n)`, subsequently tightened to
`Ω(n²)` in the arbitrary-order model by Beame, 1991). The `R`-way branching-program theorems here
require **strictly ordered write-only output** (`P.eval x = sortedList x`, or `encodeSortedList b x`
in the bit-stream variant): this narrower output convention directly yields `T · S = Ω(n²)` without
a `log n` factor because each contiguous phase output slice determines `k` consecutive sorted
elements from a single starting offset. On canonical `Turing.MultiTapeTM`, the one-way write-only
output tape inherently enforces sequential ordered emission.

## Submodules

* `BorodinCookSorting.MultiOutput`: multi-output `R`-way deterministic branching programs
  (`MultiOutputBranchingProgram`, `eval`, `evalTime`, `RunsInTime`, `ofBranchingProgram`,
  `iterState`, `emitFromState`, and ranked graph compilation `Graph.exists_program_runsInTime`).
* `BorodinCookSorting.Counting`: sorting specification and `b`-bit binary word encoding
  (`sortedList`, `encodeWordVec`, `encodeSortedList`, `length_encodeWordVec`,
  `getElem_encodeWordVec`), block-offset hard distribution (`blockOffsetInput`,
  `sortedList_blockOffsetInput`), and the Borodin–Cook decision-tree counting lemma
  (`card_blockOffset_solved_le`).
* `BorodinCookSorting.LowerBound`: unconditional strictly ordered write-only `R`-way, bit-stream,
  and native `Turing.MultiTapeTM` sorting time–space lower bounds
  (`orderedSorting_timeSpace_lower_bound`, `orderedSorting_sq_range_timeSpace_lower_bound`,
  `bitStream_orderedSorting_timeSpace_lower_bound`,
  `Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime`,
  `Turing.MultiTapeTM.orderedSorting_timeSpace_lower_bound`,
  `Turing.MultiTapeTM.clog_boundedStorage_config_card_le`,
  `Turing.MultiTapeTM.orderedSorting_linearSpace_lower_bound`).

## Main definitions

* `Cslib.BranchingPrograms.MultiOutputBranchingProgram.Step`,
  `Cslib.BranchingPrograms.MultiOutputBranchingProgram.Nodes`,
  `Cslib.BranchingPrograms.MultiOutputBranchingProgram`,
  `Cslib.BranchingPrograms.MultiOutputBranchingProgram.Graph`.
* `Cslib.BranchingPrograms.sortedList`, `Cslib.BranchingPrograms.encodeWordVec`,
  `Cslib.BranchingPrograms.encodeSortedList`, `Cslib.BranchingPrograms.blockOffsetInput`.

## Main results

* `Cslib.BranchingPrograms.MultiOutputBranchingProgram.Graph.exists_program_runsInTime`
* `Cslib.BranchingPrograms.card_blockOffset_solved_le`
* `Cslib.BranchingPrograms.orderedSorting_timeSpace_lower_bound`,
  `Cslib.BranchingPrograms.orderedSorting_sq_range_timeSpace_lower_bound`,
  `Cslib.BranchingPrograms.bitStream_orderedSorting_timeSpace_lower_bound`
* `Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime`,
  `Turing.MultiTapeTM.orderedSorting_timeSpace_lower_bound`,
  `Turing.MultiTapeTM.orderedSorting_linearSpace_lower_bound`

## References

* [A. Borodin, S. A. Cook, *A Time-Space Tradeoff for Sorting on a General Sequential Model of
  Computation*, *SIAM J. Comput.* 11(2):287–297][BorodinCook1982]
-/
