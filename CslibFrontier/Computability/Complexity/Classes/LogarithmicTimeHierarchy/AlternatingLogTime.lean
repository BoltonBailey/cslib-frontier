/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime.Defs
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime.Combinators
import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime.MachineToFO
import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime.FOToMachine

/-!
# Random-access alternating logarithmic time (`BoundedAltLogTime = LH`)

This module formalizes random-access alternating Turing machines with bounded alternations and
logarithmic time (`Cslib.Complexity.RandomAccessAltMachine`, `Cslib.Complexity.BoundedAltLogTime`),
matching [BarringtonImmermanStraubing1990] and [Immerman1999, Theorem 5.30], and
proves the complete Barrington–Immerman–Straubing machine characterization of the logarithmic-time
hierarchy `BoundedAltLogTime enc = LH enc` (`Cslib.Complexity.BoundedAltLogTime_eq_LH`).

## Module architecture

* `AlternatingLogTime.Defs`: random-access alternating Turing machine model, configuration and run
  semantics, `BoundedAltLogTime`, little-endian `tapeBits`, and LSB-first `foldCmp`.
* `AlternatingLogTime.Combinators`: `DetRun`, `DetExRun`, `GuessRun`, and the shared `O(log n)`
  input-length discovery prefix `FindMaxSt` / `findMax_prefix`.
* `AlternatingLogTime.LogTimeFO`: internal `FO(≤, BIT)` packed-stream, prefix-counting, tape-replay,
  and finite-threshold helpers.
* `AlternatingLogTime.MachineToFO`: `BoundedAltLogTime_subset_LH` via `alt + 1` single-mode
  alternating phase simulation in `FO(≤, BIT)`.
* `AlternatingLogTime.FOToMachine`: `LH_subset_BoundedAltLogTime` via compositional `NNF`
  compilation with amortized `O(L)` binary decrement for `BIT`.

## Main results

* `Cslib.Complexity.BoundedAltLogTime_eq_LH`: `BoundedAltLogTime enc = LH enc` for every binary
  encoding `enc : α ↪ List Bool` (in particular `BoundedAltLogTime encBits = LH encBits`), the
  binary-word (`wordLanguage Bool`) case of [Immerman1999, Theorem 5.30].

## References

* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990].
* [N. Immerman, *Descriptive Complexity*][Immerman1999], Theorem 5.30 (Section 5.5, p. 112).
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999].
-/

public section

namespace Cslib.Complexity

/-- **Barrington–Immerman–Straubing (1990) Machine Characterization of `LH`**
[BarringtonImmermanStraubing1990], [Immerman1999, Theorem 5.30]:
for every binary encoding `enc : α ↪ List Bool`, constant-alternation logarithmic random-access
time (`BoundedAltLogTime enc`) equals ordered first-order logic with `BIT` (`LH enc`).

Scope: formalizes the binary-word (`wordLanguage Bool`) case matching `Cslib.Complexity.LH` and
[BarringtonImmermanStraubing1990]; [Immerman1999, Theorem 5.30] is stated more generally over
arbitrary finite relational vocabularies `τ` via `bin(A)`. -/
theorem BoundedAltLogTime_eq_LH {α : Type} (enc : α ↪ List Bool) :
    BoundedAltLogTime enc = LH enc :=
  Set.Subset.antisymm (BoundedAltLogTime_subset_LH enc) (LH_subset_BoundedAltLogTime enc)

end Cslib.Complexity
