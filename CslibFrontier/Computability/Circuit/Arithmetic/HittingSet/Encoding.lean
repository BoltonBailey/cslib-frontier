/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Defs

/-!
# Shared encodings and point decoders for hitting-set generators

Common binary encodings and evaluation-point decoders shared across multiple hitting-set
generators, including the unknown-order ROABP generator
(`CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/ROABPGenerator.lean`), the
Klivans–Spielman sparse generator
(`CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/SparseGenerator.lean`), and the
truncated logarithmic generator
(`CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/LogHittingSetGenerator.lean`).

## Main definitions

* `Cslib.Circuits.Arithmetic.encNatPointList`: framed binary encoding of a list of
  natural-number evaluation points (`encList (encList encNat)`).
* `Cslib.Circuits.Arithmetic.encRatPointList`: framed binary encoding of a list of
  rational evaluation points (`encList (encList encRat)`).
* `Cslib.Circuits.Arithmetic.pointToVec`: casts a generated `List ℕ` point to `Fin n → F` over
  any semiring `F` (zero-padding out-of-range coordinates).
* `Cslib.Circuits.Arithmetic.ratPointToVec`: casts a generated `List ℚ` point to `Fin n → F` over
  any type with `[RatCast F]` (zero-padding out-of-range coordinates).
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM

/-- Binary encoding of a list of `ℕ`-valued evaluation points as a framed list (`encList`) of
framed binary-encoded (`encNat`) coordinate lists. -/
abbrev encNatPointList : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-- Binary encoding of a list of `ℚ`-valued evaluation points as a framed list (`encList`) of
framed binary-encoded (`encRat`) coordinate lists. -/
abbrev encRatPointList : List (List ℚ) ↪ List Bool :=
  encList (encList encRat)

/-- Cast a generated `List ℕ` point to a vector `Fin n → F` over any semiring `F` (zero-padding
out-of-range coordinates). -/
@[expose]
def pointToVec (F : Type*) [Semiring F] (n : ℕ) (pt : List ℕ) : Fin n → F :=
  fun i => (pt.getD i.val 0 : F)

/-- Cast a generated `List ℚ` point to a vector `Fin n → F` over any type with `[RatCast F]`
(zero-padding out-of-range coordinates). -/
@[expose]
def ratPointToVec (F : Type*) [RatCast F] (n : ℕ) (pt : List ℚ) : Fin n → F :=
  fun i => (pt.getD i.val 0 : F)

end Cslib.Circuits.Arithmetic
