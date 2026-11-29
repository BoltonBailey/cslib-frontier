/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Verifiers with witnesses of an exact computable length

A verifier (`Cslib.Complexity.EasyWitness.ExactLengthVerifier`) is a function `verify` of an
instance `x` and a witness of length exactly `witnessLen x`, where the length is computable in
polynomial time in binary and `verify` is computable within time `time` and space `space`. Its
language is the set of instances with an accepted witness. Guessing the witness and running
`verify` puts the language in `NTIME t` for every `t` that pays for reading the instance,
computing the witness length in unary, writing the witness and verifying it
(`Cslib.Complexity.EasyWitness.ExactLengthVerifier.exists_language_mem_NTIME`). The verifiers
of `NE` (`Cslib.Complexity.EasyWitness.NEVerifier`) and of `NQuasiP`
(`Cslib.Complexity.EasyWitness.QuasiPolyVerifier`) add the length and time bounds of their
classes to this structure.

## Main definitions

* `Cslib.Complexity.EasyWitness.ExactLengthVerifier`: a verifier with exact witness lengths.
* `Cslib.Complexity.EasyWitness.ExactLengthVerifier.language`: its language.

## Main results

* `Cslib.Complexity.EasyWitness.ExactLengthVerifier.exists_language_mem_NTIME`: for some degree
  `d`, the language is in `NTIME t` when `|x| + (|x| + 1) ^ d + witnessLen x + time (x, y)` is at
  most `C t |x| + C` on the witnesses `y` of length `witnessLen x`.
-/

open Turing Turing.MultiTapeTM

public section

namespace Cslib.Complexity.EasyWitness

/-- **A verifier with witnesses of an exact length.** The witnesses of an instance `x` have
`witnessLen x` bits, a number computable in polynomial time into binary; the verifier `verify` is
computable on multi-tape machines within time `time` and space `space`. -/
structure ExactLengthVerifier where
  /-- The length of the witnesses of an instance. -/
  witnessLen : List Bool → ℕ
  /-- The verifier, on an instance and a witness. -/
  verify : List Bool × List Bool → Bool
  /-- The running time of the verifier. -/
  time : List Bool × List Bool → ℕ
  /-- The space of the verifier. -/
  space : List Bool × List Bool → ℕ
  /-- The witness length is computable in polynomial time, in binary. -/
  witnessLen_polyTime : ComputableInPolyTime witnessLen encBits encNat
  /-- The verifier is computable within time `time` and space `space`. -/
  verify_computableInO : ComputableInO verify (encPair encBits encBits) encBool time space

namespace ExactLengthVerifier

variable (V : ExactLengthVerifier)

/-- The language of a verifier: the instances with an accepted witness of the right length. -/
def language : Set (List Bool) :=
  {x | ∃ y : List Bool, y.length = V.witnessLen x ∧ V.verify (x, y) = true}

/-- An instance is in the language of a verifier when it has an accepted witness. -/
theorem mem_language_iff (x : List Bool) :
    x ∈ V.language ↔ ∃ y : List Bool, y.length = V.witnessLen x ∧ V.verify (x, y) = true :=
  Iff.rfl

/-- **Guess and verify.** For some degree `d`, the language of a verifier is in `NTIME t` as soon
as, on every witness `y` of length `witnessLen x`, reading `x`, computing `witnessLen x` in unary
(in time `(|x| + 1) ^ d + witnessLen x`) and running `verify` fit in time `C t |x| + C`. -/
theorem exists_language_mem_NTIME : ∃ d, ∀ (t : ℕ → ℕ) (C : ℕ),
    (∀ x y, y.length = V.witnessLen x →
      x.length + ((x.length + 1) ^ d + V.witnessLen x) + V.time (x, y) ≤ C * t x.length + C) →
    V.language ∈ NTIME encBits t := by
  obtain ⟨d, _, hdeg⟩ := V.witnessLen_polyTime.exists_degree
  have hunary := ComputableInO.comp ComputableInO.natToUnary hdeg.inO
  exact ⟨d, fun t C h => setOf_exists_mem_NTIME hunary V.verify_computableInO h⟩

end ExactLengthVerifier

end Cslib.Complexity.EasyWitness
