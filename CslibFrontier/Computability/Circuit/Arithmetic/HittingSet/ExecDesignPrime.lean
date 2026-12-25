/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.NWDesign
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PrimeSearch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Executable Bertrand-postulate prime finder for Nisan–Wigderson designs

Provides the executable trial-division search `Cslib.Circuits.Arithmetic.execDesignPrime`, its
exact equality with `Cslib.Circuits.Arithmetic.designPrime`, and its unary polynomial-time
certificate on multi-tape Turing machines (`Turing.MultiTapeTM.ComputableInPolyTime`).

The search imports the design parameters from `NWDesign`. Clients can use the executable
search and its time bound without importing the circuit separation in `UniformKI`.

## Main definitions

* `Cslib.Circuits.Arithmetic.execDesignPrime`: executable bounded search for the least prime
  strictly greater than `m`, bounded by Bertrand's postulate `2 * (m + 1)`.

## Main results

* `Cslib.Circuits.Arithmetic.execDesignPrime_eq`: `execDesignPrime m = designPrime m`.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_execDesignPrime`: `execDesignPrime` is
  computable in polynomial time on unary naturals (`encUnary → encUnary`).
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing Turing.MultiTapeTM

/-- Executable search for the least prime strictly greater than `m`, bounded by Bertrand's
postulate `2 * (m + 1)`. -/
@[expose] def execDesignPrime (m : ℕ) : ℕ :=
  Cslib.leastPrimeIn (m + 1) (2 * (m + 1))

/-- `execDesignPrime m` equals the canonical `designPrime m`. -/
theorem execDesignPrime_eq (m : ℕ) : execDesignPrime m = designPrime m :=
  Cslib.leastPrimeIn_eq_of_least (designPrime_prime m) (lt_designPrime m)
    (designPrime_le m) fun _ hq hlt => designPrime_le_of_prime hq hlt

/-- `execDesignPrime` is computable in polynomial time on unary naturals. -/
@[fun_prop]
theorem computableInPolyTime_execDesignPrime :
    ComputableInPolyTime execDesignPrime encUnary encUnary := by
  unfold execDesignPrime
  exact ComputableInPolyTime.unary_leastPrimeIn (by polytime) (by polytime)

end Cslib.Circuits.Arithmetic
