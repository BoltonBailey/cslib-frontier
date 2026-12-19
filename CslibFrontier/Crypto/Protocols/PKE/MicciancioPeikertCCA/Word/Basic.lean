/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Bit-encoded polynomials and canonical tag words for MP12

Core public bit-string definitions shared by `MicciancioPeikertCCA.Word` and its internal modules.

## Main definitions

* `Cslib.Crypto.Protocols.MP12.polyOfBits`: monic polynomial over `ZMod 2` of degree `bits.length`.
* `Cslib.Crypto.Protocols.MP12.isValidTagWord`: nonzero `n`-bit tag predicate.
-/

public section

namespace Cslib.Crypto.Protocols.MP12

open Polynomial
open scoped BigOperators

/-- Monic polynomial over `ZMod 2` of degree `bits.length` with lower coefficients given by
`bits`: `X ^ bits.length + ∑ i < bits.length, bits[i] * X ^ i`. -/
@[expose] noncomputable def polyOfBits (bits : List Bool) : (ZMod 2)[X] :=
  X ^ bits.length +
    ∑ i ∈ Finset.range bits.length, C (if bits.getD i false then (1 : ZMod 2) else 0) * X ^ i

/-- A tag word is valid at dimension `n` iff it has exact length `n` and at least one `true` bit
(representing a nonzero vector in `Fin n → ZMod 2`). -/
@[expose] def isValidTagWord (n : ℕ) (tagWord : List Bool) : Bool :=
  tagWord.length == n && tagWord.any id

end Cslib.Crypto.Protocols.MP12
