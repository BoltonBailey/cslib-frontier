/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear concatenation with position-dependent encoders

An outer code over an extension field `E` is viewed over the base field `F`, then each symbol
is encoded by an `F`-linear map. Allowing a different map at each position covers both the
constant inner code in the Zyablov construction and the varying codes in Justesen's construction.

The dimension formula in [Roth2006], §12.1, pp. 366–367, uses one inner encoder.
The construction in §12.4, p. 376, allows different encoders. Both are instances of
`Cslib.Code.finrank_linearConcatCode`, which applies to arbitrary field extensions.
-/

public section

namespace Cslib.Code

open Module

variable {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]

/-- Encode each symbol by the inner encoder at its position, in outer-then-inner order. -/
@[expose] def linearConcat (enc : ι → E →ₗ[F] (κ → F)) :
    (ι → E) →ₗ[F] (ι × κ → F) :=
  (LinearEquiv.curry F F ι κ).symm.toLinearMap.comp (LinearMap.piMap enc)

/-- Concatenate the outer code `C` with a family of linear inner encoders. -/
@[expose] def linearConcatCode (enc : ι → E →ₗ[F] (κ → F)) (C : Submodule E (ι → E)) :
    Submodule F (ι × κ → F) :=
  (C.restrictScalars F).map (linearConcat enc)

/-- With injective encoders the dimension over the base field is the extension degree
times the outer dimension [Roth2006, pp. 367, 376]. In infinite dimension the identity
uses Mathlib's convention that `finrank` is zero. -/
theorem finrank_linearConcatCode {enc : ι → E →ₗ[F] (κ → F)}
    (henc : ∀ i, Function.Injective (enc i)) (C : Submodule E (ι → E)) :
    finrank F (linearConcatCode enc C) = finrank F E * finrank E C := by
  have hinj : Function.Injective (linearConcat enc) :=
    (LinearEquiv.curry F F ι κ).symm.injective.comp (Function.Injective.piMap henc)
  rw [finrank_mul_finrank F E C]
  exact (Submodule.equivMapOfInjective _ hinj (C.restrictScalars F)).finrank_eq.symm

end Cslib.Code
