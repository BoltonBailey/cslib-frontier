/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import CslibFrontier.Tactic.EncLen

/-!
# Binary encoding of Gaussian integers

`Turing.MultiTapeTM.encGaussianInt` encodes a Gaussian integer `z : GaussianInt` as the framed pair
`(z.re, z.im) : ℤ × ℤ` using `Turing.MultiTapeTM.encIntBin` for each component, matching
`Turing.MultiTapeTM.encRat`.

## Main definitions

* `Turing.MultiTapeTM.encGaussianInt`: binary sign-magnitude encoding of `GaussianInt` via
  `(z.re, z.im)`.

## Main results

* `Turing.MultiTapeTM.length_encGaussianInt`: exact encoded bit length of `encGaussianInt z`.
-/

public section

namespace Turing.MultiTapeTM

/-- Binary sign-magnitude encoding of a Gaussian integer `z : GaussianInt` as the framed pair
`(z.re, z.im)` using `encIntBin` for each component. -/
@[expose] def encGaussianInt : GaussianInt ↪ List Bool where
  toFun z := encProd encIntBin encIntBin (z.re, z.im)
  inj' _ _ h :=
    Zsqrtd.ext (congrArg Prod.fst ((encProd encIntBin encIntBin).injective h))
      (congrArg Prod.snd ((encProd encIntBin encIntBin).injective h))

/-- Unfolding of `encGaussianInt` as a framed pair of binary integers. -/
@[simp] theorem encGaussianInt_apply (z : GaussianInt) :
    encGaussianInt z = encProd encIntBin encIntBin (z.re, z.im) := rfl

/-- Exact encoded bit length of `encGaussianInt z`. -/
theorem length_encGaussianInt (z : GaussianInt) :
    (encGaussianInt z).length = 2 * z.re.natAbs.size + z.im.natAbs.size + 4 := by
  enc_len [encGaussianInt_apply, length_encIntBin]

end Turing.MultiTapeTM
