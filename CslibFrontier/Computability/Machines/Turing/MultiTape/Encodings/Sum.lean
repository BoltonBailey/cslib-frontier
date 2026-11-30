/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
public import Cslib.Computability.Encoding.Basic

/-!
# Tagged sum encodings

A Boolean tag selects the payload encoding: `false` for the left summand and `true` for the
right summand. This permits differently encoded, possibly empty summands without padding.

## Main definitions

* `Cslib.Encoding.encSum`: a tagged sum of two supplied encodings.
-/

@[expose] public section

namespace Turing.MultiTapeTM

export Cslib.Encoding (encSum encSum_inl encSum_inr length_encSum)

end Turing.MultiTapeTM
