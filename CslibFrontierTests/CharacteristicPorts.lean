/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CharacteristicPorts
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs

/-! Tests for library ports of a characteristic: field ports over `ℚ` and `ZMod 2`, and the
contrapositive for a field without ports. -/

public section

namespace CslibFrontierTests.CharacteristicPorts

open Cslib Cslib.PartyTensor

-- Library ports of characteristic zero give field ports over `ℚ`.
example (h : HasCharPorts 0) : HasPorts ℚ := h.hasPorts ℚ

-- Library ports of characteristic two give field ports over `ZMod 2`.
example (h : HasCharPorts 2) : HasPorts (ZMod 2) := h.hasPorts (ZMod 2)

-- A field of characteristic two without ports rules out library ports of characteristic two.
example (h : ¬HasPorts (ZMod 2)) : ¬HasCharPorts 2 := fun hp => h (hp.hasPorts (ZMod 2))

end CslibFrontierTests.CharacteristicPorts
