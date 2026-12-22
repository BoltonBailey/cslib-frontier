/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.PaulTarjanCeloni
public import CslibFrontier.Computability.Pebbling.Reversible

/-!
# Reversible visits on Paul–Tarjan–Celoni graphs

The black pebbling lower bound also rules out a reversible visit with the same budget.
-/

public section

namespace Cslib.Pebbling

/-- A reversible run uses at least as many pebbles as a black pebbling of the same target. -/
theorem not_reversiblePebblable_ptcSink {k : ℕ} (hk : 8 ≤ k) :
    ¬ ReversiblePebblable (ptcSinkDAG k) (2 ^ (k - 8) - 1) (ptcSink k) := by
  intro h
  have hle := le_blackPebblingPrice_iff.mp (ptcSink_blackPebblingPrice_ge hk) _
    h.blackPebblable
  have hbad : 2 ^ (k - 8) ≤ 2 ^ (k - 8) - 1 := by exact_mod_cast hle
  have := Nat.two_pow_pos (k - 8)
  omega

end Cslib.Pebbling
