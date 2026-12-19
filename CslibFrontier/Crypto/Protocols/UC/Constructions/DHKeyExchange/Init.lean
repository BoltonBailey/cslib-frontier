/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The `dhke_simps` attribute set

Declares the domain simp set `dhke_simps` for UC Diffie–Hellman key exchange
(`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/`), in a file of its own because a
registered simp attribute cannot be used in the module that declares it.

## Main definitions

* `dhke_simps`: normalizes `DHKeyExchange` state projections, flag/slot updates, association-list
  lookups, and multi-session routing helpers without unfolding interactive machine handlers.
-/

public meta section

/-- The simp set `dhke_simps` normalizes `DHKeyExchange` state projections, flag/slot updates,
association-list lookups (`assocGet` / `assocSet`), and multi-session routing helpers
(`routedNetSID` / `routedNetToSingle`), while leaving interactive machine handlers unexpanded. -/
register_simp_attr dhke_simps

end
