/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The `uc_sig_simps` attribute set

Declares the domain simp set `uc_sig_simps` for the UC signature construction
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/`), in a file of its own because a
registered simp attribute cannot be used in the module that declares it.

## Main definitions

* `uc_sig_simps`: normalizes `UCSignature` default resource replies, port reply-length equations,
  and backdoor request extractors without unfolding interactive machine handlers.
-/

public meta section

/-- Domain-focused simp set for the UC signature construction (`UCSignature`): normalizes
`sigResDefault`, port word-length equations, and backdoor request extractors without unfolding
interactive machine handlers. -/
register_simp_attr uc_sig_simps

end
