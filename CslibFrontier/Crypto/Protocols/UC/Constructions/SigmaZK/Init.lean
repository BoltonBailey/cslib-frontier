/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The `sigma_zk_simps` attribute set

Declares the domain simp set `sigma_zk_simps` for the UC Sigma zero-knowledge construction
(`CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK/`), in a file of its own because a
registered simp attribute cannot be used in the module that declares it.

## Main definitions

* `sigma_zk_simps`: normalizes `SigmaZK` oracle step kernels (`realStep`, `realStepOf`,
  `realNormStep`, `idealStep`) without unfolding abstract prover/simulator step helpers.
-/

public meta section

/-- Domain-focused simp set for the UC Sigma zero-knowledge construction (`SigmaZK`): normalizes
oracle step kernels (`realStep`, `realStepOf`, `realNormStep`, `idealStep`) without unfolding
abstract prover/simulator step helpers. -/
register_simp_attr sigma_zk_simps

end
