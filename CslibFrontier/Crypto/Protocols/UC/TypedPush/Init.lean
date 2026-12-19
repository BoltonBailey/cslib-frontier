/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `typed_push_simps`

Declares the simp set `typed_push_simps`, in a file of its own because an attribute cannot be used
in the file declaring it. Modules under `CslibFrontier.Crypto.Protocols.UC.TypedPush` tag their
confluent scheduler, state-projection, and game-projection equations with `@[typed_push_simps]`.

## Main definitions

* `typed_push_simps`: normalizes `UC.TypedPush` scheduler transitions (`stepEnv`, `stepNode`),
  system-state updates (`SystemState.updateNode`, `TypedSystem.replaceNode`), subsystem projections
  (`SubToken.ofActiveToken?`, `projectSubState`), base-case runs (`runFrom_zero`,
  `runSubBurst_zero`, `subExitsWithin_zero`), and concrete game projections
  (`eval_typedPushGame_true`, `eval_typedPushTimeoutGame_true`).
-/

public meta section

/-- The simp set `typed_push_simps` normalizes `UC.TypedPush` scheduler transition equations,
component/system state updates, subsystem token and state projections, zero-fuel / halted
execution reductions, and concrete typed-push game projections. -/
register_simp_attr typed_push_simps

end
