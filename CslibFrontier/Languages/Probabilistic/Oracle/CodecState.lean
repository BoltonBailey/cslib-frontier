/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Codec

/-!
# Stateful `PMF` evaluation equations for `OracleCodec.functionOracle`

Library infrastructure (no cited result): evaluates `OracleCodec.functionOracle` applied to a
stateful probabilistic oracle `oracle : (q : Q) → StateT State PMF (spec q)` at a fixed state
`st`, splitting on whether `c.decodeQuery request` yields `some q` or `none`.

## Main results

* `Cslib.OracleCodec.functionOracle_stateT_of_some`: stateful evaluation when `c.decodeQuery`
  succeeds.
* `Cslib.OracleCodec.functionOracle_stateT_of_none`: stateful evaluation when `c.decodeQuery`
  fails, returning `PMF.pure ([], st)`.
-/

public section

namespace Cslib.OracleCodec

/-- Evaluate `c.functionOracle` on a `StateT State PMF` oracle when
`c.decodeQuery request = some q`. -/
theorem functionOracle_stateT_of_some {Op Q State : Type} {spec : Q → Type}
    (c : OracleCodec Op Q spec) (oracle : (q : Q) → StateT State PMF (spec q))
    {request : Op × List Bool} {q : Q} (h : c.decodeQuery request = some q) (st : State) :
    c.functionOracle oracle request st =
      (oracle q st).map (fun (a, st') => (c.encodeReply q a, st')) := by
  simp only [OracleCodec.functionOracle, h, Functor.map, StateT.map, PMF.map]
  rfl

/-- Evaluate `c.functionOracle` on a `StateT State PMF` oracle when
`c.decodeQuery request = none`. -/
theorem functionOracle_stateT_of_none {Op Q State : Type} {spec : Q → Type}
    (c : OracleCodec Op Q spec) (oracle : (q : Q) → StateT State PMF (spec q))
    {request : Op × List Bool} (h : c.decodeQuery request = none) (st : State) :
    c.functionOracle oracle request st = PMF.pure ([], st) := by
  rw [congrFun (c.functionOracle_of_decodeQuery_eq_none oracle h) st]
  rfl

end Cslib.OracleCodec
