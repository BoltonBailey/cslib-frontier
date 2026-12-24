/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.Basic

/-!
# Size of a locally nameless term

Count one node per occurrence, independently of the size of names and
de Bruijn indices. Normalization uses this measure for termination and
the array representation of a term uses it for its number of source rows.

## Main results

* `nodeCount_openRec_fvar` shows that opening with a name preserves the
  number of nodes, including underneath abstractions.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

variable {Var : Type*}

/-- Number of variable, abstraction and application nodes. -/
@[expose] def nodeCount : Term Var → Nat
  | .bvar _ | .fvar _ => 1
  | .abs M => nodeCount M + 1
  | .app M N => nodeCount M + nodeCount N + 1

/-- Replacing bound references by a free name preserves the number of nodes. -/
theorem nodeCount_openRec_fvar (M : Term Var) (x : Var) (k : Nat) :
    nodeCount (openRec k (.fvar x) M) = nodeCount M := by
  induction M generalizing k with
  | bvar n => simp only [openRec, nodeCount]; split <;> rfl
  | fvar x => rfl
  | abs M ih => simp only [openRec, nodeCount, ih]
  | app M N ihM ihN => simp only [openRec, nodeCount, ihM, ihN]

end Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
