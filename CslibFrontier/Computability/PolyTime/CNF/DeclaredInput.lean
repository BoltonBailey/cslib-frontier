/-
Copyright (c) 2026 Anton Kovsharov, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time declared-input check

The declared-input guard `Cslib.Logic.PL.CNF.validDeclaredInput k N φ` checks that every clause
of `φ` has width at most `k` and every variable of `φ` is below the declared bound `N`. This
module shows that the guard is polynomial-time computable on `encProd encP encCNF` when the
declared bound is computed from the parameter in unary. Both the native sparse leaf counter and the
uniform counting-sparsification resources use it.

## Main results

* `Cslib.Logic.PL.CNF.computableInPolyTime_validDeclaredInput`: the declared-input check is
  `ComputableInPolyTime` when the declared variable bound is.
-/

public section

namespace Cslib.Logic.PL.CNF

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {P : Type} {encP : P ↪ List Bool} {NOf : P → ℕ}

/-- The declared-input check `validDeclaredInput k (NOf p) φ` is computable in polynomial time
when the declared variable bound `NOf` is. -/
theorem computableInPolyTime_validDeclaredInput (k : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) :
    ComputableInPolyTime (fun x : P × CNF ℕ => validDeclaredInput k (NOf x.1) x.2)
      (encProd encP encCNF) encBool := by
  have hN_nat : ComputableInPolyTime NOf encP encNat := unary_to_binary.comp hNOf
  polytime [validDeclaredInput]

end Cslib.Logic.PL.CNF
