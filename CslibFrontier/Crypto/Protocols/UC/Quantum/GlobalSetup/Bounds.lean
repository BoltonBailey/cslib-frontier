/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Forwarding
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Forwarding
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Reindex
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Call budgets for a shared quantum setup

Changing a setup request's name preserves the query bound. Forwarding an
incoming request makes one call with the original loan. A machine either
handles a request itself or forwards it, so the classical `Ambient.forwardBound`
also bounds the quantum machine.

* `QMachine.isBounded_passRight` accounts for direct setup calls.
* `QMachine.isBounded_gLiftAdversary` accounts for both party and setup calls.
* `GlobalPort.isBounded_bindRight` reindexes a machine's setup calls.
  `GlobalPort.isQueryBounded_onRight` applies to a calling program.

The forwarding allowance depends on whether the forwarded port has a request.
When that port is empty, even a zero budget is preserved. The bounds count
calls at initialization and per activation, independently of register size.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Crypto.Protocols.UC.Ambient

variable {G J K O : Type} {LG B : G → Type} {LJ A : J → Type} {LK E : K → Type} {b : ℕ}

namespace QMachine

/-- Exposing the setup port preserves the private budget whenever it is positive. -/
theorem isBounded_passRight {M : QMachine O (Sum.elim LJ LG) (A ⊕ₒ B) LK E}
    (h : M.IsBounded b) : M.passRight.IsBounded (forwardBound G b) :=
  ⟨h.1.mono (le_forwardBound G b), fun
    | .inl q, s => (h.2 q s).mono (le_forwardBound G b)
    | .inr g, s =>
        (ProbOracleComp.isQueryBounded_run_lift_query _ s).mono (one_le_forwardBound g b)⟩

/-- The adversary runs only on the network branch. The other two branches each
forward one request, if present. -/
theorem isBounded_gLiftAdversary {n : ℕ} {In NetR AdvR : Type}
    (LP : Fin n × In → Type) (Out : Type)
    {M : QMachine O (Sum.elim LJ LG) (netSpec J NetR ⊕ₒ B) LK (netSpec K AdvR)}
    (h : M.IsBounded b) :
    (M.gLiftAdversary (LP := LP) (Out := Out)).IsBounded (forwardBound ((Fin n × In) ⊕ G) b) :=
  ⟨h.1.mono (le_forwardBound _ b), fun
    | .inl (.inl p), s =>
        (ProbOracleComp.isQueryBounded_run_lift_query _ s).mono (one_le_forwardBound (.inl p) b)
    | .inl (.inr q), s => (ProbOracleComp.isQueryBounded_simulate_withSamples
        (fun | .inl _ | .inr ⟨.inl _, _⟩ | .inr ⟨.inr _, _⟩ => OracleComp.IsCostBounded.query _)
        (h.2 q s)).mono (le_forwardBound _ b)
    | .inr g, s =>
        (ProbOracleComp.isQueryBounded_run_lift_query _ s).mono (one_le_forwardBound (.inr g) b)⟩

end QMachine

namespace GlobalPort

variable {H V α : Type}

/-- Renaming the setup requests of a program preserves its call budget. -/
theorem isQueryBounded_onRight (LG B : G → Type) (r : H → G)
    {x : ProbOracleComp (QPorts V (Sum.elim LJ (fun i => LG (r i))) (A ⊕ₒ (fun i => B (r i)))) α}
    (h : OracleComp.IsQueryBounded x b) :
    OracleComp.IsQueryBounded
      (ProbOracleComp.simulate (onRight (B := B) (L := LG) LJ A r) x) b :=
  ProbOracleComp.isQueryBounded_simulate_withSamples
    (fun | .inl _ | .inr ⟨.inl _, _⟩ | .inr ⟨.inr _, _⟩ => OracleComp.IsCostBounded.query _) h

/-- Renaming a machine's setup requests preserves its initialization and activation bounds. -/
theorem isBounded_bindRight (LG B : G → Type) (r : H → G)
    {M : QMachine O (Sum.elim LJ (fun i => LG (r i))) (A ⊕ₒ (fun i => B (r i))) LK E}
    (h : M.IsBounded b) : (bindRight LG B r M).IsBounded b :=
  ⟨h.1, fun q s => isQueryBounded_onRight LG B r (h.2 q s)⟩

end GlobalPort
end Cslib.Crypto.Protocols.UC.Quantum
end
