/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Authenticated

/-!
# Call-bounded quantum emulation with authenticated setup access

`AuthEmulatesWithin` adapts the classical `Cslib.Crypto.Protocols.UC.GlobalPort.AuthEmulatesWithin`
to quantum machines. For each corruption set, the execution grants the adversary its
own origin and the reserved positions owned by corrupted parties. The environment
can use those origins as well as its own origin and positions outside the reservation.
Both executions use the same setup.

The bounds count calls. They allow arbitrary local computation and place no polynomial
bound on the number of private wires.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.GlobalPort

open Cslib.Quantum Cslib.Crypto.Protocols.UC.GlobalPort
open scoped NNReal

variable {n : ℕ} {I Q : Type} {B : Q → Type} {LG : ℕ → Q → Type}
  {D : Set I} {owner : I → Option (Fin n)}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O₁ O₂ : ℕ → Type}
  {AQ AR : Type} {LA : ℕ → AQ → Type}
  [∀ k, Wires (O₁ k)] [∀ k, Wires (O₂ k)]

/-- Bound initialization and each activation uniformly over the static corruption set.
Each device operation, private sample and port call costs one unit. -/
@[expose] def ScopedAdv.PolyBounded (A : ScopedAdv n D owner In Out NetQ NetR AQ AR LG B LP LN LA)
    (p : Polynomial ℕ) : Prop := ∀ k C, (A.machine k C).IsBounded (p.eval k)

/-- Emulation under the shared setup `G` with reserved positions `D`.
The same simulator must work for every static corruption set, environment, initial
advice state, security parameter and auxiliary input. Its overhead is bounded by `g`.
The error `ε` can depend on the adversary and environment budgets.

This notion is novel to this library. It combines the static, call-bounded quantum
game QEmulatesWithin with the classical caller permissions. Each call must embed
its loan into the caller's finite register. An infinite loan would make the port
uncallable and could hide a difference between the two protocols. -/
-- As in QEmulatesWithin, the Finite instances restrict the domain of the game.
@[expose, nolint unusedArguments]
def AuthEmulatesWithin (D : Set I) (owner : I → Option (Fin n))
    [∀ k p, Finite (LS k p)] [∀ k q, Finite (L₁ k q)] [∀ k q, Finite (L₂ k q)]
    (LG : ℕ → Q → Type) [∀ k q, Finite (LG k q)]
    (G : QGlobalSetup (fun k => Stamped I (LG k)) (Stamped I B))
    (π : QGlobalProtocol n SubIn SubOut NQ₁ NR₁ (fun k => Inside D (LG k)) (Inside D B) O₁ LS L₁)
    (φ : QGlobalProtocol n SubIn SubOut NQ₂ NR₂ (fun k => Inside D (LG k)) (Inside D B) O₂ LS L₂)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AQ AR : Type) (LA : ℕ → AQ → Type) [∀ k q, Finite (LA k q)]
    (A : ScopedAdv n D owner SubIn SubOut NQ₁ NR₁ AQ AR LG B LS L₁ LA) (pA : Polynomial ℕ),
    A.PolyBounded pA →
    ∃ (S : ScopedAdv n D owner SubIn SubOut NQ₂ NR₂ AQ AR LG B LS L₂ LA) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
      ∀ (C : Finset (Fin n)) (Z : QGlobalEnvironment n SubIn SubOut AQ AR
          (fun k => Inside (outside D owner C) (LG k)) (Inside (outside D owner C) B) LS LA)
        (pZ : Polynomial ℕ), Z.PolyBounded pZ → ∀ (k : ℕ) (z : List Bool),
          Game.advantage (GlobalPort.exec G π A C Z k z) (GlobalPort.exec G φ S C Z k z) ≤
            ε pA pZ k

end Cslib.Crypto.Protocols.UC.Quantum.GlobalPort
