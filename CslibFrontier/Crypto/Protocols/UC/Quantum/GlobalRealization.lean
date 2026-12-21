/-
Copyright (c) 2026 Karn Seth, Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalGlobal
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalExecution

/-!
# Computational quantum UC realization with authenticated global setup

A protocol and its ideal specification share a deployment, a setup and the party and control
ports visible to the environment. Each has its own network. For example, the ideal network
can offer a delivery command where the real network carries protocol messages. Both endpoints
are global protocol families so that a specification can include a wrapper around a functionality.

As in classical `Computational.Realizes`, the honest protocol must be efficient and the
simulator is chosen before the static corruption set and environment. Here the environment
can make direct setup calls and start with polynomial-width quantum advice depending on
the security parameter and classical input. `AdviceClose` compares the two output bits
on every polynomial-length family of auxiliary words, including nonuniform families.

The honest certificate uses the boundary's party encoding and the raw network encoding.
Corruption routing preserves the lending order. The controller sees a separately specified
encoding of routed calls. No efficient conversion between the two encodings is assumed.
The word certificates charge each machine for preparing requests and handling bounded reply
prefixes. The games use the original typed replies. The predicate imposes no extra call or
reply caps and supplies no runtime certificate for the setup or the entire linked execution.

## Main definitions

* `Realizes` states honest efficiency and the simulation guarantee on the shared setup.

## Main results

* `EmulatesOn.all_iff` expands unrestricted global emulation into the simulation quantifiers.
* `Realizes.iff_emulatesOn` lets a proof use the authenticated global emulation API directly.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational.Global

open Cslib.Quantum DepWordInterface

variable {n : ℕ} {d : Deployment n} {B : Boundary n} {N N' : Network}

/-- A protocol or ideal specification with its network before and after corruption routing.
Both endpoints use the same party and control presentations from the boundary. -/
structure Endpoint (d : Deployment n) (B : Boundary n) (N : Network) where
  /-- Machines acting from positions reserved by the deployment. -/
  family : Family d B N
  /-- The native network interface before attaching the corrupt parties. -/
  network : RawPort N
  /-- Encoding of requests and replies on the controller's routed interface. -/
  routedWords : DepWordInterface (fun k =>
    netSpec (RoutedNetQ n (B.input k) (N.query k)) (RoutedNetR (B.output k) (N.reply k)))

/-- Routing keeps the original order of the wires lent at both ports. -/
abbrev Endpoint.routed (X : Endpoint d B N) : RoutedPort B N :=
  RoutedPort.withLending B X.network X.routedWords

/-- One uniform certificate for the honest machines, including authenticated setup requests.
The party inputs use exactly the encoding and lending order available to the environment. -/
abbrev Endpoint.IsQPT (X : Endpoint d B N) : Prop :=
  QMachine.IsDepQPTFamily (fun k C => Quantum.GlobalPort.bindTarget (X.family.protocol k) k C)
    d.port.words (B.party.words.sum X.network.words)
    d.port.lend (lendSum B.party.lend X.network.lend)

/-- With unrestricted profiles the same environment certificate works on both sides.
The simulator uses the ideal network and the same authenticated setup permissions. -/
theorem EmulatesOn.all_iff (setup : Setup d) (realNet : RoutedPort B N)
    (idealNet : RoutedPort B N') (X : Family d B N) (F : Family d B N') :
    EmulatesOn setup (Profile.all realNet) (Profile.all idealNet) X F ↔
      ∀ A : Adversary d B N, A.IsQPT realNet →
        ∃ S : Adversary d B N', S.IsQPT idealNet ∧
          ∀ (C : Corruptions n) (Z : Tester d B C), Z.IsQPTWithAdvice →
            AdviceClose (run setup X A C Z) (run setup F S C Z) := by
  constructor
  · intro h A ha
    obtain ⟨S, witness⟩ := h A ⟨ha, trivial⟩
    exact ⟨S, witness.eligible.1, fun C Z hz => witness.close C Z ⟨hz, trivial⟩⟩
  · intro h A ha
    obtain ⟨S, hs, close⟩ := h A ha.1
    exact ⟨S, ⟨hs, trivial⟩, fun _ _ hz => ⟨hz.1, trivial⟩, fun C Z hz => close C Z hz.1⟩

/-- The honest protocol is strict QPT. Each strict-QPT adversary admits one strict-QPT
simulator for all static corruption sets and efficient environments with quantum advice.
Both experiments run the same environment on the same auxiliary input and initial state. -/
structure Realizes (setup : Setup d) (protocol : Endpoint d B N)
    (ideal : Endpoint d B N') : Prop where
  /-- The real protocol has a uniform efficiency certificate. -/
  honest : protocol.IsQPT
  /-- The simulator can take the corruption set as an input at execution time. -/
  simulate : ∀ A : Adversary d B N, A.IsQPT protocol.routed →
    ∃ S : Adversary d B N', S.IsQPT ideal.routed ∧
      ∀ (C : Corruptions n) (Z : Tester d B C), Z.IsQPTWithAdvice →
        AdviceClose (run setup protocol.family A C Z) (run setup ideal.family S C Z)

/-- Realization is exactly honest efficiency and unrestricted authenticated global emulation. -/
theorem Realizes.iff_emulatesOn {setup : Setup d} {protocol : Endpoint d B N}
    {ideal : Endpoint d B N'} :
    Realizes setup protocol ideal ↔
      protocol.IsQPT ∧ EmulatesOn setup (Profile.all protocol.routed)
        (Profile.all ideal.routed) protocol.family ideal.family := by
  have simulation := EmulatesOn.all_iff setup protocol.routed ideal.routed
    protocol.family ideal.family
  exact ⟨fun h => ⟨h.honest, simulation.mpr h.simulate⟩,
    fun h => ⟨h.1, simulation.mp h.2⟩⟩

end Cslib.Crypto.Protocols.UC.Quantum.Computational.Global
