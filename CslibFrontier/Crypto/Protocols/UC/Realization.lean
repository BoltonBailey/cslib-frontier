/-
Copyright (c) 2026 Karn Seth, Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational

/-!
# Classical computational UC realization with static corruptions

`Computational.Realizes` is the realization predicate for one session with a fixed set of parties
in the classical, pull-based word model. It certifies the honest protocol. For every strict-PPT
adversary `A`, it gives a strict-PPT simulator `S` that makes the executions indistinguishable for
every static corruption set `C` and strict-PPT environment `Z`. The simulator family takes `C`
and the security parameter as inputs and its certificate is uniform across both.
`Cslib.Crypto.Protocols.UC.Realizes` is the call-bounded statistical predicate.

## What the environment sees

The party and control ports, `party` and `control`, use the same encodings in both worlds. A
party request includes a party index and an input or poll. Its reply is an optional party
output. A control request activates `A` in the real execution and `S` in the ideal execution.
The router directs honest party requests to the protocol or functionality. The adversary can
reach corrupted parties through its routed network port and can make raw protocol network
requests. The simulator has the corresponding access to corrupted parties and the functionality's
backdoor. The protocol's network port and the functionality's backdoor may have different types
and encodings. Any further corruption behavior comes from the protocol at the chosen corruption
set and its network handlers.

`exec π A C Z κ z` and `exec F.toProtocol S C Z κ z` both run the typed environment at security
parameter `κ` on auxiliary word `z` and observe its final bit. `F.toProtocol` places the
functionality's party and backdoor handlers in the two positions of the protocol. The same `C`
and `Z` are used in both executions.

## Auxiliary input

`Computational.Close` quantifies over uniform strict-PPT samplers `draw`, with certificate
`IsPPTOn encUnary encBits draw`. The sampler is chosen after the adversary, simulator, corruption
set and environment. `Computational.sampled` draws an auxiliary word from `draw κ` and evaluates
the execution on it. Both worlds use the same distribution of auxiliary input. For each sampler,
the absolute difference of the probabilities that `Z` returns `true` is negligible in `κ`.
This is a per-environment, per-sampler negligible advantage with uniformly samplable advice.

## What strict PPT certifies

`Protocol.IsPPT` and `Adversary.IsPPT` require one `PPTCertificate` for the entire machine family.
The certificate gives a state codec, strict-PPT initialization, strict oracle-PPT word activation,
polynomial-time state-word normalization, and an additive state-growth bound polynomial in the
encoded parameter and request length. The activation reads the framed unary security parameter,
framed unary imported-reply prefix bound, corruption set, request channel and word, and prior state
word.
The honest protocol has an empty imported interface. The imported port of `A` is the sum of the
party and real network ports, and for `S` it is the sum of the party and ideal backdoor ports.

`Environment.IsPPT` certifies one strict oracle-PPT program for the word-level environment, with
clock polynomial in the lengths of the unary security parameter, unary reply prefix bound and
auxiliary word. In both oracle-PPT certificates, lowering reads a bounded prefix of each imported
reply before decoding. The executions compared by `Computational.Close` use the original typed
replies. To certify the whole untruncated execution in time polynomial in `(1^κ, z)`,
`isPPT_exec_of_reachable` uses polynomial-time party-index extraction and reachable reply caps on
both interaction links, collected in `Computational.ExecCap`. Each cap bounds the encoded replies
of the corresponding machine at the fixed corruption set and is polynomial-time computable in
unary from the environment parameters. Applying this criterion in the ideal world also requires
strict PPT of `F.toProtocol`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Computational.Realizes` packages honest protocol efficiency and
  a simulator for each strict-PPT adversary.

## Main results

* `Cslib.Crypto.Protocols.UC.Computational.EmulatesOn.all_iff` gives the explicit simulation
  quantifiers of unrestricted `EmulatesOn`.
* `Cslib.Crypto.Protocols.UC.Computational.Realizes.iff_emulatesOn` connects realization to
  the same unrestricted emulation predicate together with honest protocol efficiency.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

variable {n : ℕ} {I O NetQ NetR BackQ BackR Q R : Type}

/-- Unrestricted profiles admit every strict-PPT adversary and environment, with the same
environment certificate on the two sides. -/
theorem EmulatesOn.all_iff (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (realNet : WordPort (RoutedNetQ n I NetQ) (RoutedNetR O NetR))
    (idealNet : WordPort (RoutedNetQ n I BackQ) (RoutedNetR O BackR))
    (π : Protocol n I O NetQ NetR) (φ : Protocol n I O BackQ BackR) :
    EmulatesOn party control (Profile.all realNet) (Profile.all idealNet) π φ ↔
      ∀ A : ExecAdversary n I O NetQ NetR Q R, A.IsPPT realNet control →
        ∃ S : ExecAdversary n I O BackQ BackR Q R, S.IsPPT idealNet control ∧
          ∀ (C : Finset (Fin n)) (Z : Environment n I O Q R), Z.IsPPT party control →
            Close (exec π A C Z) (exec φ S C Z) := by
  constructor
  · intro emulates A hA
    obtain ⟨S, witness⟩ := emulates A ((Profile.eligible_all_iff _ _ _).mpr hA)
    exact ⟨S, (Profile.eligible_all_iff _ _ _).mp witness.eligible,
      fun C Z hZ => witness.close C Z ((Profile.tests_all_iff _ _ _ _ _ _).mpr hZ)⟩
  · intro simulate A hA
    obtain ⟨S, hS, close⟩ := simulate A ((Profile.eligible_all_iff _ _ _).mp hA)
    refine ⟨S, { eligible := (Profile.eligible_all_iff _ _ _).mpr hS, carry := ?_, close := ?_ }⟩
    · intro C Z hZ
      simpa only [Profile.tests_all_iff] using hZ
    · intro C Z hZ
      exact close C Z ((Profile.tests_all_iff _ _ _ _ _ _).mp hZ)

/-- The honest protocol is strict PPT, and each strict-PPT adversary has a strict-PPT simulator
that works for every static corruption set and strict-PPT environment. Security compares the
typed UC executions under uniform strict-PPT sampling of the auxiliary input. -/
structure Realizes (protocol : Protocol n I O NetQ NetR)
    (ideal : IdealFunctionality n I O BackQ BackR)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (network : WordPort NetQ NetR) (backdoor : WordPort BackQ BackR) : Prop where
  /-- A uniform word-level efficiency certificate exists for the honest protocol. -/
  honest : protocol.IsPPT party network
  /-- Choose the simulator before the corruption set, environment, and auxiliary-input sampler. -/
  simulate : ∀ A : ExecAdversary n I O NetQ NetR Q R, A.IsPPT (party.sum network) control →
    ∃ S : ExecAdversary n I O BackQ BackR Q R, S.IsPPT (party.sum backdoor) control ∧
      ∀ (C : Finset (Fin n)) (Z : Environment n I O Q R), Z.IsPPT party control →
        Close (exec protocol A C Z) (exec ideal.toProtocol S C Z)

/-- Realization is honest protocol strict PPT together with unrestricted computational emulation
of the ideal functionality, using the canonical sum encodings for the routed network ports. -/
theorem Realizes.iff_emulatesOn {protocol : Protocol n I O NetQ NetR}
    {ideal : IdealFunctionality n I O BackQ BackR}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {network : WordPort NetQ NetR} {backdoor : WordPort BackQ BackR} :
    Realizes protocol ideal party control network backdoor ↔
      protocol.IsPPT party network ∧
        EmulatesOn party control (Profile.all (party.sum network))
          (Profile.all (party.sum backdoor)) protocol ideal.toProtocol := by
  have simulation := EmulatesOn.all_iff party control (party.sum network) (party.sum backdoor)
    protocol ideal.toProtocol
  exact ⟨fun h => ⟨h.honest, simulation.mpr h.simulate⟩,
    fun h => ⟨h.1, simulation.mp h.2⟩⟩

end Cslib.Crypto.Protocols.UC.Computational
