/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.ComputationalDummy
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.AdviceLink
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.LiftCertificate

/-!
# Admitting an authenticated adversary inside a quantum tester

The dummy experiment moves the adversary into the tester. The joint tester keeps
direct access to the party and setup ports. Its controller forwards these requests
with the authenticated origins and loans required by the native execution.
The original advice may depend on the auxiliary word. Linking puts one copy on
the even wires and initializes the adversary's odd wires to zero.

## Main definitions

* `Adversary.lifted` exposes the adversary's control port alongside the tester's
  party and setup ports. Calls on the latter two bypass the adversary.

## Main results

* `Tester.stamped_absorbAdversary` identifies this tester with the link of the two
  stamped programs, including their initial states.
* `Profile.Tests.absorb_of_reachable` gives the test admission required by
  `EmulatesOn.of_dummy` when a polynomial-time cap covers reachable replies.
* `Profile.Tests.absorb` uses a bound on all supported control replies instead.
  Uniform normalization bounds the lifted party and setup replies.

Both admission theorems require polynomial-time normalization of party and setup
requests and replies and polynomial-time computation of loan sizes in unary.
The source profile may restrict either participant. The dummy profile
uses the same routed port and imposes no additional admission conditions.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational.Global

open Cslib.Quantum DepWordInterface

variable {n : ℕ} {d : Deployment n} {B : Boundary n} {N : Network}
  {p : Profile d B N} {A : Adversary d B N} {C : Corruptions n} {Z : Tester d B C}

/-- Route each control request to the stamped adversary, passing the tester's
party and setup requests through on their original wires. -/
abbrev Adversary.lifted (A : Adversary d B N) :=
  fun k C => Quantum.GlobalPort.outer (A k) C k

/-- Linking the stamped programs gives exactly the stamped joint tester, including
its original advice extended with zeros. -/
theorem Tester.stamped_absorbAdversary (w : RoutedPort B N) (A : Adversary d B N)
    (C : Corruptions n) (Z : Tester d B C) :
    Tester.stamped (absorbAdversary w C A Z) =
      (Tester.stamped Z).link (Adversary.lifted A) C := by
  refine congrArg (DepQEnvironmentOn.mk (fun k => (Z k).Reg k ⊕ (A k).Reg k)
    (fun k z => zeroExtend ((Z k).init k z) (Wires.card ((A k).Reg k)))) ?_
  exact funext fun k => funext fun z =>
    Quantum.GlobalPort.bindEnv_absorbAdversary (A k) C (Z k) k z

/-- Move an eligible adversary into an admitted tester. The polynomial-time cap
only needs to cover the lifted replies reachable by this tester. -/
theorem Profile.Tests.absorb_of_reachable (hz : p.Tests A C Z) (ha : p.Eligible A)
    (hp : B.party.words.UniformNormalization) (hg : d.port.words.UniformNormalization)
    (cp : HasLendCard n B.party.words B.party.card) (cg : HasLendCard n d.port.words d.port.card)
    (hr : DepReplyCap (Adversary.lifted A) ((B.party.words.sum p.network.words).sum d.port.words)
      ((B.party.words.sum B.control.words).sum d.port.words)
      (lendSum (lendSum B.party.lend p.network.lend) d.port.lend) C (Tester.stamped Z)) :
    (Profile.all (B := dummyBoundary p.network) p.network).Tests (dummyAdversary p.network) C
      (absorbAdversary p.network C A Z) := by
  refine ⟨?_, trivial⟩
  rw [Tester.IsQPTWithAdvice, Tester.stamped_absorbAdversary]
  exact hz.1.link_of_reachable (ha.1.gLiftAdversary hp hg cp cg) C hr

/-- A bound on the routed adversary's supported control replies suffices for every
admitted tester. The bound is independent of the control request and starting state. -/
theorem Profile.Tests.absorb (hz : p.Tests A C Z) (ha : p.Eligible A)
    (hp : B.party.words.UniformNormalization) (hg : d.port.words.UniformNormalization)
    (cp : HasLendCard n B.party.words B.party.card) (cg : HasLendCard n d.port.words d.port.card)
    (hr : QMachine.IsDepReplyBounded (Adversary.routed A)
      (p.network.words.sum d.port.words) B.control.words (lendSum p.network.lend d.port.lend)) :
    (Profile.all (B := dummyBoundary p.network) p.network).Tests (dummyAdversary p.network) C
      (absorbAdversary p.network C A Z) :=
  hz.absorb_of_reachable ha hp hg cp cg (.of_global _ _ (hr.gLiftAdversary hp hg))

end Cslib.Crypto.Protocols.UC.Quantum.Computational.Global
