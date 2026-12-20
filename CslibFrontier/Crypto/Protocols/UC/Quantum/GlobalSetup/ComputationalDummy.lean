/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalDummy
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalGlobal
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Dummy

/-!
# Transport of an authenticated computational dummy witness

Move the adversary into the tester and let the dummy forward its routed calls.
The two executions against this joint tester reproduce the original real execution
and the ideal execution with the adversary attached to the core simulator. Both
sides use the same setup, corruption set, auxiliary word and tester advice.

## Main definitions

* `Family.onDummy` and `dummyAdversary` use the routed network as the control port.
* `absorbAdversary` and `compSim` use the authenticated execution operations at
  each family index.

## Main results

* `EmulatesOn.of_dummy` lifts one dummy witness under explicit profile conditions.
  The execution equalities alone give no computational admission guarantee.
* `run_compSim_dummy` removes the forwarding adversary from the attached simulator
  when comparing the output of a dummy test.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational.Global

variable {n : ℕ} {d : Deployment n} {B : Boundary n} {N N' : Network}

/-- Reuse the protocol with its original positions under the routed control interface. -/
@[expose] def Family.onDummy (X : Family d B N') (w : RoutedPort B N) :
    Family d (dummyBoundary w) N' where
  reg := X.reg
  wires := X.wires
  protocol := X.protocol

/-- Forward routed requests on their original wires, without any direct setup calls. -/
@[expose] def dummyAdversary (w : RoutedPort B N) : Adversary d (dummyBoundary w) N :=
  fun k => Quantum.GlobalPort.dummy (d.held k) (d.owner k) (d.lend k) (d.reply k)
    (B.partyLend k) (N.lend k)

/-- Run the adversary inside the tester, preserving the authenticated origin of each call. -/
@[expose] def absorbAdversary (w : RoutedPort B N) (C : Corruptions n) (A : Adversary d B N)
    (Z : Tester d B C) : Tester d (dummyBoundary w) C :=
  fun k => Quantum.GlobalPort.absorbAdversary (A k) C (Z k)

/-- Give the original adversary the core simulator's control port and direct setup access. -/
@[expose] def compSim {w : RoutedPort B N} (D : Adversary d (dummyBoundary w) N')
    (A : Adversary d B N) : Adversary d B N' :=
  fun k => Quantum.GlobalPort.compSim (A k) (D k)

variable {w : RoutedPort B N} {p : Profile d B N} {t : Profile d B N'}
  {pDum : Profile d (dummyBoundary w) N} {tDum : Profile d (dummyBoundary w) N'}
  {G : Setup d} {X : Family d B N} {F : Family d B N'}
  {D : Adversary d (dummyBoundary w) N'}

/-- Use one core simulator for all eligible adversaries. The target must admit the
attached simulator. Each source test must yield an admitted dummy test after absorption,
and its admission on the dummy target must allow the original test on the target. -/
theorem EmulatesOn.of_dummy
    (child : Witness G pDum tDum (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (hsim : ∀ A, p.Eligible A → t.Eligible (compSim D A))
    (habsorb : ∀ A, p.Eligible A → ∀ C Z, p.Tests A C Z →
      pDum.Tests (dummyAdversary w) C (absorbAdversary w C A Z))
    (hcarry : ∀ A, p.Eligible A → ∀ C Z, p.Tests A C Z →
      tDum.Tests D C (absorbAdversary w C A Z) → t.Tests (compSim D A) C Z) :
    EmulatesOn G p t X F := by
  intro A ha
  have lift := habsorb A ha
  refine ⟨compSim D A, hsim A ha, fun C Z hz =>
    hcarry A ha C Z hz (child.carry C _ (lift C Z hz)), ?_⟩
  intro C Z hz z hlen
  refine (child.close C _ (lift C Z hz) z hlen).congr' ?_
  exact Filter.Eventually.of_forall fun k =>
    congrArg (Function.uncurry Game.advantage)
      (Quantum.GlobalPort.exec_pair_eq_dummy (G k) (X.protocol k) (F.protocol k)
        (A k) (D k) C (Z k) k (z k)).symm

/-- In a dummy test, attaching the forwarder preserves the core simulator's output law. -/
theorem run_compSim_dummy
    (w : RoutedPort B N) (G : Setup d) (F : Family d B N')
    (D : Adversary d (dummyBoundary w) N') (C : Corruptions n)
    (Z : Tester d (dummyBoundary w) C) :
    run G (F.onDummy w) (compSim (w := w) D (dummyAdversary w)) C Z =
      run G (F.onDummy w) D C Z := by
  funext k z
  exact Quantum.GlobalPort.exec_compSim_dummy (LN := N.lend k) (NQ := N.query k)
    (NR := N.reply k) (D k) (G k) (F.protocol k) C (Z k) k z

end Cslib.Crypto.Protocols.UC.Quantum.Computational.Global
