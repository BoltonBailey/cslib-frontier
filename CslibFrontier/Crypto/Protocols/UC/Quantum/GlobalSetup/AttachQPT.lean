/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.ComputationalDummy
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.PassRight

/-!
# Attaching a core simulator with authenticated setup access

The core simulator can receive many activations during one activation of the
adversary. Its encoded state may exceed a polynomial threshold, but a supported
transition cannot exceed both that threshold and the previous length.
A direct setup request passes through without changing the core state.

## Main results

* `Profile.Eligible.attach` discharges simulator eligibility in `EmulatesOn.of_dummy`
  for the unrestricted target profile. It requires a polynomial bound on supported
  core control replies, uniform polynomial-time normalization of setup requests and
  replies, and polynomial-time computation of the setup loan sizes in unary.
  It does not require a separate bound on the number of calls made by the adversary.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational.Global

open Turing.MultiTapeTM DepWordInterface

variable {n : ℕ} {d : Deployment n} {B : Boundary n} {N N' : Network}

/-- The attached simulator is eligible when the core's supported control replies
are polynomially bounded and its encoded state respects a polynomial threshold.
The source profile may impose additional admission conditions. -/
theorem Profile.Eligible.attach {p : Profile d B N} {v : RoutedPort B N'} {A : Adversary d B N}
    {D : Adversary d (dummyBoundary p.network) N'} (ha : p.Eligible A)
    (hn : d.port.words.UniformNormalization) (hc : HasLendCard n d.port.words d.port.card)
    (core : DepQPTCertificate (Adversary.routed D) (v.words.sum d.port.words) p.network.words
      (lendSum v.lend d.port.lend) p.network.lend)
    (size : PPTParam n → ℕ) (hsize : PolyBounded (fun p => (encPPTParam n p).length) size)
    (hs : core.StateThreshold size)
    (hr : QMachine.IsDepReplyBounded (Adversary.routed D) (v.words.sum d.port.words)
      p.network.words (lendSum v.lend d.port.lend)) :
    (Profile.all v).Eligible (compSim D A) := by
  obtain ⟨a⟩ := ha.1
  refine ⟨?_, trivial⟩
  have he : Adversary.routed (compSim D A) =
      fun k C => (Adversary.routed A k C).comp (Adversary.routed D k C).passRight :=
    funext fun k => funext fun C => Quantum.GlobalPort.routeAccess_compSim (A k) (D k) k C
  rw [Adversary.IsQPT, he]
  refine ⟨a.compOfBoundedState (core.passRight hn hc) (hr.passRight hn) size hsize ?_⟩
  rintro param (j | g) pos st out hout
  · exact hs param j pos st out hout
  · erw [QMachine.passRight_handle_inr, qLowerWith_map] at hout
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
    exact le_max_right _ _

end Cslib.Crypto.Protocols.UC.Quantum.Computational.Global
