/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.ComputationalDummy
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.AbsorbQPT
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.AttachQPT

/-!
# Computational dummy theorem for authenticated quantum setup

A witness for the forwarding adversary supplies one core simulator. Given an eligible
adversary, attach that core to it before choosing the corruption set, tester or advice.
Both profiles use `Profile.all`. The required strict-QPT controllers and advice
policy still apply, with no additional admission filters.

## Main results

* `EmulatesOn.of_dummy_all` lifts the witness when supported core activations respect a
  state threshold and a control reply bound. The threshold and bound are polynomial in
  the encoded execution parameter, including the imported reply cap.
* `EmulatesOn.of_dummy_widths` derives both conditions from bounds on all encoded core
  states and all typed replies at the intermediate control interface.

Both results require a polynomial reply width on the external control interface.
The party and setup ports need polynomial-time normalization of requests and replies
and polynomial-time computation of loan sizes in unary.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational.Global

open Turing.MultiTapeTM DepWordInterface

variable {n : ℕ} {d : Deployment n} {B : Boundary n} {N N' : Network}
  {w : RoutedPort B N} {v : RoutedPort B N'} {G : Setup d}
  {X : Family d B N} {F : Family d B N'} {D : Adversary d (dummyBoundary w) N'}

/-- Lift one dummy witness to emulation under `Profile.all`. The party and setup
interfaces must support efficient normalization and loan counts. The external control
interface has polynomial reply width. For the certified core, every supported activation
must respect a reply bound and keep the encoded successor state within the larger of
its original length and a threshold. Both bounds are polynomial in the encoded parameter. -/
theorem EmulatesOn.of_dummy_all
    (child : Witness G (Profile.all (B := dummyBoundary w) w) (Profile.all v)
      (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (hp : B.party.words.UniformNormalization) (hg : d.port.words.UniformNormalization)
    (cp : HasLendCard n B.party.words B.party.card) (cg : HasLendCard n d.port.words d.port.card)
    (cert : DepQPTCertificate (Adversary.routed D) (v.words.sum d.port.words)
      w.words (lendSum v.lend d.port.lend) w.lend)
    (size : PPTParam n → ℕ) (hsize : PolyBounded (fun p => (encPPTParam n p).length) size)
    (hs : cert.StateThreshold size)
    (hr : QMachine.IsDepReplyBounded (Adversary.routed D) (v.words.sum d.port.words)
      w.words (lendSum v.lend d.port.lend))
    (b : Polynomial ℕ)
    (hb : ∀ k q r, (B.control.words.reply k q r).length ≤ b.eval k) :
    EmulatesOn G (Profile.all w) (Profile.all v) X F :=
  .of_dummy child (fun _ ha => ha.attach hg cg cert size hsize hs hr)
    (fun _ ha _ _ hz => hz.absorb ha hp hg cp cg (.of_length b hb))
    (fun _ _ _ _ hz _ => ⟨hz.1, trivial⟩)

/-- Specialize `EmulatesOn.of_dummy_all` to a polynomial width for all encoded states of
the core and polynomial widths for all typed replies of the two control interfaces. -/
theorem EmulatesOn.of_dummy_widths
    (child : Witness G (Profile.all (B := dummyBoundary w) w) (Profile.all v)
      (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (hp : B.party.words.UniformNormalization) (hg : d.port.words.UniformNormalization)
    (cp : HasLendCard n B.party.words B.party.card) (cg : HasLendCard n d.port.words d.port.card)
    (cert : DepQPTCertificate (Adversary.routed D) (v.words.sum d.port.words)
      w.words (lendSum v.lend d.port.lend) w.lend)
    (size : PPTParam n → ℕ) (hsize : PolyBounded (fun p => (encPPTParam n p).length) size)
    (bound : ∀ (p : PPTParam n) s, ((cert.codec p.secParam p.corrupted).enc s).length ≤ size p)
    (middle external : Polynomial ℕ)
    (hm : ∀ k q r, (w.words.reply k q r).length ≤ middle.eval k)
    (he : ∀ k q r, (B.control.words.reply k q r).length ≤ external.eval k) :
    EmulatesOn G (Profile.all w) (Profile.all v) X F :=
  .of_dummy_all child hp hg cp cg cert size hsize
    (fun p _ _ _ out _ => (bound p out.2).trans (le_max_left _ _))
    (.of_length middle hm) external he

end Cslib.Crypto.Protocols.UC.Quantum.Computational.Global
