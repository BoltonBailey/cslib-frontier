/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Testing
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentComp
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Lifting
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.DummyCertificate
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.DummyQPT
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert

/-!
# Computational quantum composition with one authenticated setup

The caller and the child reserve disjoint positions in one authenticated setup.
Replacing the child can change the network. Both deployments expose the same
party interface and external control port. The tester can start with quantum
advice depending on its classical input. The comparison holds for every family
of polynomial-length auxiliary words.

## Main definitions

* `childProfile` requires a polynomial reply bound and a polynomial state threshold on
  the child adversary and simulator.
* `CallerFamily.deploy` connects the caller to a child on the chosen network.

## Main results

* `CallerFamily.compose_dummy` takes one certified simulator that works for every
  admitted test against the child dummy.
* `CallerFamily.compose` selects that simulator from child emulation. It concludes
  emulation against every admitted outer adversary. Neither outer profile imposes
  the state threshold, so the conclusion alone does not justify another level of nesting.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Turing.MultiTapeTM DepWordInterface Computational

/-- Keep the testers of `Global.Profile.all`. Require a polynomial bound on supported
exported replies and a strict-QPT certificate whose state encoding admits a polynomial
threshold. Each supported transition stays at or below the threshold or does not increase
the encoded state length. -/
@[expose] def childProfile {n : ℕ} {B : Boundary n} {N : Network}
    (d : Global.Deployment n) (w : RoutedPort B N) : Global.Profile d B N where
  network := w
  adversary A :=
    QMachine.IsDepReplyBounded (Global.Adversary.routed A)
      (w.words.sum d.port.words) B.control.words (lendSum w.lend d.port.lend) ∧
    ∃ cert : DepQPTCertificate (Global.Adversary.routed A)
      (w.words.sum d.port.words) B.control.words (lendSum w.lend d.port.lend) B.control.lend,
    ∃ size : PPTParam n → ℕ, PolyBounded (fun p => (encPPTParam n p).length) size ∧
      cert.StateThreshold size
  tester _ _ _ := True

namespace CallerFamily

variable {n : ℕ} {In Out SubIn SubOut NQ NR Q R Q' R' : Type}
  {d : Global.Deployment n} {E : ∀ k, Set (d.position k)}
  {x : FixedPort (Fin n × In) (Option Out)} {y : FixedPort (Fin n × SubIn) (Option SubOut)}
  {m : FixedPort NQ NR} {a : FixedPort Q R} {b : FixedPort Q' R'}
  (ρ : CallerFamily d E x y m)
  (u : Network) (w : Presentation (fun k => u.lend k k) (fun k => netSpec (u.query k) (u.reply k)))

/-- Deploy the caller with a child on network `b`. The child retains its party
and setup interfaces. The composite network accepts outer requests and routed
child requests. External control uses the supplied family of presentations. -/
abbrev deploy (b : FixedPort Q' R')
    (X : Global.Family d (y.boundary a) (Network.const b.wires R')) :
    Global.Family (reserve d E) (Boundary.withControl (L := u.lend) x.word x.lend w)
      (Network.const (m.sum (y.sum b)).wires (NR ⊕ RoutedNetR SubOut R')) where
  reg k j := ρ.reg k j ⊕ X.reg k j
  protocol k := Live.deploy (ρ.prog k) (X.protocol k)

variable
  (hρ : QMachine.IsDepQPTFamily
    (LE := fun k => Sum.elim (x.wires k) (m.wires k)) ρ.stamped
    ((DepWordInterface.const (WordInterface.net y.word)).sum d.port.words)
    (.const (WordInterface.protocol x.word m.word))
    (lendSum y.lend d.port.lend) (lendSum x.lend m.lend))
  (hρR : QMachine.IsDepReplyBounded
    (L := fun k => Sum.elim (x.wires k) (m.wires k)) ρ.stamped
    ((DepWordInterface.const (WordInterface.net y.word)).sum d.port.words)
    (.const (WordInterface.protocol x.word m.word))
    (lendSum y.lend d.port.lend))
  (hd : ∀ k, Disjoint (d.held k) (E k))
  (hp : ComputableInPolyTime (fun w => (x.word.queryDecoder.decode w).1)
    encBits (encFinite (Fin n)))
  (hn : d.port.words.UniformNormalization) (hc : HasLendCard n d.port.words d.port.card)
  {G : Global.Setup d}
  {X : Global.Family d (y.boundary a) (Network.const a.wires R)}
  {F : Global.Family d (y.boundary a) (Network.const b.wires R')}

include hρ hρR hd hp hn hc

/-- Replace a child given a dummy comparison for a single simulator. The same
simulator must work for every corruption set, admitted tester and auxiliary input.
Its strict-QPT certificate fixes the state encoding. Each supported successor fits
the larger of the original encoded length and a polynomial threshold, and its
supported replies are polynomially bounded in the encoded activation parameter (`hD`).

The caller is strict QPT with efficient party-index decoding and polynomially bounded
supported replies (`hρR`). Its setup positions are disjoint from the child's. The
certificate gives simulator eligibility and both profiles admit the same testers, so a
separate `Global.Witness` is unnecessary.

The ideal child port must decode the empty routed reply as rejection. No type-wide
constant bound on fixed-port reply encodings is required, so variable-length classical
reply types such as `List Bool` are supported whenever supported replies stay polynomial
in `p`. External control replies have a separate polynomial width bound. Setup access
requires uniform normalization and efficient computation of wire counts in unary.

The conclusion covers all outer adversaries admitted by `Global.Profile.all` on the given
control presentation. It does not assert that every presentation admits one. -/
theorem compose_dummy
    {D : Global.Adversary d (y.boundary a) (Network.const b.wires R')}
    (child : ∀ C Z, (Global.Profile.all (y.routed a a)).Tests
      (Global.dummyAdversary (y.routed a a)) C Z →
      AdviceClose (Global.run G X (Global.dummyAdversary (y.routed a a)) C Z)
        (Global.run G F D C Z))
    (sim : DepQPTCertificate (Global.Adversary.routed D)
      ((y.routed a b).words.sum d.port.words) (y.routed a a).words
      (lendSum (y.routed a b).lend d.port.lend) (y.routed a a).lend)
    (size : PPTParam n → ℕ) (hsize : PolyBounded (fun p => (encPPTParam n p).length) size)
    (hs : sim.StateThreshold size)
    (hD : QMachine.IsDepReplyBounded (Global.Adversary.routed D)
      ((y.routed a b).words.sum d.port.words) (y.routed a a).words
      (lendSum (y.routed a b).lend d.port.lend))
    (hz : (y.sum b).word.replyDecoder.decode [] = .inl none)
    (p : Polynomial ℕ) (hcontrol : ∀ k q r, (w.words.reply k q r).length ≤ p.eval k) :
    let real := m.sum (y.sum a)
    let ideal := m.sum (y.sum b)
    Global.EmulatesOn (d := reserve d E) G
      (Global.Profile.all
        (RoutedPort.withControl (L := u.lend) x.word x.lend w real.word real.lend))
      (Global.Profile.all
        (RoutedPort.withControl (L := u.lend) x.word x.lend w ideal.word ideal.lend))
      (ρ.deploy u w a X) (ρ.deploy u w b F) := by
  have counts : HasLendCard n
      ((DepWordInterface.const (WordInterface.net x.word)).sum
        (.const (WordInterface.net m.word)))
      (fun k => Sum.elim (x.count k) (m.count k)) := hρ.some.lendCard
  have party := counts.of_sum_left
  have hw : HasLendCard n (.const (WordInterface.net (y.sum a).word)) (y.sum a).count :=
    sim.lendCard
  obtain ⟨cert, hcert⟩ := exists_liftCore_cert E x m b D sim hs hz
    (party.netSum (counts.of_sum_right.netSum hw))
  refine Global.EmulatesOn.of_dummy_all (D := liftCore E x m b D) ?_
    (UniformNormalization.const (WordInterface.net x.word)) hn party hc
    cert size hsize hcert (liftCore_replyBounded E x m b D hD hz) p hcontrol
  refine ⟨⟨⟨cert⟩, trivial⟩, fun _ _ h => ⟨h.1, trivial⟩, ?_⟩
  intro C Z hZ
  refine (congrArg₂ AdviceClose ?_ ?_).mpr
    (child C (ρ.absorb hd C Z) (ρ.tests_absorb hρ hρR hd hp hn hc hw hZ))
  · funext k z
    exact Live.exec_deploy_dummy (hd k) (G k) (ρ.prog k) (X.protocol k) C (Z k) k z
  · funext k z
    exact Live.exec_deploy_lifted (hd k) (G k) (ρ.prog k) (F.protocol k) (D k) C (Z k) k z

/-- Replace one child using emulation under `childProfile`. Efficient unary wire
counts on the real routed child port suffice to admit the dummy, whose encoded
state has length zero and whose forwarded replies are bounded via uniform normalization.
The same caller, setup, decoding and reply bounds as in `compose_dummy` suffice for the
outer emulation under `Global.Profile.all`. -/
theorem compose
    (hw : HasLendCard n (.const (WordInterface.net (y.sum a).word)) (y.sum a).count)
    (child : Global.EmulatesOn G (childProfile d (y.routed a a))
      (childProfile d (y.routed a b)) X F)
    (hz : (y.sum b).word.replyDecoder.decode [] = .inl none)
    (p : Polynomial ℕ) (hcontrol : ∀ k q r, (w.words.reply k q r).length ≤ p.eval k) :
    let real := m.sum (y.sum a)
    let ideal := m.sum (y.sum b)
    Global.EmulatesOn (d := reserve d E) G
      (Global.Profile.all
        (RoutedPort.withControl (L := u.lend) x.word x.lend w real.word real.lend))
      (Global.Profile.all
        (RoutedPort.withControl (L := u.lend) x.word x.lend w ideal.word ideal.lend))
      (ρ.deploy u w a X) (ρ.deploy u w b F) := by
  have hnorm : (y.routed a a).words.UniformNormalization :=
    UniformNormalization.const (WordInterface.net (y.sum a).word)
  obtain ⟨dummy, hzero⟩ := Global.exists_dummyCertificate (d := d) (y.routed a a) hnorm hw
  have threshold : dummy.StateThreshold (fun _ => 0) := by
    intro param _ _ _ out _
    exact (hzero param.secParam param.corrupted out.2).le.trans (Nat.zero_le _)
  obtain ⟨D, hD⟩ := child (Global.dummyAdversary (y.routed a a))
    ⟨⟨dummy⟩, Global.dummyAdversary_replyBounded (d := d) (y.routed a a) hnorm,
      dummy, fun _ => 0, PolyBounded.const 0, threshold⟩
  obtain ⟨hDreply, cert, size, hsize, hs⟩ := hD.eligible.2
  exact ρ.compose_dummy u w hρ hρR hd hp hn hc hD.close cert size hsize hs hDreply hz p hcontrol

end CallerFamily
end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
