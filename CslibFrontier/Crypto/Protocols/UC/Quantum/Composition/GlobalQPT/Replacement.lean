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
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.DummyQPT
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert

/-!
# Quantum replacement from a child dummy comparison

The caller and the child reserve disjoint positions in one authenticated setup.
Replacing the child can change the network. Both deployments expose the same
party interface and external control port. The tester can start with quantum
advice depending on its classical input. The comparison holds for every family
of polynomial-length auxiliary words.

## Main definitions

* `CallerFamily.deploy` connects the caller to a child on the chosen network.

## Main results

* `CallerFamily.compose_dummy` gives computational emulation against every admitted
  outer adversary. It requires one certified child simulator that works for every
  admitted test against the child dummy. The caller supplies this simulator directly.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT.CallerFamily

open Cslib.Quantum Turing.MultiTapeTM DepWordInterface Computational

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

/-- Replace a child given a dummy comparison for a single simulator. The same
simulator must work for every corruption set, admitted tester and auxiliary input.
Its strict-QPT certificate fixes the state encoding. Each supported successor fits
the larger of the original encoded length and a polynomial threshold.

The ideal child port must decode the empty routed reply as rejection. The real
composite's routed replies have a constant width bound, including tags. External
control replies have a separate polynomial width bound. Setup access requires
uniform normalization and efficient computation of wire counts in unary.

The conclusion covers all outer adversaries admitted by `Global.Profile.all` on the given
control presentation. It does not assert that every presentation admits one. -/
theorem compose_dummy
    (hρ : QMachine.IsDepQPTFamily
      (LE := fun k => Sum.elim (x.wires k) (m.wires k)) ρ.stamped
      ((DepWordInterface.const (WordInterface.net y.word)).sum d.port.words)
      (.const (WordInterface.protocol x.word m.word))
      (lendSum y.lend d.port.lend) (lendSum x.lend m.lend))
    (hd : ∀ k, Disjoint (d.held k) (E k))
    (hp : ComputableInPolyTime (fun w => (x.word.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hn : d.port.words.UniformNormalization) (hc : HasLendCard n d.port.words d.port.card)
    (bound : ℕ) (hb : ∀ r, ((x.sum (m.sum (y.sum a))).word.reply r).length ≤ bound)
    {G : Global.Setup d}
    {X : Global.Family d (y.boundary a) (Network.const a.wires R)}
    {F : Global.Family d (y.boundary a) (Network.const b.wires R')}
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
    cert size hsize hcert (.of_length (Polynomial.C bound) ?_) p hcontrol
  · refine ⟨⟨⟨cert⟩, trivial⟩, fun _ _ h => ⟨h.1, trivial⟩, ?_⟩
    intro C Z hZ
    refine (congrArg₂ AdviceClose ?_ ?_).mpr
      (child C (ρ.absorb hd C Z) (ρ.tests_absorb hρ hd hp hn hc hw bound hb hZ))
    · funext k z
      exact Live.exec_deploy_dummy (hd k) (G k) (ρ.prog k) (X.protocol k) C (Z k) k z
    · funext k z
      exact Live.exec_deploy_lifted (hd k) (G k) (ρ.prog k) (F.protocol k) (D k) C (Z k) k z
  · intro k q v
    rw [Polynomial.eval_C]
    exact hb v

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT.CallerFamily
end
