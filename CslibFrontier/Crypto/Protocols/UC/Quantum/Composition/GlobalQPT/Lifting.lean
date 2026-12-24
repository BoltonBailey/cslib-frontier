/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Testing
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentComp
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Certificate
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Lowering
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.QPT.Handler
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Lifting a child simulator under authenticated setup

A simulator for the child receives only child requests. The lifted simulator also
accepts party and network requests for the outer protocol, which it forwards without
changing the simulator state. Shared setup calls keep their authenticated origins.

* `LiveQPT.liftCore` adapts the child simulator to the composite dummy boundary.
* `LiveQPT.exists_liftCore_cert` transports a strict-QPT certificate with the same
  state threshold. In particular, a polynomial bound on that threshold still applies.
* `LiveQPT.liftCore_replyBounded` transports a polynomial bound on supported child
  simulator replies to the lifted controller without a constant width bound on replies.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Probability Turing.MultiTapeTM DepWordInterface Computational
open Cslib.Crypto.Protocols.UC.GlobalPort

variable {n : ℕ} {In Out SubIn SubOut NQ NR Q R Q' R' : Type}
  {d : Global.Deployment n} {y : FixedPort (Fin n × SubIn) (Option SubOut)} {a : FixedPort Q R}

variable (E : ∀ k, Set (d.position k)) (x : FixedPort (Fin n × In) (Option Out))
  (m : FixedPort NQ NR) (b : FixedPort Q' R')
  (D : Global.Adversary d (y.boundary a) (Network.const b.wires R'))

/-- Lift the child simulator to the outer reservation and routed network.
The child retains its original setup permissions. -/
abbrev liftCore :
    Global.Adversary (reserve d E) (x.boundary (m.sum (y.sum a)))
      (Network.const (m.sum (y.sum b)).wires (NR ⊕ RoutedNetR SubOut R')) :=
  fun k => Live.lifted (E k) x.wires m.wires Out NR (D k)

private theorem routed_liftCore :
    Global.Adversary.routed (liftCore E x m b D) =
      fun k C => Live.controller (x.wires k) (m.wires k) Out NR
        (Stamped (d.position k) (d.lend k k)) (Stamped (d.position k) (d.reply k))
        id (Global.Adversary.routed D k C) := by
  funext k C
  exact (Live.routeAccess_lifted (E k) x.wires m.wires Out NR (D k) k C).trans
    (Live.controller_bindRight (x.wires k) (m.wires k) Out NR
      (Stamped (d.position k) (d.lend k k)) (Stamped (d.position k) (d.reply k))
      id (install (access (d.held k) (d.owner k) C)) ((D k).machine k C)).symm

/-- Lift the child's controller and preserve its state length threshold for every
supported transition. The target child port must decode the empty reply as rejection.
The outer loan count must be efficient on the source port. -/
theorem exists_liftCore_cert
    (cert : DepQPTCertificate (Global.Adversary.routed D)
      ((y.routed a b).words.sum d.port.words) (y.routed a a).words
      (lendSum (y.routed a b).lend d.port.lend) (y.routed a a).lend)
    {size : PPTParam n → ℕ} (hs : cert.StateThreshold size)
    (hz : (y.sum b).word.replyDecoder.decode [] = .inl none)
    (hc : HasLendCard n (.const (WordInterface.net (x.sum (m.sum (y.sum a))).word))
      (x.sum (m.sum (y.sum a))).count) :
    let original := m.sum (y.sum a)
    let target := x.routed original (m.sum (y.sum b))
    let source := x.routed original original
    ∃ lifted : DepQPTCertificate (Global.Adversary.routed (liftCore E x m b D))
      (target.words.sum d.port.words) source.words
      (lendSum target.lend d.port.lend) source.lend,
      lifted.StateThreshold size := by
  suffices h : (liftCert x.word m.word x.lend m.lend cert hz hc).StateThreshold size by
    rw [routed_liftCore]
    exact ⟨_, h⟩
  rintro p (q | q | j) pos s out h
  all_goals rw [liftCert_codec]
  case inr.inr =>
    simp only [Live.controller, StateT.run, qLowerWith_map] at h
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    have he := lower_child x.word m.word (y.sum b).word x.lend m.lend (y.sum b).lend
      (iG := d.port.words) (lG := d.port.lend) hz p.secParam pos p.replyBound
      (((Global.Adversary.routed D p.secParam p.corrupted).handle j).run s)
    exact hs p j pos s r (ProbOracleComp.support_simulate_subset _ _ (he ▸ hr))
  all_goals
    simp only [Live.controller, StateT.run, StateT.lift, bind_pure_comp, qLowerWith_map] at h
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    exact le_max_right _ _

/-- Lifting a child simulator preserves a polynomial bound on supported replies. Child
replies gain two routing tags, and forwarded outer party or network replies are normalized
after truncation to `p.replyBound` (or replaced by a fixed party refusal). -/
theorem liftCore_replyBounded
    (hD : QMachine.IsDepReplyBounded (Global.Adversary.routed D)
      ((y.routed a b).words.sum d.port.words) (y.routed a a).words
      (lendSum (y.routed a b).lend d.port.lend))
    (hz : (y.sum b).word.replyDecoder.decode [] = .inl none) :
    let original := m.sum (y.sum a)
    let target := x.routed original (m.sum (y.sum b))
    let source := x.routed original original
    QMachine.IsDepReplyBounded (Global.Adversary.routed (liftCore E x m b D))
      (target.words.sum d.port.words) source.words
      (lendSum target.lend d.port.lend) := by
  rw [routed_liftCore]
  obtain ⟨g, hg, hb⟩ := hD
  obtain ⟨f, hf, hr⟩ := ReplacementQPT.exists_outerNorm_take_bound x.word m.word (y.sum a).word
  refine ⟨fun p => g p + 2 + f p, (hg.add (.const _)).add hf, fun p q pos s out hout => ?_⟩
  rcases q with qp | qm | j
  case inr.inr =>
    have hlow := (qLowerWith_map (((DepWordInterface.const (WordInterface.net
        (x.word.sum (m.word.sum (y.sum b).word)))).sum d.port.words).atParam p.secParam)
        (lendSum (lendSum x.lend (lendSum m.lend (y.sum b).lend)) d.port.lend p.secParam)
        pos p.replyBound
        (fun r : RoutedNetR SubOut R × (Global.Adversary.routed D p.secParam p.corrupted).State =>
          ((Sum.inr (Sum.inr r.1) : RoutedNetR Out (NR ⊕ RoutedNetR SubOut R)), r.2)) _).trans
      (congrArg _ (lower_child x.word m.word (y.sum b).word x.lend m.lend (y.sum b).lend
        (iG := d.port.words) (lG := d.port.lend) hz p.secParam pos p.replyBound
        (((Global.Adversary.routed D p.secParam p.corrupted).handle j).run s)))
    obtain ⟨r, hr', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (hlow ▸ hout)
    have ht := hb p j pos s r (ProbOracleComp.support_simulate_subset _ _ hr')
    exact (Nat.succ_le_succ (Nat.succ_le_succ ht)).trans (Nat.le_add_right _ _)
  all_goals
    have hlow := qLowerWith_run_lift_map_query_inr
      (((x.routed (m.sum (y.sum a)) (m.sum (y.sum b))).words.sum d.port.words).atParam p.secParam)
      (lendSum (x.routed (m.sum (y.sum a)) (m.sum (y.sum b))).lend d.port.lend p.secParam)
      pos p.replyBound (by first | exact .inl (.inl qp) | exact .inl (.inr (.inl qm)))
      Function.Embedding.inr (outerReply (OuterR₁ := RoutedNetR SubOut R)) s
    obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (hlow ▸ hout)
    exact (congrArg List.length (ReplacementQPT.reply_outerReply x.word m.word
      (b := (y.sum b).word) (w.take p.replyBound))).trans_le
      ((hr p w).trans (Nat.le_add_left _ _))

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
