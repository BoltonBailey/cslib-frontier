/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.ComputationalDummy
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalDummyCertificate
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.Simulate

/-!
# Admission of the forwarding adversary with an authenticated setup

The dummy forwards each control request to the routed network, lending the same
wires in the same order. Stamping its setup calls has no effect because it makes none.
Its controller uses the local forwarder with every imported channel tagged on the left.

## Main results

* `exists_dummyCertificate` gives a strict-QPT certificate with zero encoded state length.
* `dummyAdversary_replyBounded` bounds supported dummy replies by a polynomial in the
  encoded parameter (including `PPTParam.replyBound`) via uniform reply normalization.
* `Profile.eligible_all_dummy` admits the dummy under `Profile.all`, so an emulation
  hypothesis can be applied to it. Only the routed network needs polynomial-time
  normalization of requests and replies and polynomial-time unary loan counts.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational.Global

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

variable {n : ℕ}

section Imports

variable {O ιI ιE ιG : ℕ → Type}
  {LI I : ∀ k, ιI k → Type} {LE E : ∀ k, ιE k → Type} {LG G : ∀ k, ιG k → Type}
  {M : ∀ k, Finset (Fin n) → QMachine (O k) (LI k) (I k) (LE k) (E k)}
  {i : DepWordInterface I} {e : DepWordInterface E} {g : DepWordInterface G}
  {ci : ∀ k, ιI k → ℕ} {li : ∀ k q, LI k q ≃ Fin (ci k q)}
  {ce : ∀ k, ιE k → ℕ} {le : ∀ k q, LE k q ≃ Fin (ce k q)}
  {cg : ∀ k, ιG k → ℕ} {lg : ∀ k q, LG k q ≃ Fin (cg k q)}

-- Relabel imports without adding any new behavior to the handler.
private theorem left_word (cert : DepQPTCertificate M i e li le) (p : PPTParam n)
    (req : e.Channel × List Bool) (s : List Bool) :
    qWordHandleDep (fun k C => GlobalPort.bindPort (Sum.elim (LI k) (LG k)) (I k ⊕ₒ G k)
      Sum.inl (M k C)) (i.sum g) e (lendSum li lg) le cert.own cert.codec p req s =
      ProbOracleComp.simulate (importWord (Sum.inl : i.Channel → i.Channel ⊕ g.Channel)
        p.replyBound) (qWordHandleDep M i e li le cert.own cert.codec p req s) := by
  simp only [qWordHandleDep, qWordHandle, GlobalPort.bindPort, GlobalPort.simulatePorts, StateT.run]
  erw [ProbOracleComp.simulate_map]
  congr 1
  refine ProbOracleComp.simulate_simulate_congr _ _ _ _ _ fun q => ?_
  rcases q with op | ⟨r, w⟩
  · simp only [GlobalPort.reindex, qLowerQuery, ProbOracleComp.simulate_query]
    exact (simulate_lowerOp_of_remap
      (importWord (Sum.inl : i.Channel → i.Channel ⊕ g.Channel) p.replyBound)
      id (List.take 1) (fun _ _ => rfl) (fun w => by simp) _ _ (fun _ => rfl) op).symm
  · simp only [GlobalPort.reindex, qLowerQuery, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_map, importWord, Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun v => ?_)
    simp only [List.take_take, min_self]
    rfl

private noncomputable def leftCertificate (cert : DepQPTCertificate M i e li le) :
    DepQPTCertificate (fun k C => GlobalPort.bindPort (Sum.elim (LI k) (LG k)) (I k ⊕ₒ G k)
      Sum.inl (M k C)) (i.sum g) e (lendSum li lg) le where
  own := cert.own
  codec := cert.codec
  init := cert.init
  normalize := cert.normalize
  lendCard := cert.lendCard
  growth := cert.growth
  growth_poly := cert.growth_poly
  handle := by
    refine (cert.handle.isOraclePPTOn_simulate
      (operationEncoding := encFinite (DeviceOperation ⊕ i.Channel))
      (handler := fun x : Input n e.Channel =>
        importWord (Sum.inl : i.Channel → i.Channel ⊕ g.Channel) x.1.replyBound)
      ComputableInPolyTime.id' (importWord_ppt Sum.inl cap_ppt)).of_eq ?_
    exact fun x => (left_word (g := g) (lg := lg) cert x.1 x.2.1 x.2.2).symm
  preserve := by
    intro p req s out hs
    erw [left_word] at hs
    exact cert.preserve p req s out (ProbOracleComp.support_simulate_subset _ _ hs)
  elementary := by
    intro k C q s
    refine ProbOracleComp.QueriesSatisfy.simulate
      (handler := GlobalPort.reindex (Sum.elim (LI k) (LG k)) (I k ⊕ₒ G k) Sum.inl)
      (cert.elementary k C q s) ?_
    rintro (op | ⟨r, w⟩) hq
    · erw [GlobalPort.reindex]
      rcases op with ⟨_, _, _ | _⟩ <;> exact ProbOracleComp.QueriesSatisfy.query hq
    · erw [GlobalPort.reindex]
      exact ProbOracleComp.QueriesSatisfy.query trivial

end Imports

variable {d : Deployment n} {B : Boundary n} {N : Network}

open Cslib.Crypto.Protocols.UC.GlobalPort

private theorem routed_dummy (d : Deployment n) (w : RoutedPort B N) :
    Adversary.routed (dummyAdversary (d := d) w) = fun k (_ : Finset (Fin n)) =>
      let L := Sum.elim (B.partyLend k k) (N.lend k k)
      let S := netSpec (RoutedNetQ n (B.input k) (N.query k)) (RoutedNetR (B.output k) (N.reply k))
      GlobalPort.bindPort (Sum.elim L (Stamped (d.position k) (d.lend k k)))
        (S ⊕ₒ Stamped (d.position k) (d.reply k)) Sum.inl (QMachine.forward L S) := by
  funext k C
  refine congrArg (QMachine.mk Unit (pure ())) (funext fun q => funext fun s => ?_)
  simp only [dummyAdversary, GlobalPort.dummy, QMachine.forward, StateT.run, StateT.lift]
  erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]

/-- The dummy admits a strict-QPT certificate with encoded state length equal to zero
for every parameter, corruption set and state. The unused setup port is unrestricted. -/
theorem exists_dummyCertificate (w : RoutedPort B N)
    (hnorm : w.words.UniformNormalization) (hcard : HasLendCard n w.words w.card) :
    ∃ cert : DepQPTCertificate (Adversary.routed (dummyAdversary (d := d) w))
      (w.words.sum d.port.words) w.words (lendSum w.lend d.port.lend) w.lend,
      ∀ k C s, ((cert.codec k C).enc s).length = 0 := by
  rw [routed_dummy]
  obtain ⟨c, _, h⟩ := exists_forwardCertificate (lend := w.lend) hnorm hcard
  exact ⟨leftCertificate (g := d.port.words) (lg := d.port.lend) c, h⟩

/-- The authenticated dummy returns a normalized prefix of the incoming network word, so
its supported replies have length polynomial in the encoded parameter (including
`p.replyBound`), without any constant bound on the reply type. -/
theorem dummyAdversary_replyBounded (w : RoutedPort B N)
    (hnorm : w.words.UniformNormalization) :
    QMachine.IsDepReplyBounded (Adversary.routed (dummyAdversary (d := d) w))
      (w.words.sum d.port.words) w.words (lendSum w.lend d.port.lend) := by
  rw [routed_dummy]
  obtain ⟨bound, hpoly, fits⟩ := hnorm.exists_reply_take_bound n
  refine ⟨bound, hpoly, fun p q pos s x hx => ?_⟩
  let L := Sum.elim (B.partyLend p.secParam p.secParam) (N.lend p.secParam p.secParam)
  let S := netSpec (RoutedNetQ n (B.input p.secParam) (N.query p.secParam))
    (RoutedNetR (B.output p.secParam) (N.reply p.secParam))
  have hrun : (((QMachine.forward L S).handle q).run s) =
      (fun r => (r, s)) <$> ProbOracleComp.query (spec := QPorts (Empty ⊕ L q) L S)
        (.inr ⟨q, Function.Embedding.inr⟩) :=
    (StateT.run_lift _ _).trans (bind_pure_comp _ _)
  have hlow := (congrArg (qLowerWith ((w.words.sum d.port.words).atParam p.secParam)
        (lendSum w.lend d.port.lend p.secParam) pos p.replyBound)
      ((congrArg (ProbOracleComp.simulate (GlobalPort.reindex
        (Sum.elim L (Stamped (d.position p.secParam) (d.lend p.secParam p.secParam)))
        (S ⊕ₒ Stamped (d.position p.secParam) (d.reply p.secParam)) Sum.inl)) hrun).trans
        ((ProbOracleComp.simulate_map _ _ _).trans
          (congrArg _ (ProbOracleComp.simulate_query _ _))))).trans
      (qLowerWith_map_query_inr ((w.words.sum d.port.words).atParam p.secParam)
        (lendSum w.lend d.port.lend p.secParam) pos p.replyBound
        (.inl q) Function.Embedding.inr (fun r => (r, s)))
  obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (hlow ▸ hx)
  exact fits p q v

/-- The authenticated dummy is eligible under `Profile.all` given only efficient network
normalization and unary loan counts. No bound on the network reply width is required. -/
theorem Profile.eligible_all_dummy (w : RoutedPort B N)
    (hnorm : w.words.UniformNormalization) (hcard : HasLendCard n w.words w.card) :
    (Profile.all (d := d) (B := dummyBoundary w) w).Eligible (dummyAdversary w) :=
  let ⟨cert, _⟩ := exists_dummyCertificate (d := d) w hnorm hcard
  ⟨⟨cert⟩, trivial⟩

end Cslib.Crypto.Protocols.UC.Quantum.Computational.Global
