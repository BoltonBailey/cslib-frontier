/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Machines
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.HybridWord
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.Simulate
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# The quantum hybrid wrapper with a global setup

The outer protocol imports both the child's party port and a setup. Wrapping it exposes
the child's network next to the original network. The wrapper uses fixed word ports for
the parties and networks. The setup may depend on the security parameter. Its request
map in `Live.wrap` is `id`, so the caller supplies the outer protocol with its setup view
already in place.

## Main definitions

* `LiveQPT.wrapCert` preserves uniform strict QPT when the child network has an efficient
  lending count. It uses the same word handler as `QHybridProtocol.IsQPT.hybridWrap`.

## Main results

* `LiveQPT.wrap_replyBounded` preserves a polynomial bound on supported exported replies,
  bounding forwarded child-network replies by normalization after truncation to
  `PPTParam.replyBound`.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift Hybrid
open scoped Cslib.OracleSpec

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type} {O : ℕ → Type}
  {LS : ℕ → Fin n × SubIn → Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {LNQ : ℕ → RoutedNetQ n SubIn NQ → Type}
  {G : ℕ → Type} {LG GS : (k : ℕ) → G k → Type}
  {cG : (k : ℕ) → G k → ℕ} {lG : ∀ k x, LG k x ≃ Fin (cG k x)}
  {iG : DepWordInterface GS}
  {ρ : ∀ k, Finset (Fin n) → QMachine (O k) (Sum.elim (LS k) (LG k))
    (partySpec n SubIn SubOut ⊕ₒ GS k) (Sum.elim (LP k) (LN k))
    (protocolSpec n In Out NetQ NetR)}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
  {cardS : ℕ → Fin n × SubIn → ℕ} {lendS : ∀ κ x, LS κ x ≃ Fin (cardS κ x)}
  {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
  {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
  {cardNQ : ℕ → RoutedNetQ n SubIn NQ → ℕ}

private abbrev tags {J : Type} : Unit ⊕ J → (Unit ⊕ Unit) ⊕ J :=
  Sum.map Sum.inl id

private theorem lower_feed {V α : Type} (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (nq : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))
    (lendS : ∀ κ x, LS κ x ≃ Fin (cardS κ x))
    (lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q)) (κ : ℕ) (pos : WirePos V) (cap : ℕ)
    (prog : ProbOracleComp (QPorts V (Sum.elim (LS κ) (LG κ))
      (partySpec n SubIn SubOut ⊕ₒ GS κ)) α) :
    qLowerWith (((DepWordInterface.const (WordInterface.protocol subParty nq)).sum iG).atParam κ)
        (lendSum (lendSum lendS lendNQ) lG κ) pos cap
        (ProbOracleComp.simulate (Live.feed (LNQ κ) NR (LG κ) (GS κ) id) prog) =
      ProbOracleComp.simulate (importWord tags cap)
        (qLowerWith (((DepWordInterface.const (WordInterface.net subParty)).sum iG).atParam κ)
          (lendSum lendS lG κ) pos cap prog) := by
  refine ProbOracleComp.simulate_simulate_congr _ _ _ _ prog fun q => ?_
  rcases q with op | ⟨r | g, e⟩
  · simp only [Live.feed, qLowerQuery, ProbOracleComp.simulate_query]
    exact (simulate_lowerOp_of_remap (importWord (tags (J := iG.Channel)) cap)
      id (List.take 1) (fun _ _ => rfl) (fun w => by simp) pos pos (fun _ => rfl) op).symm
  all_goals
    simp only [Live.feed, qLowerQuery, ProbOracleComp.simulate_query, Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun w => ?_)
    simp only [List.take_take, min_self]
    rfl

variable (cert : DepQPTCertificate (LE := fun κ => Sum.elim (LP κ) (LN κ)) ρ
    ((DepWordInterface.const (WordInterface.net subParty)).sum iG)
    (.const (WordInterface.protocol party net)) (lendSum lendS lG) (lendSum lendP lendN))
    (nq : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))
    (lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q))

private abbrev step (p : PPTParam n) (ch : Unit ⊕ Unit) (w s : List Bool) :=
  qWordHandleDep
    (LI := fun κ => Sum.elim (Sum.elim (LS κ) (LNQ κ)) (LG κ))
    (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)))
    (fun κ C => Live.wrap (LNQ κ) NR (LG κ) (GS κ) id (ρ κ C))
    ((DepWordInterface.const (WordInterface.protocol subParty nq)).sum iG)
    (.const (WordInterface.protocol party (WordPort.sum net nq)))
    (lendSum (lendSum lendS lendNQ) lG) (lendSum lendP (lendSum lendN lendNQ))
    cert.own cert.codec p (ch, w) s

private theorem step_network (p : PPTParam n) (w s : List Bool) :
    let q : Fin n × In ⊕ NetQ ⊕ RoutedNetQ n SubIn NQ :=
      .inr (if w.headD false then .inr (nq.queryDecoder.decode w.tail)
        else .inl (net.queryDecoder.decode w.tail))
    step cert nq lendNQ p (.inr ()) w s =
      (fun r => ((WordInterface.protocol party (net.sum nq)).reply q r.1,
        (cert.codec p.secParam p.corrupted).enc r.2)) <$>
      qLowerWith (((DepWordInterface.const (WordInterface.protocol subParty nq)).sum iG).atParam
        p.secParam) (lendSum (lendSum lendS lendNQ) lG p.secParam)
        (WirePos.frame (cert.own p.secParam)
          (Sum.elim (cardP p.secParam) (Sum.elim (cardN p.secParam) (cardNQ p.secParam)) q)
          (lendSum lendP (lendSum lendN lendNQ) p.secParam q)) p.replyBound
        (((Live.wrap (LNQ p.secParam) NR (LG p.secParam) (GS p.secParam) id
          (ρ p.secParam p.corrupted)).handle q).run
            ((cert.codec p.secParam p.corrupted).decode s)) := by rfl

private theorem step_eq (p : PPTParam n) (ch : Unit ⊕ Unit) (w s : List Bool) :
    step cert nq lendNQ p ch w s =
      wrapWord cert nq tags (.inl (.inr ())) cardNQ p ch w s := by
  rcases ch with ⟨⟩ | ⟨⟩
  · rw [wrapWord_party cert nq tags (.inl (.inr ())) cardNQ p w s]
    refine (congrArg _ (lower_feed subParty nq lendS lendNQ (lG := lG) (iG := iG)
      p.secParam _ p.replyBound _)).trans (ProbOracleComp.simulate_map _ _ _).symm
  simp only [step_network cert nq lendNQ p w s]
  cases hb : w.headD false
  · rw [ite_eq_right Bool.false_ne_true,
      wrapWord_network cert nq tags (.inl (.inr ())) cardNQ p w s hb]
    simp only [Live.wrap, StateT.run, qLowerWith_map, Functor.map_map]
    refine (congrArg _ (lower_feed subParty nq lendS lendNQ (lG := lG) (iG := iG)
      p.secParam _ p.replyBound _)).trans ?_
    simp only [qWordHandleDep, qWordHandle, ProbOracleComp.simulate_map, Functor.map_map]
    rfl
  · rw [ite_eq_left (rfl : true = true),
      wrapWord_forward cert nq tags (.inl (.inr ())) cardNQ p w s hb]
    refine (congrArg _ (qLowerWith_run_lift_map_query_inr _ _ _ _ _ _ _ _)).trans ?_
    simp only [Functor.map_map, lendSum, Sum.elim_inr, Sum.elim_inl, qpt_simps]
    rfl

/-- A strict QPT outer protocol with setup access can forward the routed child network.
Setup requests keep their channel and ordered lent wires. -/
def wrapCert (hcard : HasLendCard n (.const (WordInterface.net nq)) cardNQ) :
    DepQPTCertificate
      (LI := fun κ => Sum.elim (Sum.elim (LS κ) (LNQ κ)) (LG κ))
      (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)))
      (fun κ C => Live.wrap (LNQ κ) NR (LG κ) (GS κ) id (ρ κ C))
      ((DepWordInterface.const (WordInterface.protocol subParty nq)).sum iG)
      (.const (WordInterface.protocol party (WordPort.sum net nq)))
      (lendSum (lendSum lendS lendNQ) lG) (lendSum lendP (lendSum lendN lendNQ)) where
  codec := cert.codec
  own := cert.own
  init := cert.init
  handle := (wrapWord_ppt cert nq tags (.inl (.inr ())) hcard).of_eq
    (fun x => (step_eq cert nq lendNQ x.1 x.2.1.1 x.2.1.2 x.2.2).symm)
  normalize := cert.normalize
  lendCard := HasLendCard.hybridWrap cert.lendCard hcard
  growth := fun p w => cert.growth p w + cert.growth p w.tail
  growth_poly := by growth_poly [cert.growth_poly, List.length_tail]
  preserve := by
    rintro p ⟨ch, w⟩ s result hresult
    change result ∈ OracleComp.support (step cert nq lendNQ p ch w
      ((cert.codec p.secParam p.corrupted).enc s)) at hresult
    rw [step_eq cert nq lendNQ p ch w] at hresult
    exact wrapWord_preserve cert nq tags (.inl (.inr ())) cardNQ p ch w s result hresult
  elementary := by
    rintro κ C (x | x | q) s
    case inr.inr =>
      simp only [Live.wrap, StateT.run, StateT.lift, bind_pure_comp]
      refine (OracleComp.queriesSatisfy_map_iff _ _).mpr ?_
      exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
        (OracleComp.QueriesSatisfy.query trivial)
    case' inr.inl => simp only [Live.wrap, StateT.run, OracleComp.queriesSatisfy_map_iff]
    all_goals
      refine queriesSatisfy_simulate_forward (handler := Live.feed (LNQ κ) NR (LG κ) (GS κ) id)
        ?_ (fun _ => rfl) ?_
      · first | exact cert.elementary κ C (.inl x) s | exact cert.elementary κ C (.inr x) s
      · rintro (x | x) e <;> exact ProbOracleComp.QueriesSatisfy.query trivial

/-- Wrapping preserves a polynomial bound on supported exported replies. Original
network replies gain one tag bit, and forwarded child-network replies are normalized
after truncation to `p.replyBound`. -/
theorem wrap_replyBounded
    (nq : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))
    (lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q))
    (h : QMachine.IsDepReplyBounded (L := fun κ => Sum.elim (LP κ) (LN κ)) ρ
      ((DepWordInterface.const (WordInterface.net subParty)).sum iG)
      (.const (WordInterface.protocol party net)) (lendSum lendS lG)) :
    QMachine.IsDepReplyBounded
      (LI := fun κ => Sum.elim (Sum.elim (LS κ) (LNQ κ)) (LG κ))
      (L := fun κ => Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)))
      (fun κ C => Live.wrap (LNQ κ) NR (LG κ) (GS κ) id (ρ κ C))
      ((DepWordInterface.const (WordInterface.protocol subParty nq)).sum iG)
      (.const (WordInterface.protocol party (WordPort.sum net nq)))
      (lendSum (lendSum lendS lendNQ) lG) := by
  obtain ⟨g, hg, hb⟩ := h
  obtain ⟨f, hf, hu⟩ :=
    (UniformNormalization.const (WordInterface.net nq)).exists_reply_take_bound n
  refine ⟨fun p => g p + f p + 1, (hg.add hf).add (.const _), fun p q pos s x hx => ?_⟩
  rcases q with t | y | j
  · have hx' := lower_feed subParty nq lendS lendNQ (lG := lG) (iG := iG)
      p.secParam pos p.replyBound (((ρ p.secParam p.corrupted).handle (.inl t)).run s) ▸ hx
    exact (hb p (.inl t) pos s x (ProbOracleComp.support_simulate_subset _ _ hx')).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · have hlow := (qLowerWith_map (((DepWordInterface.const (WordInterface.protocol subParty nq)).sum
        iG).atParam p.secParam) (lendSum (lendSum lendS lendNQ) lG p.secParam) pos p.replyBound
        (fun v : NetR × (ρ p.secParam p.corrupted).State =>
          ((Sum.inl v.1 : NetR ⊕ RoutedNetR SubOut NR), v.2)) _).trans
      (congrArg _ (lower_feed subParty nq lendS lendNQ (lG := lG) (iG := iG)
        p.secParam pos p.replyBound (((ρ p.secParam p.corrupted).handle (.inr y)).run s)))
    obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (hlow ▸ hx)
    have h1 := hb p (.inr y) pos s v (ProbOracleComp.support_simulate_subset _ _ hv)
    exact Nat.succ_le_succ (h1.trans (Nat.le_add_right _ _))
  · have hlow := qLowerWith_run_lift_map_query_inr
      (((DepWordInterface.const (WordInterface.protocol subParty nq)).sum iG).atParam p.secParam)
      (lendSum (lendSum lendS lendNQ) lG p.secParam) pos p.replyBound
      (.inl (.inr j)) Function.Embedding.inr
      (Sum.inr : RoutedNetR SubOut NR → NetR ⊕ RoutedNetR SubOut NR) s
    obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (hlow ▸ hx)
    exact Nat.succ_le_succ ((hu p j v).trans (Nat.le_add_left _ _))

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
