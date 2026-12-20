/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.HybridWord
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Quantum hybrid wrappers

A hybrid protocol calls the party port of a subroutine. The wrapper exposes the subroutine's
network port alongside its own network port. On a network request, a missing or false first
bit selects the original network. A true bit selects the subroutine. In each case the port
decodes the remaining word. Calls to the original machine relabel its imports and keep the
one-bit limit on device replies. The new branch forwards the normalized request and the
lent wires, reads up to the caller's reply bound and preserves the private state.

`QHybridProtocol.IsQPT.hybridWrap` needs a polynomial-time lending count for the new network
port. It preserves the private register layout and the original state encoding.
`QMachine.IsReplyBounded.hybridWrap` preserves a polynomial bound on reply lengths.
The latter needs a bound on the original replies alone.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift

/-- A strict QPT hybrid protocol has a uniform certificate with the subroutine's party port
as its import interface. -/
@[expose] def QHybridProtocol.IsQPT {n : ℕ} {In Out NetQ NetR SubIn SubOut : Type} {O : ℕ → Type}
    {LS : ℕ → Fin n × SubIn → Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    {cardP : ℕ → Fin n × In → ℕ} (lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x))
    {cardN : ℕ → NetQ → ℕ} (lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q))
    {cardS : ℕ → Fin n × SubIn → ℕ} (lendS : ∀ κ x, LS κ x ≃ Fin (cardS κ x)) : Prop :=
  QMachine.IsQPTFamily (LE := fun κ => Sum.elim (LP κ) (LN κ)) ρ (WordInterface.net subParty)
    (WordInterface.protocol party net) lendS (lendSum lendP lendN)

section

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type} {O : ℕ → Type}
    {LS : ℕ → Fin n × SubIn → Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {LNQ : ℕ → NQ → Type}
    {ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
    {cardS : ℕ → Fin n × SubIn → ℕ} {lendS : ∀ κ x, LS κ x ≃ Fin (cardS κ x)}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    {cardNQ : ℕ → NQ → ℕ}

namespace Hybrid

private theorem lower_liftSub {V α : Type} (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (nq : WordPort NQ NR) (lendS : ∀ κ x, LS κ x ≃ Fin (cardS κ x))
    (lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q)) (κ : ℕ) (pos : WirePos V) (cap : ℕ)
    (prog : ProbOracleComp (QPorts V (LS κ) (partySpec n SubIn SubOut)) α) :
    qLowerWith (WordInterface.protocol subParty nq) (lendSum lendS lendNQ κ) pos cap
        (ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := NR)) prog) =
      ProbOracleComp.simulate (importWord Sum.inl cap)
        (qLowerWith (WordInterface.net subParty) (lendS κ) pos cap prog) := by
  simp only [qLowerWith, ProbOracleComp.simulate_simulate]
  apply congrArg (fun handler => ProbOracleComp.simulate handler prog)
  funext q
  rcases q with op | ⟨r, e⟩
  · simp only [liftSub, qLowerQuery, ProbOracleComp.simulate_query]
    exact (simulate_lowerOp_of_remap (importWord (Sum.inl : Unit → Unit ⊕ Unit) cap)
      id (List.take 1) (fun _ _ => rfl) (fun w => by simp) pos pos (fun _ => rfl) op).symm
  · simp only [liftSub, qLowerQuery, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_map, importWord, Functor.map_map, List.take_take, min_self]
    rfl

private abbrev wrap (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN)
    (LNQ : ℕ → NQ → Type) (κ : ℕ) (C : Finset (Fin n)) :=
  (ρ κ C).hybridWrap (LNQ := LNQ κ) (NQ := NQ) (NR := NR)

variable (cert : QPTCertificate (LE := fun κ => Sum.elim (LP κ) (LN κ)) ρ
      (WordInterface.net subParty) (WordInterface.protocol party net) lendS (lendSum lendP lendN))
    (nq : WordPort NQ NR) (lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q))

private abbrev step (p : PPTParam n) (ch : Unit ⊕ Unit) (w s : List Bool) :=
  qWordHandle (LI := fun κ => Sum.elim (LS κ) (LNQ κ))
    (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)))
    (wrap (NR := NR) ρ LNQ)
    (WordInterface.protocol subParty nq) (WordInterface.protocol party (WordPort.sum net nq))
    (lendSum lendS lendNQ) (lendSum lendP (lendSum lendN lendNQ)) cert.own cert.codec p (ch, w) s

private theorem qLowerWith_hybridWrap_inl (κ cap : ℕ) (C : Finset (Fin n)) (q : Fin n × In)
    (pos : WirePos (O κ ⊕ Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)) (.inl q)))
    (s : (wrap (NR := NR) ρ LNQ κ C).State) :
    qLowerWith (WordInterface.protocol subParty nq) (lendSum lendS lendNQ κ) pos cap
        (((wrap (NR := NR) ρ LNQ κ C).handle (.inl q)).run s) =
      ProbOracleComp.simulate (importWord Sum.inl cap)
        (qLowerWith (WordInterface.net subParty) (lendS κ) pos cap
          (((ρ κ C).handle (.inl q)).run s)) :=
  lower_liftSub subParty nq lendS lendNQ κ pos cap (((ρ κ C).handle (.inl q)).run s)

private theorem step_network (p : PPTParam n) (w s : List Bool) :
    let q : Fin n × In ⊕ NetQ ⊕ NQ :=
      .inr (if w.headD false then .inr (nq.queryDecoder.decode w.tail)
        else .inl (net.queryDecoder.decode w.tail))
    let c : WordCodec (wrap (NR := NR) ρ LNQ p.secParam p.corrupted).State :=
      cert.codec p.secParam p.corrupted
    step cert nq lendNQ p (.inr ()) w s =
      (fun r => ((WordInterface.protocol party (net.sum nq)).reply q r.1, c.enc r.2)) <$>
      qLowerWith (WordInterface.protocol subParty nq) (lendSum lendS lendNQ p.secParam)
        (WirePos.frame (cert.own p.secParam)
          (Sum.elim (cardP p.secParam) (Sum.elim (cardN p.secParam) (cardNQ p.secParam)) q)
          (lendSum lendP (lendSum lendN lendNQ) p.secParam q)) p.replyBound
        (((wrap (NR := NR) ρ LNQ p.secParam p.corrupted).handle q).run (c.decode s)) := by rfl

private theorem hybridWrap_handle_inr_inl_run (κ : ℕ) (C : Finset (Fin n)) (q : NetQ)
    (s : (wrap (NR := NR) ρ LNQ κ C).State) :
    ((wrap (NR := NR) ρ LNQ κ C).handle (.inr (.inl q))).run s =
      (fun r : NetR × (ρ κ C).State =>
          ((Sum.inl r.1 : protocolSpec n In Out (NetQ ⊕ NQ) (NetR ⊕ NR) (.inr (.inl q))),
            (r.2 : (wrap (NR := NR) ρ LNQ κ C).State))) <$>
        ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := NR) (LNQ := LNQ κ))
          (((ρ κ C).handle (.inr q)).run s) :=
  (congrArg (ProbOracleComp.simulate _)
    (StateT.run_map (m := ProbOracleComp _) Sum.inl ((ρ κ C).handle (.inr q)) s)).trans
    (ProbOracleComp.simulate_map _ _ _)

private theorem hybridWrap_handle_inr_inr_run (κ : ℕ) (C : Finset (Fin n)) (q : NQ)
    (s : (wrap (NR := NR) ρ LNQ κ C).State) :
    ((wrap (NR := NR) ρ LNQ κ C).handle (.inr (.inr q))).run s =
      (fun r : NR =>
          ((Sum.inr r : protocolSpec n In Out (NetQ ⊕ NQ) (NetR ⊕ NR) (.inr (.inr q))), s)) <$>
        ProbOracleComp.query
          (spec := QPorts (O κ ⊕ Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)) (.inr (.inr q)))
            (Sum.elim (LS κ) (LNQ κ)) (protocolSpec n SubIn SubOut NQ NR))
          (.inr ⟨.inr q, Function.Embedding.inr⟩) :=
  ((StateT.run_lift _ _).trans (bind_pure_comp _ _)).trans (Functor.map_map _ _ _)

private theorem qLowerWith_hybridWrap_inr_inl (κ cap : ℕ) (C : Finset (Fin n)) (q : NetQ)
    (pos : WirePos (O κ ⊕ Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)) (.inr (.inl q))))
    (s : (wrap (NR := NR) ρ LNQ κ C).State) :
    qLowerWith (WordInterface.protocol subParty nq) (lendSum lendS lendNQ κ) pos cap
        (((wrap (NR := NR) ρ LNQ κ C).handle (.inr (.inl q))).run s) =
      (fun r : NetR × (ρ κ C).State =>
          ((Sum.inl r.1 : protocolSpec n In Out (NetQ ⊕ NQ) (NetR ⊕ NR) (.inr (.inl q))),
            (r.2 : (wrap (NR := NR) ρ LNQ κ C).State))) <$>
        ProbOracleComp.simulate (importWord Sum.inl cap)
          (qLowerWith (WordInterface.net subParty) (lendS κ) pos cap
            (((ρ κ C).handle (.inr q)).run s)) :=
  (congrArg (qLowerWith _ _ pos cap) (hybridWrap_handle_inr_inl_run κ C q s)).trans
    ((qLowerWith_map _ _ pos cap _ _).trans
      (congrArg (_ <$> ·) (lower_liftSub subParty nq lendS lendNQ κ pos cap _)))

private theorem qLowerWith_hybridWrap_inr_inr (κ cap : ℕ) (C : Finset (Fin n)) (q : NQ)
    (pos : WirePos (O κ ⊕ Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)) (.inr (.inr q))))
    (s : (wrap (NR := NR) ρ LNQ κ C).State) :
    qLowerWith (WordInterface.protocol subParty nq) (lendSum lendS lendNQ κ) pos cap
        (((wrap (NR := NR) ρ LNQ κ C).handle (.inr (.inr q))).run s) =
      (fun r : NR =>
          ((Sum.inr r : protocolSpec n In Out (NetQ ⊕ NQ) (NetR ⊕ NR) (.inr (.inr q))), s)) <$>
        (nq.replyDecoder.decode <$> (List.take cap <$>
          ProbOracleComp.query
            (spec := fun _ : (DeviceOperation ⊕ (Unit ⊕ Unit)) × List Bool => List Bool)
            (.inr (.inr ()), encProd encBits (encList encUnary)
              (nq.query q, lentPositions (L := LNQ κ q) pos (lendNQ κ q)
                Function.Embedding.inr)))) :=
  (congrArg (qLowerWith _ _ pos cap) (hybridWrap_handle_inr_inr_run κ C q s)).trans
    ((qLowerWith_map _ _ pos cap _ _).trans
      (congrArg (_ <$> ·) (qLowerWith_query_inr (WordInterface.protocol subParty nq)
        (lendSum lendS lendNQ κ) pos cap (.inr q) Function.Embedding.inr)))

private theorem step_eq (p : PPTParam n) (ch : Unit ⊕ Unit) (w s : List Bool) :
    step cert nq lendNQ p ch w s =
      wrapWord cert nq Sum.inl (.inr ()) cardNQ p ch w s := by
  rcases ch with ⟨⟩ | ⟨⟩
  · rw [wrapWord_party]
    exact (congrArg _ (qLowerWith_hybridWrap_inl nq lendNQ p.secParam p.replyBound
      p.corrupted _ _ _)).trans (ProbOracleComp.simulate_map _ _ _).symm
  simp only [step_network cert nq lendNQ p w s]
  cases hb : w.headD false
  · rw [ite_eq_right Bool.false_ne_true, wrapWord_network _ _ _ _ _ _ _ _ hb]
    let tag : List Bool × List Bool → List Bool × List Bool := fun r => (false :: r.1, r.2)
    exact (congrArg _ (qLowerWith_hybridWrap_inr_inl nq lendNQ p.secParam p.replyBound
        p.corrupted _ _ _)).trans ((Functor.map_map _ _ _).trans
        ((Functor.map_map (f := FunctionOracleComp _)
          (fun r : NetR × (ρ p.secParam p.corrupted).State =>
            (net.reply r.1, (cert.codec p.secParam p.corrupted).enc r.2)) tag _).symm.trans
          (congrArg (tag <$> ·) (ProbOracleComp.simulate_map _ _ _).symm)))
  · rw [ite_eq_left (rfl : true = true), wrapWord_forward _ _ _ _ _ _ _ _ hb]
    refine (congrArg _ (qLowerWith_hybridWrap_inr_inr nq lendNQ p.secParam p.replyBound
      p.corrupted _ _ _)).trans ?_
    simp only [Sum.elim_inr, lendSum, qpt_simps]
    exact (Functor.map_map (f := FunctionOracleComp (DeviceOperation ⊕ (Unit ⊕ Unit)))
      _ _ _).trans
      (Functor.map_map (f := FunctionOracleComp (DeviceOperation ⊕ (Unit ⊕ Unit))) _ _ _)

end Hybrid

open Hybrid

/-- The wrapped protocol's replies have polynomial length whenever the original replies do.
Original network replies gain one tag bit. Forwarded replies are normalized after truncation
to the caller's reply bound and then tagged. -/
theorem QMachine.IsReplyBounded.hybridWrap (nq : WordPort NQ NR)
    (lendNQ : ∀ k q, LNQ k q ≃ Fin (cardNQ k q))
    (h : QMachine.IsReplyBounded ρ (WordInterface.net subParty)
      (WordInterface.protocol party net) lendS) :
    QMachine.IsReplyBounded (LI := fun k => Sum.elim (LS k) (LNQ k))
      (LE := fun k => Sum.elim (LP k) (Sum.elim (LN k) (LNQ k)))
      (fun k C => (ρ k C).hybridWrap (LNQ := LNQ k) (NQ := NQ) (NR := NR))
      (WordInterface.protocol subParty nq) (WordInterface.protocol party (net.sum nq))
      (lendSum lendS lendNQ) := by
  obtain ⟨g, hg, hb⟩ := h
  obtain ⟨f, hf, hu⟩ :=
    (UniformNormalization.const (WordInterface.net nq)).exists_reply_take_bound n
  refine ⟨fun p => g p + f p + 1, (hg.add hf).add (.const _), ?_⟩
  intro p q pos s x hx
  rcases q with t | y | j
  · rw [qLowerWith_hybridWrap_inl nq lendNQ] at hx
    exact (hb p (.inl t) pos s x (ProbOracleComp.support_simulate_subset _ _ hx)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · rw [qLowerWith_hybridWrap_inr_inl nq lendNQ] at hx
    obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
    exact Nat.succ_le_succ
      ((hb p (.inr y) pos s v (ProbOracleComp.support_simulate_subset _ _ hv)).trans
        (Nat.le_add_right _ _))
  · rw [qLowerWith_hybridWrap_inr_inr nq lendNQ] at hx
    supp_cases hx [DepWordInterface.atParam, DepWordInterface.const,
      WordInterface.protocol, WordInterface.sum, WordInterface.net]
    exact Nat.succ_le_succ ((hu p j _).trans (Nat.le_add_left _ _))

/-- Wrapping a hybrid protocol preserves strict QPT when the number of wires lent on
the subroutine network port is computable in polynomial time in unary. -/
theorem QHybridProtocol.IsQPT.hybridWrap {nq : WordPort NQ NR}
    (lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q))
    (hcardNQ : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => cardNQ x.1.secParam (nq.queryDecoder.decode x.2))
      (encProd (encPPTParam n) encBits) encUnary)
    (h : ρ.IsQPT party net subParty lendP lendN lendS) :
    QMachine.IsQPTFamily (LI := fun κ => Sum.elim (LS κ) (LNQ κ))
      (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)))
      (fun κ C => (ρ κ C).hybridWrap (LNQ := LNQ κ) (NQ := NQ) (NR := NR))
      (WordInterface.protocol subParty nq) (WordInterface.protocol party (WordPort.sum net nq))
      (lendSum lendS lendNQ) (lendSum lendP (lendSum lendN lendNQ)) := by
  obtain ⟨cert⟩ := h
  have hnew : HasLendCard n (.const (WordInterface.net nq)) cardNQ :=
    hcardNQ.comp (g := fun x : PPTParam n × (Unit × List Bool) => (x.1, x.2.2)) (by realize_ppt)
  refine ⟨{ codec := cert.codec
            own := cert.own
            init := cert.init
            handle := (wrapWord_ppt cert nq Sum.inl (.inr ()) hnew).of_eq
              (fun x => (step_eq cert nq lendNQ x.1 x.2.1.1 x.2.1.2 x.2.2).symm)
            normalize := cert.normalize
            lendCard := HasLendCard.hybridWrap cert.lendCard hnew
            growth := fun p w => cert.growth p w + cert.growth p w.tail
            growth_poly := by growth_poly [cert.growth_poly, List.length_tail]
            preserve := ?_
            elementary := ?_ }⟩
  · rintro p ⟨ch, w⟩ s result hresult
    change Unit ⊕ Unit at ch
    change (ρ p.secParam p.corrupted).State at s
    change result ∈ OracleComp.support (step cert nq lendNQ p ch w
      ((cert.codec p.secParam p.corrupted).enc s)) at hresult
    rw [step_eq] at hresult
    exact wrapWord_preserve cert nq Sum.inl (.inr ()) cardNQ p ch w s result hresult
  · rintro κ C (x | q | q) s
    · exact queriesSatisfy_simulate_forward (handler := liftSub) (cert.elementary κ C (.inl x) s)
        (fun _ => rfl) fun _ _ => ProbOracleComp.QueriesSatisfy.query trivial
    · rw [hybridWrap_handle_inr_inl_run]
      exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
        (queriesSatisfy_simulate_forward (handler := liftSub) (cert.elementary κ C (.inr q) s)
          (fun _ => rfl) fun _ _ => ProbOracleComp.QueriesSatisfy.query trivial)
    · rw [hybridWrap_handle_inr_inr_run]
      exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (OracleComp.QueriesSatisfy.query trivial)

end

end Cslib.Crypto.Protocols.UC.Quantum
end
