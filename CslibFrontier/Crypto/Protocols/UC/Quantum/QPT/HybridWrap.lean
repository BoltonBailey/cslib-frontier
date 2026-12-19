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
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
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

private abbrev original (p : PPTParam n) (ch : Unit ⊕ Unit) (w s : List Bool) :=
  ProbOracleComp.simulate (importWord (Sum.inl : Unit → Unit ⊕ Unit) p.replyBound)
    (qWordHandle (LE := fun κ => Sum.elim (LP κ) (LN κ)) ρ (WordInterface.net subParty)
      (WordInterface.protocol party net) lendS (lendSum lendP lendN) cert.own cert.codec
      p (ch, w) s)

private theorem qLowerWith_hybridWrap_inl (κ cap : ℕ) (C : Finset (Fin n)) (q : Fin n × In)
    (pos : WirePos (O κ ⊕ Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)) (.inl q)))
    (s : (wrap (NR := NR) ρ LNQ κ C).State) :
    qLowerWith (WordInterface.protocol subParty nq) (lendSum lendS lendNQ κ) pos cap
        (((wrap (NR := NR) ρ LNQ κ C).handle (.inl q)).run s) =
      ProbOracleComp.simulate (importWord Sum.inl cap)
        (qLowerWith (WordInterface.net subParty) (lendS κ) pos cap
          (((ρ κ C).handle (.inl q)).run s)) :=
  lower_liftSub subParty nq lendS lendNQ κ pos cap (((ρ κ C).handle (.inl q)).run s)

private theorem party_eq (p : PPTParam n) (w s : List Bool) :
    step cert nq lendNQ p (.inl ()) w s = original cert p (.inl ()) w s :=
  (congrArg _ (qLowerWith_hybridWrap_inl nq lendNQ p.secParam p.replyBound p.corrupted _ _ _)).trans
    (ProbOracleComp.simulate_map _ _ _).symm

private theorem step_network (p : PPTParam n) (w s : List Bool)
    (q : Fin n × In ⊕ NetQ ⊕ NQ)
    (hq : (WordInterface.protocol party (net.sum nq)).decodeQuery (.inr ()) w = q) :
    let c : WordCodec (wrap (NR := NR) ρ LNQ p.secParam p.corrupted).State :=
      cert.codec p.secParam p.corrupted
    step cert nq lendNQ p (.inr ()) w s =
      (fun r => ((WordInterface.protocol party (net.sum nq)).reply q r.1, c.enc r.2)) <$>
      qLowerWith (WordInterface.protocol subParty nq) (lendSum lendS lendNQ p.secParam)
        (WirePos.frame (cert.own p.secParam)
          (Sum.elim (cardP p.secParam) (Sum.elim (cardN p.secParam) (cardNQ p.secParam)) q)
          (lendSum lendP (lendSum lendN lendNQ) p.secParam q)) p.replyBound
        (((wrap (NR := NR) ρ LNQ p.secParam p.corrupted).handle q).run (c.decode s)) := by
  subst q
  rfl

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

private theorem network_eq (p : PPTParam n) (w s : List Bool) (hb : w.headD false = false) :
    step cert nq lendNQ p (.inr ()) w s =
      (fun r => (false :: r.1, r.2)) <$> original cert p (.inr ()) w.tail s := by
  have hq : (WordInterface.protocol party (net.sum nq)).decodeQuery (.inr ()) w =
      Sum.inr (Sum.inl (net.queryDecoder.decode w.tail)) := by
    change Sum.inr (if w.headD false = true then _ else _) = _
    rw [hb]
    rfl
  let tag : List Bool × List Bool → List Bool × List Bool := fun r => (false :: r.1, r.2)
  refine (step_network cert nq lendNQ p w s _ hq).trans
    ((congrArg _ (qLowerWith_hybridWrap_inr_inl nq lendNQ p.secParam p.replyBound
      p.corrupted _ _ _)).trans ((Functor.map_map _ _ _).trans
      ((Functor.map_map (f := FunctionOracleComp _)
        (fun r : NetR × (ρ p.secParam p.corrupted).State =>
          (net.reply r.1, (cert.codec p.secParam p.corrupted).enc r.2)) tag _).symm.trans
        (congrArg (tag <$> ·) (ProbOracleComp.simulate_map _ _ _).symm))))

private abbrev forwarded (p : PPTParam n) (w s : List Bool) :=
  (fun r => (true :: (WordInterface.net nq).replyNormalize () r,
    (cert.codec p.secParam p.corrupted).enc ((cert.codec p.secParam p.corrupted).decode s))) <$>
    (List.take p.replyBound <$>
      ProbOracleComp.query
        (spec := fun _ : (DeviceOperation ⊕ (Unit ⊕ Unit)) × List Bool => List Bool)
        (.inr (.inr ()), passWord (.const (WordInterface.net nq)) cardNQ p.secParam () w))

private theorem forward_eq (p : PPTParam n) (w s : List Bool) (hb : w.headD false = true) :
    step cert nq lendNQ p (.inr ()) w s = forwarded cert nq (cardNQ := cardNQ) p w.tail s := by
  have hq : (WordInterface.protocol party (net.sum nq)).decodeQuery (.inr ()) w =
      Sum.inr (Sum.inr (nq.queryDecoder.decode w.tail)) := by
    change Sum.inr (if w.headD false = true then _ else _) = _
    rw [ite_eq_left hb]
  refine (step_network cert nq lendNQ p w s _ hq).trans ?_
  refine (congrArg _ (qLowerWith_hybridWrap_inr_inr nq lendNQ p.secParam p.replyBound
    p.corrupted _ _ _)).trans ?_
  simp only [Sum.elim_inr, lendSum, qpt_simps, forwarded]
  exact (Functor.map_map (f := FunctionOracleComp (DeviceOperation ⊕ (Unit ⊕ Unit)))
    _ _ _).trans
    (Functor.map_map (f := FunctionOracleComp (DeviceOperation ⊕ (Unit ⊕ Unit))) _ _ _)

private abbrev Call (n : ℕ) := Input n (Unit ⊕ Unit)
private abbrev enc (n : ℕ) := inputEnc n (Unit ⊕ Unit)

variable (hcard : HasLendCard n (.const (WordInterface.net nq)) cardNQ)

private theorem original_ppt (ch : Unit ⊕ Unit)
    {word : Call n → List Bool} (hw : ComputableInPolyTime word (enc n) encBits) :
    IsOraclePPTOn (enc n) (encProd encBits encBits)
      (fun x => original cert x.1 ch (word x) x.2.2) :=
  cert.handle.isOraclePPTOn_simulate
    (operationEncoding := encFinite (DeviceOperation ⊕ Unit))
    (handler := fun x : Call n => importWord (Sum.inl : Unit → Unit ⊕ Unit) x.1.replyBound)
    (prepare := fun x : Call n => (x.1, (ch, word x), x.2.2))
    (by realize_ppt [enc, inputEnc, encHandlerCall]) (importWord_ppt Sum.inl cap_ppt)

include hcard in
private theorem forward_ppt :
    IsOraclePPTOn (enc n) (encProd encBits encBits)
      (fun x => forwarded cert nq (cardNQ := cardNQ) x.1 x.2.1.2.tail x.2.2) := by
  have hreq := (passWord_ppt (Unit ⊕ Unit) (.const _) hcard ()).comp (encIn := enc n)
    (g := fun x : Call n => (x.1, (x.2.1.1, x.2.1.2.tail), x.2.2))
    (by realize_ppt [enc, inputEnc, encHandlerCall])
  have hr := (WordInterface.net nq).computable_replyNormalize
  have hs := cert.normalize
  exact (IsOraclePPTOn.query_take (Sum.inr (.inr ()) : DeviceOperation ⊕ (Unit ⊕ Unit)) hreq
    cap_ppt).map_with (by realize_ppt [enc, inputEnc, encHandlerCall])

include hcard in
private theorem handle_ppt :
    IsOraclePPTOn (enc n) (encProd encBits encBits)
      (fun x => step cert nq lendNQ x.1 x.2.1.1 x.2.1.2 x.2.2) := by
  refine IsOraclePPTOn.finite_cases (input := enc n) (tagEncoding := encFinite _)
    (tag := fun x : Call n => x.2.1.1)
    (branch := fun ch x => step cert nq lendNQ x.1 ch x.2.1.2 x.2.2)
    (by realize_ppt [enc, inputEnc, encHandlerCall]) ?_
  rintro (⟨⟩ | ⟨⟩)
  · exact (original_ppt cert (.inl ()) (word := fun x => x.2.1.2)
      (by realize_ppt [enc, inputEnc, encHandlerCall])).of_eq
        (fun _ => (party_eq cert nq lendNQ _ _ _).symm)
  have hown := original_ppt cert (.inr ()) (word := fun x => x.2.1.2.tail)
    (by realize_ppt [enc, inputEnc, encHandlerCall])
  have hcond : ComputableInPolyTime (fun x : Call n => x.2.1.2.headD false) (enc n) encBool := by
    realize_ppt [enc, inputEnc, encHandlerCall]
  refine (IsOraclePPTOn.cond hcond (forward_ppt cert nq hcard)
    (hown.map (f := fun r : List Bool × List Bool => (false :: r.1, r.2))
      (by realize_ppt))).of_eq fun x => ?_
  cases h : x.2.1.2.headD false
  · exact (network_eq cert nq lendNQ _ _ _ h).symm
  · exact (forward_eq cert nq lendNQ _ _ _ h).symm

include hcard cert in
private theorem width :
    HasLendCard n (.const (WordInterface.protocol party (net.sum nq)))
      (fun κ => Sum.elim (cardP κ) (Sum.elim (cardN κ) (cardNQ κ))) := by
  have hL : HasLendCard n
      ((DepWordInterface.const (WordInterface.net party)).sum (.const (WordInterface.net net)))
      (fun κ => Sum.elim (cardP κ) (cardN κ)) := cert.lendCard
  exact hL.of_sum_left.sum (hL.of_sum_right.netSum hcard)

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
            handle := handle_ppt cert nq lendNQ hnew
            normalize := cert.normalize
            lendCard := width cert nq hnew
            growth := fun p w => cert.growth p w + cert.growth p w.tail
            growth_poly := by growth_poly [cert.growth_poly, List.length_tail]
            preserve := ?_
            elementary := ?_ }⟩
  · rintro p ⟨ch, w⟩ s result hresult
    change Unit ⊕ Unit at ch
    change (ρ p.secParam p.corrupted).State at s
    change result ∈ OracleComp.support (step cert nq lendNQ p ch w
      ((cert.codec p.secParam p.corrupted).enc s)) at hresult
    rcases ch with ⟨⟩ | ⟨⟩
    · rw [party_eq] at hresult
      exact (cert.preserve p (.inl (), w) s result
        (ProbOracleComp.support_simulate_subset _ _ hresult)).trans
        (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    cases hb : w.headD false
    · rw [network_eq cert nq lendNQ p w _ hb] at hresult
      obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
      exact (cert.preserve p (.inr (), w.tail) s r
        (ProbOracleComp.support_simulate_subset _ _ hr)).trans
        (Nat.add_le_add_left (Nat.le_add_left _ _) _)
    · rw [forward_eq cert nq lendNQ p w _ hb] at hresult
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
      rw [WordCodec.decode_enc]
      exact Nat.le_add_right _ _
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
