/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT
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

namespace Hybrid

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
      ProbOracleComp.simulate_map, importWord, Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun w => ?_)
    simp only [List.take_take, min_self]
    rfl

variable (cert : QPTCertificate (LE := fun κ => Sum.elim (LP κ) (LN κ)) ρ
      (WordInterface.net subParty) (WordInterface.protocol party net) lendS (lendSum lendP lendN))
    (nq : WordPort NQ NR) (lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q))

private abbrev step (p : PPTParam n) (ch : Unit ⊕ Unit) (w s : List Bool) :=
  qWordHandle (LI := fun κ => Sum.elim (LS κ) (LNQ κ))
    (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LN κ) (LNQ κ)))
    (fun κ C => (ρ κ C).hybridWrap (LNQ := LNQ κ) (NQ := NQ) (NR := NR))
    (WordInterface.protocol subParty nq) (WordInterface.protocol party (WordPort.sum net nq))
    (lendSum lendS lendNQ) (lendSum lendP (lendSum lendN lendNQ)) cert.own cert.codec p (ch, w) s

private abbrev original (p : PPTParam n) (ch : Unit ⊕ Unit) (w s : List Bool) :=
  ProbOracleComp.simulate (importWord (Sum.inl : Unit → Unit ⊕ Unit) p.replyBound)
    (qWordHandle (LE := fun κ => Sum.elim (LP κ) (LN κ)) ρ (WordInterface.net subParty)
      (WordInterface.protocol party net) lendS (lendSum lendP lendN) cert.own cert.codec
      p (ch, w) s)

private theorem party_eq (p : PPTParam n) (w s : List Bool) :
    step cert nq lendNQ p (.inl ()) w s = original cert p (.inl ()) w s := by
  simp only [step, original, qWordHandle]
  erw [lower_liftSub subParty nq lendS lendNQ, ProbOracleComp.simulate_map]
  rfl

private theorem step_network (p : PPTParam n) (w s : List Bool)
    (q : Fin n × In ⊕ NetQ ⊕ NQ)
    (hq : (WordInterface.protocol party (net.sum nq)).decodeQuery (.inr ()) w = q) :
    step cert nq lendNQ p (.inr ()) w s =
      (fun r => ((WordInterface.protocol party (net.sum nq)).reply q r.1,
        (cert.codec p.secParam p.corrupted).enc r.2)) <$>
      qLowerWith (WordInterface.protocol subParty nq) (lendSum lendS lendNQ p.secParam)
        (WirePos.frame (cert.own p.secParam)
          (Sum.elim (cardP p.secParam) (Sum.elim (cardN p.secParam) (cardNQ p.secParam)) q)
          (lendSum lendP (lendSum lendN lendNQ) p.secParam q)) p.replyBound
        ((((ρ p.secParam p.corrupted).hybridWrap
          (LNQ := LNQ p.secParam) (NQ := NQ) (NR := NR)).handle q).run
            ((cert.codec p.secParam p.corrupted).decode s)) := by
  subst q
  rfl

private theorem hybridWrap_handle_inr_inl_run {n : ℕ}
    {O In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {LS : Fin n × SubIn → Type} {LP : Fin n × In → Type} {LN : NetQ → Type} {LNQ : NQ → Type}
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)) (q : NetQ) (s : M.State) :
    ((M.hybridWrap (LNQ := LNQ) (NQ := NQ) (NR := NR)).handle (.inr (.inl q))).run s =
      (fun r : NetR × M.State => ((Sum.inl r.1 : NetR ⊕ NR), r.2)) <$>
        ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := NR) (LNQ := LNQ))
          ((M.handle (.inr q)).run s) := by
  change ProbOracleComp.simulate _ ((Sum.inl <$> M.handle (.inr q) :
    StateT M.State (ProbOracleComp (QPorts (O ⊕ LN q) LS (partySpec n SubIn SubOut)))
      (NetR ⊕ NR)).run s) = _
  erw [StateT.run_map (m := ProbOracleComp _), ProbOracleComp.simulate_map]
  rfl

private theorem network_eq (p : PPTParam n) (w s : List Bool) (hb : w.headD false = false) :
    step cert nq lendNQ p (.inr ()) w s =
      (fun r => (false :: r.1, r.2)) <$> original cert p (.inr ()) w.tail s := by
  have hq : (WordInterface.protocol party (net.sum nq)).decodeQuery (.inr ()) w =
      Sum.inr (Sum.inl (net.queryDecoder.decode w.tail)) := by
    change Sum.inr (if w.headD false = true then _ else _) = _
    rw [hb]
    rfl
  rw [step_network cert nq lendNQ p w s _ hq]
  simp only [original, qWordHandle]
  erw [hybridWrap_handle_inr_inl_run,
    qLowerWith_map, lower_liftSub subParty nq lendS lendNQ, ProbOracleComp.simulate_map]
  erw [Functor.map_map, Functor.map_map]
  rfl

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
  rw [step_network cert nq lendNQ p w s _ hq]
  erw [StateT.run_lift, bind_pure_comp, qLowerWith_map, qLowerWith_map, qLowerWith_query_inr]
  erw [lentPositions_frame_inr (cert.own p.secParam) (lendNQ p.secParam _)]
  unfold forwarded
  erw [Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]

private abbrev Call (n : ℕ) := Input n (Unit ⊕ Unit)
private abbrev enc (n : ℕ) := inputEnc n (Unit ⊕ Unit)

variable (hcard : ComputableInPolyTime
    (fun x : PPTParam n × List Bool => cardNQ x.1.secParam (nq.queryDecoder.decode x.2))
    (encProd (encPPTParam n) encBits) encUnary)

private theorem original_ppt (ch : Unit ⊕ Unit)
    {word : Call n → List Bool} (hw : ComputableInPolyTime word (enc n) encBits) :
    IsOraclePPTOn (enc n) (encProd encBits encBits)
      (fun x => original cert x.1 ch (word x) x.2.2) := by
  have hprep : ComputableInPolyTime (fun x : Call n => (x.1, (ch, word x), x.2.2))
      (enc n) (enc n) := by
    unfold enc inputEnc encHandlerCall at *
    realize_ppt
  exact cert.handle.isOraclePPTOn_simulate
    (operationEncoding := encFinite (DeviceOperation ⊕ Unit))
    (handler := fun x : Call n => importWord (Sum.inl : Unit → Unit ⊕ Unit) x.1.replyBound)
    hprep (importWord_ppt Sum.inl cap_ppt)

include hcard in
private theorem forward_ppt :
    IsOraclePPTOn (enc n) (encProd encBits encBits)
      (fun x => forwarded cert nq (cardNQ := cardNQ) x.1 x.2.1.2.tail x.2.2) := by
  have hregular : HasLendCard n (.const (WordInterface.net nq)) cardNQ :=
    hcard.comp (g := fun x : PPTParam n × (Unit × List Bool) => (x.1, x.2.2)) (by realize_ppt)
  have htail : ComputableInPolyTime
      (fun x : Call n => (x.1, (x.2.1.1, x.2.1.2.tail), x.2.2)) (enc n) (enc n) := by
    unfold enc inputEnc encHandlerCall
    realize_ppt
  have hreq := (passWord_ppt (Unit ⊕ Unit) (.const _) hregular ()).comp htail
  have hquery := IsOraclePPTOn.query_take
    (Sum.inr (.inr ()) : DeviceOperation ⊕ (Unit ⊕ Unit)) hreq cap_ppt
  have hpost : ComputableInPolyTime
      (fun x : Call n × List Bool => (true :: (WordInterface.net nq).replyNormalize () x.2,
        (cert.codec x.1.1.secParam x.1.1.corrupted).enc
          ((cert.codec x.1.1.secParam x.1.1.corrupted).decode x.1.2.2)))
      (encProd (enc n) encBits) (encProd encBits encBits) := by
    have hr := (WordInterface.net nq).computable_replyNormalize
    have hs := cert.normalize
    unfold enc inputEnc encHandlerCall
    realize_ppt
  exact hquery.map_with hpost

include hcard in
private theorem handle_ppt :
    IsOraclePPTOn (enc n) (encProd encBits encBits)
      (fun x => step cert nq lendNQ x.1 x.2.1.1 x.2.1.2 x.2.2) := by
  refine IsOraclePPTOn.finite_cases (input := enc n) (tagEncoding := encFinite _)
    (tag := fun x : Call n => x.2.1.1)
    (branch := fun ch x => step cert nq lendNQ x.1 ch x.2.1.2 x.2.2)
    (by unfold enc inputEnc encHandlerCall; realize_ppt) ?_
  rintro (⟨⟩ | ⟨⟩)
  · exact (original_ppt cert (.inl ()) (word := fun x => x.2.1.2)
      (by unfold enc inputEnc encHandlerCall; realize_ppt)).of_eq
        (fun _ => (party_eq cert nq lendNQ _ _ _).symm)
  have hown := original_ppt cert (.inr ()) (word := fun x => x.2.1.2.tail)
    (by unfold enc inputEnc encHandlerCall; realize_ppt)
  have htag : ComputableInPolyTime (fun x : List Bool × List Bool => (false :: x.1, x.2))
      (encProd encBits encBits) (encProd encBits encBits) := by realize_ppt
  have hb : ComputableInPolyTime (fun x : Call n => x.2.1.2.headD false) (enc n) encBool := by
    unfold enc inputEnc encHandlerCall
    realize_ppt
  refine (IsOraclePPTOn.cond hb (forward_ppt cert nq hcard) (hown.map htag)).of_eq ?_
  intro x
  cases h : x.2.1.2.headD false
  · exact (network_eq cert nq lendNQ _ _ _ h).symm
  · exact (forward_eq cert nq lendNQ _ _ _ h).symm

include hcard cert in
private theorem width :
    HasLendCard n (.const (WordInterface.protocol party (net.sum nq)))
      (fun κ => Sum.elim (cardP κ) (Sum.elim (cardN κ) (cardNQ κ))) := by
  let X := PPTParam n × (Unit × List Bool)
  let e := encProd (encPPTParam n) (encProd (encFinite Unit) encBits)
  have hL := cert.lendCard
  have hp : HasLendCard n (.const (WordInterface.net party)) cardP :=
    hL.comp (g := fun x : X => (x.1, (Sum.inl () : Unit ⊕ Unit), x.2.2)) (by realize_ppt)
  have hn : HasLendCard n (.const (WordInterface.net (net.sum nq)))
      (fun κ => Sum.elim (cardN κ) (cardNQ κ)) := by
    have h : ComputableInPolyTime
        (fun x : X => if x.2.2.headD false then
            cardNQ x.1.secParam (nq.queryDecoder.decode x.2.2.tail)
          else cardN x.1.secParam (net.queryDecoder.decode x.2.2.tail))
        e encUnary := by
      refine ComputableInPolyTime.ite (by unfold e; realize_ppt)
        (hcard.comp (g := fun x : X => (x.1, x.2.2.tail)) (by unfold e; realize_ppt))
        (hL.comp (g := fun x : X => (x.1, (Sum.inr () : Unit ⊕ Unit), x.2.2.tail))
          (by unfold e; realize_ppt))
    unfold HasLendCard
    convert! h using 1
    apply funext
    rintro ⟨p, ⟨⟩, _ | ⟨_ | _, w⟩⟩ <;> rfl
  exact hp.sum hn

end Hybrid

open Hybrid

/-- Wrapping a hybrid protocol preserves strict QPT when the number of wires lent on
the subroutine network port is computable in polynomial time in unary. -/
theorem QHybridProtocol.IsQPT.hybridWrap
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type} {O : ℕ → Type}
    {LS : ℕ → Fin n × SubIn → Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {LNQ : ℕ → NQ → Type}
    {ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {cardS : ℕ → Fin n × SubIn → ℕ} {lendS : ∀ κ x, LS κ x ≃ Fin (cardS κ x)}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    {cardNQ : ℕ → NQ → ℕ} (lendNQ : ∀ κ q, LNQ κ q ≃ Fin (cardNQ κ q))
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
  refine ⟨{ codec := cert.codec
            own := cert.own
            init := cert.init
            handle := handle_ppt cert nq lendNQ hcardNQ
            normalize := cert.normalize
            lendCard := width cert nq hcardNQ
            growth := fun p w => cert.growth p w + cert.growth p w.tail
            growth_poly := by growth_poly [cert.growth_poly, List.length_tail]
            preserve := ?_
            elementary := ?_ }⟩
  · rintro p ⟨ch, w⟩ s result hresult
    change (ρ p.secParam p.corrupted).State at s
    change result ∈ OracleComp.support (step cert nq lendNQ p ch w
      ((cert.codec p.secParam p.corrupted).enc s)) at hresult
    rcases ch with ⟨⟩ | ⟨⟩
    · erw [party_eq] at hresult
      exact (cert.preserve p (.inl (), w) s result
        (ProbOracleComp.support_simulate_subset _ _ hresult)).trans
          (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    cases hb : w.headD false
    · erw [network_eq cert nq lendNQ p w _ hb, OracleComp.mem_supportWith_map_iff] at hresult
      obtain ⟨r, hr, rfl⟩ := hresult
      exact (cert.preserve p (.inr (), w.tail) s r
        (ProbOracleComp.support_simulate_subset _ _ hr)).trans
          (Nat.add_le_add_left (Nat.le_add_left _ _) _)
    · erw [forward_eq cert nq lendNQ p w _ hb, forwarded, WordCodec.decode_enc,
        OracleComp.mem_supportWith_map_iff] at hresult
      obtain ⟨_, _, rfl⟩ := hresult
      exact Nat.le_add_right _ _
  · rintro κ C (x | q | q) s
    case inr.inr =>
      erw [StateT.run_lift, bind_pure_comp, OracleComp.queriesSatisfy_map_iff,
        OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query trivial
    case' inl => have hgate := cert.elementary κ C (.inl x) s
    case' inr.inl =>
      erw [hybridWrap_handle_inr_inl_run, OracleComp.queriesSatisfy_map_iff]
      have hgate := cert.elementary κ C (.inr q) s
    all_goals
      refine queriesSatisfy_simulate_forward (handler := liftSub) hgate (fun _ => rfl) ?_
      intro g e
      rw [liftSub]
      exact ProbOracleComp.QueriesSatisfy.query trivial

end Cslib.Crypto.Protocols.UC.Quantum
end
