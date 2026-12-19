/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Predicates
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Fixed-port wrappers for strict quantum polynomial time

The execution connects the tester to the adversary while leaving the party port exposed.
`QAdversary.IsQPT.liftAdversary` certifies the resulting machine. The forwarded port needs
a polynomial-time procedure for writing its lending width in unary.
`QIdealFunctionality.IsQPT.toQProtocol` uses the functionality's word programs for party
inputs and backdoor calls to certify the corresponding protocol.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface

/-- A fixed interface inherits the lifting rule for growing interfaces. The forwarding
branch preserves the given order of the caller's wires. -/
theorem QMachine.IsQPTFamily.liftRight {n : ℕ} {O : ℕ → Type} {ιL ιR ιE : Type}
    {LL : ℕ → ιL → Type} {L : ιL → Type} {LR : ℕ → ιR → Type} {R : ιR → Type}
    {LE : ℕ → ιE → Type} {E : ιE → Type}
    {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LR κ) R (LE κ) E}
    {iL : WordInterface L} {iR : WordInterface R} {iE : WordInterface E}
    {cardR : ℕ → ιR → ℕ} {lendR : ∀ κ i, LR κ i ≃ Fin (cardR κ i)}
    {cardE : ℕ → ιE → ℕ} {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}
    {cardL : ℕ → ιL → ℕ} (lendL : ∀ κ p, LL κ p ≃ Fin (cardL κ p))
    (hcardL : HasLendCard n (.const iL) cardL)
    (h : QMachine.IsQPTFamily M iR iE lendR lendE) :
    QMachine.IsQPTFamily (LI := fun κ => Sum.elim (LL κ) (LR κ))
      (LE := fun κ => Sum.elim (LL κ) (LE κ))
      (fun κ C => (M κ C).liftRight (LL κ) L) (iL.sum iR) (iL.sum iE)
      (lendSum lendL lendR) (lendSum lendL lendE) :=
  let ⟨cert⟩ := h
  ⟨DepQPTCertificate.liftRight (iR := .const iR) (iE := .const iE)
    (M := M) cert (.const iL) lendL (.const iL) hcardL⟩

/-- Lifting a strict-QPT adversary past the party port preserves strict QPT when its
lending width is computable in polynomial time. -/
theorem QAdversary.IsQPT.liftAdversary {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}
    {A : QAdversary n AdvQ AdvR (netSpec NetQ NetR) LN LAdv}
    {party : WordPort (Fin n × In) (Option Out)}
    {netPort : WordPort NetQ NetR} {adv : WordPort AdvQ AdvR}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    {cardA : ℕ → AdvQ → ℕ} {lendA : ∀ κ a, LAdv κ a ≃ Fin (cardA κ a)}
    {LP : ℕ → Fin n × In → Type} {cardP : ℕ → Fin n × In → ℕ}
    (lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x))
    (hcardP : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => cardP x.1.secParam (party.queryDecoder.decode x.2))
      (encProd (encPPTParam n) encBits) encUnary)
    (h : A.IsQPT (WordInterface.net netPort) adv lendN lendA) :
    QMachine.IsQPTFamily (O := A.Reg) (LI := fun κ => Sum.elim (LP κ) (LN κ))
      (LE := fun κ => Sum.elim (LP κ) (LAdv κ))
      (fun κ C => (A κ C).liftRight (LP κ) (partySpec n In Out))
      (WordInterface.protocol party netPort) (WordInterface.exec party adv)
      (lendSum lendP lendN) (lendSum lendP lendA) :=
  QMachine.IsQPTFamily.liftRight (M := fun κ C => A κ C) (iL := WordInterface.net party)
    lendP (hcardP.comp (g := fun x : PPTParam n × (Unit × List Bool) => (x.1, x.2.2))
      (by realize_ppt)) h

section Ideal

variable {n : ℕ} {In Out BackQ BackR : Type}
    {LP : ℕ → Fin n × In → Type} {LB : ℕ → BackQ → Type}
    {F : QIdealFunctionality n In Out BackQ BackR LP LB}
    {party : WordPort (Fin n × In) (Option Out)} {back : WordPort BackQ BackR}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardB : ℕ → BackQ → ℕ} {lendB : ∀ κ q, LB κ q ≃ Fin (cardB κ q)}

private theorem ideal_handle (cert : F.QPTCertificate party back lendP lendB) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n) (encFinite (WordInterface.protocol party back).Channel)
        encBits) (encProd encBits encBits)
      (fun x => qWordHandleDep F.toQProtocol (.const WordInterface.empty)
        (.const (WordInterface.protocol party back)) (cardI := fun _ _ => 0)
        (fun _ e => e.elim) (lendSum lendP lendB) (fun _ => Function.Embedding.ofIsEmpty)
        (fun _ _ => cert.stateCodec) x.1 x.2.1 x.2.2) := by
  have hq (V : Type) (pos : WirePos V) (l : ℕ) :
      qLowerQuery (V := V) (LI := fun _ : Empty => Empty) WordInterface.empty
          (lendCard := fun _ => 0) (fun e => e.elim) pos l =
        qLowerQuery (V := V) (LI := fun _ : Empty => Empty) WordInterface.empty
          (lendCard := fun _ => 0) (fun e => e.elim) pos 0 :=
    funext fun | .inl _ => rfl | .inr ⟨i, _⟩ => i.elim
  let iP := WordInterface.protocol party back
  have hreqState : ComputableInPolyTime
      (fun x : PPTParam n × (iP.Channel × List Bool) × List Bool =>
        (x.1.secParam, (x.2.1.2, x.2.2)))
      (encHandlerCall (encPPTParam n) (encFinite iP.Channel) encBits)
      (encProd encUnary (encProd encBits encBits)) := by
    realize_ppt [encHandlerCall]
  refine (IsOraclePPTOn.finite_cases
      (Operation := DeviceOperation ⊕ WordInterface.empty.Channel)
      (Tag := iP.Channel) (tagEncoding := encFinite iP.Channel)
      (tag := fun x : PPTParam n × (iP.Channel × List Bool) × List Bool => x.2.1.1)
      (branch := fun c x => Sum.elim
        (fun _ => QIdealFunctionality.qWordStep party cert.stateCodec (lendP x.1.secParam)
          (fun q => F.onInput x.1.secParam q.1 q.2) (x.2.1.2, x.2.2))
        (fun _ => QIdealFunctionality.qWordStep back cert.stateCodec (lendB x.1.secParam)
          (F.onBackdoor x.1.secParam) (x.2.1.2, x.2.2)) c)
      (by realize_ppt [encHandlerCall])
      (fun | .inl _ => cert.onInput.preprocess hreqState
           | .inr _ => cert.onBackdoor.preprocess hreqState)).of_eq fun ⟨p, ⟨ch, w⟩, state⟩ => by
    rcases ch with _ | _ <;>
      simp only [qWordHandleDep, qWordHandle, QIdealFunctionality.qWordStep, qLowerWith,
        Sum.elim_inl, Sum.elim_inr] <;>
      rw [hq _ _ p.replyBound] <;>
      rfl

/-- The ideal protocol uses the same lending orders and state encoding as the
functionality. Since it makes no imported calls, the imported reply cap is immaterial. -/
theorem QIdealFunctionality.IsQPT.toQProtocol
    (h : F.IsQPT party back lendP lendB) :
    F.toQProtocol.IsQPT party back lendP lendB := by
  obtain ⟨cert⟩ := h
  have hprep : ComputableInPolyTime
      (fun x : PPTParam n × (Unit × List Bool) => (x.1.secParam, x.2.2))
      (encProd (encPPTParam n) (encProd (encFinite Unit) encBits))
      (encProd encUnary encBits) := by realize_ppt
  refine ⟨{
    codec := fun _ _ => cert.stateCodec
    own := fun _ => Function.Embedding.ofIsEmpty
    init := cert.init.preprocess
      (prepare := fun p : PPTParam n => (p.secParam, p.corrupted)) (by realize_ppt)
    handle := ideal_handle cert
    normalize := cert.normalize.comp (ComputableInPolyTime.snd (encPPTParam n) encBits)
    lendCard := HasLendCard.sum (iL := .const (WordInterface.net party))
      (iE := .const (WordInterface.net back)) (cert.lendCard_onInput.comp hprep)
      (cert.lendCard_onBackdoor.comp hprep)
    growth := fun p w => cert.growth p.secParam w
    growth_poly := by growth_poly [cert.growth_poly]
    preserve p request s result hresult := ?_
    elementary κ _ q s := match q with
      | .inl ⟨i, x⟩ => cert.elementary_onInput κ i x s
      | .inr q => cert.elementary_onBackdoor κ q s }⟩
  rcases request with ⟨ch, w⟩
  simp only [qWordHandleDep, qWordHandle] at hresult
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
  have hy' := support_qLowerWith_subset _ _ _ _ _ hy
  refine le_of_le_of_eq ?_ (congrArg
    (fun t => (cert.stateCodec.enc t).length + cert.growth p.secParam w)
    (cert.stateCodec.decode_enc s))
  rcases ch with _ | _
  · exact cert.preserve_onInput p.secParam w _ y (ProbOracleComp.support_simulate_subset _ _ hy')
  · exact cert.preserve_onBackdoor p.secParam w _ y (ProbOracleComp.support_simulate_subset _ _ hy')

end Ideal

end Cslib.Crypto.Protocols.UC.Quantum
