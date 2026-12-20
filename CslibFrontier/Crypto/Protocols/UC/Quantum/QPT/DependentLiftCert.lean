/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLift
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentPorts
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict QPT certificates for pass-through ports

For a new port on the left, the machine forwards the normalized request and the lent wires,
then normalizes the reply. It preserves its private state. Old requests use the original
handler under the right injection. The port codecs at each security parameter need a single
polynomial-time normalizer across parameters. The same uniformity is needed to compute the
number of lent wires in unary (`HasLendCard`).

## Main results

* `DepLift.cap_ppt` reads the unary reply bound of a handler call.
* `DepLift.passWord_ppt` computes the forwarded word inside a tagged handler call.
* `DepLift.forwardWord_ppt` and `DepLift.relabelWord_ppt` certify the two handler branches.
* `HasLendCard.sum` combines the lending counts for two interfaces.
* `HasLendCard.of_sum_left` and `HasLendCard.of_sum_right` recover either channel's count.
* `HasLendCard.netSum` dispatches on the first bit of a single network channel.
* `DepQPTCertificate.liftRight` extends a machine's strict QPT certificate with a uniformly
  normalizable pass-through port whose lending count is computable in polynomial time.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface
open scoped Cslib.OracleSpec

variable {n : ℕ} {O ιL ιR ιE : ℕ → Type}
  {LL L : (κ : ℕ) → ιL κ → Type} {LR R : (κ : ℕ) → ιR κ → Type}
  {LE E : (κ : ℕ) → ιE κ → Type}
  {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LR κ) (R κ) (LE κ) (E κ)}
  {iL : DepWordInterface L} {iR : DepWordInterface R} {iE : DepWordInterface E}
  {cardL : ∀ κ, ιL κ → ℕ} {lendL : ∀ κ q, LL κ q ≃ Fin (cardL κ q)}
  {cardR : ∀ κ, ιR κ → ℕ} {lendR : ∀ κ q, LR κ q ≃ Fin (cardR κ q)}
  {cardE : ∀ κ, ιE κ → ℕ} {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}

/-- Compute the number of lent wires on a sum interface by dispatching on its channel. -/
theorem HasLendCard.sum (hL : HasLendCard n iL cardL) (hE : HasLendCard n iE cardE) :
    HasLendCard n (iL.sum iE) (fun κ => Sum.elim (cardL κ) (cardE κ)) := by
  let X := PPTParam n × ((iL.Channel ⊕ iE.Channel) × List Bool)
  let enc := encProd (encPPTParam n) (encProd (encFinite (iL.Channel ⊕ iE.Channel)) encBits)
  refine ComputableInPolyTime.finite_cases (input := enc) (tagEncoding := encFinite _)
    (tag := fun x : X => x.2.1)
    (branch := fun ch x => Sum.elim (cardL x.1.secParam) (cardE x.1.secParam)
      ((iL.sum iE).decodeQuery x.1.secParam ch x.2.2)) (by realize_ppt [enc]) ?_
  rintro (ch | ch)
  · exact hL.comp (g := fun x : X => (x.1, ch, x.2.2)) (by realize_ppt [enc])
  · exact hE.comp (g := fun x : X => (x.1, ch, x.2.2)) (by realize_ppt [enc])

/-- Restrict a sum interface's lending count to its left port. -/
theorem HasLendCard.of_sum_left
    (h : HasLendCard n (iL.sum iE) (fun κ => Sum.elim (cardL κ) (cardE κ))) :
    HasLendCard n iL cardL :=
  h.comp (g := fun x : PPTParam n × (iL.Channel × List Bool) =>
    (x.1, Sum.inl x.2.1, x.2.2)) (by realize_ppt)

/-- Restrict a sum interface's lending count to its right port. -/
theorem HasLendCard.of_sum_right
    (h : HasLendCard n (iL.sum iE) (fun κ => Sum.elim (cardL κ) (cardE κ))) :
    HasLendCard n iE cardE :=
  h.comp (g := fun x : PPTParam n × (iE.Channel × List Bool) =>
    (x.1, Sum.inr x.2.1, x.2.2)) (by realize_ppt)

/-- Compute the lending count for two ports sharing one network channel.
A leading bit selects the port. The empty word selects the left port with empty payload. -/
theorem HasLendCard.netSum {α β γ δ : Type} {a : WordPort α β} {b : WordPort γ δ}
    {ca : ℕ → α → ℕ} {cb : ℕ → γ → ℕ}
    (ha : HasLendCard n (.const (WordInterface.net a)) ca)
    (hb : HasLendCard n (.const (WordInterface.net b)) cb) :
    HasLendCard n (.const (WordInterface.net (a.sum b)))
      (fun k => Sum.elim (ca k) (cb k)) := by
  let X := PPTParam n × (Unit × List Bool)
  let enc := encProd (encPPTParam n) (encProd (encFinite Unit) encBits)
  have prep : ComputableInPolyTime (fun x : X => (x.1, (), x.2.2.tail)) enc enc := by
    realize_ppt [enc]
  have hcond : ComputableInPolyTime (fun x : X => x.2.2.headD false) enc encBool := by
    realize_ppt [enc]
  unfold HasLendCard
  convert! ComputableInPolyTime.ite hcond (hb.comp prep) (ha.comp prep) using 1
  funext ⟨p, ⟨⟩, w⟩
  rcases w with _ | ⟨_ | _, w⟩ <;> rfl

namespace DepLift

/-- Extract the unary reply bound from a handler call on any finite channel alphabet. -/
theorem cap_ppt {Ch : Type} [Finite Ch] :
    ComputableInPolyTime (fun x : Input n Ch => x.1.replyBound) (inputEnc n Ch) encUnary := by
  realize_ppt [inputEnc, encHandlerCall]

variable (cert : DepQPTCertificate M iR iE lendR lendE)
variable (hnorm : iL.UniformNormalization) (hcard : HasLendCard n iL cardL)

/-- Construct the forwarded request and its ordered wire list in polynomial time.
The enclosing handler may use any finite channel alphabet. -/
theorem passWord_ppt (Ch : Type) [Finite Ch] (hnorm : iL.UniformNormalization)
    (hcard : HasLendCard n iL cardL) (ch : iL.Channel) :
    ComputableInPolyTime
      (fun x : Input n Ch => passWord iL cardL x.1.secParam ch x.2.1.2)
      (inputEnc n Ch) encBits := by
  let Call := Input n Ch
  let enc := inputEnc n Ch
  have hreq := hnorm.request
  unfold normInput at hreq
  have hw : ComputableInPolyTime (fun x : Call => iL.requestNormalize x.1.secParam ch x.2.1.2)
      enc encBits := by realize_ppt [enc, inputEnc, encHandlerCall]
  have hn := hcard.comp (encIn := enc) (g := fun x : Call => (x.1, ch, x.2.1.2))
    (by realize_ppt [enc, inputEnc, encHandlerCall])
  exact (ComputableInPolyTime.of_eq
    (encIn := encProd encBits (encList encUnary)) (encOut := encBits)
    (f := fun x => encProd encBits (encList encUnary) x) fun _ => rfl).comp
      (hw.prod (ComputableInPolyTime.range.comp hn))

/-- Forward one fixed channel, normalizing the reply after truncation and
re-encoding the unchanged state. The outer machine may add other channels. -/
theorem forwardWord_ppt (Ch : Type) [Finite Ch] {I : Type} [Finite I] [DecidableEq I]
    (cert : DepQPTCertificate M iR iE lendR lendE)
    (hnorm : iL.UniformNormalization) (hcard : HasLendCard n iL cardL)
    (target : I) (ch : iL.Channel) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ I)
      (inputEnc n Ch) (encProd encBits encBits)
      (fun x : Input n Ch =>
        (fun r => (iL.replyNormalize x.1.secParam ch r,
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))) <$>
        (List.take x.1.replyBound <$>
          ProbOracleComp.query (.inr target, passWord iL cardL x.1.secParam ch x.2.1.2))) := by
  have hr := hnorm.reply
  unfold normInput at hr
  have hs := cert.normalize
  exact (IsOraclePPTOn.query_take (Sum.inr target : DeviceOperation ⊕ I)
    (passWord_ppt Ch hnorm hcard ch) cap_ppt).map_with
    (by realize_ppt [inputEnc, encHandlerCall])

/-- Run a certified handler on one fixed channel, relabeling its imports and
using the caller's cap on replies. -/
theorem relabelWord_ppt (Ch : Type) [Finite Ch] {I : Type} [Finite I] [DecidableEq I]
    (cert : DepQPTCertificate M iR iE lendR lendE) (tag : iR.Channel → I) (ch : iE.Channel) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ I)
      (inputEnc n Ch) (encProd encBits encBits)
      (fun x : Input n Ch => ProbOracleComp.simulate (importWord tag x.1.replyBound)
        (qWordHandleDep M iR iE lendR lendE cert.own cert.codec x.1 (ch, x.2.1.2) x.2.2)) := by
  have hbase := cert.handle.preprocess (input := inputEnc n Ch)
    (prepare := fun x : Input n Ch => (x.1, (ch, x.2.1.2), x.2.2))
    (by realize_ppt [inputEnc, encHandlerCall])
  exact hbase.isOraclePPTOn_simulate
    (operationEncoding := encFinite (DeviceOperation ⊕ iR.Channel))
    (handler := fun x : Input n Ch => importWord tag x.1.replyBound)
    (prepare := id) ComputableInPolyTime.id' (importWord_ppt tag cap_ppt)

include hnorm hcard in
private theorem handle_ppt :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (iL.Channel ⊕ iR.Channel))
      (inputEnc n (iL.Channel ⊕ iE.Channel)) (encProd encBits encBits)
      (fun x => liftedStep cert iL lendL x.1 x.2.1 x.2.2) := by
  let Call := Input n (iL.Channel ⊕ iE.Channel)
  let enc := inputEnc n (iL.Channel ⊕ iE.Channel)
  refine IsOraclePPTOn.finite_cases (input := enc) (tagEncoding := encFinite _)
    (tag := fun x : Call => x.2.1.1)
    (branch := fun ch x => liftedStep cert iL lendL x.1 (ch, x.2.1.2) x.2.2)
    (by realize_ppt [enc, inputEnc, encHandlerCall]) ?_
  rintro (ch | ch)
  · exact (forwardWord_ppt _ cert hnorm hcard (.inl ch) ch).of_eq
      (fun x => (liftedStep_left (lendL := lendL) cert x.1 ch x.2.1.2 x.2.2).symm)
  · exact (relabelWord_ppt _ cert Sum.inr ch).of_eq
      (fun x => (liftedStep_right (iL := iL) (lendL := lendL) cert x.1 ch x.2.1.2 x.2.2).symm)

end DepLift

open DepLift

/-- A strict uniform machine remains strict uniform QPT under the actual
pass-through construction at every security parameter. -/
@[expose] def DepQPTCertificate.liftRight (cert : DepQPTCertificate M iR iE lendR lendE)
    (iL : DepWordInterface L) (lendL : ∀ κ q, LL κ q ≃ Fin (cardL κ q))
    (hnorm : iL.UniformNormalization) (hcard : HasLendCard n iL cardL) :
    DepQPTCertificate (machine M L LL) (iL.sum iR) (iL.sum iE)
      (lendSum lendL lendR) (lendSum lendL lendE) where
  codec := cert.codec
  own := cert.own
  init := cert.init
  handle := by exact DepLift.handle_ppt cert (lendL := lendL) hnorm hcard
  normalize := cert.normalize
  lendCard := hcard.sum cert.lendCard
  growth := cert.growth
  growth_poly := cert.growth_poly
  preserve p := by
    rintro ⟨ch | ch, w⟩ s result hresult
    · change (M p.secParam p.corrupted).State at s
      change result ∈ OracleComp.support (liftedStep cert iL lendL p (.inl ch, w)
        ((cert.codec p.secParam p.corrupted).enc s)) at hresult
      rw [liftedStep_left, WordCodec.decode_enc, OracleComp.mem_supportWith_map_iff] at hresult
      obtain ⟨_, _, rfl⟩ := hresult
      exact Nat.le_add_right _ _
    · change (M p.secParam p.corrupted).State at s
      change result ∈ OracleComp.support (liftedStep cert iL lendL p (.inr ch, w)
        ((cert.codec p.secParam p.corrupted).enc s)) at hresult
      rw [liftedStep_right] at hresult
      exact cert.preserve p (ch, w) s result (ProbOracleComp.support_simulate_subset _ _ hresult)
  elementary κ C q s := by
    rcases q with l | e
    · refine Eq.mpr (congrArg (OracleComp.QueriesSatisfy IsElementaryReq)
        (QMachine.liftRight_handle_inl (LL κ) (L κ) (M κ C) l s).symm) ?_
      exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (OracleComp.QueriesSatisfy.query trivial)
    · refine queriesSatisfy_simulate_forward (handler := liftImports (LL κ) (L κ))
        (cert.elementary κ C e s) (fun _ => rfl) fun _ _ => ?_
      exact ProbOracleComp.QueriesSatisfy.query trivial

end Cslib.Crypto.Protocols.UC.Quantum
end
