/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentExecutionRouter
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Predicates
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.PolyTime

/-!
# Static corruption routing for fixed quantum ports

The network port uses one bit to distinguish a request to a corrupted party from an
ordinary network request. The four word operations required by
`DepQPTCertificate.routeCorrupt` follow from the port decoders and efficient extraction
of the party index.

## Main results

* `DepRoute.Encoding.fixed` certifies the word operations for the fixed interface.
* `QProtocol.IsQPT.routeCorrupt` preserves strict QPT under static corruption routing.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Turing.MultiTapeTM DepWordInterface

namespace DepRoute

/-- The routed channel selects either a direct party activation or a tagged request.
An absent tag decodes as false, just as in the sum-port decoder. -/
private def dispatch {α : Type} (channel : Unit ⊕ Unit) (word : List Bool)
    (direct routed network : List Bool → α) : α :=
  if channel = .inl () then direct word
  else if word.headD false then network word.tail else routed word.tail

/-- The party index is the only part of the decoded request that the router inspects. -/
theorem Encoding.fixed {n : ℕ} {In Out NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) :
    Encoding (In := fun _ => In) (Out := fun _ => Out) (NQ := fun _ => NQ) (NR := fun _ => NR)
      (DepWordInterface.const (WordInterface.protocol party (WordPort.sum party net)))
      (DepWordInterface.const (WordInterface.protocol party net)) := by
  let X := PPTParam n × ((Unit ⊕ Unit) × List Bool)
  let enc := encRouteCall n (Unit ⊕ Unit)
  let raw := WordInterface.protocol party net
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnorm := raw.computable_requestNormalize
    convert! (show ComputableInPolyTime (fun x : X => dispatch x.2.1 x.2.2
        (fun w => ((Sum.inl () : Unit ⊕ Unit), raw.requestNormalize (.inl ()) w))
        (fun w => ((Sum.inl () : Unit ⊕ Unit), raw.requestNormalize (.inl ()) w))
        (fun w => ((Sum.inr () : Unit ⊕ Unit), raw.requestNormalize (.inr ()) w)))
        enc (encProd (encFinite _) encBits) by
      polytime [dispatch, enc, X, encRouteCall]) using 1
    exact funext fun ⟨_, ch, w⟩ => by rcases ch, w with ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl
  · convert! (show ComputableInPolyTime (fun x : X => dispatch x.2.1 x.2.2
        (fun w => decide ((party.queryDecoder.decode w).1 ∉ x.1.corrupted))
        (fun w => decide ((party.queryDecoder.decode w).1 ∈ x.1.corrupted))
        (fun _ => true))
        enc encBool by
      realize_ppt [dispatch, enc, X, encRouteCall]) using 1
    exact funext fun ⟨_, ch, w⟩ => by rcases ch, w with ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl
  · have hnorm := raw.computable_replyNormalize
    convert! (show ComputableInPolyTime (fun x : X × List Bool => dispatch x.1.2.1 x.1.2.2
        (fun _ => raw.replyNormalize (.inl ()) x.2)
        (fun _ => false :: raw.replyNormalize (.inl ()) x.2)
        (fun _ => true :: raw.replyNormalize (.inr ()) x.2))
        (encProd enc encBits) encBits by
      polytime [dispatch, enc, X, encRouteCall]) using 1
    exact funext fun ⟨⟨_, ch, w⟩, _⟩ => by rcases ch, w with ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl
  · convert! (show ComputableInPolyTime (fun x : X => dispatch x.2.1 x.2.2
        (fun _ => party.reply none) (fun _ => false :: party.reply none) (fun _ => []))
        enc encBits by
      polytime [dispatch, enc, X, encRouteCall]) using 1
    exact funext fun ⟨_, ch, w⟩ => by rcases ch, w with ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl

-- Exactly one of the party and adversary routes may forward a given word.
-- This also covers words outside the image of the request encoder.
private example {n : ℕ} {In Out NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR)
    (p : PPTParam n) (w : List Bool) :
    let I := DepWordInterface.const (WordInterface.protocol party (WordPort.sum party net))
    permitted (In := fun _ => In) (NQ := fun _ => NQ) p.corrupted
        (decode I (p, .inl (), w)) =
      !permitted (In := fun _ => In) (NQ := fun _ => NQ) p.corrupted
        (decode I (p, .inr (), false :: w)) := by
  change decide ((party.queryDecoder.decode w).1 ∉ p.corrupted) =
    !decide ((party.queryDecoder.decode w).1 ∈ p.corrupted)
  simp

-- A missing network tag and an explicit false tag both select the routed party.
private example {n : ℕ} {In Out NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR)
    (p : PPTParam n) :
    let I := DepWordInterface.const (WordInterface.protocol party (WordPort.sum party net))
    decode (In := fun _ => In) (NQ := fun _ => NQ) I (p, .inr (), []) =
      decode (In := fun _ => In) (NQ := fun _ => NQ) I (p, .inr (), [false]) := rfl

end DepRoute

section Machine

variable {n : ℕ} {O : ℕ → Type} {ιI : Type} {LI : ℕ → ιI → Type} {I : ιI → Type}
    {In Out NetQ NetR : Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {M : (κ : ℕ) → Finset (Fin n) →
      QMachine (O κ) (LI κ) I (Sum.elim (LP κ) (LN κ)) (protocolSpec n In Out NetQ NetR)}
    {iI : WordInterface I}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    {cardI : ℕ → ιI → ℕ} {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}

/-- The fixed-port certificate uses the same lending order for an honest party request
and for the corresponding request from the adversary. -/
def QPTCertificate.routeCorrupt
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (cert : QPTCertificate M iI (WordInterface.protocol party netPort) lendI
      (lendSum lendP lendN)) :
    QPTCertificate (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LP κ) (LN κ)))
      (fun κ C => (M κ C).routeCorrupt C)
      iI (WordInterface.protocol party (WordPort.sum party netPort)) lendI
      (lendSum lendP (lendSum lendP lendN)) :=
  DepQPTCertificate.routeCorrupt _ cert (DepRoute.Encoding.fixed party netPort hparty)

/-- Static corruption routing (`QMachine.routeCorrupt`)
preserves `QMachine.IsQPTFamily` whenever the party port exposes the decoded party index in
polynomial time, as `Machine.IsPPTFamily.routeCorrupt`. -/
theorem QMachine.IsQPTFamily.routeCorrupt
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (h : QMachine.IsQPTFamily M iI (WordInterface.protocol party netPort) lendI
      (lendSum lendP lendN)) :
    QMachine.IsQPTFamily (LE := fun κ => Sum.elim (LP κ) (Sum.elim (LP κ) (LN κ)))
      (fun κ C => (M κ C).routeCorrupt C)
      iI (WordInterface.protocol party (WordPort.sum party netPort)) lendI
      (lendSum lendP (lendSum lendP lendN)) :=
  let ⟨cert⟩ := h
  ⟨cert.routeCorrupt hparty⟩

end Machine

/-- Static corruption routing preserves
`QProtocol.IsQPT` whenever the party port exposes the decoded party index in polynomial time, as
`Protocol.IsPPT.corruptRouter`. The routed protocol is `QMachine.routeCorrupt` with no imports (the
quantum layer has no separate `corruptRouter`; `qExecMachine` uses `routeCorrupt`). Its routed
network port lends as the party port and the network port do. -/
theorem QProtocol.IsQPT.routeCorrupt {n : ℕ} {In Out NetQ NetR : Type} {O : ℕ → Type}
    {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {π : QProtocol n In Out NetQ NetR O LP LN}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (h : π.IsQPT party netPort lendP lendN) :
    QProtocol.IsQPT (LN := fun κ => Sum.elim (LP κ) (LN κ))
      (fun κ C => (π κ C).routeCorrupt C) party (WordPort.sum party netPort) lendP
      (lendSum lendP lendN) :=
  QMachine.IsQPTFamily.routeCorrupt hparty h

/-- A protocol certificate computes the number of wires lent on the party port in unary. -/
theorem QProtocol.IsQPT.lendCard_party {n : ℕ} {In Out NetQ NetR : Type} {O : ℕ → Type}
    {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
    {π : QProtocol n In Out NetQ NetR O LP LN}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    {cardP : ℕ → Fin n × In → ℕ} {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)}
    {cardN : ℕ → NetQ → ℕ} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
    (h : π.IsQPT party netPort lendP lendN) :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool => cardP x.1.secParam (party.queryDecoder.decode x.2))
      (encProd (encPPTParam n) encBits) encUnary := by
  obtain ⟨cert⟩ := h
  exact cert.lendCard.comp (g := fun x : PPTParam n × List Bool =>
    (x.1, ((Sum.inl () : Unit ⊕ Unit), x.2))) (by realize_ppt)

end Cslib.Crypto.Protocols.UC.Quantum
end
