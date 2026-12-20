/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftLower

/-!
# Word laws for pass-through ports

## Main definitions

* `DepLift.machine` adds a pass-through port to a security-dependent machine family.
* `DepLift.liftedStep` is the resulting word handler.

## Main results

* `DepLift.liftedStep_left` forwards the added port with request and reply normalization.
* `DepLift.liftedStep_right` runs the original handler with relabeled imports.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.DepLift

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

/-- Add a port that passes through the machine without changing its private state. -/
abbrev machine (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LR κ) (R κ) (LE κ) (E κ))
    (L : (κ : ℕ) → ιL κ → Type) (LL : (κ : ℕ) → ιL κ → Type) :=
  fun κ C => (M κ C).liftRight (LL κ) (L κ)

/-- A handler call contains its parameters, tagged request, and encoded state. -/
abbrev Input (n : ℕ) (Ch : Type) := PPTParam n × (Ch × List Bool) × List Bool

/-- Serialize the handler parameters, then its tagged word request and state. -/
abbrev inputEnc (n : ℕ) (Ch : Type) [Finite Ch] : Input n Ch ↪ List Bool :=
  encHandlerCall (encPPTParam n) (encFinite Ch) encBits

/-- The word handler of the lifted machine uses the original private state codec. -/
abbrev liftedStep (cert : DepQPTCertificate M iR iE lendR lendE)
    (iL : DepWordInterface L) (lendL : ∀ κ q, LL κ q ≃ Fin (cardL κ q))
    (p : PPTParam n) (req : (iL.Channel ⊕ iE.Channel) × List Bool) (s : List Bool) :=
  qWordHandleDep (machine M L LL) (iL.sum iR) (iL.sum iE) (lendSum lendL lendR)
    (lendSum lendL lendE) cert.own cert.codec p req s

/-- Encode the normalized request and the consecutive unary positions of the lent wires. -/
abbrev passWord (iL : DepWordInterface L) (cardL : ∀ κ, ιL κ → ℕ)
    (κ : ℕ) (ch : iL.Channel) (w : List Bool) : List Bool :=
  encProd encBits (encList encUnary)
    (iL.requestNormalize κ ch w, List.range (cardL κ (iL.decodeQuery κ ch w)))

/-- Forward a decoded request through an arbitrary channel map. The lent wires occupy
exactly the initial consecutive positions. The reply is truncated before normalization,
and the state word is the encoding of the unchanged private state. -/
theorem forwardWord_eq {O Ch σ : Type} (i : DepWordInterface L)
    (lend : ∀ k q, LL k q ≃ Fin (cardL k q)) (own : WirePos O) (tag : i.Channel → Ch)
    (k cap : ℕ) (ch : i.Channel) (w : List Bool) (enc : σ → List Bool) (s : σ) :
    let q := i.decodeQuery k ch w
    let pos := WirePos.frame own (cardL k q) (lend k q)
    (fun x : L k q × σ => (i.reply k q x.1, enc x.2)) <$>
      ((fun a => (a, s)) <$> (i.decodeReply k q <$> (List.take cap <$>
        ProbOracleComp.query
          (spec := fun _ : (DeviceOperation ⊕ Ch) × List Bool => List Bool)
          (.inr (tag (i.channel k q)), encProd encBits (encList encUnary)
            (i.request k q, lentPositions pos (lend k q) Function.Embedding.inr))))) =
      (fun r => (i.replyNormalize k ch r, enc s)) <$>
        (List.take cap <$> ProbOracleComp.query
          (spec := fun _ : (DeviceOperation ⊕ Ch) × List Bool => List Bool)
          (.inr (tag ch), passWord i cardL k ch w)) := by
  dsimp only
  have hq := i.request_decodeQuery k ch w
  simp only [lentPositions_frame_inr, hq.1, hq.2, Functor.map_map, i.reply_decodeReply, passWord]

/-- The pass-through branch normalizes both words and preserves the decoded private state. -/
theorem liftedStep_left (cert : DepQPTCertificate M iR iE lendR lendE)
    (p : PPTParam n) (ch : iL.Channel) (w s : List Bool) :
    liftedStep cert iL lendL p (.inl ch, w) s =
      (fun r => (iL.replyNormalize p.secParam ch r,
        (cert.codec p.secParam p.corrupted).enc ((cert.codec p.secParam p.corrupted).decode s))) <$>
        (List.take p.replyBound <$>
          ProbOracleComp.query
            (spec := fun _ : (DeviceOperation ⊕ (iL.Channel ⊕ iR.Channel)) × List Bool => List Bool)
            (.inr (.inl ch), passWord iL cardL p.secParam ch w)) := by
  let c := cert.codec p.secParam p.corrupted
  exact forwardWord_eq iL lendL (cert.own p.secParam) Sum.inl p.secParam p.replyBound ch w
    c.enc (c.decode s)

/-- The original branch relabels its requests in the extended import interface. -/
theorem liftedStep_right (cert : DepQPTCertificate M iR iE lendR lendE)
    (p : PPTParam n) (ch : iE.Channel) (w s : List Bool) :
    liftedStep cert iL lendL p (.inr ch, w) s =
      ProbOracleComp.simulate (importWord Sum.inr p.replyBound)
        (qWordHandleDep M iR iE lendR lendE cert.own cert.codec p (ch, w) s) := by
  let c : WordCodec ((M p.secParam p.corrupted).liftRight (LL p.secParam) (L p.secParam)).State :=
    cert.codec p.secParam p.corrupted
  change (fun out => (iE.reply p.secParam (iE.decodeQuery p.secParam ch w) out.1, c.enc out.2)) <$>
    qLowerWith ((iL.atParam p.secParam).sum (iR.atParam p.secParam))
      (lendSum lendL lendR p.secParam)
      (WirePos.frame (cert.own p.secParam) (cardE p.secParam (iE.decodeQuery p.secParam ch w))
        (lendE p.secParam (iE.decodeQuery p.secParam ch w)) :
        WirePos (O p.secParam ⊕ Sum.elim (LL p.secParam) (LE p.secParam)
          (.inr (iE.decodeQuery p.secParam ch w))))
      p.replyBound
      ((((M p.secParam p.corrupted).liftRight (LL p.secParam) (L p.secParam)).handle
        (.inr (iE.decodeQuery p.secParam ch w))).run (c.decode s)) = _
  rw [qLowerWith_liftRight_handle_inr]
  simp only [qWordHandleDep, qWordHandle, ProbOracleComp.simulate_map]
  rfl

end Cslib.Crypto.Protocols.UC.Quantum.DepLift
end
