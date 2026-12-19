/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT

/-!
# Word handlers for security-dependent quantum UC

The handler forwards a device request or executes a certified activation on the fixed
word alphabet of a security-dependent port.

## Main definitions

* `qLinkHandleDepWith` interprets one request with a specified device reply projection.

## Main results

* `DepQPTCertificate.preserve_qLinkHandle` preserves state encoding and the growth bound.
* `isOraclePPTOn_qLinkHandleDep_take_one` certifies the interpreter with one-bit device replies.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

variable {n : ℕ} {O : ℕ → Type} {ιI ιS : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {L S : (κ : ℕ) → ιS κ → Type}
  {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (L κ) (S κ)}
  {iI : DepWordInterface I} {iS : DepWordInterface S}
  {cardI : (κ : ℕ) → ιI κ → ℕ} {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)}
  {cardS : (κ : ℕ) → ιS κ → ℕ} {lendS : ∀ κ q, L κ q ≃ Fin (cardS κ q)}

/-- Interpret a device request or port activation in the linked word machine. -/
abbrev qLinkHandleDepWith (read : List Bool → List Bool)
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (L κ) (S κ))
    (iI : DepWordInterface I) (iS : DepWordInterface S)
    (lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i))
    (lendS : ∀ κ q, L κ q ≃ Fin (cardS κ q)) (own : ∀ κ, WirePos (O κ))
    (codec : DepQStateCodec M) (p : PPTParam n) :
    (DeviceOperation ⊕ iS.Channel) × List Bool → List Bool →
      FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (List Bool × List Bool) :=
  qLinkHandleWith read (fun _ => M p.secParam) (iI.atParam p.secParam) (iS.atParam p.secParam)
    (fun _ => lendI p.secParam) (fun _ => lendS p.secParam) (fun _ => own p.secParam)
    (fun _ => codec p.secParam) p

/-- Each linked request preserves canonical state words within the certified growth bound. -/
theorem DepQPTCertificate.preserve_qLinkHandle {read : List Bool → List Bool}
    (b : DepQPTCertificate M iI iS lendI lendS) (p : PPTParam n)
    (req : (DeviceOperation ⊕ iS.Channel) × List Bool) (state : List Bool)
    (hstate : state ∈ Set.range (b.codec p.secParam p.corrupted).enc)
    (result : List Bool × List Bool)
    (hr : result ∈ OracleComp.support
      (qLinkHandleDepWith read M iI iS lendI lendS b.own b.codec p req state)) :
    result.2 ∈ Set.range (b.codec p.secParam p.corrupted).enc ∧
      result.2.length ≤ state.length + b.growth p (callDecoder.decode req.2).1 := by
  rcases req with ⟨d | c, w⟩
  · change result ∈ OracleComp.support ((·, state) <$> _) at hr
    obtain ⟨r, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact ⟨hstate, Nat.le_add_right _ _⟩
  · exact b.preserve_qWordHandle p (c, (callDecoder.decode w).1) state hstate result
      (ProbOracleComp.support_simulate_subset _ _ hr)

/-- The one-bit device interpreter runs in strict oracle polynomial time. -/
theorem isOraclePPTOn_qLinkHandleDep_take_one (cert : DepQPTCertificate M iI iS lendI lendS)
    {Caller : Type} {input : Caller ↪ List Bool}
    {param : Caller → PPTParam n} (hparam : ComputableInPolyTime param input (encPPTParam n)) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ iI.Channel)
      (encHandlerCall input (encFinite (DeviceOperation ⊕ iS.Channel)) encBits)
      (encProd encBits encBits)
      (fun x : Caller × ((DeviceOperation ⊕ iS.Channel) × List Bool) × List Bool =>
        qLinkHandleDepWith (List.take 1) M iI iS lendI lendS cert.own cert.codec
          (param x.1) x.2.1 x.2.2) := by
  let Call := Caller × ((DeviceOperation ⊕ iS.Channel) × List Bool) × List Bool
  let enc := encHandlerCall input (encFinite (DeviceOperation ⊕ iS.Channel)) encBits
  have hw : ComputableInPolyTime (fun x : Call => x.2.1.2) enc encBits := by
    realize_ppt [enc, encHandlerCall]
  refine IsOraclePPTOn.finite_cases (tag := fun x : Call => x.2.1.1)
    (branch := fun choice (x : Call) =>
      qLinkHandleDepWith (List.take 1) M iI iS lendI lendS cert.own cert.codec (param x.1)
        (choice, x.2.1.2) x.2.2)
    (tagEncoding := encFinite _) (by realize_ppt [encHandlerCall]) fun choice => ?_
  rcases choice with d | c
  · simp only [qLinkHandleDepWith, qLinkHandleWith]
    have hreq : ComputableInPolyTime
        (fun x : Call => remapWord (Ch := iI.Channel) (2 * ·) (.inl d, x.2.1.2)) enc encBits :=
      (computable_remapWord (Ch := iI.Channel) (φ := fun (_ : Call) n => 2 * n)
        (by realize_ppt)).comp
        (ComputableInPolyTime.id'.prod
          ((ComputableInPolyTime.const (Sum.inl d : DeviceOperation ⊕ iI.Channel)).prod hw))
    simpa only [remapQuery] using
      (IsOraclePPTOn.query_take (Sum.inl d : DeviceOperation ⊕ iI.Channel)
        hreq (ComputableInPolyTime.const (encIn := enc) 1)).map_with
        (f := fun (x : Call) (r : List Bool) => (r, x.2.2)) (by realize_ppt [enc, encHandlerCall])
  · simp only [qLinkHandleDepWith, qLinkHandleWith]
    exact IsOraclePPTOn.simulate_remapQuery
      (cert.handle.preprocess (input := enc)
        (prepare := fun x : Call => (param x.1, (c, (callDecoder.decode x.2.1.2).1), x.2.2))
        (by
          have hd := callDecoder.computableInPolyTime.comp hw
          realize_ppt [enc, encHandlerCall]))
      (computable_linkShift.comp
        (((callDecoder.computableInPolyTime.comp
          (hw.comp (ComputableInPolyTime.fst _ _))).snd').prod (ComputableInPolyTime.snd _ _)))

end Cslib.Crypto.Protocols.UC.Quantum
end
