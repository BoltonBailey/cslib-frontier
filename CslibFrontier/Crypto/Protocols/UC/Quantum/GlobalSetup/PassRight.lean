/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Forwarding
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentPorts
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict quantum polynomial time for direct setup calls

A simulator imports a network and a shared setup. Its caller needs to reach the
same setup directly. `QMachine.passRight` adds this route without changing the
imports or the simulator's private state. All three interfaces may have replies
whose types depend on the request.

`DepQPTCertificate.passRight` needs a uniform word normalizer and computable
lending counts for the setup. `QMachine.IsDepReplyBounded.passRight` adds the
length bound for normalized setup replies to the original bound.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

variable {n : ℕ} {O ιL ιR ιE : ℕ → Type}
  {LL L : (k : ℕ) → ιL k → Type} {LR R : (k : ℕ) → ιR k → Type}
  {LE E : (k : ℕ) → ιE k → Type}
  {M : (k : ℕ) → Finset (Fin n) → QMachine (O k) (Sum.elim (LL k) (LR k))
    (L k ⊕ₒ R k) (LE k) (E k)}
  {iL : DepWordInterface L} {iR : DepWordInterface R} {iE : DepWordInterface E}
  {cardL : ∀ k, ιL k → ℕ} {lendL : ∀ k q, LL k q ≃ Fin (cardL k q)}
  {cardR : ∀ k, ιR k → ℕ} {lendR : ∀ k q, LR k q ≃ Fin (cardR k q)}
  {cardE : ∀ k, ιE k → ℕ} {lendE : ∀ k q, LE k q ≃ Fin (cardE k q)}

variable (cert : DepQPTCertificate M (iL.sum iR) iE (lendSum lendL lendR) lendE)

private theorem passRight_word (p : PPTParam n) (ch : iR.Channel) (w s : List Bool) :
    qWordHandleDep (fun k C => (M k C).passRight) (iL.sum iR) (iE.sum iR)
        (lendSum lendL lendR) (lendSum lendE lendR) cert.own cert.codec p (.inr ch, w) s =
      (fun r => (iR.replyNormalize p.secParam ch r,
        (cert.codec p.secParam p.corrupted).enc ((cert.codec p.secParam p.corrupted).decode s))) <$>
        (List.take p.replyBound <$>
          ProbOracleComp.query
            (spec := fun _ : (DeviceOperation ⊕ (iL.Channel ⊕ iR.Channel)) × List Bool => List Bool)
            (.inr (.inr ch), passWord iR cardR p.secParam ch w)) := by
  let c := cert.codec p.secParam p.corrupted
  exact forwardWord_eq iR lendR (cert.own p.secParam) Sum.inr p.secParam p.replyBound ch w
    c.enc (c.decode s)

private theorem passRight_handle_ppt (hnorm : iR.UniformNormalization)
    (hcard : HasLendCard n iR cardR) :
    IsOraclePPTOn (inputEnc n (iE.Channel ⊕ iR.Channel)) (encProd encBits encBits)
      (fun x => qWordHandleDep (fun k C => (M k C).passRight) (iL.sum iR) (iE.sum iR)
        (lendSum lendL lendR) (lendSum lendE lendR) cert.own cert.codec x.1 x.2.1 x.2.2) := by
  let Call := Input n (iE.Channel ⊕ iR.Channel)
  let enc := inputEnc n (iE.Channel ⊕ iR.Channel)
  refine IsOraclePPTOn.finite_cases (input := enc) (tagEncoding := encFinite _)
    (tag := fun x : Call => x.2.1.1)
    (branch := fun ch x => qWordHandleDep (fun k C => (M k C).passRight) (iL.sum iR) (iE.sum iR)
      (lendSum lendL lendR) (lendSum lendE lendR) cert.own cert.codec x.1 (ch, x.2.1.2) x.2.2)
    (by realize_ppt [enc, inputEnc, encHandlerCall]) ?_
  rintro (ch | ch)
  · exact cert.handle.preprocess (input := enc)
      (prepare := fun x : Call => (x.1, (ch, x.2.1.2), x.2.2))
      (by realize_ppt [enc, inputEnc, encHandlerCall])
  · exact (forwardWord_ppt _ cert hnorm hcard (.inr ch) ch).of_eq
      (fun x => (passRight_word cert x.1 ch x.2.1.2 x.2.2).symm)

/-- Exposing the right import preserves the original codec, layout and growth bound.
The additional branch forwards the request with its ordered wire loan. -/
@[expose] def DepQPTCertificate.passRight (hnorm : iR.UniformNormalization)
    (hcard : HasLendCard n iR cardR) :
    DepQPTCertificate (fun k C => (M k C).passRight) (iL.sum iR) (iE.sum iR)
      (lendSum lendL lendR) (lendSum lendE lendR) where
  codec := cert.codec
  own := cert.own
  init := cert.init
  handle := by exact passRight_handle_ppt cert hnorm hcard
  normalize := cert.normalize
  lendCard := by exact cert.lendCard.sum hcard
  growth := cert.growth
  growth_poly := cert.growth_poly
  preserve p := by
    rintro ⟨ch | ch, w⟩ s out h
    · exact cert.preserve p (ch, w) s out h
    · change (M p.secParam p.corrupted).State at s
      change out ∈ OracleComp.support (qWordHandleDep (fun k C => (M k C).passRight)
        (iL.sum iR) (iE.sum iR) (lendSum lendL lendR) (lendSum lendE lendR)
        cert.own cert.codec p (.inr ch, w) ((cert.codec p.secParam p.corrupted).enc s)) at h
      rw [passRight_word] at h
      supp_cases h [WordCodec.decode_enc]
      exact Nat.le_add_right _ _
  elementary k C q s := by
    rcases q with q | q
    · exact cert.elementary k C q s
    · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (OracleComp.QueriesSatisfy.query trivial)

/-- The added port normalizes a bounded prefix of the imported reply. Its contribution
to the reply bound is independent of the request, private state and wire placement. -/
theorem QMachine.IsDepReplyBounded.passRight
    (h : QMachine.IsDepReplyBounded M (iL.sum iR) iE (lendSum lendL lendR))
    (hnorm : iR.UniformNormalization) :
    QMachine.IsDepReplyBounded (fun k C => (M k C).passRight)
      (iL.sum iR) (iE.sum iR) (lendSum lendL lendR) := by
  obtain ⟨b, hb, hfit⟩ := h
  obtain ⟨g, hg, hnorm⟩ := hnorm.exists_reply_take_bound n
  refine ⟨fun p => b p + g p, hb.add hg, fun p q pos s x hx => ?_⟩
  rcases q with j | j
  · exact Nat.le_add_right_of_le (hfit p j pos s x hx)
  · rw [QMachine.passRight_handle_inr, qLowerWith_map] at hx
    erw [qLowerWith_query_inr] at hx
    supp_cases hx [DepWordInterface.atParam, WordInterface.sum, OracleSpec.sum]
    exact Nat.le_add_left_of_le (hnorm p j _)

end Cslib.Crypto.Protocols.UC.Quantum
