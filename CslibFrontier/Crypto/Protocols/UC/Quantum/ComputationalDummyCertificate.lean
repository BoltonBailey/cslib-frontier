/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalDummy
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict QPT for the native quantum dummy adversary

The dummy forwards the normalized request with the original lending order and normalizes the
bounded reply. Uniform word normalization and computation of the unary lending length suffice
for the strict QPT certificate. The dummy has no private quantum wires or encoded state growth.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift

variable {n : ℕ} {ι : ℕ → Type} {L S : ∀ k, ι k → Type} {i : DepWordInterface S}
  {card : ∀ k, ι k → ℕ} {lend : ∀ k q, L k q ≃ Fin (card k q)}

private abbrev forward (L S : ∀ k, ι k → Type) :=
  fun k (_ : Finset (Fin n)) => QMachine.forward (L k) (S k)

private abbrev emptyPos : WirePos Empty := Function.Embedding.ofIsEmpty

private theorem forward_word (p : PPTParam n) (ch : i.Channel) (word state : List Bool) :
    qWordHandleDep (forward L S) i i lend lend (fun _ => emptyPos) (fun _ _ => punitWordCodec)
        p (ch, word) state =
      (fun r => (i.replyNormalize p.secParam ch r, [])) <$>
        (List.take p.replyBound <$> ProbOracleComp.query
          (spec := fun _ : (DeviceOperation ⊕ i.Channel) × List Bool => List Bool)
          (.inr ch, passWord i card p.secParam ch word)) := by
  let q := i.decodeQuery p.secParam ch word
  let pos := WirePos.frame emptyPos (card p.secParam q) (lend p.secParam q)
  unfold qWordHandleDep qWordHandle
  change _ <$> qLowerWith (i.atParam p.secParam) (lend p.secParam) pos p.replyBound
    ((StateT.lift (ProbOracleComp.query (.inr ⟨q, Function.Embedding.inr⟩)) :
      StateT Unit _ _).run ()) = _
  erw [StateT.run_lift, bind_pure_comp, qLowerWith_map, qLowerWith_query_inr]
  change (fun x : S p.secParam q × Unit => (i.reply p.secParam q x.1, [])) <$>
    ((fun a => (a, ())) <$> (i.decodeReply p.secParam q <$> (List.take p.replyBound <$>
      ProbOracleComp.query
        (spec := fun _ : (DeviceOperation ⊕ i.Channel) × List Bool => List Bool)
        (.inr (i.channel p.secParam q), encProd encBits (encList encUnary)
          (i.request p.secParam q, lentPositions pos (lend p.secParam q) Function.Embedding.inr)))))
    = _
  have hq := i.request_decodeQuery p.secParam ch word
  have hr (r : List Bool) : i.reply p.secParam q (i.decodeReply p.secParam q r) =
      i.replyNormalize p.secParam ch r := by
    rw [i.reply_decodeReply, hq.1]
  rw [show i.channel p.secParam q = ch from hq.1,
    show i.request p.secParam q = i.requestNormalize p.secParam ch word from hq.2,
    lentPositions_frame_inr emptyPos (lend p.secParam q)]
  simp only [Functor.map_map, hr, passWord, q]

private theorem forward_handle (hnorm : i.UniformNormalization) (hcard : HasLendCard n i card) :
    IsOraclePPTOn (inputEnc n i.Channel) (encProd encBits encBits)
      (fun x => qWordHandleDep (forward L S) i i lend lend (fun _ => emptyPos)
        (fun _ _ => punitWordCodec) x.1 x.2.1 x.2.2) := by
  let Call := Input n i.Channel
  let enc := inputEnc n i.Channel
  refine IsOraclePPTOn.finite_cases (input := enc) (tagEncoding := encFinite _)
    (tag := fun x : Call => x.2.1.1)
    (branch := fun ch x => qWordHandleDep (forward L S) i i lend lend
      (fun _ => emptyPos) (fun _ _ => punitWordCodec) x.1 (ch, x.2.1.2) x.2.2)
    (by unfold enc inputEnc encHandlerCall; realize_ppt) ?_
  intro ch
  have hpass := passWord_ppt i.Channel hnorm hcard ch
  have hreply := hnorm.reply
  have hpost : ComputableInPolyTime
      (fun x : Call × List Bool => (i.replyNormalize x.1.1.secParam ch x.2, []))
      (encProd enc encBits) (encProd encBits encBits) := by
    unfold enc inputEnc encHandlerCall normInput at *
    realize_ppt
  have hq := IsOraclePPTOn.query_take (.inr ch : DeviceOperation ⊕ i.Channel) hpass cap_ppt
  exact (hq.map_with hpost).of_eq (fun x => (forward_word (lend := lend) x.1 ch x.2.1.2 x.2.2).symm)

private def forwardCertificate (hnorm : i.UniformNormalization) (hcard : HasLendCard n i card) :
    DepQPTCertificate (forward (n := n) L S) i i lend lend where
  codec _ _ := punitWordCodec
  own _ := emptyPos
  init := by simp only [forward, QMachine.forward, punitWordCodec, map_pure]; realize_ppt
  handle := forward_handle hnorm hcard
  normalize := ComputableInPolyTime.const []
  lendCard := hcard
  growth _ _ := 0
  growth_poly := .const _
  preserve := by
    rintro p ⟨ch, word⟩ s result hr
    erw [forward_word (lend := lend), OracleComp.mem_supportWith_map_iff] at hr
    obtain ⟨_, _, rfl⟩ := hr
    exact Nat.zero_le _
  elementary k _ q s := by
    change Unit at s
    let call := ProbOracleComp.query (spec := QPorts (Empty ⊕ L k q) (L k) (S k))
      (.inr ⟨q, Function.Embedding.inr⟩)
    change OracleComp.QueriesSatisfy IsElementaryReq ((StateT.lift call : StateT Unit _ _).run s)
    rw [StateT.run_lift, bind_pure_comp, OracleComp.queriesSatisfy_map_iff]
    exact OracleComp.QueriesSatisfy.query trivial

/-- Forwarding requires no encoded state. The same certificate works for all corruption sets. -/
theorem exists_forwardCertificate (hnorm : i.UniformNormalization) (hcard : HasLendCard n i card) :
    ∃ a : DepQPTCertificate (fun k (_ : Finset (Fin n)) => QMachine.forward (L k) (S k))
      i i lend lend, a.BoundedGrowth ∧ ∀ k C s, ((a.codec k C).enc s).length = 0 :=
  ⟨forwardCertificate hnorm hcard, ⟨fun _ => 0, .const _, fun _ _ => Nat.le_refl _⟩,
    fun _ _ _ => rfl⟩

/-- Forwarding returns a normalized prefix of the incoming word. Its length is polynomial
in the encoded parameter, including the imported reply limit. -/
theorem dummyAdversary_replyBounded {B : Boundary n} {N : Network} (w : RoutedPort B N)
    (hnorm : w.words.UniformNormalization) :
    Presentation.ReplyBounded (B := dummyBoundary w) w (dummyAdversary w) := by
  obtain ⟨bound, hpoly, fits⟩ := hnorm.exists_reply_take_bound n
  refine ⟨bound, hpoly, fun p q pos s x hx => ?_⟩
  change x ∈ OracleComp.support (qLowerWith (w.words.atParam p.secParam) (w.lend p.secParam)
    pos p.replyBound ((QMachine.forward _ _).handle q |>.run s)) at hx
  simp only [QMachine.forward] at hx
  erw [StateT.run_lift, bind_pure_comp, qLowerWith_map, qLowerWith_query_inr] at hx
  simp only [Functor.map_map] at hx
  obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
  exact fits p q v

/-- The actual forwarding adversary is eligible under the unrestricted profile if its routed
word port has uniform normalization and computable unary lending length. -/
theorem Profile.eligible_all_dummy {B : Boundary n} {N : Network} (w : RoutedPort B N)
    (hnorm : w.words.UniformNormalization) (hcard : HasLendCard n w.words w.card) :
    (Profile.all (B := dummyBoundary w) w).Eligible (dummyAdversary w) :=
  let ⟨cert, _⟩ := exists_forwardCertificate (lend := w.lend) hnorm hcard
  ⟨⟨cert⟩, trivial⟩

end Cslib.Crypto.Protocols.UC.Quantum.Computational
