/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Simulator
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentInterface
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Lowering
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftLower
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.Simulate
import CslibFrontier.Tactic.RealizePPT

/-!
# Lowering the quantum child simulator

The parent routes a request to the child through two right injections. The corresponding
word program must tag the request inside the encoded pair of a payload and a wire list.
On return, the two routing bits count against the reply cap. In particular, a cap of zero
or one cannot admit a complete child reply.

## Main definitions

* `ReplacementQPT.isChild` recognizes the child branch of a routed word.
* `ReplacementQPT.relay` forwards a lowered device operation or child call.

## Main results

* `ReplacementQPT.isChild_ppt` and `ReplacementQPT.relay_ppt` bound the word operations.
* `ReplacementQPT.lower_child` commutes lowering with the embedding of a child program.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface

/-- Two true bits select the child's routed network. Short requests use the
ordinary default of the sum decoder at each missing position. -/
@[expose] def isChild (w : List Bool) : Bool := w.headD false && w.tail.headD false

/-- Insert the two tags into the request field, preserving every loan position. -/
private def embed (w : List Bool) : List Bool :=
  let x := callDecoder.decode w
  encProd encBits (encList encUnary) (true :: true :: x.1, x.2)

/-- Read the child payload after truncation. An unexpected branch decodes as rejection. -/
private def project (w : List Bool) : List Bool := if isChild w then w.tail.tail else []

/-- The test for a routed child request runs in polynomial time. -/
theorem isChild_ppt : ComputableInPolyTime isChild encBits encBool := by
  unfold isChild
  realize_ppt

private theorem embed_ppt : ComputableInPolyTime embed encBits encBits := by
  have _ := callDecoder.computableInPolyTime
  polytime [embed]

private theorem project_ppt : ComputableInPolyTime project encBits encBits :=
  ComputableInPolyTime.ite isChild_ppt (by realize_ppt) (.const [])

/-- Relay one lowered query to the parent. Device operations retain their wire positions and
read at most one bit. A child call adds two routing tags inside the request field and preserves
the ordered wire list. Truncate the reply to `cap` bits before removing its routing tags. -/
def relay (cap : ℕ) :
    (DeviceOperation ⊕ Unit) × List Bool →
      FunctionOracleComp (DeviceOperation ⊕ Unit) (List Bool)
  | (.inl d, w) => DepLift.importWord (id : Unit → Unit) cap (.inl d, w)
  | (.inr _, w) => project <$> DepLift.importWord id cap (.inr (), embed w)

/-- The relay is uniformly polynomial time when the caller can compute the unary reply cap
in polynomial time. The oracle may return a word of arbitrary length. -/
theorem relay_ppt {α : Type} {input : α ↪ List Bool}
    {cap : α → ℕ} (hcap : ComputableInPolyTime cap input encUnary) :
    IsOraclePPTOn
      (encProd input (encProd (encFinite (DeviceOperation ⊕ Unit)) encBits)) encBits
      (fun x => relay (cap x.1) x.2) := by
  let enc := encProd input (encProd (encFinite (DeviceOperation ⊕ Unit)) encBits)
  let X := α × ((DeviceOperation ⊕ Unit) × List Bool)
  have hw : ComputableInPolyTime (fun x : X => x.2.2) enc encBits := by
    unfold enc X
    realize_ppt
  refine IsOraclePPTOn.finite_cases (input := enc)
    (tagEncoding := encFinite (DeviceOperation ⊕ Unit)) (tag := fun x : X => x.2.1)
    (branch := fun ch (x : X) => relay (cap x.1) (ch, x.2.2))
    (by
      unfold enc X
      realize_ppt) ?_
  have h := DepLift.importWord_ppt (id : Unit → Unit) hcap
  rintro (d | _)
  · exact h.preprocess ((ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.const (.inl d)).prod hw))
  · exact (h.preprocess ((ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.const (.inr ())).prod (embed_ppt.comp hw)))).map project_ppt

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (child : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {L : ℕ → RoutedNetQ n SubIn NQ → Type}
  {cp : ℕ → Fin n × In → ℕ} {cn : ℕ → NetQ → ℕ} {c : ℕ → RoutedNetQ n SubIn NQ → ℕ}

/-- Truncating before removing the tags handles caps zero and one as well. -/
private theorem project_decode (hz : child.replyDecoder.decode [] = .inl none) (w : List Bool)
    (cap : ℕ) :
    subReply ((party.sum (net.sum child)).replyDecoder.decode (w.take cap)) =
      child.replyDecoder.decode ((project (w.take cap)).take cap) := by
  rw [List.take_of_length_le (l := project (w.take cap)) (by
    unfold project
    split <;> simp
    omega)]
  generalize w.take cap = v
  rcases v with _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩ <;> first | rfl | exact hz.symm

/-- Lowering a child program after `liftChild` gives exactly the program obtained by lowering
on the child port and simulating its queries with `relay`. The empty word must decode to
rejection because `subReply` rejects a reply on either outer branch. -/
theorem lower_child {V α : Type} (lp : ∀ k x, LP k x ≃ Fin (cp k x))
    (ln : ∀ k x, LN k x ≃ Fin (cn k x)) (lc : ∀ k x, L k x ≃ Fin (c k x))
    (hz : child.replyDecoder.decode [] = .inl none) (k : ℕ) (pos : WirePos V) (cap : ℕ)
    (prog : ProbOracleComp (QPorts V (L k)
      (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))) α) :
    qLowerWith (WordInterface.net (party.sum (net.sum child)))
        (lendSum lp (lendSum ln lc) k) pos cap
        (ProbOracleComp.simulate (liftChild (LP k) (LN k) Out NetR) prog) =
      ProbOracleComp.simulate (relay cap)
        (qLowerWith (WordInterface.net child) (lc k) pos cap prog) := by
  refine ProbOracleComp.simulate_simulate_congr _ _ _ _ prog fun q => ?_
  rcases q with op | ⟨r, e⟩
  · simp only [liftChild_inl, qLowerQuery, ProbOracleComp.simulate_query]
    exact (simulate_lowerOp_of_remap (relay cap)
      id (List.take 1) (fun _ _ => rfl) (fun w => by simp) pos pos (fun _ => rfl) op).symm
  · simp only [liftChild_inr, qLowerQuery, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_map, Functor.map_map]
    refine Eq.trans ?_
      ((ProbOracleComp.simulate_map (relay cap) _ _).trans
        (congrArg _ (ProbOracleComp.simulate_query (relay cap) _))).symm
    simp only [relay, DepLift.importWord, embed, Decoder.decode_enc, Functor.map_map]
    exact congrArg (fun f => f <$> _) (funext fun w => project_decode party net child hz w cap)

end Cslib.Crypto.Protocols.UC.Quantum.ReplacementQPT
end
