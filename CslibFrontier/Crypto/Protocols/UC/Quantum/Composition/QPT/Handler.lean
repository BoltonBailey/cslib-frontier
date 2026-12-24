/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.QPT.Relay
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLift
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Routing a child simulator's word handler

A child request strips two tags, runs the original activation through a relay on the selected
network, and restores the tags on the reply. A party or outer network request instead makes
one call on that channel and preserves the encoded state. This works with a single network
and also when the child has additional imports such as a global setup.

## Main definitions

* `ReplacementQPT.routeWord` implements both branches on a selected channel.

## Main results

* `ReplacementQPT.exists_outerNorm_take_bound` bounds normalized outer replies on a bounded
  prefix by a polynomial in the encoded parameters.
* `ReplacementQPT.routeWord_ppt` certifies the word handler uniformly in the reply cap.
* `ReplacementQPT.routeWord_preserve` bounds state growth by the child's allowance.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift

namespace ReplacementQPT

section

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {a : WordPort (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)}
  {b : WordPort (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)

/-- A child reply to a forwarded outer request is rejected at the party port. -/
abbrev outerNorm (a : WordPort (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))
    (r : List Bool) :=
  if isChild r then false :: party.reply none
  else (WordInterface.net (party.sum (net.sum a))).replyNormalize () r

/-- Projecting and encoding a typed reply implements the outer word normalizer. -/
theorem reply_outerReply (r : List Bool) :
    (party.sum (net.sum a)).reply
      (outerReply ((party.sum (net.sum b)).replyDecoder.decode r)) = outerNorm party net a r := by
  rcases r with _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩ <;> rfl

/-- Normalized outer replies on a bounded prefix have polynomially bounded length. -/
theorem exists_outerNorm_take_bound
    (a : WordPort (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)) :
    ∃ f : PPTParam n → ℕ, PolyBounded (fun p => (encPPTParam n p).length) f ∧
      ∀ (p : PPTParam n) (w : List Bool),
        (outerNorm party net a (w.take p.replyBound)).length ≤ f p := by
  obtain ⟨f, hf, hu⟩ :=
    (UniformNormalization.const
      (WordInterface.net (party.sum (net.sum a)))).exists_reply_take_bound n
  refine ⟨fun p => f p + (false :: party.reply none).length, hf.add (.const _), fun p w => ?_⟩
  have ht : ((WordInterface.net (party.sum (net.sum a))).replyNormalize ()
      (w.take p.replyBound)).length ≤ f p :=
    hu p (Sum.inl (party.queryDecoder.decode [])) w
  unfold outerNorm
  split
  · exact Nat.le_add_left _ _
  · exact ht.trans (Nat.le_add_right _ _)

end

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
  {L : ℕ → RoutedNetQ n SubIn NQ → Type}
  {D J : ℕ → Type} {LI I : (k : ℕ) → J k → Type}
  {card : (k : ℕ) → J k → ℕ} {lend : ∀ k x, LI k x ≃ Fin (card k x)}
  {iI : DepWordInterface I}
  {c : ℕ → RoutedNetQ n SubIn NQ → ℕ} {lc : ∀ k x, L k x ≃ Fin (c k x)}
  {a : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)}
  {S : ∀ k, Finset (Fin n) →
    QMachine (D k) (LI k) (I k) (L k) (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  {cp : ℕ → Fin n × In → ℕ} {cn : ℕ → NetQ → ℕ}
  (cert : DepQPTCertificate S iI (.const (WordInterface.net a)) lend lc)
  (network : iI.Channel)

/-- Dispatch a word activation. The reply cap counts routing tags on the imported
network. The other imports keep their original channel tags. -/
def routeWord (cp : ℕ → Fin n × In → ℕ) (cn : ℕ → NetQ → ℕ)
    (p : PPTParam n) (w s : List Bool) :=
  if isChild w then
    (fun r => (true :: true :: r.1, r.2)) <$>
      ProbOracleComp.simulate (relay network p.replyBound)
        (qWordHandleDep S iI (.const (WordInterface.net a)) lend lc cert.own cert.codec
          p ((), w.tail.tail) s)
  else
    (fun r => (outerNorm party net a r,
      (cert.codec p.secParam p.corrupted).enc ((cert.codec p.secParam p.corrupted).decode s))) <$>
      (List.take p.replyBound <$>
        ProbOracleComp.query (.inr network, passWord (.const (WordInterface.net
          (party.sum (net.sum a)))) (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c k)))
          p.secParam () w))

/-- The two tags select the child request, even on noncanonical payloads. -/
theorem decode_child_iff (a : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))
    (w : List Bool) (j : RoutedNetQ n SubIn NQ) :
    (party.sum (net.sum a)).queryDecoder.decode w = Sum.inr (Sum.inr j) ↔
      isChild w = true ∧ a.queryDecoder.decode w.tail.tail = j := by
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩ <;> simp [WordPort.sum, Decoder.sum, isChild]

/-- A child call restores the routing tags after relaying the lowered computation. -/
theorem routeWord_child (cp : ℕ → Fin n × In → ℕ) (cn : ℕ → NetQ → ℕ)
    (p : PPTParam n) (w s : List Bool) (hb : isChild w = true) :
    routeWord party net cert network cp cn p w s =
      let k := p.secParam
      let q := a.queryDecoder.decode w.tail.tail
      let codec := cert.codec k p.corrupted
      (fun r => (true :: true :: a.reply r.1, codec.enc r.2)) <$>
        ProbOracleComp.simulate (relay network p.replyBound)
          (qLowerWith (iI.atParam k) (lend k)
            ((cert.own k).frame (c k q) (lc k q)) p.replyBound
            (((S k p.corrupted).handle q).run (codec.decode s))) := by
  simp only [routeWord, hb, ↓reduceIte, qWordHandleDep, qWordHandle,
    ProbOracleComp.simulate_map, Functor.map_map]
  rfl

/-- Outer requests forward one normalized request and preserve the decoded state. -/
theorem routeWord_outer (cp : ℕ → Fin n × In → ℕ) (cn : ℕ → NetQ → ℕ)
    (p : PPTParam n) (w s : List Bool) (hb : isChild w = false) :
    routeWord party net cert network cp cn p w s =
      let k := p.secParam
      let port := party.sum (net.sum a)
      let q := port.queryDecoder.decode w
      let codec := cert.codec k p.corrupted
      let width := Sum.elim (cp k) (Sum.elim (cn k) (c k)) q
      (fun r => (outerNorm party net a r, codec.enc (codec.decode s))) <$>
        (List.take p.replyBound <$> ProbOracleComp.query
          (.inr network, encProd encBits (encList encUnary) (port.query q, List.range width))) := by
  rw [routeWord, ite_eq_right (by simp [hb])]
  rfl

/-- Computing the lending width suffices for forwarding. A child request uses the certified
child activation and the polynomial-time relay. -/
theorem routeWord_ppt (hc : HasLendCard n (.const (WordInterface.net (party.sum (net.sum a))))
    (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c k)))) :
    IsOraclePPTOn (inputEnc n Unit) (encProd encBits encBits)
      (fun x => routeWord party net cert network cp cn x.1 x.2.1.2 x.2.2) := by
  unfold routeWord
  refine IsOraclePPTOn.cond (isChild_ppt.comp (g := fun x : Input n Unit => x.2.1.2)
    (by
      unfold inputEnc encHandlerCall
      realize_ppt)) ?_ ?_
  · exact (cert.handle.isOraclePPTOn_simulate
      (operationEncoding := encFinite (DeviceOperation ⊕ iI.Channel))
      (prepare := fun x : Input n Unit => (x.1, ((), x.2.1.2.tail.tail), x.2.2))
      (handler := fun x : Input n Unit => relay network x.1.replyBound)
      (by
        unfold inputEnc encHandlerCall
        realize_ppt) (relay_ppt network cap_ppt)).map
      (f := fun x : List Bool × List Bool => (true :: true :: x.1, x.2)) (by realize_ppt)
  · have hn : ComputableInPolyTime (outerNorm party net a) encBits encBits :=
      ComputableInPolyTime.ite isChild_ppt (.const _)
        ((WordInterface.net (party.sum (net.sum a))).computable_replyNormalize.comp
          ((ComputableInPolyTime.const ()).prod ComputableInPolyTime.id'))
    have hs := cert.normalize
    exact (IsOraclePPTOn.query_take (Sum.inr network : DeviceOperation ⊕ iI.Channel)
      (passWord_ppt Unit (.const _) hc ()) cap_ppt).map_with
      (by
        unfold inputEnc encHandlerCall
        realize_ppt)

/-- Only a child call can grow the state, by at most the original activation's allowance. -/
theorem routeWord_preserve (cp : ℕ → Fin n × In → ℕ) (cn : ℕ → NetQ → ℕ)
    (p : PPTParam n) (w : List Bool) (s : (S p.secParam p.corrupted).State)
    (result : List Bool × List Bool)
    (hresult : result ∈ OracleComp.support (routeWord party net cert network cp cn p w
      ((cert.codec p.secParam p.corrupted).enc s))) :
    result.2.length ≤ ((cert.codec p.secParam p.corrupted).enc s).length +
      if isChild w then cert.growth p w.tail.tail else 0 := by
  unfold routeWord at hresult
  split at hresult
  · obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    rw [ite_eq_left ‹_›]
    exact cert.preserve p ((), w.tail.tail) s r (ProbOracleComp.support_simulate_subset _ _ hr)
  · simp only [WordCodec.decode_enc] at hresult
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact Nat.le_add_right _ _

/-- The allowance obtained by stripping two routing tags is polynomially bounded. -/
theorem routeGrowth_poly :
    PolyBounded (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => if isChild x.2 then cert.growth x.1 x.2.tail.tail else 0) :=
  (show PolyBounded (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
    (fun x => cert.growth x.1 x.2.tail.tail) by
    growth_poly [cert.growth_poly, List.length_tail]).mono (fun x => by split <;> simp)

end ReplacementQPT

end Cslib.Crypto.Protocols.UC.Quantum
end
