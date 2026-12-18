/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Simulator
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentComp
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.QPT.Relay
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# A strict-QPT certificate for the local quantum child simulator

The parent forwards party and outer network requests without changing the simulator state.
For a child request it removes the two routing bits, runs the child handler through `relay`,
and tags the reply. Both paths use the child's state codec and private wire layout.

The certificate needs a polynomial-time algorithm for the number of wires lent on a decoded
request. It also needs the child to decode the empty reply as rejection, since the reply cap
can cut off the routing bits. The state growth and reply bounds transfer independently
of the imported call bound in `ImportedBound.qHybridSimMachine`.

## Main definitions

* `ReplacementQPT.liftCert` builds a certificate for `qHybridSimMachine`.

## Main results

* `ReplacementQPT.lift_growth` preserves a common polynomial bound on state growth.
* `ReplacementQPT.lift_reply` bounds encoded replies by a polynomial in the public parameters.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift

namespace ReplacementQPT

/-! ### Word programs for the two routes -/

section

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {a : WordPort (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)}
  {b : WordPort (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)

/-- A child reply to a forwarded outer request is rejected at the party port. -/
private abbrev outerNorm (a : WordPort (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))
    (r : List Bool) :=
  if isChild r then false :: party.reply none
  else (WordInterface.net (party.sum (net.sum a))).replyNormalize () r

private theorem norm_eq (r : List Bool) :
    (party.sum (net.sum a)).reply
      (outerReply ((party.sum (net.sum b)).replyDecoder.decode r)) = outerNorm party net a r := by
  rcases r with _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩ <;> rfl

end

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {L₁ : ℕ → RoutedNetQ n SubIn NQ₁ → Type} {L₂ : ℕ → RoutedNetQ n SubIn NQ₂ → Type}
  {D : ℕ → Type}
  {cp : ℕ → Fin n × In → ℕ} {cn : ℕ → NetQ → ℕ}
  {c₁ : ℕ → RoutedNetQ n SubIn NQ₁ → ℕ} {c₂ : ℕ → RoutedNetQ n SubIn NQ₂ → ℕ}
  {l₁ : ∀ k x, L₁ k x ≃ Fin (c₁ k x)} {l₂ : ∀ k x, L₂ k x ≃ Fin (c₂ k x)}
  {a : WordPort (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)}
  {b : WordPort (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
  {S : ∀ k, Finset (Fin n) →
    QMachine (D k) (L₂ k) (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      (L₁ k) (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (lp : ∀ k x, LP k x ≃ Fin (cp k x)) (ln : ∀ k x, LN k x ≃ Fin (cn k x))
  (cert : QPTCertificate S (WordInterface.net b) (WordInterface.net a) l₂ l₁)

private abbrev step (p : PPTParam n) (w s : List Bool) :=
  qWordHandle (LI := fun k => Sum.elim (LP k) (Sum.elim (LN k) (L₂ k)))
    (LE := fun k => Sum.elim (LP k) (Sum.elim (LN k) (L₁ k)))
    (fun k C => qHybridSimMachine (LP k) (LN k) Out NetR (S k C))
    (WordInterface.net (party.sum (net.sum b))) (WordInterface.net (party.sum (net.sum a)))
    (lendSum lp (lendSum ln l₂)) (lendSum lp (lendSum ln l₁)) cert.own cert.codec p ((), w) s

/-- Decode the request before splitting on its route so the frame has the right wire count. -/
private theorem step_at (p : PPTParam n) (w s : List Bool)
    (q : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
    (hq : (party.sum (net.sum a)).queryDecoder.decode w = q) :
    step party net lp ln cert p w s =
      (fun r => ((party.sum (net.sum a)).reply r.1,
        (cert.codec p.secParam p.corrupted).enc r.2)) <$>
      qLowerWith (WordInterface.net (party.sum (net.sum b)))
        (lendSum lp (lendSum ln l₂) p.secParam)
        (WirePos.frame (cert.own p.secParam)
          (Sum.elim (cp p.secParam) (Sum.elim (cn p.secParam) (c₁ p.secParam)) q)
          (lendSum lp (lendSum ln l₁) p.secParam q)) p.replyBound
        (((qHybridSimMachine (LP p.secParam) (LN p.secParam) Out NetR
          (S p.secParam p.corrupted)).handle q).run
            ((cert.codec p.secParam p.corrupted).decode s)) := by
  subst q
  rfl

private abbrev original (p : PPTParam n) (w s : List Bool) :=
  ProbOracleComp.simulate (relay p.replyBound)
    (qWordHandle S (WordInterface.net b) (WordInterface.net a) l₂ l₁ cert.own cert.codec
      p ((), w.tail.tail) s)

private theorem child_eq (hz : b.replyDecoder.decode [] = .inl none)
    (p : PPTParam n) (w s : List Bool) (hb : isChild w = true) :
    step party net lp ln cert p w s =
      (fun r => (true :: true :: r.1, r.2)) <$> original cert p w s := by
  have hq : (party.sum (net.sum a)).queryDecoder.decode w =
      Sum.inr (Sum.inr (a.queryDecoder.decode w.tail.tail)) := by
    rcases w with _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩ <;> first | rfl | contradiction
  rw [step_at party net lp ln cert p w s _ hq]
  simp only [original, qWordHandle]
  erw [qLowerWith_map, lower_child party net b lp ln l₂ hz, ProbOracleComp.simulate_map]
  erw [Functor.map_map, Functor.map_map]
  rfl

private abbrev forwarded (p : PPTParam n) (w s : List Bool) :=
  (fun r => (outerNorm party net a r,
    (cert.codec p.secParam p.corrupted).enc ((cert.codec p.secParam p.corrupted).decode s))) <$>
    (List.take p.replyBound <$>
      ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ Unit) × List Bool => List Bool)
        (.inr (), passWord (.const (WordInterface.net (party.sum (net.sum a))))
          (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c₁ k))) p.secParam () w))

private theorem forward_eq (p : PPTParam n) (w s : List Bool) (hb : isChild w = false) :
    step party net lp ln cert p w s =
      forwarded party net (cp := cp) (cn := cn) cert p w s := by
  have hpass : passWord (.const (WordInterface.net (party.sum (net.sum a))))
      (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c₁ k))) p.secParam () w =
      encProd encBits (encList encUnary) ((party.sum (net.sum a)).query
        ((party.sum (net.sum a)).queryDecoder.decode w),
        List.range (Sum.elim (cp p.secParam) (Sum.elim (cn p.secParam) (c₁ p.secParam))
          ((party.sum (net.sum a)).queryDecoder.decode w))) := by rfl
  unfold forwarded
  rw [hpass]
  generalize hq : (party.sum (net.sum a)).queryDecoder.decode w = q
  rw [step_at party net lp ln cert p w s q hq]
  rcases q with x | x | j
  case inr.inr =>
    rcases w with _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩ <;>
      first | contradiction | cases Sum.inr.inj hq
  all_goals
    erw [StateT.run_lift, bind_pure_comp, qLowerWith_map, qLowerWith_map, qLowerWith_query_inr]
    first
    | erw [lentPositions_frame_inr (cert.own p.secParam) (lp p.secParam x)]
    | erw [lentPositions_frame_inr (cert.own p.secParam) (ln p.secParam x)]
    erw [Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun v => ?_)
    exact congrArg (fun u => (u, _)) (norm_eq party net (a := a) (b := b) (v.take p.replyBound))

/-! ### Uniform running time and state growth -/

private theorem child_ppt :
    IsOraclePPTOn (inputEnc n Unit) (encProd encBits encBits)
      (fun x => original cert x.1 x.2.1.2 x.2.2) := by
  have hprep : ComputableInPolyTime (fun x : Input n Unit => (x.1, ((), x.2.1.2.tail.tail), x.2.2))
      (inputEnc n Unit) (inputEnc n Unit) := by
    unfold inputEnc encHandlerCall
    realize_ppt
  exact cert.handle.isOraclePPTOn_simulate
    (operationEncoding := encFinite (DeviceOperation ⊕ Unit))
    (handler := fun x : Input n Unit => relay x.1.replyBound) hprep (relay_ppt cap_ppt)

variable (hc : HasLendCard n (.const (WordInterface.net (party.sum (net.sum a))))
    (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c₁ k))))

include hc in
private theorem forward_ppt :
    IsOraclePPTOn (inputEnc n Unit) (encProd encBits encBits)
      (fun x => forwarded party net (cp := cp) (cn := cn) cert x.1 x.2.1.2 x.2.2) := by
  have hreq := passWord_ppt Unit (.const _) hc ()
  have hquery := IsOraclePPTOn.query_take
    (Sum.inr () : DeviceOperation ⊕ Unit) hreq cap_ppt
  have hn : ComputableInPolyTime (outerNorm party net a) encBits encBits :=
    ComputableInPolyTime.ite isChild_ppt (.const _)
      ((WordInterface.net (party.sum (net.sum a))).computable_replyNormalize.comp
        ((ComputableInPolyTime.const ()).prod ComputableInPolyTime.id'))
  have hpost : ComputableInPolyTime
      (fun x : Input n Unit × List Bool => (outerNorm party net a x.2,
        (cert.codec x.1.1.secParam x.1.1.corrupted).enc
          ((cert.codec x.1.1.secParam x.1.1.corrupted).decode x.1.2.2)))
      (encProd (inputEnc n Unit) encBits) (encProd encBits encBits) := by
    have hs := cert.normalize
    unfold inputEnc encHandlerCall
    realize_ppt
  exact hquery.map_with hpost

include hc in
private theorem handle_ppt (hz : b.replyDecoder.decode [] = .inl none) :
    IsOraclePPTOn (inputEnc n Unit) (encProd encBits encBits)
      (fun x => step party net lp ln cert x.1 x.2.1.2 x.2.2) := by
  have htag : ComputableInPolyTime (fun x : List Bool × List Bool => (true :: true :: x.1, x.2))
      (encProd encBits encBits) (encProd encBits encBits) := by realize_ppt
  have hb : ComputableInPolyTime (fun x : Input n Unit => isChild x.2.1.2)
      (inputEnc n Unit) encBool :=
    isChild_ppt.comp (g := fun x : Input n Unit => x.2.1.2)
      (by unfold inputEnc encHandlerCall; realize_ppt)
  refine (IsOraclePPTOn.cond hb ((child_ppt cert).map htag)
    (forward_ppt party net cert hc)).of_eq ?_
  intro x
  cases h : isChild x.2.1.2
  · exact (forward_eq party net lp ln cert _ _ _ h).symm
  · exact (child_eq party net lp ln cert hz _ _ _ h).symm

/-- Lift a uniform strict-QPT certificate to the composed simulator. Forwarding uses no
additional private state, wires or gates. Only child activations use the growth allowance. -/
def liftCert (hz : b.replyDecoder.decode [] = .inl none) (width : HasLendCard n
    (.const (WordInterface.net (party.sum (net.sum a))))
    (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c₁ k)))) :
    QPTCertificate (LI := fun k => Sum.elim (LP k) (Sum.elim (LN k) (L₂ k)))
      (LE := fun k => Sum.elim (LP k) (Sum.elim (LN k) (L₁ k)))
      (fun k C => qHybridSimMachine (LP k) (LN k) Out NetR (S k C))
      (WordInterface.net (party.sum (net.sum b))) (WordInterface.net (party.sum (net.sum a)))
      (lendSum lp (lendSum ln l₂)) (lendSum lp (lendSum ln l₁)) where
  codec := cert.codec
  own := cert.own
  init := cert.init
  handle := handle_ppt party net lp ln cert width hz
  normalize := cert.normalize
  lendCard := width
  growth p w := if isChild w then cert.growth p w.tail.tail else 0
  growth_poly := by
    have ht : PolyBounded
        (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
        (fun x => cert.growth x.1 x.2.tail.tail) := by
      growth_poly [cert.growth_poly, List.length_tail]
    exact ht.mono (fun x => by split <;> simp)
  preserve := by
    rintro p ⟨⟨⟩, w⟩ s result hresult
    change (S p.secParam p.corrupted).State at s
    change result ∈ OracleComp.support (step party net lp ln cert p w
      ((cert.codec p.secParam p.corrupted).enc s)) at hresult
    cases hb : isChild w
    · erw [forward_eq party net lp ln cert p w _ hb, forwarded, WordCodec.decode_enc,
        OracleComp.mem_supportWith_map_iff] at hresult
      obtain ⟨_, _, rfl⟩ := hresult
      exact Nat.le_add_right _ _
    · erw [child_eq party net lp ln cert hz p w _ hb,
        OracleComp.mem_supportWith_map_iff] at hresult
      obtain ⟨r, hr, rfl⟩ := hresult
      exact cert.preserve p ((), w.tail.tail) s r
        (ProbOracleComp.support_simulate_subset _ _ hr)
  elementary := by
    rintro k C (x | q | j) s
    case inr.inr =>
      erw [OracleComp.queriesSatisfy_map_iff]
      refine queriesSatisfy_simulate_forward (handler := liftChild (LP k) (LN k) Out NetR)
        (cert.elementary k C j s) (fun _ => rfl) ?_
      intro i e
      rw [liftChild, OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query trivial
    all_goals
      erw [StateT.run_lift, bind_pure_comp, OracleComp.queriesSatisfy_map_iff,
        OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query trivial

/-- A bound on the child's state growth across typed requests also bounds the lift. -/
theorem lift_growth (hz : b.replyDecoder.decode [] = .inl none)
    (hc : HasLendCard n (.const (WordInterface.net (party.sum (net.sum a))))
      (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c₁ k))))
    (h : cert.BoundedGrowth) :
    (liftCert party net lp ln cert hz hc).BoundedGrowth := by
  obtain ⟨g, hg, hb⟩ := h
  refine ⟨g, hg, ?_⟩
  rintro p (q | q | j)
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact hb p j

/-- Child replies acquire two tags. A forwarded reply is a normalized bounded prefix
or a fixed rejection, so its length is polynomially bounded as well. -/
theorem lift_reply (hz : b.replyDecoder.decode [] = .inl none)
    (h : QMachine.IsReplyBounded S (WordInterface.net b) (WordInterface.net a) l₂) :
    QMachine.IsReplyBounded
      (LI := fun k => Sum.elim (LP k) (Sum.elim (LN k) (L₂ k)))
      (LE := fun k => Sum.elim (LP k) (Sum.elim (LN k) (L₁ k)))
      (fun k C => qHybridSimMachine (LP k) (LN k) Out NetR (S k C))
      (WordInterface.net (party.sum (net.sum b))) (WordInterface.net (party.sum (net.sum a)))
      (lendSum lp (lendSum ln l₂)) := by
  obtain ⟨g, hg, hb⟩ := h
  have hn := UniformNormalization.const (WordInterface.net (party.sum (net.sum a)))
  obtain ⟨f, hf, hu⟩ := hn.exists_reply_take_bound n
  refine ⟨fun p => g p + 2 + f p + (party.reply none).length + 1,
    (((hg.add (.const _)).add hf).add (.const _)).add (.const _), ?_⟩
  intro p q pos s x hx
  change (S p.secParam p.corrupted).State at s
  have hr (w : List Bool) :
      (outerNorm party net a (w.take p.replyBound)).length ≤
        g p + 2 + f p + (party.reply none).length + 1 := by
    have ht : ((WordInterface.net (party.sum (net.sum a))).replyNormalize ()
        (w.take p.replyBound)).length ≤ f p := hu p q w
    unfold outerNorm
    split
    · rw [List.length_cons]; omega
    · omega
  rcases q with x | q | j
  case inr.inr =>
    erw [qLowerWith_map, OracleComp.mem_supportWith_map_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    erw [lower_child party net b lp ln l₂ hz] at hy
    have ht := hb p j pos s y (ProbOracleComp.support_simulate_subset _ _ hy)
    exact (Nat.succ_le_succ (Nat.succ_le_succ ht)).trans
      (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
  all_goals
    erw [StateT.run_lift, bind_pure_comp, qLowerWith_map, qLowerWith_map,
      qLowerWith_query_inr] at hx
    simp only [OracleComp.mem_supportWith_map_iff] at hx
    obtain ⟨_, ⟨_, ⟨_, ⟨w, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hx
    have ht := hr w
    rw [← norm_eq party net (b := b)] at ht
    exact ht

end ReplacementQPT

end Cslib.Crypto.Protocols.UC.Quantum
end
