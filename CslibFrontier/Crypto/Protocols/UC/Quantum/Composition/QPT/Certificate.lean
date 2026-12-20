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
  ProbOracleComp.simulate (relay () p.replyBound)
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
  refine (congrArg _ ((qLowerWith_map _ _ _ _ _ _).trans
    (congrArg _ (lower_child party net b lp ln l₂ hz _ _ _ _)))).trans ?_
  refine (Functor.map_map _ _ _).trans (Eq.trans ?_
    (congrArg ((fun r : List Bool × List Bool => (true :: true :: r.1, r.2)) <$> ·)
      (ProbOracleComp.simulate_map (relay () p.replyBound) _ _)).symm)
  exact (Functor.map_map (f := FunctionOracleComp _)
    (fun r : RoutedNetR SubOut NR₁ × (S p.secParam p.corrupted).State =>
      (a.reply r.1, (cert.codec p.secParam p.corrupted).enc r.2))
    (fun r : List Bool × List Bool => (true :: true :: r.1, r.2)) _).symm

private abbrev forwarded (p : PPTParam n) (w s : List Bool) :=
  (fun r => (outerNorm party net a r,
    (cert.codec p.secParam p.corrupted).enc ((cert.codec p.secParam p.corrupted).decode s))) <$>
    (List.take p.replyBound <$>
      ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ Unit) × List Bool => List Bool)
        (.inr (), passWord (.const (WordInterface.net (party.sum (net.sum a))))
          (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c₁ k))) p.secParam () w))

private theorem lower_outer {α : Type} {j₂ : Fin n × In ⊕ NetQ ⊕ RoutedNetQ n SubIn NQ₂}
    (p : PPTParam n) (s' : α)
    (pos' : WirePos (D p.secParam ⊕
      Sum.elim (LP p.secParam) (Sum.elim (LN p.secParam) (L₂ p.secParam)) j₂)) :
    qLowerWith (WordInterface.net (party.sum (net.sum b)))
        (lendSum lp (lendSum ln l₂) p.secParam) pos' p.replyBound
        ((fun r => (outerReply (OuterR₁ := RoutedNetR SubOut NR₁) r, s')) <$>
          ProbOracleComp.query (Sum.inr (Sigma.mk j₂ Function.Embedding.inr))) =
      (fun w => (outerReply (OuterR₁ := RoutedNetR SubOut NR₁)
          ((party.sum (net.sum b)).replyDecoder.decode (w.take p.replyBound)), s')) <$>
        ProbOracleComp.query (.inr (), encProd encBits (encList encUnary)
          ((party.sum (net.sum b)).query j₂,
            lentPositions pos' (lendSum lp (lendSum ln l₂) p.secParam j₂)
              Function.Embedding.inr)) :=
  ((qLowerWith_map _ _ _ _ _ _).trans (congrArg _ (qLowerWith_query_inr _ _ _ _ _ _))).trans
    ((Functor.map_map (f := FunctionOracleComp _) _ _ _).trans
      (Functor.map_map (f := FunctionOracleComp _) _ _ _))

private theorem forward_eq (p : PPTParam n) (w s : List Bool) (hb : isChild w = false) :
    step party net lp ln cert p w s =
      forwarded party net (cp := cp) (cn := cn) cert p w s := by
  dsimp only [forwarded, passWord, DepWordInterface.const, WordInterface.net]
  generalize hq : (party.sum (net.sum a)).queryDecoder.decode w = q
  rw [step_at party net lp ln cert p w s q hq]
  rcases q with x | x | j
  case inr.inr =>
    rcases w with _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩ <;> first | contradiction | cases Sum.inr.inj hq
  all_goals
    dsimp only [Sum.elim, lendSum]
    first
      | have hq' := (congrArg _ (qHybridSimMachine_handle_party x _)).trans
          (lower_outer party net lp ln (l₂ := l₂) (b := b) (D := D) (NR₁ := NR₁)
            (j₂ := .inl x) p ((cert.codec p.secParam p.corrupted).decode s)
            ((cert.own p.secParam).frame (cp p.secParam x) (lp p.secParam x)))
      | have hq' := (congrArg _ (qHybridSimMachine_handle_net x _)).trans
          (lower_outer party net lp ln (l₂ := l₂) (b := b) (D := D) (NR₁ := NR₁)
            (j₂ := .inr (.inl x)) p ((cert.codec p.secParam p.corrupted).decode s)
            ((cert.own p.secParam).frame (cn p.secParam x) (ln p.secParam x)))
    refine (congrArg ((fun r : _ × (S p.secParam p.corrupted).State =>
      ((party.sum (net.sum a)).reply r.1,
        (cert.codec p.secParam p.corrupted).enc r.2)) <$> ·) hq').trans ?_
    dsimp only [Sum.elim, lendSum]
    first | rw [lentPositions_frame_inr (cert.own p.secParam) (lp p.secParam x)]
          | rw [lentPositions_frame_inr (cert.own p.secParam) (ln p.secParam x)]
    refine (Functor.map_map (f := FunctionOracleComp _) _ _ _).trans
      (Eq.trans ?_ (Functor.map_map (f := FunctionOracleComp _) (List.take p.replyBound) _ _).symm)
    exact congrArg (· <$> _) (funext fun v : List Bool =>
      congrArg (·, _) (norm_eq party net (a := a) (b := b) (v.take p.replyBound)))

/-! ### Uniform running time and state growth -/

private theorem child_ppt :
    IsOraclePPTOn (inputEnc n Unit) (encProd encBits encBits)
      (fun x => original cert x.1 x.2.1.2 x.2.2) :=
  cert.handle.isOraclePPTOn_simulate
    (operationEncoding := encFinite (DeviceOperation ⊕ Unit))
    (prepare := fun x : Input n Unit => (x.1, ((), x.2.1.2.tail.tail), x.2.2))
    (handler := fun x : Input n Unit => relay () x.1.replyBound)
    (by
      unfold inputEnc encHandlerCall
      realize_ppt) (relay_ppt () cap_ppt)

variable (hc : HasLendCard n (.const (WordInterface.net (party.sum (net.sum a))))
    (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c₁ k))))

include hc in
private theorem forward_ppt :
    IsOraclePPTOn (inputEnc n Unit) (encProd encBits encBits)
      (fun x => forwarded party net (cp := cp) (cn := cn) cert x.1 x.2.1.2 x.2.2) := by
  have hn : ComputableInPolyTime (outerNorm party net a) encBits encBits :=
    ComputableInPolyTime.ite isChild_ppt (.const _)
      ((WordInterface.net (party.sum (net.sum a))).computable_replyNormalize.comp
        ((ComputableInPolyTime.const ()).prod ComputableInPolyTime.id'))
  have hs := cert.normalize
  exact (IsOraclePPTOn.query_take (Sum.inr () : DeviceOperation ⊕ Unit)
    (passWord_ppt Unit (.const _) hc ()) cap_ppt).map_with
    (by
      unfold inputEnc encHandlerCall
      realize_ppt)

include hc in
private theorem handle_ppt (hz : b.replyDecoder.decode [] = .inl none) :
    IsOraclePPTOn (inputEnc n Unit) (encProd encBits encBits)
      (fun x => step party net lp ln cert x.1 x.2.1.2 x.2.2) := by
  refine (IsOraclePPTOn.cond
    (isChild_ppt.comp (g := fun x : Input n Unit => x.2.1.2)
      (by
        unfold inputEnc encHandlerCall
        realize_ppt))
    ((child_ppt cert).map
      (f := fun x : List Bool × List Bool => (true :: true :: x.1, x.2)) (by realize_ppt))
    (forward_ppt party net cert hc)).of_eq fun x => ?_
  cases h : isChild x.2.1.2
  · simpa only [Function.comp_apply, h, Bool.false_eq_true, ↓reduceIte, WordInterface.net] using
      (forward_eq party net lp ln cert _ _ _ h).symm
  · simpa only [Function.comp_apply, h, ↓reduceIte, WordInterface.net] using
      (child_eq party net lp ln cert hz _ _ _ h).symm

private theorem liftCert_preserve (hz : b.replyDecoder.decode [] = .inl none)
    (p : PPTParam n) (w : List Bool) (s : (S p.secParam p.corrupted).State)
    (result : List Bool × List Bool)
    (hresult : result ∈ OracleComp.support (step party net lp ln cert p w
      ((cert.codec p.secParam p.corrupted).enc s))) :
    result.2.length ≤ ((cert.codec p.secParam p.corrupted).enc s).length +
      if isChild w then cert.growth p w.tail.tail else 0 := by
  cases hb : isChild w
  · rw [forward_eq party net lp ln cert p w _ hb] at hresult
    simp only [forwarded, WordCodec.decode_enc] at hresult
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact Nat.le_add_right _ _
  · rw [child_eq party net lp ln cert hz p w _ hb] at hresult
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact cert.preserve p ((), w.tail.tail) s r (ProbOracleComp.support_simulate_subset _ _ hr)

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
  growth_poly :=
    (show PolyBounded (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => cert.growth x.1 x.2.tail.tail) by
      growth_poly [cert.growth_poly, List.length_tail]).mono (fun x => by split <;> simp)
  preserve p q s result hresult := liftCert_preserve party net lp ln cert hz p q.2 s result hresult
  elementary := by
    rintro k C (x | q | j) s
    case inr.inr =>
      rw [qHybridSimMachine_handle_child]
      exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (queriesSatisfy_simulate_forward
        (handler := liftChild (LP k) (LN k) Out NetR) (cert.elementary k C j s) (fun _ => rfl)
        (fun _ _ => (OracleComp.queriesSatisfy_map_iff _ _).mpr
          (OracleComp.QueriesSatisfy.query trivial)))
    all_goals
      first | rw [qHybridSimMachine_handle_party] | rw [qHybridSimMachine_handle_net]
      exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (OracleComp.QueriesSatisfy.query trivial)

/-- A bound on the child's state growth across typed requests also bounds the lift. -/
theorem lift_growth (hz : b.replyDecoder.decode [] = .inl none)
    (hc : HasLendCard n (.const (WordInterface.net (party.sum (net.sum a))))
      (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c₁ k))))
    (h : cert.BoundedGrowth) :
    (liftCert party net lp ln cert hz hc).BoundedGrowth := by
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨g, hg, fun p q => by
    rcases q with _ | _ | j
    exacts [Nat.zero_le _, Nat.zero_le _, hb p j]⟩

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
  obtain ⟨f, hf, hu⟩ :=
    (UniformNormalization.const
      (WordInterface.net (party.sum (net.sum a)))).exists_reply_take_bound n
  refine ⟨fun p => g p + 2 + f p + (party.reply none).length + 1,
    (((hg.add (.const _)).add hf).add (.const _)).add (.const _), fun p q pos s x hx => ?_⟩
  change (S p.secParam p.corrupted).State at s
  have hr (w : List Bool) :
      (outerNorm party net a (w.take p.replyBound)).length ≤
        g p + 2 + f p + (party.reply none).length + 1 := by
    have ht : ((WordInterface.net (party.sum (net.sum a))).replyNormalize ()
        (w.take p.replyBound)).length ≤ f p := hu p q w
    unfold outerNorm
    split
    · rw [List.length_cons]
      omega
    · omega
  rcases q with y | q | j
  case inr.inr =>
    dsimp only [qHybridSimMachine, Sum.elim] at pos x hx
    have hq := (qLowerWith_map (WordInterface.net (party.sum (net.sum b)))
        (lendSum lp (lendSum ln l₂) p.secParam) pos p.replyBound
        (fun y : RoutedNetR SubOut NR₁ × (S p.secParam p.corrupted).State =>
          ((Sum.inr (Sum.inr y.1) : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)), y.2)) _).trans
      (congrArg _ (lower_child party net b lp ln l₂ hz p.secParam pos p.replyBound
        (((S p.secParam p.corrupted).handle j).run s)))
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (hq ▸ hx)
    have ht := hb p j pos s y (ProbOracleComp.support_simulate_subset _ _ hy)
    exact (Nat.succ_le_succ (Nat.succ_le_succ ht)).trans (by grind)
  all_goals
    dsimp only [qHybridSimMachine, Sum.elim] at pos x hx
    first
      | have hq' := (congrArg _ (qHybridSimMachine_handle_party y s)).trans
          (lower_outer party net lp ln (l₂ := l₂) (b := b) (D := D) (NR₁ := NR₁) (j₂ := .inl y)
            p s pos)
      | have hq' := (congrArg _ (qHybridSimMachine_handle_net q s)).trans
          (lower_outer party net lp ln (l₂ := l₂) (b := b) (D := D) (NR₁ := NR₁)
            (j₂ := .inr (.inl q)) p s pos)
    obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (hq' ▸ hx)
    simpa only [← norm_eq party net (b := b), WordInterface.net] using hr w

end ReplacementQPT

end Cslib.Crypto.Protocols.UC.Quantum
end
