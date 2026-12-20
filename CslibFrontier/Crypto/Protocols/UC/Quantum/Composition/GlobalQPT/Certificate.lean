/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Machines
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.QPT.Handler
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Lowering
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators

/-!
# A quantum controller certificate in the presence of a global setup

The child controller imports both the routed network and a setup. Its parent uses the same
word handler as a local replacement with the network channel set to the left summand.
The setup keeps its own channels, with the same encoding and wire order.

## Main definitions

* `LiveQPT.liftCert` transports a uniform strict-QPT certificate along `Live.controller`.
The child decoder must reject the empty word. The caller supplies an efficient computation
of the number of wires lent on each request to the parent.

## Main results

* `LiveQPT.liftCert_codec` preserves the state encoding used to bound reachable states.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

open ReplacementQPT

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {L₁ : ℕ → RoutedNetQ n SubIn NQ₁ → Type} {L₂ : ℕ → RoutedNetQ n SubIn NQ₂ → Type}
  {G : ℕ → Type} {LG GS : (k : ℕ) → G k → Type}
  {cG : (k : ℕ) → G k → ℕ} {lG : ∀ k x, LG k x ≃ Fin (cG k x)}
  {iG : DepWordInterface GS}
  {D : ℕ → Type}
  {cp : ℕ → Fin n × In → ℕ} {cn : ℕ → NetQ → ℕ}
  {c₁ : ℕ → RoutedNetQ n SubIn NQ₁ → ℕ} {c₂ : ℕ → RoutedNetQ n SubIn NQ₂ → ℕ}
  {l₁ : ∀ k x, L₁ k x ≃ Fin (c₁ k x)} {l₂ : ∀ k x, L₂ k x ≃ Fin (c₂ k x)}
  {a : WordPort (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)}
  {b : WordPort (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
  {S : ∀ k, Finset (Fin n) →
    QMachine (D k) (Sum.elim (L₂ k) (LG k))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ GS k)
      (L₁ k) (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (lp : ∀ k x, LP k x ≃ Fin (cp k x)) (ln : ∀ k x, LN k x ≃ Fin (cn k x))
  (cert : DepQPTCertificate S ((DepWordInterface.const (WordInterface.net b)).sum iG)
    (.const (WordInterface.net a)) (lendSum l₂ lG) l₁)

private abbrev step (p : PPTParam n) (w s : List Bool) :=
  qWordHandleDep (LI := fun k => Sum.elim (Sum.elim (LP k) (Sum.elim (LN k) (L₂ k))) (LG k))
    (LE := fun k => Sum.elim (LP k) (Sum.elim (LN k) (L₁ k)))
    (fun k C => Live.controller (LP k) (LN k) Out NetR (LG k) (GS k) id (S k C))
    ((DepWordInterface.const (WordInterface.net (party.sum (net.sum b)))).sum iG)
    (.const (WordInterface.net (party.sum (net.sum a))))
    (lendSum (lendSum lp (lendSum ln l₂)) lG) (lendSum lp (lendSum ln l₁))
    cert.own cert.codec p ((), w) s

private theorem step_at (p : PPTParam n) (w s : List Bool)
    (q : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
    (hq : (party.sum (net.sum a)).queryDecoder.decode w = q) :
    step party net lp ln cert p w s =
      (fun r => ((party.sum (net.sum a)).reply r.1,
        (cert.codec p.secParam p.corrupted).enc r.2)) <$>
      qLowerWith (((DepWordInterface.const (WordInterface.net (party.sum (net.sum b)))).sum
          iG).atParam p.secParam) (lendSum (lendSum lp (lendSum ln l₂)) lG p.secParam)
        (WirePos.frame (cert.own p.secParam)
          (Sum.elim (cp p.secParam) (Sum.elim (cn p.secParam) (c₁ p.secParam)) q)
          (lendSum lp (lendSum ln l₁) p.secParam q)) p.replyBound
        (((Live.controller (LP p.secParam) (LN p.secParam) Out NetR
          (LG p.secParam) (GS p.secParam) id
          (S p.secParam p.corrupted)).handle q).run
            ((cert.codec p.secParam p.corrupted).decode s)) := by
  subst q
  rfl

private theorem step_eq (hz : b.replyDecoder.decode [] = .inl none)
    (p : PPTParam n) (w s : List Bool) :
    step party net lp ln cert p w s = routeWord party net cert (.inl ()) cp cn p w s := by
  by_cases hb : isChild w = true
  · rw [routeWord_child party net cert (.inl ()) cp cn p w s hb,
      step_at party net lp ln cert p w s _ ((decode_child_iff party net a w _).mpr ⟨hb, rfl⟩)]
    exact (congrArg _ ((qLowerWith_map _ _ _ _ _ _).trans
      (congrArg _ (lower_child party net b lp ln l₂ (iG := iG) (lG := lG) hz _ _ _ _)))).trans
        (Functor.map_map _ _ _)
  rw [routeWord_outer party net cert (.inl ()) cp cn p w s (Bool.eq_false_iff.mpr hb)]
  dsimp only
  generalize hq : (party.sum (net.sum a)).queryDecoder.decode w = q
  rw [step_at party net lp ln cert p w s q hq]
  rcases q with x | x | j
  case inr.inr =>
    exact (hb ((decode_child_iff party net a w j).mp hq).1).elim
  all_goals
    simp only [Live.controller, StateT.run_lift, bind_pure_comp, qLowerWith_map,
      Functor.map_map]
    refine (congrArg _ ((qLowerWith_map _ _ _ _ _ _).trans
      (congrArg _ (qLowerWith_query_inr _ _ _ _ _ _)))).trans ?_
    simp only [Functor.map_map, lendSum, Sum.elim_inl, Sum.elim_inr]
    first | rw [lentPositions_frame_inr (cert.own p.secParam) (lp p.secParam x)]
          | rw [lentPositions_frame_inr (cert.own p.secParam) (ln p.secParam x)]
    exact congrArg (· <$> _) (funext fun v : List Bool =>
      congrArg (·, _) (reply_outerReply party net (a := a) (b := b) (v.take p.replyBound)))

/-- No extra state, wires or elementary gates are needed for the two forwarders. -/
def liftCert (hz : b.replyDecoder.decode [] = .inl none) (width : HasLendCard n
    (.const (WordInterface.net (party.sum (net.sum a))))
    (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c₁ k)))) :
    DepQPTCertificate
      (LI := fun k => Sum.elim (Sum.elim (LP k) (Sum.elim (LN k) (L₂ k))) (LG k))
      (LE := fun k => Sum.elim (LP k) (Sum.elim (LN k) (L₁ k)))
      (fun k C => Live.controller (LP k) (LN k) Out NetR (LG k) (GS k) id (S k C))
      ((DepWordInterface.const (WordInterface.net (party.sum (net.sum b)))).sum iG)
      (.const (WordInterface.net (party.sum (net.sum a))))
      (lendSum (lendSum lp (lendSum ln l₂)) lG) (lendSum lp (lendSum ln l₁)) where
  codec := cert.codec
  own := cert.own
  init := cert.init
  handle := (routeWord_ppt party net cert (.inl ()) width).of_eq
    (fun x => (step_eq party net lp ln cert hz x.1 x.2.1.2 x.2.2).symm)
  normalize := cert.normalize
  lendCard := width
  growth p w := if isChild w then cert.growth p w.tail.tail else 0
  growth_poly := routeGrowth_poly cert
  preserve := by
    rintro p ⟨⟨⟩, w⟩ s result hresult
    change result ∈ OracleComp.support (step party net lp ln cert p w
      ((cert.codec p.secParam p.corrupted).enc s)) at hresult
    rw [step_eq party net lp ln cert hz] at hresult
    exact routeWord_preserve party net cert (.inl ()) cp cn p w s result hresult
  elementary := by
    rintro k C (x | q | j) s
    case inr.inr =>
      exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (queriesSatisfy_simulate_forward
        (handler := Live.raiseChild (LP k) (LN k) Out NetR (LG k) (GS k) id)
        (cert.elementary k C j s) (fun _ => rfl) (by
          rintro (r | g) e
          · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
              (OracleComp.QueriesSatisfy.query trivial)
          · exact OracleComp.QueriesSatisfy.query trivial))
    all_goals
      simp only [Live.controller, StateT.run, StateT.lift, bind_pure_comp]
      refine (OracleComp.queriesSatisfy_map_iff _ _).mpr ?_
      refine (OracleComp.queriesSatisfy_map_iff _ _).mpr ?_
      exact OracleComp.QueriesSatisfy.query trivial

/-- The lifted controller uses the same state word, including after a setup call. -/
theorem liftCert_codec (hz : b.replyDecoder.decode [] = .inl none) (width : HasLendCard n
    (.const (WordInterface.net (party.sum (net.sum a))))
    (fun k => Sum.elim (cp k) (Sum.elim (cn k) (c₁ k)))) :
    (liftCert party net lp ln cert hz width).codec = cert.codec := by
  rfl

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
