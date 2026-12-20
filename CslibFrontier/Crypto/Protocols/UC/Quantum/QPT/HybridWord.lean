/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLift
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT

/-!
# A uniform word handler for quantum hybrid wrappers

Both a local protocol and one with access to a global setup can add a child network
to the existing network channel. The wrappers differ in how they label their imports.
The fixed map `tag` relabels existing imports and `target` selects the child network.

## Main definitions

* `Hybrid.wrapWord` handles party requests unchanged. Network requests use the first
  bit to choose between the original machine and the child. A missing bit selects
  the original machine with the empty payload.

## Main results

* `Hybrid.wrapWord_ppt` gives one strict oracle PPT implementation.
* `Hybrid.wrapWord_preserve` bounds the change in encoded state on every supported output.
* `HasLendCard.hybridWrap` combines the original and child lending counts.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift

variable {n : ℕ} {In Out NetQ NetR NQ NR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {cardP : ℕ → Fin n × In → ℕ} {cardN : ℕ → NetQ → ℕ} {cardNQ : ℕ → NQ → ℕ}

/-- The network tag selects the lending count on the remaining payload. -/
theorem HasLendCard.hybridWrap {nq : WordPort NQ NR}
    (h : HasLendCard n (.const (WordInterface.protocol party net))
      (fun κ => Sum.elim (cardP κ) (cardN κ)))
    (hc : HasLendCard n (.const (WordInterface.net nq)) cardNQ) :
    HasLendCard n (.const (WordInterface.protocol party (net.sum nq)))
      (fun κ => Sum.elim (cardP κ) (Sum.elim (cardN κ) (cardNQ κ))) := by
  change HasLendCard n
    ((DepWordInterface.const (WordInterface.net party)).sum (.const (WordInterface.net net)))
    (fun κ => Sum.elim (cardP κ) (cardN κ)) at h
  exact h.of_sum_left.sum (h.of_sum_right.netSum hc)

namespace Hybrid

variable {O J : ℕ → Type} {LI I : (κ : ℕ) → J κ → Type}
  {cardI : (κ : ℕ) → J κ → ℕ} {lendI : ∀ κ x, LI κ x ≃ Fin (cardI κ x)}
  {iI : DepWordInterface I}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {lendP : ∀ κ x, LP κ x ≃ Fin (cardP κ x)} {lendN : ∀ κ q, LN κ q ≃ Fin (cardN κ q)}
  {ρ : ∀ κ, Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (Sum.elim (LP κ) (LN κ))
    (protocolSpec n In Out NetQ NetR)}
  (cert : DepQPTCertificate (LE := fun κ => Sum.elim (LP κ) (LN κ)) ρ iI
    (.const (WordInterface.protocol party net)) lendI (lendSum lendP lendN))
  (nq : WordPort NQ NR) {T : Type} (tag : iI.Channel → T) (target : T)

/-- Relabel the original imports and forward child requests with their ordered wires.
The forwarded reply is normalized after truncation and the private state is unchanged. -/
def wrapWord (cardNQ : ℕ → NQ → ℕ) (p : PPTParam n) (ch : Unit ⊕ Unit) (w s : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ T) (List Bool × List Bool) :=
  let run := fun c u => ProbOracleComp.simulate (importWord tag p.replyBound)
    (qWordHandleDep ρ iI (.const (WordInterface.protocol party net)) lendI (lendSum lendP lendN)
      cert.own cert.codec p (c, u) s)
  match ch with
  | .inl () => run (.inl ()) w
  | .inr () =>
    if w.headD false then
      (fun r : List Bool × List Bool => (true :: r.1, r.2)) <$>
        ((fun r => ((WordInterface.net nq).replyNormalize () r,
          (cert.codec p.secParam p.corrupted).enc
            ((cert.codec p.secParam p.corrupted).decode s))) <$>
          (List.take p.replyBound <$>
            ProbOracleComp.query
              (.inr target, passWord (.const (WordInterface.net nq)) cardNQ p.secParam () w.tail)))
    else (fun r : List Bool × List Bool => (false :: r.1, r.2)) <$> run (.inr ()) w.tail

/-- Party requests use the original handler on the whole word. -/
theorem wrapWord_party (cardNQ : ℕ → NQ → ℕ) (p : PPTParam n) (w s : List Bool) :
    wrapWord cert nq tag target cardNQ p (.inl ()) w s =
      ProbOracleComp.simulate (importWord tag p.replyBound)
        (qWordHandleDep ρ iI (.const (WordInterface.protocol party net)) lendI (lendSum lendP lendN)
          cert.own cert.codec p (.inl (), w) s) := by rfl

/-- A missing or false tag selects the original network. -/
theorem wrapWord_network (cardNQ : ℕ → NQ → ℕ) (p : PPTParam n) (w s : List Bool)
    (hb : w.headD false = false) :
    wrapWord cert nq tag target cardNQ p (.inr ()) w s =
      (fun r => (false :: r.1, r.2)) <$> ProbOracleComp.simulate (importWord tag p.replyBound)
        (qWordHandleDep ρ iI (.const (WordInterface.protocol party net)) lendI (lendSum lendP lendN)
          cert.own cert.codec p (.inr (), w.tail) s) := by
  simp only [wrapWord, hb, Bool.false_eq_true, ite_false]

/-- A true tag forwards the payload. The reply carries the same tag. -/
theorem wrapWord_forward (cardNQ : ℕ → NQ → ℕ) (p : PPTParam n) (w s : List Bool)
    (hb : w.headD false = true) :
    wrapWord cert nq tag target cardNQ p (.inr ()) w s =
      (fun r => (true :: (WordInterface.net nq).replyNormalize () r,
        (cert.codec p.secParam p.corrupted).enc
          ((cert.codec p.secParam p.corrupted).decode s))) <$>
        (List.take p.replyBound <$>
          ProbOracleComp.query
            (.inr target,
              passWord (.const (WordInterface.net nq)) cardNQ p.secParam () w.tail)) := by
  simp only [wrapWord, hb, ite_true, Functor.map_map]

/-- The handler is uniform over all parameters, requests and initial state words. -/
theorem wrapWord_ppt [Finite T] [DecidableEq T]
    (hcard : HasLendCard n (.const (WordInterface.net nq)) cardNQ) :
    IsOraclePPTOn (inputEnc n (Unit ⊕ Unit)) (encProd encBits encBits)
      (fun x => wrapWord cert nq tag target cardNQ x.1 x.2.1.1 x.2.1.2 x.2.2) := by
  let X := Input n (Unit ⊕ Unit)
  let enc := inputEnc n (Unit ⊕ Unit)
  refine IsOraclePPTOn.finite_cases (input := enc) (tagEncoding := encFinite _)
    (tag := fun x : X => x.2.1.1)
    (branch := fun ch x => wrapWord cert nq tag target cardNQ x.1 ch x.2.1.2 x.2.2)
    (by realize_ppt [X, enc, inputEnc, encHandlerCall]) ?_
  rintro (⟨⟩ | ⟨⟩)
  · exact relabelWord_ppt (Unit ⊕ Unit) cert tag (.inl ())
  have ht : ComputableInPolyTime (fun x : X => (x.1, (x.2.1.1, x.2.1.2.tail), x.2.2))
      enc enc := by realize_ppt [X, enc, inputEnc, encHandlerCall]
  have hb : ComputableInPolyTime (fun x : X => x.2.1.2.headD false)
      enc encBool := by realize_ppt [X, enc, inputEnc, encHandlerCall]
  exact IsOraclePPTOn.cond hb
    (((forwardWord_ppt (Unit ⊕ Unit) cert (.const _) hcard target ()).preprocess ht).map
      (f := fun r : List Bool × List Bool => (true :: r.1, r.2)) (by realize_ppt))
    (((relabelWord_ppt (Unit ⊕ Unit) cert tag (.inr ())).preprocess ht).map
      (f := fun r : List Bool × List Bool => (false :: r.1, r.2)) (by realize_ppt))

/-- The state growth bound covers the whole input and its tail. The child branch
forwards one request without changing the encoded state. -/
theorem wrapWord_preserve (cardNQ : ℕ → NQ → ℕ)
    (p : PPTParam n) (ch : Unit ⊕ Unit) (w : List Bool)
    (s : (ρ p.secParam p.corrupted).State) (result : List Bool × List Bool)
    (hr : result ∈ OracleComp.support (wrapWord cert nq tag target cardNQ p ch w
      ((cert.codec p.secParam p.corrupted).enc s))) :
    result.2.length ≤ ((cert.codec p.secParam p.corrupted).enc s).length +
      (cert.growth p w + cert.growth p w.tail) := by
  rcases ch with ⟨⟩ | ⟨⟩
  · rw [wrapWord_party] at hr
    exact (cert.preserve p (.inl (), w) s result
      (ProbOracleComp.support_simulate_subset _ _ hr)).trans
      (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  cases hb : w.headD false
  · rw [wrapWord_network _ _ _ _ _ _ _ _ hb] at hr
    obtain ⟨r, hrun, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact (cert.preserve p (.inr (), w.tail) s r
      (ProbOracleComp.support_simulate_subset _ _ hrun)).trans
      (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  · rw [wrapWord_forward _ _ _ _ _ _ _ _ hb] at hr
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    rw [WordCodec.decode_enc]
    exact Nat.le_add_right _ _

end Hybrid

end Cslib.Crypto.Protocols.UC.Quantum
end
