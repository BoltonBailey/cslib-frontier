/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.QPT.Relay
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Machines
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.Simulate

/-!
# Lowering the lifted controller's child branch

A controller that can call a global setup routes only its child network requests. The setup
keeps its own channels, caller encodings and ordered lists of lent wires.

## Main results

* `LiveQPT.lower_child` commutes lowering with `Live.raiseChild` in the presence of a setup.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface
open scoped Cslib.OracleSpec

open ReplacementQPT

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (child : WordPort (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  {L : ℕ → RoutedNetQ n SubIn NQ → Type}
  {cp : ℕ → Fin n × In → ℕ} {cn : ℕ → NetQ → ℕ} {c : ℕ → RoutedNetQ n SubIn NQ → ℕ}
  {G : ℕ → Type} {LG GS : (k : ℕ) → G k → Type}
  {cG : (k : ℕ) → G k → ℕ} {lG : ∀ k x, LG k x ≃ Fin (cG k x)}
  {iG : DepWordInterface GS}

/-- Route the lowered child program on the network channel. A setup call bypasses this
routing and retains the same reply cap as the original call. -/
theorem lower_child {V α : Type} (lp : ∀ k x, LP k x ≃ Fin (cp k x))
    (ln : ∀ k x, LN k x ≃ Fin (cn k x)) (lc : ∀ k x, L k x ≃ Fin (c k x))
    (hz : child.replyDecoder.decode [] = .inl none) (k : ℕ) (pos : WirePos V) (cap : ℕ)
    (prog : ProbOracleComp (QPorts V (Sum.elim (L k) (LG k))
      (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR) ⊕ₒ GS k)) α) :
    qLowerWith (((DepWordInterface.const (WordInterface.net (party.sum (net.sum child)))).sum
        iG).atParam k) (lendSum (lendSum lp (lendSum ln lc)) lG k) pos cap
        (ProbOracleComp.simulate (Live.raiseChild (LP k) (LN k) Out NetR (LG k) (GS k) id) prog) =
      ProbOracleComp.simulate (relay (Sum.inl () : Unit ⊕ iG.Channel) cap)
        (qLowerWith (((DepWordInterface.const (WordInterface.net child)).sum iG).atParam k)
          (lendSum lc lG k) pos cap prog) := by
  refine ProbOracleComp.simulate_simulate_congr _ _ _ _ prog fun q => ?_
  rcases q with op | ⟨r | g, e⟩
  · simp only [Live.raiseChild, qLowerQuery, ProbOracleComp.simulate_query]
    exact (simulate_relay_lowerOp (.inl () : Unit ⊕ iG.Channel) cap pos op).symm
  · simp only [Live.raiseChild, qLowerQuery, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_map, Functor.map_map]
    exact simulate_relay_child party net child (.inl () : Unit ⊕ iG.Channel) hz cap
      (child.query r) (lentPositions pos (lc k r) e)
  · simp only [Live.raiseChild, qLowerQuery, ProbOracleComp.simulate_query, Functor.map_map]
    exact simulate_relay_other (.inl () : Unit ⊕ iG.Channel) cap
      (c := .inr (iG.channel k g)) (by simp) _ (iG.decodeReply k g)

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
