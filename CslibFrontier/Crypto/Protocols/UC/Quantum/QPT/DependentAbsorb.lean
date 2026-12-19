/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLift
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentPorts
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Absorbing an adversary in a dependent quantum environment

The environment may call either the party port or the adversary. Absorbing the adversary
runs its native program inside the environment and forwards party requests. The word
interpreter needs a polynomial-time cap on replies reached by this caller. A global
bound on adversary replies suffices because the pass-through port reads only a prefix of
each imported reply. Uniform normalization across security parameters bounds the length
of that prefix after re-encoding.

## Main results

* `DepWordInterface.UniformNormalization.exists_reply_take_bound` bounds the encoded length
  of a normalized reply after the caller reads a bounded prefix.
* `QMachine.IsDepReplyBounded.liftRight` transports reply bounds across the pass-through port.
* `DepQEnvironmentOn.IsQPT.absorbAdversary_of_reachable` uses a cap for a particular caller.
* `DepQEnvironmentOn.IsQPT.absorbAdversary` uses a global polynomial bound on the original
  adversary's replies to certify the linked environment.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DepWordInterface

open Cslib.Crypto.Protocols.UC.Quantum Turing.MultiTapeTM

/-- Uniform normalization bounds re-encoded replies after truncation to the caller's reply cap. -/
theorem UniformNormalization.exists_reply_take_bound
    {ιL : ℕ → Type} {L : (κ : ℕ) → ιL κ → Type} {iL : DepWordInterface L}
    (h : iL.UniformNormalization) (n : ℕ) :
    ∃ bound : PPTParam n → ℕ, PolyBounded (fun p => (encPPTParam n p).length) bound ∧
      ∀ (p : PPTParam n) (q : ιL p.secParam) (w : List Bool),
        (iL.reply p.secParam q (iL.decodeReply p.secParam q (List.take p.replyBound w))).length ≤
          bound p := by
  obtain ⟨scale, d, hnorm⟩ := h.reply.polyBounded_length.exists_le
  refine ⟨fun p => scale * (2 * p.secParam + 2 * Nat.card iL.Channel + 10 + p.replyBound)^d,
    by growth_poly, fun p q w => ?_⟩
  rw [iL.reply_decodeReply]
  have hch := length_encFinite_lt (iL.channel p.secParam q)
  exact (hnorm (p.secParam, iL.channel p.secParam q, List.take p.replyBound w)).trans
    (Nat.mul_le_mul_left scale (Nat.pow_le_pow_left (by
      unfold normInput
      enc_len [List.length_take]) d))

end Cslib.Crypto.Protocols.UC.DepWordInterface

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface DepLift
open scoped Cslib.OracleSpec

variable {n : ℕ} {O ιL ιR ιE : ℕ → Type}
  {LL L : (κ : ℕ) → ιL κ → Type} {LR R : (κ : ℕ) → ιR κ → Type}
  {LE E : (κ : ℕ) → ιE κ → Type}
  {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LR κ) (R κ) (LE κ) (E κ)}
  {iL : DepWordInterface L} {iR : DepWordInterface R} {iE : DepWordInterface E}
  {cardL : ∀ κ, ιL κ → ℕ} {lendL : ∀ κ q, LL κ q ≃ Fin (cardL κ q)}
  {cardR : ∀ κ, ιR κ → ℕ} {lendR : ∀ κ q, LR κ q ≃ Fin (cardR κ q)}
  {cardE : ∀ κ, ιE κ → ℕ} {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}

/-- Reply bounds survive the pass-through lift. The added replies are
bounded by uniform normalization of the truncated imported replies. -/
theorem QMachine.IsDepReplyBounded.liftRight
    (h : QMachine.IsDepReplyBounded M iR iE lendR) (hnorm : iL.UniformNormalization) :
    QMachine.IsDepReplyBounded (machine M L LL) (iL.sum iR) (iL.sum iE)
      (lendSum lendL lendR) := by
  obtain ⟨bound, hpoly, hle⟩ := h
  obtain ⟨left, hleftPoly, hleft⟩ := hnorm.exists_reply_take_bound n
  refine ⟨fun p => bound p + left p, hpoly.add hleftPoly, fun p q pos s x hx => ?_⟩
  rcases q with l | e
  · change x ∈ OracleComp.support (qLowerWith ((iL.atParam p.secParam).sum (iR.atParam p.secParam))
      (lendSum lendL lendR p.secParam) pos p.replyBound
      ((((M p.secParam p.corrupted).liftRight (LL p.secParam) (L p.secParam)).handle (.inl l)).run
        s)) at hx
    rw [qLowerWith_liftRight_handle_inl] at hx
    supp_cases hx [DepWordInterface.atParam, WordInterface.sum, OracleSpec.sum]
    exact Nat.le_add_left_of_le (hleft p l _)
  · change x ∈ OracleComp.support (qLowerWith ((iL.atParam p.secParam).sum (iR.atParam p.secParam))
      (lendSum lendL lendR p.secParam) pos p.replyBound
      ((((M p.secParam p.corrupted).liftRight (LL p.secParam) (L p.secParam)).handle (.inr e)).run
        s)) at hx
    rw [qLowerWith_liftRight_handle_inr] at hx
    exact Nat.le_add_right_of_le (hle p e pos s x (ProbOracleComp.support_simulate_subset _ _ hx))

variable [∀ κ, Wires (O κ)]
  {Z : DepQEnvironmentOn (fun κ => Sum.elim (LL κ) (LE κ)) (fun κ => L κ ⊕ₒ E κ)}

/-- For a fixed corruption set `C`, a polynomial-time cap for this caller suffices to
absorb the adversary. It bounds replies reached after adding the pass-through port, for
every device and oracle. The port needs uniform normalization and a polynomial-time
procedure for writing its lending count in unary. -/
theorem DepQEnvironmentOn.IsQPT.absorbAdversary_of_reachable
    (hZ : Z.IsQPT (iL.sum iE) (lendSum lendL lendE))
    (hnorm : iL.UniformNormalization) (hcard : HasLendCard n iL cardL)
    (hA : QMachine.IsDepQPTFamily M iR iE lendR lendE) (C : Finset (Fin n))
    (hcap : Computational.DepReplyCap (machine M L LL) (iL.sum iR) (iL.sum iE)
      (lendSum lendL lendR) C Z) :
    (Z.link (machine M L LL) C).IsQPT (iL.sum iR) (lendSum lendL lendR) := by
  obtain ⟨cert⟩ := hA
  exact hZ.link_of_reachable ⟨cert.liftRight iL lendL hnorm hcard⟩ C hcap

/-- For a fixed corruption set `C`, a strict QPT environment can absorb a strict QPT
adversary with a global polynomial reply bound. The party port must have uniform
polynomial-time normalization and a lending count computable in polynomial time in unary. -/
theorem DepQEnvironmentOn.IsQPT.absorbAdversary
    (hZ : Z.IsQPT (iL.sum iE) (lendSum lendL lendE))
    (hnorm : iL.UniformNormalization) (hcard : HasLendCard n iL cardL)
    (hA : QMachine.IsDepQPTFamily M iR iE lendR lendE)
    (hAR : QMachine.IsDepReplyBounded M iR iE lendR)
    (C : Finset (Fin n)) :
    (Z.link (machine M L LL) C).IsQPT (iL.sum iR) (lendSum lendL lendR) :=
  hZ.absorbAdversary_of_reachable hnorm hcard hA C
    (Computational.DepReplyCap.of_global Z C (hAR.liftRight hnorm))

end Cslib.Crypto.Protocols.UC.Quantum
end
