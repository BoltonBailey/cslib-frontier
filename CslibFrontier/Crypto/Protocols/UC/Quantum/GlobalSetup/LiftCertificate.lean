/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.LiftWord
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentPorts
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict quantum polynomial time for forwarding to a shared setup

The lifted adversary preserves its state codec, private wires and growth bound.
`DepQPTCertificate.gLiftAdversary` certifies its three handler branches using
uniform normalization and computable lending counts for the party and setup ports.

`QMachine.IsDepReplyBounded.gLiftAdversary` requires a separate bound on the
original control replies. Its witness adds the two polynomial bounds for
normalizing truncated party and setup replies. For a fixed caller,
`Computational.DepReplyCap.of_global` turns this into a computable cap.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open GlobalLift
open Cslib.Quantum Cslib.Probability
open Turing.MultiTapeTM DepWordInterface

variable {n : ℕ} {In Out NQ NR AQ AR G O : ℕ → Type}
  {LP : (k : ℕ) → Fin n × In k → Type} {LN : (k : ℕ) → NQ k → Type}
  {LA : (k : ℕ) → AQ k → Type} {LG GS : (k : ℕ) → G k → Type}
  {iP : DepWordInterface (fun k => partySpec n (In k) (Out k))}
  {iN : DepWordInterface (fun k => netSpec (NQ k) (NR k))}
  {iA : DepWordInterface (fun k => netSpec (AQ k) (AR k))}
  {iG : DepWordInterface GS}
  {cP : ∀ k, Fin n × In k → ℕ} {cN : ∀ k, NQ k → ℕ}
  {cA : ∀ k, AQ k → ℕ} {cG : ∀ k, G k → ℕ}
  {lP : ∀ k q, LP k q ≃ Fin (cP k q)}
  {lN : ∀ k q, LN k q ≃ Fin (cN k q)}
  {lA : ∀ k q, LA k q ≃ Fin (cA k q)}
  {lG : ∀ k q, LG k q ≃ Fin (cG k q)}

variable {M : GlobalLift.Adversary n O NR AR LN LA LG GS}

variable (cert : DepQPTCertificate M (iN.sum iG) iA (lendSum lN lG) lA)
variable (normP : iP.UniformNormalization) (normG : iG.UniformNormalization)
  (cardP : HasLendCard n iP cP) (cardG : HasLendCard n iG cG)

include normP normG cardP cardG in
private theorem GlobalLift.handle_ppt :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ ((iP.Channel ⊕ iN.Channel) ⊕ iG.Channel))
      (DepLift.inputEnc n ((iP.Channel ⊕ iA.Channel) ⊕ iG.Channel)) (encProd encBits encBits)
      (fun x => liftedStep (lP := lP) cert x.1 x.2.1 x.2.2) := by
  let Call := DepLift.Input n ((iP.Channel ⊕ iA.Channel) ⊕ iG.Channel)
  let enc := DepLift.inputEnc n ((iP.Channel ⊕ iA.Channel) ⊕ iG.Channel)
  refine IsOraclePPTOn.finite_cases (input := enc) (tagEncoding := encFinite _)
    (tag := fun x : Call => x.2.1.1)
    (branch := fun ch x => liftedStep (lP := lP) cert x.1 (ch, x.2.1.2) x.2.2)
    (by realize_ppt [enc, DepLift.inputEnc, encHandlerCall]) ?_
  rintro ((ch | ch) | ch)
  · exact (DepLift.forwardWord_ppt _ cert normP cardP (.inl (.inl ch)) ch).of_eq
      (fun x => (step_party (lP := lP) cert x.1 ch x.2.1.2 x.2.2).symm)
  · exact (DepLift.relabelWord_ppt _ cert (Sum.map Sum.inr id) ch).of_eq
      (fun x => (step_adv (lP := lP) cert x.1 ch x.2.1.2 x.2.2).symm)
  · exact (DepLift.forwardWord_ppt _ cert normG cardG (.inr ch) ch).of_eq
      (fun x => (step_setup (lP := lP) cert x.1 ch x.2.1.2 x.2.2).symm)

/-- Give the adversary's caller direct access to the party and setup ports.
The lifted machine uses the original codec, private layout and growth bound. -/
@[expose] def DepQPTCertificate.gLiftAdversary :
    DepQPTCertificate (machine (LP := LP) (Out := Out) M)
      ((iP.sum iN).sum iG) ((iP.sum iA).sum iG)
      (lendSum (lendSum lP lN) lG) (lendSum (lendSum lP lA) lG) where
  codec := cert.codec
  own := cert.own
  init := cert.init
  handle := by exact GlobalLift.handle_ppt cert normP normG cardP cardG
  normalize := cert.normalize
  lendCard := by exact (cardP.sum cert.lendCard).sum cardG
  growth := cert.growth
  growth_poly := cert.growth_poly
  preserve p := by
    rintro ⟨ch, w⟩ s result hs
    change (M p.secParam p.corrupted).State at s
    change result ∈ OracleComp.support (liftedStep (lP := lP) cert p (ch, w)
      ((cert.codec p.secParam p.corrupted).enc s)) at hs
    rcases ch with (ch | ch) | ch
    · rw [step_party] at hs
      supp_cases hs [WordCodec.decode_enc]
      exact Nat.le_add_right _ _
    · rw [step_adv] at hs
      exact cert.preserve p (ch, w) s result (ProbOracleComp.support_simulate_subset _ _ hs)
    · rw [step_setup] at hs
      supp_cases hs [WordCodec.decode_enc]
      exact Nat.le_add_right _ _
  elementary k C q s := by
    rcases q with (p | q) | g
    · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (OracleComp.QueriesSatisfy.query trivial)
    · refine queriesSatisfy_simulate_forward
        (handler := liftNetImportsWithG (LP := LP k) (Out := Out k))
        (cert.elementary k C q s) (fun _ => rfl) ?_
      rintro (q | g) e <;> exact ProbOracleComp.QueriesSatisfy.query trivial
    · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (OracleComp.QueriesSatisfy.query trivial)

/-- Efficiently forwarding both ports preserves strict uniform quantum polynomial time. -/
theorem QMachine.IsDepQPTFamily.gLiftAdversary
    (h : QMachine.IsDepQPTFamily M (iN.sum iG) iA (lendSum lN lG) lA)
    (normP : iP.UniformNormalization) (normG : iG.UniformNormalization)
    (cardP : HasLendCard n iP cP) (cardG : HasLendCard n iG cG) :
    QMachine.IsDepQPTFamily (machine (LP := LP) (Out := Out) M)
      ((iP.sum iN).sum iG) ((iP.sum iA).sum iG)
      (lendSum (lendSum lP lN) lG) (lendSum (lendSum lP lA) lG) :=
  h.map fun cert => cert.gLiftAdversary normP normG cardP cardG

/-- Bound every supported reply by the sum of three polynomials. The control
branch uses the original bound. The other two use uniform normalization of a
bounded prefix, independently of the caller's requests and wire placements. -/
theorem QMachine.IsDepReplyBounded.gLiftAdversary
    (h : QMachine.IsDepReplyBounded M (iN.sum iG) iA (lendSum lN lG))
    (hp : iP.UniformNormalization) (hg : iG.UniformNormalization) :
    QMachine.IsDepReplyBounded (machine (LP := LP) (Out := Out) M)
      ((iP.sum iN).sum iG) ((iP.sum iA).sum iG) (lendSum (lendSum lP lN) lG) := by
  obtain ⟨b, hb, hfit⟩ := h
  obtain ⟨g, hgpoly, hg⟩ := hg.exists_reply_take_bound n
  obtain ⟨a, hapoly, hp⟩ := hp.exists_reply_take_bound n
  refine ⟨fun p => a p + b p + g p, (hapoly.add hb).add hgpoly, fun p q pos s x hx => ?_⟩
  change (M p.secParam p.corrupted).State at s
  rcases q with (j | j) | j
  · erw [QMachine.gLiftAdversary_handle_party, qLowerWith_map, qLowerWith_query_inr] at hx
    supp_cases hx [DepWordInterface.atParam, WordInterface.sum, OracleSpec.sum]
    exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (hp p j _))
  · erw [QMachine.gLiftAdversary_handle_adv,
      lower_imports (iP := iP) (iN := iN) (iG := iG) (lP := lP) (lN := lN) (lG := lG)] at hx
    exact Nat.le_add_right_of_le (Nat.le_add_left_of_le
      (hfit p j pos s x (ProbOracleComp.support_simulate_subset _ _ hx)))
  · erw [QMachine.gLiftAdversary_handle_setup, qLowerWith_map, qLowerWith_query_inr] at hx
    supp_cases hx [DepWordInterface.atParam, WordInterface.sum, OracleSpec.sum]
    exact Nat.le_add_left_of_le (hg p j _)

end Cslib.Crypto.Protocols.UC.Quantum
