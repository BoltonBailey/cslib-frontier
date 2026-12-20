/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLift
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.Simulate

/-!
# Word handlers for the quantum adversary with shared setup access

`QMachine.gLiftAdversary` exposes two ports beside the adversary's own interface.
Party and direct setup requests pass through the adversary with their original
wire loans. On the adversary branch, a network request moves past the party port
while a setup request keeps its channel.

`GlobalLift.lower_imports` proves this channel translation correct at any wire
placement and reply cap. The three handler equations specialize to the adversary's
state codec, including normalization on malformed words.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.GlobalLift

open Cslib.Quantum Cslib.Probability
open Turing.MultiTapeTM DepWordInterface
open scoped Cslib.OracleSpec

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

/-- Adversaries importing both a routed network and the shared setup. -/
abbrev Adversary (n : ℕ) (O NR AR : ℕ → Type)
    (LN : (k : ℕ) → NQ k → Type) (LA : (k : ℕ) → AQ k → Type)
    (LG GS : (k : ℕ) → G k → Type) :=
  (k : ℕ) → Finset (Fin n) →
    QMachine (O k) (Sum.elim (LN k) (LG k)) (netSpec (NQ k) (NR k) ⊕ₒ GS k)
      (LA k) (netSpec (AQ k) (AR k))

variable {M : Adversary n O NR AR LN LA LG GS}

/-- The family with the party and shared setup ports exposed to its caller. -/
abbrev machine (M : Adversary n O NR AR LN LA LG GS) :=
  fun k C => (M k C).gLiftAdversary (LP := LP k) (Out := Out k)

/-- One lowered activation with the original state codec and private layout. -/
abbrev liftedStep (cert : DepQPTCertificate M (iN.sum iG) iA (lendSum lN lG) lA)
    (p : PPTParam n) (r : ((iP.Channel ⊕ iA.Channel) ⊕ iG.Channel) × List Bool) (s : List Bool) :=
  qWordHandleDep (machine (LP := LP) (Out := Out) M) ((iP.sum iN).sum iG)
    ((iP.sum iA).sum iG) (lendSum (lendSum lP lN) lG) (lendSum (lendSum lP lA) lG)
    cert.own cert.codec p r s

/-- Retagging after lowering agrees with lifting imports before lowering. -/
theorem lower_imports {k : ℕ} {V α : Type} (pos : WirePos V) (cap : ℕ)
    (prog : ProbOracleComp (QPorts V (Sum.elim (LN k) (LG k)) (netSpec (NQ k) (NR k) ⊕ₒ GS k)) α) :
    qLowerWith (((iP.sum iN).sum iG).atParam k) (lendSum (lendSum lP lN) lG k) pos cap
        (ProbOracleComp.simulate (liftNetImportsWithG (LP := LP k) (Out := Out k)) prog) =
      ProbOracleComp.simulate
        (DepLift.importWord (Sum.map (Sum.inr (α := iP.Channel)) id) cap)
        (qLowerWith ((iN.sum iG).atParam k) (lendSum lN lG k) pos cap prog) := by
  refine ProbOracleComp.simulate_simulate_congr _ _ _ _ prog fun q => ?_
  rcases q with op | ⟨q | g, e⟩
  · simp only [liftNetImportsWithG, qLowerQuery, ProbOracleComp.simulate_query]
    exact (simulate_lowerOp_of_remap
      (DepLift.importWord (Sum.map (Sum.inr : iN.Channel → iP.Channel ⊕ iN.Channel)
        (id : iG.Channel → iG.Channel)) cap)
      id (List.take 1) (fun _ _ => rfl) (fun w => by simp) pos pos (fun _ => rfl) op).symm
  all_goals
    simp only [liftNetImportsWithG, qLowerQuery, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_map, DepLift.importWord, Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun w => ?_)
    simp only [List.take_take, min_self]
    rfl

variable (cert : DepQPTCertificate M (iN.sum iG) iA (lendSum lN lG) lA)

/-- The party command is forwarded with normalized words to the exact loan. -/
theorem step_party (p : PPTParam n) (ch : iP.Channel) (w s : List Bool) :
    liftedStep (lP := lP) cert p (.inl (.inl ch), w) s =
      (fun r => (iP.replyNormalize p.secParam ch r,
        (cert.codec p.secParam p.corrupted).enc ((cert.codec p.secParam p.corrupted).decode s))) <$>
        (List.take p.replyBound <$>
          ProbOracleComp.query
            (spec := fun _ :
              (DeviceOperation ⊕ ((iP.Channel ⊕ iN.Channel) ⊕ iG.Channel)) × List Bool => List Bool)
            (.inr (.inl (.inl ch)), DepLift.passWord iP cP p.secParam ch w)) := by
  let k := p.secParam
  let c := cert.codec k p.corrupted
  exact DepLift.forwardWord_eq iP lP (cert.own k) (fun x => Sum.inl (Sum.inl x)) k p.replyBound ch w
    c.enc (c.decode s)

/-- The direct setup command borrows its own wires and returns the reply through
the setup port without changing the adversary's private state. -/
theorem step_setup (p : PPTParam n) (ch : iG.Channel) (w s : List Bool) :
    liftedStep (lP := lP) cert p (.inr ch, w) s =
      (fun r => (iG.replyNormalize p.secParam ch r,
        (cert.codec p.secParam p.corrupted).enc ((cert.codec p.secParam p.corrupted).decode s))) <$>
        (List.take p.replyBound <$>
          ProbOracleComp.query
            (spec := fun _ :
              (DeviceOperation ⊕ ((iP.Channel ⊕ iN.Channel) ⊕ iG.Channel)) × List Bool => List Bool)
            (.inr (.inr ch), DepLift.passWord iG cG p.secParam ch w)) := by
  let k := p.secParam
  let c := cert.codec k p.corrupted
  exact DepLift.forwardWord_eq iG lG (cert.own k) Sum.inr k p.replyBound ch w
    c.enc (c.decode s)

/-- The original activation retains its algorithm under the global lift. -/
theorem step_adv (p : PPTParam n) (ch : iA.Channel) (w s : List Bool) :
    liftedStep (lP := lP) cert p (.inl (.inr ch), w) s =
      ProbOracleComp.simulate
        (DepLift.importWord (Sum.map (Sum.inr (α := iP.Channel)) id) p.replyBound)
        (qWordHandleDep M (iN.sum iG) iA (lendSum lN lG) lA cert.own cert.codec p (ch, w) s) := by
  let k := p.secParam
  let q := iA.decodeQuery k ch w
  rw [qWordHandleDep, qWordHandle, ProbOracleComp.simulate_map]
  exact congrArg (fun prog => (fun out : AR k × (M k p.corrupted).State =>
    (iA.reply k q out.1, (cert.codec k p.corrupted).enc out.2)) <$> prog)
    (lower_imports (iP := iP) (iN := iN) (iG := iG) (lP := lP) (lN := lN) (lG := lG)
      (WirePos.frame (cert.own k) (cA k q) (lA k q)) p.replyBound
      (((M k p.corrupted).handle q).run ((cert.codec k p.corrupted).decode s)))

end Cslib.Crypto.Protocols.UC.Quantum.GlobalLift
