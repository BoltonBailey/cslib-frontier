/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Layout

import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Committed-AND Straight-Line Simulator, `midMachine`, and Ideal Handler Semantics

Defines `comAndSim cap`, its call-budget bound (`X + 2`), pure synchronization mirrors, the
intermediate two-hop machine `midMachine`, and single-step ideal closed-evaluation equations.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ComAndSim`, `SimProverState`, `SimProverState.ann?`,
  `ComAndSimState`, `ComAndSimState.setBank`, `ComAndSimState.setProver`,
  `ComAndSimState.setVerifier`, `comAndSimHandle`, `comAndSim`, `syncUserCommitPure`,
  `syncUserOpenPure`, `syncProofPure`, `syncSlotPure`, `midMachine`.

## Main results

* `Cslib.Crypto.Protocols.UC.comAndSim_handle_inl`, `comAndSim_polyBounded`,
  `syncProofPure_simVerifier`, `syncProofPure_bits_of_corrupt`, `syncSlotPure_simVerifier`,
  `syncSlotPure_bits_of_corrupt`, `syncUserOpenPure_simVerifier`, `syncUserOpenPure_bits`,
  `hcom2_stepInput_openLin_bits`, `midMachine_handle_inl_of_ne_queryAnd`, `midMachine_init_eval`,
  `closeEval_ideal_inr_of_pure`, `closeEval_ideal_readProof`, `closeEval_ideal_sendChallenge`,
  `closeEval_ideal_deliverChallenge`, `closeEval_ideal_finishVerify`,
  `closeEval_ideal_corruptHCom`, `closeEval_ideal_hcomBackdoor`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.Probability OracleComp

/-! ### Simulator state and setters -/

/-- Type of a dummy-adversary simulator for `comAndProtocol` against `fHComAnd`. -/
abbrev ComAndSim : Type 1 :=
  ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
    (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)

/-- Simulator-side prover state for an honest prover's target slot `idD`. -/
inductive SimProverState : Type
  | idle
  | committed (idA idB : ℕ)
  | responded (idA idB : ℕ) (es tBits : List Bool)
  deriving DecidableEq, Repr

/-- Read the announced `(idA, idB)` pair from a `SimProverState`, if any. -/
@[expose, simp, scoped grind =] def SimProverState.ann? : SimProverState → Option (ℕ × ℕ)
  | .idle => none
  | .committed idA idB | .responded idA idB _ _ => some (idA, idB)

/-- Internal state of the straight-line simulator `comAndSim cap`. -/
structure ComAndSimState : Type where
  /-- Internally simulated `fHCom2 (extCap cap)` state. -/
  simHCom : HCom2State
  /-- Simulated honest-prover AND-proof state per `(sender, idD)`. -/
  simProver : Fin 2 → ℕ → SimProverState := fun _ _ => .idle
  /-- Simulated honest-verifier AND-verification state per `(sender, idD)`. -/
  simVerifier : Fin 2 → ℕ → VerifierProofState := fun _ _ => .idle

private abbrev FComAndRoutedSpec :=
  netSpec (RoutedNetQ 2 HComAndInput HComAndBackdoor)
    (RoutedNetR HComAndOutput (Option HComAndOutput))

/-- Update bank `sender` of `simHCom`. -/
@[expose] def ComAndSimState.setBank (s : ComAndSimState) (sender : Fin 2) (b : HComState) :
    ComAndSimState :=
  { s with simHCom := { bank := Function.update s.simHCom.bank sender b } }

/-- Update `simProver sender idD` to `st`. -/
@[expose] def ComAndSimState.setProver (s : ComAndSimState) (sender : Fin 2) (idD : ℕ)
    (st : SimProverState) : ComAndSimState :=
  { s with
    simProver := Function.update s.simProver sender (Function.update (s.simProver sender) idD st) }

/-- Update `simVerifier sender idD` to `st`. -/
@[expose] def ComAndSimState.setVerifier (s : ComAndSimState) (sender : Fin 2) (idD : ℕ)
    (st : VerifierProofState) : ComAndSimState :=
  { s with
    simVerifier :=
      Function.update s.simVerifier sender (Function.update (s.simVerifier sender) idD st) }

/-- `ComAndSimState.setBank` updates `simHCom.bank` at `sender`. -/
@[simp, scoped grind =]
theorem ComAndSimState.simHCom_setBank (s : ComAndSimState) (sender : Fin 2) (b : HComState) :
    (s.setBank sender b).simHCom = { bank := Function.update s.simHCom.bank sender b } := rfl

/-- `ComAndSimState.setBank` preserves `simProver`. -/
@[simp, scoped grind =]
theorem ComAndSimState.simProver_setBank (s : ComAndSimState) (sender : Fin 2) (b : HComState) :
    (s.setBank sender b).simProver = s.simProver := rfl

/-- `ComAndSimState.setBank` preserves `simVerifier`. -/
@[simp, scoped grind =]
theorem ComAndSimState.simVerifier_setBank (s : ComAndSimState) (sender : Fin 2) (b : HComState) :
    (s.setBank sender b).simVerifier = s.simVerifier := rfl

/-- `ComAndSimState.setProver` preserves `simHCom`. -/
@[simp, scoped grind =]
theorem ComAndSimState.simHCom_setProver (s : ComAndSimState) (sender : Fin 2) (idD : ℕ)
    (st : SimProverState) : (s.setProver sender idD st).simHCom = s.simHCom := rfl

/-- `ComAndSimState.setProver` updates `simProver`. -/
@[simp, scoped grind =]
theorem ComAndSimState.simProver_setProver (s : ComAndSimState) (sender : Fin 2) (idD : ℕ)
    (st : SimProverState) :
    (s.setProver sender idD st).simProver =
      Function.update s.simProver sender (Function.update (s.simProver sender) idD st) := rfl

/-- `ComAndSimState.setProver` preserves `simVerifier`. -/
@[simp, scoped grind =]
theorem ComAndSimState.simVerifier_setProver (s : ComAndSimState) (sender : Fin 2) (idD : ℕ)
    (st : SimProverState) : (s.setProver sender idD st).simVerifier = s.simVerifier := rfl

/-- `ComAndSimState.setVerifier` preserves `simHCom`. -/
@[simp, scoped grind =]
theorem ComAndSimState.simHCom_setVerifier (s : ComAndSimState) (sender : Fin 2) (idD : ℕ)
    (st : VerifierProofState) : (s.setVerifier sender idD st).simHCom = s.simHCom := rfl

/-- `ComAndSimState.setVerifier` preserves `simProver`. -/
@[simp, scoped grind =]
theorem ComAndSimState.simProver_setVerifier (s : ComAndSimState) (sender : Fin 2) (idD : ℕ)
    (st : VerifierProofState) : (s.setVerifier sender idD st).simProver = s.simProver := rfl

/-- `ComAndSimState.setVerifier` updates `simVerifier`. -/
@[simp, scoped grind =]
theorem ComAndSimState.simVerifier_setVerifier (s : ComAndSimState) (sender : Fin 2) (idD : ℕ)
    (st : VerifierProofState) :
    (s.setVerifier sender idD st).simVerifier =
      Function.update s.simVerifier sender (Function.update (s.simVerifier sender) idD st) := rfl

/-! ### Backdoor synchronization helpers and straight-line simulator `comAndSim` -/

private def maybeQueryNet (cond : Bool) (q : RoutedNetQ 2 HComAndInput HComAndBackdoor) :
    ProbOracleComp FComAndRoutedSpec Unit :=
  if cond then queryNet q >>= fun _ => pure () else pure ()

private def syncIf (skip : Bool) (q : HComAndBackdoor)
    (f : Option HComAndOutput → ComAndSimState) (s : ComAndSimState) :
    ProbOracleComp FComAndRoutedSpec ComAndSimState :=
  if skip then pure s
  else queryNet (.inr q) >>= fun r => pure <| match r with
    | .inr o => f o
    | .inl _ => s

private def simSyncUserOpen (C : Finset (Fin 2)) (c : ℕ) (sender : Fin 2) (ids : List ℕ)
    (s : ComAndSimState) : ProbOracleComp FComAndRoutedSpec ComAndSimState :=
  syncIf (sender ∈ C || !ids.all (· < c) || ((s.simHCom.bank sender).opened ids).isSome)
    (.hcom ⟨sender, .queryOpen ids⟩) (fun
    | some (.openedLin _ v) =>
      s.setBank sender { s.simHCom.bank sender with
        opened := Function.update (s.simHCom.bank sender).opened ids (some v) }
    | _ => s) s

private def simSyncProof (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (idD : ℕ)
    (s : ComAndSimState) : ProbOracleComp FComAndRoutedSpec ComAndSimState :=
  syncIf (sender ∈ C || s.simProver sender idD ≠ .idle || !(idD < c)) (.queryAnd sender idD) (fun
    | some (.andVerified _ idA idB _) =>
      (s.setBank sender (markAuxCommitted (s.simHCom.bank sender) c κ idD κ)).setProver
        sender idD (.committed idA idB)
    | _ => s) s

private def simSyncSlot (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (id : ℕ)
    (s : ComAndSimState) : ProbOracleComp FComAndRoutedSpec ComAndSimState :=
  if sender ∈ C then pure s
  else if id < c then
    syncIf ((s.simHCom.bank sender).bits id).isSome (.hcom ⟨sender, .queryCommit id⟩) (fun
      | some (.committed _) =>
        s.setBank sender { s.simHCom.bank sender with
          bits := Function.update (s.simHCom.bank sender).bits id (some false) }
      | _ => s) s
  else if 0 < κ && id < c + 2 * κ * c then
    simSyncProof C c κ sender (((id - c) / 2) / κ) s
  else pure s

private def simBackdoorStep (s1 : ComAndSimState) (sender : Fin 2) (bq : HComBackdoor)
    (fwd : Bool) : ProbOracleComp FComAndRoutedSpec
      (RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimState) := do
  let res := s1.simHCom.stepBackdoor ⟨sender, bq⟩
  maybeQueryNet fwd (.inr (.hcom ⟨sender, bq⟩))
  return (.inr (.inr (.inr res.1)), { s1 with simHCom := res.2 })

/-- Single-activation transition handler of the straight-line simulator `comAndSim cap`. -/
def comAndSimHandle (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) :
    StateT ComAndSimState (ProbOracleComp (netSpec (RoutedNetQ 2 HComAndInput HComAndBackdoor)
      (RoutedNetR HComAndOutput (Option HComAndOutput))))
      (RoutedNetR HComAndOutput ComAndFullNetR) :=
  fun s =>
  let c := cap κ
  match q with
  | .inl _ => pure (.inl none, s)
  | .inr (.inl (.readProof sender idD)) =>
    if sender ∈ C then pure (.inr (.inl (.proofAnn none)), s)
    else do
      let s1 ← simSyncProof C c κ sender idD s
      return (.inr (.inl (.proofAnn (s1.simProver sender idD).ann?)), s1)
  | .inr (.inl (.sendChallenge sender idA idB idD)) =>
    let v := 1 - sender
    if v ∈ C then pure (.inr (.inl (.challenge none)), s)
    else do
      let s1 ← simSyncProof C c κ sender idD s
      match s1.simVerifier sender idD with
      | .challenged idA' idB' es =>
        if idA' = idA && idB' = idB then return (.inr (.inl (.challenge (some es))), s1)
        else return (.inr (.inl (.challenge none)), s1)
      | .idle =>
        let authOk := if sender ∈ C then true
          else (s1.simProver sender idD).ann? == some (idA, idB)
        let b := s1.simHCom.bank sender
        if idA < c && idB < c && idD < c && authOk && !b.aborted &&
            b.comDelivered idA && b.comDelivered idB && b.comDelivered idD &&
            evalCheckAuxCom b c κ idD κ then do
          let es ← ProbOracleComp.sample (sampleBits κ)
          return (.inr (.inl (.challenge (some es))),
            s1.setVerifier sender idD (.challenged idA idB es))
        else return (.inr (.inl (.challenge none)), s1)
      | .verified _ _ | .aborted => return (.inr (.inl (.challenge none)), s1)
  | .inr (.inl (.deliverChallenge sender idD es)) =>
    if sender ∈ C then pure (.inr (.inl .ack), s)
    else do
      let s1 ← simSyncProof C c κ sender idD s
      match s1.simProver sender idD with
      | .committed idA idB =>
        if es.length = κ then do
          let tBits ← ProbOracleComp.sample (sampleBits κ)
          let b' := recordAuxOpen (s1.simHCom.bank sender) c κ idD idA idB es tBits κ
          let s2 := (s1.setBank sender b').setProver sender idD (.responded idA idB es tBits)
          return (.inr (.inl .ack), s2)
        else return (.inr (.inl .ack), s1)
      | .idle | .responded _ _ _ _ => return (.inr (.inl .ack), s1)
  | .inr (.inl (.finishVerify sender idD)) =>
    let v := 1 - sender
    if v ∈ C then pure (.inr (.inl .ack), s)
    else match s.simVerifier sender idD with
      | .challenged idA idB es =>
        let b := s.simHCom.bank sender
        if b.aborted then pure (.inr (.inl .ack), s)
        else match evalVerifyAux b c κ idD idA idB es κ with
          | .accepted => do
            maybeQueryNet (decide (sender ∈ C)) (.inl (sender, .proveAnd idA idB idD))
            let _ ← queryNet (.inr (.deliverAnd sender idD))
            return (.inr (.inl .ack), s.setVerifier sender idD (.verified idA idB))
          | .rejected => do
            let _ ← queryNet (.inr (.abortAnd sender idD))
            return (.inr (.inl .ack), s.setVerifier sender idD .aborted)
          | .waiting => pure (.inr (.inl .ack), s)
      | .idle | .verified _ _ | .aborted => pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl (i, cmd))) =>
    if i ∉ C then pure (.inr (.inr (.inl none)), s)
    else match cmd with
      | .commit id b => do
        let res := s.simHCom.stepInput i (.commit id b)
        maybeQueryNet (decide (id < c)) (.inl (i, .commit id b))
        return (.inr (.inr (.inl res.1)), { s with simHCom := res.2 })
      | .openLin ids => do
        let res := s.simHCom.stepInput i (.openLin ids)
        maybeQueryNet (ids.all (· < c)) (.inl (i, .openLin ids))
        return (.inr (.inr (.inl res.1)), { s with simHCom := res.2 })
      | .queryCommit _ | .queryOpen _ =>
        pure (.inr (.inr (.inl (s.simHCom.stepInput i cmd).1)), s)
  | .inr (.inr (.inr ⟨sender, bq⟩)) => match bq with
      | .queryCommit id => simSyncSlot C c κ sender id s >>= (simBackdoorStep · sender bq false)
      | .queryOpen ids => simSyncUserOpen C c sender ids s >>= (simBackdoorStep · sender bq false)
      | .deliverCommit id =>
        simSyncSlot C c κ sender id s >>= (simBackdoorStep · sender bq (decide (id < c)))
      | .deliverOpen ids =>
        simSyncUserOpen C c sender ids s >>= (simBackdoorStep · sender bq (ids.all (· < c)))
      | .abort => simBackdoorStep s sender .abort true

/-- Unified straight-line simulator for the dummy adversary of `comAndProtocol cap` against
`fHComAnd cap`, covering all static corruption sets `C ⊆ Fin 2`. -/
@[expose] def comAndSim (cap : ℕ → ℕ) : ComAndSim := fun κ C =>
  { State := ComAndSimState
    init := pure { simHCom := HCom2State.init (extCap cap κ) }
    handle := comAndSimHandle cap κ C }

/-- On a routed party-input query, `comAndSim` returns `.inl none` without changing state. -/
theorem comAndSim_handle_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : Fin 2 × HComAndInput) (s : ComAndSimState) :
    ((comAndSim cap κ C).handle (.inl q)).run s = pure (.inl none, s) := by
  simp [comAndSim, comAndSimHandle, StateT.run]

/-! ### Call-budget bound for `comAndSim` -/

private theorem qb_ite_pure {α : Type} {c : Prop} [Decidable c] {n : ℕ}
    {p : ProbOracleComp FComAndRoutedSpec α} {a : α} (hp : IsQueryBounded p n) :
    IsQueryBounded (if c then p else Pure.pure a) n := by
  split_ifs <;> first | exact hp | exact .pure _ _

private theorem qb_pure_ite {α : Type} {c : Prop} [Decidable c] {n : ℕ} {a : α}
    {q : ProbOracleComp FComAndRoutedSpec α} (hq : IsQueryBounded q n) :
    IsQueryBounded (if c then Pure.pure a else q) n := by
  split_ifs <;> first | exact .pure _ _ | exact hq

private theorem maybeQueryNet_qb (cond : Bool) (q : RoutedNetQ 2 HComAndInput HComAndBackdoor) :
    IsQueryBounded (maybeQueryNet cond q) 1 := qb_ite_pure (IsCostBounded.query _).bind_pure

private theorem syncIf_qb (skip : Bool) (q : HComAndBackdoor)
    (f : Option HComAndOutput → ComAndSimState) (s : ComAndSimState) :
    IsQueryBounded (syncIf skip q f s) 1 := qb_pure_ite (IsCostBounded.query _).bind_pure

private theorem simSyncSlot_qb (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (id : ℕ)
    (s : ComAndSimState) : IsQueryBounded (simSyncSlot C c κ sender id s) 1 := by
  dsimp only [simSyncSlot]
  refine qb_pure_ite ?_
  split_ifs <;> first | exact syncIf_qb .. | exact .pure _ _

private theorem simBackdoorStep_qb (s : ComAndSimState) (sender : Fin 2) (bq : HComBackdoor)
    (fwd : Bool) : IsQueryBounded (simBackdoorStep s sender bq fwd) 1 :=
  (maybeQueryNet_qb ..).bind_pure

/-- Every activation of `comAndSim cap` makes at most `κ + 2` calls. -/
theorem comAndSim_polyBounded (cap : ℕ → ℕ) :
    (comAndSim cap).PolyBounded (Polynomial.X + 2) := fun κ C => by
  have hev : (Polynomial.X + 2 : Polynomial ℕ).eval κ = κ + 2 := by
    simp [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
  rw [hev]
  refine ⟨.pure _ _, fun q s => ?_⟩
  rcases q with _ | nq | ⟨i, cmd⟩ | ⟨sender, bq⟩ <;>
    dsimp only [comAndSim, comAndSimHandle, StateT.run]
  · exact .pure _ _
  · cases nq with
    | readProof sender idD => exact qb_pure_ite ((syncIf_qb ..).bind_pure.mono (by omega))
    | sendChallenge sender _ _ idD =>
      refine qb_pure_ite <| ((syncIf_qb ..).bind (m := κ) fun s1 => ?_).mono (by omega)
      cases s1.simVerifier sender idD with
      | challenged _ _ _ => exact qb_pure_ite (.pure _ _)
      | verified _ _ | aborted => exact .pure _ _
      | idle =>
        exact qb_ite_pure (Machine.isQueryBounded_sample (sampleBits_isQueryBounded κ)).bind_pure
    | deliverChallenge sender idD _ =>
      refine qb_pure_ite <| ((syncIf_qb ..).bind (m := κ) fun s1 => ?_).mono (by omega)
      cases s1.simProver sender idD with
      | committed _ _ =>
        exact qb_ite_pure (Machine.isQueryBounded_sample (sampleBits_isQueryBounded κ)).bind_pure
      | idle | responded _ _ _ _ => exact .pure _ _
    | finishVerify sender idD =>
      refine qb_pure_ite ?_
      cases s.simVerifier sender idD with
      | challenged idA idB es =>
        refine qb_pure_ite ?_
        cases evalVerifyAux (s.simHCom.bank sender) (cap κ) κ idD idA idB es κ with
        | accepted =>
          exact ((maybeQueryNet_qb ..).bind fun _ =>
            (IsCostBounded.query _).bind_pure).mono (by omega)
        | rejected => exact (IsCostBounded.query _).bind_pure.mono (by omega)
        | waiting => exact .pure _ _
      | idle | verified _ _ | aborted => exact .pure _ _
  · refine qb_pure_ite ?_
    cases cmd with
    | commit _ _ | openLin _ => exact (maybeQueryNet_qb ..).bind_pure.mono (by omega)
    | queryCommit _ | queryOpen _ => exact .pure _ _
  · cases bq with
    | queryCommit _ | deliverCommit _ =>
      exact ((simSyncSlot_qb ..).bind fun _ => simBackdoorStep_qb ..).mono (by omega)
    | queryOpen _ | deliverOpen _ =>
      exact ((syncIf_qb ..).bind fun _ => simBackdoorStep_qb ..).mono (by omega)
    | abort => exact (simBackdoorStep_qb ..).mono (by omega)

/-! ### Pure sync mirrors and frame lemmas -/

/-- Pure mirror of `simSyncUserCommit`: mirrors user commitment `id` of `sender` from `sF` into
`sS`. -/
@[expose] def syncUserCommitPure (sender : Fin 2) (id : ℕ) (sS : ComAndSimState)
    (sF : HComAndState) : ComAndSimState :=
  if ((sS.simHCom.bank sender).bits id).isSome then sS
  else if ((sF.hcom.bank sender).bits id).isSome then
    let b := sS.simHCom.bank sender
    sS.setBank sender { b with bits := Function.update b.bits id (some false) }
  else sS

/-- Pure mirror of `simSyncUserOpen`: mirrors user linear opening `ids` of honest `sender ∉ C` from
`sF` into `sS`. -/
@[expose] def syncUserOpenPure (C : Finset (Fin 2)) (c : ℕ) (sender : Fin 2) (ids : List ℕ)
    (sS : ComAndSimState) (sF : HComAndState) : ComAndSimState :=
  if sender ∈ C || !ids.all (· < c) || ((sS.simHCom.bank sender).opened ids).isSome then sS
  else match (sF.hcom.bank sender).opened ids with
    | some v =>
      let b := sS.simHCom.bank sender
      sS.setBank sender { b with opened := Function.update b.opened ids (some v) }
    | none => sS

/-- Pure mirror of `simSyncProof`: mirrors honest prover `sender ∉ C`'s AND proof at `idD < c`
from `sF` into `sS`. -/
@[expose] def syncProofPure (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (idD : ℕ)
    (sS : ComAndSimState) (sF : HComAndState) : ComAndSimState :=
  if sender ∈ C || sS.simProver sender idD ≠ .idle || !(idD < c) then sS
  else match sF.andSlots sender idD with
    | .pending idA idB | .verified idA idB =>
      let b' := markAuxCommitted (sS.simHCom.bank sender) c κ idD κ
      (sS.setBank sender b').setProver sender idD (.committed idA idB)
    | .idle | .aborted => sS

/-- Pure mirror of `simSyncSlot`: mirrors user slot `< c` or decoded auxiliary slot of honest
`sender ∉ C` from `sF` into `sS`. -/
@[expose] def syncSlotPure (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (id : ℕ)
    (sS : ComAndSimState) (sF : HComAndState) : ComAndSimState :=
  if sender ∈ C then sS
  else if id < c then syncUserCommitPure sender id sS sF
  else if 0 < κ && id < c + 2 * κ * c then
    syncProofPure C c κ sender (((id - c) / 2) / κ) sS sF
  else sS

/-- `syncProofPure` leaves `simVerifier` unchanged. -/
@[simp, scoped grind =]
theorem syncProofPure_simVerifier (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2)
    (idD : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    (syncProofPure C c κ sender idD sS sF).simVerifier = sS.simVerifier := by
  dsimp only [syncProofPure]
  split_ifs
  · rfl
  · cases sF.andSlots sender idD <;> rfl

/-- `syncProofPure` preserves committed bits of every corrupted party `s ∈ C`. -/
theorem syncProofPure_bits_of_corrupt {C : Finset (Fin 2)} (c κ : ℕ) (sender : Fin 2)
    {s : Fin 2} (hs : s ∈ C) (idD : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    ((syncProofPure C c κ sender idD sS sF).simHCom.bank s).bits = (sS.simHCom.bank s).bits := by
  by_cases hm : sender ∈ C
  · simp [syncProofPure, hm]
  · have hne : s ≠ sender := fun e => hm (e ▸ hs)
    dsimp only [syncProofPure]
    split_ifs
    · rfl
    · cases sF.andSlots sender idD <;> simp [hne]

/-- `syncSlotPure` leaves `simVerifier` unchanged. -/
@[simp, scoped grind =]
theorem syncSlotPure_simVerifier (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2)
    (id : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    (syncSlotPure C c κ sender id sS sF).simVerifier = sS.simVerifier := by
  dsimp only [syncSlotPure, syncUserCommitPure]
  split_ifs <;> simp

/-- `syncSlotPure` preserves committed bits of every corrupted party `s ∈ C`. -/
theorem syncSlotPure_bits_of_corrupt {C : Finset (Fin 2)} (c κ : ℕ) (sender : Fin 2)
    {s : Fin 2} (hs : s ∈ C) (id : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    ((syncSlotPure C c κ sender id sS sF).simHCom.bank s).bits = (sS.simHCom.bank s).bits := by
  dsimp only [syncSlotPure, syncUserCommitPure]
  split_ifs with h1 <;>
    first | rfl | exact syncProofPure_bits_of_corrupt c κ sender hs _ sS sF |
      simp [show s ≠ sender from fun e => h1 (e ▸ hs)]

/-- `syncUserOpenPure` leaves `simVerifier` unchanged. -/
@[simp, scoped grind =]
theorem syncUserOpenPure_simVerifier (C : Finset (Fin 2)) (c : ℕ) (sender : Fin 2)
    (ids : List ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    (syncUserOpenPure C c sender ids sS sF).simVerifier = sS.simVerifier := by
  dsimp only [syncUserOpenPure]
  split_ifs
  · rfl
  · cases (sF.hcom.bank sender).opened ids <;> rfl

/-- `syncUserOpenPure` leaves committed bits of every bank unchanged. -/
@[simp, scoped grind =]
theorem syncUserOpenPure_bits (C : Finset (Fin 2)) (c : ℕ) (sender s : Fin 2)
    (ids : List ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    ((syncUserOpenPure C c sender ids sS sF).simHCom.bank s).bits =
      (sS.simHCom.bank s).bits := by
  dsimp only [syncUserOpenPure]
  split_ifs
  · rfl
  · cases (sF.hcom.bank sender).opened ids with
    | none => rfl
    | some _ => by_cases e : s = sender <;> simp [e]

/-- `openLin` on `HCom2State` leaves all committed bits unchanged. -/
@[simp, scoped grind =]
theorem hcom2_stepInput_openLin_bits (b : HCom2State) (i s : Fin 2) (ids : List ℕ) :
    ((b.stepInput i (.openLin ids)).2.bank s).bits = (b.bank s).bits := by
  dsimp only [HCom2State.stepInput, HComState.stepSender]
  rcases eq_or_ne s i with rfl | e
  · simp only [Function.update_self]
    split_ifs <;> rfl
  · simp [e]

/-! ### Intermediate machine `midMachine` and single-step ideal handler equations -/

/-- Intermediate closed machine for the two-hop proof: identical to the ideal execution
`execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C` on every state transition, differing
only in that honest `queryAnd` reads `sS.simVerifier` directly. -/
@[expose] def midMachine (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty ComAndExecSpec where
  State := ComAndSimState × HComAndState
  init := (execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).init
  handle
    | .inl (i, .queryAnd idA idB idD) =>
      if i ∈ C then pure none
      else fun s =>
        let sender := 1 - i
        let r : Option HComAndOutput :=
          match s.1.simVerifier sender idD with
          | .verified idA' idB' =>
            if idA' = idA && idB' = idB then some (.andVerified sender idA idB idD)
            else if (s.2.hcom.bank sender).aborted then some .aborted else none
          | .aborted => some .aborted
          | .idle | .challenged _ _ _ =>
            if (s.2.hcom.bank sender).aborted then some .aborted else none
        pure (r, s)
    | q => (execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle q

theorem midMachine_handle_inl_of_ne_queryAnd (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComAndInput) (hne : ∀ a b d, x ≠ .queryAnd a b d) :
    (midMachine cap κ C).handle (.inl (i, x)) =
      (execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle (.inl (i, x)) := by
  cases x with
  | queryAnd a b d => exact (hne a b d rfl).elim
  | commit _ _ | openLin _ | queryCommit _ | queryOpen _ | proveAnd _ _ _ => rfl

theorem midMachine_init_eval (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (midMachine cap κ C).init.eval =
      PMF.pure ({ simHCom := HCom2State.init (extCap cap κ) }, HComAndState.init (cap κ)) := by
  change (execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).init.eval = _
  simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, comAndSim, fHComAnd,
    IdealFunctionality.toProtocol, corruptRouter, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind]

private theorem runFrom_fHComAnd_qNet (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComAndInput HComAndBackdoor) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom (liftNet (queryNet q)) sF =
      pure (routedPure C HComAndState.stepInput HComAndState.stepBackdoor q sF) := by
  dsimp only [liftNet]
  rw [Machine.liftRightProgram_query]
  refine (Machine.runFrom_query (corruptRouter C ((fHComAnd cap).toProtocol κ C)) (.inr q)
    sF).trans ?_
  exact (fHComAnd cap).corruptRouter_handle_inr_run_pure κ C (fun _ _ _ => rfl)
    (fun _ _ => rfl) q sF

private theorem runFrom_fHComAnd_backdoor_bind {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (q : HComAndBackdoor)
    (k : RoutedNetR HComAndOutput (Option HComAndOutput) → ProbOracleComp FComAndRoutedSpec α)
    (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (queryNet (.inr q) >>= k)) sF =
      (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (k (.inr (sF.stepBackdoor q).1))) (sF.stepBackdoor q).2 :=
  runFrom_liftNet_bind_of_pure _ k (runFrom_fHComAnd_qNet cap κ C (.inr q) sF)

private theorem runFrom_fHComAnd_pure {α : Type} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (a : α) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom (liftNet (pure a)) sF =
      pure (a, sF) :=
  rfl

private theorem runFrom_maybeQueryNet_bind {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (cond : Bool) (q : RoutedNetQ 2 HComAndInput HComAndBackdoor)
    (k : Unit → ProbOracleComp FComAndRoutedSpec α) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (maybeQueryNet cond q >>= k)) sF =
      (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom (liftNet (k ()))
        (if cond then (routedPure C HComAndState.stepInput HComAndState.stepBackdoor q sF).2
         else sF) := by
  cases cond with
  | false => rfl
  | true =>
    simp only [maybeQueryNet, ↓reduceIte]
    exact runFrom_liftNet_bind_of_pure _ k
      ((runFrom_liftNet_bind_of_pure _ (fun _ => pure ())
        (runFrom_fHComAnd_qNet cap κ C q sF)).trans (runFrom_fHComAnd_pure cap κ C () _))

private theorem runFrom_fHComAnd_sample_pure {α β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (p : ProbComp α) (f : α → β) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (ProbOracleComp.sample p >>= fun a => pure (f a))) sF =
      (ProbOracleComp.sample p >>= fun a => pure (f a, sF)) := by
  dsimp only [liftNet]
  rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
  exact Machine.runFrom_sample_bind (corruptRouter C ((fHComAnd cap).toProtocol κ C)) p _ sF

private theorem runFrom_syncIf (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (skip : Bool) (q : HComAndBackdoor) (f : Option HComAndOutput → ComAndSimState)
    (sS : ComAndSimState) (sF : HComAndState) (hpres : (sF.stepBackdoor q).2 = sF) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (syncIf skip q f sS)) sF =
      pure (if skip then sS else f (sF.stepBackdoor q).1, sF) := by
  cases skip with
  | true => rfl
  | false =>
    simp only [syncIf, Bool.false_eq_true, ↓reduceIte]
    rw [runFrom_fHComAnd_backdoor_bind cap κ C, hpres]
    rfl

private theorem runFrom_syncUserOpen (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (c : ℕ) (sender : Fin 2) (ids : List ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (simSyncUserOpen C c sender ids sS)) sF =
      pure (syncUserOpenPure C c sender ids sS sF, sF) := by
  refine (runFrom_syncIf cap κ C _ _ _ sS sF (by
    simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor])).trans ?_
  dsimp only [syncUserOpenPure, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
    HComState.stepBackdoor]
  cases (decide (sender ∈ C) || !ids.all (· < c) ||
      ((sS.simHCom.bank sender).opened ids).isSome) <;>
    cases (sF.hcom.bank sender).opened ids <;> cases (sF.hcom.bank sender).aborted <;> rfl

private theorem runFrom_syncProof (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (c : ℕ) (sender : Fin 2) (idD : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (simSyncProof C c κ sender idD sS)) sF =
      pure (syncProofPure C c κ sender idD sS sF, sF) := by
  refine (runFrom_syncIf cap κ C _ _ _ sS sF (by
    dsimp only [HComAndState.stepBackdoor]
    cases sF.andSlots sender idD <;> rfl)).trans ?_
  dsimp only [syncProofPure, HComAndState.stepBackdoor]
  cases (decide (sender ∈ C) || decide (sS.simProver sender idD ≠ .idle) || !decide (idD < c)) <;>
    cases sF.andSlots sender idD <;> cases (sF.hcom.bank sender).aborted <;> rfl

private theorem runFrom_simBackdoorStep (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s1 : ComAndSimState) (sender : Fin 2) (bq : HComBackdoor) (fwd : Bool) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (simBackdoorStep s1 sender bq fwd)) sF =
      pure ((.inr (.inr (.inr (s1.simHCom.stepBackdoor ⟨sender, bq⟩).1)),
        { s1 with simHCom := (s1.simHCom.stepBackdoor ⟨sender, bq⟩).2 }),
        if fwd then (sF.stepBackdoor (.hcom ⟨sender, bq⟩)).2 else sF) := by
  dsimp only [simBackdoorStep]
  rw [runFrom_maybeQueryNet_bind cap κ C, routedPure_inr]
  rfl

private theorem runFrom_syncSlot (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (c : ℕ) (sender : Fin 2) (id : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (simSyncSlot C c κ sender id sS)) sF =
      pure (syncSlotPure C c κ sender id sS sF, sF) := by
  dsimp only [simSyncSlot, syncSlotPure]
  split_ifs
  · rfl
  · refine (runFrom_syncIf cap κ C _ _ _ sS sF (by
      simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor])).trans ?_
    dsimp only [syncUserCommitPure, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
      HComState.stepBackdoor]
    cases ((sS.simHCom.bank sender).bits id).isSome <;>
      cases ((sF.hcom.bank sender).bits id).isSome <;> cases (sF.hcom.bank sender).aborted <;> rfl
  · exact runFrom_syncProof cap κ C c sender _ sS sF
  · rfl

private theorem closeEval_ideal_inr_eq (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) (sS : ComAndSimState) (sF : HComAndState) :
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle (.inr q)).run
          (sS, sF)) =
      (Machine.closeEval
        ((corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
          (liftNet (comAndSimHandle cap κ C q sS)) sF)).map
        fun x => (x.1.1, (x.1.2, x.2)) :=
  (congrArg Machine.closeEval
    (execMachine_handle_inr (fHComAnd cap).toProtocol (comAndSim cap) κ C q (sS, sF))).trans
    (Machine.closeEval_map _ _)

theorem closeEval_ideal_inr_of_pure (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) (sS sS' : ComAndSimState)
    (sF sF' : HComAndState) (r : RoutedNetR HComAndOutput ComAndFullNetR)
    (h : (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (((comAndSim cap κ C).handle q).run sS)) sF = pure ((r, sS'), sF')) :
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle (.inr q)).run
          (sS, sF)) =
      PMF.pure (r, (sS', sF')) := by
  refine (closeEval_ideal_inr_eq cap κ C q sS sF).trans ?_
  refine (congrArg (fun p => PMF.map _ (Machine.closeEval p)) h).trans ?_
  uc_norm

theorem closeEval_ideal_readProof (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idD : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    let s1 := syncProofPure C (cap κ) κ sender idD sS sF
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inr (.inl (.readProof sender idD))))).run (sS, sF)) =
      PMF.pure
        (.inr (.inl (.proofAnn (if sender ∈ C then none else (s1.simProver sender idD).ann?))),
          (if sender ∈ C then sS else s1, sF)) := by
  intro s1
  refine (closeEval_ideal_inr_eq cap κ C _ sS sF).trans ?_
  dsimp only [comAndSimHandle]
  by_cases hm : sender ∈ C
  · uc_norm [hm, ↓reduceIte, runFrom_fHComAnd_pure]
  · simp only [hm, ↓reduceIte]
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncProof cap κ C (cap κ) sender idD sS sF)]
    uc_norm [runFrom_fHComAnd_pure]

theorem closeEval_ideal_sendChallenge (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idA idB idD : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    let s1 := syncProofPure C (cap κ) κ sender idD sS sF
    let b := s1.simHCom.bank sender
    let authOk := if sender ∈ C then true else (s1.simProver sender idD).ann? == some (idA, idB)
    let cond := decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
      authOk && !b.aborted && b.comDelivered idA && b.comDelivered idB &&
      b.comDelivered idD && evalCheckAuxCom b (cap κ) κ idD κ
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))).run (sS, sF)) =
      if (1 - sender) ∈ C then PMF.pure (.inr (.inl (.challenge none)), (sS, sF))
      else match s1.simVerifier sender idD with
        | .challenged idA' idB' es =>
          if idA' = idA && idB' = idB then
            PMF.pure (.inr (.inl (.challenge (some es))), (s1, sF))
          else PMF.pure (.inr (.inl (.challenge none)), (s1, sF))
        | .idle =>
          if cond then
            (sampleBits κ).eval.map fun es =>
              (.inr (.inl (.challenge (some es))),
                (s1.setVerifier sender idD (.challenged idA idB es), sF))
          else PMF.pure (.inr (.inl (.challenge none)), (s1, sF))
        | .verified _ _ | .aborted => PMF.pure (.inr (.inl (.challenge none)), (s1, sF)) := by
  dsimp only
  refine (closeEval_ideal_inr_eq cap κ C _ sS sF).trans ?_
  dsimp only [comAndSimHandle]
  by_cases hv : (1 - sender) ∈ C
  · uc_norm [hv, ↓reduceIte, runFrom_fHComAnd_pure]
  · simp only [hv, ↓reduceIte]
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncProof cap κ C (cap κ) sender idD sS sF)]
    generalize syncProofPure C (cap κ) κ sender idD sS sF = s1'
    cases s1'.simVerifier sender idD with
    | challenged _ _ _ =>
      dsimp only
      split_ifs <;> uc_norm [runFrom_fHComAnd_pure]
    | verified _ _ | aborted => uc_norm [runFrom_fHComAnd_pure]
    | idle =>
      dsimp only
      split_ifs <;> uc_norm [runFrom_fHComAnd_sample_pure, runFrom_fHComAnd_pure]

theorem closeEval_ideal_deliverChallenge (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idD : ℕ) (es : List Bool) (sS : ComAndSimState) (sF : HComAndState) :
    let s1 := syncProofPure C (cap κ) κ sender idD sS sF
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inr (.inl (.deliverChallenge sender idD es))))).run (sS, sF)) =
      if sender ∈ C then PMF.pure (.inr (.inl .ack), (sS, sF))
      else match s1.simProver sender idD with
        | .committed idA idB =>
          if es.length = κ then
            (sampleBits κ).eval.map fun tBits =>
              (.inr (.inl .ack),
                (((s1.setBank sender
                    (recordAuxOpen (s1.simHCom.bank sender) (cap κ) κ idD idA idB es tBits
                      κ)).setProver
                  sender idD (.responded idA idB es tBits)), sF))
          else PMF.pure (.inr (.inl .ack), (s1, sF))
        | .idle | .responded _ _ _ _ => PMF.pure (.inr (.inl .ack), (s1, sF)) := by
  dsimp only
  refine (closeEval_ideal_inr_eq cap κ C _ sS sF).trans ?_
  dsimp only [comAndSimHandle]
  by_cases hm : sender ∈ C
  · uc_norm [hm, ↓reduceIte, runFrom_fHComAnd_pure]
  · simp only [hm, ↓reduceIte]
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncProof cap κ C (cap κ) sender idD sS sF)]
    generalize syncProofPure C (cap κ) κ sender idD sS sF = s1'
    cases s1'.simProver sender idD with
    | idle | responded _ _ _ _ => uc_norm [runFrom_fHComAnd_pure]
    | committed _ _ =>
      dsimp only
      split_ifs <;> uc_norm [runFrom_fHComAnd_sample_pure, runFrom_fHComAnd_pure]

theorem closeEval_ideal_finishVerify (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idD : ℕ) (sS : ComAndSimState) (sF : HComAndState) :
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inr (.inl (.finishVerify sender idD))))).run (sS, sF)) =
      if (1 - sender) ∈ C then PMF.pure (.inr (.inl .ack), (sS, sF))
      else match sS.simVerifier sender idD with
        | .challenged idA idB es =>
          if (sS.simHCom.bank sender).aborted then PMF.pure (.inr (.inl .ack), (sS, sF))
          else match evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es κ with
            | .accepted =>
              if sender ∈ C then
                let sF1 := (sF.stepInput sender (.proveAnd idA idB idD)).2
                let sF2 := (sF1.stepBackdoor (.deliverAnd sender idD)).2
                PMF.pure (.inr (.inl .ack), (sS.setVerifier sender idD (.verified idA idB), sF2))
              else
                let sF1 := (sF.stepBackdoor (.deliverAnd sender idD)).2
                PMF.pure (.inr (.inl .ack), (sS.setVerifier sender idD (.verified idA idB), sF1))
            | .rejected =>
              let sF1 := (sF.stepBackdoor (.abortAnd sender idD)).2
              PMF.pure (.inr (.inl .ack), (sS.setVerifier sender idD .aborted, sF1))
            | .waiting => PMF.pure (.inr (.inl .ack), (sS, sF))
        | .idle | .verified _ _ | .aborted => PMF.pure (.inr (.inl .ack), (sS, sF)) := by
  refine (closeEval_ideal_inr_eq cap κ C _ sS sF).trans ?_
  dsimp only [comAndSimHandle]
  by_cases hv : (1 - sender) ∈ C
  · uc_norm [hv, ↓reduceIte, runFrom_fHComAnd_pure]
  · simp only [hv, ↓reduceIte]
    cases sS.simVerifier sender idD with
    | idle | verified _ _ | aborted => uc_norm [runFrom_fHComAnd_pure]
    | challenged idA idB es =>
      dsimp only
      cases (sS.simHCom.bank sender).aborted with
      | true => uc_norm [↓reduceIte, runFrom_fHComAnd_pure]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es κ with
        | waiting => uc_norm [runFrom_fHComAnd_pure]
        | rejected => uc_norm [runFrom_fHComAnd_backdoor_bind cap κ C, runFrom_fHComAnd_pure]
        | accepted =>
          rw [runFrom_maybeQueryNet_bind cap κ C]
          by_cases hm : sender ∈ C
          · uc_norm [hm, decide_eq_true_eq, ↓reduceIte, routedPure_inl_of_mem _ _ hm,
              runFrom_fHComAnd_backdoor_bind cap κ C, runFrom_fHComAnd_pure]
          · uc_norm [hm, decide_eq_true_eq, ↓reduceIte,
              runFrom_fHComAnd_backdoor_bind cap κ C, runFrom_fHComAnd_pure]

theorem closeEval_ideal_corruptHCom (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (cmd : HComInput) (sS : ComAndSimState) (sF : HComAndState) :
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inr (.inr (.inl (i, cmd)))))).run (sS, sF)) =
      if i ∉ C then PMF.pure (.inr (.inr (.inl none)), (sS, sF))
      else match cmd with
        | .commit id b =>
          let res := sS.simHCom.stepInput i (.commit id b)
          PMF.pure (.inr (.inr (.inl res.1)),
            ({ sS with simHCom := res.2 },
              if id < cap κ then (sF.stepInput i (.commit id b)).2 else sF))
        | .openLin ids =>
          let res := sS.simHCom.stepInput i (.openLin ids)
          PMF.pure (.inr (.inr (.inl res.1)),
            ({ sS with simHCom := res.2 },
              if ids.all (· < cap κ) then (sF.stepInput i (.openLin ids)).2 else sF))
        | .queryCommit id =>
          PMF.pure (.inr (.inr (.inl (sS.simHCom.stepInput i (.queryCommit id)).1)), (sS, sF))
        | .queryOpen ids =>
          PMF.pure (.inr (.inr (.inl (sS.simHCom.stepInput i (.queryOpen ids)).1)), (sS, sF)) := by
  refine (closeEval_ideal_inr_eq cap κ C _ sS sF).trans ?_
  dsimp only [comAndSimHandle]
  by_cases hi : i ∈ C
  · simp only [hi, not_true_eq_false, ↓reduceIte]
    cases cmd with
    | commit _ _ | openLin _ =>
      dsimp only
      rw [runFrom_maybeQueryNet_bind cap κ C]
      uc_norm [decide_eq_true_eq, routedPure_inl_of_mem _ _ hi, runFrom_fHComAnd_pure]
    | queryCommit _ | queryOpen _ => uc_norm [runFrom_fHComAnd_pure]
  · uc_norm [hi, not_false_eq_true, ↓reduceIte, runFrom_fHComAnd_pure]

theorem closeEval_ideal_hcomBackdoor (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (bq : HComBackdoor) (sS : ComAndSimState) (sF : HComAndState) :
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inr (.inr (.inr ⟨sender, bq⟩))))).run (sS, sF)) =
      match bq with
      | .queryCommit id =>
        let s1 := syncSlotPure C (cap κ) κ sender id sS sF
        let res := s1.simHCom.stepBackdoor ⟨sender, .queryCommit id⟩
        PMF.pure (.inr (.inr (.inr res.1)), ({ s1 with simHCom := res.2 }, sF))
      | .queryOpen ids =>
        let s1 := syncUserOpenPure C (cap κ) sender ids sS sF
        let res := s1.simHCom.stepBackdoor ⟨sender, .queryOpen ids⟩
        PMF.pure (.inr (.inr (.inr res.1)), ({ s1 with simHCom := res.2 }, sF))
      | .deliverCommit id =>
        let s1 := syncSlotPure C (cap κ) κ sender id sS sF
        let res := s1.simHCom.stepBackdoor ⟨sender, .deliverCommit id⟩
        PMF.pure (.inr (.inr (.inr res.1)),
          ({ s1 with simHCom := res.2 },
            if id < cap κ then (sF.stepBackdoor (.hcom ⟨sender, .deliverCommit id⟩)).2 else sF))
      | .deliverOpen ids =>
        let s1 := syncUserOpenPure C (cap κ) sender ids sS sF
        let res := s1.simHCom.stepBackdoor ⟨sender, .deliverOpen ids⟩
        PMF.pure (.inr (.inr (.inr res.1)),
          ({ s1 with simHCom := res.2 },
            if ids.all (· < cap κ) then (sF.stepBackdoor (.hcom ⟨sender, .deliverOpen ids⟩)).2
            else sF))
      | .abort =>
        let res := sS.simHCom.stepBackdoor ⟨sender, .abort⟩
        PMF.pure (.inr (.inr (.inr res.1)),
          ({ sS with simHCom := res.2 }, (sF.stepBackdoor (.hcom ⟨sender, .abort⟩)).2)) := by
  refine (closeEval_ideal_inr_eq cap κ C _ sS sF).trans ?_
  dsimp only [comAndSimHandle]
  cases bq with
  | queryCommit id | deliverCommit id =>
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncSlot cap κ C (cap κ) sender id sS sF),
      runFrom_simBackdoorStep]
    uc_norm [decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
  | queryOpen ids | deliverOpen ids =>
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncUserOpen cap κ C (cap κ) sender ids sS sF),
      runFrom_simBackdoorStep]
    uc_norm [Bool.false_eq_true, ↓reduceIte]
  | abort =>
    rw [runFrom_simBackdoorStep]
    uc_norm [↓reduceIte]

end Cslib.Crypto.Protocols.UC
