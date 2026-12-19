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
# Committed-AND Hybrid Protocol, Call-Budget Bounds, and Real Handler Semantics

Defines `comAndHybrid cap`, `comAndProtocol cap`, their polynomial call-budget bounds, and
single-step closed-evaluation equations (`closeEval_real_*`) for every real protocol activation.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ComAndHybridState`, `ComAndHybridState.setBit`,
  `ComAndHybridState.setProver`, `ComAndHybridState.setVerifier`, `comAndHybridHandle`,
  `comAndHybrid`, `comAndProtocol`: hybrid state, handler, and composed committed-AND protocol.

## Main results

* `Cslib.Crypto.Protocols.UC.comAndHybrid_handle_corruptParty`, `comAndHybrid_polyBounded`,
  `comAndProtocol_polyBounded`, `closeEval_comAndProtocol_subNet`, `realMachine_init_eval`,
  `closeEval_real_commit`, `closeEval_real_openLin`, `closeEval_real_queryCommit`,
  `closeEval_real_queryOpen`, `closeEval_real_queryAnd`, `closeEval_real_proveAnd_go`,
  `closeEval_real_proveAnd_noop`, `closeEval_real_readProof`, `closeEval_real_sendChallenge`,
  `closeEval_real_deliverChallenge`, `closeEval_real_finishVerify`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.Probability OracleComp

/-! ### Hybrid state and setters -/

/-- Local state of `comAndHybrid cap`. Honest party `0` and party `1` maintain disjoint entries. -/
structure ComAndHybridState : Type where
  /-- Honest committer `p`'s local copy of committed user bits (`id < cap κ`). -/
  proverBits : Fin 2 → ℕ → Option Bool := fun _ _ => none
  /-- Honest prover `p`'s per-target-slot AND-proof state. -/
  proverProof : Fin 2 → ℕ → ProverProofState := fun _ _ => .idle
  /-- Honest verifier `1 - sender`'s per-target-slot verification state for `sender`. -/
  verifierProof : Fin 2 → ℕ → VerifierProofState := fun _ _ => .idle

/-- Update `proverBits i id` to `some b`. -/
@[expose] def ComAndHybridState.setBit (s : ComAndHybridState) (i : Fin 2) (id : ℕ) (b : Bool) :
    ComAndHybridState :=
  { s with
    proverBits := Function.update s.proverBits i (Function.update (s.proverBits i) id (some b)) }

/-- Update `proverProof i idD` to `st`. -/
@[expose] def ComAndHybridState.setProver (s : ComAndHybridState) (i : Fin 2) (idD : ℕ)
    (st : ProverProofState) : ComAndHybridState :=
  { s with
    proverProof := Function.update s.proverProof i (Function.update (s.proverProof i) idD st) }

/-- Update `verifierProof sender idD` to `st`. -/
@[expose] def ComAndHybridState.setVerifier (s : ComAndHybridState) (sender : Fin 2) (idD : ℕ)
    (st : VerifierProofState) : ComAndHybridState :=
  { s with
    verifierProof :=
      Function.update s.verifierProof sender (Function.update (s.verifierProof sender) idD st) }

/-- `ComAndHybridState.setBit` updates only `proverBits`. -/
@[simp, scoped grind =]
theorem ComAndHybridState.proverBits_setBit (s : ComAndHybridState) (i : Fin 2) (id : ℕ)
    (b : Bool) :
    (s.setBit i id b).proverBits =
      Function.update s.proverBits i (Function.update (s.proverBits i) id (some b)) := rfl

/-- `ComAndHybridState.setBit` preserves `proverProof`. -/
@[simp, scoped grind =]
theorem ComAndHybridState.proverProof_setBit (s : ComAndHybridState) (i : Fin 2) (id : ℕ)
    (b : Bool) : (s.setBit i id b).proverProof = s.proverProof := rfl

/-- `ComAndHybridState.setBit` preserves `verifierProof`. -/
@[simp, scoped grind =]
theorem ComAndHybridState.verifierProof_setBit (s : ComAndHybridState) (i : Fin 2) (id : ℕ)
    (b : Bool) : (s.setBit i id b).verifierProof = s.verifierProof := rfl

/-- `ComAndHybridState.setProver` preserves `proverBits`. -/
@[simp, scoped grind =]
theorem ComAndHybridState.proverBits_setProver (s : ComAndHybridState) (i : Fin 2) (idD : ℕ)
    (st : ProverProofState) : (s.setProver i idD st).proverBits = s.proverBits := rfl

/-- `ComAndHybridState.setProver` updates `proverProof`. -/
@[simp, scoped grind =]
theorem ComAndHybridState.proverProof_setProver (s : ComAndHybridState) (i : Fin 2) (idD : ℕ)
    (st : ProverProofState) :
    (s.setProver i idD st).proverProof =
      Function.update s.proverProof i (Function.update (s.proverProof i) idD st) := rfl

/-- `ComAndHybridState.setProver` preserves `verifierProof`. -/
@[simp, scoped grind =]
theorem ComAndHybridState.verifierProof_setProver (s : ComAndHybridState) (i : Fin 2) (idD : ℕ)
    (st : ProverProofState) : (s.setProver i idD st).verifierProof = s.verifierProof := rfl

/-- `ComAndHybridState.setVerifier` preserves `proverBits`. -/
@[simp, scoped grind =]
theorem ComAndHybridState.proverBits_setVerifier (s : ComAndHybridState) (sender : Fin 2)
    (idD : ℕ) (st : VerifierProofState) : (s.setVerifier sender idD st).proverBits = s.proverBits :=
  rfl

/-- `ComAndHybridState.setVerifier` preserves `proverProof`. -/
@[simp, scoped grind =]
theorem ComAndHybridState.proverProof_setVerifier (s : ComAndHybridState) (sender : Fin 2)
    (idD : ℕ) (st : VerifierProofState) :
    (s.setVerifier sender idD st).proverProof = s.proverProof := rfl

/-- `ComAndHybridState.setVerifier` updates `verifierProof`. -/
@[simp, scoped grind =]
theorem ComAndHybridState.verifierProof_setVerifier (s : ComAndHybridState) (sender : Fin 2)
    (idD : ℕ) (st : VerifierProofState) :
    (s.setVerifier sender idD st).verifierProof =
      Function.update s.verifierProof sender (Function.update (s.verifierProof sender) idD st) :=
  rfl

/-! ### Auxiliary subroutine loops and hybrid protocol `comAndHybrid` -/

private abbrev HCom2PartySpec := partySpec 2 HComInput HComOutput

private def pollHCom (i : Fin 2) (q : HComInput) (s : ComAndHybridState) :
    ProbOracleComp HCom2PartySpec (Option HComAndOutput × ComAndHybridState) := do
  let out ← ProbOracleComp.query (spec := HCom2PartySpec) (i, q)
  return (out.map HComOutput.toAnd, s)

private def senderPairLoop (p : Fin 2) (q₁ q₂ : ℕ → HComInput) :
    ℕ → ProbOracleComp HCom2PartySpec Unit
  | 0 => pure ()
  | k + 1 => do
    senderPairLoop p q₁ q₂ k
    let _ ← ProbOracleComp.query (spec := HCom2PartySpec) (p, q₁ k)
    let _ ← ProbOracleComp.query (spec := HCom2PartySpec) (p, q₂ k)
    return ()

private def checkAuxComLoop (v : Fin 2) (c κ idD : ℕ) :
    ℕ → ProbOracleComp HCom2PartySpec Bool
  | 0 => pure true
  | k + 1 => do
    let ok ← checkAuxComLoop v c κ idD k
    if !ok then return false
    else do
      let o1 ← ProbOracleComp.query (spec := HCom2PartySpec)
        (v, .queryCommit (andRSlot c κ idD k))
      let o2 ← ProbOracleComp.query (spec := HCom2PartySpec)
        (v, .queryCommit (andUSlot c κ idD k))
      return (o1 == some (.committed (andRSlot c κ idD k)) &&
        o2 == some (.committed (andUSlot c κ idD k)))

private def verifyAuxLoop (v : Fin 2) (c κ idD idA idB : ℕ) (es : List Bool) :
    ℕ → ProbOracleComp HCom2PartySpec VerifyStatus
  | 0 => pure .accepted
  | k + 1 => do
    let st ← verifyAuxLoop v c κ idD idA idB es k
    if st == .rejected then return .rejected
    else do
      let e := es.getD k false
      match ← ProbOracleComp.query (spec := HCom2PartySpec)
          (v, .queryOpen (andLin1 c κ idD idA k e)) with
      | some (.openedLin _ t) =>
        let o2 ← ProbOracleComp.query (spec := HCom2PartySpec)
          (v, .queryOpen (andLin2 c κ idD idB k e t))
        return match o2 with
          | some (.openedLin _ false) => st
          | some (.openedLin _ true) => .rejected
          | _ => .waiting
      | _ => return .waiting

/-- Single-activation transition handler of `comAndHybrid cap`. On `sendChallenge`, `authOk`
models an authenticated proof-announcement channel from honest provers, whereas `deliverChallenge`
models an unauthenticated challenge channel. -/
def comAndHybridHandle (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComAndInput) ⊕ ComAndNetQ) :
    StateT ComAndHybridState (ProbOracleComp (partySpec 2 HComInput HComOutput))
      (protocolSpec 2 HComAndInput HComAndOutput ComAndNetQ ComAndNetR q) :=
  fun s =>
  let c := cap κ
  let sentinel := extCap cap κ
  let qHCom := ProbOracleComp.query (spec := HCom2PartySpec)
  match q with
  | .inl (i, x) =>
    if i ∈ C then pure (none, s)
    else match x with
      | .commit id b =>
        if id < c && (s.proverBits i id).isNone then do
          let _ ← qHCom (i, .commit id b)
          return (none, s.setBit i id b)
        else pure (none, s)
      | .openLin ids =>
        if ids.all (· < c) then do
          let _ ← qHCom (i, .openLin ids)
          return (none, s)
        else pure (none, s)
      | .queryCommit id => pollHCom i (.queryCommit (if id < c then id else sentinel)) s
      | .queryOpen ids =>
        pollHCom i (if ids.all (· < c) then .queryOpen ids else .queryCommit sentinel) s
      | .proveAnd idA idB idD =>
        if s.proverProof i idD = .idle then
          match s.proverBits i idA, s.proverBits i idB, s.proverBits i idD with
          | some a, some b, some d =>
            if d = (a && b) then do
              let rBits ← ProbOracleComp.sample (sampleBits κ)
              senderPairLoop i
                (fun k => .commit (andRSlot c κ idD k) (rBits.getD k false))
                (fun k => .commit (andUSlot c κ idD k) (rBits.getD k false && b)) κ
              return (none, s.setProver i idD (.committed idA idB rBits))
            else pure (none, s)
          | _, _, _ => pure (none, s)
        else pure (none, s)
      | .queryAnd idA idB idD =>
        let sender := 1 - i
        match s.verifierProof sender idD with
        | .verified idA' idB' =>
          if idA' = idA && idB' = idB then pure (some (.andVerified sender idA idB idD), s)
          else pollHCom i (.queryCommit sentinel) s
        | .aborted => pure (some .aborted, s)
        | .idle | .challenged _ _ _ => pollHCom i (.queryCommit sentinel) s
  | .inr (.readProof sender idD) =>
    if sender ∈ C then pure (.proofAnn none, s)
    else pure (.proofAnn (s.proverProof sender idD).ann?, s)
  | .inr (.sendChallenge sender idA idB idD) =>
    let v := 1 - sender
    if v ∈ C then pure (.challenge none, s)
    else match s.verifierProof sender idD with
      | .challenged idA' idB' es =>
        if idA' = idA && idB' = idB then pure (.challenge (some es), s)
        else pure (.challenge none, s)
      | .idle =>
        let authOk := if sender ∈ C then true
          else (s.proverProof sender idD).ann? == some (idA, idB)
        if idA < c && idB < c && idD < c && authOk then do
          let ab ← qHCom (v, .queryCommit sentinel)
          if ab == some .aborted then return (.challenge none, s)
          else do
            let oA ← qHCom (v, .queryCommit idA)
            let oB ← qHCom (v, .queryCommit idB)
            let oD ← qHCom (v, .queryCommit idD)
            let auxOk ← checkAuxComLoop v c κ idD κ
            if oA == some (.committed idA) && oB == some (.committed idB) &&
                oD == some (.committed idD) && auxOk then do
              let es ← ProbOracleComp.sample (sampleBits κ)
              return (.challenge (some es), s.setVerifier sender idD (.challenged idA idB es))
            else return (.challenge none, s)
        else pure (.challenge none, s)
      | .verified _ _ | .aborted => pure (.challenge none, s)
  | .inr (.deliverChallenge sender idD es) =>
    if sender ∈ C then pure (.ack, s)
    else match s.proverProof sender idD with
      | .committed idA idB rBits =>
        if es.length = κ then do
          let a := (s.proverBits sender idA).getD false
          senderPairLoop sender
            (fun k => .openLin (andLin1 c κ idD idA k (es.getD k false)))
            (fun k => .openLin (andLin2 c κ idD idB k (es.getD k false)
              (rBits.getD k false ^^ (es.getD k false && a)))) κ
          return (.ack, s.setProver sender idD (.responded idA idB))
        else pure (.ack, s)
      | .idle | .responded _ _ => pure (.ack, s)
  | .inr (.finishVerify sender idD) =>
    let v := 1 - sender
    if v ∈ C then pure (.ack, s)
    else match s.verifierProof sender idD with
      | .challenged idA idB es => do
        let ab ← qHCom (v, .queryCommit sentinel)
        if ab == some .aborted then return (.ack, s)
        else match ← verifyAuxLoop v c κ idD idA idB es κ with
          | .accepted => return (.ack, s.setVerifier sender idD (.verified idA idB))
          | .rejected => return (.ack, s.setVerifier sender idD .aborted)
          | .waiting => return (.ack, s)
      | .idle | .verified _ _ | .aborted => pure (.ack, s)

/-- The 5-line parallel-repeated unconditional ZK committed-AND protocol in the
`fHCom2 (extCap cap)` hybrid model. The `authOk` check in `sendChallenge` models an authenticated
proof-announcement channel from honest provers, whereas `deliverChallenge` is unauthenticated. -/
@[expose] def comAndHybrid (cap : ℕ → ℕ) :
    HybridProtocol 2 HComAndInput HComAndOutput ComAndNetQ ComAndNetR HComInput HComOutput :=
  fun κ C =>
  { State := ComAndHybridState
    init := pure {}
    handle := comAndHybridHandle cap κ C }

/-- On a corrupted party's input port, `comAndHybrid` returns `none` without changing state. -/
theorem comAndHybrid_handle_corruptParty (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (x : HComAndInput) (s : ComAndHybridState) :
    ((comAndHybrid cap κ C).handle (.inl (i, x))).run s = pure (none, s) := by
  simp [comAndHybrid, comAndHybridHandle, StateT.run, hi]

/-- Composed committed-AND protocol `compose (comAndHybrid cap) (fHCom2 (extCap cap)).toProtocol`.
-/
@[expose] def comAndProtocol (cap : ℕ → ℕ) :
    Protocol 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR :=
  compose (comAndHybrid cap) (fHCom2 (extCap cap)).toProtocol

/-! ### Call-budget bounds for `comAndHybrid` and `comAndProtocol` -/

private theorem qb_ite_pure {α : Type} {c : Prop} [Decidable c] {n : ℕ}
    {p : ProbOracleComp HCom2PartySpec α} {a : α} (hp : IsQueryBounded p n) :
    IsQueryBounded (if c then p else Pure.pure a) n := by
  split_ifs <;> first | exact hp | exact .pure _ _

private theorem qb_pure_ite {α : Type} {c : Prop} [Decidable c] {n : ℕ} {a : α}
    {q : ProbOracleComp HCom2PartySpec α} (hq : IsQueryBounded q n) :
    IsQueryBounded (if c then Pure.pure a else q) n := by
  split_ifs <;> first | exact .pure _ _ | exact hq

private theorem pollHCom_qb (i : Fin 2) (q : HComInput) (s : ComAndHybridState) :
    IsQueryBounded (pollHCom i q s) 1 := (IsCostBounded.query _).bind_pure

private theorem senderPairLoop_qb (p : Fin 2) (q₁ q₂ : ℕ → HComInput) :
    ∀ k, IsQueryBounded (senderPairLoop p q₁ q₂ k) (2 * k)
  | 0 => .pure _ _
  | k + 1 =>
    ((senderPairLoop_qb p q₁ q₂ k).bind fun _ =>
      (IsCostBounded.query _).bind fun _ => (IsCostBounded.query _).bind_pure).mono (by omega)

private theorem checkAuxComLoop_qb (v : Fin 2) (c κ idD : ℕ) :
    ∀ k, IsQueryBounded (checkAuxComLoop v c κ idD k) (2 * k)
  | 0 => .pure _ _
  | k + 1 =>
    ((checkAuxComLoop_qb v c κ idD k).bind (m := 2) fun _ =>
      qb_pure_ite ((IsCostBounded.query _).bind fun _ =>
        (IsCostBounded.query _).bind_pure)).mono (by omega)

private theorem verifyAuxLoop_qb (v : Fin 2) (c κ idD idA idB : ℕ) (es : List Bool) :
    ∀ k, IsQueryBounded (verifyAuxLoop v c κ idD idA idB es k) (2 * k)
  | 0 => .pure _ _
  | k + 1 => by
    dsimp only [verifyAuxLoop]
    refine ((verifyAuxLoop_qb v c κ idD idA idB es k).bind (m := 2) fun _ =>
      qb_pure_ite <| (IsCostBounded.query _).bind (m := 1) fun o1 => ?_).mono (by omega)
    rcases o1 with _ | (_ | ⟨_, _⟩ | _) <;>
      first | exact .pure _ _ | exact (IsCostBounded.query _).bind_pure

/-- Every activation of `comAndHybrid cap` makes at most `3 * κ + 4` calls. -/
theorem comAndHybrid_polyBounded (cap : ℕ → ℕ) :
    (comAndHybrid cap).PolyBounded (3 * Polynomial.X + 4) := fun κ C => by
  have hev : (3 * Polynomial.X + 4 : Polynomial ℕ).eval κ = 3 * κ + 4 := by
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  rw [hev]
  refine ⟨.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | nq <;> dsimp only [comAndHybrid, comAndHybridHandle, StateT.run]
  · refine qb_pure_ite ?_
    cases x with
    | commit _ _ | openLin _ =>
      exact qb_ite_pure ((IsCostBounded.query _).bind_pure.mono (by omega))
    | queryCommit _ | queryOpen _ => exact (pollHCom_qb ..).mono (by omega)
    | proveAnd _ _ _ =>
      refine qb_ite_pure ?_
      cases s.proverBits i _ <;> try exact .pure _ _
      cases s.proverBits i _ <;> try exact .pure _ _
      cases s.proverBits i _ <;> try exact .pure _ _
      exact qb_ite_pure (((Machine.isQueryBounded_sample (sampleBits_isQueryBounded κ)).bind
        fun _ => (senderPairLoop_qb ..).bind_pure).mono (by omega))
    | queryAnd _ _ _ =>
      dsimp only
      cases s.verifierProof (1 - i) _ with
      | verified _ _ => exact qb_pure_ite ((pollHCom_qb ..).mono (by omega))
      | aborted => exact .pure _ _
      | idle | challenged _ _ _ => exact (pollHCom_qb ..).mono (by omega)
  · cases nq with
    | readProof _ _ => exact qb_pure_ite (.pure _ _)
    | sendChallenge sender _ _ idD =>
      refine qb_pure_ite ?_
      cases s.verifierProof sender idD with
      | challenged _ _ _ => exact qb_pure_ite (.pure _ _)
      | verified _ _ | aborted => exact .pure _ _
      | idle =>
        refine qb_ite_pure <| ((IsCostBounded.query _).bind (m := 3 * κ + 3) fun _ =>
          qb_pure_ite <| ((IsCostBounded.query _).bind fun _ =>
            (IsCostBounded.query _).bind fun _ =>
              (IsCostBounded.query _).bind fun _ =>
                (checkAuxComLoop_qb (1 - sender) (cap κ) κ idD κ).bind (m := κ) fun _ =>
                  qb_ite_pure (Machine.isQueryBounded_sample
                    (sampleBits_isQueryBounded κ)).bind_pure).mono (by omega)).mono (by omega)
    | deliverChallenge sender idD _ =>
      refine qb_pure_ite ?_
      cases s.proverProof sender idD with
      | committed _ _ _ => exact qb_ite_pure ((senderPairLoop_qb ..).bind_pure.mono (by omega))
      | idle | responded _ _ => exact .pure _ _
    | finishVerify sender idD =>
      refine qb_pure_ite ?_
      cases s.verifierProof sender idD with
      | challenged idA idB es =>
        exact ((IsCostBounded.query _).bind (m := 2 * κ) fun _ =>
          qb_pure_ite <| (verifyAuxLoop_qb (1 - sender) (cap κ) κ idD idA idB es κ).bind_zero_right
            fun st => by cases st <;> exact .pure _ _).mono (by omega)
      | idle | verified _ _ | aborted => exact .pure _ _

/-- `comAndProtocol cap` has polynomial call budget `3 * X + 5`. -/
theorem comAndProtocol_polyBounded (cap : ℕ → ℕ) :
    (comAndProtocol cap).PolyBounded (3 * Polynomial.X + 5) :=
  (compose_polyBounded (comAndHybrid_polyBounded cap) (fHCom2_polyBounded (extCap cap))).mono
    fun κ => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_zero, Polynomial.eval_ofNat]
      omega

/-! ### Auxiliary loop evaluation against `fHCom2` -/

private theorem runFrom_fHCom2_query_bind {α : Type} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (x : HComInput)
    (k : Option HComOutput → ProbOracleComp HCom2PartySpec α) (s : HCom2State) :
    (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom
        (liftParty (ProbOracleComp.query (spec := HCom2PartySpec) (i, x) >>= k)) s =
      (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom
        (liftParty (k (s.stepInput i x).1)) (s.stepInput i x).2 := by
  refine runFrom_liftParty_bind_of_pure _ k ?_
  rw [liftParty_query]
  exact runFrom_corruptRouter_toProtocol_queryParty_pure (fHCom2 (extCap cap)) κ C hi x s _ rfl

private theorem runFrom_fHCom2_pure {α : Type} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (a : α) (s : HCom2State) :
    (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom (liftParty (pure a)) s =
      pure (a, s) := by
  rw [liftParty_pure]
  rfl

private theorem runFrom_pollHCom (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (q : HComInput) (sρ : ComAndHybridState) (sσ : HCom2State) :
    (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom
        (liftParty (pollHCom i q sρ)) sσ =
      pure (((sσ.stepInput i q).1.map HComOutput.toAnd, sρ), (sσ.stepInput i q).2) := by
  dsimp only [pollHCom]
  rw [runFrom_fHCom2_query_bind cap κ C hi, runFrom_fHCom2_pure]

private theorem runFrom_senderPairLoop (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {p : Fin 2} (hp : p ∉ C) (q₁ q₂ : ℕ → HComInput) (f : HComState → ℕ → HComState)
    (h0 : ∀ b, f b 0 = b)
    (hq₁ : ∀ k (s : HCom2State), (s.stepInput p (q₁ k)).2 =
      { bank := Function.update s.bank p ((s.bank p).stepSender (q₁ k)).2 })
    (hq₂ : ∀ k (s : HCom2State), (s.stepInput p (q₂ k)).2 =
      { bank := Function.update s.bank p ((s.bank p).stepSender (q₂ k)).2 })
    (hstep : ∀ b k, f b (k + 1) = (((f b k).stepSender (q₁ k)).2.stepSender (q₂ k)).2)
    (s : HCom2State) :
    ∀ k, (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom
        (liftParty (senderPairLoop p q₁ q₂ k)) s =
      pure ((), { bank := Function.update s.bank p (f (s.bank p) k) })
  | 0 => by
    simp only [senderPairLoop, h0, Function.update_eq_self]
    rfl
  | k + 1 => by
    dsimp only [senderPairLoop]
    rw [runFrom_liftParty_bind_of_pure _ _
        (runFrom_senderPairLoop cap κ C hp q₁ q₂ f h0 hq₁ hq₂ hstep s k),
      runFrom_fHCom2_query_bind cap κ C hp, runFrom_fHCom2_query_bind cap κ C hp]
    simp only [hq₁, hq₂, Function.update_self, Function.update_idem, hstep]
    rfl

private theorem runFrom_checkAuxComLoop (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {v : Fin 2} (hv : v ∉ C) (c idD : ℕ) (s : HCom2State)
    (hab : (s.bank (1 - v)).aborted = false) :
    ∀ k, (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom
        (liftParty (checkAuxComLoop v c κ idD k)) s =
      pure (evalCheckAuxCom (s.bank (1 - v)) c κ idD k, s)
  | 0 => rfl
  | k + 1 => by
    dsimp only [checkAuxComLoop, evalCheckAuxCom]
    rw [runFrom_liftParty_bind_of_pure _ _ (runFrom_checkAuxComLoop cap κ C hv c idD s hab k)]
    cases evalCheckAuxCom (s.bank (1 - v)) c κ idD k with
    | false =>
      simp only [Bool.not_false, Bool.false_and, ↓reduceIte]
      rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
        runFrom_fHCom2_query_bind cap κ C hv, HCom2State.stepInput, HComState.stepReceiver,
        runFrom_fHCom2_pure]
      cases (s.bank (1 - v)).comDelivered (andRSlot c κ idD k) <;>
        cases (s.bank (1 - v)).comDelivered (andUSlot c κ idD k) <;>
        simp [hab] <;> rfl

private theorem runFrom_verifyAuxLoop (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {v : Fin 2} (hv : v ∉ C) (c idD idA idB : ℕ) (es : List Bool) (s : HCom2State)
    (hab : (s.bank (1 - v)).aborted = false) :
    ∀ k, (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom
        (liftParty (verifyAuxLoop v c κ idD idA idB es k)) s =
      pure (evalVerifyAux (s.bank (1 - v)) c κ idD idA idB es k, s)
  | 0 => rfl
  | k + 1 => by
    dsimp only [verifyAuxLoop, evalVerifyAux]
    rw [runFrom_liftParty_bind_of_pure _ _
      (runFrom_verifyAuxLoop cap κ C hv c idD idA idB es s hab k)]
    cases evalVerifyAux (s.bank (1 - v)) c κ idD idA idB es k with
    | rejected =>
      simp only [beq_self_eq_true, ↓reduceIte]
      rfl
    | waiting | accepted =>
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, runFrom_fHCom2_query_bind cap κ C hv,
        HCom2State.stepInput, HComState.stepReceiver]
      cases (s.bank (1 - v)).openDelivered (andLin1 c κ idD idA k (es.getD k false)) <;>
        simp only [Bool.false_eq_true, hab, ↓reduceIte]
      · rfl
      · rcases (s.bank (1 - v)).opened (andLin1 c κ idD idA k (es.getD k false)) with _ | t
        · rfl
        · simp only [Option.map, runFrom_fHCom2_query_bind cap κ C hv,
            HCom2State.stepInput, HComState.stepReceiver, runFrom_fHCom2_pure]
          cases (s.bank (1 - v)).openDelivered (andLin2 c κ idD idB k (es.getD k false) t) <;>
            simp only [Bool.false_eq_true, hab, ↓reduceIte]
          · rfl
          · rcases (s.bank (1 - v)).opened (andLin2 c κ idD idB k (es.getD k false) t) with
              _ | (_ | _) <;> rfl

/-! ### Single-step real protocol handler equations -/

theorem closeEval_comAndProtocol_subNet (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComInput HCom2Backdoor) (st : ComAndHybridState × HCom2State) :
    Machine.closeEval
        (((corruptRouter C (comAndProtocol cap κ C)).handle (.inr (.inr (.inr subQ)))).run st) =
      let res := routedPure C HCom2State.stepInput HCom2State.stepBackdoor subQ st.2
      PMF.pure (.inr (.inr res.1), (st.1, res.2)) :=
  closeEval_corruptRouter_compose_subNet_routedPure (comAndHybrid cap) (fHCom2 (extCap cap)) κ C
    HCom2State.stepInput HCom2State.stepBackdoor (fun _ _ _ => rfl) (fun _ _ => rfl) subQ
    st.1 st.2

private theorem closeEval_real_party_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : HComAndInput)
    (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, x))).run (sρ, sσ)) =
    (Machine.closeEval
      ((corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom
        (liftParty (comAndHybridHandle cap κ C (.inl (i, x)) sρ)) sσ)).map
      fun y => (y.1.1, (y.1.2, y.2)) :=
  (closeEval_corruptHybrid_inl C hi x).trans
    (congrArg (PMF.map _)
      (closeEval_runFrom_liftParty (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)) _
        sσ).symm)

private theorem closeEval_real_hybridNet_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (nq : ComAndNetQ) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inr (.inr (.inl nq)))).run (sρ, sσ)) =
    (Machine.closeEval
      ((corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)).runFrom
        (liftParty (comAndHybridHandle cap κ C (.inr nq) sρ)) sσ)).map
      fun y => (.inr (.inl y.1.1), (y.1.2, y.2)) :=
  closeEval_corruptRouter_compose_hybridNet (comAndHybrid cap)
    (fHCom2 (extCap cap)).toProtocol κ C nq sρ sσ

theorem realMachine_init_eval (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (comAndProtocol cap κ C)).init.eval =
      PMF.pure (({} : ComAndHybridState), HCom2State.init (extCap cap κ)) := by
  simp only [corruptRouter, comAndProtocol, compose, Machine.comp, comAndHybrid, fHCom2,
    IdealFunctionality.toProtocol, hybridWrap, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind]

theorem closeEval_real_commit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (id : ℕ) (b : Bool) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, .commit id b))).run (sρ, sσ)) =
      if id < cap κ && (sρ.proverBits i id).isNone then
        PMF.pure (none, (sρ.setBit i id b, (sσ.stepInput i (.commit id b)).2))
      else PMF.pure (none, (sρ, sσ)) := by
  refine (closeEval_real_party_eq hi _ sρ sσ).trans ?_
  dsimp only [comAndHybridHandle]
  simp only [hi, ↓reduceIte]
  split_ifs <;> uc_norm [runFrom_fHCom2_query_bind cap κ C hi, runFrom_fHCom2_pure]

theorem closeEval_real_openLin {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (ids : List ℕ) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, .openLin ids))).run (sρ, sσ)) =
      if ids.all (· < cap κ) then
        PMF.pure (none, (sρ, (sσ.stepInput i (.openLin ids)).2))
      else PMF.pure (none, (sρ, sσ)) := by
  refine (closeEval_real_party_eq hi _ sρ sσ).trans ?_
  dsimp only [comAndHybridHandle]
  simp only [hi, ↓reduceIte]
  split_ifs <;> uc_norm [runFrom_fHCom2_query_bind cap κ C hi, runFrom_fHCom2_pure]

theorem closeEval_real_queryCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (id : ℕ) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, .queryCommit id))).run
        (sρ, sσ)) =
      let q := HComInput.queryCommit (if id < cap κ then id else extCap cap κ)
      PMF.pure ((sσ.stepInput i q).1.map HComOutput.toAnd, (sρ, (sσ.stepInput i q).2)) := by
  refine (closeEval_real_party_eq hi _ sρ sσ).trans ?_
  dsimp only [comAndHybridHandle]
  uc_norm [hi, ↓reduceIte, runFrom_pollHCom cap κ C hi]

theorem closeEval_real_queryOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (ids : List ℕ) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, .queryOpen ids))).run
        (sρ, sσ)) =
      let q := if ids.all (· < cap κ) then HComInput.queryOpen ids
        else .queryCommit (extCap cap κ)
      PMF.pure ((sσ.stepInput i q).1.map HComOutput.toAnd, (sρ, (sσ.stepInput i q).2)) := by
  refine (closeEval_real_party_eq hi _ sρ sσ).trans ?_
  dsimp only [comAndHybridHandle]
  uc_norm [hi, ↓reduceIte, runFrom_pollHCom cap κ C hi]

theorem closeEval_real_queryAnd {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (idA idB idD : ℕ) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, .queryAnd idA idB idD))).run
        (sρ, sσ)) =
      let sentinelOut := (sσ.stepInput i (.queryCommit (extCap cap κ))).1.map HComOutput.toAnd
      match sρ.verifierProof (1 - i) idD with
      | .verified idA' idB' =>
        if idA' = idA && idB' = idB then
          PMF.pure (some (.andVerified (1 - i) idA idB idD), (sρ, sσ))
        else PMF.pure (sentinelOut, (sρ, sσ))
      | .aborted => PMF.pure (some .aborted, (sρ, sσ))
      | .idle | .challenged _ _ _ => PMF.pure (sentinelOut, (sρ, sσ)) := by
  refine (closeEval_real_party_eq hi _ sρ sσ).trans ?_
  dsimp only [comAndHybridHandle]
  simp only [hi, ↓reduceIte]
  cases sρ.verifierProof (1 - i) idD with
  | verified _ _ =>
    dsimp only
    split_ifs <;> uc_norm [runFrom_pollHCom cap κ C hi, runFrom_fHCom2_pure]
  | aborted | idle | challenged _ _ _ =>
    uc_norm [runFrom_pollHCom cap κ C hi, runFrom_fHCom2_pure]

theorem closeEval_real_proveAnd_go {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) {idA idB idD : ℕ} {a b : Bool}
    {sρ : ComAndHybridState} {sσ : HCom2State}
    (hidle : sρ.proverProof i idD = .idle)
    (ha : sρ.proverBits i idA = some a) (hb : sρ.proverBits i idB = some b)
    (hd : sρ.proverBits i idD = some (a && b)) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, .proveAnd idA idB idD))).run
        (sρ, sσ)) =
      (PMF.uniformOfFintype (Fin κ → Bool)).map fun rVec =>
        (none,
          (sρ.setProver i idD (.committed idA idB (List.ofFn rVec)),
           { bank := Function.update sσ.bank i
               (applyCommitAux (sσ.bank i) (cap κ) κ idD b (List.ofFn rVec) κ) })) := by
  refine (closeEval_real_party_eq hi _ sρ sσ).trans ?_
  dsimp only [comAndHybridHandle]
  simp only [hi, hidle, ha, hb, hd, ↓reduceIte]
  refine (congrArg (PMF.map _) (closeEval_runFrom_liftParty_sample_bind
    (corruptRouter C ((fHCom2 (extCap cap)).toProtocol κ C)) _ _ sσ)).trans ?_
  rw [eval_sampleBits, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (_root_.funext fun rVec => ?_)
  dsimp only [Function.comp_apply]
  rw [runFrom_liftParty_bind_of_pure _ _
    (runFrom_senderPairLoop cap κ C hi _ _ (fun bk => applyCommitAux bk (cap κ) κ idD b
      (List.ofFn rVec)) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) sσ κ)]
  uc_norm [runFrom_fHCom2_pure]

theorem closeEval_real_proveAnd_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) {idA idB idD : ℕ}
    {sρ : ComAndHybridState} {sσ : HCom2State}
    (hno : ¬ (sρ.proverProof i idD = .idle ∧ bitsAndHolds (sρ.proverBits i) idA idB idD = true)) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, .proveAnd idA idB idD))).run
        (sρ, sσ)) =
      PMF.pure (none, (sρ, sσ)) := by
  refine (closeEval_real_party_eq hi _ sρ sσ).trans ?_
  dsimp only [comAndHybridHandle]
  simp only [hi, ↓reduceIte]
  by_cases hidle : sρ.proverProof i idD = .idle
  · simp only [hidle, ↓reduceIte]
    have hnh : bitsAndHolds (sρ.proverBits i) idA idB idD = false :=
      Bool.eq_false_iff.mpr fun hh => hno ⟨hidle, hh⟩
    rcases ha : sρ.proverBits i idA with _ | a <;>
      rcases hb : sρ.proverBits i idB with _ | b <;>
      rcases hd : sρ.proverBits i idD with _ | d <;>
      uc_norm [runFrom_fHCom2_pure]
    simp only [bitsAndHolds, ha, hb, hd, decide_eq_false_iff_not] at hnh
    uc_norm [hnh, ↓reduceIte, runFrom_fHCom2_pure]
  · uc_norm [hidle, ↓reduceIte, runFrom_fHCom2_pure]

theorem closeEval_real_readProof {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (sender : Fin 2) (idD : ℕ) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle
        (.inr (.inr (.inl (.readProof sender idD))))).run (sρ, sσ)) =
      PMF.pure (.inr (.inl (.proofAnn
        (if sender ∈ C then none else (sρ.proverProof sender idD).ann?))), (sρ, sσ)) := by
  refine (closeEval_real_hybridNet_eq _ sρ sσ).trans ?_
  dsimp only [comAndHybridHandle]
  by_cases hm : sender ∈ C <;> uc_norm [hm, ↓reduceIte, runFrom_fHCom2_pure]

theorem closeEval_real_sendChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (sender : Fin 2) (idA idB idD : ℕ) (sρ : ComAndHybridState) (sσ : HCom2State)
    (hsent : (HComState.stepReceiver (.queryCommit (extCap cap κ)) (sσ.bank sender)).1 =
      if (sσ.bank sender).aborted then some .aborted else none) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle
        (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))).run (sρ, sσ)) =
      if (1 - sender) ∈ C then PMF.pure (.inr (.inl (.challenge none)), (sρ, sσ))
      else match sρ.verifierProof sender idD with
        | .challenged idA' idB' es =>
          if idA' = idA && idB' = idB then PMF.pure (.inr (.inl (.challenge (some es))), (sρ, sσ))
          else PMF.pure (.inr (.inl (.challenge none)), (sρ, sσ))
        | .verified _ _ | .aborted => PMF.pure (.inr (.inl (.challenge none)), (sρ, sσ))
        | .idle =>
          let authOk := if sender ∈ C then true
            else (sρ.proverProof sender idD).ann? == some (idA, idB)
          let b := sσ.bank sender
          if idA < cap κ && idB < cap κ && idD < cap κ && authOk && !b.aborted &&
              b.comDelivered idA && b.comDelivered idB && b.comDelivered idD &&
              evalCheckAuxCom b (cap κ) κ idD κ then
            (sampleBits κ).eval.map fun es =>
              (.inr (.inl (.challenge (some es))),
                (sρ.setVerifier sender idD (.challenged idA idB es), sσ))
          else PMF.pure (.inr (.inl (.challenge none)), (sρ, sσ)) := by
  refine (closeEval_real_hybridNet_eq _ sρ sσ).trans ?_
  dsimp only [comAndHybridHandle]
  by_cases hv : (1 - sender) ∈ C
  · uc_norm [hv, ↓reduceIte, runFrom_fHCom2_pure]
  · simp only [hv, ↓reduceIte]
    cases sρ.verifierProof sender idD with
    | verified _ _ | aborted => uc_norm [runFrom_fHCom2_pure]
    | challenged _ _ _ =>
      dsimp only
      split_ifs <;> uc_norm [runFrom_fHCom2_pure]
    | idle =>
      dsimp only
      have hsub : 1 - (1 - sender) = sender := sub_sub_cancel (1 : Fin 2) sender
      let authOk := if sender ∈ C then true
        else (sρ.proverProof sender idD).ann? == some (idA, idB)
      cases (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) && authOk) with
      | false => uc_norm [Bool.false_and, Bool.false_eq_true, ↓reduceIte, runFrom_fHCom2_pure]
      | true =>
        simp only [Bool.true_and, ↓reduceIte, runFrom_fHCom2_query_bind cap κ C hv,
          HCom2State.stepInput, hsub, hsent]
        cases hab : (sσ.bank sender).aborted with
        | true =>
          uc_norm [↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_and,
            Bool.false_eq_true, runFrom_fHCom2_pure]
        | false =>
          have hite : ∀ b : Bool, ∀ id : ℕ,
              ((if b = true then some (HComOutput.committed id) else none) ==
                some (HComOutput.committed id)) = b := fun b id => by cases b <;> simp
          simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq,
            runFrom_fHCom2_query_bind cap κ C hv, HCom2State.stepInput]
          rw [runFrom_liftParty_bind_of_pure _ _
            (runFrom_checkAuxComLoop cap κ C hv (cap κ) idD sσ (by rwa [hsub]) κ)]
          dsimp only [HComState.stepReceiver]
          simp only [hsub, hab, Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte, hite]
          split_ifs <;> uc_norm [runFrom_fHCom2_pure]

theorem closeEval_real_deliverChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (sender : Fin 2) (idD : ℕ) (es : List Bool) (sρ : ComAndHybridState) (sσ : HCom2State) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle
        (.inr (.inr (.inl (.deliverChallenge sender idD es))))).run (sρ, sσ)) =
      if sender ∈ C then PMF.pure (.inr (.inl .ack), (sρ, sσ))
      else match sρ.proverProof sender idD with
        | .committed idA idB rBits =>
          if es.length = κ then
            let a := (sρ.proverBits sender idA).getD false
            PMF.pure (.inr (.inl .ack),
              (sρ.setProver sender idD (.responded idA idB),
               { bank := Function.update sσ.bank sender
                   (applyOpenAux (sσ.bank sender) (cap κ) κ idD idA idB a rBits es κ) }))
          else PMF.pure (.inr (.inl .ack), (sρ, sσ))
        | .idle | .responded _ _ => PMF.pure (.inr (.inl .ack), (sρ, sσ)) := by
  refine (closeEval_real_hybridNet_eq _ sρ sσ).trans ?_
  dsimp only [comAndHybridHandle]
  by_cases hm : sender ∈ C
  · uc_norm [hm, ↓reduceIte, runFrom_fHCom2_pure]
  · simp only [hm, ↓reduceIte]
    cases sρ.proverProof sender idD with
    | idle | responded _ _ => uc_norm [runFrom_fHCom2_pure]
    | committed idA idB rBits =>
      dsimp only
      split_ifs
      · rw [runFrom_liftParty_bind_of_pure _ _
          (runFrom_senderPairLoop cap κ C hm _ _
            (fun bk => applyOpenAux bk (cap κ) κ idD idA idB _ rBits es)
            (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) sσ κ)]
        uc_norm [runFrom_fHCom2_pure]
      · uc_norm [runFrom_fHCom2_pure]

theorem closeEval_real_finishVerify {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (sender : Fin 2) (idD : ℕ) (sρ : ComAndHybridState) (sσ : HCom2State)
    (hsent : (HComState.stepReceiver (.queryCommit (extCap cap κ)) (sσ.bank sender)).1 =
      if (sσ.bank sender).aborted then some .aborted else none) :
    Machine.closeEval
      (((corruptRouter C (comAndProtocol cap κ C)).handle
        (.inr (.inr (.inl (.finishVerify sender idD))))).run (sρ, sσ)) =
      if (1 - sender) ∈ C then PMF.pure (.inr (.inl .ack), (sρ, sσ))
      else match sρ.verifierProof sender idD with
        | .challenged idA idB es =>
          if (sσ.bank sender).aborted then PMF.pure (.inr (.inl .ack), (sρ, sσ))
          else PMF.pure (.inr (.inl .ack),
            (match evalVerifyAux (sσ.bank sender) (cap κ) κ idD idA idB es κ with
              | .accepted => sρ.setVerifier sender idD (.verified idA idB)
              | .rejected => sρ.setVerifier sender idD .aborted
              | .waiting => sρ, sσ))
        | .idle | .verified _ _ | .aborted => PMF.pure (.inr (.inl .ack), (sρ, sσ)) := by
  refine (closeEval_real_hybridNet_eq _ sρ sσ).trans ?_
  dsimp only [comAndHybridHandle]
  by_cases hv : (1 - sender) ∈ C
  · uc_norm [hv, ↓reduceIte, runFrom_fHCom2_pure]
  · simp only [hv, ↓reduceIte]
    cases sρ.verifierProof sender idD with
    | idle | verified _ _ | aborted => uc_norm [runFrom_fHCom2_pure]
    | challenged idA idB es =>
      have hsub : 1 - (1 - sender) = sender := sub_sub_cancel (1 : Fin 2) sender
      dsimp only
      simp only [runFrom_fHCom2_query_bind cap κ C hv, HCom2State.stepInput, hsub, hsent]
      cases hab : (sσ.bank sender).aborted with
      | true => uc_norm [↓reduceIte, beq_self_eq_true, runFrom_fHCom2_pure]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq]
        rw [runFrom_liftParty_bind_of_pure _ _
          (runFrom_verifyAuxLoop cap κ C hv (cap κ) idD idA idB es sσ (by rwa [hsub]) κ)]
        simp only [hsub]
        cases evalVerifyAux (sσ.bank sender) (cap κ) κ idD idA idB es κ <;>
          uc_norm [runFrom_fHCom2_pure]

end Cslib.Crypto.Protocols.UC
