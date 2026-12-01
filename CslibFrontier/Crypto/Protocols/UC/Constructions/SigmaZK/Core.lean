/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledge
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# Commit-Challenge-First UC Zero-Knowledge: Protocol, Simulator, and Budgets

This module defines the parameter bundle, security hypotheses, `fcomVal 1 E`-hybrid protocol
`sigmaZKHybrid`, composed protocol `sigmaZKProtocol`, straight-line computable simulator
`sigmaZKSim`, and call-budget theorems for language-membership UC zero-knowledge (`fzkMembership`,
distinct from witness-submission $\mathcal{F}_{\mathrm{zk}}$) from Sigma protocols
(`CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK.lean`).

All definitions and budgets live in `cslib-frontier`'s call-bounded, static-corruption UC port
model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`); local computation is unbounded and no
implication to or from polynomial-time ITM UC definitions ([Canetti2020]) is claimed (UC and
cryptography tracking issues: #8377, #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.SigmaZKParams`, `Cslib.Crypto.Protocols.UC.SigmaZKSecurity`.
* `Cslib.Crypto.Protocols.UC.SigmaZKNetQ`, `Cslib.Crypto.Protocols.UC.SigmaZKNetR`,
  `Cslib.Crypto.Protocols.UC.ZKProverState`, `Cslib.Crypto.Protocols.UC.ZKVerifierState`,
  `Cslib.Crypto.Protocols.UC.SigmaZKFullNetQ`, `Cslib.Crypto.Protocols.UC.SigmaZKFullNetR`.
* `Cslib.Crypto.Protocols.UC.sigmaZKHybrid`, `Cslib.Crypto.Protocols.UC.sigmaZKProtocol`,
  `Cslib.Crypto.Protocols.UC.sigmaZKSim`.

## Main results

* `Cslib.Crypto.Protocols.UC.sigmaZKHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.sigmaZKSim_polyBounded`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
* Commit-challenge-first straight-line simulation follows Damgård (2000).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto.Protocols (SigmaProtocol)
open Cslib.Probability (CloseTo)
open scoped NNReal ENNReal

/-! ### Parameters, security assumptions, and protocol state -/

/-- Inputs defining a commit-challenge-first Sigma-protocol UC ZK construction over fixed
`κ`-independent message types `W X T E Z`. Prover state `(proto κ).State` may depend on `κ`. -/
structure SigmaZKParams (W X T E Z : Type) : Type 1 where
  /-- Relation `R w x` (witness first, statement second, matching `SigmaProtocol`). -/
  rel : W → X → Prop
  /-- Security-parameter-indexed Sigma protocol family. -/
  proto : ℕ → SigmaProtocol W X T E Z
  /-- Honest prover's `ProbComp` commitment sampler realizing `(proto κ).commit`. -/
  sampleCommit : ∀ κ, W → X → ProbComp (T × (proto κ).State)
  /-- Honest verifier's `ProbComp` challenge sampler. -/
  sampleChallenge : ℕ → ProbComp E

/-- Component security hypotheses on `cfg` and a challenge-conditioned simulator `simComp` for
UC emulation against `fzkMembership cfg.rel`: `ProbComp` realization, 2-special soundness,
statistical special HVZK within `δ κ`, and challenge max-atom bound `α κ`. Call-budget hypotheses
are passed separately only where polynomial-boundedness is needed (`sigmaZKHybrid_polyBounded`,
`sigmaZKSim_polyBounded`, `realizesWithin_sigmaZK`, `realizes_sigmaZK`). Honest completeness is
intentionally omitted here because weak pull-based emulation does not require it (`sigmaZKSim` runs
`(proto κ).verify` explicitly and may withhold `deliver`); honest-run completeness is proved
separately in `SigmaZK.lean` (`eval_exec_sigmaZKHonestEnv`). -/
structure SigmaZKSecurity {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)
    (simComp : ℕ → X → E → ProbComp (T × Z)) (δ α : ℕ → ℝ≥0) : Prop where
  /-- `sampleCommit κ` realizes the `PMF` commitment distribution of `proto κ`. -/
  commit_realized : ∀ κ, (cfg.proto κ).CommitRealizedBy (cfg.sampleCommit κ)
  /-- 2-special soundness of `proto κ` for `cfg.rel`. -/
  sound : ∀ κ, ∃ extract : X → T → E → Z → E → Z → W,
    (cfg.proto κ).SpecialSoundness cfg.rel extract
  /-- Statistical (or perfect when `δ = 0`) special HVZK of `proto κ` with `simComp`. -/
  hvzk : ∀ κ w x, cfg.rel w x → ∀ e,
    CloseTo ((cfg.proto κ).transcript w x e) (simComp κ x e).eval (δ κ)
  /-- Maximum single-point probability mass of the challenge distribution `sampleChallenge κ`. -/
  challenge_atom : ∀ κ e, (cfg.sampleChallenge κ).eval e ≤ (α κ : ℝ≥0∞)

/-- Network queries of the `fcomVal`-hybrid Sigma ZK protocol. -/
inductive SigmaZKNetQ (X T Z : Type) : Type
  | initChallenge
  | readCommit
  | deliverCommit (x : X) (t : T)
  | readResp
  | deliverResp (z : Z)
  deriving DecidableEq, Repr

/-- Network replies of the `fcomVal`-hybrid Sigma ZK protocol. -/
inductive SigmaZKNetR (X T Z : Type) : Type
  | commitMsg (msg : Option (X × T))
  | respMsg (msg : Option Z)
  | ack
  deriving DecidableEq, Repr

/-- Honest prover `0`'s private state (structurally disjoint from verifier `1`). -/
inductive ZKProverState (W X T St Z : Type) : Type
  | idle
  | ready (x : X) (w : W)
  | sentCommit (x : X) (w : W) (t : T) (st : St)
  | sentResp (x : X) (t : T) (z : Z)
  deriving DecidableEq, Repr

/-- Honest verifier `1`'s private state (structurally disjoint from prover `0`). -/
inductive ZKVerifierState (X T E : Type) : Type
  | idle
  | committed (e : E)
  | opened (e : E) (x : X) (t : T)
  | done (out : Option X)
  deriving DecidableEq, Repr

/-- Full network query type of `sigmaZKProtocol` (outer Sigma queries plus routed `fcomVal`). -/
abbrev SigmaZKFullNetQ (X T E Z : Type) : Type :=
  SigmaZKNetQ X T Z ⊕ RoutedNetQ 2 (ValComInput E) CommitmentBackdoor

/-- Full network reply type of `sigmaZKProtocol`. -/
abbrev SigmaZKFullNetR (X T E Z : Type) : Type :=
  SigmaZKNetR X T Z ⊕ RoutedNetR (ValComOutput E) (Option (ValComOutput E))

/-! ### Commit-challenge-first hybrid protocol -/

section Protocol

variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)

/-- Honest prover helper: if `ready x w`, query `fcomVal` for the receipt and, if present, sample
`(t, st) ← sampleCommit κ w x` and move to `sentCommit`. -/
def ensureProverCommit (κ : ℕ) (p : ZKProverState W X T (cfg.proto κ).State Z) :
    ProbOracleComp (partySpec 2 (ValComInput E) (ValComOutput E))
      (Option (X × T) × ZKProverState W X T (cfg.proto κ).State Z) :=
  match p with
  | .ready x w => do
    let rec ← ProbOracleComp.query (spec := partySpec 2 (ValComInput E) (ValComOutput E))
      ((0 : Fin 2), .query)
    match rec with
    | some _ => do
      let ts ← ProbOracleComp.sample (cfg.sampleCommit κ w x)
      return (some (x, ts.1), .sentCommit x w ts.1 ts.2)
    | none => return (none, .ready x w)
  | .sentCommit x w t st => pure (some (x, t), .sentCommit x w t st)
  | .sentResp x t z => pure (some (x, t), .sentResp x t z)
  | .idle => pure (none, .idle)

/-- Honest prover helper: if `sentCommit x w t st`, query `fcomVal` for the opened challenge `e`
and, if present, compute `z = respond w x st e`. -/
def ensureProverResp (κ : ℕ) (p : ZKProverState W X T (cfg.proto κ).State Z) :
    ProbOracleComp (partySpec 2 (ValComInput E) (ValComOutput E))
      (Option Z × ZKProverState W X T (cfg.proto κ).State Z) :=
  match p with
  | .sentCommit x w t st => do
    let rec ← ProbOracleComp.query (spec := partySpec 2 (ValComInput E) (ValComOutput E))
      ((0 : Fin 2), .query)
    match rec with
    | some (.opened e) =>
      let z := (cfg.proto κ).respond w x st e
      return (some z, .sentResp x t z)
    | _ => return (none, .sentCommit x w t st)
  | .sentResp x t z => pure (some z, .sentResp x t z)
  | .idle => pure (none, .idle)
  | .ready x w => pure (none, .ready x w)

private theorem isQueryBounded_extQuery {ι : Type} {spec : ι → Type} (q : ι) :
    OracleComp.IsQueryBounded (ProbOracleComp.query (spec := spec) q) 1 :=
  OracleComp.IsCostBounded.query (Sum.inr q)

private theorem ensureProverCommit_isQueryBounded (κ b : ℕ)
    (hb : ∀ w x, OracleComp.IsQueryBounded (cfg.sampleCommit κ w x) b)
    (p : ZKProverState W X T (cfg.proto κ).State Z) :
    OracleComp.IsQueryBounded (ensureProverCommit cfg κ p) (b + 1) := by
  cases p with
  | idle | sentCommit _ _ _ _ | sentResp _ _ _ => exact OracleComp.IsCostBounded.pure _ _
  | ready x w =>
    refine ((isQueryBounded_extQuery _).bind (m := b) fun r => ?_).mono (by omega)
    cases r with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some _ =>
      exact ((Machine.isQueryBounded_sample (hb w x)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem ensureProverResp_isQueryBounded (κ : ℕ)
    (p : ZKProverState W X T (cfg.proto κ).State Z) :
    OracleComp.IsQueryBounded (ensureProverResp cfg κ p) 1 := by
  cases p with
  | idle | ready _ _ | sentResp _ _ _ => exact OracleComp.IsCostBounded.pure _ _
  | sentCommit x w t st =>
    refine ((isQueryBounded_extQuery _).bind (m := 0) fun r => ?_).mono (by omega)
    cases r with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some o => cases o <;> exact OracleComp.IsCostBounded.pure _ 0

/-- The commit-challenge-first `fcomVal 1 E`-hybrid protocol for `cfg`. Computable whenever
`sampleCommit` and `sampleChallenge` are computable; prover `0` and verifier `1` hold disjoint
private states and honest-sender messages are authenticated. -/
def sigmaZKHybrid [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z] :
    HybridProtocol 2 (ZKInput X W) (ZKOutput X) (SigmaZKNetQ X T Z) (SigmaZKNetR X T Z)
      (ValComInput E) (ValComOutput E) :=
  fun κ C =>
    { State := ZKProverState W X T (cfg.proto κ).State Z × ZKVerifierState X T E
      init := pure (.idle, .idle)
      handle := fun q s =>
        match q with
        | .inl (i, inp) =>
          if i = 0 then
            if (0 : Fin 2) ∈ C then pure (none, s)
            else match inp, s.1 with
              | .prove x w, .idle =>
                if cfg.rel w x then pure (none, (.ready x w, s.2)) else pure (none, s)
              | _, _ => pure (none, s)
          else
            if (1 : Fin 2) ∈ C then pure (none, s)
            else match inp, s.2 with
              | .query, .done (some x) => pure (some (.verified x), s)
              | _, _ => pure (none, s)
        | .inr .initChallenge =>
          if (1 : Fin 2) ∈ C then pure (.ack, s)
          else match s.2 with
            | .idle => do
              let e ← ProbOracleComp.sample (cfg.sampleChallenge κ)
              let _ ← ProbOracleComp.query
                (spec := partySpec 2 (ValComInput E) (ValComOutput E)) ((1 : Fin 2), .commit e)
              return (.ack, (s.1, .committed e))
            | _ => pure (.ack, s)
        | .inr .readCommit =>
          if (0 : Fin 2) ∈ C then pure (.commitMsg none, s)
          else do
            let mp ← ensureProverCommit cfg κ s.1
            return (.commitMsg mp.1, (mp.2, s.2))
        | .inr (.deliverCommit x t) =>
          if (1 : Fin 2) ∈ C then pure (.ack, s)
          else match s.2 with
            | .committed e =>
              if (0 : Fin 2) ∈ C then do
                let _ ← ProbOracleComp.query
                  (spec := partySpec 2 (ValComInput E) (ValComOutput E)) ((1 : Fin 2), .openCom)
                return (.ack, (s.1, .opened e x t))
              else do
                let mp ← ensureProverCommit cfg κ s.1
                if mp.1 = some (x, t) then do
                  let _ ← ProbOracleComp.query
                    (spec := partySpec 2 (ValComInput E) (ValComOutput E)) ((1 : Fin 2), .openCom)
                  return (.ack, (mp.2, .opened e x t))
                else return (.ack, (mp.2, s.2))
            | _ => pure (.ack, s)
        | .inr .readResp =>
          if (0 : Fin 2) ∈ C then pure (.respMsg none, s)
          else do
            let mp ← ensureProverResp cfg κ s.1
            return (.respMsg mp.1, (mp.2, s.2))
        | .inr (.deliverResp z) =>
          if (1 : Fin 2) ∈ C then pure (.ack, s)
          else match s.2 with
            | .opened e x t =>
              if (0 : Fin 2) ∈ C then
                let out := if (cfg.proto κ).verify x t e z then some x else none
                pure (.ack, (s.1, .done out))
              else do
                let mp ← ensureProverResp cfg κ s.1
                if mp.1 = some z then
                  let out := if (cfg.proto κ).verify x t e z then some x else none
                  return (.ack, (mp.2, .done out))
                else return (.ack, (mp.2, s.2))
            | _ => pure (.ack, s) }

/-- The composed `fcomVal 1 E`-hybrid protocol `sigmaZKProtocol cfg`. -/
def sigmaZKProtocol [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z] :
    Protocol 2 (ZKInput X W) (ZKOutput X) (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) :=
  compose (sigmaZKHybrid cfg) (fcomVal 1 E).toProtocol

/-- Call budget of `sigmaZKHybrid cfg` over all states (including unreachable ones). -/
theorem sigmaZKHybrid_polyBounded [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {pCom pCh : Polynomial ℕ}
    (hCom : ∀ κ w x, (cfg.sampleCommit κ w x).IsQueryBounded (pCom.eval κ))
    (hCh : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded (pCh.eval κ)) :
    (sigmaZKHybrid cfg).PolyBounded (pCom + pCh + 2) := by
  intro κ C
  have hbd : (pCom + pCh + 2).eval κ = pCom.eval κ + pCh.eval κ + 2 := by
    simp only [Polynomial.eval_add, Polynomial.eval_ofNat]
  rw [hbd]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q ⟨p, v⟩ => ?_⟩
  rcases q with ⟨i, inp⟩ | oq
  · dsimp only [sigmaZKHybrid, StateT.run]
    split_ifs <;> try exact OracleComp.IsCostBounded.pure _ _
    · cases inp <;> cases p <;> dsimp only <;> try exact OracleComp.IsCostBounded.pure _ _
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ _
    · cases inp <;> cases v <;> try exact OracleComp.IsCostBounded.pure _ _
      rename_i ox; cases ox <;> exact OracleComp.IsCostBounded.pure _ _
  · cases oq with
    | initChallenge =>
      dsimp only [sigmaZKHybrid, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
      · simp only [h1, ↓reduceIte]
        cases v <;> try exact OracleComp.IsCostBounded.pure _ _
        exact ((Machine.isQueryBounded_sample (hCh κ)).bind fun _ =>
          (isQueryBounded_extQuery _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | readCommit =>
      dsimp only [sigmaZKHybrid, StateT.run]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
      · simp only [h0, ↓reduceIte]
        exact ((ensureProverCommit_isQueryBounded cfg κ _ (hCom κ) p).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | deliverCommit x t =>
      dsimp only [sigmaZKHybrid, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
      · simp only [h1, ↓reduceIte]
        cases v <;> try exact OracleComp.IsCostBounded.pure _ _
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [h0, ↓reduceIte]
          exact ((isQueryBounded_extQuery _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        · simp only [h0, ↓reduceIte]
          refine ((ensureProverCommit_isQueryBounded cfg κ _ (hCom κ) p).bind (m := 1) fun mp =>
            ?_).mono (by omega)
          split_ifs
          · exact ((isQueryBounded_extQuery _).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)
          · exact OracleComp.IsCostBounded.pure _ 1
    | readResp =>
      dsimp only [sigmaZKHybrid, StateT.run]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
      · simp only [h0, ↓reduceIte]
        exact ((ensureProverResp_isQueryBounded cfg κ p).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | deliverResp z =>
      dsimp only [sigmaZKHybrid, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
      · simp only [h1, ↓reduceIte]
        cases v <;> try exact OracleComp.IsCostBounded.pure _ _
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [h0, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
        · simp only [h0, ↓reduceIte]
          refine ((ensureProverResp_isQueryBounded cfg κ p).bind (m := 0) fun mp => ?_).mono
            (by omega)
          split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0

end Protocol

/-! ### Straight-line computable simulator -/

section Simulator

variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)

/-- Type of the dummy-adversary simulator for `sigmaZKProtocol` facing `fzkMembership`. -/
abbrev SigmaZKSim (W X T E Z : Type) : Type 1 :=
  FzkMembershipAdversary X W (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
    (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z))

/-- Private state of `sigmaZKSim`. -/
structure SigmaZKSimState (X T E Z : Type) : Type where
  /-- Local mirror of the `fcomVal 1 E` state. -/
  fcom : ValComState E := .idle
  /-- Simulated honest verifier `1` state (unused when `1 ∈ C`). -/
  verifier : ZKVerifierState X T E := .idle
  /-- Cached simulated Sigma transcript `(x, t, z)` once prover `0` commits. -/
  simTranscript : Option (X × T × Z) := none
  /-- Whether the simulated third-round response `z` has been released. -/
  respSent : Bool := false
  deriving DecidableEq, Repr

/-- Network port type of `fzkMembership` behind `corruptRouter`. -/
abbrev FzkMembershipNetSpec (X W : Type) :=
  netSpec (RoutedNetQ 2 (ZKInput X W) (ZKBackdoor X)) (RoutedNetR (ZKOutput X) (Option X))

/-- Query `fzkMembership`'s backdoor for the recorded statement `stmt`. -/
def pollFzkMembership {W X : Type} : ProbOracleComp (FzkMembershipNetSpec X W) (Option X) := do
  let r ← ProbOracleComp.query (spec := FzkMembershipNetSpec X W) (.inr .query)
  match r with
  | .inr ox => return ox
  | .inl _ => return none

/-- Simulator helper (used when `0 ∉ C`): once `fcom` holds an active commitment with
`recDelivered = true`, poll `fzkMembership` for `x` and run `simComp κ x e` once to cache
`(x, t, z)`. -/
def simEnsureTranscript (simComp : ℕ → X → E → ProbComp (T × Z)) (κ : ℕ)
    (s : SigmaZKSimState X T E Z) :
    ProbOracleComp (FzkMembershipNetSpec X W) (Option (X × T) × SigmaZKSimState X T E Z) :=
  match s.simTranscript with
  | some (x, t, _) => pure (some (x, t), s)
  | none =>
    match s.fcom with
    | .active e ph =>
      if ph.recDelivered then do
        let ox ← pollFzkMembership
        match ox with
        | some x => do
          let tz ← ProbOracleComp.sample (simComp κ x e)
          return (some (x, tz.1), { s with simTranscript := some (x, tz.1, tz.2) })
        | none => return (none, s)
      else pure (none, s)
    | .idle => pure (none, s)

/-- Pure simulator helper (used when `0 ∉ C`): release the cached response `z` once `fcom`'s
opening has been delivered. -/
def simEnsureResp (s : SigmaZKSimState X T E Z) : Option Z × SigmaZKSimState X T E Z :=
  if s.respSent then (s.simTranscript.map fun (_, _, z) => z, s)
  else match s.simTranscript, s.fcom with
    | some (_, _, z), .active _ ph =>
      if ph.openDelivered then (some z, { s with respSent := true }) else (none, s)
    | _, _ => (none, s)

private theorem simEnsureTranscript_isQueryBounded (simComp : ℕ → X → E → ProbComp (T × Z))
    (κ b : ℕ) (hb : ∀ x e, OracleComp.IsQueryBounded (simComp κ x e) b)
    (s : SigmaZKSimState X T E Z) :
    OracleComp.IsQueryBounded (simEnsureTranscript (W := W) simComp κ s) (b + 1) := by
  dsimp only [simEnsureTranscript]
  cases s.simTranscript with
  | some _ => exact OracleComp.IsCostBounded.pure _ _
  | none =>
    cases s.fcom with
    | idle => exact OracleComp.IsCostBounded.pure _ _
    | active e ph =>
      dsimp only
      split_ifs; swap; · exact OracleComp.IsCostBounded.pure _ _
      have hpoll : OracleComp.IsQueryBounded (pollFzkMembership (W := W) (X := X)) 1 :=
        ((isQueryBounded_extQuery _).bind (m := 0) fun r => by
          cases r <;> exact OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      refine (hpoll.bind (m := b) fun ox => ?_).mono (by omega)
      cases ox with
      | none => exact OracleComp.IsCostBounded.pure _ _
      | some x =>
        exact ((Machine.isQueryBounded_sample (hb x e)).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Unified straight-line computable simulator for `sigmaZKProtocol` against `fzkMembership` across
all four static corruption sets `C ⊆ Fin 2`. Requires no witness type inhabitant and no `Classical`.
-/
def sigmaZKSim [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z)) : SigmaZKSim W X T E Z :=
  fun κ C =>
    { State := SigmaZKSimState X T E Z
      init := pure {}
      handle := fun q s =>
        match q with
        | .inl (_, _) => pure (.inl none, s)
        | .inr (.inl .initChallenge) =>
          if (1 : Fin 2) ∈ C then pure (.inr (.inl .ack), s)
          else match s.verifier with
            | .idle => do
              let e ← ProbOracleComp.sample (cfg.sampleChallenge κ)
              let fc' := (ValComState.stepInput 1 1 (.commit e) s.fcom).2
              return (.inr (.inl .ack), { s with fcom := fc', verifier := .committed e })
            | _ => pure (.inr (.inl .ack), s)
        | .inr (.inl .readCommit) =>
          if (0 : Fin 2) ∈ C then pure (.inr (.inl (.commitMsg none)), s)
          else do
            let ms ← simEnsureTranscript (W := W) simComp κ s
            return (.inr (.inl (.commitMsg ms.1)), ms.2)
        | .inr (.inl (.deliverCommit x t)) =>
          if (1 : Fin 2) ∈ C then pure (.inr (.inl .ack), s)
          else match s.verifier with
            | .committed e =>
              if (0 : Fin 2) ∈ C then
                pure (.inr (.inl .ack),
                  { s with fcom := ValComState.applyOpen s.fcom, verifier := .opened e x t })
              else do
                let ms ← simEnsureTranscript (W := W) simComp κ s
                if ms.1 = some (x, t) then
                  return (.inr (.inl .ack),
                    { ms.2 with
                      fcom := ValComState.applyOpen ms.2.fcom, verifier := .opened e x t })
                else return (.inr (.inl .ack), ms.2)
            | _ => pure (.inr (.inl .ack), s)
        | .inr (.inl .readResp) =>
          if (0 : Fin 2) ∈ C then pure (.inr (.inl (.respMsg none)), s)
          else
            let ms := simEnsureResp s
            pure (.inr (.inl (.respMsg ms.1)), ms.2)
        | .inr (.inl (.deliverResp z)) =>
          if (1 : Fin 2) ∈ C then pure (.inr (.inl .ack), s)
          else match s.verifier with
            | .opened e x t =>
              if (0 : Fin 2) ∈ C then
                if (cfg.proto κ).verify x t e z = true then do
                  let _ ← ProbOracleComp.query
                    (spec := FzkMembershipNetSpec X W) (.inr (.corruptProve x))
                  let _ ← ProbOracleComp.query (spec := FzkMembershipNetSpec X W) (.inr .deliver)
                  return (.inr (.inl .ack), { s with verifier := .done (some x) })
                else pure (.inr (.inl .ack), { s with verifier := .done none })
              else
                let ms := simEnsureResp s
                if ms.1 = some z then
                  if (cfg.proto κ).verify x t e z = true then do
                    let _ ← ProbOracleComp.query (spec := FzkMembershipNetSpec X W) (.inr .deliver)
                    return (.inr (.inl .ack), { ms.2 with verifier := .done (some x) })
                  else pure (.inr (.inl .ack), { ms.2 with verifier := .done none })
                else pure (.inr (.inl .ack), ms.2)
            | _ => pure (.inr (.inl .ack), s)
        | .inr (.inr rq) =>
          let res := ValComState.stepRouted 1 C rq s.fcom
          pure (.inr (.inr res.1), { s with fcom := res.2 }) }

/-- Call budget of `sigmaZKSim` over all states (including unreachable ones). -/
theorem sigmaZKSim_polyBounded [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)} {pCh pSim : Polynomial ℕ}
    (hCh : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded (pCh.eval κ))
    (hSim : ∀ κ x e, (simComp κ x e).IsQueryBounded (pSim.eval κ)) :
    (sigmaZKSim cfg simComp).PolyBounded (pCh + pSim + 2) := by
  intro κ C
  have hbd : (pCh + pSim + 2).eval κ = pCh.eval κ + pSim.eval κ + 2 := by
    simp only [Polynomial.eval_add, Polynomial.eval_ofNat]
  rw [hbd]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨_, _⟩ | (oq | rq)
  · exact OracleComp.IsCostBounded.pure _ _
  · cases oq with
    | initChallenge =>
      dsimp only [sigmaZKSim, StateT.run]
      split_ifs; · exact OracleComp.IsCostBounded.pure _ _
      cases s.verifier <;> try exact OracleComp.IsCostBounded.pure _ _
      exact ((Machine.isQueryBounded_sample (hCh κ)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | readCommit =>
      dsimp only [sigmaZKSim, StateT.run]
      split_ifs; · exact OracleComp.IsCostBounded.pure _ _
      exact ((simEnsureTranscript_isQueryBounded simComp κ _ (hSim κ) s).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | deliverCommit x t =>
      dsimp only [sigmaZKSim, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
      · simp only [h1, ↓reduceIte]
        cases s.verifier <;> try exact OracleComp.IsCostBounded.pure _ _
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [h0, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
        · simp only [h0, ↓reduceIte]
          refine ((simEnsureTranscript_isQueryBounded (W := W) simComp κ _ (hSim κ) s).bind (m := 0)
            fun _ => ?_).mono (by omega)
          split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0
    | readResp =>
      dsimp only [sigmaZKSim, StateT.run]
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ _
    | deliverResp z =>
      dsimp only [sigmaZKSim, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
      · simp only [h1, ↓reduceIte]
        cases s.verifier <;> try exact OracleComp.IsCostBounded.pure _ _
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [h0, ↓reduceIte]
          split_ifs
          · exact ((isQueryBounded_extQuery _).bind fun _ =>
              (isQueryBounded_extQuery _).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)
          · exact OracleComp.IsCostBounded.pure _ _
        · simp only [h0, ↓reduceIte]
          split_ifs
          · exact ((isQueryBounded_extQuery _).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)
          · exact OracleComp.IsCostBounded.pure _ _
          · exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _

end Simulator

end Cslib.Crypto.Protocols.UC

end
