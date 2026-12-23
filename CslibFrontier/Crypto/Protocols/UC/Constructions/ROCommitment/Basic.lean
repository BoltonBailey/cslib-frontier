/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
public import CslibFrontier.Crypto.Protocols.UC.Norm.Init
public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Random-Oracle UC Commitment: Protocol, Simulator, and Shared Infrastructure

This module defines the two-party random-oracle bit-commitment protocol `roCommitProtocol` in
the local $\mathcal{F}_{\mathrm{ro}}$-hybrid model, its unified dummy-adversary simulator
`roCommitSim` covering all four static corruption sets `C ⊆ Fin 2`, polynomial call-budget bounds,
the single-step evaluation laws of the real and of the ideal execution, and the
exact-equivalence proof for `C = {0, 1}` (`eval_exec_roCommit_corruptBoth`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.ROCommitQuery`, `Cslib.Crypto.Protocols.UC.ROReceiverState`,
  `Cslib.Crypto.Protocols.UC.ROCommitNetQ`, `Cslib.Crypto.Protocols.UC.ROCommitNetR`,
  `Cslib.Crypto.Protocols.UC.ROCommitFullNetQ`, `Cslib.Crypto.Protocols.UC.ROCommitFullNetR`.
* `Cslib.Crypto.Protocols.UC.roCommitHybrid`, `Cslib.Crypto.Protocols.UC.roCommitProtocol`:
  the `F_ro`-hybrid commitment protocol and its composition with `froDyadic`.
* `Cslib.Crypto.Protocols.UC.ROCommitSim`, `Cslib.Crypto.Protocols.UC.ROCommitSimRec`,
  `Cslib.Crypto.Protocols.UC.ROCommitSimState`, `Cslib.Crypto.Protocols.UC.findPreimageBit`,
  `Cslib.Crypto.Protocols.UC.simROEval`, `Cslib.Crypto.Protocols.UC.roCommitSim`.

## Main results

* `Cslib.Crypto.Protocols.UC.roCommitHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.roCommitProtocol_polyBounded`,
  `Cslib.Crypto.Protocols.UC.roCommitSim_polyBounded`: constant polynomial call budgets.
* `Cslib.Crypto.Protocols.UC.closeEval_real_inl_pure`,
  `Cslib.Crypto.Protocols.UC.closeEval_real_inl_commit`,
  `Cslib.Crypto.Protocols.UC.closeEval_real_deliverOpen_query`: single-step evaluation laws of the
  real execution, shared by the proofs for the corruption sets.
* `Cslib.Crypto.Protocols.UC.roCommitProtocol_preserves_secParam`: every step of the real
  execution keeps the security parameter stored in the state of the random oracle.
* `Cslib.Crypto.Protocols.UC.eval_exec_roCommit_corruptBoth`: exact equivalence for `C = {0, 1}`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Probability
open scoped ENNReal NNReal

/-! ### Protocol types and hybrid commitment construction -/

/-- Random oracle query `(b, r)` committing to bit `b` with salt `r`. -/
abbrev ROCommitQuery : Type := Bool × ℕ

/-- Local state of honest receiver `1` in `roCommitHybrid`.
Unlike `PlainCommitmentScheme`'s single-attempt `ReceiverState.finished none`, an invalid opening
leaves the receiver in `.committed h` so it continues reporting `some .receipt` (matching `fcom`)
and can still accept a later valid opening. -/
inductive ROReceiverState : Type
  | waiting
  | committed (h : ℕ)
  | opened (b : Bool)
  deriving DecidableEq, Repr

/-- Network queries of `roCommitHybrid` (reusing `PlainNetQ`). -/
abbrev ROCommitNetQ : Type := PlainNetQ ℕ ROCommitQuery

/-- Network replies of `roCommitHybrid` (reusing `PlainNetR`). -/
abbrev ROCommitNetR : Type := PlainNetR ℕ ROCommitQuery

/-- Full network queries of `roCommitProtocol` (`roCommitHybrid` composed with `froDyadic`). -/
abbrev ROCommitFullNetQ : Type :=
  ROCommitNetQ ⊕ RoutedNetQ 2 ROCommitQuery ROCommitQuery

/-- Full network replies of `roCommitProtocol` (`roCommitHybrid` composed with `froDyadic`). -/
abbrev ROCommitFullNetR : Type :=
  ROCommitNetR ⊕ RoutedNetR ℕ ℕ

/-- Environment oracle signature for executing `roCommitProtocol` with `dummyAdversary`. -/
abbrev ROExecSpec :
    (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ → Type :=
  execSpec 2 CommitmentInput CommitmentOutput
    (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (RoutedNetR CommitmentOutput ROCommitFullNetR)

/-- Two-party commitment hybrid protocol in the `F_ro`-hybrid model. Committer `0` samples a
`saltBits κ`-bit salt `r` and queries `F_ro` at `(b, r)`; receiver `1` verifies delivered openings
against `F_ro`. When `0 ∉ C`, delivery models an authenticated channel from `0` to `1`. -/
def roCommitHybrid (saltBits : ℕ → ℕ) :
    HybridProtocol 2 CommitmentInput CommitmentOutput ROCommitNetQ ROCommitNetR ROCommitQuery ℕ :=
  fun κ C => {
    State := CommitterState ℕ ROCommitQuery × ROReceiverState
    init := pure (.idle, .waiting)
    handle q s :=
      match q with
      | .inl (i, x) =>
          if i = 0 then
            if (0 : Fin 2) ∈ C then pure (none, s)
            else match x, s.1 with
              | .commit b, .idle => do
                  let r ← ProbOracleComp.sample (dyadicSample saltBits κ)
                  match ← ProbOracleComp.query (spec := partySpec 2 ROCommitQuery ℕ)
                      (0, (b, r)) with
                  | some h => return (none, (.committed h (b, r), s.2))
                  | none => return (none, (.idle, s.2))
              | .openCom, .committed h o => pure (none, (.opened h o, s.2))
              | _, _ => pure (none, s)
          else
            if (1 : Fin 2) ∈ C then pure (none, s)
            else match x, s.2 with
              | .query, .committed _ => pure (some .receipt, s)
              | .query, .opened b => pure (some (.opened b), s)
              | _, _ => pure (none, s)
      | .inr .readCommit =>
          match s.1 with
          | .idle => pure (.commitMsg none, s)
          | .committed h _ | .opened h _ => pure (.commitMsg (some h), s)
      | .inr .readOpen =>
          match s.1 with
          | .opened _ o => pure (.openMsg (some o), s)
          | _ => pure (.openMsg none, s)
      | .inr (.deliverCommit c) =>
          if (1 : Fin 2) ∈ C then pure (.ack, s)
          else match s.2 with
            | .waiting =>
                if (0 : Fin 2) ∈ C then pure (.ack, (s.1, .committed c))
                else match s.1 with
                  | .committed h _ | .opened h _ =>
                      pure (.ack, (s.1, if c = h then .committed c else .waiting))
                  | .idle => pure (.ack, (s.1, .waiting))
            | _ => pure (.ack, s)
      | .inr (.deliverOpen o) =>
          if (1 : Fin 2) ∈ C then pure (.ack, s)
          else match s.2 with
            | .committed h =>
                let valid :=
                  if (0 : Fin 2) ∈ C then true
                  else match s.1 with
                    | .opened _ o' => decide (o = o')
                    | _ => false
                if valid then do
                  let mh ← ProbOracleComp.query (spec := partySpec 2 ROCommitQuery ℕ) (1, o)
                  let (b, _) := o
                  return (.ack, (s.1, if mh = some h then .opened b else .committed h))
                else pure (.ack, (s.1, .committed h))
            | _ => pure (.ack, s) }

/-- The composed random-oracle commitment protocol `(roCommitHybrid saltBits)^(froDyadic ...)`. -/
def roCommitProtocol (saltBits outBits : ℕ → ℕ) :
    Protocol 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR :=
  compose (roCommitHybrid saltBits) (froDyadic 2 ROCommitQuery outBits).toProtocol

/-- `roCommitHybrid` makes at most `2` calls per activation (`1` salt draw + `1` RO query). -/
theorem roCommitHybrid_polyBounded (saltBits : ℕ → ℕ) :
    (roCommitHybrid saltBits).PolyBounded 2 := by
  intro κ C
  rw [Polynomial.eval_ofNat]
  refine ⟨OracleComp.IsCostBounded.pure _ 2, fun q ⟨comm, rState⟩ => ?_⟩
  have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
  rcases q with ⟨i, x⟩ | q
  · fin_cases i
    · by_cases h0 : (0 : Fin 2) ∈ C <;> [skip; cases x <;> cases comm] <;>
        simp only [roCommitHybrid, StateT.run, Fin.isValue, h0, ↓reduceIte]
      all_goals
        first
        | exact OracleComp.IsCostBounded.pure _ 2
        | exact ((Machine.isQueryBounded_sample (dyadicSample_isQueryBounded saltBits κ)).bind
            (m := 1) fun r =>
              ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
                (Sum.inr ((0 : Fin 2), (_, r)))).bind (m := 0) fun mh => by
                  cases mh <;> exact OracleComp.IsCostBounded.pure _ 0).mono (by omega)).mono
            (by omega)
    · by_cases h1 : (1 : Fin 2) ∈ C <;> [skip; cases x <;> cases rState] <;>
        simp only [roCommitHybrid, StateT.run, h10, h1, ↓reduceIte] <;>
        exact OracleComp.IsCostBounded.pure _ 2
  · cases q with
    | readCommit | readOpen => cases comm <;> exact OracleComp.IsCostBounded.pure _ 2
    | deliverCommit c =>
      by_cases h1 : (1 : Fin 2) ∈ C <;> [skip; cases rState <;> cases comm] <;>
        simp only [roCommitHybrid, StateT.run, h1, ↓reduceIte] <;>
        (try split_ifs) <;> exact OracleComp.IsCostBounded.pure _ 2
    | deliverOpen o =>
      by_cases h1 : (1 : Fin 2) ∈ C <;> [skip; cases rState <;> cases comm] <;>
        simp only [roCommitHybrid, StateT.run, h1, ↓reduceIte] <;>
        (try split_ifs) <;>
        first
        | exact OracleComp.IsCostBounded.pure _ 2
        | exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- `roCommitProtocol` has polynomial call budget `7` (via `compose_polyBounded`). -/
theorem roCommitProtocol_polyBounded (saltBits outBits : ℕ → ℕ) :
    (roCommitProtocol saltBits outBits).PolyBounded 7 := by
  have h := compose_polyBounded (roCommitHybrid_polyBounded saltBits)
    (froDyadic_polyBounded 2 ROCommitQuery outBits)
  have hpoly : ((2 : Polynomial ℕ) + 1) * (1 + 1) + 1 = 7 := by norm_num
  rwa [hpoly] at h

/-! ### Unified dummy-adversary simulator for all static corruption sets -/

/-- Type of a dummy-adversary simulator facing `fcom` on the network port of `roCommitProtocol`. -/
abbrev ROCommitSim : Type 1 :=
  FcomAdversary (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (RoutedNetR CommitmentOutput ROCommitFullNetR)

/-- Receiver delivery status tracked inside `roCommitSim`. -/
inductive ROCommitSimRec : Type
  | waiting
  | committed (h : ℕ)
  | opened
  deriving DecidableEq, Repr

/-- Internal state of `roCommitSim`: simulated lazy random-oracle cache, lazily sampled honest
commitment/opening messages, receiver delivery status, and extracted committer bit. -/
structure ROCommitSimState : Type where
  /-- Association list simulating the local random oracle cache. -/
  cache : List (ROCommitQuery × ℕ) := []
  /-- Lazily sampled commitment tag for honest committer `0`. -/
  simCommit : Option ℕ := none
  /-- Lazily sampled opening `(b, r)` for honest committer `0`. -/
  simOpen : Option ROCommitQuery := none
  /-- Delivery status tracked for honest receiver `1`. -/
  recState : ROCommitSimRec := .waiting
  /-- Extracted bit when corrupted committer `0` delivers a commitment tag. -/
  extracted : Option Bool := none
  deriving DecidableEq, Repr

/-- Look up the first cached random-oracle preimage whose digest equals `h`, returning its bit. -/
def findPreimageBit (cache : List (ROCommitQuery × ℕ)) (h : ℕ) : Option Bool :=
  (cache.find? fun (_, v) => v == h).map fun ((b, _), _) => b

/-- `findPreimageBit cache h` returns `none` iff `h` is not among the cached digests. -/
theorem findPreimageBit_eq_none_iff (cache : List (ROCommitQuery × ℕ)) (h : ℕ) :
    findPreimageBit cache h = none ↔ h ∉ cache.map Prod.snd := by
  simp only [findPreimageBit, Option.map_eq_none_iff, List.find?_eq_none, List.mem_map,
    beq_iff_eq, not_exists, not_and]

/-- A `some b` result from `findPreimageBit cache h` witnesses a cached salt `r` with
`((b, r), h) ∈ cache`. -/
theorem exists_mem_of_findPreimageBit_eq_some {cache : List (ROCommitQuery × ℕ)} {h : ℕ}
    {b : Bool} (he : findPreimageBit cache h = some b) :
    ∃ r, ((b, r), h) ∈ cache := by
  simp only [findPreimageBit, Option.map_eq_some_iff] at he
  obtain ⟨⟨⟨b', r⟩, v⟩, hfind, rfl⟩ := he
  obtain rfl : v = h := by simpa using List.find?_some hfind
  exact ⟨r, List.mem_of_find?_eq_some hfind⟩

/-- Evaluate the simulator's lazy local random oracle on `q` in at most `1` private sample. -/
def simROEval (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery) :
    StateT ROCommitSimState
      (ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput)))) ℕ := fun s => do
  let (v, cache') ←
    ProbOracleComp.sample ((memoize (fun _ => dyadicSample outBits κ) q).run s.cache)
  return (v, { s with cache := cache' })

/-- Unified dummy-adversary simulator for `roCommitProtocol` against `fcom` covering all four
static corruption sets `C ⊆ Fin 2`:
- `C = {0, 1}`: pure local random-oracle relay;
- `C = {0}`: straight-line extraction via `findPreimageBit` on `deliverCommit`;
- `0 ∉ C` (`C = ∅`, `{1}`): lazy commitment-tag sampling and lazy random-oracle programming on
  first reveal (`readOpen` or `deliverOpen` after honest opening). -/
def roCommitSim (saltBits outBits : ℕ → ℕ) : ROCommitSim :=
  fun κ C => {
    State := ROCommitSimState
    init := pure {}
    handle q s :=
      match q with
      | .inl _ => pure (.inl none, s)
      | .inr (.inl .readCommit) =>
          if (0 : Fin 2) ∈ C then pure (.inr (.inl (.commitMsg none)), s)
          else match s.simCommit with
            | some h => pure (.inr (.inl (.commitMsg (some h))), s)
            | none => do
                match ← queryNet (.inr CommitmentBackdoor.query) with
                | .inr (some _) =>
                    let h ← ProbOracleComp.sample (dyadicSample outBits κ)
                    return (.inr (.inl (.commitMsg (some h))), { s with simCommit := some h })
                | _ => return (.inr (.inl (.commitMsg none)), s)
      | .inr (.inl .readOpen) =>
          if (0 : Fin 2) ∈ C then pure (.inr (.inl (.openMsg none)), s)
          else match s.simOpen with
            | some o => pure (.inr (.inl (.openMsg (some o))), s)
            | none => do
                match ← queryNet (.inr CommitmentBackdoor.query) with
                | .inr (some (.opened b)) =>
                    let h ← match s.simCommit with
                      | some h => pure h
                      | none => ProbOracleComp.sample (dyadicSample outBits κ)
                    let r ← ProbOracleComp.sample (dyadicSample saltBits κ)
                    return (.inr (.inl (.openMsg (some (b, r)))),
                      { s with
                          cache := ((b, r), h) :: s.cache
                          simCommit := some h
                          simOpen := some (b, r) })
                | _ => return (.inr (.inl (.openMsg none)), s)
      | .inr (.inl (.deliverCommit c)) =>
          if (1 : Fin 2) ∈ C then pure (.inr (.inl .ack), s)
          else match s.recState with
            | .waiting =>
                if (0 : Fin 2) ∈ C then do
                  let ext := findPreimageBit s.cache c
                  let _ ← queryNet (.inl ((0 : Fin 2), ValComInput.commit (ext.getD false)))
                  let _ ← queryNet (.inr CommitmentBackdoor.deliverCommit)
                  return (.inr (.inl .ack), { s with recState := .committed c, extracted := ext })
                else match s.simCommit with
                  | some h =>
                      if c = h then do
                        let _ ← queryNet (.inr CommitmentBackdoor.deliverCommit)
                        return (.inr (.inl .ack), { s with recState := .committed c })
                      else pure (.inr (.inl .ack), s)
                  | none => do
                      match ← queryNet (.inr CommitmentBackdoor.query) with
                      | .inr (some _) =>
                          let h ← ProbOracleComp.sample (dyadicSample outBits κ)
                          if c = h then do
                            let _ ← queryNet (.inr CommitmentBackdoor.deliverCommit)
                            return (.inr (.inl .ack),
                              { s with simCommit := some h, recState := .committed c })
                          else
                            return (.inr (.inl .ack), { s with simCommit := some h })
                      | _ => return (.inr (.inl .ack), s)
            | _ => pure (.inr (.inl .ack), s)
      | .inr (.inl (.deliverOpen o)) =>
          if (1 : Fin 2) ∈ C then pure (.inr (.inl .ack), s)
          else match s.recState with
            | .committed hRec =>
                if (0 : Fin 2) ∈ C then do
                  let (v, s₁) ← (simROEval outBits κ o).run s
                  let (b, _) := o
                  if v = hRec ∧ s.extracted = some b then do
                    let _ ← queryNet (.inl ((0 : Fin 2), ValComInput.openCom))
                    let _ ← queryNet (.inr CommitmentBackdoor.deliverOpen)
                    return (.inr (.inl .ack), { s₁ with recState := .opened })
                  else return (.inr (.inl .ack), s₁)
                else match s.simOpen with
                  | some o' =>
                      if o = o' then do
                        let _ ← queryNet (.inr CommitmentBackdoor.deliverOpen)
                        return (.inr (.inl .ack), { s with recState := .opened })
                      else pure (.inr (.inl .ack), s)
                  | none => do
                      match ← queryNet (.inr CommitmentBackdoor.query) with
                      | .inr (some (.opened b)) =>
                          let r ← ProbOracleComp.sample (dyadicSample saltBits κ)
                          let s₁ := {
                            s with
                              cache := ((b, r), hRec) :: s.cache
                              simOpen := some (b, r) }
                          if o = (b, r) then do
                            let _ ← queryNet (.inr CommitmentBackdoor.deliverOpen)
                            return (.inr (.inl .ack), { s₁ with recState := .opened })
                          else return (.inr (.inl .ack), s₁)
                      | _ => return (.inr (.inl .ack), s)
            | _ => pure (.inr (.inl .ack), s)
      | .inr (.inr (.inl (i, q))) =>
          if i ∈ C then do
            let (v, s') ← (simROEval outBits κ q).run s
            return (.inr (.inr (.inl (some v))), s')
          else pure (.inr (.inr (.inl none)), s)
      | .inr (.inr (.inr q)) => do
          let (v, s') ← (simROEval outBits κ q).run s
          return (.inr (.inr (.inr v)), s') }

/-- `simROEval` makes at most `1` call on every simulator state. -/
private theorem simROEval_isQueryBounded (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery)
    (s : ROCommitSimState) :
    OracleComp.IsQueryBounded ((simROEval outBits κ q).run s) 1 := by
  dsimp only [simROEval, StateT.run]
  exact (Machine.isQueryBounded_sample
    (OracleComp.IsCostBounded.memoize _ q s.cache
      (dyadicSample_isQueryBounded outBits κ))).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `roCommitSim` has unconditional polynomial call budget `3` across all corruption sets. -/
theorem roCommitSim_polyBounded (saltBits outBits : ℕ → ℕ) :
    (roCommitSim saltBits outBits).PolyBounded 3 := by
  intro κ C
  rw [Polynomial.eval_ofNat]
  refine ⟨OracleComp.IsCostBounded.pure _ 3, fun q s => ?_⟩
  let netS := netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
    (RoutedNetR CommitmentOutput (Option CommitmentOutput))
  have hqNet : ∀ q' : RoutedNetQ 2 CommitmentInput CommitmentBackdoor,
      OracleComp.IsQueryBounded (queryNet (NetR := RoutedNetR CommitmentOutput
        (Option CommitmentOutput)) q') 1 :=
    fun _ => OracleComp.IsCostBounded.query (cost := fun _ => 1) _
  have hqNet2 : ∀ q₁ q₂ {α : Type} (a : α),
      OracleComp.IsQueryBounded (spec := probOracleSpec netS)
        (queryNet q₁ >>= fun _ => queryNet q₂ >>= fun _ => pure a) 2 :=
    fun q₁ q₂ _ a => ((hqNet q₁).bind (m := 1) fun _ =>
      ((hqNet q₂).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure a 0).mono (by omega)).mono
      (by omega)
  have hoptNet : ∀ (P : Prop) [Decidable P] (q') {α : Type} (a₁ a₂ : α),
      OracleComp.IsQueryBounded (spec := probOracleSpec netS)
        (if P then queryNet q' >>= fun _ => pure a₁ else pure a₂) 1 := by
    intro P _ q' α a₁ a₂
    split_ifs
    · exact ((hqNet q').bind (m := 0) fun _ => OracleComp.IsCostBounded.pure a₁ 0).mono (by omega)
    · exact OracleComp.IsCostBounded.pure a₂ 1
  have hsample : ∀ (bits : ℕ → ℕ) {α : Type} {n : ℕ}
      (k : ℕ → ProbOracleComp netS α), (∀ v, OracleComp.IsQueryBounded (k v) n) →
      OracleComp.IsQueryBounded (ProbOracleComp.sample (dyadicSample bits κ) >>= k) (n + 1) :=
    fun bits _ _ _ hk =>
      ((Machine.isQueryBounded_sample (dyadicSample_isQueryBounded bits κ)).bind hk).mono (by omega)
  rcases q with _ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩
  · exact OracleComp.IsCostBounded.pure _ 3
  · cases q <;> dsimp only [roCommitSim, StateT.run] <;>
      split_ifs <;> try exact OracleComp.IsCostBounded.pure _ 3
    · cases s.simCommit <;> try exact OracleComp.IsCostBounded.pure _ 3
      refine ((hqNet _).bind (m := 1) fun r => ?_).mono (by omega)
      rcases r with _ | (_ | _) <;> try exact OracleComp.IsCostBounded.pure _ 1
      exact hsample outBits _ fun _ => OracleComp.IsCostBounded.pure _ 0
    · cases s.simOpen <;> try exact OracleComp.IsCostBounded.pure _ 3
      refine ((hqNet _).bind (m := 2) fun r => ?_).mono (by omega)
      rcases r with _ | (_ | (_ | b)) <;> try exact OracleComp.IsCostBounded.pure _ 2
      have hcont : ∀ h : ℕ, OracleComp.IsQueryBounded (spec := probOracleSpec netS)
          (ProbOracleComp.sample (dyadicSample saltBits κ) >>= fun r =>
            pure ((.inr (.inl (.openMsg (some (b, r)))) :
                RoutedNetR CommitmentOutput ROCommitFullNetR),
              { s with
                cache := ((b, r), h) :: s.cache,
                simCommit := some h,
                simOpen := some (b, r) })) 1 :=
        fun _ => hsample saltBits _ fun _ => OracleComp.IsCostBounded.pure _ 0
      cases s.simCommit with
      | some h => exact ((OracleComp.IsCostBounded.pure h 0).bind hcont).mono (by omega)
      | none => exact hsample outBits _ hcont
    · cases s.recState <;> try exact OracleComp.IsCostBounded.pure _ 3
      exact (hqNet2 _ _ _).mono (by omega)
    · cases s.recState <;> try exact OracleComp.IsCostBounded.pure _ 3
      cases s.simCommit <;> try exact (hoptNet _ _ _ _).mono (by omega)
      refine ((hqNet _).bind (m := 2) fun r => ?_).mono (by omega)
      rcases r with _ | (_ | _) <;> try exact OracleComp.IsCostBounded.pure _ 2
      exact hsample outBits _ fun _ => hoptNet _ _ _ _
    · cases s.recState <;> try exact OracleComp.IsCostBounded.pure _ 3
      refine ((simROEval_isQueryBounded outBits κ _ s).bind (m := 2) fun p => ?_).mono (by omega)
      split_ifs
      · exact hqNet2 _ _ _
      · exact OracleComp.IsCostBounded.pure _ 2
    · cases s.recState <;> try exact OracleComp.IsCostBounded.pure _ 3
      cases s.simOpen <;> try exact (hoptNet _ _ _ _).mono (by omega)
      refine ((hqNet _).bind (m := 2) fun r => ?_).mono (by omega)
      rcases r with _ | (_ | (_ | b)) <;> try exact OracleComp.IsCostBounded.pure _ 2
      exact hsample saltBits _ fun _ => hoptNet _ _ _ _
  · dsimp only [roCommitSim, StateT.run]
    split_ifs
    · exact ((simROEval_isQueryBounded outBits κ q s).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact OracleComp.IsCostBounded.pure _ 3
  · dsimp only [roCommitSim, StateT.run]
    exact ((simROEval_isQueryBounded outBits κ q s).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-! ### Shared step-evaluation lemmas -/

/-- Initial state distribution of `corruptRouter C (roCommitProtocol ... κ C)`. -/
theorem closeEval_real_init (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (roCommitProtocol saltBits outBits κ C)).init.eval =
      PMF.pure ((.idle, .waiting), { secParam := κ, cache := [] }) := by
  simp only [corruptRouter, roCommitProtocol, compose, Machine.comp, hybridWrap, roCommitHybrid,
    IdealFunctionality.toProtocol, froDyadic, fro, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind]

/-- Initial state distribution of `execMachine fcom.toProtocol (roCommitSim ...) κ C`. -/
theorem closeEval_ideal_init (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (execMachine fcom.toProtocol (roCommitSim saltBits outBits) κ C).init.eval =
      PMF.pure ({}, .idle) := by
  simp only [execMachine, liftAdversary, Machine.liftRight, Machine.comp, corruptRouter,
    IdealFunctionality.toProtocol, fcom, fcomVal, roCommitSim, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind]

/-- Evaluating `simROEval` inside `execMachine fcom.toProtocol` reduces to `memoize`. -/
@[uc_norm]
theorem closeEval_simROEval (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : ROCommitQuery) (s : ROCommitSimState) (sF : CommitmentState) :
    Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 CommitmentInput CommitmentOutput)
        ((simROEval outBits κ q).run s)) sF) =
      (memoize (fun _ => (dyadicSample outBits κ).eval) q s.cache).map fun (v, cache') =>
        ((v, { s with cache := cache' }), sF) := by
  uc_norm [simROEval, StateT.run, ProbComp.eval_memoize]

/-- Evaluating one party activation of `(froDyadic ...).toProtocol` reduces directly to `memoize`.
-/
@[local uc_norm]
private theorem closeEval_froDyadic_inl (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (q : ROCommitQuery) (ro : RandomOracleState ROCommitQuery ℕ) :
    Machine.closeEval ((((froDyadic 2 ROCommitQuery outBits).toProtocol κ C).handle
        (.inl (i, q))).run ro) =
      (memoize (fun _ => (dyadicSample outBits ro.secParam).eval) q ro.cache).map
        fun (v, cache') => (some v, { ro with cache := cache' }) := by
  refine (closeEval_toProtocol_inl (froDyadic 2 ROCommitQuery outBits) κ C i q ro).trans ?_
  change (((evalRandomOracle (fun κ' _ => dyadicSample outBits κ') q).run ro) >>=
    fun (v, ro') => pure (some v, ro')).eval = _
  uc_norm [eval_evalRandomOracle]

/-- Evaluating one backdoor activation of `(froDyadic ...).toProtocol` reduces to `memoize`. -/
@[local uc_norm]
private theorem closeEval_froDyadic_inr (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : ROCommitQuery) (ro : RandomOracleState ROCommitQuery ℕ) :
    Machine.closeEval ((((froDyadic 2 ROCommitQuery outBits).toProtocol κ C).handle
        (.inr q)).run ro) =
      (memoize (fun _ => (dyadicSample outBits ro.secParam).eval) q ro.cache).map
        fun (v, cache') => (v, { ro with cache := cache' }) := by
  refine (closeEval_toProtocol_inr (froDyadic 2 ROCommitQuery outBits) κ C q ro).trans ?_
  uc_norm [froDyadic, fro, eval_evalRandomOracle]

/-- Every step of `corruptRouter C (roCommitProtocol ...)` preserves `secParam`. -/
theorem roCommitProtocol_preserves_secParam (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (q) (comm : CommitterState ℕ ROCommitQuery)
    (rState : ROReceiverState) (ro : RandomOracleState ROCommitQuery ℕ)
    (a) (s' : (CommitterState ℕ ROCommitQuery × ROReceiverState) ×
      RandomOracleState ROCommitQuery ℕ)
    (hm : (a, s') ∈ (Machine.closeEval
      (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle q).run
        ((comm, rState), ro))).support) :
    s'.2.secParam = ro.secParam :=
  corruptRouter_invariant_of_mem_support_runFrom C (roCommitProtocol saltBits outBits κ C)
    (fun s t => t.2.secParam = s.2.secParam) (fun _ => rfl) (fun h₁ h₂ => h₂.trans h₁)
    (fun q' ⟨st, ro₀⟩ ⟨_, s''⟩ hq' => by
      have hq' := (Machine.closeEval_comp_handle (hybridWrap (roCommitHybrid saltBits κ C))
        (corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C))
        q' st ro₀) ▸ hq'
      supp_cases hq' with ⟨⟨⟨_, _⟩, ro'⟩, hrun, -, rfl⟩
      exact (corruptRouter_invariant_of_mem_support_runFrom C
        ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C)
        (fun s t => t.secParam = s.secParam) (fun _ => rfl) (fun h₁ h₂ => h₂.trans h₁)
        (fun q₀ s₀ ⟨_, ro₁⟩ h => by
          rcases q₀ with ⟨i, x⟩ | q₀ <;> (uc_norm at h; supp_cases h; rfl))
        _ ro₀ hrun : ro'.secParam = ro₀.secParam))
    (ProbOracleComp.query q) ((comm, rState), ro) (Machine.runFrom_query _ q _ ▸ hm)

/-! ### Shared per-port evaluation laws for `roCommitProtocol` and `roCommitSim` -/

/-- Honest-party input queries `.inl (i, x)` with `i ∉ C` to `execMachine fcom.toProtocol
(roCommitSim ...)` step `fcom` deterministically via `ValComState.stepInput`. -/
theorem closeEval_ideal_handle_inl_of_notMem (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C) (x : CommitmentInput)
    (s : ROCommitSimState) (sF : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim saltBits outBits) κ C).handle
        (.inl (i, x))).run (s, sF)) =
      PMF.pure ((ValComState.stepInput 0 i x sF).1, (s, (ValComState.stepInput 0 i x sF).2)) :=
  (closeEval_execMachine_ideal_inl_of_notMem fcom (roCommitSim saltBits outBits) κ hi x
    (s, sF)).trans (by uc_norm [fcom, fcomVal, StateT.run])

/-- Network-port queries `.inr q` to `execMachine fcom.toProtocol (roCommitSim ...)` run
`roCommitSim.handle q` against `corruptRouter C (fcom.toProtocol κ C)`. -/
theorem closeEval_ideal_handle_inr (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 CommitmentInput ROCommitFullNetQ) (s : ROCommitSimState)
    (sF : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim saltBits outBits) κ C).handle
        (.inr q)).run (s, sF)) =
      (Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
        (Machine.liftRightProgram (partySpec 2 CommitmentInput CommitmentOutput)
          (((roCommitSim saltBits outBits κ C).handle q).run s)) sF)).map
        (Equiv.prodAssoc _ _ _) :=
  Machine.closeEval_comp_handle (liftAdversary (roCommitSim saltBits outBits κ C))
    (corruptRouter C (fcom.toProtocol κ C)) (.inr q) s sF

/-- Corrupted-party port queries `.inr (.inl (i, x))` to `roCommitProtocol` always return
`.inl none` without changing state, for every corruption set `C`. -/
@[uc_norm]
theorem closeEval_real_inr_inl (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : CommitmentInput)
    (st : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inr (.inl (i, x)))).run (st, ro)) =
      PMF.pure ((.inl none : RoutedNetR CommitmentOutput ROCommitFullNetR), (st, ro)) := by
  dsimp only [roCommitProtocol]
  refine closeEval_corruptRouter_compose_routed_party (roCommitHybrid saltBits)
    (froDyadic 2 ROCommitQuery outBits).toProtocol κ C i x st ro fun hi => ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [roCommitHybrid, StateT.run, hi]

/-- Corrupted-party port queries `.inr (.inl (i, x))` to `execMachine fcom.toProtocol
(roCommitSim ...)` always return `.inl none` without changing state. -/
@[uc_norm]
theorem closeEval_ideal_inr_inl (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : CommitmentInput) (s : ROCommitSimState) (sF : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim saltBits outBits) κ C).handle
        (.inr (.inl (i, x)))).run (s, sF)) =
      PMF.pure ((.inl none : RoutedNetR CommitmentOutput ROCommitFullNetR), (s, sF)) :=
  (closeEval_ideal_handle_inr saltBits outBits κ C (.inl (i, x)) s sF).trans
    (by uc_norm [roCommitSim, StateT.run])

/-- Evaluating an `F_ro` corrupted-party port query `.inr (.inr (.inr (.inl (i, q))))` on
`roCommitProtocol` runs `memoize` if `i ∈ C` and returns `none` otherwise. -/
@[uc_norm]
theorem closeEval_real_roParty (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (q : ROCommitQuery)
    (st : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inr (.inr (.inr (.inl (i, q)))))).run (st, ro)) =
      if i ∈ C then
        (memoize (fun _ => (dyadicSample outBits ro.secParam).eval) q ro.cache).map
          fun (v, cache') =>
            ((.inr (.inr (.inl (some v))) : RoutedNetR CommitmentOutput ROCommitFullNetR),
              (st, { ro with cache := cache' }))
      else
        PMF.pure ((.inr (.inr (.inl none)) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          (st, ro)) := by
  refine (closeEval_corruptRouter_compose_subNet (roCommitHybrid saltBits)
    (froDyadic 2 ROCommitQuery outBits).toProtocol κ C (.inl (i, q)) st ro).trans ?_
  by_cases hi : i ∈ C
  · uc_norm [hi, ↓reduceIte, corruptRouter_handle_inr_inl_of_mem _ _ hi]
  · uc_norm [hi, ↓reduceIte, corruptRouter_handle_inr_inl_of_notMem _ _ hi]

/-- Evaluating an `F_ro` backdoor query `.inr (.inr (.inr (.inr q)))` on `roCommitProtocol` runs
`memoize`. -/
@[uc_norm]
theorem closeEval_real_roBackdoor (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : ROCommitQuery)
    (st : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inr (.inr (.inr (.inr q))))).run (st, ro)) =
      (memoize (fun _ => (dyadicSample outBits ro.secParam).eval) q ro.cache).map
        fun (v, cache') =>
          ((.inr (.inr (.inr v)) : RoutedNetR CommitmentOutput ROCommitFullNetR),
            (st, { ro with cache := cache' })) :=
  (closeEval_corruptRouter_compose_subNet (roCommitHybrid saltBits)
    (froDyadic 2 ROCommitQuery outBits).toProtocol κ C (.inr q) st ro).trans
    (by uc_norm [corruptRouter_handle_inr_inr])

/-- Evaluating a plain-network query `.inr (.inr (.inl q))` on `roCommitProtocol` when
`roCommitHybrid` returns a pure response `(r, st')` leaves the `F_ro` state `ro` untouched. -/
theorem closeEval_real_plainNet_pure (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : PlainNetQ ℕ ROCommitQuery)
    (st st' : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ)
    (r : ROCommitNetR)
    (h : ((roCommitHybrid saltBits κ C).handle (.inr q)).run st = pure (r, st')) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inr (.inr (.inl q)))).run (st, ro)) =
      PMF.pure ((.inr (.inl r) : RoutedNetR CommitmentOutput ROCommitFullNetR), (st', ro)) := by
  dsimp only [roCommitProtocol]
  refine closeEval_corruptRouter_compose_hybridNet_pure (roCommitHybrid saltBits)
    (froDyadic 2 ROCommitQuery outBits).toProtocol κ C q st st' ro ro r ?_
  uc_norm [h]

/-- Evaluating an `F_ro` corrupted-party port query on `execMachine fcom.toProtocol
(roCommitSim ...)` runs `memoize` if `i ∈ C` and returns `none` otherwise. -/
@[uc_norm]
theorem closeEval_ideal_roParty (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (q : ROCommitQuery) (s : ROCommitSimState) (sF : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim saltBits outBits) κ C).handle
        (.inr (.inr (.inr (.inl (i, q)))))).run (s, sF)) =
      if i ∈ C then
        (memoize (fun _ => (dyadicSample outBits κ).eval) q s.cache).map fun (v, cache') =>
          ((.inr (.inr (.inl (some v))) : RoutedNetR CommitmentOutput ROCommitFullNetR),
            ({ s with cache := cache' }, sF))
      else
        PMF.pure ((.inr (.inr (.inl none)) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          (s, sF)) := by
  refine (closeEval_ideal_handle_inr saltBits outBits κ C (.inr (.inr (.inl (i, q)))) s sF).trans
    ?_
  by_cases hi : i ∈ C <;>
    uc_norm [roCommitSim, hi, ↓reduceIte, simROEval, StateT.run, ProbComp.eval_memoize]

/-- Evaluating an `F_ro` backdoor query on `execMachine fcom.toProtocol (roCommitSim ...)` runs
`memoize`. -/
@[uc_norm]
theorem closeEval_ideal_roBackdoor (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : ROCommitQuery) (s : ROCommitSimState) (sF : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim saltBits outBits) κ C).handle
        (.inr (.inr (.inr (.inr q))))).run (s, sF)) =
      (memoize (fun _ => (dyadicSample outBits κ).eval) q s.cache).map fun (v, cache') =>
        ((.inr (.inr (.inr v)) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          ({ s with cache := cache' }, sF)) :=
  (closeEval_ideal_handle_inr saltBits outBits κ C (.inr (.inr (.inr q))) s sF).trans
    (by uc_norm [roCommitSim, simROEval, StateT.run, ProbComp.eval_memoize])

/-- Evaluating an honest-party input on `roCommitProtocol` when `roCommitHybrid` returns a
pure value leaves `F_ro` untouched. -/
theorem closeEval_real_inl_pure (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C) (x : CommitmentInput)
    (st st' : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) (r : Option CommitmentOutput)
    (h : ((roCommitHybrid saltBits κ C).handle (.inl (i, x))).run st = pure (r, st')) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inl (i, x))).run (st, ro)) = PMF.pure (r, (st', ro)) := by
  dsimp only [roCommitProtocol]
  refine (closeEval_corruptRouter_compose_party_pure (roCommitHybrid saltBits)
    (froDyadic 2 ROCommitQuery outBits).toProtocol κ C i x st st' ro r fun _ => h).trans ?_
  simp only [hi, ↓reduceIte]
  rfl

/-- Evaluating honest committer `.commit b` on `roCommitProtocol` samples a salt and runs
`memoize` on `F_ro`. -/
theorem closeEval_real_inl_commit (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (b : Bool) (rState : ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) (hsec : ro.secParam = κ) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inl (0, .commit b))).run ((.idle, rState), ro)) =
      (dyadicSample saltBits κ).eval.bind fun r =>
        (memoize (fun _ => (dyadicSample outBits κ).eval) (b, r) ro.cache).map
          fun (h, cache') =>
            ((none : Option CommitmentOutput),
              ((.committed h (b, r), rState), { ro with cache := cache' })) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ h0]
  refine (Machine.closeEval_comp_handle (hybridWrap (roCommitHybrid saltBits κ C))
    (corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C))
    (.inl (0, .commit b)) (.idle, rState) ro).trans ?_
  have hhyb : ((hybridWrap (NQ := RoutedNetQ 2 ROCommitQuery ROCommitQuery)
      (NR := RoutedNetR ℕ ℕ) (roCommitHybrid saltBits κ C)).handle
        (.inl (0, .commit b))).run (.idle, rState) =
      ProbOracleComp.sample (dyadicSample saltBits κ) >>= fun r =>
        queryParty (0 : Fin 2) (b, r) >>= fun mh =>
          match mh with
          | some h => pure ((none : Option CommitmentOutput), (.committed h (b, r), rState))
          | none => pure ((none : Option CommitmentOutput), (.idle, rState)) := by
    change liftParty (((roCommitHybrid saltBits κ C).handle (.inl (0, .commit b))).run
      (.idle, rState)) = _
    simp only [roCommitHybrid, h0, ↓reduceIte, StateT.run, liftParty_bind, liftParty_sample,
      liftParty_query]
    congr 1 with r
    congr 1 with mh
    cases mh <;> rfl
  rw [hhyb]
  uc_norm [corruptRouter_handle_inl_of_notMem _ _ h0, hsec]

/-- Evaluating `.deliverOpen o` on `roCommitProtocol` when receiver `1` is honest and
verifies against `F_ro` runs `memoize` on `F_ro`. -/
theorem closeEval_real_deliverOpen_query (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C) (comm : CommitterState ℕ ROCommitQuery)
    (h : ℕ) (o : ROCommitQuery) (ro : RandomOracleState ROCommitQuery ℕ)
    (hsec : ro.secParam = κ)
    (hcond : (0 : Fin 2) ∈ C ∨ ∃ h', comm = .opened h' o) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inr (.inr (.inl (.deliverOpen o))))).run ((comm, .committed h), ro)) =
      (memoize (fun _ => (dyadicSample outBits κ).eval) o ro.cache).map fun (v, cache') =>
        ((.inr (.inl .ack) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          ((comm, if v = h then .opened o.1 else .committed h), { ro with cache := cache' })) := by
  have hinner : ((roCommitHybrid saltBits κ C).handle (.inr (.deliverOpen o))).run
      (comm, .committed h) =
      ProbOracleComp.query (spec := partySpec 2 ROCommitQuery ℕ) (1, o) >>= fun mh =>
        pure (.ack, (comm, if mh = some h then .opened o.1 else .committed h)) := by
    rcases hcond with h0 | ⟨h', rfl⟩
    · simp [roCommitHybrid, h1, h0, StateT.run]
    · by_cases h0 : (0 : Fin 2) ∈ C <;> simp [roCommitHybrid, h1, h0, StateT.run]
  have hhyb : ((hybridWrap (NQ := RoutedNetQ 2 ROCommitQuery ROCommitQuery)
      (NR := RoutedNetR ℕ ℕ) (roCommitHybrid saltBits κ C)).handle
        (.inr (.inl (.deliverOpen o)))).run (comm, .committed h) =
      queryParty (1 : Fin 2) o >>= fun mh =>
        pure ((.inl .ack : ROCommitFullNetR),
          (comm, if mh = some h then .opened o.1 else .committed h)) := by
    change liftParty ((Sum.inl <$> (roCommitHybrid saltBits κ C).handle
      (.inr (.deliverOpen o))).run (comm, .committed h)) = _
    uc_norm [hinner]
  uc_norm [corruptRouter_handle_inr_inr]
  refine (congrArg (PMF.map _) (Machine.closeEval_comp_handle
    (hybridWrap (roCommitHybrid saltBits κ C))
    (corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C))
    (.inr (.inl (.deliverOpen o))) (comm, .committed h) ro)).trans ?_
  rw [hhyb]
  uc_norm [corruptRouter_handle_inl_of_notMem _ _ h1, hsec, Option.some.injEq]

/-! ### Case `C = {0, 1}`: exact equivalence -/

/-- When both parties are corrupted (`C = {0, 1}`), `roCommitProtocol` and `fcom` with
`roCommitSim` produce identical execution distributions (distinguishing advantage `0`). -/
theorem eval_exec_roCommit_corruptBoth (saltBits outBits : ℕ → ℕ)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) {0, 1} Z κ z).eval =
      (exec fcom.toProtocol (roCommitSim saltBits outBits) {0, 1} Z κ z).eval := by
  rw [exec_dummyAdversary,
    SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_real_init saltBits outBits κ {0, 1}),
    exec,
    SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_ideal_init saltBits outBits κ {0, 1})]
  have h0 : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by simp
  have hall : ∀ i : Fin 2, i ∈ ({0, 1} : Finset (Fin 2)) := fun i => by fin_cases i <;> simp
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _
    (fun s : (CommitterState ℕ ROCommitQuery × ROReceiverState) ×
      RandomOracleState ROCommitQuery ℕ =>
        (({ cache := s.2.cache } : ROCommitSimState), ValComState.idle))
    (fun s => s.1 = (.idle, .waiting) ∧ s.2.secParam = κ)
    ?_ ?_ (Z κ z) ((.idle, .waiting), { secParam := κ, cache := [] }) ⟨rfl, rfl⟩
  · rintro q ⟨⟨comm, rState⟩, ro⟩ ⟨h1s, hsec⟩ a s' hmem
    refine ⟨?_, (roCommitProtocol_preserves_secParam saltBits outBits κ {0, 1} q comm rState ro a
      s' hmem).trans hsec⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1s
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | q⟩⟩
    · uc_norm [corruptRouter_handle_inl_of_mem _ _ (hall i)] at hmem
      supp_cases hmem
      rfl
    · uc_norm at hmem
      supp_cases hmem
      rfl
    · obtain ⟨r, hr⟩ : ∃ r, ((roCommitHybrid saltBits κ {0, 1}).handle (.inr q)).run
          (.idle, .waiting) = pure (r, (.idle, .waiting)) := by
        cases q <;> exact ⟨_, by simp [roCommitHybrid, h1, StateT.run]; rfl⟩
      replace hmem := (closeEval_real_plainNet_pure _ _ _ _ _ _ _ _ _ hr) ▸ hmem
      supp_cases hmem
      rfl
    · replace hmem := (closeEval_corruptRouter_compose_subNet (roCommitHybrid saltBits)
        (froDyadic 2 ROCommitQuery outBits).toProtocol κ {0, 1} q (.idle, .waiting) ro) ▸ hmem
      supp_cases hmem
      rfl
  · rintro q ⟨⟨comm, rState⟩, ro⟩ ⟨h1s, hsec⟩
    dsimp only at hsec
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1s
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · uc_norm [corruptRouter_handle_inl_of_mem _ _ (hall i),
        execMachine_handle_inl_of_mem _ _ _ _ (hall i)]
    · uc_norm
    · cases q <;> (
        refine (congrArg (PMF.map _) (closeEval_real_plainNet_pure saltBits outBits κ {0, 1} _
          (.idle, .waiting) (.idle, .waiting) ro _ (by simp [roCommitHybrid, h1, StateT.run]; rfl))
          ).trans ?_
        refine Eq.trans ?_ (closeEval_ideal_handle_inr saltBits outBits κ {0, 1} _ _ _).symm
        uc_norm [roCommitSim, h0, h1, ↓reduceIte, StateT.run])
    · uc_norm [hall i, ↓reduceIte, hsec]
    · uc_norm [hsec]

/-- Convert a `CloseTo` bound of the form `m * (2 ^ k)⁻¹` in `ℝ≥0∞` to a `Game.advantage` bound
`m / 2 ^ k` in `ℝ≥0`. -/
theorem advantage_le_of_closeTo_div_two_pow {σ : Type} {μ ν : PMF (Bool × σ)}
    {m k : ℕ} (h : CloseTo μ ν ((m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ k)⁻¹)) :
    Game.advantage (μ.map Prod.fst) (ν.map Prod.fst) ≤ (m : ℝ≥0) / (2 : ℝ≥0) ^ k := by
  have h1 : (Game.advantage (μ.map Prod.fst) (ν.map Prod.fst) : ℝ≥0∞) ≤
      (m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ k)⁻¹ :=
    Game.coe_advantage_map_le_of_closeTo h Prod.fst
  have hpow : ((2 : ℝ≥0) ^ k : ℝ≥0) ≠ 0 := by positivity
  have hcoe : (((m : ℝ≥0) / (2 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) =
      (m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ k)⁻¹ := by
    rw [div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_inv hpow, ENNReal.coe_pow]
    simp
  exact ENNReal.coe_le_coe.mp (hcoe ▸ h1)

end Cslib.Crypto.Protocols.UC

end
