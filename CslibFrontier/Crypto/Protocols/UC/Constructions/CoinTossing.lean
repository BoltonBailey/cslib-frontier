/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# UC Coin Tossing in the Commitment-Hybrid Model

Formalizes a single-bit commitment-hybrid adaptation of Blum's commit, guess, and optional reveal
sequence ([Blum1983]) as `coinTossProtocol := compose coinTossHybrid fcom.toProtocol` and proves
exact `PMF` equality (`advantage = 0`) against `fcoin` for every static corruption set
`C ⊆ Fin 2` and every environment `Z`.

Lives in this library's call-bounded, static-corruption, single-session, pull-based port model
(#6043): budgets count oracle calls and private coin draws only (local computation is unbounded),
with no implication to polynomial-time ITM UC definitions ([Canetti2020], Definitions 9, 15, 20).
`deliverBit` is authenticated when `1` is honest; selective delivery and explicit abort when `0`
is corrupted model the early-quitting behavior of this protocol (compare [Cleve1986], §2.2, which
studies bias when an honest party outputs a prescribed default bit after quitting; this module does
not prove Cleve's default-output lower bound). See also [CanettiFischlin2001], [Goldreich2004],
and [Lindell2017].
-/

public section
namespace Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### Hybrid protocol `coinTossHybrid` and `coinTossProtocol` -/

/-- Network queries of the `fcom`-hybrid Blum coin-tossing protocol. -/
inductive CoinTossNetQ : Type | readBit | deliverBit (b : Bool) | abort0 | abort1
  deriving DecidableEq, Repr
/-- Network replies of the `fcom`-hybrid Blum coin-tossing protocol. -/
inductive CoinTossNetR : Type | bitMsg (b : Option Bool) | ack deriving DecidableEq, Repr
/-- Local state of honest committer `0`; `abortedIdle` records a pre-toss abort. -/
inductive CoinCommitterState : Type
  | idle | committed (b0 : Bool) | done (b0 : Bool) (out : Bool) | abortedIdle | aborted
  deriving DecidableEq, Repr
/-- Local state of honest receiver `1` (omits output cache; `fcom` opening is monotone). -/
structure CoinReceiverState : Type where
  /-- Whether party `1` has submitted `toss` (set irreversibly on party `1`'s first `toss`). -/
  started : Bool := false
  /-- Receiver `1`'s lazily sampled bit `b₁`, set once on `readBit`, `deliverBit`, or opened
  `query`. -/
  sentBit : Option Bool := none
  /-- Whether party `1` was aborted via `abort1` (set only when `0` is corrupted, `1` is honest,
  and `fcom` has not yet delivered an opening). -/
  aborted : Bool := false
  deriving DecidableEq, Repr
/-- Full network query type of `compose coinTossHybrid fcom.toProtocol`. -/
abbrev CoinTossFullNetQ : Type := CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput CommitmentBackdoor
/-- Full network reply type of `compose coinTossHybrid fcom.toProtocol`. -/
abbrev CoinTossFullNetR : Type :=
  CoinTossNetR ⊕ RoutedNetR CommitmentOutput (Option CommitmentOutput)

/-- Lazily sample receiver `1`'s bit once `1` has started, is not aborted, and `fcom` delivers a
receipt or opening. Makes at most 2 calls. -/
@[expose] def ensureReceiverBit (r : CoinReceiverState) :
    ProbOracleComp (partySpec 2 CommitmentInput CommitmentOutput)
      (Option Bool × CoinReceiverState) :=
  match r.sentBit with
  | some b1 => pure (some b1, r)
  | none =>
    if !r.started || r.aborted then pure (none, r)
    else do
      match ← ProbOracleComp.query (spec := partySpec 2 CommitmentInput CommitmentOutput)
          (1, .query) with
      | some _ =>
        let b1 ← ProbOracleComp.sample unifBool; return (some b1, { r with sentBit := some b1 })
      | none => return (none, r)

/-- Single-bit commitment-hybrid adaptation of Blum's commit, guess, and optional reveal sequence
([Blum1983]) over `fcom`. Party states are disjoint, and `(1, .query)` does not sample `b₁` on
`some .receipt`. -/
@[expose] def coinTossHybrid :
    HybridProtocol 2 CoinTossInput CoinTossOutput CoinTossNetQ CoinTossNetR
      CommitmentInput CommitmentOutput := fun _ C => {
  State := CoinCommitterState × CoinReceiverState, init := pure (.idle, {})
  handle q s :=
    let (sc, sr) := s
    let qCom := ProbOracleComp.query (spec := partySpec 2 CommitmentInput CommitmentOutput)
    match q with
    | .inl (i, x) =>
      if i = 0 then
        if (0 : Fin 2) ∈ C then pure (none, s)
        else match x, sc with
          | .toss, .idle => do
            let b0 ← ProbOracleComp.sample unifBool
            let _ ← qCom (0, .commit b0); return (none, (.committed b0, sr))
          | .toss, .abortedIdle => pure (none, (.aborted, sr))
          | .query, .done _ c => pure (some (.coin c), s)
          | .query, .aborted => pure (some .abort, s)
          | _, _ => pure (none, s)
      else if (1 : Fin 2) ∈ C then pure (none, s)
      else match x with
        | .toss => pure (none, (sc, { sr with started := true }))
        | .query =>
          if !sr.started then pure (none, s)
          else if sr.aborted then pure (some .abort, s)
          else do
            match ← qCom (1, .query) with
            | some (.opened b0) => match sr.sentBit with
              | some b1 => return (some (.coin (b0 ^^ b1)), s)
              | none =>
                let b1 ← ProbOracleComp.sample unifBool
                return (some (.coin (b0 ^^ b1)), (sc, { sr with sentBit := some b1 }))
            | _ => return (none, s)
    | .inr .readBit =>
      if (1 : Fin 2) ∈ C then pure (.bitMsg none, s)
      else do let (mb, r') ← ensureReceiverBit sr; return (.bitMsg mb, (sc, r'))
    | .inr (.deliverBit b) =>
      if (0 : Fin 2) ∈ C then pure (.ack, s)
      else match sc with
        | .committed b0 =>
          if (1 : Fin 2) ∈ C then do
            let _ ← qCom (0, .openCom); return (.ack, (.done b0 (b0 ^^ b), sr))
          else do
            let (mb, r') ← ensureReceiverBit sr
            if mb = some b then
              let _ ← qCom (0, .openCom); return (.ack, (.done b0 (b0 ^^ b), r'))
            else return (.ack, (sc, r'))
        | _ => pure (.ack, s)
    | .inr .abort0 =>
      if (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C then pure (.ack, s)
      else match sc with
        | .idle => pure (.ack, (.abortedIdle, sr))
        | .committed _ => pure (.ack, (.aborted, sr))
        | _ => pure (.ack, s)
    | .inr .abort1 =>
      if (1 : Fin 2) ∈ C ∨ (0 : Fin 2) ∉ C ∨ sr.aborted then pure (.ack, s)
      else do
        match ← qCom (1, .query) with
        | some (.opened _) => return (.ack, s)
        | _ => return (.ack, (sc, { sr with aborted := true })) }

/-- Blum's two-party coin-tossing protocol in the `fcom`-hybrid model. -/
@[expose] def coinTossProtocol :
    Protocol 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR :=
  compose coinTossHybrid fcom.toProtocol

private theorem qb_p {ι α : Type} {I : ι → Type} {a : α} {n : ℕ} :
    (pure a : ProbOracleComp I α).IsQueryBounded n := OracleComp.IsCostBounded.pure a n
private theorem qb_add {ι α β : Type} {I : ι → Type} (m n : ℕ) {p : ProbOracleComp I α}
    {k : α → ProbOracleComp I β} (hp : p.IsQueryBounded m) (hk : ∀ a, (k a).IsQueryBounded n) :
    (p >>= k).IsQueryBounded (m + n) := hp.bind hk
private theorem qb_u {ι : Type} {I : ι → Type} :
    (ProbOracleComp.sample (spec := I) unifBool).IsQueryBounded 1 :=
  Machine.isQueryBounded_sample (I := I) unifBool_isQueryBounded
private theorem qb_q {ι : Type} {I : ι → Type} (q : ι) :
    (ProbOracleComp.query (spec := I) q).IsQueryBounded 1 := OracleComp.IsCostBounded.query _
private theorem qb_ite {ι α : Type} {I : ι → Type} {n : ℕ} {c : Prop} [Decidable c]
    {a b : ProbOracleComp I α} (ha : a.IsQueryBounded n) (hb : b.IsQueryBounded n) :
    (if c then a else b).IsQueryBounded n := by split_ifs <;> assumption

private theorem ensureReceiverBit_qb (r : CoinReceiverState) :
    (ensureReceiverBit r).IsQueryBounded 2 := by
  dsimp only [ensureReceiverBit]; cases r.sentBit with
  | some _ => exact qb_p
  | none => exact qb_ite qb_p (qb_add 1 1 (qb_q _) fun o =>
      by cases o with | none => exact qb_p | some _ => exact qb_add 1 0 qb_u fun _ => qb_p)

/-- `coinTossHybrid` makes at most 3 calls per activation across all states. -/
theorem coinTossHybrid_polyBounded : coinTossHybrid.PolyBounded 3 := fun _ C => by
  rw [Polynomial.eval_ofNat]; refine ⟨OracleComp.IsCostBounded.pure _ 3, fun q ⟨sc, sr⟩ => ?_⟩
  rcases q with ⟨_, x⟩ | nq <;> dsimp only [coinTossHybrid, StateT.run]
  · refine qb_ite (qb_ite qb_p ?_) (qb_ite qb_p ?_)
    · cases x <;> cases sc <;> first
        | exact qb_p
        | exact (qb_add 1 2 qb_u fun _ => qb_add 1 1 (qb_q _) fun _ => qb_p)
    · cases x with
      | toss => exact qb_p
      | query => exact qb_ite qb_p (qb_ite qb_p (qb_add 1 2 (qb_q _) fun o => by
          rcases o with _ | _ | _ <;> try exact qb_p
          cases sr.sentBit with
          | some _ => exact qb_p | none => exact qb_add 1 1 qb_u fun _ => qb_p))
  · cases nq with
    | readBit => exact qb_ite qb_p (qb_add 2 1 (ensureReceiverBit_qb sr) fun _ => qb_p)
    | deliverBit _ =>
      refine qb_ite qb_p ?_
      cases sc with
      | committed _ =>
        exact qb_ite (qb_add 1 2 (qb_q _) fun _ => qb_p)
          (qb_add 2 1 (ensureReceiverBit_qb sr) fun _ =>
            qb_ite (qb_add 1 0 (qb_q _) fun _ => qb_p) qb_p)
      | _ => exact qb_p
    | abort0 => exact qb_ite qb_p (by cases sc <;> exact qb_p)
    | abort1 => exact qb_ite qb_p (qb_add 1 2 (qb_q _) fun o => by
        rcases o with _ | _ | _ <;> exact qb_p)

/-- `coinTossProtocol` makes at most 4 calls per activation. -/
theorem coinTossProtocol_polyBounded : coinTossProtocol.PolyBounded 4 :=
  (compose_polyBounded coinTossHybrid_polyBounded fcom_polyBounded).mono fun _ => by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_zero,
      Polynomial.eval_ofNat]; omega

/-! ### Unified dummy-adversary simulator `coinTossSim` -/

/-- Type of a dummy-adversary simulator for `coinTossProtocol` against `fcoin`. -/
abbrev CoinTossSim : Type 1 :=
  FcoinAdversary (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
    (RoutedNetR CoinTossOutput CoinTossFullNetR)
/-- Internal state of `coinTossSim`. -/
structure CoinTossSimState : Type where
  /-- Internally simulated `fcom` state (with placeholder bit before equivocation when `0` is
  honest). -/
  fcom : CommitmentState := .idle
  /-- Receiver `1`'s simulated bit `b₁` (sampled uniformly for `C = ∅` or programmed to `b₀ ^^ c`
  for `C = {0}`). -/
  simBit : Option Bool := none
  /-- Whether honest committer `0` has finished and opened its commitment (set on `deliverBit`
  when `0 ∉ C` and `deliver0` fires). -/
  commDone : Bool := false
  /-- Whether honest committer `0` was aborted via `abort0` (set only when `0 ∉ C`, `1 ∈ C`, and
  `commDone` is still `false`). -/
  aborted0 : Bool := false
  /-- Whether honest receiver `1` was aborted via `abort1` (set only when `0 ∈ C`, `1 ∉ C`, and
  `fcom` has not yet delivered an opening). -/
  aborted1 : Bool := false
  deriving DecidableEq, Repr
/-- Network port specification of `fcoin` behind static-corruption routing. -/
abbrev FcoinRoutedSpec :=
  netSpec (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
    (RoutedNetR CoinTossOutput (Option CoinTossStatus))

/-- Poll the `fcoin` backdoor for its current status. -/
@[expose] def pollFcoin : ProbOracleComp FcoinRoutedSpec (Option CoinTossStatus) := do
  match ← queryNet (.inr .query) with | .inr st => return st | .inl _ => return none

/-- Record a placeholder commitment once honest `0` has tossed and is not aborted. -/
@[expose] def syncHonestCommitter (st : Option CoinTossStatus) (s : CoinTossSimState) :
    CoinTossSimState := match st, s.fcom with
  | some info, .idle =>
    if info.started0 && !s.aborted0 then { s with fcom := .committed false false } else s
  | _, _ => s

/-- Deliver `fcoin` output to honest `0`, read `c`, and equivocate `fcom` opening to `c ^^ b`. -/
@[expose] def simFinishOpen (b : Bool) (ph : CommitmentPhase) (s : CoinTossSimState) :
    ProbOracleComp FcoinRoutedSpec
      (RoutedNetR CoinTossOutput CoinTossFullNetR × CoinTossSimState) := do
  let _ ← queryNet (.inr .deliver0)
  let c := ((← pollFcoin).bind CoinTossStatus.coin).getD false
  return (.inr (.inl .ack),
    { s with fcom := .active (c ^^ b) { ph with opened := true }, commDone := true })

/-- Simulator analogue of `ensureReceiverBit` (for honest receiver `1 ∉ C`). -/
@[expose] def simEnsureReceiverBit (C : Finset (Fin 2)) (s : CoinTossSimState) :
    ProbOracleComp FcoinRoutedSpec (Option Bool × CoinTossSimState) :=
  match s.simBit with
  | some b1 => pure (some b1, s)
  | none =>
    if s.aborted1 then pure (none, s)
    else match s.fcom with
      | .idle => pure (none, s)
      | .active b0 ph =>
        if !ph.recDelivered then pure (none, s)
        else do
          match ← pollFcoin with
          | some info =>
            if info.started1 then
              if (0 : Fin 2) ∈ C then match info.coin with
                | some c => let b1 := b0 ^^ c; return (some b1, { s with simBit := some b1 })
                | none => return (none, s)
              else
                let b1 ← ProbOracleComp.sample unifBool
                return (some b1, { s with simBit := some b1 })
            else return (none, s)
          | none => return (none, s)

/-- Unified straight-line simulator for the dummy adversary of `coinTossProtocol` against `fcoin`,
covering all four static corruption sets `C ⊆ Fin 2`. -/
@[expose] def coinTossSim : CoinTossSim := fun _ C => {
  State := CoinTossSimState, init := pure {}
  handle q s := match q with
    | .inl _ => pure (.inl none, s)
    | .inr (.inl .readBit) =>
      if (1 : Fin 2) ∈ C then pure (.inr (.inl (.bitMsg none)), s)
      else do let (mb, s₁) ← simEnsureReceiverBit C s; return (.inr (.inl (.bitMsg mb)), s₁)
    | .inr (.inl (.deliverBit b)) =>
      if (0 : Fin 2) ∈ C ∨ s.commDone ∨ s.aborted0 then pure (.inr (.inl .ack), s)
      else if (1 : Fin 2) ∈ C then do
        let s₁ := syncHonestCommitter (← pollFcoin) s
        match s₁.fcom with
        | .active _ ph => let _ ← queryNet (.inl (1, .toss)); simFinishOpen b ph s₁
        | .idle => return (.inr (.inl .ack), s₁)
      else do
        let (mb, s₁) ← simEnsureReceiverBit C s
        match mb, s₁.fcom with
        | some b', .active _ ph =>
          if b' = b then simFinishOpen b ph s₁ else return (.inr (.inl .ack), s₁)
        | _, _ => return (.inr (.inl .ack), s₁)
    | .inr (.inl .abort0) =>
      if (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C ∨ s.commDone ∨ s.aborted0 then
        pure (.inr (.inl .ack), s)
      else do
        let s₁ := syncHonestCommitter (← pollFcoin) s
        let _ ← queryNet (.inr .abort0); return (.inr (.inl .ack), { s₁ with aborted0 := true })
    | .inr (.inl .abort1) =>
      if (1 : Fin 2) ∈ C ∨ (0 : Fin 2) ∉ C ∨ s.aborted1 then pure (.inr (.inl .ack), s)
      else if match s.fcom with | .active _ ph => ph.openDelivered | .idle => false then
        pure (.inr (.inl .ack), s)
      else do
        let _ ← queryNet (.inr .abort1); return (.inr (.inl .ack), { s with aborted1 := true })
    | .inr (.inr (.inl (i, x))) =>
      if i ∉ C then pure (.inr (.inr (.inl none)), s)
      else if i = 0 then match x, s.fcom with
        | .commit b0, .idle =>
          let s₁ := { s with fcom := .committed b0 false }
          if (1 : Fin 2) ∈ C then pure (.inr (.inr (.inl none)), s₁)
          else do let _ ← queryNet (.inl (0, .toss)); return (.inr (.inr (.inl none)), s₁)
        | .openCom, .active b0 ph =>
          pure (.inr (.inr (.inl none)), { s with fcom := .active b0 { ph with opened := true } })
        | _, _ => pure (.inr (.inr (.inl none)), s)
      else match x with
        | .query => pure (.inr (.inr (.inl s.fcom.receiverView)), s)
        | _ => pure (.inr (.inr (.inl none)), s)
    | .inr (.inr (.inr .query)) =>
      if (0 : Fin 2) ∉ C ∧ s.fcom = .idle ∧ !s.aborted0 then do
        let s₁ := syncHonestCommitter (← pollFcoin) s
        return (.inr (.inr (.inr s₁.fcom.backdoorView)), s₁)
      else pure (.inr (.inr (.inr s.fcom.backdoorView)), s)
    | .inr (.inr (.inr .deliverCommit)) =>
      if (0 : Fin 2) ∉ C ∧ s.fcom = .idle ∧ !s.aborted0 then do
        let s₁ := syncHonestCommitter (← pollFcoin) s
        return (.inr (.inr (.inr none)), { s₁ with fcom := s₁.fcom.applyDeliverCommit })
      else pure (.inr (.inr (.inr none)), { s with fcom := s.fcom.applyDeliverCommit })
    | .inr (.inr (.inr .deliverOpen)) =>
      match s.fcom.applyDeliverOpen with
      | some fc' =>
        let s₁ := { s with fcom := fc' }
        if (1 : Fin 2) ∈ C then pure (.inr (.inr (.inr none)), s₁)
        else do let _ ← queryNet (.inr .deliver1); return (.inr (.inr (.inr none)), s₁)
      | none => pure (.inr (.inr (.inr none)), s) }

private theorem pollFcoin_qb : pollFcoin.IsQueryBounded 1 :=
  qb_add 1 0 (qb_q _) fun r => by cases r <;> exact qb_p
private theorem simFinishOpen_qb (b : Bool) (ph : CommitmentPhase) (s : CoinTossSimState) :
    (simFinishOpen b ph s).IsQueryBounded 2 :=
  qb_add 1 1 (qb_q _) fun _ => qb_add 1 0 pollFcoin_qb fun _ => qb_p
private theorem simEnsureReceiverBit_qb (C : Finset (Fin 2)) (s : CoinTossSimState) :
    (simEnsureReceiverBit C s).IsQueryBounded 2 := by
  dsimp only [simEnsureReceiverBit]; cases s.simBit with
  | some _ => exact qb_p
  | none => exact qb_ite qb_p (match s.fcom with
    | .idle => qb_p
    | .active _ _ => qb_ite qb_p (qb_add 1 1 pollFcoin_qb fun st => match st with
      | none => qb_p
      | some info => qb_ite (qb_ite (by cases info.coin <;> exact qb_p)
          (qb_add 1 0 qb_u fun _ => qb_p)) qb_p))

/-- `coinTossSim` makes at most 4 calls per activation across all states and corruption sets. -/
theorem coinTossSim_polyBounded : coinTossSim.PolyBounded 4 := fun _ C => by
  rw [Polynomial.eval_ofNat]; refine ⟨OracleComp.IsCostBounded.pure _ 4, fun q s => ?_⟩
  rcases q with _ | nq | ⟨_, x⟩ | bq <;> dsimp only [coinTossSim, StateT.run]
  · exact qb_p
  · cases nq with
    | readBit => exact qb_ite qb_p (qb_add 2 2 (simEnsureReceiverBit_qb C s) fun _ => qb_p)
    | deliverBit b => exact qb_ite qb_p (qb_ite
        (qb_add 1 3 pollFcoin_qb fun st => by cases (syncHonestCommitter st s).fcom with
          | idle => exact qb_p
          | active _ ph => exact qb_add 1 2 (qb_q _) fun _ => simFinishOpen_qb b ph _)
        (qb_add 2 2 (simEnsureReceiverBit_qb C s) fun ⟨mb, s₁⟩ => by
          rcases mb with _ | _ <;> rcases s₁.fcom with _ | ⟨_, ph⟩ <;>
            first | exact qb_ite (simFinishOpen_qb b ph _) qb_p | exact qb_p))
    | abort0 => exact qb_ite qb_p (qb_add 1 3 pollFcoin_qb fun _ =>
        qb_add 1 2 (qb_q _) fun _ => qb_p)
    | abort1 => exact qb_ite qb_p (qb_ite qb_p (qb_add 1 3 (qb_q _) fun _ => qb_p))
  · exact qb_ite qb_p (qb_ite (by cases x <;> cases s.fcom <;>
        first | exact qb_ite qb_p (qb_add 1 3 (qb_q _) fun _ => qb_p) | exact qb_p)
      (by cases x <;> exact qb_p))
  · cases bq with
    | query | deliverCommit => exact qb_ite (qb_add 1 3 pollFcoin_qb fun _ => qb_p) qb_p
    | deliverOpen => exact match s.fcom.applyDeliverOpen with
      | none => qb_p
      | some _ => qb_ite qb_p (qb_add 1 3 (qb_q _) fun _ => qb_p)

/-! ### Exact `PMF` simulation infrastructure -/

private abbrev ComSpec := partySpec 2 CommitmentInput CommitmentOutput
private abbrev FcomNQ := RoutedNetQ 2 CommitmentInput CommitmentBackdoor
private abbrev FcomNR := RoutedNetR CommitmentOutput (Option CommitmentOutput)
private abbrev CTQuery := (Fin 2 × CoinTossInput) ⊕ RoutedNetQ 2 CoinTossInput CoinTossFullNetQ
private abbrev CTSpec := execSpec 2 CoinTossInput CoinTossOutput
  (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ) (RoutedNetR CoinTossOutput CoinTossFullNetR)
private abbrev RealState := (CoinCommitterState × CoinReceiverState) × CommitmentState
private abbrev IdealState := CoinTossSimState × CoinTossState
private theorem f01 : (0 : Fin 2) ≠ 1 := by decide
private theorem f10 : (1 : Fin 2) ≠ 0 := by decide
private theorem fin2_ind {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1
private theorem xor_r (a b : Bool) : ((a ^^ b) ^^ b) = a := by cases a <;> cases b <;> rfl
private theorem xor_l (a b : Bool) : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> rfl
private theorem unif_xor {α : Type} (k : Bool) {f g : Bool → PMF α}
    (h : ∀ b, f (b ^^ k) = g b) : unifBool.eval.bind f = unifBool.eval.bind g :=
  (eval_unifBool_bind_xor k f).symm.trans (congrArg _ (funext h))
private theorem unif_xor_l {α : Type} (k : Bool) {f g : Bool → PMF α}
    (h : ∀ b, f (k ^^ b) = g b) : unifBool.eval.bind f = unifBool.eval.bind g :=
  (eval_unifBool_bind_xor_left k f).symm.trans (congrArg _ (funext h))

private noncomputable def runFcom {α : Type} (C : Finset (Fin 2))
    (p : ProbOracleComp ComSpec α) (sf : CommitmentState) : PMF (α × CommitmentState) :=
  Machine.closeEval ((corruptRouter C (fcom.toProtocol 0 C)).runFrom (liftParty p) sf)

/-- Evaluate a simulator network program against `fcoin` behind static corruption routing `C`. -/
noncomputable def runFcoin {α : Type} (C : Finset (Fin 2))
    (p : ProbOracleComp FcoinRoutedSpec α) (sf : CoinTossState) : PMF (α × CoinTossState) :=
  Machine.closeEval ((corruptRouter C (fcoin.toProtocol 0 C)).runFrom (liftNet p) sf)

private noncomputable def realStep (C : Finset (Fin 2)) (q : CTQuery) (s : RealState) :
    PMF (CTSpec q × RealState) :=
  Machine.closeEval (((corruptRouter C (coinTossProtocol 0 C)).handle q).run s)

/-- One-step `PMF` kernel of the ideal execution `(fcoin, coinTossSim)` for static corruption set
`C ⊆ Fin 2`. -/
noncomputable def coinTossIdealStep (C : Finset (Fin 2))
    (q : (Fin 2 × CoinTossInput) ⊕ RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
    (s : CoinTossSimState × CoinTossState) :
    PMF (execSpec 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
      (RoutedNetR CoinTossOutput CoinTossFullNetR) q × (CoinTossSimState × CoinTossState)) :=
  Machine.closeEval (((execMachine fcoin.toProtocol coinTossSim 0 C).handle q).run s)

private theorem runFcom_pure {α : Type} (C a sf) :
    runFcom (α := α) C (pure a) sf = PMF.pure (a, sf) := rfl
private theorem runFcom_bind {α β : Type} (C p) (k : α → ProbOracleComp ComSpec β) (sf) :
    runFcom C (p >>= k) sf = (runFcom C p sf).bind fun x => runFcom C (k x.1) x.2 := by
  unfold runFcom; rw [liftParty, OracleComp.interpret_bind]
  erw [Machine.runFrom_bind, Machine.closeEval_bind]; rfl
private theorem runFcom_sample {α : Type} (C) (p : ProbComp α) (sf) :
    runFcom C (ProbOracleComp.sample p) sf = p.eval.map (·, sf) := by
  have hs : liftParty (NetQ := FcomNQ) (NetR := FcomNR)
      (ProbOracleComp.sample (spec := ComSpec) p) = ProbOracleComp.sample p := by
    simp only [liftParty, ProbOracleComp.interpret_sample]
    exact (OracleComp.substitute_eq_interpret _ _).symm
  unfold runFcom; rw [hs]; erw [Machine.runFrom_sample, Machine.closeEval_map,
    Machine.closeEval_sample]; rfl
private theorem runFcom_query (C i x sf) : runFcom C (ProbOracleComp.query (i, x)) sf =
    if i ∈ C then PMF.pure (none, sf) else ((fcom.onInput i x).run sf).eval := by
  have hq : liftParty (NetQ := FcomNQ) (NetR := FcomNR)
      (ProbOracleComp.query (spec := ComSpec) (i, x)) = queryParty i x :=
    OracleComp.interpret_query _ _
  unfold runFcom; rw [hq]; erw [Machine.runFrom_query]; by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, corruptRouter_handle_inl_of_mem C _ hi]; rfl
  · simp only [hi, ↓reduceIte, corruptRouter_handle_inl_of_notMem C _ hi]
    exact Machine.closeEval_sample _
/-- Evaluating a pure value under `runFcoin` leaves `fcoin`'s state unchanged. -/
theorem runFcoin_pure {α : Type} (C : Finset (Fin 2)) (a : α) (sf : CoinTossState) :
    runFcoin (α := α) C (pure a) sf = PMF.pure (a, sf) := by
  unfold runFcoin; rfl

/-- Evaluating a bind under `runFcoin` sequences state transitions across `PMF.bind`. -/
theorem runFcoin_bind {α β : Type} (C : Finset (Fin 2)) (p : ProbOracleComp FcoinRoutedSpec α)
    (k : α → ProbOracleComp FcoinRoutedSpec β) (sf : CoinTossState) :
    runFcoin C (p >>= k) sf = (runFcoin C p sf).bind fun x => runFcoin C (k x.1) x.2 := by
  unfold runFcoin; rw [liftNet, Machine.liftRightProgram_bind]
  erw [Machine.runFrom_bind, Machine.closeEval_bind]; rfl

/-- Evaluating a private random sample under `runFcoin` maps over its `PMF` without changing
`sf`. -/
theorem runFcoin_sample {α : Type} (C : Finset (Fin 2)) (p : ProbComp α) (sf : CoinTossState) :
    runFcoin C (ProbOracleComp.sample p) sf = p.eval.map (·, sf) := by
  unfold runFcoin; rw [liftNet, Machine.liftRightProgram_sample]
  erw [Machine.runFrom_sample, Machine.closeEval_map, Machine.closeEval_sample]; rfl

/-- Evaluating a routed party-input query under `runFcoin` invokes `fcoin.onInput` iff `i ∈ C`. -/
theorem runFcoin_q_inl (C : Finset (Fin 2)) (i : Fin 2) (x : CoinTossInput) (sf : CoinTossState) :
    runFcoin C (queryNet (.inl (i, x))) sf =
      if i ∈ C then ((fcoin.onInput i x).run sf).eval.map (fun ⟨r, sf'⟩ => (.inl r, sf'))
      else PMF.pure (.inl none, sf) := by
  unfold runFcoin; rw [liftNet, Machine.liftRightProgram_query]; erw [Machine.runFrom_query]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, corruptRouter_handle_inr_inl_of_mem C _ hi]
    erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_sample]; rfl
  · simp only [hi, ↓reduceIte, corruptRouter_handle_inr_inl_of_notMem C _ hi]; rfl

/-- Evaluating a backdoor query under `runFcoin` invokes `fcoin.onBackdoor`. -/
theorem runFcoin_q_inr (C : Finset (Fin 2)) (bq : CoinTossBackdoor) (sf : CoinTossState) :
    runFcoin C (queryNet (.inr bq)) sf =
      ((fcoin.onBackdoor bq).run sf).eval.map (fun ⟨r, sf'⟩ => (.inr r, sf')) := by
  unfold runFcoin; rw [liftNet, Machine.liftRightProgram_query]; erw [Machine.runFrom_query]
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_sample]; rfl
private theorem runFcoin_poll (C sf) : runFcoin C pollFcoin sf = PMF.pure (some ⟨sf.started0,
    sf.started1, if sf.corrupt0 || sf.deliv0 then sf.coin else none⟩, sf) := by
  simp only [pollFcoin, runFcoin_bind, runFcoin_q_inr, fcoin, StateT.run, ProbComp.eval_pure,
    PMF.pure_map, PMF.pure_bind, runFcoin_pure]
private theorem realStep_inl (C i x sh sf) : realStep C (.inl (i, x)) (sh, sf) =
    if i ∈ C then PMF.pure (none, sh, sf) else
      (runFcom C (((coinTossHybrid 0 C).handle (.inl (i, x))).run sh) sf).map
        fun ⟨⟨r, sh'⟩, sf'⟩ => (r, sh', sf') := by
  unfold realStep; by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, corruptRouter_handle_inl_of_mem C _ hi]; rfl
  · simp only [hi, ↓reduceIte, corruptRouter_handle_inl_of_notMem C _ hi]
    erw [Machine.closeEval_map]; rfl
private theorem realStep_inr_inl (C i x s) :
    realStep C (.inr (.inl (i, x))) s = PMF.pure (.inl none, s) := by
  rcases s with ⟨sh, sf⟩; unfold realStep; by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
    erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_map]
    have hhyb : ((coinTossHybrid 0 C).handle (.inl (i, x))).run sh = pure (none, sh) := by
      induction i using fin2_ind <;> simp only [coinTossHybrid, StateT.run, hi, f10, ↓reduceIte]
    change ((runFcom C (((coinTossHybrid 0 C).handle (.inl (i, x))).run sh) sf).map
      (Equiv.prodAssoc _ _ _)).map (fun p => (Sum.inl p.1, p.2)) = _
    rw [hhyb]; erw [runFcom_pure, PMF.pure_map, PMF.pure_map]; rfl
  · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]; rfl
private theorem realStep_net (C nq sh sf) : realStep C (.inr (.inr (.inl nq))) (sh, sf) =
    (runFcom C (((coinTossHybrid 0 C).handle (.inr nq)).run sh) sf).map
      fun ⟨⟨r, sh'⟩, sf'⟩ => (.inr (.inl r), sh', sf') := by
  unfold realStep; rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_map]
  have h : ((hybridWrap (NQ := FcomNQ) (NR := FcomNR) (coinTossHybrid 0 C)).handle
      (.inr (.inl nq))).run sh = (fun p => (Sum.inl p.1, p.2)) <$>
        liftParty (((coinTossHybrid 0 C).handle (.inr nq)).run sh) :=
    (congrArg liftParty (StateT.run_map _ _ _)).trans (liftParty_map _ _)
  change PMF.map _ (PMF.map _ (Machine.closeEval ((corruptRouter C (fcom.toProtocol 0 C)).runFrom
    (((hybridWrap (NQ := FcomNQ) (NR := FcomNR) (coinTossHybrid 0 C)).handle
      (.inr (.inl nq))).run sh) sf))) = _
  rw [h]; erw [Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp, PMF.map_comp]; rfl
private theorem realStep_sub_p (C i x sh sf) :
    realStep C (.inr (.inr (.inr (.inl (i, x))))) (sh, sf) = if i ∈ C then
      ((fcom.onInput i x).run sf).eval.map fun ⟨r, sf'⟩ => (.inr (.inr (.inl r)), sh, sf')
    else PMF.pure (.inr (.inr (.inl none)), sh, sf) := by
  unfold realStep; rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_map, StateT.run_lift,
    bind_pure_comp, Functor.map_map, Machine.runFrom_map, Machine.runFrom_query]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, corruptRouter_handle_inr_inl_of_mem C _ hi]
    erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_map, Machine.closeEval_sample,
      PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  · simp only [hi, ↓reduceIte, corruptRouter_handle_inr_inl_of_notMem C _ hi]
    erw [StateT.run_pure, Machine.closeEval_map, Machine.closeEval_pure, PMF.pure_map,
      PMF.pure_map, PMF.pure_map]; rfl
private theorem realStep_sub_b (C bq sh sf) :
    realStep C (.inr (.inr (.inr (.inr bq)))) (sh, sf) =
      ((fcom.onBackdoor bq).run sf).eval.map fun ⟨r, sf'⟩ => (.inr (.inr (.inr r)), sh, sf') := by
  unfold realStep; rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_map, StateT.run_lift,
    bind_pure_comp, Functor.map_map, Machine.runFrom_map, Machine.runFrom_query,
    corruptRouter_handle_inr_inr, StateT.run_map, Machine.closeEval_map, Machine.closeEval_map,
    Machine.closeEval_sample, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
/-- Party-port transition of `coinTossIdealStep`. -/
theorem coinTossIdealStep_inl (C : Finset (Fin 2)) (i : Fin 2) (x : CoinTossInput)
    (ss : CoinTossSimState) (sf : CoinTossState) :
    coinTossIdealStep C (.inl (i, x)) (ss, sf) =
      if i ∈ C then PMF.pure (none, ss, sf)
      else ((fcoin.onInput i x).run sf).eval.map fun ⟨r, sf'⟩ => (r, ss, sf') := by
  unfold coinTossIdealStep; by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, execMachine_handle_inl_of_mem _ _ _ _ hi]; rfl
  · simp only [hi, ↓reduceIte]
    erw [execMachine_handle_inl_of_notMem fcoin.toProtocol coinTossSim 0 C hi,
      Machine.closeEval_map, Machine.closeEval_sample]; rfl

private theorem coinTossIdealStep_inr_inl (C i x s) :
    coinTossIdealStep C (.inr (.inl (i, x))) s = PMF.pure (.inl none, s) := by
  rcases s with ⟨_, _⟩; unfold coinTossIdealStep
  erw [execMachine_handle_inr, Machine.closeEval_map,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl

/-- Adversary network-port transition of `coinTossIdealStep`, stepping `coinTossSim`'s handler
through `runFcoin`. -/
theorem coinTossIdealStep_inr_inr (C : Finset (Fin 2)) (q : CoinTossFullNetQ)
    (ss : CoinTossSimState) (sf : CoinTossState) :
    coinTossIdealStep C (.inr (.inr q)) (ss, sf) =
      (runFcoin C (((coinTossSim 0 C).handle (.inr q)).run ss) sf).map
        fun ⟨⟨r, ss'⟩, sf'⟩ => (r, ss', sf') := Machine.closeEval_map _ _

private theorem closeEval_runFrom_eq_runWith {ιE α : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (prog : ProbOracleComp E α) (s : M.State) :
    Machine.closeEval (M.runFrom prog s) =
      ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st)) prog s := by
  rw [ProbOracleComp.runWith_eq_run_interpret]
  induction prog using OracleComp.induction generalizing s with
  | pure _ => rfl
  | query_bind q _ ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind, OracleComp.run_interpret_bind,
      Machine.closeEval_bind, OracleComp.run_interpret_query]
    rcases q with k | _
    · rw [Machine.runFrom_call]
      change (Machine.closeEval ((StateT.lift (ProbOracleComp.sample
        (ProbComp.unifFin k))).run s)).bind _ = ((ProbComp.unifOracle k).map (·, s)).bind _
      simp only [StateT.run_lift, bind_pure_comp, Machine.closeEval_map, Machine.closeEval_sample,
        ProbComp.eval_unifFin, ProbComp.unifOracle, PMF.bind_map, Function.comp_def]
      exact congrArg _ (funext fun a => ih a s)
    · erw [Machine.runFrom_query]; exact congrArg _ (funext fun x => ih x.1 x.2)
private theorem eval_run_pure {ιE α : Type} {E : ιE → Type} (M : Machine OracleSpec.empty E)
    (s₀ : M.State) (hi : M.init.eval = PMF.pure s₀) (prog : ProbOracleComp E α) :
    (M.run prog).eval = (ProbOracleComp.runWith
      (fun q st => Machine.closeEval ((M.handle q).run st)) prog s₀).map Prod.fst := by
  change Machine.closeEval (M.link prog) = _
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map,
    hi, PMF.pure_bind, closeEval_runFrom_eq_runWith]
private theorem fst_eq_sim {Q α S₁ S₂ : Type} {spec : Q → Type}
    {o₁ : (q : Q) → S₁ → PMF (spec q × S₁)} {o₂ : (q : Q) → S₂ → PMF (spec q × S₂)}
    (rel : S₁ → PMF S₂) {s₁ : S₁} {s₂ : S₂} (hi : rel s₁ = PMF.pure s₂)
    (hst : ∀ q s, (o₁ q s).bind (fun p => (rel p.2).map (p.1, ·)) = (rel s).bind (o₂ q))
    (prog : ProbOracleComp spec α) : (ProbOracleComp.runWith o₁ prog s₁).map Prod.fst =
      (ProbOracleComp.runWith o₂ prog s₂).map Prod.fst := by
  have h := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_simulation_of_invariant o₁ o₂ rel
    (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun q s _ => hst q s) prog s₁ trivial)
  rw [hi, PMF.pure_bind, PMF.map_bind] at h; simp only [PMF.map_comp, Function.comp_def] at h
  exact (congrArg (PMF.bind _) (funext fun a : α × S₁ => PMF.map_const (rel a.2) a.1)).symm.trans h
private theorem fst_eq_span {Q α S₁ S₂ I : Type} {spec : Q → Type}
    {o₁ : (q : Q) → S₁ → PMF (spec q × S₁)} {o₂ : (q : Q) → S₂ → PMF (spec q × S₂)}
    (r₁ : I → PMF S₁) (r₂ : I → PMF S₂) {i₀ : I} {s₁ : S₁} {s₂ : S₂}
    (hi₁ : r₁ i₀ = PMF.pure s₁) (hi₂ : r₂ i₀ = PMF.pure s₂)
    (h : ∀ q i, ∃ d : PMF (spec q × I),
      d.bind (fun p => (r₁ p.2).map (p.1, ·)) = (r₁ i).bind (o₁ q) ∧
      d.bind (fun p => (r₂ p.2).map (p.1, ·)) = (r₂ i).bind (o₂ q))
    (prog : ProbOracleComp spec α) : (ProbOracleComp.runWith o₁ prog s₁).map Prod.fst =
      (ProbOracleComp.runWith o₂ prog s₂).map Prod.fst := by
  choose step h1 h2 using h
  exact (fst_eq_sim r₁ hi₁ h1 prog).symm.trans (fst_eq_sim r₂ hi₂ h2 prog)
private theorem finset_fin2_cases (C : Finset (Fin 2)) :
    C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C
  · right; right; right; ext i; induction i using fin2_ind <;> simp [h0, h1]
  · right; left; ext i; induction i using fin2_ind <;> simp [h0, h1]
  · right; right; left; ext i; induction i using fin2_ind <;> simp [h0, h1]
  · left; ext i; induction i using fin2_ind <;> simp [h0, h1]

local macro "sred" : tactic =>
  `(tactic| simp only [realStep_inl, realStep_inr_inl, realStep_net, realStep_sub_p, realStep_sub_b,
    coinTossIdealStep_inl, coinTossIdealStep_inr_inl, coinTossIdealStep_inr_inr,
    runFcom_pure, runFcom_bind,
    runFcom_sample, runFcom_query, runFcoin_pure, runFcoin_bind, runFcoin_sample, runFcoin_q_inl,
    runFcoin_q_inr, runFcoin_poll, coinTossHybrid, coinTossSim, ensureReceiverBit,
    simEnsureReceiverBit, simFinishOpen, syncHonestCommitter,
    CommitmentState.backdoorView, CommitmentState.receiverView,
    CommitmentState.applyDeliverCommit, CommitmentState.applyDeliverOpen,
    fcom, fcoin, StateT.run, CommitmentState.committed, ProbComp.eval_pure,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.map, PMF.pure_bind, PMF.bind_pure, PMF.bind_bind,
    PMF.bind_const, Function.comp_def, f01, f10, ite_self, xor_l, Bool.false_eq_true, Bool.not_true,
    Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_true,
    Bool.or_false, Bool.true_or, Bool.false_or, Option.bind_some, Option.bind_none,
    Option.getD_some, Option.getD_none, Option.map_some, Option.map_none, Option.isNone_some,
    Option.isNone_none, reduceCtorEq, Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert,
    not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, true_and, and_true,
    false_and, and_false, ↓reduceIte])

/-! ### Four exact corruption cases (`{0, 1}`, `{1}`, `{0}`, `∅`) -/

private theorem run_C01 (prog : ProbOracleComp CTSpec Bool) :
    (ProbOracleComp.runWith (realStep {0, 1}) prog ((.idle, {}), .idle)).map Prod.fst =
      (ProbOracleComp.runWith (coinTossIdealStep {0, 1}) prog
        ({}, { corrupt0 := true, corrupt1 := true })).map Prod.fst := by
  refine fst_eq_span (I := CommitmentState)
    (fun sf => PMF.pure (((.idle, {}), sf) : RealState))
    (fun sf => PMF.pure (({ fcom := sf }, { corrupt0 := true, corrupt1 := true }) : IdealState))
    (i₀ := .idle) rfl rfl (fun q sf => ?_) prog
  rcases q with ⟨i, _⟩ | ⟨_, _⟩ | nq | ⟨i, x⟩ | bq <;> (try induction i using fin2_ind) <;>
    (try cases x) <;> (try cases nq) <;> (try cases bq) <;>
    rcases sf with _ | ⟨_, ⟨_ | _, _ | _, _ | _⟩⟩ <;>
    (refine ⟨PMF.pure (?_, ?_), ?_, ?_⟩; rotate_left 2; (focus (sred; rfl)); sred)

private inductive StC1 | idle (ab : Bool) | s0 (ab : Bool) | com (rd ab : Bool)
  | done (b0 c rd od : Bool)
private noncomputable def rC1R : StC1 → PMF RealState
  | .idle ab => PMF.pure ((if ab then .abortedIdle else .idle, {}), .idle)
  | .s0 true => PMF.pure ((.aborted, {}), .idle)
  | .s0 false => unifBool.eval.map fun b0 => ((.committed b0, {}), .committed b0 false)
  | .com rd ab => unifBool.eval.map fun b0 =>
      ((if ab then .aborted else .committed b0, {}), .committed b0 rd)
  | .done b0 c rd od => PMF.pure ((.done b0 c, {}), .active b0 ⟨true, rd, od⟩)
private def mkC1I : StC1 → IdealState
  | .idle ab => ({ aborted0 := ab }, { corrupt1 := true, aborted0 := ab })
  | .s0 ab => ({ aborted0 := ab }, { corrupt1 := true, started0 := true, aborted0 := ab })
  | .com rd ab => ({ fcom := .committed false rd, aborted0 := ab },
      { corrupt1 := true, started0 := true, aborted0 := ab })
  | .done b0 c rd od => ({ fcom := .active b0 ⟨true, rd, od⟩, commDone := true },
      { corrupt1 := true, started0 := true, started1 := true, coin := some c, deliv0 := true })
private def nxC1 : CTQuery → StC1 → StC1
  | .inl (0, .toss), .idle ab => .s0 ab
  | .inr (.inr (.inl .abort0)), .idle _ => .idle true
  | .inr (.inr (.inl .abort0)), .s0 false => .com false true
  | .inr (.inr (.inl .abort0)), .com rd _ => .com rd true
  | .inr (.inr (.inr (.inr .query))), .s0 false => .com false false
  | .inr (.inr (.inr (.inr .deliverCommit))), .s0 false => .com true false
  | .inr (.inr (.inr (.inr .deliverCommit))), .com _ ab => .com true ab
  | .inr (.inr (.inr (.inr .deliverCommit))), .done b0 c _ od => .done b0 c true od
  | .inr (.inr (.inr (.inr .deliverOpen))), .done b0 c true _ => .done b0 c true true
  | _, s => s

private theorem run_C1 (prog : ProbOracleComp CTSpec Bool) :
    (ProbOracleComp.runWith (realStep {1}) prog ((.idle, {}), .idle)).map Prod.fst =
      (ProbOracleComp.runWith (coinTossIdealStep {1}) prog ({}, { corrupt1 := true })).map
        Prod.fst := by
  refine fst_eq_span rC1R (fun s => PMF.pure (mkC1I s)) (i₀ := .idle false) rfl rfl ?_ prog
  rintro q s; let j : StC1 := nxC1 q s
  rcases q with ⟨i, x⟩ | ⟨_, _⟩ | nq | ⟨i, x⟩ | bq
  · induction i using fin2_ind <;> cases x <;>
      rcases s with (_ | _) | (_ | _) | ⟨_, _ | _⟩ | _
    all_goals
      refine ⟨PMF.pure (?_, j), ?_, ?_⟩; rotate_left 1
      · simp only [j, nxC1, rC1R]; sred; rfl
      · simp only [j, nxC1, mkC1I]; sred
  · rcases s with (_ | _) | (_ | _) | ⟨_, _ | _⟩ | _
    all_goals exact ⟨PMF.pure (.inl none, j), by simp only [j, nxC1, rC1R]; sred,
      by simp only [j, nxC1, mkC1I]; sred⟩
  · cases nq <;> rcases s with (_ | _) | (_ | _) | ⟨rd, _ | _⟩ | _
    case deliverBit.s0.false b =>
      exact ⟨unifBool.eval.map fun b0 => (.inr (.inl .ack), .done b0 (b0 ^^ b) false false),
        by simp only [rC1R]; sred,
        by simp only [mkC1I]; sred; exact (unif_xor b fun _ => by simp only [xor_r]).symm⟩
    case deliverBit.com.false b =>
      exact ⟨unifBool.eval.map fun b0 => (.inr (.inl .ack), .done b0 (b0 ^^ b) rd false),
        by simp only [rC1R]; sred,
        by simp only [mkC1I]; sred; exact (unif_xor b fun _ => by simp only [xor_r]).symm⟩
    all_goals
      refine ⟨PMF.pure (?_, j), ?_, ?_⟩; rotate_left 1
      · simp only [j, nxC1, rC1R]; sred; rfl
      · simp only [j, nxC1, mkC1I]; sred
  · induction i using fin2_ind
    · rcases s with (_ | _) | (_ | _) | ⟨_, _ | _⟩ | _
      all_goals exact ⟨PMF.pure (.inr (.inr (.inl none)), j), by simp only [j, nxC1, rC1R]; sred,
        by simp only [j, nxC1, mkC1I]; sred⟩
    · cases x with
      | commit _ | openCom =>
        rcases s with (_ | _) | (_ | _) | ⟨_, _ | _⟩ | _
        all_goals exact ⟨PMF.pure (.inr (.inr (.inl none)), j), by simp only [j, nxC1, rC1R]; sred,
          by simp only [j, nxC1, mkC1I]; sred⟩
      | query =>
        rcases s with (_ | _) | (_ | _) | ⟨_ | _, _ | _⟩ | ⟨_, _, _ | _, _ | _⟩
        all_goals
          refine ⟨PMF.pure (?_, j), ?_, ?_⟩; rotate_left 1
          · simp only [j, nxC1, rC1R]; sred; rfl
          · simp only [j, nxC1, mkC1I]; sred
  · cases bq <;> rcases s with (_ | _) | (_ | _) | ⟨_, _ | _⟩ | ⟨_, _, _ | _, _⟩
    all_goals
      refine ⟨PMF.pure (?_, j), ?_, ?_⟩; rotate_left 1
      · simp only [j, nxC1, rC1R]; sred; rfl
      · simp only [j, nxC1, mkC1I]; sred

private inductive StC0R | idle (s1 ab : Bool) | noRd (b0 op s1 ab : Bool)
  | rd (b0 op s1 ab : Bool) | rdB (b0 op b1 ab : Bool) | od (b0 s1 ab : Bool)
  | odB (b0 b1 ab : Bool)
private inductive StC0I | idle (s1 ab : Bool) | noRd0 (b0 op ab : Bool) | rd0 (b0 op ab : Bool)
  | od0 (b0 ab : Bool) | noRd1 (b0 c op ab : Bool) | rd1 (b0 c op ab vis : Bool)
  | od1 (b0 c ab vis : Bool)
private def mkC0R : StC0R → RealState
  | .idle s1 ab => ((.idle, ⟨s1, none, ab⟩), .idle)
  | .noRd b0 op s1 ab => ((.idle, ⟨s1, none, ab⟩), .active b0 ⟨op, false, false⟩)
  | .rd b0 op s1 ab => ((.idle, ⟨s1, none, ab⟩), .active b0 ⟨op, true, false⟩)
  | .rdB b0 op b1 ab => ((.idle, ⟨true, some b1, ab⟩), .active b0 ⟨op, true, false⟩)
  | .od b0 s1 ab => ((.idle, ⟨s1, none, ab⟩), .active b0 ⟨true, true, true⟩)
  | .odB b0 b1 ab => ((.idle, ⟨true, some b1, ab⟩), .active b0 ⟨true, true, true⟩)
private def mkC0I : StC0I → IdealState
  | .idle s1 ab => (⟨.idle, none, false, false, ab⟩,
      ⟨true, false, false, s1, none, false, false, false, ab⟩)
  | .noRd0 b0 op ab => (⟨.active b0 ⟨op, false, false⟩, none, false, false, ab⟩,
      ⟨true, false, true, false, none, false, false, false, ab⟩)
  | .rd0 b0 op ab => (⟨.active b0 ⟨op, true, false⟩, none, false, false, ab⟩,
      ⟨true, false, true, false, none, false, false, false, ab⟩)
  | .od0 b0 ab => (⟨.active b0 ⟨true, true, true⟩, none, false, false, ab⟩,
      ⟨true, false, true, false, none, false, !ab, false, ab⟩)
  | .noRd1 b0 c op ab => (⟨.active b0 ⟨op, false, false⟩, none, false, false, ab⟩,
      ⟨true, false, true, true, some c, false, false, false, ab⟩)
  | .rd1 b0 c op ab vis =>
      (⟨.active b0 ⟨op, true, false⟩, if vis then some (b0 ^^ c) else none, false, false, ab⟩,
        ⟨true, false, true, true, some c, false, false, false, ab⟩)
  | .od1 b0 c ab vis =>
      (⟨.active b0 ⟨true, true, true⟩, if vis then some (b0 ^^ c) else none, false, false, ab⟩,
        ⟨true, false, true, true, some c, false, !ab, false, ab⟩)
private def normC0 : IdealState → IdealState
  | (ss, sf) => match ss.fcom, sf.coin with
    | .active b0 ph, some c =>
      if ph.openDelivered && sf.started1 && !sf.aborted1 then
        ({ ss with simBit := some (b0 ^^ c) }, sf) else (ss, sf)
    | _, _ => (ss, sf)
private noncomputable def stepC0 (q : CTQuery) (s : IdealState) : PMF (CTSpec q × IdealState) :=
  (coinTossIdealStep {0} q s).map fun (r, s') => (r, normC0 s')
private theorem stepC0_eq (q : CTQuery) :
    stepC0 q = fun t => (coinTossIdealStep {0} q t).map fun (r, t') => (r, normC0 t') := rfl
private noncomputable def rC0I : StC0R → PMF IdealState
  | .idle s1 ab => PMF.pure (mkC0I (.idle s1 ab))
  | .noRd b0 op false ab => PMF.pure (mkC0I (.noRd0 b0 op ab))
  | .noRd b0 op true ab => unifBool.eval.map fun c => mkC0I (.noRd1 b0 c op ab)
  | .rd b0 op false ab => PMF.pure (mkC0I (.rd0 b0 op ab))
  | .rd b0 op true ab => unifBool.eval.map fun c => mkC0I (.rd1 b0 c op ab false)
  | .rdB b0 op b1 ab => PMF.pure (mkC0I (.rd1 b0 (b0 ^^ b1) op ab true))
  | .od b0 false ab => PMF.pure (mkC0I (.od0 b0 ab))
  | .od b0 true ab => unifBool.eval.map fun c => mkC0I (.od1 b0 c ab (!ab))
  | .odB b0 b1 ab => PMF.pure (mkC0I (.od1 b0 (b0 ^^ b1) ab true))
private def nxC0I : CTQuery → StC0I → StC0I
  | .inl (1, .toss), .idle _ ab => .idle true ab
  | .inr (.inr (.inl .readBit)), .rd1 b0 c op false false => .rd1 b0 c op false true
  | .inr (.inr (.inl .readBit)), .od1 b0 c false false => .od1 b0 c false true
  | .inr (.inr (.inl .abort1)), .idle s1 _ => .idle s1 true
  | .inr (.inr (.inl .abort1)), .noRd0 b0 op _ => .noRd0 b0 op true
  | .inr (.inr (.inl .abort1)), .rd0 b0 op _ => .rd0 b0 op true
  | .inr (.inr (.inl .abort1)), .noRd1 b0 c op _ => .noRd1 b0 c op true
  | .inr (.inr (.inl .abort1)), .rd1 b0 c op _ vis => .rd1 b0 c op true vis
  | .inr (.inr (.inr (.inl (0, .commit b0)))), .idle false ab => .noRd0 b0 false ab
  | .inr (.inr (.inr (.inl (0, .openCom)))), .noRd0 b0 _ ab => .noRd0 b0 true ab
  | .inr (.inr (.inr (.inl (0, .openCom)))), .rd0 b0 _ ab => .rd0 b0 true ab
  | .inr (.inr (.inr (.inl (0, .openCom)))), .noRd1 b0 c _ ab => .noRd1 b0 c true ab
  | .inr (.inr (.inr (.inl (0, .openCom)))), .rd1 b0 c _ ab vis => .rd1 b0 c true ab vis
  | .inr (.inr (.inr (.inr .deliverCommit))), .noRd0 b0 op ab => .rd0 b0 op ab
  | .inr (.inr (.inr (.inr .deliverCommit))), .noRd1 b0 c op ab => .rd1 b0 c op ab false
  | .inr (.inr (.inr (.inr .deliverOpen))), .rd0 b0 true ab => .od0 b0 ab
  | .inr (.inr (.inr (.inr .deliverOpen))), .rd1 b0 c true ab vis => .od1 b0 c ab vis
  | _, s => s
private def nxC0R : CTQuery → StC0R → StC0R
  | .inl (1, .toss), .idle _ ab => .idle true ab
  | .inl (1, .toss), .noRd b0 op _ ab => .noRd b0 op true ab
  | .inl (1, .toss), .rd b0 op _ ab => .rd b0 op true ab
  | .inl (1, .toss), .od b0 _ ab => .od b0 true ab
  | .inr (.inr (.inl .abort1)), .idle s1 _ => .idle s1 true
  | .inr (.inr (.inl .abort1)), .noRd b0 op s1 _ => .noRd b0 op s1 true
  | .inr (.inr (.inl .abort1)), .rd b0 op s1 _ => .rd b0 op s1 true
  | .inr (.inr (.inl .abort1)), .rdB b0 op b1 _ => .rdB b0 op b1 true
  | .inr (.inr (.inr (.inl (0, .commit b0)))), .idle s1 ab => .noRd b0 false s1 ab
  | .inr (.inr (.inr (.inl (0, .openCom)))), .noRd b0 _ s1 ab => .noRd b0 true s1 ab
  | .inr (.inr (.inr (.inl (0, .openCom)))), .rd b0 _ s1 ab => .rd b0 true s1 ab
  | .inr (.inr (.inr (.inl (0, .openCom)))), .rdB b0 _ b1 ab => .rdB b0 true b1 ab
  | .inr (.inr (.inr (.inr .deliverCommit))), .noRd b0 op s1 ab => .rd b0 op s1 ab
  | .inr (.inr (.inr (.inr .deliverOpen))), .rd b0 true s1 ab => .od b0 s1 ab
  | .inr (.inr (.inr (.inr .deliverOpen))), .rdB b0 true b1 ab => .odB b0 b1 ab
  | _, s => s

private theorem norm_pure {q : CTQuery} {s j : StC0I} (r : CTSpec q)
    (hn : normC0 (mkC0I s) = mkC0I s)
    (h : coinTossIdealStep {0} q (mkC0I s) = PMF.pure (r, mkC0I j)) :
    ∃ d : PMF (CTSpec q × StC0I),
      d.bind (fun p => (PMF.pure (mkC0I p.2)).map (p.1, ·)) =
        (PMF.pure (mkC0I s)).bind (coinTossIdealStep {0} q) ∧
      d.bind (fun p => (PMF.pure (normC0 (mkC0I p.2))).map (p.1, ·)) =
        (PMF.pure (normC0 (mkC0I s))).bind (stepC0 q) :=
  ⟨PMF.pure (r, j), by simp only [PMF.pure_bind, PMF.pure_map, h],
    by simp only [PMF.pure_bind, PMF.pure_map, hn, stepC0_eq, h]⟩

private theorem norm_unif {q : CTQuery} {s : StC0I} (f : Bool → CTSpec q × StC0I)
    (hn : normC0 (mkC0I s) = mkC0I s)
    (h : coinTossIdealStep {0} q (mkC0I s) =
      unifBool.eval.bind fun b => PMF.pure ((f b).1, mkC0I (f b).2)) :
    ∃ d : PMF (CTSpec q × StC0I),
      d.bind (fun p => (PMF.pure (mkC0I p.2)).map (p.1, ·)) =
        (PMF.pure (mkC0I s)).bind (coinTossIdealStep {0} q) ∧
      d.bind (fun p => (PMF.pure (normC0 (mkC0I p.2))).map (p.1, ·)) =
        (PMF.pure (normC0 (mkC0I s))).bind (stepC0 q) :=
  ⟨unifBool.eval.map f,
    by rw [PMF.pure_bind, h, PMF.bind_map]; simp only [Function.comp_def, PMF.pure_map],
    by rw [hn, PMF.pure_bind, stepC0, h, PMF.bind_map, PMF.map_bind]
       simp only [Function.comp_def, PMF.pure_map]⟩

private theorem step_C0_norm_od (q : CTQuery) (b0 c : Bool) :
    ∃ d : PMF (CTSpec q × StC0I),
      d.bind (fun p => (PMF.pure (mkC0I p.2)).map (p.1, ·)) =
        (PMF.pure (mkC0I (.od1 b0 c false false))).bind (coinTossIdealStep {0} q) ∧
      d.bind (fun p => (PMF.pure (normC0 (mkC0I p.2))).map (p.1, ·)) =
        (PMF.pure (normC0 (mkC0I (.od1 b0 c false false)))).bind (stepC0 q) := by
  let j : StC0I := nxC0I q (.od1 b0 c false false)
  rcases q with ⟨i, x⟩ | ⟨_, _⟩ | nq | ⟨i, x⟩ | bq <;> (try induction i using fin2_ind) <;>
    (try cases x) <;> (try cases nq) <;> (try cases bq)
  all_goals
    refine ⟨PMF.pure (?_, j), ?_, ?_⟩; rotate_left 1
    · simp only [j, nxC0I, mkC0I]; sred; rfl
    · simp only [j, nxC0I, mkC0I, normC0, stepC0_eq]; sred

private theorem run_C0_norm (prog : ProbOracleComp CTSpec Bool) :
    (ProbOracleComp.runWith (coinTossIdealStep {0}) prog ({}, { corrupt0 := true })).map Prod.fst =
      (ProbOracleComp.runWith stepC0 prog ({}, { corrupt0 := true })).map Prod.fst := by
  refine fst_eq_span (fun s => PMF.pure (mkC0I s)) (fun s => PMF.pure (normC0 (mkC0I s)))
    (i₀ := .idle false false) rfl rfl (fun q s => ?_) prog
  let j : StC0I := nxC0I q s
  rcases s with ⟨s1, ab⟩ | ⟨b0, op, ab⟩ | ⟨b0, op, ab⟩ | ⟨b0, ab⟩ | ⟨b0, c, op, ab⟩ |
    ⟨b0, c, op, ab, vis⟩ | ⟨b0, c, _ | _, _ | _⟩
  case od1.false.false => exact step_C0_norm_od q b0 c
  all_goals
    rcases q with ⟨i, x⟩ | ⟨_, _⟩ | nq | ⟨i, x⟩ | bq
    · induction i using fin2_ind
      · exact norm_pure (j := j) none rfl (by simp only [j, nxC0I, mkC0I]; sred)
      · cases x with
        | toss => first
          | (refine norm_unif (fun c => (none, .noRd1 b0 c op ab)) rfl ?_
             simp only [mkC0I]; sred; done)
          | (refine norm_unif (fun c => (none, .rd1 b0 c op ab false)) rfl ?_
             simp only [mkC0I]; sred; done)
          | (refine norm_unif (fun c => (none, .od1 b0 c ab false)) rfl ?_
             simp only [mkC0I]; sred; done)
          | ((try cases s1) <;>
              exact norm_pure (j := j) none rfl (by simp only [j, nxC0I, mkC0I]; sred))
        | query =>
          (try cases s1) <;> (try cases ab) <;>
            (refine norm_pure (j := j) ?_ rfl ?_; swap; simp only [j, nxC0I, mkC0I]; sred; rfl)
    · exact norm_pure (j := j) (.inl none) rfl (by simp only [j, nxC0I, mkC0I]; sred)
    · cases nq with
      | deliverBit _ | abort0 =>
        exact norm_pure (j := j) (.inr (.inl .ack)) rfl (by simp only [j, nxC0I, mkC0I]; sred)
      | readBit =>
        (try cases ab) <;> (try cases vis) <;>
          (refine norm_pure (j := j) ?_ rfl ?_; swap; simp only [j, nxC0I, mkC0I]; sred; rfl)
      | abort1 =>
        (try cases ab) <;>
          exact norm_pure (j := j) (.inr (.inl .ack)) rfl (by simp only [j, nxC0I, mkC0I]; sred)
    · induction i using fin2_ind
      · cases x with
        | commit b =>
          (try cases s1) <;> first
          | (refine norm_unif (fun c => (.inr (.inr (.inl none)), .noRd1 b c false ab)) rfl ?_
             simp only [mkC0I]; sred; done)
          | exact norm_pure (j := j) (.inr (.inr (.inl none))) rfl
              (by simp only [j, nxC0I, mkC0I]; sred)
        | openCom | query =>
          exact norm_pure (j := j) (.inr (.inr (.inl none))) rfl
            (by simp only [j, nxC0I, mkC0I]; sred)
      · exact norm_pure (j := j) (.inr (.inr (.inl none))) rfl
          (by simp only [j, nxC0I, mkC0I]; sred)
    · cases bq <;> (try cases op) <;> (try cases ab)
      all_goals (refine norm_pure (j := j) ?_ rfl ?_; swap; simp only [j, nxC0I, mkC0I]; sred; rfl)

private theorem step_C0_real_subp (i : Fin 2) (x : CommitmentInput) (s : StC0R) :
    ∃ d : PMF (CTSpec (.inr (.inr (.inr (.inl (i, x))))) × StC0R),
      d.bind (fun p => (PMF.pure (mkC0R p.2)).map (p.1, ·)) =
        (PMF.pure (mkC0R s)).bind (realStep {0} (.inr (.inr (.inr (.inl (i, x)))))) ∧
      d.bind (fun p => (rC0I p.2).map (p.1, ·)) =
        (rC0I s).bind (stepC0 (.inr (.inr (.inr (.inl (i, x)))))) := by
  let j : StC0R := nxC0R (.inr (.inr (.inr (.inl (i, x))))) s
  induction i using fin2_ind
  · cases x <;> rcases s with ⟨_ | _, _⟩ | ⟨_, _, _ | _, _⟩ | ⟨_, _, _ | _, _⟩ | _ |
      ⟨_, _ | _, _ | _⟩ | ⟨_, _, _ | _⟩ <;>
      exact ⟨PMF.pure (.inr (.inr (.inl none)), j), by simp only [j, nxC0R, mkC0R]; sred,
        by simp only [j, nxC0R, rC0I, mkC0I, stepC0_eq, normC0]; sred⟩
  · rcases s with _ | ⟨_, _, _ | _, _⟩ | ⟨_, _, _ | _, _⟩ | _ | ⟨_, _ | _, _ | _⟩ | ⟨_, _, _ | _⟩
    all_goals exact ⟨PMF.pure (.inr (.inr (.inl none)), j), by simp only [j, nxC0R, mkC0R]; sred,
      by simp only [j, nxC0R, rC0I, mkC0I, stepC0_eq, normC0]; sred⟩

private theorem step_C0_real_subb (bq : CommitmentBackdoor) (s : StC0R) :
    ∃ d : PMF (CTSpec (.inr (.inr (.inr (.inr bq)))) × StC0R),
      d.bind (fun p => (PMF.pure (mkC0R p.2)).map (p.1, ·)) =
        (PMF.pure (mkC0R s)).bind (realStep {0} (.inr (.inr (.inr (.inr bq))))) ∧
      d.bind (fun p => (rC0I p.2).map (p.1, ·)) =
        (rC0I s).bind (stepC0 (.inr (.inr (.inr (.inr bq))))) := by
  let j : StC0R := nxC0R (.inr (.inr (.inr (.inr bq)))) s
  cases bq with
  | deliverCommit =>
    rcases s with _ | ⟨_, _, _ | _, _⟩ | ⟨_, _, _ | _, _⟩ | _ | ⟨_, _ | _, _ | _⟩ | ⟨_, _, _ | _⟩
    all_goals exact ⟨PMF.pure (.inr (.inr (.inr none)), j), by simp only [j, nxC0R, mkC0R]; sred,
      by simp only [j, nxC0R, rC0I, mkC0I, stepC0_eq, normC0]; sred⟩
  | query =>
    rcases s with _ | ⟨_, _ | _, _ | _, _⟩ | ⟨_, _ | _, _ | _, _⟩ | ⟨_, _ | _, _, _⟩ |
      ⟨_, _ | _, _ | _⟩ | ⟨_, _, _ | _⟩
    all_goals
      refine ⟨PMF.pure (?_, j), ?_, ?_⟩; rotate_left 1
      · simp only [j, nxC0R, mkC0R]; sred; rfl
      · simp only [j, nxC0R, rC0I, mkC0I, stepC0_eq, normC0]; sred
  | deliverOpen =>
    rcases s with _ | ⟨_, _, _ | _, _⟩ | ⟨_, _ | _, _ | _, _ | _⟩ | ⟨_, _ | _, _, _ | _⟩ |
      ⟨_, _ | _, _ | _⟩ | ⟨_, _, _ | _⟩
    all_goals exact ⟨PMF.pure (.inr (.inr (.inr none)), j), by simp only [j, nxC0R, mkC0R]; sred,
      by simp only [j, nxC0R, rC0I, mkC0I, stepC0_eq, normC0]; sred⟩

private theorem step_C0_real_net (nq : CoinTossNetQ) (s : StC0R) :
    ∃ d : PMF (CTSpec (.inr (.inr (.inl nq))) × StC0R),
      d.bind (fun p => (PMF.pure (mkC0R p.2)).map (p.1, ·)) =
        (PMF.pure (mkC0R s)).bind (realStep {0} (.inr (.inr (.inl nq)))) ∧
      d.bind (fun p => (rC0I p.2).map (p.1, ·)) =
        (rC0I s).bind (stepC0 (.inr (.inr (.inl nq)))) := by
  let j : StC0R := nxC0R (.inr (.inr (.inl nq))) s
  cases nq with
  | deliverBit _ | abort0 =>
    rcases s with _ | ⟨_, _, _ | _, _⟩ | ⟨_, _, _ | _, _⟩ | _ | ⟨_, _ | _, _ | _⟩ | ⟨_, _, _ | _⟩
    all_goals exact ⟨PMF.pure (.inr (.inl .ack), j), by simp only [j, nxC0R, mkC0R]; sred,
      by simp only [j, nxC0R, rC0I, mkC0I, stepC0_eq, normC0]; sred⟩
  | readBit =>
    rcases s with ⟨_ | _, _ | _⟩ | ⟨_, _, _ | _, _ | _⟩ | ⟨b0, op, _ | _, _ | _⟩ | _ |
      ⟨b0, _ | _, _ | _⟩ | ⟨_, _, _ | _⟩
    case rd.true.false =>
      exact ⟨unifBool.eval.map fun b1 => (.inr (.inl (.bitMsg (some b1))), .rdB b0 op b1 false),
        by simp only [mkC0R]; sred, by simp only [rC0I, mkC0I, stepC0_eq, normC0]; sred
                                       exact (unif_xor_l b0 fun _ => by simp only [xor_l]).symm⟩
    case od.true.false =>
      exact ⟨unifBool.eval.map fun b1 => (.inr (.inl (.bitMsg (some b1))), .odB b0 b1 false),
        by simp only [mkC0R]; sred, by simp only [rC0I, mkC0I, stepC0_eq, normC0]; sred
                                       exact (unif_xor_l b0 fun _ => by simp only [xor_l]).symm⟩
    all_goals
      refine ⟨PMF.pure (?_, j), ?_, ?_⟩; rotate_left 1
      · simp only [j, nxC0R, mkC0R]; sred; rfl
      · simp only [j, nxC0R, rC0I, mkC0I, stepC0_eq, normC0]; sred
  | abort1 =>
    rcases s with ⟨_, _ | _⟩ | ⟨_, _, _ | _, _ | _⟩ | ⟨_, _, _ | _, _ | _⟩ | ⟨_, _, _, _ | _⟩ |
      ⟨_, _ | _, _ | _⟩ | ⟨_, _, _ | _⟩
    all_goals exact ⟨PMF.pure (.inr (.inl .ack), j), by simp only [j, nxC0R, mkC0R]; sred,
      by simp only [j, nxC0R, rC0I, mkC0I, stepC0_eq, normC0]; sred⟩

private theorem run_C0_real (prog : ProbOracleComp CTSpec Bool) :
    (ProbOracleComp.runWith (realStep {0}) prog ((.idle, {}), .idle)).map Prod.fst =
      (ProbOracleComp.runWith stepC0 prog ({}, { corrupt0 := true })).map Prod.fst := by
  refine fst_eq_span (fun s => PMF.pure (mkC0R s)) rC0I (i₀ := .idle false false) rfl rfl ?_ prog
  rintro q s; let j : StC0R := nxC0R q s
  rcases q with ⟨i, x⟩ | ⟨_, _⟩ | nq | ⟨i, x⟩ | bq
  · induction i using fin2_ind
    · rcases s with _ | ⟨_, _, _ | _, _⟩ | ⟨_, _, _ | _, _⟩ | _ | ⟨_, _ | _, _ | _⟩ | ⟨_, _, _ | _⟩
      all_goals exact ⟨PMF.pure (none, j), by simp only [j, nxC0R, mkC0R]; sred,
        by simp only [j, nxC0R, rC0I, mkC0I, stepC0_eq, normC0]; sred⟩
    · cases x with
      | toss => rcases s with ⟨_ | _, _⟩ | ⟨_, _, _ | _, _⟩ | ⟨_, _, _ | _, _⟩ | _ |
          ⟨_, _ | _, _ | _⟩ | ⟨_, _, _ | _⟩ <;>
          exact ⟨PMF.pure (none, j), by simp only [j, nxC0R, mkC0R]; sred,
            by simp only [j, nxC0R, rC0I, mkC0I, stepC0_eq, normC0]; sred⟩
      | query =>
        rcases s with ⟨_ | _, _ | _⟩ | ⟨_, _, _ | _, _ | _⟩ | ⟨_, _, _ | _, _ | _⟩ |
          ⟨_, _, _, _ | _⟩ | ⟨b0, _ | _, _ | _⟩ | ⟨_, _, _ | _⟩
        case od.true.false =>
          exact ⟨unifBool.eval.map fun b1 => (some (.coin (b0 ^^ b1)), .odB b0 b1 false),
            by simp only [mkC0R]; sred, by simp only [rC0I, mkC0I, stepC0_eq, normC0]; sred
                                           exact (unif_xor_l b0 fun _ => by simp only [xor_l]).symm⟩
        all_goals
          refine ⟨PMF.pure (?_, j), ?_, ?_⟩; rotate_left 1
          · simp only [j, nxC0R, mkC0R]; sred; rfl
          · simp only [j, nxC0R, rC0I, mkC0I, stepC0_eq, normC0]; sred
  · rcases s with _ | ⟨_, _, _ | _, _⟩ | ⟨_, _, _ | _, _⟩ | _ | ⟨_, _ | _, _ | _⟩ | ⟨_, _, _ | _⟩
    all_goals exact ⟨PMF.pure (.inl none, j), by simp only [j, nxC0R, mkC0R]; sred,
      by simp only [j, nxC0R, rC0I, mkC0I, stepC0_eq, normC0]; sred⟩
  · exact step_C0_real_net nq s
  · exact step_C0_real_subp i x s
  · exact step_C0_real_subb bq s

private inductive StCE | idle (s1 : Bool) | com0 (rd : Bool) | com1N | com1R (sb : Option Bool)
  | done (b0 b1 od : Bool)
private inductive StCEI | idle (s1 : Bool) | s0U | s1U (c : Bool) | com0 (rd : Bool)
  | com1N (c : Bool) | com1R (c : Bool) (sb : Option Bool) | done (b1 c od : Bool)
private def normCE : IdealState → IdealState
  | (ss, sf) => match ss.fcom with
    | .idle => if sf.started0 then ({ ss with fcom := .committed false false }, sf) else (ss, sf)
    | _ => (ss, sf)
private noncomputable def stepCE (q : CTQuery) (s : IdealState) : PMF (CTSpec q × IdealState) :=
  (coinTossIdealStep ∅ q s).map fun (r, s') => (r, normCE s')
private theorem stepCE_eq (q : CTQuery) :
    stepCE q = fun t => (coinTossIdealStep ∅ q t).map fun (r, t') => (r, normCE t') := rfl
private noncomputable def rCER : StCE → PMF RealState
  | .idle s1 => PMF.pure ((.idle, ⟨s1, none, false⟩), .idle)
  | .com0 rd => unifBool.eval.map fun b0 => ((.committed b0, {}), .committed b0 rd)
  | .com1N => unifBool.eval.map fun b => ((.committed b, ⟨true, none, false⟩), .committed b false)
  | .com1R sb => unifBool.eval.map fun b => ((.committed b, ⟨true, sb, false⟩), .committed b true)
  | .done b0 b1 od => PMF.pure ((.done b0 (b0 ^^ b1), ⟨true, some b1, false⟩),
      .active b0 ⟨true, true, od⟩)
private noncomputable def rCEI : StCE → PMF IdealState
  | .idle s1 => PMF.pure ({}, { started1 := s1 })
  | .com0 rd => PMF.pure ({ fcom := .committed false rd }, { started0 := true })
  | .com1N => unifBool.eval.map fun c =>
      ({ fcom := .committed false false }, { started0 := true, started1 := true, coin := some c })
  | .com1R sb => unifBool.eval.map fun c => ({ fcom := .committed false true, simBit := sb },
      { started0 := true, started1 := true, coin := some c })
  | .done b0 b1 od => PMF.pure (⟨.active b0 ⟨true, true, od⟩, some b1, true, false, false⟩,
      ⟨false, false, true, true, some (b0 ^^ b1), true, od, false, false⟩)
private def mkCEI : StCEI → IdealState
  | .idle s1 => ({}, { started1 := s1 })
  | .s0U => ({}, { started0 := true })
  | .s1U c => ({}, { started0 := true, started1 := true, coin := some c })
  | .com0 rd => ({ fcom := .committed false rd }, { started0 := true })
  | .com1N c => ({ fcom := .committed false false },
      { started0 := true, started1 := true, coin := some c })
  | .com1R c sb => ({ fcom := .committed false true, simBit := sb },
      { started0 := true, started1 := true, coin := some c })
  | .done b1 c od => (⟨.active (c ^^ b1) ⟨true, true, od⟩, some b1, true, false, false⟩,
      ⟨false, false, true, true, some c, true, od, false, false⟩)
private def nxCE : CTQuery → StCE → StCE
  | .inl (0, .toss), .idle false => .com0 false
  | .inl (0, .toss), .idle true => .com1N
  | .inl (1, .toss), .idle false => .idle true
  | .inl (1, .toss), .com0 false => .com1N
  | .inl (1, .toss), .com0 true => .com1R none
  | .inr (.inr (.inr (.inr .deliverCommit))), .com0 _ => .com0 true
  | .inr (.inr (.inr (.inr .deliverCommit))), .com1N => .com1R none
  | .inr (.inr (.inr (.inr .deliverOpen))), .done b0 b1 _ => .done b0 b1 true
  | _, s => s
private def nxCEI : CTQuery → StCEI → StCEI
  | .inl (0, .toss), .idle false => .s0U
  | .inl (1, .toss), .idle false => .idle true
  | .inr (.inr (.inr (.inr .query))), .s0U => .com0 false
  | .inr (.inr (.inr (.inr .query))), .s1U c => .com1N c
  | .inr (.inr (.inr (.inr .deliverCommit))), .s0U => .com0 true
  | .inr (.inr (.inr (.inr .deliverCommit))), .s1U c => .com1R c none
  | .inr (.inr (.inr (.inr .deliverCommit))), .com0 _ => .com0 true
  | .inr (.inr (.inr (.inr .deliverCommit))), .com1N c => .com1R c none
  | .inr (.inr (.inr (.inr .deliverOpen))), .done b1 c _ => .done b1 c true
  | _, s => s

private theorem run_CE_span (prog : ProbOracleComp CTSpec Bool) :
    (ProbOracleComp.runWith (realStep ∅) prog ((.idle, {}), .idle)).map Prod.fst =
      (ProbOracleComp.runWith stepCE prog ({}, {})).map Prod.fst := by
  refine fst_eq_span rCER rCEI (i₀ := .idle false) rfl rfl ?_ prog
  rintro q s; let j : StCE := nxCE q s
  rcases q with ⟨i, x⟩ | ⟨_, _⟩ | nq | ⟨_, _⟩ | bq
  · induction i using fin2_ind <;> cases x <;>
      rcases s with (_ | _) | (_ | _) | _ | _ | ⟨_, _, _ | _⟩
    all_goals
      refine ⟨PMF.pure (?_, j), ?_, ?_⟩; rotate_left 1
      · simp only [j, nxCE, rCER]; sred; rfl
      · simp only [j, nxCE, rCEI, stepCE_eq, normCE]; sred
  · cases s <;> exact ⟨PMF.pure (.inl none, j), by simp only [j, nxCE, rCER]; sred,
      by simp only [j, nxCE, rCEI, stepCE_eq, normCE]; sred⟩
  · cases nq with
    | abort0 | abort1 =>
      cases s <;> exact ⟨PMF.pure (.inr (.inl .ack), j), by simp only [j, nxCE, rCER]; sred,
        by simp only [j, nxCE, rCEI, stepCE_eq, normCE]; sred⟩
    | readBit =>
      rcases s with (_ | _) | (_ | _) | _ | (_ | _) | _
      case com1R.none =>
        exact ⟨unifBool.eval.map fun b1 => (.inr (.inl (.bitMsg (some b1))), .com1R (some b1)),
          by simp only [rCER]; sred; exact PMF.bind_comm _ _ _,
          by simp only [rCEI, stepCE_eq, normCE]; sred; exact PMF.bind_comm _ _ _⟩
      all_goals
        refine ⟨PMF.pure (?_, j), ?_, ?_⟩; rotate_left 1
        · simp only [j, nxCE, rCER]; sred; rfl
        · simp only [j, nxCE, rCEI, stepCE_eq, normCE]; sred
    | deliverBit b =>
      rcases s with _ | (_ | _) | _ | (_ | b1) | _
      case com1R.none =>
        refine ⟨unifBool.eval.bind fun b1 => if b1 = b then
            unifBool.eval.map fun b0 => (.inr (.inl .ack), .done b0 b1 false)
          else PMF.pure (.inr (.inl .ack), .com1R (some b1)), ?_, ?_⟩
        · simp only [rCER]; sred; conv_rhs => rw [PMF.bind_comm]
          refine congrArg _ (funext fun b1 => ?_); by_cases hb : b1 = b
          · subst hb; sred
          · simp only [hb, Option.some.injEq, ↓reduceIte]; sred
        · simp only [rCEI, stepCE_eq, normCE]; sred; conv_rhs => rw [PMF.bind_comm]
          refine congrArg _ (funext fun b1 => ?_); by_cases hb : b1 = b
          · subst hb; sred; exact (unif_xor b1 fun _ => by simp only [xor_r]).symm
          · simp only [hb, ↓reduceIte]; sred
      case com1R.some =>
        by_cases hb : b1 = b
        · subst hb; exact ⟨unifBool.eval.map fun b0 => (.inr (.inl .ack), .done b0 b1 false),
            by simp only [rCER]; sred,
            by simp only [rCEI, stepCE_eq, normCE]; sred
               exact (unif_xor b1 fun _ => by simp only [xor_r]).symm⟩
        · exact ⟨PMF.pure (.inr (.inl .ack), .com1R (some b1)),
            by simp only [rCER]; sred; simp only [hb, Option.some.injEq, ↓reduceIte]; sred,
            by simp only [rCEI, stepCE_eq, normCE]; sred; simp only [hb, ↓reduceIte]; sred⟩
      all_goals exact ⟨PMF.pure (.inr (.inl .ack), j), by simp only [j, nxCE, rCER]; sred,
        by simp only [j, nxCE, rCEI, stepCE_eq, normCE]; sred⟩
  · cases s <;> exact ⟨PMF.pure (.inr (.inr (.inl none)), j), by simp only [j, nxCE, rCER]; sred,
      by simp only [j, nxCE, rCEI, stepCE_eq, normCE]; sred⟩
  · cases bq <;> rcases s with _ | _ | _ | _ | _
    all_goals
      refine ⟨PMF.pure (?_, j), ?_, ?_⟩; rotate_left 1
      · simp only [j, nxCE, rCER]; sred; rfl
      · simp only [j, nxCE, rCEI, stepCE_eq, normCE]; sred

private theorem step_CE_norm_b (bq : CommitmentBackdoor) (s : StCEI) :
    ∃ d : PMF (CTSpec (.inr (.inr (.inr (.inr bq)))) × StCEI),
      d.bind (fun p => (PMF.pure (mkCEI p.2)).map (p.1, ·)) =
        (PMF.pure (mkCEI s)).bind (coinTossIdealStep ∅ (.inr (.inr (.inr (.inr bq))))) ∧
      d.bind (fun p => (PMF.pure (normCE (mkCEI p.2))).map (p.1, ·)) =
        (PMF.pure (normCE (mkCEI s))).bind (stepCE (.inr (.inr (.inr (.inr bq))))) := by
  let j : StCEI := nxCEI (.inr (.inr (.inr (.inr bq)))) s
  cases bq <;> cases s
  all_goals
    refine ⟨PMF.pure (?_, j), ?_, ?_⟩; rotate_left 1
    · simp only [j, nxCEI, mkCEI]; sred; rfl
    · simp only [j, nxCEI, mkCEI, normCE, stepCE_eq]; sred

private theorem run_CE_norm (prog : ProbOracleComp CTSpec Bool) :
    (ProbOracleComp.runWith (coinTossIdealStep ∅) prog ({}, {})).map Prod.fst =
      (ProbOracleComp.runWith stepCE prog ({}, {})).map Prod.fst := by
  refine fst_eq_span (fun s => PMF.pure (mkCEI s)) (fun s => PMF.pure (normCE (mkCEI s)))
    (i₀ := .idle false) rfl rfl (fun q s => ?_) prog
  let j : StCEI := nxCEI q s
  rcases q with ⟨i, x⟩ | ⟨_, _⟩ | nq | ⟨_, _⟩ | bq
  · induction i using fin2_ind <;> cases x <;>
      rcases s with (_ | _) | _ | _ | (_ | _) | _ | _ | ⟨_, _, _ | _⟩
    case h0.toss.idle.true | h1.toss.s0U =>
      refine ⟨unifBool.eval.map fun c => (none, .s1U c), ?_, ?_⟩ <;>
        (simp only [mkCEI, normCE, stepCE_eq]; sred)
    case h1.toss.com0.false =>
      refine ⟨unifBool.eval.map fun c => (none, .com1N c), ?_, ?_⟩ <;>
        (simp only [mkCEI, normCE, stepCE_eq]; sred)
    case h1.toss.com0.true =>
      refine ⟨unifBool.eval.map fun c => (none, .com1R c none), ?_, ?_⟩ <;>
        (simp only [mkCEI, normCE, stepCE_eq]; sred)
    all_goals
      refine ⟨PMF.pure (?_, j), ?_, ?_⟩; rotate_left 1
      · simp only [j, nxCEI, mkCEI]; sred; rfl
      · simp only [j, nxCEI, mkCEI, normCE, stepCE_eq]; sred
  · cases s <;> exact ⟨PMF.pure (.inl none, j), by simp only [j, nxCEI, mkCEI]; sred,
      by simp only [j, nxCEI, mkCEI, normCE, stepCE_eq]; sred⟩
  · cases nq with
    | abort0 | abort1 =>
      cases s <;> exact ⟨PMF.pure (.inr (.inl .ack), j), by simp only [j, nxCEI, mkCEI]; sred,
        by simp only [j, nxCEI, mkCEI, normCE, stepCE_eq]; sred⟩
    | readBit =>
      rcases s with _ | _ | _ | (_ | _) | _ | ⟨c, _ | _⟩ | _
      case com1R.none =>
        refine ⟨unifBool.eval.map fun b1 => (.inr (.inl (.bitMsg (some b1))), .com1R c (some b1)),
          ?_, ?_⟩ <;> (simp only [mkCEI, normCE, stepCE_eq]; sred)
      all_goals
        refine ⟨PMF.pure (?_, j), ?_, ?_⟩; rotate_left 1
        · simp only [j, nxCEI, mkCEI]; sred; rfl
        · simp only [j, nxCEI, mkCEI, normCE, stepCE_eq]; sred
    | deliverBit b =>
      rcases s with _ | _ | _ | (_ | _) | _ | ⟨c, _ | b1⟩ | _
      case com1R.none =>
        refine ⟨unifBool.eval.map fun b1 => (.inr (.inl .ack),
          if b1 = b then .done b1 c false else .com1R c (some b1)), ?_, ?_⟩ <;>
          (simp only [mkCEI, normCE, stepCE_eq]; sred; refine congrArg _ (funext fun b1 => ?_)
           by_cases hb : b1 = b <;> simp only [hb, ↓reduceIte] <;> sred)
      case com1R.some =>
        by_cases hb : b1 = b
        · subst hb; refine ⟨PMF.pure (.inr (.inl .ack), .done b1 c false), ?_, ?_⟩ <;>
            (simp only [mkCEI, normCE, stepCE_eq]; sred)
        · refine ⟨PMF.pure (.inr (.inl .ack), .com1R c (some b1)), ?_, ?_⟩ <;>
            (simp only [mkCEI, normCE, stepCE_eq]; sred; simp only [hb, ↓reduceIte]; sred)
      all_goals exact ⟨PMF.pure (.inr (.inl .ack), j), by simp only [j, nxCEI, mkCEI]; sred,
        by simp only [j, nxCEI, mkCEI, normCE, stepCE_eq]; sred⟩
  · cases s <;> exact ⟨PMF.pure (.inr (.inr (.inl none)), j), by simp only [j, nxCEI, mkCEI]; sred,
      by simp only [j, nxCEI, mkCEI, normCE, stepCE_eq]; sred⟩
  · exact step_CE_norm_b bq s

/-! ### Main realization theorems and generic composition corollaries -/

/-- Evaluates the ideal execution of `fcoin` with `coinTossSim` by stepping `coinTossIdealStep`
via `ProbOracleComp.runWith`. -/
theorem eval_exec_fcoin_coinTossSim (C : Finset (Fin 2))
    (Z : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
      (RoutedNetR CoinTossOutput CoinTossFullNetR))
    (κ : ℕ) (z : List Bool) :
    (exec fcoin.toProtocol coinTossSim C Z κ z).eval =
      (ProbOracleComp.runWith (coinTossIdealStep C) (Z κ z)
        ({}, { corrupt0 := decide ((0 : Fin 2) ∈ C),
               corrupt1 := decide ((1 : Fin 2) ∈ C) })).map Prod.fst := by
  rw [exec]
  exact eval_run_pure (execMachine fcoin.toProtocol coinTossSim 0 C)
    ({}, { corrupt0 := decide ((0 : Fin 2) ∈ C), corrupt1 := decide ((1 : Fin 2) ∈ C) })
    (by simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      coinTossSim, fcoin, IdealFunctionality.toProtocol, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind])
    (Z κ z)

/-- Exact `PMF` equality between `coinTossProtocol` with the dummy adversary and `fcoin` with
`coinTossSim`, for every static corruption set `C ⊆ Fin 2` and every environment `Z`. -/
theorem eval_exec_coinToss_eq (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput
    (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ) (RoutedNetR CoinTossOutput CoinTossFullNetR))
    (κ : ℕ) (z : List Bool) : (exec coinTossProtocol (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec fcoin.toProtocol coinTossSim C Z κ z).eval := by
  rw [eval_exec_fcoin_coinTossSim, exec_dummyAdversary]
  change ((corruptRouter C (coinTossProtocol 0 C)).run (Z κ z)).eval = _
  rw [eval_run_pure (corruptRouter C (coinTossProtocol 0 C)) ((.idle, {}), .idle)
    (by simp [corruptRouter, coinTossProtocol, compose, Machine.comp, hybridWrap, coinTossHybrid,
      fcom, IdealFunctionality.toProtocol])]
  rcases finset_fin2_cases C with rfl | rfl | rfl | rfl
  · exact (run_CE_span (Z κ z)).trans (run_CE_norm (Z κ z)).symm
  · exact (run_C0_real (Z κ z)).trans (run_C0_norm (Z κ z)).symm
  · exact run_C1 (Z κ z)
  · exact run_C01 (Z κ z)

/-- Distinguishing advantage is `0` for every `C ⊆ Fin 2` and environment `Z`. -/
theorem advantage_coinToss_eq_zero (C : Finset (Fin 2))
    (Z : Environment 2 CoinTossInput CoinTossOutput (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
      (RoutedNetR CoinTossOutput CoinTossFullNetR)) (κ : ℕ) (z : List Bool) :
    advantage coinTossProtocol fcoin.toProtocol (dummyAdversary 2 _ _) coinTossSim C Z κ z = 0 := by
  rw [advantage, eval_exec_coinToss_eq, Game.advantage_self]

/-- Zero-error call-bounded dummy-adversary emulation of `fcoin` with simulator budget `4`
(not the polynomial-time ITM notion of [Canetti2020], Definition 10; see module docstring). -/
theorem emulatesDummyWithin_coinToss :
    EmulatesDummyWithin coinTossProtocol fcoin.toProtocol 4 (fun _ _ => 0) :=
  ⟨coinTossSim, coinTossSim_polyBounded, fun C Z _ _ κ z =>
    (advantage_coinToss_eq_zero C Z κ z).le⟩

/-- Zero-error call-bounded black-box emulation of `fcoin` with core simulator budget `4`. -/
theorem emulatesBlackBoxWithin_coinToss :
    EmulatesBlackBoxWithin coinTossProtocol fcoin.toProtocol 4 (fun _ _ _ => 0) :=
  emulatesDummyWithin_coinToss.emulatesBlackBoxWithin

/-- Zero-error concrete call-bounded realization of `fcoin` with overhead `compSimPoly 4`. -/
theorem realizesWithin_coinToss :
    RealizesWithin coinTossProtocol fcoin (compSimPoly 4) (fun _ _ _ => 0) :=
  emulatesBlackBoxWithin_coinToss.emulatesWithin

/-- Call-bounded UC realization of `fcoin` by `coinTossProtocol` (a step toward the polynomial-time
ITM notion of [Canetti2020], Definition 20, not that theorem; #6043). -/
theorem realizes_coinToss : Realizes coinTossProtocol fcoin :=
  realizesWithin_coinToss.emulates fun _ _ => negligible_zero

/-- Generic UC composition: any protocol `π` realizing `fcom` yields `compose coinTossHybrid π`
realizing `fcoin`. -/
theorem realizes_compose_coinToss {NQ NR : Type}
    {π : Protocol 2 CommitmentInput CommitmentOutput NQ NR} (hπ : Realizes π fcom) :
    Realizes (compose coinTossHybrid π) fcoin :=
  Realizes.compose_trans coinTossHybrid_polyBounded hπ realizes_coinToss

/-- Concrete UC composition: replacing `fcom` by `π` realizing `fcom` within `(g, ε)` adds zero
distinguishing error. -/
theorem realizesWithin_compose_coinToss {NQ NR : Type}
    {π : Protocol 2 CommitmentInput CommitmentOutput NQ NR} {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (hπ : RealizesWithin π fcom g ε) :
    RealizesWithin (compose coinTossHybrid π) fcoin
      ((compSimPoly 4).comp (Polynomial.X + compSimPoly (g.comp (Polynomial.X + 1) + 1)))
      (fun pA pZ κ => ε 1 (absorbPoly (absorbPoly pZ pA) 3) κ) :=
  (RealizesWithin.compose_trans coinTossHybrid_polyBounded hπ realizesWithin_coinToss
    (fun _ _ _ _ _ => le_rfl)).mono (fun _ _ _ => by simp only [add_zero, le_rfl])

end Cslib.Crypto.Protocols.UC
end
