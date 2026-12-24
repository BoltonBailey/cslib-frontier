/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SetupCheck
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT
public import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Unconditional `fotFixedLen`-Hybrid Protocol for `fHCom 0 cap`

This module defines the unconditional dynamic-SID `fotFixedLen`-hybrid protocol `hComProtocol0 cap`
realizing the unidirectional XOR-homomorphic bit-commitment functionality `fHCom 0 cap` (committer
`0`, verifier `1`, dynamic slot capacity `cap κ`):

1. **Setup (`4 * κ` dynamic sessions of `fotFixedLen (fun κ => cap κ + κ)`):**
   - Committer `0` (`startCommitterSetup`) samples a global difference string `r ∈ {0, 1}^{c + κ}`
     and `4 * κ` mask strings `M_{j,0} ∈ {0, 1}^{c + κ}`, and submits `(M_{j,0}, M_{j,0} ⊕ r)` to
     session `j` of `fotFixedLen`.
   - Verifier `1` (`startVerifierSetup`) samples `Δ ∈ {0, 1}^{4 * κ}` and submits choice bit `Δ[j]`
     to session `j`.
   - Once all `4 * κ` sessions deliver `Q_j = M_{j, Δ[j]}`, verifier `1` (`sendSetupChallenge`)
     samples `κ` uniform challenge vectors `e^{(0)}, …, e^{(κ - 1)} ∈ {0, 1}^c`.
   - Committer `0` (`sendSetupResponse`) opens the `κ` masked linear combinations
     `y_t = r[c + t] ⊕ (e^{(t)} ⬝ᵥ r|_{< c})` with tag vectors
     `T_t[j] = M_{j,0}[c + t] ⊕ (e^{(t)} ⬝ᵥ M_{j,0}|_{< c})`.
   - Verifier `1` (`verifySetup`) checks every `(t, j)` equation and either marks setup passed or
     aborts.
2. **Commit (`sendCommit` / `recvCommit`):** committer publishes `d_{id} = b_{id} ⊕ r[id]`; verifier
   records `d_{id}` once setup has passed.
3. **Linear opening (`sendOpen` / `recvOpen`):** for `ids` whose `d_{id}` have all been published,
   committer sends `(y, T)` with `y = ⨁_{id ∈ ids} b_{id}` and `T[j] = ⨁_{id ∈ ids} M_{j,0}[id]`;
   verifier checks `T[j] = (⨁_{id ∈ ids} Q_j[id]) ⊕ (Δ[j] && (y ⊕ ⨁_{id ∈ ids} d_{id}))` for all
   `j < 4 * κ`, accepting on match and aborting on mismatch.

Honest committer and verifier states (`HComSenderState`, `HComReceiverState`) are strictly isolated
apart from authenticated-channel guards on the network port. Every activation makes at most
`8 * κ + 1` calls (independent of `cap κ`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComOTLen`, `hComOTCount`: OT string width `cap κ + κ` and session
  count `4 * κ`.
* `Cslib.Crypto.Protocols.UC.HCom.SetupResp`, `HComNetQ`, `HComNetR`, `StringOTPollResult`,
  `HComSenderState`, `HComReceiverState`, `HComHybridState`: wire, network, and party state types.
* `Cslib.Crypto.Protocols.UC.HCom.mkSetupResp`, `checkSetupResp`, `mkOpenTag`, `checkOpenMsg`:
  pure response builders and verification checks.
* `Cslib.Crypto.Protocols.UC.hComHybrid0`, `hComProtocol0`: the `fotFixedLen`-hybrid protocol and
  its `composeDyn` protocol.

## Main results

* `Cslib.Crypto.Protocols.UC.HCom.checkSetupResp_honest`, `checkOpenMsg_honest`: exact algebraic
  completeness of honest setup and linear-opening checks.
* `Cslib.Crypto.Protocols.UC.hComHybrid0_polyBounded`, `hComProtocol0_polyBounded`: capacity-
  independent polynomial call-budget bounds (`8 * X + 1` and `8 * X + 2`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.BitString Cslib.Probability
open Cslib.Crypto.Protocols.UC.HCom

/-- Fixed string width `cap κ + κ` used in each `fotFixedLen` session for `fHCom`. -/
@[expose] def hComOTLen (cap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  cap κ + κ

/-- Number of dynamic `fotFixedLen` sessions `4 * κ` used in `fHCom` setup. -/
@[expose] def hComOTCount (κ : ℕ) : ℕ :=
  4 * κ

namespace HCom

/-! ### Wire, network, and isolated party state types -/

/-- Committer's setup-check response: `κ` claimed linear-combination bits and `κ` tag vectors of
length `4 * κ`. -/
structure SetupResp : Type where
  /-- Claimed linear combination bits `y_0, …, y_{κ - 1}`. -/
  ys : List Bool
  /-- Tag vectors `T_0, …, T_{κ - 1}`, each of length `4 * κ`. -/
  tags : List (List Bool)
  deriving DecidableEq, Repr

/-- Outer network queries of `hComHybrid0`. -/
inductive HComNetQ : Type
  | startCommitterSetup
  | startVerifierSetup
  | sendSetupChallenge
  | sendSetupResponse (es : List (List Bool))
  | verifySetup (resp : SetupResp)
  | sendCommit (id : ℕ)
  | recvCommit (id : ℕ) (d : Bool)
  | sendOpen (ids : List ℕ)
  | recvOpen (ids : List ℕ) (y : Bool) (tag : List Bool)
  deriving DecidableEq, Repr

/-- Outer network replies of `hComHybrid0`. -/
inductive HComNetR : Type
  | challenge (es : Option (List (List Bool)))
  | setupResp (resp : Option SetupResp)
  | commitBit (d : Option Bool)
  | openMsg (msg : Option (Bool × List Bool))
  | ack
  deriving DecidableEq, Repr

/-- Result of polling all `4 * κ` dynamic `fotFixedLen` sessions at verifier `1`. -/
inductive StringOTPollResult : Type
  | ready (qs : List (List Bool))
  | aborted
  | pending
  deriving DecidableEq, Repr

/-- Local private state of honest committer `0`. -/
structure HComSenderState : Type where
  /-- Write-once committed bits at slots `id < cap κ`. -/
  bits : ℕ → Option Bool := fun _ => none
  /-- Linear combinations opened by committer `0`. -/
  opened : List ℕ → Option Bool := fun _ => none
  /-- Setup randomness `(r, M_0)` once `startCommitterSetup` has run. -/
  setup : Option (List Bool × List (List Bool)) := none
  /-- Setup response published on `sendSetupResponse` (write-once). -/
  setupResp : Option SetupResp := none
  /-- Masked commit bits `d_{id}` published on `sendCommit` (write-once). -/
  sentD : ℕ → Option Bool := fun _ => none
  /-- Opening payloads `(y, tag)` published on `sendOpen` (write-once). -/
  sentOpen : List ℕ → Option (Bool × List Bool) := fun _ => none

/-- Local private state of honest verifier `1`. -/
structure HComReceiverState : Type where
  /-- Choice vector `Δ` of length `4 * κ` once `startVerifierSetup` has run. -/
  delta : Option (List Bool) := none
  /-- Collected OT outputs `Q_0, …, Q_{4κ - 1}` and challenge vectors `e^{(0)}, …, e^{(κ - 1)}`. -/
  chal : Option (List (List Bool) × List (List Bool)) := none
  /-- Whether `verifySetup` succeeded. -/
  setupPassed : Bool := false
  /-- Masked commit bits `d_{id}` accepted on `recvCommit` (write-once). -/
  recvD : ℕ → Option Bool := fun _ => none
  /-- Accepted linear openings `ids ↦ y` (write-once). -/
  recvOpen : List ℕ → Option Bool := fun _ => none
  /-- Sticky abort flag. -/
  aborted : Bool := false

/-- Combined state of `hComHybrid0`, pairing isolated committer and verifier states. -/
structure HComHybridState : Type where
  /-- Private state of honest committer `0`. -/
  sender : HComSenderState := {}
  /-- Private state of honest verifier `1`. -/
  receiver : HComReceiverState := {}

/-! ### Sampling helpers, dynamic `fotFixedLen` loops, and pure verification checks -/

/-- Dynamic subroutine party-port specification for `fotFixedLen` sessions indexed by `ℕ`. -/
abbrev StringOTDynSpec : DynSessionCall ℕ 2 (OTInput (List Bool)) → Type :=
  dynPartySpec ℕ 2 (OTInput (List Bool)) (OTOutput (List Bool))

/-- `OracleComp.replicate k (uniformBits w)` makes at most `k` calls. -/
theorem isQueryBounded_replicate_uniformBits :
    ∀ k w, (OracleComp.replicate k (uniformBits w)).IsQueryBounded k
  | 0, _ => OracleComp.IsCostBounded.pure [] 0
  | k + 1, w => by
    rw [OracleComp.replicate_succ, Nat.add_comm]
    exact (uniformBits_isQueryBounded w).bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_replicate_uniformBits k w)

/-- Feed `(m0s[j], m0s[j] ⊕ r)` into dynamic `fotFixedLen` sessions `0, …, k - 1` as sender `0`. -/
@[expose] def sendStringOTLoop (L : ℕ) (r : List Bool) (m0s : List (List Bool)) :
    ℕ → ProbOracleComp StringOTDynSpec Unit
  | 0 => pure ()
  | k + 1 => do
    sendStringOTLoop L r m0s k
    let m0 := m0s.getD k []
    let _ ← ProbOracleComp.query (spec := StringOTDynSpec)
      ⟨k, 0, .send ⟨m0, listXor L [m0, r]⟩⟩
    return ()

/-- Submit choice bits `delta[0], …, delta[k - 1]` to dynamic `fotFixedLen` sessions as party `1`.
-/
@[expose] def chooseStringOTLoop (delta : List Bool) : ℕ → ProbOracleComp StringOTDynSpec Unit
  | 0 => pure ()
  | k + 1 => do
    chooseStringOTLoop delta k
    let _ ← ProbOracleComp.query (spec := StringOTDynSpec)
      ⟨k, 1, .choose (delta.getD k false)⟩
    return ()

/-- Poll dynamic `fotFixedLen` sessions `0, …, k - 1` as party `1`, giving `.aborted` priority over
`.pending`. -/
@[expose] def pollStringOTLoop : ℕ → ProbOracleComp StringOTDynSpec StringOTPollResult
  | 0 => pure (.ready [])
  | k + 1 => do
    let acc ← pollStringOTLoop k
    let o ← ProbOracleComp.query (spec := StringOTDynSpec) ⟨k, 1, .query⟩
    return match acc, o with
      | .aborted, _ => .aborted
      | _, some .aborted => .aborted
      | .ready qs, some (.delivered q) => .ready (qs ++ [q])
      | _, _ => .pending

private theorem sendStringOTLoop_isQueryBounded (L : ℕ) (r : List Bool) (m0s : List (List Bool)) :
    ∀ k, OracleComp.IsQueryBounded (sendStringOTLoop L r m0s k) k
  | 0 => OracleComp.IsCostBounded.pure _ 0
  | k + 1 => (sendStringOTLoop_isQueryBounded L r m0s k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_pure

private theorem chooseStringOTLoop_isQueryBounded (delta : List Bool) :
    ∀ k, OracleComp.IsQueryBounded (chooseStringOTLoop delta k) k
  | 0 => OracleComp.IsCostBounded.pure _ 0
  | k + 1 => (chooseStringOTLoop_isQueryBounded delta k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_pure

private theorem pollStringOTLoop_isQueryBounded :
    ∀ k, OracleComp.IsQueryBounded (pollStringOTLoop k) k
  | 0 => OracleComp.IsCostBounded.pure _ 0
  | k + 1 => (pollStringOTLoop_isQueryBounded k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_pure

/-- Build committer `0`'s setup response `(ys, tags)` from `(r, m0s, es)`. -/
@[expose] def mkSetupResp (c κ : ℕ) (r : List Bool) (m0s es : List (List Bool)) : SetupResp where
  ys := List.ofFn fun t : Fin κ => checkVal c t.val (es.getD t.val []) r
  tags := List.ofFn fun t : Fin κ =>
    List.ofFn fun j : Fin (4 * κ) => checkVal c t.val (es.getD t.val []) (m0s.getD j.val [])

/-- Verifier `1`'s setup consistency check on `resp`. -/
@[expose] def checkSetupResp (c κ : ℕ) (delta : List Bool) (qs es : List (List Bool))
    (resp : SetupResp) : Bool :=
  (List.finRange κ).all fun t =>
    (List.finRange (4 * κ)).all fun j =>
      (resp.tags.getD t.val []).getD j.val false ==
        (checkVal c t.val (es.getD t.val []) (qs.getD j.val []) ^^
          (delta.getD j.val false && resp.ys.getD t.val false))

theorem checkSetupResp_eq_true_iff (c κ : ℕ) (delta : List Bool) (qs es : List (List Bool))
    (resp : SetupResp) :
    checkSetupResp c κ delta qs es resp = true ↔
      ∀ (t : Fin κ) (j : Fin (4 * κ)),
        (resp.tags.getD t.val []).getD j.val false =
          (checkVal c t.val (es.getD t.val []) (qs.getD j.val []) ^^
            (delta.getD j.val false && resp.ys.getD t.val false)) := by
  simp [checkSetupResp, List.all_eq_true, List.mem_finRange]

private theorem ofList_ofFn_ofList_le {c L : ℕ} (h : c ≤ L) (r : List Bool) :
    ofList c (List.ofFn (ofList L r)) = ofList c r := funext fun i => by
  simp [ofList, Nat.lt_of_lt_of_le i.isLt h]

/-- Honest setup consistency completeness: `mkSetupResp` always passes `checkSetupResp`. -/
theorem checkSetupResp_honest {c κ : ℕ} {delta r : List Bool} {m0s qs es : List (List Bool)}
    (hq : ∀ j : Fin (4 * κ),
      qs.getD j.val [] =
        if delta.getD j.val false then listXor (c + κ) [m0s.getD j.val [], r]
        else m0s.getD j.val []) :
    checkSetupResp c κ delta qs es (mkSetupResp c κ r m0s es) = true := by
  rw [checkSetupResp_eq_true_iff]
  intro t j
  rw [hq j, checkVal_select t.isLt, listXor_pair_self_left]
  simp only [mkSetupResp, List.getD_eq_getElem?_getD, List.getElem?_ofFn, t.isLt, j.isLt,
    ↓reduceDIte, Option.getD_some, checkVal, dotMain,
    ofList_ofFn_ofList_le (Nat.le_add_right c κ), ofList, show c + t.val < c + κ by omega]
  exact (by decide : ∀ a b c : Bool, a = ((a ^^ (b && c)) ^^ (b && c))) _ _ _

/-- Build committer `0`'s opening tag vector `T[j] = ⨁_{id ∈ ids} M_{j,0}[id]`. -/
@[expose] def mkOpenTag (κ : ℕ) (m0s : List (List Bool)) (ids : List ℕ) : List Bool :=
  List.ofFn fun j : Fin (4 * κ) => xorList (m0s.getD j.val []) ids

/-- Verifier `1`'s opening check on `(ids, y, tag)`. -/
@[expose] def checkOpenMsg (κ : ℕ) (delta : List Bool) (qs : List (List Bool))
    (recvD : ℕ → Option Bool) (ids : List ℕ) (y : Bool) (tag : List Bool) : Bool :=
  (List.finRange (4 * κ)).all fun j =>
    tag.getD j.val false ==
      (xorList (qs.getD j.val []) ids ^^
        (delta.getD j.val false && (y ^^ xorBits recvD ids)))

theorem checkOpenMsg_eq_true_iff (κ : ℕ) (delta : List Bool) (qs : List (List Bool))
    (recvD : ℕ → Option Bool) (ids : List ℕ) (y : Bool) (tag : List Bool) :
    checkOpenMsg κ delta qs recvD ids y tag = true ↔
      ∀ j : Fin (4 * κ),
        tag.getD j.val false =
          (xorList (qs.getD j.val []) ids ^^
            (delta.getD j.val false && (y ^^ xorBits recvD ids))) := by
  simp [checkOpenMsg, List.all_eq_true, List.mem_finRange]

/-- Honest linear-opening completeness: `mkOpenTag` with `y = xorBits bits ids` always passes
`checkOpenMsg`. -/
theorem checkOpenMsg_honest {c κ : ℕ} {delta r : List Bool} {m0s qs : List (List Bool)}
    {bits recvD : ℕ → Option Bool} {ids : List ℕ}
    (hids : ∀ id ∈ ids, id < c)
    (hd : ∀ id ∈ ids, recvD id = some ((bits id).getD false ^^ r.getD id false))
    (hq : ∀ j : Fin (4 * κ),
      qs.getD j.val [] =
        if delta.getD j.val false then listXor (c + κ) [m0s.getD j.val [], r]
        else m0s.getD j.val []) :
    checkOpenMsg κ delta qs recvD ids (xorBits bits ids) (mkOpenTag κ m0s ids) = true := by
  have hxorD : xorBits recvD ids = (xorBits bits ids ^^ xorList r ids) := by
    rw [← linVec_dotProduct_eq_xorBits recvD hids, ← linVec_dotProduct_eq_xorBits bits hids,
      ← linVec_dotProduct_ofList r hids, ← Bool.add_eq_xor, ← dotProduct_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ∈ ids
    · simp [hd i.val hi, ofList, Bool.add_eq_xor]
    · simp [linVec_apply_of_notMem hi, Bool.mul_eq_and]
  rw [checkOpenMsg_eq_true_iff]
  intro j
  have hxr : xorList (List.ofFn (ofList (c + κ) r)) ids = xorList r ids := by
    rw [← linVec_dotProduct_ofList _ hids, ofList_ofFn_ofList_le (Nat.le_add_right c κ),
      linVec_dotProduct_ofList r hids]
  rw [hq j, xorList_select (L := c + κ) _ _ _ fun id hid => Nat.lt_of_lt_of_le (hids id hid)
    (Nat.le_add_right c κ), listXor_pair_self_left, hxr, hxorD]
  simp only [mkOpenTag, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
    Option.getD_some]
  exact (by decide : ∀ a b c d : Bool, a = ((a ^^ (b && c)) ^^ (b && (d ^^ (d ^^ c))))) _ _ _ _

end HCom

/-! ### Hybrid protocol `hComHybrid0` and composed protocol `hComProtocol0` -/

/-- Dynamic-SID `fotFixedLen`-hybrid protocol realizing `fHCom 0 cap` (committer `0`, verifier `1`).
-/
@[expose] def hComHybrid0 (cap : ℕ → ℕ) :
    DynHybridProtocol ℕ 2 HComInput HComOutput HComNetQ HComNetR
      (OTInput (List Bool)) (OTOutput (List Bool)) :=
  fun κ C =>
    let c := cap κ
    let m := hComOTCount κ
    let L := hComOTLen cap κ
    { State := HComHybridState
      init := pure {}
      handle q s :=
        match q with
        | .inl (i, x) =>
          if i = 0 then
            if (0 : Fin 2) ∈ C then pure (none, s)
            else match x with
              | .commit id b =>
                if id < c && (s.sender.bits id).isNone then
                  pure (none, { s with sender :=
                    { s.sender with bits := Function.update s.sender.bits id (some b) } })
                else pure (none, s)
              | .openLin ids =>
                if ids.all (fun id => (s.sender.bits id).isSome) then
                  pure (none, { s with sender :=
                    { s.sender with
                      opened := Function.update s.sender.opened ids
                        (some (xorBits s.sender.bits ids)) } })
                else pure (none, s)
              | .queryCommit _ | .queryOpen _ => pure (none, s)
          else
            if (1 : Fin 2) ∈ C then pure (none, s)
            else match x with
              | .queryCommit id =>
                pure (if (s.receiver.recvD id).isSome then some (.committed id)
                  else if s.receiver.aborted then some .aborted else none, s)
              | .queryOpen ids =>
                pure (match s.receiver.recvOpen ids with
                  | some y => some (.openedLin ids y)
                  | none => if s.receiver.aborted then some .aborted else none, s)
              | .commit _ _ | .openLin _ => pure (none, s)
        | .inr .startCommitterSetup =>
          if (0 : Fin 2) ∈ C || s.sender.setup.isSome then pure (.ack, s)
          else do
            let r ← ProbOracleComp.sample (uniformBits L)
            let m0s ← ProbOracleComp.sample (OracleComp.replicate m (uniformBits L))
            sendStringOTLoop L r m0s m
            return (.ack, { s with sender := { s.sender with setup := some (r, m0s) } })
        | .inr .startVerifierSetup =>
          if (1 : Fin 2) ∈ C || s.receiver.delta.isSome then pure (.ack, s)
          else do
            let delta ← ProbOracleComp.sample (uniformBits m)
            chooseStringOTLoop delta m
            return (.ack, { s with receiver := { s.receiver with delta := some delta } })
        | .inr .sendSetupChallenge =>
          if (1 : Fin 2) ∈ C then pure (.challenge none, s)
          else match s.receiver.chal with
            | some (_, es) => pure (.challenge (some es), s)
            | none =>
              if s.receiver.aborted || s.receiver.delta.isNone then pure (.challenge none, s)
              else do
                match ← pollStringOTLoop m with
                | .ready qs =>
                  let es ← ProbOracleComp.sample (OracleComp.replicate κ (uniformBits c))
                  return (.challenge (some es),
                    { s with receiver := { s.receiver with chal := some (qs, es) } })
                | .aborted =>
                  return (.challenge none,
                    { s with receiver := { s.receiver with aborted := true } })
                | .pending => return (.challenge none, s)
        | .inr (.sendSetupResponse es) =>
          if (0 : Fin 2) ∈ C then pure (.setupResp none, s)
          else match s.sender.setupResp with
            | some resp => pure (.setupResp (some resp), s)
            | none =>
              let authOk := if (1 : Fin 2) ∈ C then true
                else match s.receiver.chal with | some (_, es') => es == es' | none => false
              match s.sender.setup with
              | some (r, m0s) =>
                if authOk && es.length == κ then
                  let resp := mkSetupResp c κ r m0s es
                  pure (.setupResp (some resp),
                    { s with sender := { s.sender with setupResp := some resp } })
                else pure (.setupResp none, s)
              | none => pure (.setupResp none, s)
        | .inr (.verifySetup resp) =>
          if (1 : Fin 2) ∈ C || s.receiver.aborted || s.receiver.setupPassed then pure (.ack, s)
          else match s.receiver.delta, s.receiver.chal with
            | some delta, some (qs, es) =>
              let authOk := if (0 : Fin 2) ∈ C then true else s.sender.setupResp == some resp
              if !authOk then pure (.ack, s)
              else if checkSetupResp c κ delta qs es resp then
                pure (.ack, { s with receiver := { s.receiver with setupPassed := true } })
              else
                pure (.ack, { s with receiver := { s.receiver with aborted := true } })
            | _, _ => pure (.ack, s)
        | .inr (.sendCommit id) =>
          if (0 : Fin 2) ∈ C then pure (.commitBit none, s)
          else match s.sender.sentD id with
            | some d => pure (.commitBit (some d), s)
            | none =>
              match s.sender.setup, s.sender.bits id with
              | some (r, _), some b =>
                let d := b ^^ r.getD id false
                pure (.commitBit (some d), { s with sender :=
                  { s.sender with sentD := Function.update s.sender.sentD id (some d) } })
              | _, _ => pure (.commitBit none, s)
        | .inr (.recvCommit id d) =>
          if (1 : Fin 2) ∈ C || s.receiver.aborted || !s.receiver.setupPassed ||
              !(id < c) || (s.receiver.recvD id).isSome then pure (.ack, s)
          else
            let authOk := if (0 : Fin 2) ∈ C then true else s.sender.sentD id == some d
            if authOk then
              pure (.ack, { s with receiver :=
                { s.receiver with recvD := Function.update s.receiver.recvD id (some d) } })
            else pure (.ack, s)
        | .inr (.sendOpen ids) =>
          if (0 : Fin 2) ∈ C then pure (.openMsg none, s)
          else match s.sender.sentOpen ids with
            | some msg => pure (.openMsg (some msg), s)
            | none =>
              match s.sender.setup, s.sender.opened ids with
              | some (_, m0s), some y =>
                if ids.all (fun id => (s.sender.sentD id).isSome) then
                  let tag := mkOpenTag κ m0s ids
                  pure (.openMsg (some (y, tag)), { s with sender :=
                    { s.sender with
                      sentOpen := Function.update s.sender.sentOpen ids (some (y, tag)) } })
                else pure (.openMsg none, s)
              | _, _ => pure (.openMsg none, s)
        | .inr (.recvOpen ids y tag) =>
          if (1 : Fin 2) ∈ C || s.receiver.aborted || !s.receiver.setupPassed ||
              (s.receiver.recvOpen ids).isSome ||
              !ids.all (fun id => (s.receiver.recvD id).isSome) then pure (.ack, s)
          else match s.receiver.delta, s.receiver.chal with
            | some delta, some (qs, _) =>
              let authOk := if (0 : Fin 2) ∈ C then true
                else s.sender.sentOpen ids == some (y, tag)
              if !authOk then pure (.ack, s)
              else if checkOpenMsg κ delta qs s.receiver.recvD ids y tag then
                pure (.ack, { s with receiver :=
                  { s.receiver with
                    recvOpen := Function.update s.receiver.recvOpen ids (some y) } })
              else
                pure (.ack, { s with receiver := { s.receiver with aborted := true } })
            | _, _ => pure (.ack, s) }

/-- Composed `fotFixedLen`-hybrid protocol realizing `fHCom 0 cap`. -/
abbrev hComProtocol0 (cap : ℕ → ℕ) :=
  composeDyn (hComHybrid0 cap) (fotFixedLen (hComOTLen cap)).toProtocol

/-! ### Capacity-independent polynomial call-budget bounds -/

/-- Every activation of `hComHybrid0 cap` makes at most `8 * κ + 1` calls (independent of `cap`).
-/
theorem hComHybrid0_polyBounded (cap : ℕ → ℕ) :
    (hComHybrid0 cap).PolyBounded (8 * Polynomial.X + 1) := fun κ C => by
  rw [show (8 * Polynomial.X + 1 : Polynomial ℕ).eval κ = 8 * κ + 1 by simp]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  have hp {α : Type} (x : α) :
      OracleComp.IsQueryBounded (pure x : ProbOracleComp StringOTDynSpec α) (8 * κ + 1) :=
    .pure x _
  rcases q with ⟨i, x⟩ | nq
  · dsimp only [hComHybrid0, StateT.run]
    repeat (first | exact hp _ | split)
  · cases nq <;> dsimp only [hComHybrid0, StateT.run, hComOTCount, hComOTLen] <;>
      repeat (first | exact hp _ | split)
    · exact ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind fun _ =>
        (Machine.isQueryBounded_sample
          (isQueryBounded_replicate_uniformBits (4 * κ) _)).bind fun _ =>
          (sendStringOTLoop_isQueryBounded _ _ _ (4 * κ)).bind_pure).mono (by omega)
    · exact ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind fun _ =>
        (chooseStringOTLoop_isQueryBounded _ (4 * κ)).bind_pure).mono (by omega)
    · refine ((pollStringOTLoop_isQueryBounded (4 * κ)).bind (m := κ) fun res => ?_).mono
        (by omega)
      cases res with
      | ready _ =>
        exact (Machine.isQueryBounded_sample
          (isQueryBounded_replicate_uniformBits κ _)).bind_pure
      | aborted | pending => exact .pure _ κ

/-- `hComProtocol0 cap` has capacity-independent polynomial call budget `8 * X + 2`. -/
theorem hComProtocol0_polyBounded (cap : ℕ → ℕ) :
    (hComProtocol0 cap).PolyBounded (8 * Polynomial.X + 2) :=
  (composeDyn_polyBounded (hComHybrid0_polyBounded cap)
      (fotFixedLen_polyBounded (hComOTLen cap))).mono fun κ => by
    simp

/-! ### Checked honest-execution and non-abortability boundary witnesses -/

/-- At `C = ∅`, once setup has passed (`setupPassed = true`, `aborted = false`, with setup,
delta, and challenge populated and any published opening passing `checkOpenMsg`), no outer
network query `nq : HComNetQ` can set `s.receiver.aborted = true`. -/
private theorem hComHybrid0_empty_not_aborted (cap : ℕ → ℕ) (κ : ℕ) (s : HComHybridState)
    (hsetup : s.sender.setup.isSome = true) (hdelta : s.receiver.delta.isSome = true)
    (hchal : s.receiver.chal.isSome = true) (hsp : s.receiver.setupPassed = true)
    (hab : s.receiver.aborted = false)
    (hopen : ∀ ids y tag delta qs es, s.sender.sentOpen ids = some (y, tag) →
      s.receiver.delta = some delta → s.receiver.chal = some (qs, es) →
      checkOpenMsg κ delta qs s.receiver.recvD ids y tag = true)
    (nq : HComNetQ) :
    ∃ r s', ((hComHybrid0 cap κ ∅).handle (.inr nq)).run s = pure (r, s') ∧
      s'.receiver.aborted = false := by
  cases nq with
  | startCommitterSetup => exact ⟨.ack, s, by simp [hComHybrid0, StateT.run, hsetup], hab⟩
  | startVerifierSetup => exact ⟨.ack, s, by simp [hComHybrid0, StateT.run, hdelta], hab⟩
  | sendSetupChallenge =>
    obtain ⟨⟨_, es⟩, hc⟩ := Option.isSome_iff_exists.mp hchal
    exact ⟨.challenge (some es), s, by simp [hComHybrid0, StateT.run, hc], hab⟩
  | sendSetupResponse es =>
    dsimp only [hComHybrid0, StateT.run]
    simp only [Finset.notMem_empty, ↓reduceIte]
    cases s.sender.setupResp <;> cases s.sender.setup <;> split_ifs <;> exact ⟨_, _, rfl, hab⟩
  | verifySetup resp => exact ⟨.ack, s, by simp [hComHybrid0, StateT.run, hsp], hab⟩
  | sendCommit id =>
    dsimp only [hComHybrid0, StateT.run]
    simp only [Finset.notMem_empty, ↓reduceIte]
    cases s.sender.sentD id <;> cases s.sender.setup <;> cases s.sender.bits id <;>
      exact ⟨_, _, rfl, hab⟩
  | recvCommit id d =>
    dsimp only [hComHybrid0, StateT.run]
    split_ifs <;> exact ⟨_, _, rfl, hab⟩
  | sendOpen ids =>
    dsimp only [hComHybrid0, StateT.run]
    simp only [Finset.notMem_empty, ↓reduceIte]
    cases s.sender.sentOpen ids <;> cases s.sender.setup <;> cases s.sender.opened ids <;>
      split_ifs <;> exact ⟨_, _, rfl, hab⟩
  | recvOpen ids y tag =>
    dsimp only [hComHybrid0, StateT.run]
    simp only [Finset.notMem_empty, ↓reduceIte]
    obtain ⟨delta, hd⟩ := Option.isSome_iff_exists.mp hdelta
    obtain ⟨⟨qs, es⟩, hc⟩ := Option.isSome_iff_exists.mp hchal
    simp only [hd, hc]
    split_ifs with hguard hnotauth hck
    · exact ⟨_, _, rfl, hab⟩
    · exact ⟨_, _, rfl, hab⟩
    · exact ⟨_, _, rfl, hab⟩
    · exfalso
      have hauth : s.sender.sentOpen ids = some (y, tag) := by
        simpa [Bool.not_eq_true', beq_iff_eq] using hnotauth
      exact hck (hopen ids y tag delta qs es hauth hd hc)

/-- Positive honest commit-and-open completeness witness at `cap := fun _ => 1`, `κ := 1`, `C = ∅`.
-/
private example :
    let r : List Bool := [true, false]
    let m0s : List (List Bool) := [[false, true], [true, false], [true, true], [false, false]]
    let delta : List Bool := [true, false, true, false]
    let qs : List (List Bool) := List.ofFn fun j : Fin 4 =>
      if delta.getD j.val false then listXor 2 [m0s.getD j.val [], r] else m0s.getD j.val []
    let es : List (List Bool) := [[true]]
    let resp := mkSetupResp 1 1 r m0s es
    let d : Bool := true ^^ r.getD 0 false
    let tag := mkOpenTag 1 m0s [0]
    let upd {α β : Type} [DecidableEq α] (k : α) (v : β) : α → Option β :=
      Function.update (fun _ => none) k (some v)
    let sPre : HComHybridState :=
      { sender := { setup := some (r, m0s) }
        receiver := { delta := some delta, chal := some (qs, es) } }
    let sResp := { sPre with sender := { sPre.sender with setupResp := some resp } }
    let sPass := { sResp with receiver := { sResp.receiver with setupPassed := true } }
    let sCom := { sPass with sender := { sPass.sender with bits := upd 0 true } }
    let sSentD := { sCom with sender := { sCom.sender with sentD := upd 0 d } }
    let sRecvD := { sSentD with receiver := { sSentD.receiver with recvD := upd 0 d } }
    let sOpen := { sRecvD with sender := { sRecvD.sender with opened := upd [0] true } }
    let sSentOpen := { sOpen with sender := { sOpen.sender with sentOpen := upd [0] (true, tag) } }
    let sRecvOpen :=
      { sSentOpen with receiver := { sSentOpen.receiver with recvOpen := upd [0] true } }
    let h := (hComHybrid0 (fun _ => 1) 1 ∅).handle
    (h (.inr (.sendSetupResponse es))).run sPre = pure (.setupResp (some resp), sResp) ∧
    (h (.inr (.verifySetup resp))).run sResp = pure (.ack, sPass) ∧
    (h (.inl (0, .commit 0 true))).run sPass = pure (none, sCom) ∧
    (h (.inr (.sendCommit 0))).run sCom = pure (.commitBit (some d), sSentD) ∧
    (h (.inr (.recvCommit 0 d))).run sSentD = pure (.ack, sRecvD) ∧
    (h (.inl (0, .openLin [0]))).run sRecvD = pure (none, sOpen) ∧
    (h (.inr (.sendOpen [0]))).run sOpen = pure (.openMsg (some (true, tag)), sSentOpen) ∧
    (h (.inr (.recvOpen [0] true tag))).run sSentOpen = pure (.ack, sRecvOpen) ∧
    (h (.inl (1, .queryCommit 0))).run sRecvOpen = pure (some (.committed 0), sRecvOpen) ∧
    (h (.inl (1, .queryOpen [0]))).run sRecvOpen = pure (some (.openedLin [0] true), sRecvOpen) :=
  by
  intro r m0s delta qs es resp d tag upd sPre sResp sPass sCom sSentD sRecvD sOpen sSentOpen
    sRecvOpen h
  have hsetupOk : checkSetupResp 1 1 delta qs es resp = true := by decide
  have hopenOk : checkOpenMsg 1 delta qs (Function.update (fun _ => none) 0 (some d)) [0] true tag =
      true := by decide
  refine ⟨by simp [h, hComHybrid0, StateT.run, sPre, sResp, es, resp],
    by simp [h, hComHybrid0, StateT.run, sPre, sResp, sPass, hsetupOk],
    by simp [h, hComHybrid0, StateT.run, sPre, sResp, sPass, sCom, upd],
    by simp [h, hComHybrid0, StateT.run, sPre, sResp, sPass, sCom, sSentD, upd, d],
    by simp [h, hComHybrid0, StateT.run, sPre, sResp, sPass, sCom, sSentD, sRecvD, upd],
    by simp [h, hComHybrid0, StateT.run, sPre, sResp, sPass, sCom, sSentD, sRecvD, sOpen, upd,
      xorBits],
    by simp [h, hComHybrid0, StateT.run, sPre, sResp, sPass, sCom, sSentD, sRecvD, sOpen,
      sSentOpen, upd, tag],
    by simp [h, hComHybrid0, StateT.run, sPre, sResp, sPass, sCom, sSentD, sRecvD, sOpen,
      sSentOpen, sRecvOpen, upd, hopenOk],
    by simp [h, hComHybrid0, StateT.run, sPre, sResp, sPass, sCom, sSentD, sRecvD, sOpen,
      sSentOpen, sRecvOpen, upd],
    by simp [h, hComHybrid0, StateT.run, sPre, sResp, sPass, sCom, sSentD, sRecvD, sOpen,
      sSentOpen, sRecvOpen, upd]⟩

/-- Negative boundary witness at `cap := fun _ => 1`, `κ := 1`: at `C = ∅`, once setup passes no
outer network query can set `aborted = true` (before or after `sendOpen`) and `queryOpen [0]`
returns `none` prior to `recvOpen`, whereas at `C = {0}` an invalid `recvOpen` aborts verifier `1`.
-/
private example :
    let r : List Bool := [true, false]
    let m0s : List (List Bool) := [[false, true], [true, false], [true, true], [false, false]]
    let delta : List Bool := [true, false, true, false]
    let qs : List (List Bool) := List.ofFn fun j : Fin 4 =>
      if delta.getD j.val false then listXor 2 [m0s.getD j.val [], r] else m0s.getD j.val []
    let es : List (List Bool) := [[true]]
    let d : Bool := true ^^ r.getD 0 false
    let tag := mkOpenTag 1 m0s [0]
    let upd {α β : Type} [DecidableEq α] (k : α) (v : β) : α → Option β :=
      Function.update (fun _ => none) k (some v)
    let sOpen : HComHybridState :=
      { sender :=
          { bits := upd 0 true, opened := upd [0] true, setup := some (r, m0s)
            setupResp := some (mkSetupResp 1 1 r m0s es), sentD := upd 0 d }
        receiver :=
          { delta := some delta, chal := some (qs, es), setupPassed := true, recvD := upd 0 d } }
    let sSentOpen := { sOpen with sender := { sOpen.sender with sentOpen := upd [0] (true, tag) } }
    let sAb := { sOpen with receiver := { sOpen.receiver with aborted := true } }
    ((hComHybrid0 (fun _ => 1) 1 ∅).handle (.inl (1, .queryOpen [0]))).run sOpen =
      pure (none, sOpen) ∧
    (∀ nq : HComNetQ, ∃ r' s', ((hComHybrid0 (fun _ => 1) 1 ∅).handle (.inr nq)).run sOpen =
      pure (r', s') ∧ s'.receiver.aborted = false) ∧
    (∀ nq : HComNetQ, ∃ r' s', ((hComHybrid0 (fun _ => 1) 1 ∅).handle (.inr nq)).run sSentOpen =
      pure (r', s') ∧ s'.receiver.aborted = false) ∧
    ((hComHybrid0 (fun _ => 1) 1 {0}).handle
      (.inr (.recvOpen [0] false [false, false, false, false]))).run sOpen = pure (.ack, sAb) ∧
    ((hComHybrid0 (fun _ => 1) 1 {0}).handle (.inl (1, .queryOpen [0]))).run sAb =
      pure (some .aborted, sAb) := by
  intro r m0s delta qs es d tag upd sOpen sSentOpen sAb
  have hopenOk : checkOpenMsg 1 delta qs (upd 0 d) [0] true tag = true := by decide
  have hbadOk : checkOpenMsg 1 delta qs (upd 0 d) [0] false
      [false, false, false, false] = false := by decide
  refine ⟨by simp [hComHybrid0, StateT.run, sOpen],
    hComHybrid0_empty_not_aborted (fun _ => 1) 1 sOpen rfl rfl rfl rfl rfl
      (fun _ _ _ _ _ _ h => by cases h), ?_, ?_,
    by simp [hComHybrid0, StateT.run, sOpen, sAb]⟩
  · refine hComHybrid0_empty_not_aborted (fun _ => 1) 1 sSentOpen rfl rfl rfl rfl rfl
      fun ids y' tag' δ' qs' es' hso hδ hch => ?_
    by_cases hids : ids = [0]
    · subst hids
      simp only [sSentOpen, upd, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hso
      obtain ⟨rfl, rfl⟩ := hso
      obtain rfl : δ' = delta := Option.some.inj hδ.symm
      obtain ⟨rfl, rfl⟩ : qs' = qs ∧ es' = es := Prod.mk.inj (Option.some.inj hch.symm)
      exact hopenOk
    · simp [sSentOpen, upd, Function.update_of_ne hids] at hso
  · have hrecv : (upd 0 d 0).isSome = true := by simp [upd]
    simp [hComHybrid0, StateT.run, sOpen, sAb, hrecv, hbadOk]

end Cslib.Crypto.Protocols.UC
