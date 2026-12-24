/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalRO
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ObservableRO
public import CslibFrontier.Crypto.Protocols.UC.HetMultiSession
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Localize
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# `PAKE-to-aPAKE` Compiler Protocols in Local-RO and Global-RO Hybrid Models

This module constructs the canonical salted-hash `PAKE-to-aPAKE` compiler (registration stores
`(salt, rw := RO(uid, salt, pw))` at the server; login sends `salt` to the client, computes
`rw' := RO(uid, salt, pw')`, invokes `fpakeBundle`, and exchanges simultaneous directional key
confirmation tags `(kcS, kcC)`) from one shared stateful core (`pakeToApakeCore`) instantiated in
three UC hybrid models:

1. **Local programmable-RO `(fpake, fro)`-hybrid (`pakeToApakeLocalProtocol`):** Composed via
   `composeHetFamily` with subroutine `0 ↦ fpakeBundle` and subroutine `1 ↦ froBits`.
2. **Global non-programmable `(fpake, UC.gRO)`-hybrid (`pakeToApakeGROProtocol`):** Composed via
   `gCompose` over the shared bitstring random oracle `UC.gRO outLen`.
3. **Global observable non-programmable `(fpake, ObservableRO.obsResource)`-hybrid
   (`pakeToApakeGOROProtocol`):** Composed via `gCompose` over the authenticated component view
   `GOROInsideSpec outBits` (`GlobalPort.Inside Set.univ`), installed onto `goroSetup outBits`
   (`ObservableRO.obsResource` with `crossSessionLog`, so honest same-session party calls are not
   logged while environment and adversary calls are logged) via
   `GlobalPort.bindTarget (GlobalPort.inside Set.univ)`.

All three instantiations share identical party logic, satisfy strict inter-party state isolation
across login and session handlers (while `storePwdFile` on honest client `1` reads and writes
`s.files` and reads `s.serverCorrupt` to model the atomic registration handoff matching
`fapakeOnInput`), and carry explicit constant polynomial call-budget certificates for the positive
`PAKE-to-aPAKE` realization theorems tracked in #18075.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.extractBundle`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeCore`: shared pull-based machine core
  parameterized by `fpake` party calls and random-oracle queries.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeSubIn`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeSubOut`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeSubBackQ`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeSubBackR`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeSubFuncs`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeSubProtocols`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEtoAPAKELocalNetQ`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEtoAPAKELocalNetR`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeLocalHybrid`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeLocalProtocol`: local `(fpake, fro)`-hybrid
  compiler protocol.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEtoAPAKEGlobalNetQ`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEtoAPAKEGlobalNetR`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeGROHybrid`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeGROProtocol`: `(fpake, UC.gRO)`-hybrid global
  protocol.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.GOROVal`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.GOROSpec`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.GOROInsideSpec`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.goroSetup`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeGOROHybrid`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeGOROProtocol`:
  `(fpake, ObservableRO.obsResource)`-hybrid global protocol over the authenticated component view
  `GOROInsideSpec`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeCore_isBounded`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeLocalHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeLocalProtocol_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeGROHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeGROProtocol_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeGOROHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeGOROProtocol_polyBounded`: constant polynomial
  call budgets for every hybrid and composed protocol.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.goroSetup_polyBounded`: unit call budget for `goroSetup`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.ObservableRO
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)

/-! ### Shared `PAKE-to-aPAKE` protocol core -/

/-- Extract a delivered `PAKEKeyBundle` from a `fpakeBundle` party-port reply. -/
@[expose] def extractBundle : Option (PAKEOutput PAKEKeyBundle) → Option PAKEKeyBundle
  | some (.key b) => some b
  | none => none

/-- Shared pull-based `PAKE-to-aPAKE` machine core parameterized by:
- `allowEnvCompromise`: whether honest server `0` honors `compromiseFile uid`;
- `saltLen`: salt length schedule `ℕ → ℕ`;
- `keyLen`: session key length schedule `ℕ → ℕ` enforced during key confirmation;
- `pakeCall`: invoking `fpakeBundle` on party `p : Fin 2` with `PAKEInput`;
- `roCall`: invoking the random oracle on party `p : Fin 2` with `PAKEtoAPAKEHashQuery`. -/
@[expose] def pakeToApakeCore {ι : Type} {Spec : ι → Type}
    (allowEnvCompromise : Bool) (saltLen keyLen : ℕ → ℕ)
    (pakeCall : Fin 2 → PAKEInput → ProbOracleComp Spec (Option (PAKEOutput PAKEKeyBundle)))
    (roCall : Fin 2 → PAKEtoAPAKEHashQuery → ProbOracleComp Spec (List Bool))
    (κ : ℕ) (C : Finset (Fin 2)) :
    Machine Spec (protocolSpec 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKENetQ PAKEtoAPAKENetR) where
  State := PAKEtoAPAKEState
  init := pure {
    secParam := κ
    serverCorrupt := decide ((0 : Fin 2) ∈ C)
    clientCorrupt := decide ((1 : Fin 2) ∈ C)
  }
  handle q s :=
    match q with
    | .inl (i, x) =>
      if i ∈ C then pure (none, s)
      else match x with
        | .storePwdFile uid pw =>
          match s.getFile uid with
          | some _ => pure (none, s)
          | none => do
            let salt ← ProbOracleComp.sample (BitString.uniformBits (saltLen κ))
            let rw ← roCall i { uid := uid, salt := salt, pw := pw }
            let entry : PwdFileEntry := { salt := salt, rw := rw, compromised := s.serverCorrupt }
            return (none, s.setFile uid entry)
        | .compromiseFile uid =>
          if allowEnvCompromise && decide (i = 0) then
            match s.getFile uid with
            | some f => pure (none, s.setFile uid { f with compromised := true })
            | none => pure (none, s)
          else pure (none, s)
        | .serverSession sid uid =>
          if i = 0 then
            match s.getFile uid, s.getServer sid with
            | some f, none => do
              let _ ← pakeCall 0 (.newSession sid f.rw)
              return (none, s.setServer sid { uid := uid, salt := f.salt })
            | _, _ => pure (none, s)
          else pure (none, s)
        | .clientSession sid uid pw =>
          if i = 1 then
            match s.getClient sid with
            | none => pure (none, s.setClient sid { uid := uid, pw := pw })
            | some _ => pure (none, s)
          else pure (none, s)
        | .poll sid =>
          if i = 0 then pure ((s.getServer sid).bind ServerSessionRec.outcome, s)
          else pure ((s.getClient sid).bind ClientSessionRec.outcome, s)
    | .inr nq =>
      match nq with
      | .readPwdFile uid =>
        match s.getFile uid with
        | some f =>
          if f.compromised then pure (.pwdFile (some (f.salt, f.rw)), s)
          else pure (.pwdFile none, s)
        | none => pure (.pwdFile none, s)
      | .readServerSalt sid =>
        if (0 : Fin 2) ∈ C then pure (.serverSalt none, s)
        else
          match s.getServer sid with
          | some r => pure (.serverSalt (some (r.uid, r.salt)), s)
          | none => pure (.serverSalt none, s)
      | .deliverSalt sid salt =>
        if (1 : Fin 2) ∈ C then pure (.ack false, s)
        else
          match s.getClient sid with
          | some r =>
            match r.salt with
            | none => do
              let rw ← roCall 1 { uid := r.uid, salt := salt, pw := r.pw }
              let _ ← pakeCall 1 (.newSession sid rw)
              return (.ack true, s.setClient sid { r with salt := some salt })
            | some _ => pure (.ack false, s)
          | none => pure (.ack false, s)
      | .readServerConfirm sid =>
        if (0 : Fin 2) ∈ C then pure (.confirmTag none, s)
        else
          match s.getServer sid with
          | some _ => do
            let out ← pakeCall 0 (.poll sid)
            return (.confirmTag ((extractBundle out).map PAKEKeyBundle.kcS), s)
          | none => pure (.confirmTag none, s)
      | .readClientConfirm sid =>
        if (1 : Fin 2) ∈ C then pure (.confirmTag none, s)
        else
          match s.getClient sid with
          | some r =>
            if r.salt.isSome then do
              let out ← pakeCall 1 (.poll sid)
              return (.confirmTag ((extractBundle out).map PAKEKeyBundle.kcC), s)
            else pure (.confirmTag none, s)
          | none => pure (.confirmTag none, s)
      | .deliverServerConfirm sid tagS =>
        if (1 : Fin 2) ∈ C then pure (.ack false, s)
        else
          match s.getClient sid with
          | some r =>
            if r.salt.isSome && r.outcome.isNone then do
              let out ← pakeCall 1 (.poll sid)
              match extractBundle out with
              | some b =>
                let dec : APAKEOutput (List Bool) :=
                  if tagS = b.kcS ∧ b.key.length = keyLen κ then .key b.key else .abort
                return (.ack true, s.setClient sid { r with outcome := some dec })
              | none => return (.ack false, s)
            else pure (.ack false, s)
          | none => pure (.ack false, s)
      | .deliverClientConfirm sid tagC =>
        if (0 : Fin 2) ∈ C then pure (.ack false, s)
        else
          match s.getServer sid with
          | some r =>
            if r.outcome.isNone then do
              let out ← pakeCall 0 (.poll sid)
              match extractBundle out with
              | some b =>
                let dec : APAKEOutput (List Bool) :=
                  if tagC = b.kcC ∧ b.key.length = keyLen κ then .key b.key else .abort
                return (.ack true, s.setServer sid { r with outcome := some dec })
              | none => return (.ack false, s)
            else pure (.ack false, s)
          | none => pure (.ack false, s)

/-- Per-activation call budget of `pakeToApakeCore`: whenever `pakeCall` and `roCall` each make at
most `1` call, `pakeToApakeCore` makes at most `2` calls per activation (`storePwdFile` uses `1`
salt draw + `1` RO call; `deliverSalt` uses `1` RO call + `1` `fpake` call; every other branch uses
at most `1` call). -/
theorem pakeToApakeCore_isBounded {ι : Type} {Spec : ι → Type}
    (allowEnvCompromise : Bool) (saltLen keyLen : ℕ → ℕ)
    (pakeCall : Fin 2 → PAKEInput → ProbOracleComp Spec (Option (PAKEOutput PAKEKeyBundle)))
    (roCall : Fin 2 → PAKEtoAPAKEHashQuery → ProbOracleComp Spec (List Bool))
    (hpake : ∀ p x, OracleComp.IsQueryBounded (pakeCall p x) 1)
    (hro : ∀ p q, OracleComp.IsQueryBounded (roCall p q) 1)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (pakeToApakeCore allowEnvCompromise saltLen keyLen pakeCall roCall κ C).IsBounded 2 := by
  have hpure : ∀ {α : Type} (a : α), OracleComp.IsQueryBounded (pure a : ProbOracleComp Spec α) 2 :=
    fun a => OracleComp.IsCostBounded.pure a 2
  have hbind1 : ∀ {α β : Type} {p : ProbOracleComp Spec α} {k : α → ProbOracleComp Spec β},
      OracleComp.IsQueryBounded p 1 → (∀ a, OracleComp.IsQueryBounded (k a) 0) →
      OracleComp.IsQueryBounded (p >>= k) 2 :=
    fun hp hk => (hp.bind hk).mono (by omega)
  have hbind2 : ∀ {α β γ : Type} {p : ProbOracleComp Spec α} {q : α → ProbOracleComp Spec β}
      {k : α → β → ProbOracleComp Spec γ},
      OracleComp.IsQueryBounded p 1 → (∀ a, OracleComp.IsQueryBounded (q a) 1) →
      (∀ a b, OracleComp.IsQueryBounded (k a b) 0) →
      OracleComp.IsQueryBounded (p >>= fun a => q a >>= k a) 2 :=
    fun hp hq hk => (hp.bind (m := 1) fun a => ((hq a).bind (hk a)).mono (by omega)).mono (by omega)
  refine ⟨OracleComp.IsCostBounded.pure _ 2, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | nq
  · dsimp only [pakeToApakeCore, StateT.run]
    by_cases hi : i ∈ C
    · rw [ite_eq_left hi]
      exact hpure _
    · rw [ite_eq_right hi]
      cases x with
      | storePwdFile uid pw =>
        dsimp only
        split
        · exact hpure _
        · exact hbind2 (Machine.isQueryBounded_sample (BitString.uniformBits_isQueryBounded _))
            (fun salt => hro i { uid := uid, salt := salt, pw := pw })
            (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
      | compromiseFile _ | clientSession _ _ _ | poll _ =>
        dsimp only
        repeat' split
        all_goals exact hpure _
      | serverSession sid _ =>
        dsimp only
        repeat' split
        all_goals first
          | exact hpure _
          | exact hbind1 (hpake 0 (.newSession sid _)) (fun _ => OracleComp.IsCostBounded.pure _ 0)
  · cases nq with
    | readPwdFile _ | readServerSalt _ =>
      dsimp only [pakeToApakeCore, StateT.run]
      repeat' split
      all_goals exact hpure _
    | deliverSalt sid _ =>
      dsimp only [pakeToApakeCore, StateT.run]
      repeat' split
      all_goals first
        | exact hpure _
        | exact hbind2 (hro 1 _) (fun rw => hpake 1 (.newSession sid rw))
            (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
    | readServerConfirm sid | readClientConfirm sid
    | deliverServerConfirm sid _ | deliverClientConfirm sid _ =>
      dsimp only [pakeToApakeCore, StateT.run]
      repeat' split
      all_goals first
        | exact hpure _
        | exact hbind1 (hpake _ (.poll sid)) fun out => by
            cases extractBundle out <;> exact OracleComp.IsCostBounded.pure _ 0

/-! ### 1. Local Programmable-RO `(fpake, fro)`-Hybrid Protocol -/

/-- Party input types of the heterogeneous `(fpakeBundle, froBits)` subroutine family: session `0`
is `fpakeBundle` (`PAKEInput`) and session `1` is `froBits` (`PAKEtoAPAKEHashQuery`). -/
abbrev pakeToApakeSubIn : Fin 2 → Type
  | 0 => PAKEInput
  | 1 => PAKEtoAPAKEHashQuery

/-- Party output types of the `(fpakeBundle, froBits)` subroutine family. -/
abbrev pakeToApakeSubOut : Fin 2 → Type
  | 0 => PAKEOutput PAKEKeyBundle
  | 1 => List Bool

/-- Backdoor query types of `(fpakeBundle, froBits)`. -/
abbrev pakeToApakeSubBackQ : Fin 2 → Type
  | 0 => PAKEBackQ PAKEKeyBundle
  | 1 => PAKEtoAPAKEHashQuery

/-- Backdoor reply types of `(fpakeBundle, froBits)`. -/
abbrev pakeToApakeSubBackR : Fin 2 → Type
  | 0 => PAKEBackR
  | 1 => List Bool

/-- The heterogeneous `(fpakeBundle, froBits)` ideal functionality family. -/
@[expose] def pakeToApakeSubFuncs (outLen keyLen kcLen : ℕ → ℕ) :
    (j : Fin 2) → IdealFunctionality 2 (pakeToApakeSubIn j) (pakeToApakeSubOut j)
      (pakeToApakeSubBackQ j) (pakeToApakeSubBackR j)
  | 0 => fpakeBundle keyLen kcLen
  | 1 => froBits outLen

/-- The heterogeneous `(fpakeBundle, froBits)` ideal protocol family. -/
abbrev pakeToApakeSubProtocols (outLen keyLen kcLen : ℕ → ℕ) :
    (j : Fin 2) → Protocol 2 (pakeToApakeSubIn j) (pakeToApakeSubOut j)
      (pakeToApakeSubBackQ j) (pakeToApakeSubBackR j) :=
  fun j => (pakeToApakeSubFuncs outLen keyLen kcLen j).toProtocol

/-- Unrouted network query type of `pakeToApakeLocalProtocol` (`composeHetFamily`). -/
abbrev PAKEtoAPAKELocalNetQ : Type :=
  HetMultiNetQ 2 PAKEtoAPAKENetQ fun j =>
    RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j)

/-- Unrouted network reply type of `pakeToApakeLocalProtocol` (`composeHetFamily`). -/
abbrev PAKEtoAPAKELocalNetR : Type :=
  PAKEtoAPAKENetR ⊕ ((j : Fin 2) × RoutedNetR (pakeToApakeSubOut j) (pakeToApakeSubBackR j))

/-- Heterogeneous `(fpakeBundle, froBits)`-hybrid outer machine of `PAKE-to-aPAKE`. -/
@[expose] def pakeToApakeLocalHybrid (allowEnvCompromise : Bool) (saltLen keyLen : ℕ → ℕ) :
    HetMultiHybridProtocol 2 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKENetQ PAKEtoAPAKENetR pakeToApakeSubIn pakeToApakeSubOut :=
  fun κ C =>
    pakeToApakeCore allowEnvCompromise saltLen keyLen
      (fun p x => ProbOracleComp.query
        (spec := hetMultiPartySpec 2 2 pakeToApakeSubIn pakeToApakeSubOut) ⟨0, p, x⟩)
      (fun p q => (·.getD []) <$> ProbOracleComp.query
        (spec := hetMultiPartySpec 2 2 pakeToApakeSubIn pakeToApakeSubOut) ⟨1, p, q⟩)
      κ C

/-- Full local-RO `(fpakeBundle, froBits)`-hybrid `PAKE-to-aPAKE` protocol honoring
`compromiseFile` on honest server `0`. -/
@[expose] def pakeToApakeLocalProtocol (saltLen outLen keyLen kcLen : ℕ → ℕ) :
    Protocol 2 APAKEInput (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR :=
  composeHetFamily (pakeToApakeLocalHybrid true saltLen keyLen)
    (pakeToApakeSubProtocols outLen keyLen kcLen)

/-- `pakeToApakeLocalHybrid` has constant polynomial call budget `2`. -/
theorem pakeToApakeLocalHybrid_polyBounded (allowEnvCompromise : Bool) (saltLen keyLen : ℕ → ℕ) :
    (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen).PolyBounded 2 := fun κ C => by
  rw [Polynomial.eval_ofNat]
  exact pakeToApakeCore_isBounded allowEnvCompromise saltLen keyLen _ _
    (fun _ _ => OracleComp.IsCostBounded.query _)
    (fun _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))
    κ C

/-- Each subroutine of `pakeToApakeSubProtocols` (`fpakeBundle` and `froBits`) has constant
polynomial call budget `Polynomial.C 3`. -/
theorem pakeToApakeSubProtocols_polyBounded (outLen keyLen kcLen : ℕ → ℕ) :
    ∀ j : Fin 2, (pakeToApakeSubProtocols outLen keyLen kcLen j).PolyBounded (Polynomial.C 3)
  | 0 => fpakeBundle_polyBounded keyLen kcLen
  | 1 => fun κ C => ((froBits_polyBounded outLen κ C).mono (by
      simp only [Polynomial.eval_one, Polynomial.eval_C]
      omega))

/-- `pakeToApakeLocalProtocol` has constant polynomial call budget `27`. -/
theorem pakeToApakeLocalProtocol_polyBounded (saltLen outLen keyLen kcLen : ℕ → ℕ) :
    (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen).PolyBounded 27 := by
  have h := composeHetFamily_polyBounded (pakeToApakeLocalHybrid_polyBounded true saltLen keyLen)
    (pakeToApakeSubProtocols_polyBounded outLen keyLen kcLen)
  intro κ C
  refine (h κ C).mono ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_C]
  norm_num

/-! ### 2. Global Non-Programmable `(fpake, UC.gRO)`-Hybrid Protocol -/

/-- Unrouted network query type of `pakeToApakeGROProtocol` and `pakeToApakeGOROProtocol`
(`gCompose` with `fpakeBundle`). -/
abbrev PAKEtoAPAKEGlobalNetQ : Type :=
  PAKEtoAPAKENetQ ⊕ RoutedNetQ 2 PAKEInput (PAKEBackQ PAKEKeyBundle)

/-- Unrouted network reply type of `pakeToApakeGROProtocol` and `pakeToApakeGOROProtocol`. -/
abbrev PAKEtoAPAKEGlobalNetR : Type :=
  PAKEtoAPAKENetR ⊕ RoutedNetR (PAKEOutput PAKEKeyBundle) PAKEBackR

/-- Global-setup hybrid outer protocol of `PAKE-to-aPAKE` over `fpakeBundle` and bitstring
`UC.gRO`. -/
@[expose] def pakeToApakeGROHybrid (saltLen keyLen : ℕ → ℕ) :
    GlobalHybridProtocol 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKENetQ PAKEtoAPAKENetR PAKEInput (PAKEOutput PAKEKeyBundle)
      (netSpec (List Bool) (List Bool)) :=
  fun κ C =>
    pakeToApakeCore true saltLen keyLen
      (fun p x => ProbOracleComp.query
        (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ
          netSpec (List Bool) (List Bool)) (.inl (p, x)))
      (fun _ q => ProbOracleComp.query
        (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ
          netSpec (List Bool) (List Bool)) (.inr q.encode))
      κ C

/-- Composed `(fpakeBundle, UC.gRO)`-hybrid global protocol via `gCompose`. -/
@[expose] def pakeToApakeGROProtocol (saltLen keyLen kcLen : ℕ → ℕ) :
    GlobalProtocol 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKEGlobalNetQ PAKEtoAPAKEGlobalNetR (netSpec (List Bool) (List Bool)) :=
  gCompose (pakeToApakeGROHybrid saltLen keyLen) (fpakeBundle keyLen kcLen).toGlobalProtocol

/-- `pakeToApakeGROHybrid` has constant polynomial call budget `2`. -/
theorem pakeToApakeGROHybrid_polyBounded (saltLen keyLen : ℕ → ℕ) :
    (pakeToApakeGROHybrid saltLen keyLen).PolyBounded 2 := fun κ C => by
  rw [Polynomial.eval_ofNat]
  exact pakeToApakeCore_isBounded true saltLen keyLen _ _
    (fun _ _ => OracleComp.IsCostBounded.query _)
    (fun _ _ => OracleComp.IsCostBounded.query _)
    κ C

private theorem fpakeBundle_toGlobalProtocol_polyBounded {ιG : Type} {GSpec : ιG → Type}
    (keyLen kcLen : ℕ → ℕ) :
    ((fpakeBundle keyLen kcLen).toGlobalProtocol (GSpec := GSpec)).PolyBounded
      (Polynomial.C 3) := by
  rw [← toGlobalProtocol_ideal (GSpec := GSpec) (fpakeBundle keyLen kcLen)]
  intro κ C
  refine ⟨(fpakeBundle_polyBounded keyLen kcLen κ C).1, fun q s => ?_⟩
  exact ProbOracleComp.isQueryBounded_simulate_withSamples (fun e => e.elim)
    ((fpakeBundle_polyBounded keyLen kcLen κ C).2 q s)

/-- `pakeToApakeGROProtocol` has constant polynomial call budget `19`. -/
theorem pakeToApakeGROProtocol_polyBounded (saltLen keyLen kcLen : ℕ → ℕ) :
    (pakeToApakeGROProtocol saltLen keyLen kcLen).PolyBounded 19 := by
  have h := gCompose_polyBounded (pakeToApakeGROHybrid_polyBounded saltLen keyLen)
    (fpakeBundle_toGlobalProtocol_polyBounded (GSpec := netSpec (List Bool) (List Bool))
      keyLen kcLen)
  intro κ C
  refine (h κ C).mono ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_C]
  norm_num

/-! ### 3. Global Observable Non-Programmable `(fpake, ObservableRO.obsResource)`-Hybrid Protocol -/

/-- Fixed-length digest type `Fin outBits → Bool` used by `ObservableRO.obsResource` (`G_oRO`). -/
abbrev GOROVal (outBits : ℕ) : PAKEtoAPAKEHashQuery → Type :=
  fun _ => Fin outBits → Bool

/-- Stamped interface of the observable non-programmable global random oracle `G_oRO`. -/
abbrev GOROSpec (outBits : ℕ) :
    Caller (Position Unit 2) × ObsRequest Unit PAKEtoAPAKEHashQuery → Type :=
  Stamped (Position Unit 2) (ObsReply Unit (GOROVal outBits))

/-- Authenticated component-side view of `goroSetup outBits` over the shared reservation
`Set.univ : Set (Position Unit 2)` (installed onto `GOROSpec outBits` via
`GlobalPort.bindTarget (GlobalPort.inside Set.univ)`). -/
abbrev GOROInsideSpec (outBits : ℕ) :
    ↥(Set.univ : Set (Position Unit 2)) × ObsRequest Unit PAKEtoAPAKEHashQuery → Type :=
  Inside (Set.univ : Set (Position Unit 2)) (ObsReply Unit (GOROVal outBits))

/-- Observable non-programmable global random oracle `G_oRO` for `PAKE-to-aPAKE` under
`crossSessionLog`: honest party calls `.component ⟨(), some p⟩` are unlogged while `.environment`
and `.adversary` calls are logged in `obsLog ()`. -/
@[expose] noncomputable def goroSetup (outBits : ℕ) : GlobalSetup (GOROSpec outBits) :=
  obsResource 2 Unit (GOROVal outBits) crossSessionLog

/-- `goroSetup outBits` has constant call budget `1`. -/
theorem goroSetup_polyBounded (outBits : ℕ) :
    ∀ κ, (goroSetup outBits κ).IsBounded 1 :=
  obsResource_isBounded crossSessionLog

/-- Authenticated global-setup hybrid outer protocol of `PAKE-to-aPAKE` over `fpakeBundle` and
`goroSetup`, typed over `GOROInsideSpec outBits` so each party `p` queries its own reserved
component position `⟨(), some p⟩`. -/
@[expose] def pakeToApakeGOROHybrid (outBits : ℕ) (allowEnvCompromise : Bool)
    (saltLen keyLen : ℕ → ℕ) :
    GlobalHybridProtocol 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKENetQ PAKEtoAPAKENetR PAKEInput (PAKEOutput PAKEKeyBundle)
      (GOROInsideSpec outBits) :=
  fun κ C =>
    pakeToApakeCore allowEnvCompromise saltLen keyLen
      (fun p x => ProbOracleComp.query
        (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GOROInsideSpec outBits)
        (.inl (p, x)))
      (fun p q => List.ofFn <$> ProbOracleComp.query
        (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GOROInsideSpec outBits)
        (.inr (⟨⟨(), some p⟩, trivial⟩, .hash () q)))
      κ C

/-- Composed `(fpakeBundle, ObservableRO.obsResource)`-hybrid global protocol via `gCompose`,
typed over the authenticated component view `GOROInsideSpec outBits`. Install onto `GOROSpec` via
`GlobalPort.bindTarget (GlobalPort.inside Set.univ)`. -/
@[expose] def pakeToApakeGOROProtocol (outBits : ℕ) (allowEnvCompromise : Bool)
    (saltLen keyLen kcLen : ℕ → ℕ) :
    GlobalProtocol 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKEGlobalNetQ PAKEtoAPAKEGlobalNetR (GOROInsideSpec outBits) :=
  gCompose (pakeToApakeGOROHybrid outBits allowEnvCompromise saltLen keyLen)
    (fpakeBundle keyLen kcLen).toGlobalProtocol

/-- `pakeToApakeGOROHybrid` has constant polynomial call budget `2`. -/
theorem pakeToApakeGOROHybrid_polyBounded (outBits : ℕ) (allowEnvCompromise : Bool)
    (saltLen keyLen : ℕ → ℕ) :
    (pakeToApakeGOROHybrid outBits allowEnvCompromise saltLen keyLen).PolyBounded 2 := fun κ C => by
  rw [Polynomial.eval_ofNat]
  exact pakeToApakeCore_isBounded allowEnvCompromise saltLen keyLen _ _
    (fun _ _ => OracleComp.IsCostBounded.query _)
    (fun _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))
    κ C

/-- `pakeToApakeGOROProtocol` has constant polynomial call budget `19`. -/
theorem pakeToApakeGOROProtocol_polyBounded (outBits : ℕ) (allowEnvCompromise : Bool)
    (saltLen keyLen kcLen : ℕ → ℕ) :
    (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen).PolyBounded 19 := by
  have h := gCompose_polyBounded (pakeToApakeGOROHybrid_polyBounded outBits allowEnvCompromise
      saltLen keyLen)
    (fpakeBundle_toGlobalProtocol_polyBounded (GSpec := GOROInsideSpec outBits) keyLen kcLen)
  intro κ C
  refine (h κ C).mono ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_C]
  norm_num

/-- Installing `pakeToApakeGOROHybrid` onto `GOROSpec outBits` via `bindOuter (inside Set.univ)`
stamps each party `p`'s oracle queries as `.component ⟨(), some p⟩`. -/
private theorem bindOuter_inside_pakeToApakeGOROHybrid (outBits : ℕ) (allowEnvCompromise : Bool)
    (saltLen keyLen : ℕ → ℕ) :
    bindOuter (B := GOROSpec outBits) (inside Set.univ)
      (pakeToApakeGOROHybrid outBits allowEnvCompromise saltLen keyLen) =
    fun κ C =>
      pakeToApakeCore allowEnvCompromise saltLen keyLen
        (fun p x => ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GOROSpec outBits)
          (.inl (p, x)))
        (fun p q => List.ofFn <$> ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GOROSpec outBits)
          (.inr (.component ⟨(), some p⟩, .hash () q)))
        κ C := by
  let hsim := onRight (B := GOROSpec outBits)
    (partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle)) (inside Set.univ)
  have hqL : ∀ p x, ProbOracleComp.simulate hsim
      (ProbOracleComp.query (spec := _ ⊕ₒ GOROInsideSpec outBits) (.inl (p, x))) =
      ProbOracleComp.query (spec := _ ⊕ₒ GOROSpec outBits) (.inl (p, x)) :=
    fun _ _ => ProbOracleComp.simulate_query _ _
  funext κ C
  refine congrArg (Machine.mk _ _) (funext fun q => funext fun (s : PAKEtoAPAKEState) => ?_)
  change ProbOracleComp.simulate hsim
    (((pakeToApakeGOROHybrid outBits allowEnvCompromise saltLen keyLen κ C).handle q).run s) = _
  dsimp only [pakeToApakeGOROHybrid, pakeToApakeCore, StateT.run]
  rcases q with ⟨i, x⟩ | nq
  · by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]; rfl
    · cases x <;> simp only [hi, ↓reduceIte]
      · cases s.getFile _ <;> rfl
      · split_ifs
        · cases s.getFile _ <;> rfl
        · rfl
      · split_ifs
        · cases s.getFile _ <;> cases s.getServer _ <;> rfl
        · rfl
      · split_ifs
        · cases s.getClient _ <;> rfl
        · rfl
      · split_ifs <;> rfl
  · cases nq with
    | readPwdFile _ | readServerSalt _ | deliverSalt _ _
    | readServerConfirm _ | readClientConfirm _ =>
      dsimp only
      repeat' split
      all_goals rfl
    | deliverServerConfirm _ _ | deliverClientConfirm _ _ =>
      dsimp only
      repeat' split
      all_goals first
        | rfl
        | (exact (ProbOracleComp.simulate_bind hsim _ _).trans (by
            rw [hqL]
            exact congrArg (_ >>= ·) (funext fun out => by cases extractBundle out <;> rfl)))

/-- Installing `pakeToApakeGOROProtocol` onto `GOROSpec outBits` via `bindTarget (inside Set.univ)`
distributes across `gCompose` and leaves `(fpakeBundle keyLen kcLen).toGlobalProtocol` unchanged. -/
theorem bindTarget_inside_pakeToApakeGOROProtocol (outBits : ℕ) (allowEnvCompromise : Bool)
    (saltLen keyLen kcLen : ℕ → ℕ) :
    bindTarget (B := GOROSpec outBits) (inside Set.univ)
      (pakeToApakeGOROProtocol outBits allowEnvCompromise saltLen keyLen kcLen) =
    gCompose
      (fun κ C => pakeToApakeCore allowEnvCompromise saltLen keyLen
        (fun p x => ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GOROSpec outBits)
          (.inl (p, x)))
        (fun p q => List.ofFn <$> ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GOROSpec outBits)
          (.inr (.component ⟨(), some p⟩, .hash () q)))
        κ C)
      (fpakeBundle keyLen kcLen).toGlobalProtocol :=
  (bindTarget_gCompose (B := GOROSpec outBits) (inside Set.univ)
    (pakeToApakeGOROHybrid outBits allowEnvCompromise saltLen keyLen)
    (fpakeBundle keyLen kcLen).toGlobalProtocol).trans
    (congrArg₂ gCompose
      (bindOuter_inside_pakeToApakeGOROHybrid outBits allowEnvCompromise saltLen keyLen)
      (bindTarget_toGlobalProtocol (B := GOROSpec outBits) (inside Set.univ)
        (fpakeBundle keyLen kcLen)))

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
