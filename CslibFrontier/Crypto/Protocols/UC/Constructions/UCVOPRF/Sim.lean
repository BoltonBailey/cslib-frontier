/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Protocol
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Unified Dummy-Adversary Simulator for Verifiable `2HashDH` UC VOPRF

This module defines the unified dummy-adversary simulator `voprfSim` for `voprfReal`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVOPRF/Protocol.lean`) against `fvoprf`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/VOPRF.lean`) across all four static corruption
sets `C : Finset (Fin 2)` and certifies its constant-polynomial call budget `Polynomial.C 5`
(`voprfSim_polyBounded`).

## Simulation strategy across static corruptions

* **Honest server (`0 ∉ C`, i.e., `C = ∅` and `C = {1}`):**
  - `fvoprf` starts with `committedKey := none` and exposes write-once `registerKey`. On its first
    activation (`voprfSimInitCore`), `voprfSim` samples its own nonzero secret key
    `simKey ← (ZMod q)ˣ` (matching `voprfHybrid.init`) and registers `pk = simKey • g` via
    `fvoprf.registerKey` upon network `publishPK`.
  - On `deliverToServer a`, `voprfSim` computes `b = simKey • a` and runs the real Chaum–Pedersen
    DLEQ prover with `simKey` against `hChalCache` — no discrete-log inversion (`dlogWord` /
    `Classical.choose`) and no `H_chal` programming are needed.
  - When `C = {1}` (corrupted client), `H₂(x, u)` checks `u == t_x • (simKey • g)` and forwards
    `(1, .eval x)` to `fvoprf`.
* **Corrupted server (`0 ∈ C`, i.e., `C = {0}` and `C = {0, 1}`):**
  - `voprfSimInitCore` makes zero coin calls and `voprfSim` never programs `H_chal`.
  - Network `registerPK pk` (when `committedKey = none`, `F.isElem (d, pk) = true`, and
    `pk ≠ F.encode d 0`) forwards `VOPRFBackQ.registerKey pk` to `fvoprf`.
  - When `C = {0}` (honest client), `H₂(x, u)` for valid `u` unblinds via `H₁`'s trapdoor and
    queries `fvoprf.offlineEval (t_x⁻¹ • u) x`. On `deliverToClient (b, π)`, `voprfSim` verifies
    the DLEQ proof against `H_chal`; if verification passes and `r_sim⁻¹ • b = pk` (the unique
    committed key), `voprfSim` calls `fvoprf.deliver` (failing only on a Fiat–Shamir DLEQ
    soundness forgery where `r_sim⁻¹ • b ≠ pk` yet DLEQ verification accepts).

## Scope

This module operates in `cslib-frontier`'s **call-bounded, pull-based, static-corruption,
programmable-RO UC port model** (`Execution.lean`), where `voprfSim_polyBounded` bounds oracle and
coin calls (`Polynomial.C 5`), not local Turing-machine runtime (see
`manual/workflows/uc-tcb-audit.md`). Function-table lifting, the unified flagged coupling, and
concrete `IdenticalUntilBad` / DLEQ-soundness / ZK-collision bounds live in the companion modules
`Model`, `IdealModel`, `Unified`, `RealUnifiedRO`, `RealUnified`, and `Security` under
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF` (part of `#17987`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFSimCore`,
  `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFSimState`,
  `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFIdealNetQ`,
  `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFIdealNetR`,
  `Cslib.Crypto.Protocols.UC.VOPRF.VSimProg`.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimQueryStatus`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimInitCore`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimSyncBlinded`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimSampleH2`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimEnsureH1`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimEnsureHChal`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimHandleRO`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimHandleNet`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimWithCore`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimHandle`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSim`.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.voprfSim_polyBounded`: constant-polynomial call budget
  `Polynomial.C 5` for `voprfSim`.

## References

* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified):
  verifiable `2HashDH` VOPRF simulation.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC dummy adversary and simulators.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 19.5.2 (printed pp. 777-778, PDF pp. 791-792) and Sections 20.3.5-20.3.6 (printed
  pp. 834-838, PDF pp. 848-852; Chaum–Pedersen ZK simulation in the programmable ROM).
* IETF RFC 9497 (2023), mode `0x01` (VOPRF; locator not verified): protocol background.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Unified dummy-adversary simulator `voprfSim` -/

/-- State of `voprfSim` after learning `desc` from `fvoprf.status`. -/
structure VOPRFSimCore (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Public group description learned from `fvoprf.status`. -/
  desc : F.Desc
  /-- Honest-server nonzero secret key exponent in `{1, …, F.order desc - 1}` sampled on first
  activation when `0 ∉ C` (`0` when `0 ∈ C`). -/
  simKey : ℕ := 0
  /-- Trapdoor cache for `H₁(desc, x)`. -/
  h1Trapdoor : List (List Bool × UnitScalar) := []
  /-- Local cache for `H₂(x, u)`. -/
  h2Cache : List ((List Bool × List Bool) × ℕ) := []
  /-- Local programmable cache for `H_chal(desc, tr)`. -/
  hChalCache : List (DLEQTranscript × ℕ) := []
  /-- Lazy cache for `H₁(d', x)` and `H_chal(d', tr)` on foreign group descriptions `d' ≠ desc`. -/
  roOther : List (VOPRFROQuery F × VOPRFROValue) := []
  /-- Simulated blinding scalar and message `(r_sim, r_sim • g)` for a pending honest client. -/
  simBlinded : Option (UnitScalar × List Bool) := none
  /-- Simulated honest server outgoing response `(b_sim, π_sim)`. -/
  simResp : Option VOPRFServerResp := none
  /-- Number of blinded requests answered by the simulated honest server. -/
  serverUsed : ℕ := 0

/-- Full state of `voprfSim`. -/
structure VOPRFSimState (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Initialized simulator core once `fvoprf.status` has been queried. -/
  core : Option (VOPRFSimCore F) := none

/-- Routed network query type of `fvoprf` seen by `voprfSim`. -/
abbrev VOPRFIdealNetQ : Type := RoutedNetQ 2 VOPRFInput (VOPRFBackQ (List Bool))

/-- Routed network reply type of `fvoprf` seen by `voprfSim`. -/
abbrev VOPRFIdealNetR (F : DecodablePrimeOrderGroupFamily) : Type :=
  RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFBackR F.Desc (List Bool))

/-- Programs inside `voprfSim` querying `fvoprf`'s routed network port. -/
abbrev VSimProg (F : DecodablePrimeOrderGroupFamily) (α : Type) : Type :=
  ProbOracleComp (netSpec VOPRFIdealNetQ (VOPRFIdealNetR F)) α

/-- Query `fvoprf.status`. -/
@[expose] def voprfSimQueryStatus (F : DecodablePrimeOrderGroupFamily) :
    VSimProg F (Option (VOPRFStatus F.Desc (List Bool))) := do
  match ← queryNet (NetQ := VOPRFIdealNetQ) (NetR := VOPRFIdealNetR F) (.inr .status) with
  | .inr (.status st) => return some st
  | _ => return none

/-- Initialize `VOPRFSimCore` from `st.param` if not yet initialized, sampling a uniform nonzero
honest-server key `simKey ← (ZMod (F.order st.param))ˣ` when `0 ∉ C` (and zero coin calls when
`0 ∈ C` or already initialized). -/
@[expose] noncomputable def voprfSimInitCore (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (st : VOPRFStatus F.Desc (List Bool)) (s : VOPRFSimState F) :
    VSimProg F (VOPRFSimCore F) :=
  match s.core with
  | some c => pure c
  | none =>
    if (0 : Fin 2) ∈ C then pure { desc := st.param }
    else do
      let k ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order st.param))ˣ)
      return { desc := st.param, simKey := (k : ZMod (F.order st.param)).val }

/-- Synchronize `simBlinded` with `st.pending` for an honest client (`1 ∉ C`). -/
@[expose] noncomputable def voprfSimSyncBlinded (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (st : VOPRFStatus F.Desc (List Bool)) (c : VOPRFSimCore F) :
    VSimProg F (VOPRFSimCore F) :=
  if (1 : Fin 2) ∈ C then pure c
  else if st.pending then
    match c.simBlinded with
    | some _ => pure c
    | none => do
      let (r, w) ← ProbOracleComp.sample (sampleUnitElem F c.desc)
      return { c with simBlinded := some (UnitScalar.ofUnit r, w) }
  else pure { c with simBlinded := none }

/-- Look up or lazily sample the trapdoor `UnitScalar` for `H₁(c.desc, x)`. -/
@[expose] noncomputable def voprfSimEnsureH1 (F : DecodablePrimeOrderGroupFamily)
    (x : List Bool) (c : VOPRFSimCore F) : VSimProg F (UnitScalar × VOPRFSimCore F) :=
  match c.h1Trapdoor.lookup x with
  | some sc => pure (sc, c)
  | none => do
    let (t, _) ← ProbOracleComp.sample (sampleUnitElem F c.desc)
    let sc := UnitScalar.ofUnit t
    return (sc, { c with h1Trapdoor := (x, sc) :: c.h1Trapdoor })

/-- Look up or lazily sample `H_chal(c.desc, tr)`. -/
@[expose] noncomputable def voprfSimEnsureHChal (F : DecodablePrimeOrderGroupFamily)
    (tr : DLEQTranscript) (c : VOPRFSimCore F) : VSimProg F (ℕ × VOPRFSimCore F) :=
  match c.hChalCache.lookup tr with
  | some ch => pure (ch, c)
  | none => do
    let ch ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order c.desc)))
    return (ch.val, { c with hChalCache := (tr, ch.val) :: c.hChalCache })

/-- Sample a fresh `outBits κ`-bit `H₂` digest and prepend it to `c.h2Cache`. -/
@[expose] noncomputable def voprfSimSampleH2 (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (x u : List Bool) (c : VOPRFSimCore F) :
    VSimProg F (VOPRFROValue × VOPRFSimCore F) := do
  let y ← ProbOracleComp.sample (dyadicSample outBits κ)
  return (.digest y, { c with h2Cache := ((x, u), y) :: c.h2Cache })

/-- Simulate one `voprfRO` query inside `voprfSim`. -/
noncomputable def voprfSimHandleRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (_st : VOPRFStatus F.Desc (List Bool))
    (q : VOPRFROQuery F) (c : VOPRFSimCore F) :
    VSimProg F (VOPRFROValue × VOPRFSimCore F) :=
  match q with
  | .hashGroup d x =>
    if F.encDesc d == F.encDesc c.desc then do
      let (sc, c₁) ← voprfSimEnsureH1 F x c
      return (.groupElem (blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))), c₁)
    else
      let key := VOPRFROQuery.hashGroup d x
      match c.roOther.lookup key with
      | some v => pure (v, c)
      | none => do
        let (_, w) ← ProbOracleComp.sample (sampleUnitElem F d)
        return (.groupElem w, { c with roOther := (key, .groupElem w) :: c.roOther })
  | .hashOut x u =>
    match c.h2Cache.lookup (x, u) with
    | some y => pure (.digest y, c)
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        if F.isElem (c.desc, u) then do
          let (sc, c₁) ← voprfSimEnsureH1 F x c
          match ← queryNet (NetQ := VOPRFIdealNetQ) (NetR := VOPRFIdealNetR F)
              (.inr (.offlineEval (unblindWord F c.desc sc u) x)) with
          | .inr (.evalResult (some y)) =>
            return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache })
          | _ => voprfSimSampleH2 F outBits κ x u c₁
        else voprfSimSampleH2 F outBits κ x u c
      else if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C then do
        let (sc, c₁) ← voprfSimEnsureH1 F x c
        let pk := F.encode c.desc ((c.simKey : ZMod (F.order c.desc)) • F.generator c.desc)
        if u == blindWord F c.desc sc pk then
          match ← queryNet (NetQ := VOPRFIdealNetQ) (NetR := VOPRFIdealNetR F)
              (.inl (1, .eval x)) with
          | .inl (some (.value y)) =>
            return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache })
          | _ => voprfSimSampleH2 F outBits κ x u c₁
        else voprfSimSampleH2 F outBits κ x u c₁
      else voprfSimSampleH2 F outBits κ x u c
  | .hashChal d tr =>
    if F.encDesc d == F.encDesc c.desc then do
      let (ch, c₁) ← voprfSimEnsureHChal F tr c
      return (.chal ch, c₁)
    else
      let key := VOPRFROQuery.hashChal d tr
      match c.roOther.lookup key with
      | some v => pure (v, c)
      | none => do
        let ch ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order d)))
        return (.chal ch.val, { c with roOther := (key, .chal ch.val) :: c.roOther })

/-- Simulate one `voprfHybrid` network query against `fvoprf`.
For honest server (`0 ∉ C`), `publishPK` registers `simKey • g` via `fvoprf.registerKey` and
`deliverToServer` evaluates `b = simKey • a` with a real Chaum–Pedersen DLEQ proof against
`hChalCache` (no discrete-log inversion and no `H_chal` programming). For corrupted server
(`0 ∈ C`), `registerPK` registers a valid non-identity `pk` via `fvoprf.registerKey` and
`deliverToClient` verifies the DLEQ proof against `hChalCache` and forwards `fvoprf.deliver` when
`r_sim⁻¹ • b = pk`. -/
@[expose] noncomputable def voprfSimHandleNet (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (st : VOPRFStatus F.Desc (List Bool)) (netQ : VOPRFNetQ)
    (c : VOPRFSimCore F) : VSimProg F (VOPRFNetR F.Desc × VOPRFSimCore F) :=
  match netQ with
  | .readParams => pure (.params c.desc st.committedKey, c)
  | .publishPK =>
    if (0 : Fin 2) ∉ C ∧ st.committedKey.isNone then do
      let pk := F.encode c.desc ((c.simKey : ZMod (F.order c.desc)) • F.generator c.desc)
      let _ ← queryNet (NetQ := VOPRFIdealNetQ) (NetR := VOPRFIdealNetR F) (.inr (.registerKey pk))
      return (.ack, c)
    else pure (.ack, c)
  | .registerPK pk =>
    if (0 : Fin 2) ∈ C ∧ st.committedKey.isNone ∧ F.isElem (c.desc, pk) = true ∧
        pk ≠ F.encode c.desc 0 then do
      let _ ← queryNet (NetQ := VOPRFIdealNetQ) (NetR := VOPRFIdealNetR F) (.inr (.registerKey pk))
      return (.ack, c)
    else pure (.ack, c)
  | .readBlinded => pure (.blinded (c.simBlinded.map Prod.snd), c)
  | .readResponse => pure (.response c.simResp, c)
  | .deliverToServer a => match st.committedKey with
    | none => pure (.ack, c)
    | some pk =>
      if allowVDeliverToServer F C c.desc c.serverUsed st.allowed c.simResp
          (c.simBlinded.map Prod.snd) a then do
        let b := F.smul (c.desc, c.simKey, a)
        let r ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order c.desc)))
        let tr := dleqCommitTranscript F c.desc pk a b r
        let (ch, c₁) ← voprfSimEnsureHChal F tr c
        let sResp := dleqRespond F c.desc r (ch : ZMod (F.order c.desc))
          (c.simKey : ZMod (F.order c.desc))
        return (.ack, { c₁ with
          simResp := some { evalElem := b, proof := { chal := ch, resp := sResp } }
          serverUsed := c₁.serverUsed + 1 })
      else pure (.ack, c)
  | .deliverToClient resp => match st.committedKey, c.simBlinded with
    | some pk, some (sc, aSim) =>
      if allowVDeliverToClient F C c.desc c.simResp resp then do
        let tr := dleqVerifyTranscript F c.desc pk aSim resp.evalElem resp.proof
        let (ch, c₁) ← voprfSimEnsureHChal F tr c
        if ch == resp.proof.chal then
          if (0 : Fin 2) ∈ C then
            if unblindWord F c.desc sc resp.evalElem == pk then do
              let _ ← queryNet (NetQ := VOPRFIdealNetQ) (NetR := VOPRFIdealNetR F) (.inr .deliver)
              return (.ack, { c₁ with simBlinded := none })
            else pure (.ack, c₁)
          else do
            let _ ← queryNet (NetQ := VOPRFIdealNetQ) (NetR := VOPRFIdealNetR F) (.inr .deliver)
            return (.ack, { c₁ with simResp := none, simBlinded := none })
        else pure (.ack, c₁)
      else pure (.ack, c)
    | _, _ => pure (.ack, c)

/-- Query `fvoprf.status`, initialize/synchronize `VOPRFSimCore`, and execute `k st c₁`. The
`fallback` return is unreachable against `fvoprf`, whose `status` query always returns
`.status _`. -/
noncomputable def voprfSimWithCore {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (fallback : α)
    (k : VOPRFStatus F.Desc (List Bool) → VOPRFSimCore F → VSimProg F (α × VOPRFSimCore F))
    (s : VOPRFSimState F) : VSimProg F (α × VOPRFSimState F) := do
  let some st ← voprfSimQueryStatus F | return (fallback, s)
  let c₀ ← voprfSimInitCore F C st s
  let c₁ ← voprfSimSyncBlinded F C st c₀
  let (r, c₂) ← k st c₁
  return (r, { s with core := some c₂ })

/-- Explicit transition handler of `voprfSim` on `VOPRFSimState F`. -/
@[expose] noncomputable def voprfSimHandle (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (C : Finset (Fin 2)) (q : RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) (s : VOPRFSimState F) :
    VSimProg F (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F) × VOPRFSimState F) :=
  match q with
  | .inl _ => pure (.inl none, s)
  | .inr (.inl netQ) =>
    voprfSimWithCore F C (.inr (.inl .ack)) (fun st c => do
      let (r, c') ← voprfSimHandleNet F C st netQ c; return (.inr (.inl r), c')) s
  | .inr (.inr (.inl (i, roQ))) =>
    if i ∈ C then
      voprfSimWithCore F C (.inr (.inr (.inl none))) (fun st c => do
        let (v, c') ← voprfSimHandleRO F outBits s.secParam C st roQ c
        return (.inr (.inr (.inl (some v))), c')) s
    else pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr roQ)) =>
    voprfSimWithCore F C (.inr (.inr (.inr (.digest 0)))) (fun st c => do
      let (v, c') ← voprfSimHandleRO F outBits s.secParam C st roQ c
      return (.inr (.inr (.inr v)), c')) s

/-- Unified dummy-adversary simulator `voprfSim F outBits` for `voprfReal` against `fvoprf` across
all static corruption sets `C : Finset (Fin 2)`. -/
@[expose] noncomputable def voprfSim (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFBackQ (List Bool)) (VOPRFBackR F.Desc (List Bool))
      (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) := fun κ C => {
  State := VOPRFSimState F
  init := pure { secParam := κ }
  handle q s := voprfSimHandle F outBits C q s }

/-! ### Simulator handler equations -/

/-- Unfolding equation for `voprfSimHandleRO` on a `hashGroup` query. -/
theorem voprfSimHandleRO_hashGroup (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (st : VOPRFStatus F.Desc (List Bool)) (d : F.Desc)
    (x : List Bool) (c : VOPRFSimCore F) :
    voprfSimHandleRO F outBits κ C st (.hashGroup d x) c =
      if F.encDesc d == F.encDesc c.desc then do
        let (sc, c₁) ← voprfSimEnsureH1 F x c
        return (.groupElem (blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))), c₁)
      else
        let key := VOPRFROQuery.hashGroup d x
        match c.roOther.lookup key with
        | some v => pure (v, c)
        | none => do
          let (_, w) ← ProbOracleComp.sample (sampleUnitElem F d)
          return (.groupElem w, { c with roOther := (key, .groupElem w) :: c.roOther }) := by
  simp only [voprfSimHandleRO]; rfl

/-- Unfolding equation for `voprfSimHandleRO` on a `hashChal` query. -/
theorem voprfSimHandleRO_hashChal (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (st : VOPRFStatus F.Desc (List Bool)) (d : F.Desc)
    (tr : DLEQTranscript) (c : VOPRFSimCore F) :
    voprfSimHandleRO F outBits κ C st (.hashChal d tr) c =
      if F.encDesc d == F.encDesc c.desc then do
        let (ch, c₁) ← voprfSimEnsureHChal F tr c
        return (.chal ch, c₁)
      else
        let key := VOPRFROQuery.hashChal d tr
        match c.roOther.lookup key with
        | some v => pure (v, c)
        | none => do
          let ch ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order d)))
          return (.chal ch.val, { c with roOther := (key, .chal ch.val) :: c.roOther }) := by
  simp only [voprfSimHandleRO]; rfl

/-- `voprfSimHandleRO` returns a cached `H₂` digest without touching `fvoprf`. -/
theorem voprfSimHandleRO_hashOut_of_some (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (st : VOPRFStatus F.Desc (List Bool))
    {x u : List Bool} {y : ℕ} {c : VOPRFSimCore F}
    (hlk : c.h2Cache.lookup (x, u) = some y) :
    voprfSimHandleRO F outBits κ C st (.hashOut x u) c = pure (.digest y, c) := by
  simp only [voprfSimHandleRO, hlk]

/-- `voprfSimHandleRO` on `H₂(x, u)` under corrupted server (`0 ∈ C ∧ 1 ∉ C`) and valid `u`
unblinds `u` via `voprfSimEnsureH1` and queries `fvoprf.offlineEval`. -/
theorem voprfSimHandleRO_hashOut_corruptServer (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C)
    (st : VOPRFStatus F.Desc (List Bool)) {x u : List Bool} {c : VOPRFSimCore F}
    (hlk : c.h2Cache.lookup (x, u) = none) (hu : F.isElem (c.desc, u) = true) :
    voprfSimHandleRO F outBits κ C st (.hashOut x u) c = (do
      let (sc, c₁) ← voprfSimEnsureH1 F x c
      match ← queryNet (NetQ := VOPRFIdealNetQ) (NetR := VOPRFIdealNetR F)
          (.inr (.offlineEval (unblindWord F c.desc sc u) x)) with
      | .inr (.evalResult (some y)) =>
        return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache })
      | _ => voprfSimSampleH2 F outBits κ x u c₁) := by
  simp only [voprfSimHandleRO, hlk, hC.1, hC.2, not_false_eq_true, and_self, ↓reduceIte, hu]; rfl

/-- `voprfSimHandleRO` on `H₂(x, u)` under corrupted server (`0 ∈ C ∧ 1 ∉ C`) and invalid group
word `u` lazily samples a fresh `outBits κ`-bit digest. -/
theorem voprfSimHandleRO_hashOut_corruptServer_notElem (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C)
    (st : VOPRFStatus F.Desc (List Bool)) {x u : List Bool} {c : VOPRFSimCore F}
    (hlk : c.h2Cache.lookup (x, u) = none) (hu : F.isElem (c.desc, u) = false) :
    voprfSimHandleRO F outBits κ C st (.hashOut x u) c =
      voprfSimSampleH2 F outBits κ x u c := by
  simp only [voprfSimHandleRO, hlk, hC.1, hC.2, not_false_eq_true, and_self, ↓reduceIte, hu,
    Bool.false_eq_true]

/-- `voprfSimHandleRO` on `H₂(x, u)` under corrupted client (`0 ∉ C ∧ 1 ∈ C`) forwards an `eval`
query for `x` when `u == blindWord F c.desc sc (simKey • g)`. -/
theorem voprfSimHandleRO_hashOut_corruptClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C)
    (st : VOPRFStatus F.Desc (List Bool)) {x u : List Bool} {c : VOPRFSimCore F}
    (hlk : c.h2Cache.lookup (x, u) = none) :
    voprfSimHandleRO F outBits κ C st (.hashOut x u) c = (do
      let (sc, c₁) ← voprfSimEnsureH1 F x c
      let pk := F.encode c.desc ((c.simKey : ZMod (F.order c.desc)) • F.generator c.desc)
      if u == blindWord F c.desc sc pk then
        match ← queryNet (NetQ := VOPRFIdealNetQ) (NetR := VOPRFIdealNetR F)
            (.inl (1, .eval x)) with
        | .inl (some (.value y)) =>
          return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache })
        | _ => voprfSimSampleH2 F outBits κ x u c₁
      else voprfSimSampleH2 F outBits κ x u c₁) := by
  simp only [voprfSimHandleRO, hlk, hC.1, hC.2, not_true_eq_false, not_false_eq_true, and_self,
    ↓reduceIte]; rfl

/-- `voprfSimHandleRO` on an uncached `H₂(x, u)` when `C = ∅` or `C = {0, 1}` lazily samples a
fresh `outBits κ`-bit digest. -/
theorem voprfSimHandleRO_hashOut_fresh (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) {C : Finset (Fin 2)}
    (h01 : ¬ ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C))
    (h10 : ¬ ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C))
    (st : VOPRFStatus F.Desc (List Bool)) {x u : List Bool} {c : VOPRFSimCore F}
    (hlk : c.h2Cache.lookup (x, u) = none) :
    voprfSimHandleRO F outBits κ C st (.hashOut x u) c =
      voprfSimSampleH2 F outBits κ x u c := by
  simp only [voprfSimHandleRO, hlk, h01, h10, ↓reduceIte]

/-- Unfolding equation for `voprfSimWithCore`. -/
theorem voprfSimWithCore_eq {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (fallback : α)
    (k : VOPRFStatus F.Desc (List Bool) → VOPRFSimCore F → VSimProg F (α × VOPRFSimCore F))
    (s : VOPRFSimState F) :
    voprfSimWithCore F C fallback k s = (do
      let some st ← voprfSimQueryStatus F | return (fallback, s)
      let c₀ ← voprfSimInitCore F C st s
      let c₁ ← voprfSimSyncBlinded F C st c₀
      let (r, c₂) ← k st c₁
      return (r, { s with core := some c₂ })) := by
  unfold voprfSimWithCore; rfl

/-- Closed evaluation of `voprfSimQueryStatus F` against a corruption-routed `fvoprf` ideal
functionality returns `some f.toStatus` without changing state `f`. -/
theorem runWith_voprfSimQueryStatus_fvoprf (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (f : VOPRFState F.Desc (List Bool)) :
    ProbOracleComp.runWith
        (fun (q : VOPRFIdealNetQ) (s : VOPRFState F.Desc (List Bool)) =>
          Machine.closeEval
            (((corruptRouter C ((fvoprf gen outBits).toProtocol κ C)).handle (.inr q)).run s))
        (voprfSimQueryStatus F) f = PMF.pure (some f.toStatus, f) := by
  unfold voprfSimQueryStatus
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  have hstat :
      Machine.closeEval
        (((corruptRouter C ((fvoprf gen outBits).toProtocol κ C)).handle
          (.inr (.inr .status))).run f) = PMF.pure (.inr (.status f.toStatus), f) := by
    erw [← Machine.runFrom_query, closeEval_ideal_queryNet_inr]
    simp only [fvoprf, fvoprfOnBackdoor, StateT.run, ProbComp.eval_pure, PMF.pure_map]; rfl
  erw [hstat]
  rw [PMF.pure_bind, ProbOracleComp.runWith_pure]

/-! ### Simulator call budget -/

private theorem voprfSimEnsureH1_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (x : List Bool) (c : VOPRFSimCore F) :
    OracleComp.IsQueryBounded (voprfSimEnsureH1 F x c) 1 := by
  unfold voprfSimEnsureH1; cases c.h1Trapdoor.lookup x with
  | some _ => exact .pure _ 1
  | none =>
    exact (Machine.isQueryBounded_sample (sampleUnitElem_isQueryBounded F c.desc)).bind_pure

private theorem voprfSimEnsureHChal_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (tr : DLEQTranscript) (c : VOPRFSimCore F) :
    OracleComp.IsQueryBounded (voprfSimEnsureHChal F tr c) 1 := by
  unfold voprfSimEnsureHChal; cases c.hChalCache.lookup tr with
  | some _ => exact .pure _ 1
  | none =>
    exact (Machine.isQueryBounded_sample
      (ProbComp.isQueryBounded_uniform (ZMod (F.order c.desc)))).bind_pure

private theorem voprfSimSampleH2_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (x u : List Bool) (c : VOPRFSimCore F) :
    OracleComp.IsQueryBounded (voprfSimSampleH2 F outBits κ x u c) 1 :=
  (Machine.isQueryBounded_sample (dyadicSample_isQueryBounded outBits κ)).bind_pure

private theorem voprfSimHandleRO_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (st : VOPRFStatus F.Desc (List Bool))
    (q : VOPRFROQuery F) (c : VOPRFSimCore F) :
    OracleComp.IsQueryBounded (voprfSimHandleRO F outBits κ C st q c)
      (if ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) ∨ ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C) then 3
        else 1) := by
  set B := if ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) ∨ ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C) then 3
    else 1
  have h1B : 1 ≤ B := by
    dsimp only [B]
    split_ifs <;> omega
  cases q with
  | hashGroup d x =>
    dsimp only [voprfSimHandleRO]
    split_ifs
    · exact (voprfSimEnsureH1_isQueryBounded F x c).bind_pure.mono h1B
    · cases c.roOther.lookup (.hashGroup d x) with
      | some _ => exact .pure _ B
      | none =>
        exact (Machine.isQueryBounded_sample (sampleUnitElem_isQueryBounded F d)).bind_pure.mono h1B
  | hashOut x u =>
    dsimp only [voprfSimHandleRO]
    cases c.h2Cache.lookup (x, u) with
    | some _ => exact .pure _ B
    | none =>
      dsimp only
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · have hB : B = 3 := ite_eq_left (Or.inl h01)
        rw [ite_eq_left h01, hB]
        split_ifs
        · exact ((voprfSimEnsureH1_isQueryBounded F x c).bind fun (_, c₁) =>
            (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun r => by
              rcases r with _ | back
              · exact voprfSimSampleH2_isQueryBounded F outBits κ x u c₁
              · cases back with
                | status _ => exact voprfSimSampleH2_isQueryBounded F outBits κ x u c₁
                | evalResult val => cases val with
                  | none => exact voprfSimSampleH2_isQueryBounded F outBits κ x u c₁
                  | some _ => exact .pure _ 1).mono (by omega)
        · exact (voprfSimSampleH2_isQueryBounded F outBits κ x u c).mono (by omega)
      · rw [ite_eq_right h01]
        by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · have hB : B = 3 := ite_eq_left (Or.inr h10)
          rw [ite_eq_left h10, hB]
          refine ((voprfSimEnsureH1_isQueryBounded F x c).bind (m := 2) fun (_, c₁) => ?_).mono
            (by omega)
          dsimp only
          split_ifs
          · exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun r => by
              rcases r with opt | _
              · cases opt with
                | none => exact voprfSimSampleH2_isQueryBounded F outBits κ x u c₁
                | some v => cases v with
                  | params _ _ => exact voprfSimSampleH2_isQueryBounded F outBits κ x u c₁
                  | value _ => exact .pure _ 1
              · exact voprfSimSampleH2_isQueryBounded F outBits κ x u c₁).mono (by omega)
          · exact (voprfSimSampleH2_isQueryBounded F outBits κ x u c₁).mono (by omega)
        · rw [ite_eq_right h10]
          exact (voprfSimSampleH2_isQueryBounded F outBits κ x u c).mono h1B
  | hashChal d tr =>
    dsimp only [voprfSimHandleRO]
    split_ifs
    · exact (voprfSimEnsureHChal_isQueryBounded F tr c).bind_pure.mono h1B
    · cases c.roOther.lookup (.hashChal d tr) with
      | some _ => exact .pure _ B
      | none =>
        exact (Machine.isQueryBounded_sample
          (ProbComp.isQueryBounded_uniform (ZMod (F.order d)))).bind_pure.mono h1B

private theorem voprfSimHandleNet_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (st : VOPRFStatus F.Desc (List Bool)) (netQ : VOPRFNetQ)
    (c : VOPRFSimCore F) :
    OracleComp.IsQueryBounded (voprfSimHandleNet F C st netQ c) 2 := by
  cases netQ with
  | readParams | readBlinded | readResponse => exact .pure _ 2
  | publishPK | registerPK _ =>
    dsimp only [voprfSimHandleNet]; split_ifs
    · exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_pure.mono (by omega)
    · exact .pure _ 2
  | deliverToServer a =>
    dsimp only [voprfSimHandleNet]
    cases st.committedKey with
    | none => exact .pure _ 2
    | some pk =>
      dsimp only
      by_cases ha : allowVDeliverToServer F C c.desc c.serverUsed st.allowed c.simResp
          (c.simBlinded.map Prod.snd) a = true
      · simp only [ha, ↓reduceIte]
        exact ((Machine.isQueryBounded_sample
            (ProbComp.isQueryBounded_uniform (ZMod (F.order c.desc)))).bind fun r =>
          (voprfSimEnsureHChal_isQueryBounded F _ c).bind_pure).mono (by omega)
      · simp only [ha]; exact .pure _ 2
  | deliverToClient resp =>
    dsimp only [voprfSimHandleNet]
    cases st.committedKey with
    | none => exact .pure _ 2
    | some pk =>
      cases c.simBlinded with
      | none => exact .pure _ 2
      | some sb =>
        dsimp only
        by_cases ha : allowVDeliverToClient F C c.desc c.simResp resp = true
        · simp only [ha, ↓reduceIte]
          exact ((voprfSimEnsureHChal_isQueryBounded F _ c).bind (m := 1) fun (_, c₁) => by
            split_ifs
            all_goals first
              | exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_pure
              | exact .pure _ 1).mono (by omega)
        · simp only [ha]; exact .pure _ 2

private theorem voprfSimWithCore_isQueryBounded {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (fallback : α) {B : ℕ}
    {k : VOPRFStatus F.Desc (List Bool) → VOPRFSimCore F → VSimProg F (α × VOPRFSimCore F)}
    (hk : ∀ st c, OracleComp.IsQueryBounded (k st c) B) (s : VOPRFSimState F) :
    OracleComp.IsQueryBounded (voprfSimWithCore F C fallback k s)
      (B + 1 + (if (0 : Fin 2) ∈ C then 0 else 1) + (if (1 : Fin 2) ∈ C then 0 else 1)) := by
  have hst : OracleComp.IsQueryBounded (voprfSimQueryStatus F) 1 := by
    unfold voprfSimQueryStatus
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_zero_right fun r => by
      cases r with
      | inl _ => exact .pure _ 0
      | inr r => cases r <;> exact .pure _ 0
  have hinit : ∀ st, OracleComp.IsQueryBounded (voprfSimInitCore F C st s)
      (if (0 : Fin 2) ∈ C then 0 else 1) := fun st => by
    unfold voprfSimInitCore
    cases s.core with
    | some _ => exact .pure _ _
    | none =>
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]
        exact .pure _ 0
      · simp only [h0, ↓reduceIte]
        exact (Machine.isQueryBounded_sample
          (ProbComp.isQueryBounded_uniform (ZMod (F.order st.param))ˣ)).bind_pure
  have hsync : ∀ st c, OracleComp.IsQueryBounded (voprfSimSyncBlinded F C st c)
      (if (1 : Fin 2) ∈ C then 0 else 1) := fun st c => by
    unfold voprfSimSyncBlinded
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte]
      exact .pure _ 0
    · simp only [h1, ↓reduceIte]
      split_ifs
      · cases c.simBlinded with
        | some _ => exact .pure _ 1
        | none =>
          exact (Machine.isQueryBounded_sample (sampleUnitElem_isQueryBounded F c.desc)).bind_pure
      · exact .pure _ 1
  unfold voprfSimWithCore
  refine (hst.bind (m := B + (if (0 : Fin 2) ∈ C then 0 else 1) +
      (if (1 : Fin 2) ∈ C then 0 else 1)) fun opt => ?_).mono (by omega)
  cases opt with
  | none => exact .pure _ _
  | some st =>
    refine ((hinit st).bind (m := B + (if (1 : Fin 2) ∈ C then 0 else 1)) fun c₀ =>
      ((hsync st c₀).bind fun c₁ => (hk st c₁).bind_pure).mono (by omega)).mono (by omega)

/-- `voprfSim F outBits` has constant polynomial call budget `Polynomial.C 5`. -/
theorem voprfSim_polyBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    (voprfSim F outBits).PolyBounded (Polynomial.C 5) := fun κ C => by
  rw [Polynomial.eval_C]
  have hro5 :
      (if ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) ∨ ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C) then 3 else 1) +
        1 + (if (0 : Fin 2) ∈ C then 0 else 1) + (if (1 : Fin 2) ∈ C then 0 else 1) ≤ 5 := by
    by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;> simp [h0, h1]
  have hnet5 : 2 + 1 + (if (0 : Fin 2) ∈ C then 0 else 1) +
      (if (1 : Fin 2) ∈ C then 0 else 1) ≤ 5 := by
    by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;> simp [h0, h1]
  refine ⟨OracleComp.IsCostBounded.pure _ 5, fun q s => ?_⟩
  rcases q with _ | (netQ | (⟨i, roQ⟩ | roQ))
  · exact OracleComp.IsCostBounded.pure _ 5
  · exact (voprfSimWithCore_isQueryBounded F C _ (B := 2)
      (fun st c => (voprfSimHandleNet_isQueryBounded F C st netQ c).bind_pure) s).mono hnet5
  · by_cases hi : i ∈ C
    · simp only [voprfSim, StateT.run, voprfSimHandle, hi, ↓reduceIte]
      exact (voprfSimWithCore_isQueryBounded F C _
        (fun st c => (voprfSimHandleRO_isQueryBounded F outBits s.secParam C st roQ c).bind_pure)
        s).mono hro5
    · simp only [voprfSim, StateT.run, voprfSimHandle, hi, ↓reduceIte]
      exact .pure _ 5
  · exact (voprfSimWithCore_isQueryBounded F C _
      (fun st c => (voprfSimHandleRO_isQueryBounded F outBits s.secParam C st roQ c).bind_pure)
      s).mono hro5

end Cslib.Crypto.Protocols.UC.VOPRF
