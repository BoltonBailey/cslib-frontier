/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Protocol
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Candidate Unified Simulator for Hashed-DH (`2HashDH`) UC OPRF

This module defines the candidate unified dummy-adversary simulator `oprfSim` for `oprfReal`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/Protocol.lean`) against `foprf`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/OPRF.lean`) across all four static corruption sets
`C : Finset (Fin 2)` and certifies its constant-polynomial call budget `Polynomial.C 6`
(`oprfSim_polyBounded`).

Exact black-box execution equality whenever the server is corrupted (`0 ∈ C`) in the typed pull
and programmable-RO model is proved in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/RealUnified.lean`
(`eval_exec_oprf_of_serverCorrupt`, covering both `C = {0}` and `C = {0, 1}`), along
with the universal until-bad advantage bound `advantage_oprf_le_bad`. Honest-server Gap-CDH /
One-More Gap-DH reductions (`C = ∅`, `C = {1}`) and strict machine PPT remain tracked in
`#8377`, `#5293`, and `#11047`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.OPRFSimCore`,
  `Cslib.Crypto.Protocols.UC.OPRF.OPRFSimState`,
  `Cslib.Crypto.Protocols.UC.OPRF.OPRFIdealNetQ`,
  `Cslib.Crypto.Protocols.UC.OPRF.OPRFIdealNetR`,
  `Cslib.Crypto.Protocols.UC.OPRF.SimProg`: simulator state, routed ideal network ports, and
  simulator oracle computation monad.
* `Cslib.Crypto.Protocols.UC.OPRF.simQueryStatus`,
  `Cslib.Crypto.Protocols.UC.OPRF.simInitCore`,
  `Cslib.Crypto.Protocols.UC.OPRF.simEnsureH1`,
  `Cslib.Crypto.Protocols.UC.OPRF.simHandleRO`,
  `Cslib.Crypto.Protocols.UC.OPRF.simHandleNet`,
  `Cslib.Crypto.Protocols.UC.OPRF.simWithCore`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfSimHandle`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfSim`: candidate unified dummy-adversary simulator `oprfSim`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.oprfSim_polyBounded`: constant-polynomial call budget
  `Polynomial.C 6` for `oprfSim`.

## References

* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified): `2HashDH`
  OPRF protocol.
* [S. Jarecki, A. Kiayias, H. Krawczyk, J. Xu, *Highly-Efficient and Composable Password-Protected
  Secret Sharing (Or: How to Protect Your Bitcoin Wallet Online)*][JareckiKiayiasKrawczykXu2016]
  (locator not verified): ticketed UC OPRF framework.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid protocols and simulators.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3, pp. 454–456 (`2HashDH` / `OPRF1`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Candidate unified dummy-adversary simulator `oprfSim` -/

/-- State of `oprfSim` after learning `desc` from `foprf`. -/
structure OPRFSimCore (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Public group description learned from `foprf.status`. -/
  desc : F.Desc
  /-- Simulated server key exponent (used when `0 ∉ C`). -/
  key : ℕ
  /-- Trapdoor cache for `H₁(desc, x)`. -/
  h1Trapdoor : List (List Bool × UnitScalar) := []
  /-- Lazy cache for `H₁(d', x)` on group descriptions `d' ≠ desc`. -/
  h1Other : List (OPRFROQuery F × List Bool) := []
  /-- Local cache for `H₂(x, u)`. -/
  h2Cache : List ((List Bool × List Bool) × ℕ) := []
  /-- Simulated blinding scalar and message `(r_sim, r_sim • g)` for a pending honest client. -/
  simBlinded : Option (UnitScalar × List Bool) := none
  /-- Simulated honest server outgoing response `b_sim`. -/
  simResp : Option (List Bool) := none
  /-- Number of blinded requests answered by the simulated honest server. -/
  serverUsed : ℕ := 0

/-- Full state of `oprfSim`. -/
structure OPRFSimState (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Initialized simulator core once `foprf.status` has been queried. -/
  core : Option (OPRFSimCore F) := none

/-- Routed network query type of `foprf` seen by `oprfSim`. -/
abbrev OPRFIdealNetQ : Type := RoutedNetQ 2 OPRFInput OPRFBackQ

/-- Routed network reply type of `foprf` seen by `oprfSim`. -/
abbrev OPRFIdealNetR (F : DecodablePrimeOrderGroupFamily) : Type :=
  RoutedNetR (OPRFOutput F.Desc) (OPRFBackR F.Desc)

/-- Programs inside `oprfSim` querying `foprf`'s routed network port. -/
abbrev SimProg (F : DecodablePrimeOrderGroupFamily) (α : Type) : Type :=
  ProbOracleComp (netSpec OPRFIdealNetQ (OPRFIdealNetR F)) α

/-- Query `foprf.status`. -/
@[expose] def simQueryStatus (F : DecodablePrimeOrderGroupFamily) :
    SimProg F (Option (OPRFStatus F.Desc)) := do
  match ← queryNet (NetQ := OPRFIdealNetQ) (NetR := OPRFIdealNetR F) (.inr .status) with
  | .inr (.status st) => return some st
  | _ => return none

/-- Ensure `OPRFSimCore` is initialized from `st.param`. -/
@[expose] noncomputable def simInitCore (F : DecodablePrimeOrderGroupFamily)
    (st : OPRFStatus F.Desc) (s : OPRFSimState F) : SimProg F (OPRFSimCore F) :=
  match s.core with
  | some c => pure c
  | none => do
    let k ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order st.param)))
    return { desc := st.param, key := k.val }

/-- Synchronize `simBlinded` with `st.pending` for an honest client (`1 ∉ C`). -/
@[expose] noncomputable def simSyncBlinded (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (st : OPRFStatus F.Desc) (c : OPRFSimCore F) :
    SimProg F (OPRFSimCore F) :=
  if (1 : Fin 2) ∈ C then pure c
  else if st.pending then
    match c.simBlinded with
    | some _ => pure c
    | none => do
      let (r, w) ← ProbOracleComp.sample (sampleUnitElem F c.desc)
      return { c with simBlinded := some (UnitScalar.ofUnit r, w) }
  else pure { c with simBlinded := none }

/-- Look up or lazily sample the trapdoor `UnitScalar` for `H₁(c.desc, x)`. -/
@[expose] noncomputable def simEnsureH1 (F : DecodablePrimeOrderGroupFamily)
    (x : List Bool) (c : OPRFSimCore F) : SimProg F (UnitScalar × OPRFSimCore F) :=
  match c.h1Trapdoor.lookup x with
  | some sc => pure (sc, c)
  | none => do
    let (t, _) ← ProbOracleComp.sample (sampleUnitElem F c.desc)
    let sc := UnitScalar.ofUnit t
    return (sc, { c with h1Trapdoor := (x, sc) :: c.h1Trapdoor })

/-- Sample a fresh `outBits κ`-bit `H₂` digest and prepend it to `c.h2Cache`. -/
@[expose] noncomputable def simSampleH2 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (x u : List Bool) (c : OPRFSimCore F) :
    SimProg F (OPRFROValue × OPRFSimCore F) := do
  let y ← ProbOracleComp.sample (dyadicSample outBits κ)
  return (.digest y, { c with h2Cache := ((x, u), y) :: c.h2Cache })

/-- Simulate one `oprfRO` query inside `oprfSim`. In the `0 ∈ C ∧ 1 ∉ C` branch, the fallback
`H₂` sample after `offlineEval` is unreachable against `foprf` (which always returns
`.evalResult (some y)` when `0 ∈ C`). In the `0 ∉ C ∧ 1 ∈ C` branch, the fallback `H₂` sample
when `.inl (1, .eval x)` returns `none` is reachable on ticket exhaustion and marks the one-more
Diffie–Hellman bad event. -/
noncomputable def simHandleRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (q : OPRFROQuery F) (c : OPRFSimCore F) :
    SimProg F (OPRFROValue × OPRFSimCore F) :=
  match q with
  | .hashGroup d x =>
    if F.encDesc d == F.encDesc c.desc then do
      let (sc, c₁) ← simEnsureH1 F x c
      return (.groupElem (blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))), c₁)
    else
      let key := OPRFROQuery.hashGroup d x
      match c.h1Other.lookup key with
      | some w => pure (.groupElem w, c)
      | none => do
        let (_, w) ← ProbOracleComp.sample (sampleUnitElem F d)
        return (.groupElem w, { c with h1Other := (key, w) :: c.h1Other })
  | .hashOut x u =>
    match c.h2Cache.lookup (x, u) with
    | some y => pure (.digest y, c)
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        if F.isElem (c.desc, u) then do
          let (sc, c₁) ← simEnsureH1 F x c
          match ← queryNet (NetQ := OPRFIdealNetQ) (NetR := OPRFIdealNetR F)
              (.inr (.offlineEval (unblindWord F c.desc sc u) x)) with
          | .inr (.evalResult (some y)) =>
            return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache })
          | _ => simSampleH2 F outBits κ x u c₁
        else simSampleH2 F outBits κ x u c
      else if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C then do
        let (sc, c₁) ← simEnsureH1 F x c
        let h := blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))
        if u == F.smul (c.desc, c.key, h) then
          match ← queryNet (NetQ := OPRFIdealNetQ) (NetR := OPRFIdealNetR F)
              (.inl (1, .eval x)) with
          | .inl (some (.value y)) =>
            return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache })
          | _ => simSampleH2 F outBits κ x u c₁
        else simSampleH2 F outBits κ x u c₁
      else simSampleH2 F outBits κ x u c

/-- Simulate one `oprfHybrid` network query against `foprf`. -/
@[expose] noncomputable def simHandleNet (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (st : OPRFStatus F.Desc) (netQ : OPRFNetQ) (c : OPRFSimCore F) :
    SimProg F (OPRFNetR F.Desc × OPRFSimCore F) :=
  match netQ with
  | .readParams => pure (.params c.desc, c)
  | .readBlinded => pure (.msg (c.simBlinded.map Prod.snd), c)
  | .readResponse => pure (.msg c.simResp, c)
  | .deliverToServer a =>
    if allowDeliverToServer F C c.desc c.serverUsed st.allowed c.simResp
        (c.simBlinded.map Prod.snd) a then
      pure (.ack, { c with
        simResp := some (F.smul (c.desc, c.key, a)), serverUsed := c.serverUsed + 1 })
    else pure (.ack, c)
  | .deliverToClient b => match c.simBlinded with
    | some (sc, _) =>
      if allowDeliverToClient F C c.desc c.simResp b then do
        let tag : Option (List Bool) :=
          if (0 : Fin 2) ∈ C then some (unblindWord F c.desc sc b) else none
        let _ ← queryNet (NetQ := OPRFIdealNetQ) (NetR := OPRFIdealNetR F) (.inr (.deliver tag))
        return (.ack, { c with
          simResp := if (0 : Fin 2) ∈ C then c.simResp else none, simBlinded := none })
      else pure (.ack, c)
    | none => pure (.ack, c)

/-- Query `foprf.status`, initialize/synchronize `OPRFSimCore`, and execute `k st c₁`. The
`fallback` return is unreachable against `foprf`, whose `status` query always returns
`.status _`. -/
noncomputable def simWithCore {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (fallback : α)
    (k : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (α × OPRFSimCore F))
    (s : OPRFSimState F) : SimProg F (α × OPRFSimState F) := do
  let some st ← simQueryStatus F | return (fallback, s)
  let c₀ ← simInitCore F st s
  let c₁ ← simSyncBlinded F C st c₀
  let (r, c₂) ← k st c₁
  return (r, { s with core := some c₂ })

/-- Explicit transition handler of `oprfSim` on `OPRFSimState F`. -/
@[expose] noncomputable def oprfSimHandle (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (C : Finset (Fin 2)) (q : RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (s : OPRFSimState F) :
    SimProg F (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F) × OPRFSimState F) :=
  match q with
  | .inl _ => pure (.inl none, s)
  | .inr (.inl netQ) =>
    simWithCore F C (.inr (.inl .ack)) (fun st c => do
      let (r, c') ← simHandleNet F C st netQ c; return (.inr (.inl r), c')) s
  | .inr (.inr (.inl (i, roQ))) =>
    if i ∈ C then
      simWithCore F C (.inr (.inr (.inl none))) (fun _ c => do
        let (v, c') ← simHandleRO F outBits s.secParam C roQ c
        return (.inr (.inr (.inl (some v))), c')) s
    else pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr roQ)) =>
    simWithCore F C (.inr (.inr (.inr (.digest 0)))) (fun _ c => do
      let (v, c') ← simHandleRO F outBits s.secParam C roQ c
      return (.inr (.inr (.inr v)), c')) s

/-- Candidate unified dummy-adversary simulator `oprfSim F outBits` for `oprfReal` against `foprf`
across all static corruption sets `C : Finset (Fin 2)` (emulation proofs tracked in `#8377`). -/
@[expose] noncomputable def oprfSim (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) OPRFBackQ (OPRFBackR F.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) := fun κ C => {
  State := OPRFSimState F
  init := pure { secParam := κ }
  handle q s := oprfSimHandle F outBits C q s }

/-! ### Simulator handler equations -/

/-- Unfolding equation for `simHandleRO` on a `hashGroup` query. -/
theorem simHandleRO_hashGroup (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (x : List Bool) (c : OPRFSimCore F) :
    simHandleRO F outBits κ C (.hashGroup d x) c =
      if F.encDesc d == F.encDesc c.desc then do
        let (sc, c₁) ← simEnsureH1 F x c
        return (.groupElem (blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))), c₁)
      else
        let key := OPRFROQuery.hashGroup d x
        match c.h1Other.lookup key with
        | some w => pure (.groupElem w, c)
        | none => do
          let (_, w) ← ProbOracleComp.sample (sampleUnitElem F d)
          return (.groupElem w, { c with h1Other := (key, w) :: c.h1Other }) := by
  simp only [simHandleRO]; rfl

/-- `simHandleRO` returns a cached `H₂` digest without touching `foprf`. -/
theorem simHandleRO_hashOut_of_some (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {x u : List Bool} {y : ℕ} {c : OPRFSimCore F}
    (hlk : c.h2Cache.lookup (x, u) = some y) :
    simHandleRO F outBits κ C (.hashOut x u) c = pure (.digest y, c) := by
  simp only [simHandleRO, hlk]

/-- `simHandleRO` on `H₂(x, u)` under corrupted server (`0 ∈ C ∧ 1 ∉ C`) and valid `u` unblinds
`u` via `simEnsureH1` and queries `foprf.offlineEval`. -/
theorem simHandleRO_hashOut_corruptServer (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C)
    {x u : List Bool} {c : OPRFSimCore F} (hlk : c.h2Cache.lookup (x, u) = none)
    (hu : F.isElem (c.desc, u) = true) :
    simHandleRO F outBits κ C (.hashOut x u) c = do
      let (sc, c₁) ← simEnsureH1 F x c
      match ← queryNet (NetQ := OPRFIdealNetQ) (NetR := OPRFIdealNetR F)
          (.inr (.offlineEval (unblindWord F c.desc sc u) x)) with
      | .inr (.evalResult (some y)) =>
        return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache })
      | _ => do
        let y ← ProbOracleComp.sample (dyadicSample outBits κ)
        return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache }) := by
  simp only [simHandleRO, hlk, hC.1, hC.2, not_false_eq_true, and_self, ↓reduceIte, hu,
    simSampleH2]; rfl

/-- `simHandleRO` on `H₂(x, u)` under corrupted server (`0 ∈ C ∧ 1 ∉ C`) and invalid group word
`u` lazily samples a fresh `outBits κ`-bit digest. -/
theorem simHandleRO_hashOut_corruptServer_notElem (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C)
    {x u : List Bool} {c : OPRFSimCore F} (hlk : c.h2Cache.lookup (x, u) = none)
    (hu : F.isElem (c.desc, u) = false) :
    simHandleRO F outBits κ C (.hashOut x u) c = do
      let y ← ProbOracleComp.sample (dyadicSample outBits κ)
      return (.digest y, { c with h2Cache := ((x, u), y) :: c.h2Cache }) := by
  simp only [simHandleRO, hlk, hC.1, hC.2, not_false_eq_true, and_self, ↓reduceIte, hu,
    Bool.false_eq_true, simSampleH2]

/-- `simHandleRO` on `H₂(x, u)` under corrupted client (`0 ∉ C ∧ 1 ∈ C`) forwards an `eval` query
for `x` when `u` matches `c.key • H₁(c.desc, x)` and lazily samples a fallback digest otherwise. -/
theorem simHandleRO_hashOut_corruptClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C)
    {x u : List Bool} {c : OPRFSimCore F} (hlk : c.h2Cache.lookup (x, u) = none) :
    simHandleRO F outBits κ C (.hashOut x u) c = do
      let (sc, c₁) ← simEnsureH1 F x c
      let h := blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))
      if u == F.smul (c.desc, c.key, h) then
        match ← queryNet (NetQ := OPRFIdealNetQ) (NetR := OPRFIdealNetR F)
            (.inl (1, .eval x)) with
        | .inl (some (.value y)) =>
          return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache })
        | _ => do
          let y ← ProbOracleComp.sample (dyadicSample outBits κ)
          return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache })
      else do
        let y ← ProbOracleComp.sample (dyadicSample outBits κ)
        return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache }) := by
  simp only [simHandleRO, hlk, hC.1, hC.2, not_true_eq_false, not_false_eq_true, and_self,
    ↓reduceIte, simSampleH2]; rfl

/-- `simHandleRO` on an uncached `H₂(x, u)` when server and client share corruption status
(`C = ∅` or `C = {0, 1}`) lazily samples a fresh `outBits κ`-bit digest. -/
theorem simHandleRO_hashOut_fresh (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h01 : ¬ ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C))
    (h10 : ¬ ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C))
    {x u : List Bool} {c : OPRFSimCore F} (hlk : c.h2Cache.lookup (x, u) = none) :
    simHandleRO F outBits κ C (.hashOut x u) c = do
      let y ← ProbOracleComp.sample (dyadicSample outBits κ)
      return (.digest y, { c with h2Cache := ((x, u), y) :: c.h2Cache }) := by
  simp only [simHandleRO, hlk, h01, h10, ↓reduceIte, simSampleH2]

/-- When party `1` is corrupted (`1 ∈ C`), `simWithCore` skips blinded-message synchronization and
passes `simInitCore` directly to `k`. -/
theorem simWithCore_of_mem_client {α : Type} (F : DecodablePrimeOrderGroupFamily)
    {C : Finset (Fin 2)} (hC : (1 : Fin 2) ∈ C) (fallback : α)
    (k : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (α × OPRFSimCore F))
    (s : OPRFSimState F) :
    simWithCore F C fallback k s = do
      let some st ← simQueryStatus F | return (fallback, s)
      let c₀ ← simInitCore F st s
      let (r, c₂) ← k st c₀
      return (r, { s with core := some c₂ }) := by
  unfold simWithCore; congr 1; funext opt; cases opt with
  | none => rfl
  | some st => simp only [simSyncBlinded, hC, ↓reduceIte, pure_bind]

/-- When party `1` is honest (`1 ∉ C`), `simWithCore` synchronizes `simBlinded` with
`st.pending` via `sampleUnitElem` before calling `k`. -/
theorem simWithCore_of_not_mem_client {α : Type} (F : DecodablePrimeOrderGroupFamily)
    {C : Finset (Fin 2)} (hC : (1 : Fin 2) ∉ C) (fallback : α)
    (k : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (α × OPRFSimCore F))
    (s : OPRFSimState F) :
    simWithCore F C fallback k s = do
      let some st ← simQueryStatus F | return (fallback, s)
      let c₀ ← simInitCore F st s
      let c₁ : OPRFSimCore F ←
        if st.pending then
          match c₀.simBlinded with
          | some _ => pure c₀
          | none => (do
            let (r, w) ← ProbOracleComp.sample (sampleUnitElem F c₀.desc)
            return { c₀ with simBlinded := some (UnitScalar.ofUnit r, w) } :
              SimProg F (OPRFSimCore F))
        else pure { c₀ with simBlinded := none }
      let (r, c₂) ← k st c₁
      return (r, { s with core := some c₂ }) := by
  unfold simWithCore; congr 1; funext opt; cases opt with
  | none => rfl
  | some st =>
    simp only [simSyncBlinded, hC, ↓reduceIte]
    congr 1; funext c₀
    by_cases hp : st.pending
    · simp only [hp, ↓reduceIte]; cases c₀.simBlinded <;> rfl
    · simp only [hp, ↓reduceIte, Bool.false_eq_true]

/-- Closed evaluation of `simQueryStatus F` against a corruption-routed `foprf` ideal
functionality returns `some f.toStatus` without changing state `f`. -/
theorem runWith_simQueryStatus_foprf (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (f : OPRFState F.Desc) :
    ProbOracleComp.runWith
        (fun (q : OPRFIdealNetQ) (s : OPRFState F.Desc) =>
          Machine.closeEval
            (((corruptRouter C ((foprf gen outBits).toProtocol κ C)).handle (.inr q)).run s))
        (simQueryStatus F) f = PMF.pure (some f.toStatus, f) := by
  unfold simQueryStatus
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  let step : (q : OPRFIdealNetQ) → StateT (OPRFState F.Desc) PMF (OPRFIdealNetR F) :=
    fun q s => Machine.closeEval
      (((corruptRouter C ((foprf gen outBits).toProtocol κ C)).handle (.inr q)).run s)
  have hstat : step (.inr .status) f = PMF.pure (.inr (.status f.toStatus), f) :=
    (closeEval_corruptRouter_inr_inr C ((foprf gen outBits).toProtocol κ C) .status f).trans <|
      (congrArg (PMF.map _) (Machine.closeEval_sample (foprfOnBackdoor outBits .status f))).trans <|
        by
          simp only [foprfOnBackdoor, ProbComp.eval_pure]
          exact PMF.pure_map _ _
  refine (congrArg (PMF.bind · fun x => ProbOracleComp.runWith step
    (match x.1 with | .inr (.status st) => pure (some st) | _ => pure none) x.2) hstat).trans ?_
  rw [PMF.pure_bind, ProbOracleComp.runWith_pure]

/-! ### Simulator call budget -/

private theorem simEnsureH1_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (x : List Bool) (c : OPRFSimCore F) : OracleComp.IsQueryBounded (simEnsureH1 F x c) 1 := by
  unfold simEnsureH1; cases c.h1Trapdoor.lookup x with
  | some _ => exact .pure _ 1
  | none => exact (Machine.isQueryBounded_sample (sampleUnitElem_isQueryBounded F c.desc)).bind_pure

private theorem simSampleH2_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (x u : List Bool) (c : OPRFSimCore F) :
    OracleComp.IsQueryBounded (simSampleH2 F outBits κ x u c) 1 :=
  (Machine.isQueryBounded_sample (dyadicSample_isQueryBounded outBits κ)).bind_pure

private theorem simHandleRO_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (q : OPRFROQuery F) (c : OPRFSimCore F) :
    OracleComp.IsQueryBounded (simHandleRO F outBits κ C q c) 3 := by
  cases q with
  | hashGroup d x =>
    dsimp only [simHandleRO]; split_ifs
    · exact (simEnsureH1_isQueryBounded F x c).bind_pure.mono (by omega)
    · cases c.h1Other.lookup (.hashGroup d x) with
      | some _ => exact .pure _ 3
      | none =>
        exact (Machine.isQueryBounded_sample (sampleUnitElem_isQueryBounded F d)).bind_pure.mono
          (by omega)
  | hashOut x u =>
    dsimp only [simHandleRO]
    cases c.h2Cache.lookup (x, u) with
    | some _ => exact .pure _ 3
    | none =>
      dsimp only; split_ifs
      · exact ((simEnsureH1_isQueryBounded F x c).bind fun (_, c₁) =>
          (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun r => by
            rcases r with _ | back
            · exact simSampleH2_isQueryBounded F outBits κ x u c₁
            · cases back with
              | status _ => exact simSampleH2_isQueryBounded F outBits κ x u c₁
              | evalResult val => cases val with
                | none => exact simSampleH2_isQueryBounded F outBits κ x u c₁
                | some _ => exact .pure _ 1).mono (by omega)
      · exact (simSampleH2_isQueryBounded F outBits κ x u c).mono (by omega)
      · refine ((simEnsureH1_isQueryBounded F x c).bind (m := 2) fun (_, c₁) => ?_).mono (by omega)
        dsimp only; split_ifs
        · exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun r => by
            rcases r with opt | _
            · cases opt with
              | none => exact simSampleH2_isQueryBounded F outBits κ x u c₁
              | some v => cases v with
                | params _ => exact simSampleH2_isQueryBounded F outBits κ x u c₁
                | value _ => exact .pure _ 1
            · exact simSampleH2_isQueryBounded F outBits κ x u c₁).mono (by omega)
        · exact (simSampleH2_isQueryBounded F outBits κ x u c₁).mono (by omega)
      · exact (simSampleH2_isQueryBounded F outBits κ x u c).mono (by omega)

private theorem simWithCore_isQueryBounded {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (fallback : α) {B : ℕ}
    {k : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (α × OPRFSimCore F)}
    (hk : ∀ st c, OracleComp.IsQueryBounded (k st c) B) (s : OPRFSimState F) :
    OracleComp.IsQueryBounded (simWithCore F C fallback k s) (B + 3) := by
  have hst : OracleComp.IsQueryBounded (simQueryStatus F) 1 := by
    unfold simQueryStatus
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_zero_right fun r => by
      cases r with
      | inl _ => exact .pure _ 0
      | inr r => cases r <;> exact .pure _ 0
  have hinit : ∀ st, OracleComp.IsQueryBounded (simInitCore F st s) 1 := fun st => by
    unfold simInitCore; cases s.core with
    | some _ => exact .pure _ 1
    | none =>
      exact (Machine.isQueryBounded_sample
        (ProbComp.isQueryBounded_uniform (ZMod (F.order st.param)))).bind_pure
  have hsync : ∀ st c, OracleComp.IsQueryBounded (simSyncBlinded F C st c) 1 := fun st c => by
    unfold simSyncBlinded; split_ifs
    · exact .pure _ 1
    · cases c.simBlinded with
      | some _ => exact .pure _ 1
      | none =>
        exact (Machine.isQueryBounded_sample (sampleUnitElem_isQueryBounded F c.desc)).bind_pure
    · exact .pure _ 1
  unfold simWithCore
  refine (hst.bind (m := B + 2) fun opt => ?_).mono (by omega)
  cases opt with
  | none => exact .pure _ (B + 2)
  | some st =>
    exact ((hinit st).bind fun c₀ => (hsync st c₀).bind fun c₁ => (hk st c₁).bind_pure).mono
      (by omega)

/-- `oprfSim F outBits` has constant polynomial call budget `Polynomial.C 6`. -/
theorem oprfSim_polyBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    (oprfSim F outBits).PolyBounded (Polynomial.C 6) := fun κ C => by
  rw [Polynomial.eval_C]
  refine ⟨OracleComp.IsCostBounded.pure _ 6, fun q s => ?_⟩
  rcases q with _ | (netQ | (⟨i, roQ⟩ | roQ))
  · exact OracleComp.IsCostBounded.pure _ 6
  · refine (simWithCore_isQueryBounded F C _ (B := 1) (fun st c => ?_) s).mono (by omega)
    have hnet : OracleComp.IsQueryBounded (simHandleNet F C st netQ c) 1 := by
      cases netQ with
      | readParams | readBlinded | readResponse => exact OracleComp.IsCostBounded.pure _ 1
      | deliverToServer a =>
        dsimp only [simHandleNet]; split_ifs <;> exact OracleComp.IsCostBounded.pure _ 1
      | deliverToClient b =>
        dsimp only [simHandleNet]; cases c.simBlinded with
        | none => exact OracleComp.IsCostBounded.pure _ 1
        | some _ =>
          dsimp only; split_ifs
          all_goals first
            | exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_pure
            | exact .pure _ 1
    exact hnet.bind_pure
  · by_cases hi : i ∈ C
    · simp only [oprfSim, StateT.run, oprfSimHandle, hi, ↓reduceIte]
      exact simWithCore_isQueryBounded F C _ (B := 3)
        (fun _ c => (simHandleRO_isQueryBounded F outBits s.secParam C roQ c).bind_pure) s
    · simp only [oprfSim, StateT.run, oprfSimHandle, hi, ↓reduceIte]
      exact .pure _ 6
  · exact simWithCore_isQueryBounded F C _ (B := 3)
      (fun _ c => (simHandleRO_isQueryBounded F outBits s.secParam C roQ c).bind_pure) s

end Cslib.Crypto.Protocols.UC.OPRF
