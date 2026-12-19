/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Defs
public import CslibFrontier.Crypto.Protocols.UC.JointState

/-!
# Multi-session UC Diffie–Hellman key exchange definitions

This module defines the shared-setup lazy multi-session Diffie–Hellman key exchange protocol
`dhMultiReal`, the shared-setup lazy multi-session ideal key exchange functionality
`fkeGroupMulti`, and the joint multi-session simulator `dhMultiSim` over an arbitrary session
identifier type `SID` with `[DecidableEq SID]` (tracked under `#11047`, `#8377`, `#5293`).

`dhMultiReal` and `fkeGroupMulti` sample `d ← gen κ` at initialization,
while `dhMultiSim` starts with `[]` and fetches the shared group
description from `fkeGroupMulti`'s backdoor.
All three machines maintain association-list tables `List (SID × _)`.

This is an original formalization of this library for the static-corruption pull-based word model
(not Definition 6 of [Canetti2020]).

## Main definitions

* `Cslib.Crypto.Protocols.UC.assocGet`, `Cslib.Crypto.Protocols.UC.assocSet`: total
  association-list lookup and overwrite operations over `[DecidableEq SID]`.
* `Cslib.Crypto.Protocols.UC.DhSessionState`, `Cslib.Crypto.Protocols.UC.DhMultiState`,
  `Cslib.Crypto.Protocols.UC.dhMultiProtocol`, `Cslib.Crypto.Protocols.UC.dhMultiReal`:
  shared-parameter lazy multi-session DH protocol composed with
  `IdealFunctionality.multiSessionProtocol SID (fauthDuplex fun _ _ => true)`.
* `Cslib.Crypto.Protocols.UC.KeMultiBackdoor`, `Cslib.Crypto.Protocols.UC.KeGroupMultiState`,
  `Cslib.Crypto.Protocols.UC.fkeGroupMulti`: shared-parameter lazy multi-session ideal key
  exchange functionality.
* `Cslib.Crypto.Protocols.UC.routedNetSID`, `Cslib.Crypto.Protocols.UC.routedNetToSingle`,
  `Cslib.Crypto.Protocols.UC.dhMultiSim`: joint multi-session dummy-adversary simulator.

## References

* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]: joint
  multi-session ideal functionalities and `SubSessionInput` / `SubSessionBackdoor`.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.11, Exercise 10.11 (Multi-DDH / DDH random self-reducibility).
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Association-list lookup and overwrite helpers -/

/-- Look up the first entry matching `sid` in an association list `tbl`. -/
@[expose] def assocGet {SID V : Type} [DecidableEq SID] (tbl : List (SID × V)) (sid : SID) :
    Option V :=
  (tbl.find? fun p => decide (p.1 = sid)).map Prod.snd

/-- Overwrite the association-list entry for `sid`, stripping any earlier entries for `sid` so
that `assocGet` sees `v` and re-updates never accumulate stale duplicates. -/
@[expose] def assocSet {SID V : Type} [DecidableEq SID] (tbl : List (SID × V)) (sid : SID)
    (v : V) : List (SID × V) :=
  (sid, v) :: tbl.filter (fun p => !decide (p.1 = sid))

/-- Lookup in an empty association list returns `none`. -/
@[simp, dhke_simps]
theorem assocGet_nil {SID V : Type} [DecidableEq SID] (sid : SID) :
    assocGet ([] : List (SID × V)) sid = none := rfl

/-- Looking up `sid` immediately after `assocSet tbl sid v` returns `some v`. -/
@[simp, dhke_simps]
theorem assocGet_assocSet_self {SID V : Type} [DecidableEq SID]
    (tbl : List (SID × V)) (sid : SID) (v : V) :
    assocGet (assocSet tbl sid v) sid = some v := by
  simp [assocGet, assocSet]

/-- Looking up a distinct key `sid' ≠ sid` is unaffected by `assocSet tbl sid v`. -/
@[simp, dhke_simps]
theorem assocGet_assocSet_ne {SID V : Type} [DecidableEq SID]
    (tbl : List (SID × V)) {sid sid' : SID} (hne : sid' ≠ sid) (v : V) :
    assocGet (assocSet tbl sid v) sid' = assocGet tbl sid' := by
  simp only [assocGet, assocSet, List.find?_cons, List.find?_filter,
    decide_eq_false (Ne.symm hne)]
  congr 2
  funext p
  by_cases hp : p.1 = sid' <;> simp [hp, hne]

/-- Conditional lookup equation for `assocGet (assocSet tbl sid v) sid'`. -/
theorem assocGet_assocSet {SID V : Type} [DecidableEq SID]
    (tbl : List (SID × V)) (sid sid' : SID) (v : V) :
    assocGet (assocSet tbl sid v) sid' = if sid' = sid then some v else assocGet tbl sid' := by
  by_cases h : sid' = sid
  · subst h
    simp
  · simp [h]

/-- Overwriting `sid` twice keeps only the later value `v₂`. -/
@[simp, dhke_simps]
theorem assocSet_assocSet_self {SID V : Type} [DecidableEq SID]
    (tbl : List (SID × V)) (sid : SID) (v₁ v₂ : V) :
    assocSet (assocSet tbl sid v₁) sid v₂ = assocSet tbl sid v₂ := by
  simp only [assocSet, List.filter_cons, decide_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, List.filter_filter]
  congr 2
  funext p
  by_cases hp : p.1 = sid <;> simp [hp]

/-! ### Lazy multi-session Diffie–Hellman protocol `dhMultiReal` -/

/-- Per-session state of `dhMultiProtocol`: lazily sampled exponents `exps` and per-party start
flags `(started0, started1)`. -/
structure DhSessionState : Type where
  /-- Lazily sampled Diffie–Hellman exponents for this session. -/
  exps : Option DhExps := none
  /-- Whether party `0` has already submitted its public share for this session. -/
  started0 : Bool := false
  /-- Whether party `1` has already submitted its public share for this session. -/
  started1 : Bool := false
  deriving DecidableEq, Repr

/-- Whether party `i` has started its key exchange in session state `s`. -/
@[expose] def DhSessionState.started (s : DhSessionState) (i : Fin 2) : Bool :=
  if i = 0 then s.started0 else s.started1

/-- Party `0` started flag projection on `DhSessionState`. -/
@[simp, dhke_simps]
theorem DhSessionState.started_zero (s : DhSessionState) : s.started 0 = s.started0 := rfl

/-- Party `1` started flag projection on `DhSessionState`. -/
@[simp, dhke_simps]
theorem DhSessionState.started_one (s : DhSessionState) : s.started 1 = s.started1 := rfl

/-- Mark party `i` as having submitted its public share in session state `s`. -/
@[expose] def DhSessionState.setStarted (s : DhSessionState) (i : Fin 2) : DhSessionState :=
  if i = 0 then { s with started0 := true } else { s with started1 := true }

/-- Marking party `0` started updates `started0`. -/
@[simp, dhke_simps]
theorem DhSessionState.setStarted_zero (s : DhSessionState) :
    s.setStarted 0 = { s with started0 := true } := rfl

/-- Marking party `1` started updates `started1`. -/
@[simp, dhke_simps]
theorem DhSessionState.setStarted_one (s : DhSessionState) :
    s.setStarted 1 = { s with started1 := true } := rfl

/-- Marking party `i` started sets its started flag to `true`. -/
@[simp, dhke_simps]
theorem DhSessionState.started_setStarted_self (s : DhSessionState) (i : Fin 2) :
    (s.setStarted i).started i = true := by
  fin_cases i <;> rfl

/-- Marking party `i` started preserves `exps`. -/
@[simp, dhke_simps]
theorem DhSessionState.setStarted_exps (s : DhSessionState) (i : Fin 2) :
    (s.setStarted i).exps = s.exps := by
  fin_cases i <;> rfl

/-- State of `dhMultiProtocol`: the shared security parameter, the shared sampled group description
`desc`, and a lazy association list of initialized sessions. -/
structure DhMultiState (F : DecodablePrimeOrderGroupFamily) (SID : Type) : Type where
  /-- Security parameter stored at initialization for lazy per-session exponent sampling. -/
  secParam : ℕ
  /-- Shared public group description sampled once at initialization. -/
  desc : F.Desc
  /-- Association list of lazily activated per-session Diffie–Hellman states. -/
  sessions : List (SID × DhSessionState) := []

/-- Single honest-party activation step of `dhMultiProtocol` on `KeGroupInput.key` for session
`sid`, using the authenticated channel submodule `IdealFunctionality.multiSessionProtocol`. -/
@[expose] noncomputable def dhMultiKeyStep (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] (i : Fin 2) (sid : SID) (s : DhMultiState F SID) :
    ProbOracleComp (partySpec 2 (SubSessionInput SID AuthInput) (List Bool))
      (Option (F.Desc ⊕ List Bool) × DhMultiState F SID) := do
  let sess := (assocGet s.sessions sid).getD {}
  let e ← ProbOracleComp.sample (dhResolveExps F s.secParam s.desc sess.exps)
  let ei := e.get i
  if !sess.started i then do
    let _ ← ProbOracleComp.query (spec := partySpec 2 (SubSessionInput SID AuthInput) (List Bool))
      (i, ⟨sid, .send (shareWord F s.desc ei)⟩)
    let r ← ProbOracleComp.query (spec := partySpec 2 (SubSessionInput SID AuthInput) (List Bool))
      (i, ⟨sid, .recv⟩)
    let sess' := ({ sess with exps := some e }).setStarted i
    pure (Sum.inr <$> r.bind (deriveKey F s.desc ei),
      { s with sessions := assocSet s.sessions sid sess' })
  else do
    let r ← ProbOracleComp.query (spec := partySpec 2 (SubSessionInput SID AuthInput) (List Bool))
      (i, ⟨sid, .recv⟩)
    let sess' := { sess with exps := some e }
    pure (Sum.inr <$> r.bind (deriveKey F s.desc ei),
      { s with sessions := assocSet s.sessions sid sess' })

/-- Multi-session Diffie–Hellman protocol over `SubSessionInput SID AuthInput`: draws a shared
group description `d ← gen κ` once at initialization and lazily instantiates each session `sid`
on first `KeGroupInput.key` activation. -/
@[expose] noncomputable def dhMultiProtocol (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID] :
    HybridProtocol 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      Unit (Option F.Desc) (SubSessionInput SID AuthInput) (List Bool) :=
  fun κ C =>
    { State := DhMultiState F SID
      init := do
        let d ← gen κ
        return { secParam := κ, desc := d, sessions := [] }
      handle
        | .inl (i, req) => fun s =>
            if i ∈ C then pure (none, s)
            else match req.input with
              | .params => pure (some (.inl s.desc), s)
              | .key => dhMultiKeyStep F i req.ssid s
        | .inr () => fun s => pure (some s.desc, s) }

/-- Network query type of `dhMultiReal`: read the shared group description (`Sum.inl ()`), or
send a corruption-routed multi-session query to `fauthDuplex`. -/
abbrev DhMultiNetQ (SID : Type) : Type :=
  Unit ⊕ RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor)

/-- Full adversary-facing routed query type of `dhMultiReal`. -/
abbrev DhMultiRealQ (SID : Type) : Type :=
  RoutedNetQ 2 (SubSessionInput SID KeGroupInput) (DhMultiNetQ SID)

/-- Full adversary-facing routed reply type of `dhMultiReal`. -/
abbrev DhMultiRealR (F : DecodablePrimeOrderGroupFamily) : Type :=
  RoutedNetR (F.Desc ⊕ List Bool) (DhNetR F)

/-- Real-world multi-session Diffie–Hellman protocol obtained by composing `dhMultiProtocol` with
the lazy multi-session authenticated channel
`IdealFunctionality.multiSessionProtocol SID (fauthDuplex fun _ _ => true)`. -/
noncomputable abbrev dhMultiReal (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID] :
    Protocol 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) :=
  compose (dhMultiProtocol F gen SID)
    (IdealFunctionality.multiSessionProtocol SID (fauthDuplex fun _ _ => true))

/-! ### Shared-setup multi-session ideal key exchange `fkeGroupMulti` -/

/-- Backdoor query type of `fkeGroupMulti`: read the shared group description without allocating a
session (`Sum.inl ()`), or issue a per-session `KeBackdoor` query (`Sum.inr ⟨sid, q⟩`). -/
abbrev KeMultiBackdoor (SID : Type) : Type := Unit ⊕ SubSessionBackdoor SID KeBackdoor

/-- State of `fkeGroupMulti`: shared security parameter, static corruption flag, shared group
description, and lazy association list of per-session `KeState` entries. -/
structure KeGroupMultiState (F : DecodablePrimeOrderGroupFamily) (SID : Type) : Type where
  /-- Security parameter fixed at invocation. -/
  secParam : ℕ
  /-- Static corruption indicator (`C ≠ ∅`). -/
  external : Bool
  /-- Shared group description sampled once at initialization. -/
  desc : F.Desc
  /-- Lazily initialized per-session key-exchange states. -/
  sessions : List (SID × KeState) := []

/-- Default unstarted `KeState` for a newly touched session in `KeGroupMultiState`. -/
@[expose] def KeGroupMultiState.emptySession {F : DecodablePrimeOrderGroupFamily} {SID : Type}
    (s : KeGroupMultiState F SID) : KeState :=
  { secParam := s.secParam, external := s.external, key := none }

/-- Resolve a session's ideal key lazily on its first honest `KeGroupInput.key` activation when no
party is corrupted (`!s.external`). -/
@[expose] noncomputable def KeGroupMultiState.resolveKey {F : DecodablePrimeOrderGroupFamily}
    {SID : Type} (s : KeGroupMultiState F SID) (ke : KeState) : ProbComp KeState :=
  if !s.external && ke.key.isNone then do
    let k ← uniformKey F s.desc
    return { ke with key := some k }
  else pure ke

/-- Party-input step of `fkeGroupMulti`: `.params` returns the shared group description without
allocating a session, while `.key` lazily resolves the ideal key (when `C = ∅`) and steps
`KeState.input`. -/
@[expose] noncomputable def KeGroupMultiState.input {F : DecodablePrimeOrderGroupFamily}
    {SID : Type} [DecidableEq SID] (i : Fin 2) (req : SubSessionInput SID KeGroupInput)
    (s : KeGroupMultiState F SID) :
    ProbComp (Option (F.Desc ⊕ List Bool) × KeGroupMultiState F SID) :=
  match req.input with
  | .params => pure (some (.inl s.desc), s)
  | .key => do
    let ke0 := (assocGet s.sessions req.ssid).getD s.emptySession
    let ke1 ← s.resolveKey ke0
    let (out, ke2) := KeState.input i ke1
    return (Sum.inr <$> out, { s with sessions := assocSet s.sessions req.ssid ke2 })

/-- Backdoor step of `fkeGroupMulti`: `Sum.inl ()` returns the shared group description with false
request flags without allocating any session, while `Sum.inr ⟨sid, q⟩` lazily runs
`KeState.backdoor` on session `sid`. -/
@[expose] def KeGroupMultiState.backdoor (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] (q : KeMultiBackdoor SID) (s : KeGroupMultiState F SID) :
    KeGroupStatus F × KeGroupMultiState F SID :=
  match q with
  | .inl () => ({ desc := s.desc, req0 := false, req1 := false }, s)
  | .inr bq =>
    let ke0 := (assocGet s.sessions bq.ssid).getD s.emptySession
    let ((req0, req1), ke1) :=
      KeState.backdoor (fun _ k => F.isElem (s.desc, k)) bq.query ke0
    ({ desc := s.desc, req0, req1 },
      { s with sessions := assocSet s.sessions bq.ssid ke1 })

/-- Shared-setup lazy multi-session ideal key exchange over arbitrary `[DecidableEq SID]`. -/
@[expose] noncomputable def fkeGroupMulti (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID] :
    IdealFunctionality 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) where
  State := KeGroupMultiState F SID
  init κ C := do
    let d ← gen κ
    return { secParam := κ, external := decide (C ≠ ∅), desc := d, sessions := [] }
  onInput := KeGroupMultiState.input
  onBackdoor q s := pure (KeGroupMultiState.backdoor F q s)

/-! ### Multi-session dummy-adversary simulator `dhMultiSim` -/

/-- Routed network query type exported by `fkeGroupMulti.toProtocol`. -/
abbrev KeMultiGroupNetQ (SID : Type) : Type :=
  RoutedNetQ 2 (SubSessionInput SID KeGroupInput) (KeMultiBackdoor SID)

/-- Extract the session identifier from a multi-session routed duplex network query. -/
@[expose] def routedNetSID {n : ℕ} {SID In BackQ : Type} :
    RoutedNetQ n (SubSessionInput SID In) (SubSessionBackdoor SID BackQ) → SID
  | .inl (_, req) => req.ssid
  | .inr req => req.ssid

/-- `routedNetSID` on a routed party query returns the sub-session identifier. -/
@[simp, dhke_simps]
theorem routedNetSID_inl {n : ℕ} {SID In BackQ : Type} (i : Fin n)
    (req : SubSessionInput SID In) :
    routedNetSID (BackQ := BackQ) (.inl (i, req)) = req.ssid := rfl

/-- `routedNetSID` on a routed backdoor query returns the sub-session identifier. -/
@[simp, dhke_simps]
theorem routedNetSID_inr {n : ℕ} {SID In BackQ : Type} (req : SubSessionBackdoor SID BackQ) :
    routedNetSID (n := n) (In := In) (.inr req) = req.ssid := rfl

/-- Drop the session identifier from a multi-session routed duplex query to obtain the
corresponding single-session query. -/
@[expose] def routedNetToSingle {n : ℕ} {SID In BackQ : Type} :
    RoutedNetQ n (SubSessionInput SID In) (SubSessionBackdoor SID BackQ) → RoutedNetQ n In BackQ
  | .inl (i, req) => .inl (i, req.input)
  | .inr req => .inr req.query

/-- `routedNetToSingle` on a routed party query unwraps the sub-session input. -/
@[simp, dhke_simps]
theorem routedNetToSingle_inl {n : ℕ} {SID In BackQ : Type} (i : Fin n)
    (req : SubSessionInput SID In) :
    routedNetToSingle (BackQ := BackQ) (.inl (i, req)) = .inl (i, req.input) := rfl

/-- `routedNetToSingle` on a routed backdoor query unwraps the sub-session backdoor query. -/
@[simp, dhke_simps]
theorem routedNetToSingle_inr {n : ℕ} {SID In BackQ : Type} (req : SubSessionBackdoor SID BackQ) :
    routedNetToSingle (n := n) (In := In) (.inr req) = .inr req.query := rfl

/-- Issue a list of `KeBackdoor` queries for session `sid` on `fkeGroupMulti`, discarding
replies. -/
@[expose] def dhMultiCallBackdoors (F : DecodablePrimeOrderGroupFamily) {SID : Type} (sid : SID)
    (qs : List KeBackdoor) :
    ProbOracleComp (netSpec (KeMultiGroupNetQ SID) (KeGroupNetR F)) Unit :=
  qs.foldlM (fun _ q =>
    (fun _ => ()) <$> queryNet (NetR := KeGroupNetR F) (.inr (.inr ⟨sid, q⟩))) ()

/-- Joint multi-session simulator for `dhMultiReal` against `fkeGroupMulti`: maintains one lazy
association list `List (SID × DhSimState)` of simulated per-session states, and simulates each
session `sid` independently against `fkeGroupMulti`'s per-session backdoor. -/
@[expose] noncomputable def dhMultiSim (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    [DecidableEq SID] :
    Adversary 2 (DhMultiRealQ SID) (DhMultiRealR F) (KeMultiGroupNetQ SID) (KeGroupNetR F) :=
  fun κ C =>
    { State := List (SID × DhSimState)
      init := pure []
      handle
        | .inl _ => fun s => pure (.inl none, s)
        | .inr (.inl ()) => fun s => do
            match ← queryNet (.inr (.inl ())) with
            | .inl _ => pure (.inr (.inl none), s)
            | .inr st => pure (.inr (.inl (some st.desc)), s)
        | .inr (.inr a) => fun s => do
            let sid := routedNetSID a
            let sess := (assocGet s sid).getD { auth := { secParam := κ } }
            match ← queryNet (.inr (.inr ⟨sid, .status⟩)) with
            | .inl _ => pure (.inr (.inr (.inl none)), s)
            | .inr st =>
              if C ≠ ∅ ∨ st.req0 ∨ st.req1 then do
                let e ← ProbOracleComp.sample (dhResolveExps F κ st.desc sess.exps)
                let auth₁ := dhSyncAuth F C st e { sess.auth with secParam := κ }
                let step := DuplexState.routed (fun _ _ => true) C (routedNetToSingle a) auth₁
                dhMultiCallBackdoors F sid (dhFlushBackdoor F C st.desc e step.2)
                pure (.inr (.inr step.1), assocSet s sid { exps := some e, auth := step.2 })
              else
                let step := DuplexState.routed (fun _ _ => true) C (routedNetToSingle a)
                  { sess.auth with secParam := κ }
                pure (.inr (.inr step.1), assocSet s sid { sess with auth := step.2 }) }

end Cslib.Crypto.Protocols.UC
