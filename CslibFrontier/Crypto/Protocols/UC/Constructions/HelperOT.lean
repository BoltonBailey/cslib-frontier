/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
public import Mathlib.Algebra.Group.Defs
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Three-Party Helper-Assisted UC 1-out-of-2 Oblivious Transfer

This module formalizes a three-party helper-assisted 1-out-of-2 oblivious transfer protocol
`helperOTProtocol M` over an arbitrary finite additive commutative group `M` and proves that it
UC-realizes the three-party ideal oblivious transfer functionality `HelperOT.fot M` with **exact
zero distinguishing advantage** against arbitrary malicious static corruptions of any subset
`C : Finset (Fin 3)` not containing the helper party (`(2 : Fin 3) ∉ C`, that is `∅`, `{0}`, `{1}`
and `{0, 1}`), in the call-bounded, pull-based UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean` and
`CslibFrontier/Crypto/Protocols/UC/DummyAdversary.lean`. It also proves the matching negative
boundary theorem `helperOT_not_realizes_corruptHelper`: if the helper `2` is corrupted (`C = {2}`),
no simulator achieves distinguishing advantage `< 1 / 2`.

## Protocol construction

Parties are indexed by `Fin 3`: sender `0`, receiver `1`, and helper `2` (taking no input and
producing no output).

1. **Helper preprocessing (`2 ∉ C`):** Helper `2` draws independent uniform setup masks
   `r₀, r₁ : M` (`helperPair : OTMessages M`) and a uniform bit `τ : Bool` (`helperTau`).
   Over private authenticated channels `2 → 0` and `2 → 1` (`HelperOTNetQ.deliverH2S`,
   `HelperOTNetQ.deliverH2R`), `0` receives `(r₀, r₁)` and `1` receives `(τ, r_τ)` (where
   `r_τ = helperPair.select τ`); the network adversary learns the payload only if the recipient
   is corrupted.
2. **Receiver masked choice (`1 → 0`, authenticated public):** Once honest receiver `1` holds both
   its choice bit `σ : Bool` and its helper token `(τ, r_τ)`, `deliverR2S` releases
   `d = xor σ τ`. A corrupted receiver (`1 ∈ C`) instead injects an arbitrary bit `d*` via
   `corruptR2S d*`.
3. **Sender encrypted transfer (`0 → 1`, authenticated public):** Once honest sender `0` holds its
   message pair `(m₀, m₁) : OTMessages M`, its helper masks `(r₀, r₁)`, and `d`, `deliverS2R`
   releases `c = ⟨m₀ + r.select d, m₁ + r.select (!d)⟩`. A corrupted sender (`0 ∈ C`) injects an
   arbitrary ciphertext pair `c*` via `corruptS2R c*` once `r2sDelivered` holds.
4. **Receiver decryption:** Once `c` arrives (and no abort occurred), honest receiver `1` outputs
   `OTOutput.delivered (c.select σ - r_τ) = OTOutput.delivered (msgs.select σ)`. Explicit abort via
   `HelperOTNetQ.abort` prior to `s2rDelivered` yields `OTOutput.aborted`.

## Scope

* **Model:** Static corruptions in the call-bounded, pull-based UC execution model
  (`Execution.lean`, `DummyAdversary.lean`, adapting [Canetti2020], Section 4); budgets bound oracle
  calls and private coin draws only, leaving local computation unbounded.
* **Ideal functionality:** `HelperOT.fot M` is the two-party functionality `UC.fot M` of
  `CslibFrontier/Crypto/Protocols/UC/ObliviousTransfer.lean` for sender `0` and receiver `1`,
  extended by an inert helper party `2`; it uses the message, input, output, status, backdoor and
  state types of that module and its backdoor.
* **Originality:** The protocol is the one-time derandomization of a random OT correlation dealt by
  a trusted helper. The simulator, the coupling and both theorems below are developed here and are
  not taken from a cited source.
* **Malicious-helper boundary:** When `(2 : Fin 3) ∈ C`, the helper can supply `(r₀, r₁)` and
  `(τ*, r*)` with known `τ*` (`C = {2}`) and observe `d = xor σ τ*` on the public `1 → 0` channel,
  immediately recovering `σ`; `helperOT_not_realizes_corruptHelper` proves no simulator can realize
  `HelperOT.fot M` under `C = {2}`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HelperOT.fot`: the three-party ideal 1-out-of-2 OT functionality.
* `Cslib.Crypto.Protocols.UC.HelperOT.HelperToken`, `HelperOTNetQ`, `HelperOTNetR`,
  `HelperOTState`, `helperOTProtocol`: the three-party helper-assisted OT protocol.
* `Cslib.Crypto.Protocols.UC.HelperOT.helperOTSim`: single universal constant-budget (`≤ 4` calls
  per activation) dummy-adversary simulator for all `(2 : Fin 3) ∉ C`.
* `Cslib.Crypto.Protocols.UC.HelperOT.corruptHelperEnv`: the distinguishing environment for a
  corrupted helper.

## Main results

* `Cslib.Crypto.Protocols.UC.HelperOT.fot_polyBounded`, `helperOTProtocol_polyBounded`,
  `helperOTSim_polyBounded`: constant call-budget bounds `0`, `3`, and `4`.
* `Cslib.Crypto.Protocols.UC.HelperOT.eval_exec_helperOT_dummy_eq`: exact distributional equality
  between the real execution (`helperOTProtocol M` with `dummyAdversary`) and the ideal execution
  (`fot M` with `helperOTSim M`) whenever `(2 : Fin 3) ∉ C`.
* `Cslib.Crypto.Protocols.UC.HelperOT.realizesDummy_helperOT_of_helperHonest`,
  `Cslib.Crypto.Protocols.UC.HelperOT.realizes_helperOT_of_helperHonest`: zero-error UC
  emulation (`advantage = 0`) against the dummy adversary and against every call-bounded adversary
  with linear simulator overhead `X * 5 + 4`, whenever `(2 : Fin 3) ∉ C`.
* `Cslib.Crypto.Protocols.UC.HelperOT.corruptHelperEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_not_realizes_corruptHelper`,
  `Cslib.Crypto.Protocols.UC.HelperOT.not_realizes_helperOT`: `5`-call bound for
  `corruptHelperEnv` and impossibility (`advantage ≥ 1 / 2`) when the helper is corrupted
  (`C = {2}`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: call-bounded UC execution model.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HelperOT

open Polynomial
open Cslib.Probability
open scoped NNReal ENNReal

/-! ### Three-party ideal 1-out-of-2 OT functionality (`HelperOT.fot`) -/

/-- Party step of `HelperOT.fot`: sender `0` and receiver `1` act as in `UC.fot`, and inputs of
helper `2` have no effect. -/
@[expose] def fotInput {M : Type} (i : Fin 3) (x : OTInput M) (s : OTState M) :
    Option (OTOutput M) × OTState M :=
  if i = 0 then
    match x with
    | .send msgs =>
      if s.senderMsgs.isNone then (none, { s with senderMsgs := some msgs }) else (none, s)
    | _ => (none, s)
  else if i = 1 then
    match x with
    | .choose b =>
      if s.receiverChoice.isNone then (none, { s with receiverChoice := some b }) else (none, s)
    | .query => (s.receiverOutput, s)
    | _ => (none, s)
  else (none, s)

/-- Three-party ideal 1-out-of-2 oblivious transfer functionality: `UC.fot M` for sender `0` and
receiver `1` (with its delayed delivery and explicit abort backdoor), extended by an inert helper
party `2`. -/
@[expose] def fot (M : Type) :
    IdealFunctionality 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply where
  State := OTState M
  init _ _ := pure {}
  onInput i x s := pure (fotInput i x s)
  onBackdoor := (UC.fot M).onBackdoor

/-- `fot M` makes zero oracle calls per activation. -/
theorem fot_polyBounded (M : Type) : (fot M).toProtocol.PolyBounded 0 := fun κ _ => by
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)
  · exact (UC.fot_isBounded M κ ∅).right (.inr q) s

/-! ### Three-party helper-assisted OT protocol (`helperOTProtocol`) -/

/-- Receiver's setup token `(τ, r_τ)` sent privately by helper `2`. -/
structure HelperToken (M : Type) : Type where
  /-- Random selector bit `τ`. -/
  tau : Bool
  /-- Selected mask `r_τ`. -/
  mask : M
  deriving DecidableEq, Repr

/-- Network-port queries of `helperOTProtocol`: channel deliveries and corrupt-party injections. -/
inductive HelperOTNetQ (M : Type) : Type
  /-- Deliver helper's mask pair `(r₀, r₁)` over private channel `2 → 0`. -/
  | deliverH2S
  /-- Deliver helper's token `(τ, r_τ)` over private channel `2 → 1`. -/
  | deliverH2R
  /-- Deliver receiver `1`'s masked choice bit `d = xor σ τ` over authenticated channel `1 → 0`. -/
  | deliverR2S
  /-- Deliver sender `0`'s encrypted pair `c` over authenticated channel `0 → 1`. -/
  | deliverS2R
  /-- Corrupted helper `2` injects `(r₀, r₁)` to sender `0` (effective iff `2 ∈ C`). -/
  | corruptH2S (pair : OTMessages M)
  /-- Corrupted helper `2` injects `(τ, r)` to receiver `1` (effective iff `2 ∈ C`). -/
  | corruptH2R (tok : HelperToken M)
  /-- Corrupted receiver `1` injects bit `d` to sender `0` (effective iff `1 ∈ C`). -/
  | corruptR2S (d : Bool)
  /-- Corrupted sender `0` injects ciphertext pair `c` to receiver `1` (effective iff `0 ∈ C`). -/
  | corruptS2R (cipher : OTMessages M)
  /-- Abort the transfer before `s2rDelivered`. -/
  | abort
  deriving DecidableEq, Repr

/-- Network-port replies of `helperOTProtocol`. -/
inductive HelperOTNetR (M : Type) : Type
  /-- Acknowledgement reply. -/
  | ack
  /-- Private helper-to-sender pair (revealed iff `0 ∈ C`). -/
  | helperPair (pair : Option (OTMessages M))
  /-- Private helper-to-receiver token (revealed iff `1 ∈ C`). -/
  | helperToken (tok : Option (HelperToken M))
  /-- Public authenticated bit `1 → 0`. -/
  | bitMsg (d : Option Bool)
  /-- Public authenticated ciphertext pair `0 → 1`. -/
  | pairMsg (cipher : Option (OTMessages M))
  deriving DecidableEq, Repr

/-- Internal state of `helperOTProtocol`. -/
structure HelperOTState (M : Type) : Type where
  /-- Honest helper `2`'s uniformly sampled mask pair (populated iff `2 ∉ C`). -/
  helperPair : Option (OTMessages M) := none
  /-- Honest helper `2`'s uniformly sampled selector bit (populated iff `2 ∉ C`). -/
  helperTau : Bool := false
  /-- Honest sender `0`'s write-once message pair. -/
  senderMsgs : Option (OTMessages M) := none
  /-- Honest receiver `1`'s write-once choice bit. -/
  receiverChoice : Option Bool := none
  /-- Whether `2 → 0` has been delivered. -/
  h2sDelivered : Bool := false
  /-- Whether `2 → 1` has been delivered. -/
  h2rDelivered : Bool := false
  /-- Whether `1 → 0` has been delivered. -/
  r2sDelivered : Bool := false
  /-- Whether `0 → 1` has been delivered. -/
  s2rDelivered : Bool := false
  /-- Whether the protocol has aborted prior to `s2rDelivered`. -/
  aborted : Bool := false
  /-- Setup pair injected when helper `2 ∈ C`. -/
  corruptPairH2S : Option (OTMessages M) := none
  /-- Setup token injected when helper `2 ∈ C`. -/
  corruptTokH2R : Option (HelperToken M) := none
  /-- Delivered bit on `1 → 0`. -/
  sentD : Option Bool := none
  /-- Delivered ciphertext pair on `0 → 1`. -/
  sentCipher : Option (OTMessages M) := none
  deriving DecidableEq, Repr

/-- Setup mask pair held by sender `0` once `2 → 0` is delivered. -/
@[expose] def HelperOTState.effectivePair {M : Type} (C : Finset (Fin 3)) (s : HelperOTState M) :
    Option (OTMessages M) :=
  if (2 : Fin 3) ∈ C then s.corruptPairH2S else s.helperPair

/-- Setup token `(τ, r_τ)` held by receiver `1` once `2 → 1` is delivered. -/
@[expose] def HelperOTState.effectiveToken {M : Type} (C : Finset (Fin 3)) (s : HelperOTState M) :
    Option (HelperToken M) :=
  if (2 : Fin 3) ∈ C then s.corruptTokH2R
  else s.helperPair.map fun p => ⟨s.helperTau, p.select s.helperTau⟩

/-- Honest receiver `1`'s decrypted output when queried in state `s`. -/
@[expose] def HelperOTState.receiverOut {M : Type} [AddCommGroup M] (C : Finset (Fin 3))
    (s : HelperOTState M) : Option (OTOutput M) :=
  if (1 : Fin 3) ∈ C then none
  else if s.aborted then some .aborted
  else if s.s2rDelivered then
    match s.receiverChoice, s.effectiveToken C, s.sentCipher with
    | some b, some tok, some c => some (.delivered (c.select b - tok.mask))
    | _, _, _ => none
  else none

/-- Party-port transition function of `helperOTProtocol`: honest sender `0` records its message
pair, honest receiver `1` records its choice bit and decrypts on `query`, and inputs of corrupted
parties and of helper `2` have no effect. -/
@[expose] def helperOTPartyStep {M : Type} [AddCommGroup M] (C : Finset (Fin 3)) (i : Fin 3)
    (x : OTInput M) (s : HelperOTState M) : Option (OTOutput M) × HelperOTState M :=
  if i = 0 then
    if (0 : Fin 3) ∈ C then (none, s)
    else
      match x with
      | .send msgs =>
        if s.senderMsgs.isNone then (none, { s with senderMsgs := some msgs }) else (none, s)
      | _ => (none, s)
  else if i = 1 then
    if (1 : Fin 3) ∈ C then (none, s)
    else
      match x with
      | .choose b =>
        if s.receiverChoice.isNone then (none, { s with receiverChoice := some b }) else (none, s)
      | .query => (s.receiverOut C, s)
      | _ => (none, s)
  else (none, s)

/-- Network transition function of `helperOTProtocol`. -/
@[expose] def helperOTNetStep {M : Type} [AddCommGroup M] (C : Finset (Fin 3))
    (q : HelperOTNetQ M) (s : HelperOTState M) : HelperOTNetR M × HelperOTState M :=
  match q with
  | .deliverH2S =>
    if (2 : Fin 3) ∈ C || s.h2sDelivered then (.helperPair none, s)
    else (.helperPair (if (0 : Fin 3) ∈ C then s.helperPair else none),
      { s with h2sDelivered := true })
  | .deliverH2R =>
    if (2 : Fin 3) ∈ C || s.h2rDelivered then (.helperToken none, s)
    else (.helperToken (if (1 : Fin 3) ∈ C then s.effectiveToken C else none),
      { s with h2rDelivered := true })
  | .deliverR2S =>
    if (1 : Fin 3) ∈ C || s.r2sDelivered || !s.h2rDelivered then (.bitMsg none, s)
    else
      match s.receiverChoice, s.effectiveToken C with
      | some b, some tok =>
        (.bitMsg (some (xor b tok.tau)),
          { s with r2sDelivered := true, sentD := some (xor b tok.tau) })
      | _, _ => (.bitMsg none, s)
  | .deliverS2R =>
    if (0 : Fin 3) ∈ C || s.s2rDelivered || !s.h2sDelivered || !s.r2sDelivered || s.aborted then
      (.pairMsg none, s)
    else
      match s.senderMsgs, s.effectivePair C, s.sentD with
      | some msgs, some r, some d =>
        (.pairMsg (some ⟨msgs.m₀ + r.select d, msgs.m₁ + r.select (!d)⟩),
          { s with
            s2rDelivered := true
            sentCipher := some ⟨msgs.m₀ + r.select d, msgs.m₁ + r.select (!d)⟩ })
      | _, _, _ => (.pairMsg none, s)
  | .corruptH2S pair =>
    if (2 : Fin 3) ∈ C && !s.h2sDelivered then
      (.ack, { s with h2sDelivered := true, corruptPairH2S := some pair })
    else (.ack, s)
  | .corruptH2R tok =>
    if (2 : Fin 3) ∈ C && !s.h2rDelivered then
      (.ack, { s with h2rDelivered := true, corruptTokH2R := some tok })
    else (.ack, s)
  | .corruptR2S d =>
    if (1 : Fin 3) ∈ C && !s.r2sDelivered then
      (.ack, { s with r2sDelivered := true, sentD := some d })
    else (.ack, s)
  | .corruptS2R cipher =>
    if (0 : Fin 3) ∈ C && !s.s2rDelivered && s.r2sDelivered && !s.aborted then
      (.ack, { s with s2rDelivered := true, sentCipher := some cipher })
    else (.ack, s)
  | .abort =>
    if !s.s2rDelivered then (.ack, { s with aborted := true })
    else (.ack, s)

/-- Three-party helper-assisted 1-out-of-2 oblivious transfer protocol over `(M, +)`.
When helper `2 ∉ C`, helper `2` draws uniform `(r₀, r₁) : M × M` and `τ : Bool` at setup and
delivers `(r₀, r₁)` to `0` and `(τ, r_τ)` to `1` over private channels; receiver `1` announces
`d = xor σ τ` and sender `0` responds with `(m₀ + r_d, m₁ + r_{!d})` over public authenticated
channels. -/
@[expose] noncomputable def helperOTProtocol (M : Type) [AddCommGroup M] [Fintype M] :
    Protocol 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) :=
  fun _ C => {
    State := HelperOTState M
    init :=
      if (2 : Fin 3) ∈ C then pure {}
      else do
        let r0 ← ProbComp.uniform M
        let r1 ← ProbComp.uniform M
        let tau ← ProbComp.uniform Bool
        return { helperPair := some ⟨r0, r1⟩, helperTau := tau }
    handle
      | .inl (i, x) => fun s => pure (helperOTPartyStep C i x s)
      | .inr q => fun s => pure (helperOTNetStep C q s) }

/-- `helperOTProtocol M` makes at most 3 calls in `init` and 0 calls per `handle` activation. -/
theorem helperOTProtocol_polyBounded (M : Type) [AddCommGroup M] [Fintype M] :
    (helperOTProtocol M).PolyBounded 3 := fun _ C => by
  rw [Polynomial.eval_ofNat]
  refine ⟨?_, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact OracleComp.IsCostBounded.pure _ 3⟩
  dsimp only [helperOTProtocol]
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ 3
  · exact (ProbComp.isQueryBounded_uniform M).bind fun _ =>
      (ProbComp.isQueryBounded_uniform M).bind fun _ =>
        (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0

/-! ### Universal dummy-adversary simulator `helperOTSim` (`2 ∉ C`) -/

/-- State of the dummy-adversary simulator `helperOTSim` when helper `2` is honest (`2 ∉ C`). -/
private structure HelperOTSimState (M : Type) : Type where
  /-- Simulated helper pair `(r₀, r₁)`. -/
  pair : OTMessages M
  /-- Simulated helper bit `τ` (used when `1 ∈ C`). -/
  tau : Bool := false
  /-- Whether `2 → 0` has been delivered. -/
  h2sDelivered : Bool := false
  /-- Whether `2 → 1` has been delivered. -/
  h2rDelivered : Bool := false
  /-- Whether the transfer was aborted before `0 → 1` delivery. -/
  aborted : Bool := false
  /-- Bit `d` announced or injected on `1 → 0` (`some _` iff `1 → 0` has been delivered). -/
  sentD : Option Bool := none
  /-- Ciphertext pair announced or injected on `0 → 1` (`some _` iff `0 → 1` has been delivered). -/
  sentCipher : Option (OTMessages M) := none

/-- Ciphertext built by the simulator in `C = {1}` from the extracted selected message `mSel` and
an independent random dummy ciphertext `dummy`. -/
private def helperOTSimCipher {M : Type} [Add M] (tau d : Bool) (pair : OTMessages M)
    (mSel dummy : M) : OTMessages M :=
  if xor d tau then ⟨dummy, mSel + pair.select tau⟩ else ⟨mSel + pair.select tau, dummy⟩

/-- Activation of `helperOTSim` on a single routed network query. -/
private noncomputable def helperOTSimHandle {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3))
    (q : RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
    (s : HelperOTSimState M) :
    ProbOracleComp (netSpec (RoutedNetQ 3 (OTInput M) OTBackdoor)
      (RoutedNetR (OTOutput M) OTBackdoorReply))
      (RoutedNetR (OTOutput M) (HelperOTNetR M) × HelperOTSimState M) :=
  match q with
  | .inl _ => pure (.inl none, s)
  | .inr .deliverH2S =>
    if s.h2sDelivered then pure (.inr (.helperPair none), s)
    else pure (.inr (.helperPair (if (0 : Fin 3) ∈ C then some s.pair else none)),
      { s with h2sDelivered := true })
  | .inr .deliverH2R =>
    if s.h2rDelivered then pure (.inr (.helperToken none), s)
    else pure
      (.inr (.helperToken (if (1 : Fin 3) ∈ C then some ⟨s.tau, s.pair.select s.tau⟩ else none)),
        { s with h2rDelivered := true })
  | .inr .deliverR2S =>
    if (1 : Fin 3) ∈ C || s.sentD.isSome || !s.h2rDelivered then
      pure (.inr (.bitMsg none), s)
    else do
      match ← queryNet (.inr .query) with
      | .inr (.status st) =>
        if st.receiverReady then
          let d ← ProbOracleComp.sample (ProbComp.uniform Bool)
          return (.inr (.bitMsg (some d)), { s with sentD := some d })
        else
          return (.inr (.bitMsg none), s)
      | _ => pure (.inr (.bitMsg none), s)
  | .inr .deliverS2R =>
    match s.sentD with
    | none => pure (.inr (.pairMsg none), s)
    | some d =>
      if (0 : Fin 3) ∈ C || s.sentCipher.isSome || !s.h2sDelivered || s.aborted then
        pure (.inr (.pairMsg none), s)
      else do
        match ← queryNet (.inr .query) with
        | .inr (.status st) =>
          if st.senderReady && !st.aborted then
            let _ ← queryNet (.inr .deliver)
            if (1 : Fin 3) ∈ C then
              match ← queryNet (.inl (1, .query)) with
              | .inl (some (.delivered mSel)) =>
                let dummy ← ProbOracleComp.sample (ProbComp.uniform M)
                let c := helperOTSimCipher s.tau d s.pair mSel dummy
                return (.inr (.pairMsg (some c)), { s with sentCipher := some c })
              | _ => return (.inr (.pairMsg none), s)
            else
              let c0 ← ProbOracleComp.sample (ProbComp.uniform M)
              let c1 ← ProbOracleComp.sample (ProbComp.uniform M)
              return (.inr (.pairMsg (some ⟨c0, c1⟩)), { s with sentCipher := some ⟨c0, c1⟩ })
          else
            return (.inr (.pairMsg none), s)
        | _ => pure (.inr (.pairMsg none), s)
  | .inr (.corruptH2S _) => pure (.inr .ack, s)
  | .inr (.corruptH2R _) => pure (.inr .ack, s)
  | .inr (.corruptR2S d) =>
    if (1 : Fin 3) ∈ C && s.sentD.isNone then
      if (0 : Fin 3) ∉ C then do
        let _ ← queryNet (.inl (1, .choose (xor d s.tau)))
        return (.inr .ack, { s with sentD := some d })
      else
        pure (.inr .ack, { s with sentD := some d })
    else pure (.inr .ack, s)
  | .inr (.corruptS2R cipher) =>
    match s.sentD with
    | none => pure (.inr .ack, s)
    | some d =>
      if (0 : Fin 3) ∈ C && s.sentCipher.isNone && !s.aborted then
        if (1 : Fin 3) ∉ C then do
          let _ ← queryNet (.inl (0, .send ⟨cipher.m₀ - s.pair.select d,
            cipher.m₁ - s.pair.select (!d)⟩))
          let _ ← queryNet (.inr .deliver)
          return (.inr .ack, { s with sentCipher := some cipher })
        else pure (.inr .ack, { s with sentCipher := some cipher })
      else pure (.inr .ack, s)
  | .inr .abort =>
    if s.sentCipher.isNone then do
      let _ ← queryNet (.inr .abort)
      return (.inr .ack, { s with aborted := true })
    else pure (.inr .ack, s)

/-- Initial state sampler of `helperOTSim` when helper `2 ∉ C`. -/
private noncomputable def helperOTSimInit (M : Type) [AddCommGroup M] [Fintype M] :
    ProbComp (HelperOTSimState M) := do
  let r0 ← ProbComp.uniform M
  let r1 ← ProbComp.uniform M
  let tau ← ProbComp.uniform Bool
  return { pair := ⟨r0, r1⟩, tau := tau }

/-- Universal dummy-adversary simulator for `helperOTProtocol M` realizing `HelperOT.fot M`
for every corruption set `C` with `(2 : Fin 3) ∉ C`. -/
noncomputable def helperOTSim (M : Type) [AddCommGroup M] [Fintype M] :
    Adversary 3 (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))
      (RoutedNetQ 3 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply) :=
  fun _ C => {
    State := HelperOTSimState M
    init := helperOTSimInit M
    handle q s := helperOTSimHandle C q s }

private theorem helperOTSimHandle_isQB (M : Type) [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (q : HelperOTNetQ M) (s : HelperOTSimState M) :
    (helperOTSimHandle C (.inr q) s).IsQueryBounded 4 := by
  have hsample (α : Type) [Fintype α] [Nonempty α] :
      (ProbOracleComp.sample (spec := netSpec (RoutedNetQ 3 (OTInput M) OTBackdoor)
        (RoutedNetR (OTOutput M) OTBackdoorReply)) (ProbComp.uniform α)).IsQueryBounded 1 :=
    Machine.isQueryBounded_sample (ProbComp.isQueryBounded_uniform α)
  cases q <;> dsimp only [helperOTSimHandle] <;> try split
  all_goals
    try split_ifs
    all_goals first
      | exact .pure _ 4
      | exact .liftBind _ _ 3 fun _ => .pure _ 3
      | exact .liftBind _ _ 3 fun _ => .liftBind _ _ 2 fun _ => .pure _ 2
      | (refine .liftBind _ _ 3 fun r => ?_
         rcases r with _ | (_ | _ | _) <;> try exact .pure _ 3
         dsimp only
         split_ifs
         · first
           | exact (hsample Bool).bind fun _ => .pure _ 2
           | (refine .liftBind _ _ 2 fun _ => ?_
              first
              | exact (hsample M).bind fun _ => (hsample M).bind fun _ => .pure _ 0
              | (refine .liftBind _ _ 1 fun r1 => ?_
                 rcases r1 with (⟨_ | (_ | _)⟩ | _) <;> try exact .pure _ 1
                 exact (hsample M).bind fun _ => .pure _ 0))
         · exact .pure _ 3)

/-- `helperOTSim M` makes at most 4 calls per activation across `init` and `handle`. -/
theorem helperOTSim_polyBounded (M : Type) [AddCommGroup M] [Fintype M] :
    (helperOTSim M).PolyBounded 4 := fun _ C => by
  rw [Polynomial.eval_ofNat]
  refine ⟨((ProbComp.isQueryBounded_uniform M).bind fun _ =>
    (ProbComp.isQueryBounded_uniform M).bind fun _ =>
      (ProbComp.isQueryBounded_uniform Bool).bind fun _ => .pure _ 1), fun q s => ?_⟩
  rcases q with _ | q
  · exact .pure _ 4
  · exact helperOTSimHandle_isQB M C q s

/-! ### Single-step semantics of the real and ideal executions -/

section Steps

variable {M : Type}

/-- Deterministic backdoor step of `UC.fot`, the backdoor of `HelperOT.fot`. -/
private def fotBack (q : OTBackdoor) (s : OTState M) : OTBackdoorReply × OTState M :=
  match q with
  | .query => (.status s.status, s)
  | .deliver =>
    if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
      (.ack, { s with delivered := true })
    else (.ack, s)
  | .abort => if !s.delivered then (.ack, { s with aborted := true }) else (.ack, s)

variable [AddCommGroup M] [Fintype M]

private abbrev HOTQuery (M : Type) :=
  (Fin 3 × OTInput M) ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)

private abbrev HOTSpec (M : Type) :=
  execSpec 3 (OTInput M) (OTOutput M)
    (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
    (RoutedNetR (OTOutput M) (HelperOTNetR M))

private abbrev HOTIdealSt (M : Type) := HelperOTSimState M × OTState M

private def realStep (C : Finset (Fin 3)) :
    (q : HOTQuery M) → HelperOTState M → HOTSpec M q × HelperOTState M
  | .inl (i, x), s => if i ∈ C then (none, s) else helperOTPartyStep C i x s
  | .inr (.inl _), s => (.inl none, s)
  | .inr (.inr q), s => (.inr (helperOTNetStep C q s).fst, (helperOTNetStep C q s).snd)

private theorem closeEval_real (C : Finset (Fin 3)) (κ : ℕ) (q : HOTQuery M)
    (s : HelperOTState M) :
    Machine.closeEval (((corruptRouter C (helperOTProtocol M κ C)).handle q).run s) =
      PMF.pure (realStep C q s) := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · by_cases hi : i ∈ C <;> simp only [corruptRouter, realStep, hi, ↓reduceIte] <;> rfl
  · by_cases hi : i ∈ C
    · rw [closeEval_corruptRouter_inr_inl_mem C (helperOTProtocol M κ C) hi x s]
      have hstep : helperOTPartyStep C i x s = (none, s) := by
        fin_cases i <;> simp_all [helperOTPartyStep]
      uc_norm [helperOTProtocol, StateT.run, hstep, realStep]
    · exact closeEval_corruptRouter_inr_inl_notMem C (helperOTProtocol M κ C) hi x s
  · rw [closeEval_corruptRouter_inr_inr C (helperOTProtocol M κ C) q s]
    uc_norm [helperOTProtocol, StateT.run, realStep]

private noncomputable def idealStep (C : Finset (Fin 3)) :
    (q : HOTQuery M) → HOTIdealSt M → PMF (HOTSpec M q × HOTIdealSt M)
  | .inl (i, x), s => PMF.pure (if i ∈ C then (none, s)
      else ((fotInput i x s.snd).fst, (s.fst, (fotInput i x s.snd).snd)))
  | .inr q, s => (ProbOracleComp.runWith (fun q t => PMF.pure (routedPure C fotInput fotBack q t))
      (helperOTSimHandle C q s.fst) s.snd).map fun x => (x.fst.fst, (x.fst.snd, x.snd))

private theorem closeEval_ideal (C : Finset (Fin 3)) (κ : ℕ) (q : HOTQuery M)
    (sS : HelperOTSimState M) (sF : OTState M) :
    Machine.closeEval
        (((execMachine (fot M).toProtocol (helperOTSim M) κ C).handle q).run
          ((sS, sF) : HOTIdealSt M)) = idealStep C q (sS, sF) := by
  rcases q with ⟨i, x⟩ | q
  · refine (closeEval_execMachine_ideal_inl (fot M) (helperOTSim M) κ C i x (sS, sF)).trans ?_
    by_cases hi : i ∈ C <;> uc_norm [idealStep, fot, StateT.run, hi, ↓reduceIte]
  · refine (closeEval_execMachine_ideal_inr (fot M) (helperOTSim M) κ C q sS sF).trans ?_
    have horacle : idealNetOracle (fot M) C =
        fun nq t => PMF.pure (routedPure C fotInput fotBack nq t) := by
      funext nq (t : OTState M)
      rcases nq with ⟨i, x⟩ | bq
      · refine (idealNetOracle_inl (fot M) C i x t).trans ?_
        rw [routedPure_inl]
        by_cases hi : i ∈ C <;> simp [fot, StateT.run, hi, ProbComp.eval_pure, PMF.pure_map]
      · refine (idealNetOracle_inr (fot M) C bq t).trans ?_
        rw [routedPure_inr]
        cases bq <;> rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;>
          simp [fot, UC.fot, fotBack, StateT.run, ProbComp.eval_pure, PMF.pure_map]
    rw [horacle]
    rfl

end Steps

/-! ### Coupling invariant and kernel between ideal and real states (`2 ∉ C`) -/

section Coupling

variable {M : Type} [AddCommGroup M]

/-- Mask pair `(r₀, r₁)` recovered from sender messages `msgs`, ciphertext pair `c`, and masked
choice bit `d`. -/
private def unmaskPair (msgs c : OTMessages M) (d : Bool) : OTMessages M :=
  ⟨c.select d - msgs.select d, c.select (!d) - msgs.select (!d)⟩

private theorem unmaskPair_select (msgs c : OTMessages M) (d t : Bool) :
    (unmaskPair msgs c d).select t = c.select (xor d t) - msgs.select (xor d t) := by
  cases d <;> cases t <;> rfl

private theorem unmaskPair_mask (msgs p : OTMessages M) (d : Bool) :
    unmaskPair msgs ⟨msgs.m₀ + p.select d, msgs.m₁ + p.select (!d)⟩ d = p := by
  rcases p with ⟨p₀, p₁⟩
  cases d <;> simp [unmaskPair, OTMessages.select]

/-- Invariant of the reachable states of the ideal execution relating the simulator's state to
`fot`'s state. -/
private structure SimInv (C : Finset (Fin 3)) (sS : HelperOTSimState M) (sF : OTState M) :
    Prop where
  aborted_eq : sS.aborted = sF.aborted
  delivered_eq :
    sF.delivered = if (0 : Fin 3) ∈ C ∧ (1 : Fin 3) ∈ C then false else sS.sentCipher.isSome
  corrupt_choice : (1 : Fin 3) ∈ C → (0 : Fin 3) ∉ C →
    sF.receiverChoice = sS.sentD.map (xor · sS.tau)
  honest_choice : (1 : Fin 3) ∉ C → sS.sentD.isSome = true → sF.receiverChoice.isSome = true
  cipher_has_d : sS.sentCipher.isSome = true → sS.sentD.isSome = true
  corrupt_msgs : (0 : Fin 3) ∈ C → (1 : Fin 3) ∉ C →
    sF.senderMsgs = sS.sentCipher.bind fun c => sS.sentD.map fun d =>
      ⟨c.m₀ - sS.pair.select d, c.m₁ - sS.pair.select (!d)⟩
  honest_msgs : (0 : Fin 3) ∉ C → ∀ c, sS.sentCipher = some c →
    ∃ d msgs, sS.sentD = some d ∧ sF.senderMsgs = some msgs ∧
      ((1 : Fin 3) ∈ C →
        c.select (xor d sS.tau) = msgs.select (xor d sS.tau) + sS.pair.select sS.tau)

private theorem SimInv.sentCipher_eq_none_of_sentD_eq_none {C : Finset (Fin 3)}
    {sS : HelperOTSimState M} {sF : OTState M} (hs : SimInv C sS sF) (hd : sS.sentD = none) :
    sS.sentCipher = none := by
  cases hc : sS.sentCipher with
  | none => rfl
  | some c => exact absurd (hs.cipher_has_d (by simp [hc])) (by simp [hd])

/-- Law of the real helper's selector bit `τ` given the ideal state. -/
private noncomputable def kernelTauPMF (C : Finset (Fin 3))
    (s : HelperOTSimState M × OTState M) : PMF Bool :=
  if (1 : Fin 3) ∈ C then PMF.pure s.fst.tau
  else match s.snd.receiverChoice, s.fst.sentD with
    | some b, some d => PMF.pure (xor b d)
    | _, _ => PMF.uniformOfFintype Bool

/-- Law of the real helper's mask pair `(r₀, r₁)` given the ideal state. -/
private noncomputable def kernelPairPMF [Fintype M] (C : Finset (Fin 3))
    (s : HelperOTSimState M × OTState M) : PMF (OTMessages M) :=
  if (0 : Fin 3) ∈ C then PMF.pure s.fst.pair
  else match s.snd.senderMsgs, s.fst.sentCipher, s.fst.sentD with
    | some msgs, some c, some d => PMF.pure (unmaskPair msgs c d)
    | _, _, _ =>
      if (1 : Fin 3) ∈ C then
        (PMF.uniformOfFintype M).map fun other =>
          if s.fst.tau then ⟨other, s.fst.pair.m₁⟩ else ⟨s.fst.pair.m₀, other⟩
      else
        (PMF.uniformOfFintype M).bind fun r0 =>
          (PMF.uniformOfFintype M).map fun r1 => ⟨r0, r1⟩

/-- The real state assigned to the ideal state `s` once the helper's selector bit `tau` and mask
pair `p` are drawn. -/
private def kernelState (C : Finset (Fin 3)) (s : HelperOTSimState M × OTState M) (tau : Bool)
    (p : OTMessages M) : HelperOTState M where
  helperPair := some p
  helperTau := tau
  senderMsgs := if (0 : Fin 3) ∈ C then none else s.snd.senderMsgs
  receiverChoice := if (1 : Fin 3) ∈ C then none else s.snd.receiverChoice
  h2sDelivered := s.fst.h2sDelivered
  h2rDelivered := s.fst.h2rDelivered
  r2sDelivered := s.fst.sentD.isSome
  s2rDelivered := s.fst.sentCipher.isSome
  aborted := s.fst.aborted
  sentD := s.fst.sentD
  sentCipher := s.fst.sentCipher

private noncomputable def helperKernel [Fintype M] (C : Finset (Fin 3)) (s : HOTIdealSt M) :
    PMF (HelperOTState M) :=
  (kernelTauPMF C s).bind fun tau => (kernelPairPMF C s).map (kernelState C s tau)

private def KernelStepOk [Fintype M] (C : Finset (Fin 3)) (q : HOTQuery M) (s : HOTIdealSt M) :
    Prop :=
  ((helperKernel C s).map (realStep C q) =
    (idealStep C q s).bind fun y => (helperKernel C y.snd).map fun s₁ => (y.fst, s₁)) ∧
  ∀ y ∈ (idealStep C q s).support, SimInv C y.snd.fst y.snd.snd

private theorem kernel_step_det [Fintype M] {C : Finset (Fin 3)} {q : HOTQuery M} (r : HOTSpec M q)
    {s : HOTIdealSt M} (s' : HOTIdealSt M) (hideal : idealStep C q s = PMF.pure (r, s'))
    (htau : kernelTauPMF C s' = kernelTauPMF C s) (hpair : kernelPairPMF C s' = kernelPairPMF C s)
    (hreal : ∀ tau ∈ (kernelTauPMF C s).support, ∀ p ∈ (kernelPairPMF C s).support,
      realStep C q (kernelState C s tau p) = (r, kernelState C s' tau p))
    (hinv : SimInv C s'.fst s'.snd) : KernelStepOk C q s := by
  rw [KernelStepOk, hideal]
  refine ⟨?_, fun y hy => (PMF.mem_support_pure_iff _ _).mp hy ▸ hinv⟩
  simp only [helperKernel, htau, hpair, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun tau ht =>
    Probability.PMF.bind_congr_on_support _ _ _ fun p hp => by rw [hreal tau ht p hp]

private theorem kernel_step_idle [Fintype M] {C : Finset (Fin 3)} {q : HOTQuery M}
    (r : HOTSpec M q) {s : HOTIdealSt M} (hs : SimInv C s.fst s.snd)
    (hideal : idealStep C q s = PMF.pure (r, s))
    (hreal : ∀ tau ∈ (kernelTauPMF C s).support, ∀ p ∈ (kernelPairPMF C s).support,
      realStep C q (kernelState C s tau p) = (r, kernelState C s tau p)) :
    KernelStepOk C q s :=
  kernel_step_det r s hideal rfl rfl hreal hs

private theorem kernel_step_netIdle [Fintype M] {C : Finset (Fin 3)} {q : HelperOTNetQ M}
    (r : HelperOTNetR M) {sS : HelperOTSimState M} {sF : OTState M} (hs : SimInv C sS sF)
    (hS : helperOTSimHandle C (.inr q) sS = pure (.inr r, sS))
    (hR : ∀ tau p, helperOTNetStep C q (kernelState C (sS, sF) tau p) =
      (r, kernelState C (sS, sF) tau p)) : KernelStepOk C (.inr (.inr q)) (sS, sF) :=
  kernel_step_idle (Sum.inr r) hs (by simp only [idealStep, hS, runWith_norm, pmf_norm])
    fun tau _ p _ => by simp only [realStep, hR tau p]

private theorem kernel_step_draw [Fintype M] {α : Type} {C : Finset (Fin 3)} {q : HOTQuery M}
    {s : HOTIdealSt M} (μ : PMF α) (r : α → HOTSpec M q) (next : α → HOTIdealSt M)
    (hideal : idealStep C q s = μ.map fun a => (r a, next a))
    (hdraw : (helperKernel C s).map (realStep C q) =
      μ.bind fun a => (helperKernel C (next a)).map fun s₁ => (r a, s₁))
    (hinv : ∀ a ∈ μ.support, SimInv C (next a).fst (next a).snd) : KernelStepOk C q s := by
  rw [KernelStepOk, hideal, PMF.bind_map]
  refine ⟨hdraw, fun y hy => ?_⟩
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact hinv a ha

/-- On the support of `kernelPairPMF` with corrupted receiver `1 ∈ C`, the sampled mask pair
agrees with the simulator's pair at `sS.tau`. -/
private theorem select_tau_of_mem_kernelPairPMF [Fintype M] {C : Finset (Fin 3)}
    (h1 : (1 : Fin 3) ∈ C) {sS : HelperOTSimState M} {sF : OTState M} (hs : SimInv C sS sF)
    {p : OTMessages M} (hp : p ∈ (kernelPairPMF C (sS, sF)).support) :
    p.select sS.tau = sS.pair.select sS.tau := by
  by_cases h0 : (0 : Fin 3) ∈ C
  · rw [show p = sS.pair by simpa [kernelPairPMF, h0] using hp]
  · cases hsc : sS.sentCipher with
    | some c =>
      obtain ⟨d, msgs, hsd, hm, hsel⟩ := hs.honest_msgs h0 c hsc
      rw [show p = unmaskPair msgs c d by simpa [kernelPairPMF, h0, hm, hsc, hsd] using hp,
        unmaskPair_select, hsel h1, add_sub_cancel_left]
    | none =>
      simp only [kernelPairPMF, h0, h1, hsc, ↓reduceIte] at hp
      cases hsF : sF.senderMsgs <;> simp only [hsF, PMF.mem_support_map_iff] at hp <;>
        obtain ⟨_, -, rfl⟩ := hp <;> cases sS.tau <;> rfl

end Coupling

/-! ### The coupling step -/

section Step

variable {M : Type} [AddCommGroup M] [Fintype M]

/-- On the support of the kernel, the real receiver's decryption is `fot`'s output to the honest
receiver `1`. -/
private theorem receiverOut_kernelState {C : Finset (Fin 3)} (h2 : (2 : Fin 3) ∉ C)
    (h1 : (1 : Fin 3) ∉ C) {sS : HelperOTSimState M} {sF : OTState M} (hs : SimInv C sS sF)
    {tau : Bool} {p : OTMessages M} (htau : tau ∈ (kernelTauPMF C (sS, sF)).support)
    (hp : p ∈ (kernelPairPMF C (sS, sF)).support) :
    (kernelState C (sS, sF) tau p).receiverOut C = sF.receiverOutput := by
  have hdel : sS.sentCipher.isSome = sF.delivered := by simpa [h1] using hs.delivered_eq.symm
  simp only [HelperOTState.receiverOut, HelperOTState.effectiveToken, OTState.receiverOutput,
    kernelState, h1, h2, ↓reduceIte, Option.map_some, hs.aborted_eq, hdel]
  cases hsc : sS.sentCipher with
  | none => simp [← hdel, hsc]
  | some c =>
    have hd : sF.delivered = true := by simpa [hsc] using hdel.symm
    obtain ⟨d, hsd⟩ := Option.isSome_iff_exists.mp (hs.cipher_has_d (by simp [hsc]))
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hs.honest_choice h1 (by simp [hsd]))
    have htau' : tau = xor b d := by simpa [kernelTauPMF, h1, hb, hsd] using htau
    by_cases h0 : (0 : Fin 3) ∈ C
    · have hp' : p = sS.pair := by simpa [kernelPairPMF, h0] using hp
      have hm := hs.corrupt_msgs h0 h1
      simp only [hd, hb, hsc, hsd, hm, htau', hp', ↓reduceIte, Option.bind_some, Option.map_some]
      cases b <;> cases d <;> simp [OTMessages.select]
    · obtain ⟨d', msgs, hsd', hm, -⟩ := hs.honest_msgs h0 c hsc
      cases hsd.symm.trans hsd'
      have hp' : p = unmaskPair msgs c d := by simpa [kernelPairPMF, h0, hm, hsc, hsd] using hp
      simp only [hd, hb, hm, htau', hp', ↓reduceIte, unmaskPair_select]
      cases b <;> cases d <;> simp [OTMessages.select, sub_sub_cancel]

/-- On the support of the kernel, party inputs to an honest party `i ∉ C` act on `kernelState` in
lockstep with `fotInput` acting on `sF`. -/
private theorem helperOTPartyStep_kernelState {C : Finset (Fin 3)} (h2 : (2 : Fin 3) ∉ C)
    {i : Fin 3} (hi : i ∉ C) (x : OTInput M) {sS : HelperOTSimState M} {sF : OTState M}
    (hs : SimInv C sS sF) {tau : Bool} {p : OTMessages M}
    (ht : tau ∈ (kernelTauPMF C (sS, sF)).support)
    (hp : p ∈ (kernelPairPMF C (sS, sF)).support) :
    helperOTPartyStep C i x (kernelState C (sS, sF) tau p) =
      ((fotInput i x sF).fst, kernelState C (sS, (fotInput i x sF).snd) tau p) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> cases x <;>
    simp only [helperOTPartyStep, fotInput, hi, ↓reduceIte, Fin.reduceEq, eq_self] <;>
    first
    | exact Prod.ext (receiverOut_kernelState h2 hi hs ht hp) rfl
    | (simp [kernelState, hi]; split_ifs <;> simp_all)

attribute [local uc_norm] idealStep realStep helperOTSimHandle helperOTNetStep kernelState
  HelperOTState.effectiveToken HelperOTState.effectivePair routedPure_inl routedPure_inr
  fotInput fotBack OTState.status ProbComp.eval_uniform
  Bool.false_eq_true Bool.not_true Bool.not_false Bool.and_self Bool.or_self Bool.or_false
  Bool.false_or Bool.false_and Option.isSome_none Option.isSome_some Option.isNone_none
  Option.isNone_some Option.map_some decide_true decide_false not_true_eq_false not_false_eq_true

private theorem helperKernel_step_party (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C)
    (i : Fin 3) (x : OTInput M) (sS : HelperOTSimState M) (sF : OTState M) (hs : SimInv C sS sF) :
    KernelStepOk C (.inl (i, x)) (sS, sF) := by
  by_cases hi : i ∈ C
  · exact kernel_step_idle none hs (by simp [idealStep, hi]) fun _ _ _ _ => by simp [realStep, hi]
  suffices kernelTauPMF C (sS, (fotInput i x sF).snd) = kernelTauPMF C (sS, sF) ∧
      kernelPairPMF C (sS, (fotInput i x sF).snd) = kernelPairPMF C (sS, sF) ∧
      SimInv C sS (fotInput i x sF).snd from
    kernel_step_det (fotInput i x sF).fst (sS, (fotInput i x sF).snd)
      (by simp [idealStep, hi]) this.1 this.2.1
      (fun _ ht _ hp => by simp [realStep, hi, helperOTPartyStep_kernelState h2 hi x hs ht hp])
      this.2.2
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> cases x <;>
    dsimp only [fotInput] <;> simp only [Fin.reduceEq, ↓reduceIte] <;>
    try exact ⟨trivial, trivial, hs⟩
  · cases hsm : sF.senderMsgs <;> simp only [uc_norm, ↓reduceIte]
    · have hsc : sS.sentCipher = none := Option.eq_none_iff_forall_not_mem.mpr fun c hc => by
        obtain ⟨_, _, _, hm, -⟩ := hs.honest_msgs hi c hc
        exact Option.some_ne_none _ (hsm ▸ hm).symm
      exact ⟨rfl, by simp [kernelPairPMF, hi, hsc], { hs with
        corrupt_msgs := fun h => absurd h hi
        honest_msgs := fun _ _ hc => by simp [hsc] at hc }⟩
    · exact ⟨trivial, trivial, hs⟩
  · cases hrc : sF.receiverChoice <;> simp only [uc_norm, ↓reduceIte]
    · have hsd : sS.sentD = none :=
        Option.not_isSome_iff_eq_none.mp fun h => by simpa [hrc] using hs.honest_choice hi h
      exact ⟨by simp [kernelTauPMF, hi, hsd], rfl,
        { hs with corrupt_choice := fun h => absurd h hi, honest_choice := fun _ _ => rfl }⟩
    · exact ⟨trivial, trivial, hs⟩

private theorem helperKernel_step_corruptR2S (C : Finset (Fin 3)) (d : Bool)
    (sS : HelperOTSimState M) (sF : OTState M) (hs : SimInv C sS sF) :
    KernelStepOk C (.inr (.inr (.corruptR2S d))) (sS, sF) := by
  by_cases hc : ((1 : Fin 3) ∈ C && sS.sentD.isNone) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hc
    obtain ⟨h1, hsd⟩ := hc
    have hsc := hs.sentCipher_eq_none_of_sentD_eq_none hsd
    let sS' : HelperOTSimState M := { sS with sentD := some d }
    let sF' : OTState M :=
      { sF with
        receiverChoice := if (0 : Fin 3) ∈ C then sF.receiverChoice else some (xor d sS.tau) }
    refine kernel_step_det (Sum.inr .ack) (sS', sF') ?_ (by simp [kernelTauPMF, h1, sS'])
      (by by_cases h0 : (0 : Fin 3) ∈ C <;> simp [kernelPairPMF, h0, hsc, sS', sF'])
      (fun _ _ _ _ => by simp [realStep, helperOTNetStep, kernelState, h1, hsd, sS', sF'])
      { hs with
        corrupt_choice := fun _ h0 => by simp [h0, sS', sF']
        honest_choice := fun h => absurd h1 h
        corrupt_msgs := fun _ h => absurd h1 h
        cipher_has_d := by simp [sS']
        honest_msgs := fun _ _ h => by simp [hsc, sS'] at h }
    by_cases h0 : (0 : Fin 3) ∈ C
    · simp only [uc_norm, runWith_norm, pmf_norm, h1, h0, hsd, ↓reduceIte, sS', sF']
    · have hrc : sF.receiverChoice = none := by simpa [hsd] using hs.corrupt_choice h1 h0
      simp only [uc_norm, runWith_norm, pmf_norm, h1, h0, hsd, hrc, Fin.reduceEq, ↓reduceIte,
        sS', sF']
  · exact kernel_step_netIdle .ack hs (by simp [helperOTSimHandle, hc])
      fun _ _ => by simp [helperOTNetStep, kernelState, Option.not_isSome, hc]

private theorem helperKernel_step_corruptS2R (C : Finset (Fin 3)) (c : OTMessages M)
    (sS : HelperOTSimState M) (sF : OTState M) (hs : SimInv C sS sF) :
    KernelStepOk C (.inr (.inr (.corruptS2R c))) (sS, sF) := by
  by_cases hc :
      ((0 : Fin 3) ∈ C && sS.sentCipher.isNone && sS.sentD.isSome && !sS.aborted) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
      Option.isSome_iff_exists, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨h0, hsc⟩, d, hsd⟩, hab⟩ := hc
    let sS' : HelperOTSimState M := { sS with sentCipher := some c }
    let sF' : OTState M :=
      { sF with
        senderMsgs := if (1 : Fin 3) ∈ C then sF.senderMsgs
          else some ⟨c.m₀ - sS.pair.select d, c.m₁ - sS.pair.select (!d)⟩
        delivered := if (1 : Fin 3) ∈ C then sF.delivered else true }
    refine kernel_step_det (Sum.inr .ack) (sS', sF') ?_ rfl (by simp [kernelPairPMF, h0, sS'])
      (fun _ _ _ _ => by simp [realStep, helperOTNetStep, kernelState, h0, hsd, hsc, hab, sS', sF'])
      { hs with
        delivered_eq := by
          by_cases h1 : (1 : Fin 3) ∈ C <;> simp [hs.delivered_eq, h0, h1, sS', sF']
        cipher_has_d := by simp [hsd, sS']
        honest_msgs := fun h => absurd h0 h
        corrupt_msgs := fun _ h1 => by simp [h1, hsd, sS', sF'] }
    by_cases h1 : (1 : Fin 3) ∈ C
    · simp only [uc_norm, runWith_norm, pmf_norm, h0, h1, hsd, hsc, hab, ↓reduceIte, sS', sF']
    · have hsm : sF.senderMsgs = none := by simpa [hsc] using hs.corrupt_msgs h0 h1
      simp only [uc_norm, runWith_norm, pmf_norm, h0, h1, hsd, hsc, hab, hsm,
        hs.honest_choice h1 (by simp [hsd]), hs.aborted_eq ▸ hab, ↓reduceIte, sS', sF']
  · exact kernel_step_netIdle .ack hs (by
      cases hsd : sS.sentD <;> simp_all [helperOTSimHandle])
      fun _ _ => by simp [helperOTNetStep, kernelState, Option.not_isSome, hc]

private theorem helperKernel_step_deliverR2S (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C)
    (sS : HelperOTSimState M) (sF : OTState M) (hs : SimInv C sS sF) :
    KernelStepOk C (.inr (.inr .deliverR2S)) (sS, sF) := by
  by_cases hblk : ((1 : Fin 3) ∈ C || sS.sentD.isSome || !sS.h2rDelivered) = true
  · exact kernel_step_netIdle (.bitMsg none) hs (by simp [helperOTSimHandle, hblk])
      fun _ _ => by simp only [helperOTNetStep, kernelState, hblk, ↓reduceIte]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_true,
    Bool.not_eq_false, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hblk
  obtain ⟨⟨h1, hsd⟩, hh2r⟩ := hblk
  have hsc := hs.sentCipher_eq_none_of_sentD_eq_none hsd
  cases hrc : sF.receiverChoice with
  | none =>
    exact kernel_step_idle (Sum.inr (.bitMsg none)) hs
      (by simp only [uc_norm, runWith_norm, pmf_norm, h1, hsd, hh2r, hrc, ↓reduceIte])
      fun _ _ _ _ => by simp [realStep, helperOTNetStep, kernelState, h1, hsd, hh2r, hrc]
  | some b =>
    have hxb (t : Bool) : xor b (xor b t) = t := by cases b <;> cases t <;> rfl
    have hpair (d : Bool) :
        kernelPairPMF C ({ sS with sentD := some d }, sF) = kernelPairPMF C (sS, sF) := by
      by_cases h0 : (0 : Fin 3) ∈ C <;> simp [kernelPairPMF, h0, hsc]
    refine kernel_step_draw (PMF.uniformOfFintype Bool)
      (fun d => .inr (.bitMsg (some d))) (fun d => ({ sS with sentD := some d }, sF))
      (by simp only [uc_norm, runWith_norm, pmf_norm, h1, hsd, hh2r, hrc, ↓reduceIte,
        ← PMF.bind_pure_comp, Function.comp_def])
      ?_ fun d _ =>
      { hs with
        corrupt_choice := fun h => absurd h h1
        honest_choice := fun _ _ => by simp [hrc]
        cipher_has_d := by simp [hsc]
        honest_msgs := fun _ _ h => by simp [hsc] at h
        corrupt_msgs := fun h0 _ => by simpa [hsc] using hs.corrupt_msgs h0 h1 }
    simp only [helperKernel, hpair]
    simp only [kernelTauPMF, uc_norm, pmf_norm, h1, h2, hsd, hh2r, hrc,
      ↓reduceIte, ← PMF.bind_pure_comp, Function.comp_def]
    relabel_uniform ← (⟨(xor b ·), (xor b ·), hxb, hxb⟩ : Bool ≃ Bool) with tau
    simp only [Equiv.coe_fn_mk, hxb]

private theorem helperKernel_step_deliverS2R_ideal {C : Finset (Fin 3)}
    {sS : HelperOTSimState M} {sF : OTState M} (hs : SimInv C sS sF) {d : Bool}
    {msgs : OTMessages M} (h0 : (0 : Fin 3) ∉ C) (hsc : sS.sentCipher = none)
    (hh2s : sS.h2sDelivered = true) (hsd : sS.sentD = some d) (hab : sS.aborted = false)
    (hsm : sF.senderMsgs = some msgs) :
    idealStep C (.inr (.inr .deliverS2R)) (sS, sF) =
      ((kernelPairPMF C (sS, sF)).map fun p => ⟨msgs.m₀ + p.select d, msgs.m₁ + p.select (!d)⟩).map
        fun c => (.inr (.pairMsg (some c)), ({ sS with sentCipher := some c },
          { sF with delivered := true })) := by
  have habF : sF.aborted = false := hs.aborted_eq ▸ hab
  have hrc : sF.receiverChoice.isSome = true := by
    by_cases h1 : (1 : Fin 3) ∈ C
    · simp [hs.corrupt_choice h1 h0, hsd]
    · exact hs.honest_choice h1 (by simp [hsd])
  simp only [uc_norm, runWith_norm, pmf_norm, kernelPairPMF, hsd, h0, hsc, hh2s, hab, habF,
    hsm, hrc, ↓reduceIte, ← PMF.bind_pure_comp, Function.comp_def]
  by_cases h1 : (1 : Fin 3) ∈ C
  · simp only [h1, hs.corrupt_choice h1 h0, hsd, Fin.reduceEq, ↓reduceIte, uc_norm, runWith_norm,
      pmf_norm, OTState.receiverOutput]
    relabel_uniform ← (msgs.select (!(xor d sS.tau)) + ·) with c
    cases sS.tau <;> cases d <;> rfl
  · simp only [h1, ↓reduceIte, uc_norm, runWith_norm, pmf_norm]
    cases d <;> simp only [OTMessages.select, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true]
    · relabel_uniform ← (msgs.m₀ + ·) with c0
      relabel_uniform ← (msgs.m₁ + ·)
    · rw [PMF.bind_comm]
      relabel_uniform ← (msgs.m₁ + ·) with c1
      relabel_uniform ← (msgs.m₀ + ·)

private theorem helperKernel_step_deliverS2R (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C)
    (sS : HelperOTSimState M) (sF : OTState M) (hs : SimInv C sS sF) :
    KernelStepOk C (.inr (.inr .deliverS2R)) (sS, sF) := by
  by_cases hblk : ((0 : Fin 3) ∈ C || sS.sentCipher.isSome || !sS.h2sDelivered ||
      !sS.sentD.isSome || sS.aborted) = true
  · exact kernel_step_netIdle (.pairMsg none) hs
      (by cases hsd : sS.sentD <;> simp_all [helperOTSimHandle])
      fun _ _ => by simp only [helperOTNetStep, kernelState, hblk, ↓reduceIte]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_true,
    Bool.not_eq_false, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
    ← ne_eq, Option.ne_none_iff_exists'] at hblk
  obtain ⟨⟨⟨⟨h0, hsc⟩, hh2s⟩, d, hsd⟩, hab⟩ := hblk
  cases hsm : sF.senderMsgs with
  | none =>
    have habF : sF.aborted = false := hs.aborted_eq ▸ hab
    exact kernel_step_idle (Sum.inr (.pairMsg none)) hs
      (by simp only [uc_norm, runWith_norm, pmf_norm, hsd, h0, hsc, hh2s, hab, habF, hsm,
        ↓reduceIte])
      fun _ _ _ _ => by simp [realStep, helperOTNetStep, HelperOTState.effectivePair,
        kernelState, h0, h2, hsd, hsc, hh2s, hab, hsm]
  | some msgs =>
    let enc (p : OTMessages M) : OTMessages M := ⟨msgs.m₀ + p.select d, msgs.m₁ + p.select (!d)⟩
    let sS' (c : OTMessages M) : HelperOTSimState M := { sS with sentCipher := some c }
    let sF' : OTState M := { sF with delivered := true }
    refine kernel_step_draw ((kernelPairPMF C (sS, sF)).map enc)
      (fun c => .inr (.pairMsg (some c))) (fun c => (sS' c, sF'))
      (helperKernel_step_deliverS2R_ideal hs h0 hsc hh2s hsd hab hsm) ?_ fun c hc => ?_
    · have hkp (p : OTMessages M) : kernelPairPMF C (sS' (enc p), sF') = PMF.pure p := by
        simp [kernelPairPMF, h0, hsm, hsd, unmaskPair_mask, enc, sS', sF']
      simp only [helperKernel, show ∀ c, kernelTauPMF C (sS' c, sF') = kernelTauPMF C (sS, sF)
        from fun _ => rfl, hkp, pmf_norm]
      simp only [uc_norm, pmf_norm, h0, h2, hsd, hsc, hh2s, hab, hsm, ↓reduceIte,
        ← PMF.bind_pure_comp, Function.comp_def, enc, sS', sF']
      pmf_swap
    · obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
      exact { hs with
        delivered_eq := by simp [h0, sS', sF']
        cipher_has_d := by simp [hsd, sS']
        corrupt_msgs := fun h => absurd h h0
        honest_msgs := fun _ _ hc' => ⟨d, msgs, hsd, hsm, fun h1 => by
          cases hc'
          rw [← select_tau_of_mem_kernelPairPMF h1 hs hp]
          cases d <;> cases sS.tau <;> rfl⟩ }

private theorem helperKernel_step (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C) (q : HOTQuery M)
    (sS : HelperOTSimState M) (sF : OTState M) (hs : SimInv C sS sF) :
    KernelStepOk C q (sS, sF) := by
  rcases q with ⟨i, x⟩ | ⟨_, _⟩ | q
  · exact helperKernel_step_party C h2 i x sS sF hs
  · exact kernel_step_idle (Sum.inl none) hs
      (by simp only [uc_norm, runWith_norm, pmf_norm]) fun _ _ _ _ => rfl
  · cases q with
    | corruptH2S _ | corruptH2R _ =>
      exact kernel_step_netIdle .ack hs rfl fun _ _ => by simp [helperOTNetStep, h2]
    | deliverH2S =>
      cases hh : sS.h2sDelivered
      · refine kernel_step_det
          (Sum.inr (.helperPair (if (0 : Fin 3) ∈ C then some sS.pair else none)))
          ({ sS with h2sDelivered := true }, sF)
          (by simp only [uc_norm, runWith_norm, pmf_norm, hh, ↓reduceIte]) rfl rfl
          (fun _ _ p hp => by
            by_cases h0 : (0 : Fin 3) ∈ C <;> simp only [uc_norm, h0, h2, hh, ↓reduceIte]
            rw [show p = sS.pair by simpa [kernelPairPMF, h0] using hp]) { hs with }
      · exact kernel_step_netIdle (.helperPair none) hs (by simp [helperOTSimHandle, hh])
          fun _ _ => by simp [helperOTNetStep, kernelState, hh]
    | deliverH2R =>
      cases hh : sS.h2rDelivered
      · refine kernel_step_det
          (Sum.inr (.helperToken
            (if (1 : Fin 3) ∈ C then some ⟨sS.tau, sS.pair.select sS.tau⟩ else none)))
          ({ sS with h2rDelivered := true }, sF)
          (by simp only [uc_norm, runWith_norm, pmf_norm, hh, ↓reduceIte]) rfl rfl
          (fun tau ht p hp => by
            by_cases h1 : (1 : Fin 3) ∈ C <;> simp only [uc_norm, h1, h2, hh, ↓reduceIte]
            rw [show tau = sS.tau by simpa [kernelTauPMF, h1] using ht,
              select_tau_of_mem_kernelPairPMF h1 hs hp]) { hs with }
      · exact kernel_step_netIdle (.helperToken none) hs (by simp [helperOTSimHandle, hh])
          fun _ _ => by simp [helperOTNetStep, kernelState, hh]
    | abort =>
      cases hsc : sS.sentCipher
      · have hdel : sF.delivered = false := by
          rw [hs.delivered_eq]
          split_ifs <;> simp [hsc]
        exact kernel_step_det (Sum.inr .ack)
          ({ sS with aborted := true }, { sF with aborted := true })
          (by simp only [uc_norm, runWith_norm, pmf_norm, hsc, hdel, ↓reduceIte])
          rfl (by by_cases h0 : (0 : Fin 3) ∈ C <;> simp [kernelPairPMF, h0, hsc])
          (fun _ _ _ _ => by simp [realStep, helperOTNetStep, kernelState, hsc])
          { hs with aborted_eq := rfl }
      · exact kernel_step_netIdle .ack hs (by simp [helperOTSimHandle, hsc])
          fun _ _ => by simp [helperOTNetStep, kernelState, hsc]
    | corruptR2S d => exact helperKernel_step_corruptR2S C d sS sF hs
    | corruptS2R c => exact helperKernel_step_corruptS2R C c sS sF hs
    | deliverR2S => exact helperKernel_step_deliverR2S C h2 sS sF hs
    | deliverS2R => exact helperKernel_step_deliverS2R C h2 sS sF hs

end Step

/-! ### Positive realization theorems (`(2 : Fin 3) ∉ C`) -/

private theorem eval_init_ideal {M AdvQ AdvR : Type}
    (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
    (C : Finset (Fin 3)) (κ : ℕ) :
    ProbComp.eval (execMachine (fot M).toProtocol S κ C).init =
      (ProbComp.eval (S κ C).init).map fun a => (a, ({ } : OTState M)) := by
  dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, fot]
  simp only [pmf_norm, ← PMF.bind_pure_comp]

section Positive

variable {M : Type} [AddCommGroup M] [Fintype M]

/-- Initial states of the ideal execution satisfy `SimInv`: no channel has been delivered. -/
private theorem simInv_init (C : Finset (Fin 3)) (sS : HelperOTSimState M)
    (hsS : sS ∈ (ProbComp.eval (helperOTSimInit M)).support) : SimInv C sS { } := by
  supp_cases hsS [helperOTSimInit]
  exact { aborted_eq := rfl, delivered_eq := by split_ifs <;> rfl
          corrupt_choice := fun _ _ => rfl, honest_choice := nofun, cipher_has_d := nofun
          corrupt_msgs := fun _ _ => rfl, honest_msgs := fun _ _ => nofun }

/-- The kernel carries the initial law of the simulator to that of the real execution. -/
private theorem helperKernel_init_eq (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C) (κ : ℕ) :
    ProbComp.eval (corruptRouter C (helperOTProtocol M κ C)).init =
      (ProbComp.eval (helperOTSimInit M)).bind fun sS => helperKernel C (sS, { }) := by
  dsimp only [corruptRouter, helperOTProtocol, helperOTSimInit]
  by_cases h0 : (0 : Fin 3) ∈ C <;> by_cases h1 : (1 : Fin 3) ∈ C <;>
    simp only [h0, h1, h2, ↓reduceIte, ProbComp.eval_uniform, helperKernel, kernelTauPMF,
      kernelPairPMF, kernelState, Option.isSome_none, pmf_norm, PMF.bind_const,
      ← PMF.bind_pure_comp, Function.comp_def]
  · pmf_hoist (PMF.uniformOfFintype Bool)
    refine congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun tau => ?_)
    cases tau <;> simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
    pmf_swap
  · pmf_swap

end Positive

/-- Exact distributional equality between the real execution (`helperOTProtocol M` against the dummy
adversary) and the ideal execution (`HelperOT.fot M` against `helperOTSim M`) for any static
corruption set `C` not containing helper `2` and any environment `Z`. -/
theorem eval_exec_helperOT_dummy_eq (M : Type) [AddCommGroup M] [Fintype M]
    (C : Finset (Fin 3)) (h2 : (2 : Fin 3) ∉ C)
    (Z : Environment 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)))
    (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol M) (dummyAdversary 3 _ _) C Z κ z).eval =
      (exec (fot M).toProtocol (helperOTSim M) C Z κ z).eval := by
  rw [exec_dummyAdversary, exec]
  refine Machine.eval_run_eq_of_kernel (corruptRouter C (helperOTProtocol M κ C))
    (execMachine (fot M).toProtocol (helperOTSim M) κ C)
    (fun s : HelperOTSimState M × OTState M => SimInv C s.fst s.snd) (helperKernel C)
    (fun q s hs => ?_) (fun q s hs y hy => ?_) ?_ ?_ (Z κ z)
  · exact (congrArg (PMF.bind (helperKernel C s))
        (funext fun s₁ => closeEval_real C κ q s₁)).trans
      ((PMF.bind_pure_comp (realStep C q) (helperKernel C (s.fst, s.snd))).trans
        ((closeEval_ideal C κ q s.fst s.snd).symm ▸ (helperKernel_step C h2 q s.fst s.snd hs).left))
  · exact (helperKernel_step C h2 q s.fst s.snd hs).right y
      (closeEval_ideal C κ q s.fst s.snd ▸ hy)
  · rw [helperKernel_init_eq C h2 κ, eval_init_ideal (helperOTSim M)]
    dsimp only [helperOTSim]
    exact (PMF.bind_map (helperOTSimInit M).eval (fun a => (a, ({} : OTState M)))
      (helperKernel C)).symm
  · rw [eval_init_ideal (helperOTSim M)]
    intro s hs
    obtain ⟨sS, hsS, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    exact simInv_init C sS hsS

/-- **Dummy-adversary UC realization under honest helper (`(2 : Fin 3) ∉ C`):**
`helperOTSim M` has constant call budget `4` and achieves distinguishing advantage `0` against
every environment and every corruption set `C ⊆ {0, 1}`. -/
theorem realizesDummy_helperOT_of_helperHonest (M : Type) [AddCommGroup M] [Fintype M] :
    (helperOTSim M).PolyBounded 4 ∧
      ∀ (C : Finset (Fin 3)), (2 : Fin 3) ∉ C →
        ∀ (Z : Environment 3 (OTInput M) (OTOutput M)
          (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
          (RoutedNetR (OTOutput M) (HelperOTNetR M))),
          ∀ (κ : ℕ) (z : List Bool),
            advantage (helperOTProtocol M) (fot M).toProtocol (dummyAdversary 3 _ _)
              (helperOTSim M) C Z κ z = 0 := by
  refine ⟨helperOTSim_polyBounded M, fun C h2 Z κ z => ?_⟩
  rw [advantage, eval_exec_helperOT_dummy_eq M C h2 Z κ z]
  exact Game.advantage_self _

/-- **Universal UC realization against arbitrary call-bounded adversaries (`(2 : Fin 3) ∉ C`):**
for every call-bounded adversary `A` with budget `pA`, the black-box simulator
`compSim (helperOTSim M) A` satisfies `SimPolyBound (Polynomial.X * 5 + 4) pA pS` and achieves
exact zero distinguishing advantage (`advantage = 0`) against every static corruption set `C` with
`(2 : Fin 3) ∉ C` (`∅`, `{0}`, `{1}`, `{0, 1}`) and every environment `Z`. -/
theorem realizes_helperOT_of_helperHonest (M : Type) [AddCommGroup M] [Fintype M]
    (AdvQ AdvR : Type)
    (A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) AdvQ AdvR)
    (pA : Polynomial ℕ) (hA : A.PolyBounded pA) :
    ∃ (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply AdvQ AdvR)
      (pS : Polynomial ℕ), S.PolyBounded pS ∧ SimPolyBound (Polynomial.X * 5 + 4) pA pS ∧
      ∀ (C : Finset (Fin 3)), (2 : Fin 3) ∉ C →
        ∀ (Z : Environment 3 (OTInput M) (OTOutput M) AdvQ AdvR) (κ : ℕ) (z : List Bool),
          advantage (helperOTProtocol M) (fot M).toProtocol A S C Z κ z = 0 := by
  have h5 : (4 : Polynomial ℕ) + 1 = 5 := by exact_mod_cast (rfl : 4 + 1 = 5)
  refine ⟨compSim (helperOTSim M) A, pA * 5 + 4, ?_, ?_, fun C h2 Z κ z => ?_⟩
  · simpa [h5] using compSim_polyBounded (helperOTSim_polyBounded M) hA
  · simpa [compSimPoly, h5] using simPolyBound_compSim (4 : Polynomial ℕ) pA
  · rw [advantage_compSim, advantage,
      eval_exec_helperOT_dummy_eq M C h2 (absorbAdversary C A Z) κ z]
    exact Game.advantage_self _

/-! ### Corrupted-helper boundary impossibility (`C = {2}`) -/

/-- Network part of `corruptHelperEnv`: the corrupted helper `2` injects the masks `(0, 0)` and
the token `τ* = false`, and `deliverR2S` exposes `d = xor σ τ* = σ` on the public `1 → 0`
channel. -/
@[expose] noncomputable def corruptHelperTail (M : Type) [AddCommGroup M] :
    ProbOracleComp (netSpec (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))) Bool := do
  let _ ← queryNet (.inr (.corruptH2S ⟨0, 0⟩))
  let _ ← queryNet (.inr (.corruptH2R ⟨false, 0⟩))
  match ← queryNet (.inr .deliverR2S) with
  | .inr (.bitMsg (some d)) => return d
  | _ => return false

/-- Distinguishing environment for corrupted helper `C = {2}`: sender `0` sends `(0, 0)`,
receiver `1` chooses `b : Bool`, and the corrupted helper then runs `corruptHelperTail`. -/
@[expose] noncomputable def corruptHelperEnv (M : Type) [AddCommGroup M] (b : Bool) :
    Environment 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)) := fun _ _ => do
  let _ ← queryParty 0 (.send ⟨0, 0⟩)
  let _ ← queryParty 1 (.choose b)
  liftNet (corruptHelperTail M)

/-- Distinguishing environment `corruptHelperEnv M b` makes at most `5` calls in total. -/
theorem corruptHelperEnv_isQueryBounded (M : Type) [AddCommGroup M] (b : Bool)
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptHelperEnv M b κ z) 5 := by
  dsimp only [corruptHelperEnv, corruptHelperTail, queryParty, queryNet, liftNet,
    ProbOracleComp.query]
  exact .liftBind _ _ 4 fun _ => .liftBind _ _ 3 fun _ =>
    Machine.isQueryBounded_liftRightProgram _ (.liftBind _ _ 2 fun _ =>
      .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun r => by
        rcases r with _ | (_ | _ | _ | ⟨_ | _⟩ | _) <;> exact .pure _ 0)

private theorem corruptHelperEnv_polyBounded (M : Type) [AddCommGroup M] (b : Bool) :
    (corruptHelperEnv M b).PolyBounded 5 := fun κ z => by
  rw [Polynomial.eval_ofNat]
  exact corruptHelperEnv_isQueryBounded M b κ z

private theorem eval_exec_real_corruptHelperEnv (M : Type) [AddCommGroup M] [Fintype M]
    (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol M) (dummyAdversary 3 _ _) {2}
      (corruptHelperEnv M b) κ z).eval = PMF.pure b := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  uc_norm [corruptHelperEnv, corruptHelperTail, queryParty, queryNet, liftNet, corruptRouter,
    routeNet, helperOTProtocol, Finset.mem_singleton, Fin.reduceEq, ↓reduceIte]
  uc_norm [helperOTPartyStep, helperOTNetStep, HelperOTState.effectiveToken, StateT.run,
    Finset.mem_singleton, Fin.reduceEq, Option.isNone_none, decide_true, decide_false, ↓reduceIte,
    Bool.true_and, Bool.false_or, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    Bool.xor_false]

/-- The routed network port of `fot` seen by a corrupted helper (`C = {2}`) once receiver `1` has
chosen: it never depends on the choice bit. -/
private def fotHelperView (M : Type) :
    Machine OracleSpec.empty
      (netSpec (RoutedNetQ 3 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply))
    where
  State := OTSenderViewState M
  init := pure ⟨none, false, false⟩
  handle q st :=
    pure <| match q with
      | .inl _ => (.inl none, st)
      | .inr .query =>
        (.inr (.status ⟨st.senderMsgs.isSome, true, st.delivered, st.aborted⟩), st)
      | .inr .deliver =>
        if st.senderMsgs.isSome && !st.aborted then (.inr .ack, { st with delivered := true })
        else (.inr .ack, st)
      | .inr .abort =>
        if !st.delivered then (.inr .ack, { st with aborted := true }) else (.inr .ack, st)

/-- The state of `fot` with view `st` once receiver `1` has chosen `b`. -/
private def fotHelperEmbed {M : Type} (b : Bool) (st : OTSenderViewState M) : OTState M :=
  { senderMsgs := st.senderMsgs, receiverChoice := some b, delivered := st.delivered,
    aborted := st.aborted }

/-- **Receiver privacy against a corrupted helper:** with `C = {2}` and receiver `1` having chosen
`b`, every network-port program run against `fot` factors through `fotHelperView`, which is
independent of `b`. -/
private theorem runFrom_fot_corruptHelper {M α : Type} (κ : ℕ) (b : Bool)
    (program : ProbOracleComp
      (netSpec (RoutedNetQ 3 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply)) α)
    (st : OTSenderViewState M) :
    (corruptRouter ({2} : Finset (Fin 3)) ((fot M).toProtocol κ {2})).runFrom (liftNet program)
        (fotHelperEmbed b st) =
      Prod.map _root_.id (fotHelperEmbed b) <$> (fotHelperView M).runFrom program st := by
  refine runFrom_liftNet_map_state (corruptRouter ({2} : Finset (Fin 3)) ((fot M).toProtocol κ {2}))
    (fotHelperView M) (fotHelperEmbed (M := M) b) (fun q st => ?_) program st
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i <;> cases x <;> rcases st with ⟨_ | msgs, _ | _, _ | _⟩ <;> rfl
  · cases bq <;> rcases st with ⟨_ | msgs, _ | _, _ | _⟩ <;> rfl

private theorem runFrom_execMachine_corruptHelperTail {M : Type} [AddCommGroup M]
    (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)))
    (κ : ℕ) (b : Bool) (sS : (S κ {2}).State) (st : OTSenderViewState M) :
    (execMachine (fot M).toProtocol S κ {2}).runFrom (liftNet (corruptHelperTail M))
        (sS, fotHelperEmbed b st) =
      (fun p => (p.1.1, (p.1.2, fotHelperEmbed b p.2))) <$>
        (fotHelperView M).runFrom ((S κ {2}).runFrom (corruptHelperTail M) sS) st := by
  refine (Machine.runFrom_comp (liftAdversary (S κ {2}))
    (corruptRouter {2} ((fot M).toProtocol κ {2})) (liftNet (corruptHelperTail M))
    sS (fotHelperEmbed b st)).trans ?_
  have hlr : (liftAdversary (S κ {2})).runFrom
      (liftNet (n := 3) (In := OTInput M) (Out := OTOutput M) (corruptHelperTail M)) sS =
      liftNet ((S κ {2}).runFrom (corruptHelperTail M) sS) :=
    Machine.runFrom_liftRight_liftRightProgram _ (S κ {2}) (corruptHelperTail M) sS
  refine (congrArg (Functor.map _)
    (congrArg (fun p => (corruptRouter {2} ((fot M).toProtocol κ {2})).runFrom p _) hlr)).trans ?_
  exact (congrArg (Functor.map _) (runFrom_fot_corruptHelper κ b _ st)).trans
    ((Functor.map_map _ _ _).trans rfl)

private theorem eval_exec_ideal_corruptHelperEnv_eq (M : Type) [AddCommGroup M]
    (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)))
    (κ : ℕ) (z : List Bool) :
    (exec (fot M).toProtocol S {2} (corruptHelperEnv M false) κ z).eval =
      (exec (fot M).toProtocol S {2} (corruptHelperEnv M true) κ z).eval := by
  have h0 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h1 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  suffices ∀ b, (exec (fot M).toProtocol S {2} (corruptHelperEnv M b) κ z).eval =
      (ProbComp.eval (S κ {2}).init).bind fun sS =>
        (Machine.closeEval ((fotHelperView M).runFrom
          ((S κ {2}).runFrom (corruptHelperTail M) sS) ⟨some ⟨0, 0⟩, false, false⟩)).map
          fun ((r, _), _) => r by
    rw [this false, this true]
  intro b
  rw [exec, Machine.eval_run_eq_bind_closeEval, eval_init_ideal S]
  uc_norm
  refine congrArg _ (funext fun sS => ?_)
  dsimp only [corruptHelperEnv]
  have hchain : Machine.closeEval
      ((execMachine (fot M).toProtocol S κ {2}).runFrom
        (do let _ ← queryParty 0 (OTInput.send ⟨0, 0⟩)
            let _ ← queryParty 1 (OTInput.choose b)
            liftNet (corruptHelperTail M)) (sS, {})) =
      (Machine.closeEval ((fotHelperView M).runFrom ((S κ {2}).runFrom (corruptHelperTail M) sS)
        ⟨some ⟨0, 0⟩, false, false⟩)).map fun p => (p.1.1, (p.1.2, fotHelperEmbed b p.2)) := by
    refine (closeEval_execMachine_ideal_queryParty (fot M) S κ h0 (.send ⟨0, 0⟩) _ sS {}).trans ?_
    refine (congrArg (PMF.bind · _) (ProbComp.eval_pure _)).trans ((PMF.pure_bind _ _).trans ?_)
    refine (closeEval_execMachine_ideal_queryParty (fot M) S κ h1 (.choose b) _ sS _).trans ?_
    refine (congrArg (PMF.bind · _) (ProbComp.eval_pure _)).trans ((PMF.pure_bind _ _).trans ?_)
    have hst : (fotInput 1 (.choose b) (fotInput 0 (.send ⟨(0 : M), 0⟩) {}).2).2 =
        fotHelperEmbed b ⟨some ⟨0, 0⟩, false, false⟩ := by
      simp [fotInput, fotHelperEmbed]
    refine (congrArg (fun x => Machine.closeEval
      ((execMachine (fot M).toProtocol S κ {2}).runFrom (liftNet (corruptHelperTail M)) (sS, x)))
      hst).trans ?_
    exact (congrArg Machine.closeEval (runFrom_execMachine_corruptHelperTail S κ b sS _)).trans
      (Machine.closeEval_map _ _)
  exact (congrArg (PMF.map Prod.fst) hchain).trans (PMF.map_comp _ _ _)

/-- **Corrupted-helper impossibility (`C = {2}`):** against `C = {2}`, no simulator achieves
distinguishing advantage `< 1 / 2` on `corruptHelperEnv`, because `HelperOT.fot M` hides `σ`
while `helperOTProtocol M` leaks `d = xor σ τ*` over `1 → 0`. -/
theorem helperOT_not_realizes_corruptHelper (M : Type) [AddCommGroup M] [Fintype M]
    (S : ExecAdversary 3 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)))
    (κ : ℕ) (z : List Bool) :
    (1 : ℝ≥0) ≤
      advantage (helperOTProtocol M) (fot M).toProtocol (dummyAdversary 3 _ _) S {2}
        (corruptHelperEnv M false) κ z +
      advantage (helperOTProtocol M) (fot M).toProtocol (dummyAdversary 3 _ _) S {2}
        (corruptHelperEnv M true) κ z := by
  simp only [advantage, eval_exec_real_corruptHelperEnv, eval_exec_ideal_corruptHelperEnv_eq]
  rw [Game.advantage_comm (PMF.pure true)]
  have h01 : Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
    rw [Game.advantage_comm, Game.advantage_pure_false]
    simp [Game.succProbability, PMF.pure_apply]
  exact h01 ▸ Game.advantage_triangle _ _ _

/-- `helperOTProtocol M` does **not** UC-realize `HelperOT.fot M` across arbitrary corruptions
`C : Finset (Fin 3)` (specifically failing at `C = {2}`). -/
theorem not_realizes_helperOT (M : Type) [AddCommGroup M] [Fintype M] :
    ¬ Realizes (helperOTProtocol M) (fot M) := by
  intro hreal
  obtain ⟨S, pS, _, hadv⟩ := hreal _ _ (dummyAdversary 3 _ _) 1 (dummyAdversary_polyBounded 3 _ _)
  obtain ⟨ν, hν, hbound⟩ := hadv 5
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hν 0).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2)))
  have hN' : ν N < (1 / 2 : ℝ≥0) := by simpa using hN N (le_refl N)
  exact lt_irrefl (1 : ℝ≥0) (lt_of_le_of_lt (le_trans (helperOT_not_realizes_corruptHelper M S N [])
    (add_le_add (hbound {2} (corruptHelperEnv M false) (corruptHelperEnv_polyBounded M false) N [])
      (hbound {2} (corruptHelperEnv M true) (corruptHelperEnv_polyBounded M true) N [])))
    ((by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1) ▸ add_lt_add hN' hN'))

end Cslib.Crypto.Protocols.UC.HelperOT
