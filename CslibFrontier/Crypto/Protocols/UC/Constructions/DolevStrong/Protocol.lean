/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast
public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSig
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Dolev–Strong `n`-party authenticated broadcast in the `fsyncSig`-hybrid UC model

This module defines the `n`-party Dolev–Strong authenticated broadcast protocol (`dsHybrid`,
`dsProtocol := compose dsHybrid (fsyncSig n sender (t + 1) M).toProtocol`) in the call-bounded
static-corruption pull-based UC model (`#6043`; `CslibFrontier/Crypto/Protocols/UC/Execution.lean`),
proves its reachable-state agreement and validity theorems (`dsProtocol_agreement`,
`dsProtocol_validity_of_init`, `dsProtocol_validity`), and proves honest completeness
(`eval_exec_dolevStrong_honest_complete`).

The UC simulator and exact 0-error UC realization of `fbc` (`#8377`) are kept separate so this
module has no dependency on simulation or `KernelIntertwine`. The per-activation invariants
`DSPartyInv`/`DSInv` (with their preservation and consequence lemmas) and the one-step evaluation
lemmas `closeEval_real_*` form the public `#8377` simulator interface consumed by that realization.

## Relation to `Cslib.Distributed.Byzantine.dolevStrong`

`CslibFrontier/Computability/Distributed/Byzantine/DolevStrong.lean` proves validity and agreement
(`dolevStrong_solvesAuthenticatedBroadcast`) and `O(n²)` message complexity
(`dolevStrong_correctMessagesSent_le`) for a lockstep `AuthProtocol` whose adversary is a fixed
round-indexed function `ℕ → P → P → List`. By contrast, the UC execution model (`UC.Execution`) lets
an adaptive environment interleave individual party activations and adversary network queries in
arbitrary order, so both reachable-state security and UC simulation require a per-activation
invariant (`DSInv`) preserved by each individual query of
`corruptRouter C (dsProtocol n sender t M κ C)`. All definitions here live in
`Cslib.Crypto.Protocols.UC.DolevStrong` (using `SyncSigChain` and `decideSingleton`) to avoid name
clashes with `Cslib.Distributed.Byzantine`.

## Model and protocol-variant choices vs. `[DolevStrong1983]`

Relative to the `(t + 1)`-phase algorithm of `[DolevStrong1983]` (§4, Theorem 3, pp. 662–663):

* **No two-value relay cap or per-round message deduplication:** honest parties relay every
  incoming chain carrying a newly extracted message (`relayNew`) rather than capping `extracted` at
  `2` values or deduplicating relayed chains per message within a round. Chain counts can therefore
  multiply across rounds, and neither Theorem 3's `O(n²)` communication bound nor polynomial
  message-count/bit-length growth for computational/PPT UC (`#6043`) holds here, even though the
  call-bounded oracle-call budget stays constant (`2` per activation for `dsHybrid`, `3` for
  `dsProtocol`).
* **Value-level signatures and tail-appended signer order:** chains in `fsyncSig` (`SyncSigChain`)
  check value-level signature provenance (strictly more adversarial freedom than nested syntactic
  labels) with `sender` at `signers.head?` and each honest relayer appended at the tail.
* **Relay to all parties:** honest relayers broadcast chains to every party (including signers
  already listed in the chain) via `fsyncSig`'s round barrier.
* **`Option M` fallback:** `decideSingleton` outputs `some m` iff `extracted = [m]` and `none`
  otherwise, rather than selecting a fixed default value.
* **Adversary-scheduled pull-based steps and monolithic state:** honest round steps are driven by
  the adversary through `DSNetQ.stepParty i`, while `fsyncSig`'s `advanceRound` enforces the
  synchronous round barrier (and an honest sender does not mark itself ready until it has received
  its `.broadcast m` input). `dsHybrid` stores all parties' local state in `DSHybridState` (because
  `UC.DistributedProtocol` has no hybrid sub-oracle form); per-party state locality holds by
  inspection.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.decideSingleton`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.extractNew`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.relayNew`: deduplicated extraction, relay, and decision.
* `Cslib.Crypto.Protocols.UC.DolevStrong.DSHybridState`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsRoundCompute`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.stepHonestParty`: pure Dolev–Strong state and round steps.
* `Cslib.Crypto.Protocols.UC.DolevStrong.DSNetQ`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.DSNetR`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.DSFullNetQ`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.DSFullNetR`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsHybrid`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsProtocol`: the `fsyncSig`-hybrid UC broadcast protocol.
* `Cslib.Crypto.Protocols.UC.DolevStrong.honestBroadcastEnv`: canonical honest-execution
  environment.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.dsHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsProtocol_polyBounded`: constant polynomial call budgets.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsInv_of_mem_support_runFrom`: every state reachable from
  `DSInv` (and in particular from `dsProtocol`'s initial state) satisfies `DSInv`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsProtocol_agreement`: reachable-state agreement for
  every static corruption set `C` with `C.card ≤ t` (including `sender ∈ C` and `t = n - 1`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsProtocol_validity_of_init`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsProtocol_validity`: unconditional reachable-state
  validity for every `C` with `sender ∉ C`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_dolevStrong_honest_complete`: honest
  completeness (`PMF.pure true` for every `n`, `sender`, `t`, `m`).

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  §4, Theorem 3 (pp. 662–663), `(t + 1)`-phase authenticated Byzantine broadcast.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid protocols and composition.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto.Protocols.UC

/-! ### Extraction, relay, and decision combinators -/

/-- Decision rule: output `some m` iff the deduplicated extracted list is `[m]`, and `none`
otherwise (empty or equivocation with `≥ 2` distinct messages). -/
def decideSingleton {M : Type} : List M → Option M
  | [m] => some m
  | _ => none

/-- Deduplicated extraction update adding every message from `inbox` to `ext`. -/
def extractNew {n : ℕ} {M : Type} [DecidableEq M]
    (inbox : List (SyncSigChain n M)) (ext : List M) : List M :=
  (ext ++ inbox.map SyncSigChain.msg).dedup

/-- Extended relay chains for every chain in `inbox` carrying a message not yet in `ext`. -/
def relayNew {n : ℕ} {M : Type} [DecidableEq M]
    (i : Fin n) (inbox : List (SyncSigChain n M)) (ext : List M) : List (SyncSigChain n M) :=
  (inbox.filter fun ch => decide (ch.msg ∉ ext)).map fun ch =>
    { msg := ch.msg, signers := ch.signers ++ [i] }

/-! ### Pure Dolev–Strong local state and round transitions -/

/-- Local state of `dsHybrid` across all `n` parties (monolithic across parties; per-party
locality holds by inspection). Both `senderStarted` (`1 ≤ nextRound sender`) and `decided`
(`DSHybridState.decided`) are derived from `nextRound` and `extracted`. -/
structure DSHybridState (n : ℕ) (M : Type) : Type where
  /-- First message submitted by honest `sender` (`none` until submitted). -/
  senderInput : Option M := none
  /-- Next round index (`0 .. t + 2`) that each party is due to execute. -/
  nextRound : Fin n → ℕ := fun _ => 0
  /-- Deduplicated list of messages extracted so far by each party. -/
  extracted : Fin n → List M := fun _ => []

/-- Derived final decision of party `i`: `some (decideSingleton (stH.extracted i))` once party `i`
has completed round `t + 1` (`nextRound i = t + 2`), and `none` before. -/
def DSHybridState.decided {n : ℕ} {M : Type} (t : ℕ) (stH : DSHybridState n M) (i : Fin n) :
    Option (Option M) :=
  if stH.nextRound i = t + 2 then some (decideSingleton (stH.extracted i)) else none

/-- Record `sender`'s initial broadcast input `m` on the first `.broadcast m` submission. -/
def DSHybridState.recordSenderInput {n : ℕ} {M : Type} (sender i : Fin n) (m : M)
    (stH : DSHybridState n M) : DSHybridState n M :=
  if i = sender ∧ stH.senderInput.isNone then { stH with senderInput := some m } else stH

/-- Pure local computation of honest party `i` upon reading `(r, inbox)` from `fsyncSig`. If
`i = sender` at round `0` and `senderInput = none`, returns `(stH, none)` (no-op, keeping the
round-`0` barrier closed until the sender submits an input). -/
def dsRoundCompute {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (t : ℕ) (i : Fin n) (r : ℕ) (inbox : List (SyncSigChain n M))
    (stH : DSHybridState n M) : DSHybridState n M × Option (List (SyncSigChain n M)) :=
  if stH.nextRound i ≠ r ∨ t + 1 < r then
    (stH, none)
  else if r = 0 then
    if i = sender then
      match stH.senderInput with
      | some m =>
        ({ stH with
            nextRound := Function.update stH.nextRound i 1
            extracted := Function.update stH.extracted i (List.insert m (stH.extracted i)) },
          some [{ msg := m, signers := [sender] }])
      | none => (stH, none)
    else
      ({ stH with nextRound := Function.update stH.nextRound i 1 }, some [])
  else if r < t + 1 then
    ({ stH with
        nextRound := Function.update stH.nextRound i (r + 1)
        extracted := Function.update stH.extracted i (extractNew inbox (stH.extracted i)) },
      some (relayNew i inbox (stH.extracted i)))
  else
    ({ stH with
        nextRound := Function.update stH.nextRound i (t + 2)
        extracted := Function.update stH.extracted i (extractNew inbox (stH.extracted i)) },
      none)

/-- Pure combined step of honest party `i` against `fsyncSig` state `stS`. -/
def stepHonestParty {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (t : ℕ) (i : Fin n) (stH : DSHybridState n M) (stS : SyncSigState n M) :
    DSHybridState n M × SyncSigState n M :=
  let inbox := if stS.currentRound = 0 then [] else stS.delivered (stS.currentRound - 1) i
  let res := dsRoundCompute sender t i stS.currentRound inbox stH
  match res.2 with
  | some chains => (res.1, (stS.onInput sender (t + 1) i (.sendRound stS.currentRound chains)).2)
  | none => (res.1, stS)

/-! ### Hybrid protocol `dsHybrid` and composed protocol `dsProtocol` -/

/-- Network queries of `dsHybrid` (named wrapper around `Fin n`): activate honest party `i` to
execute its current Dolev–Strong round step. -/
inductive DSNetQ (n : ℕ) : Type
  | stepParty (i : Fin n)
  deriving DecidableEq, Repr

/-- Network replies of `dsHybrid` (named unit acknowledgement). -/
inductive DSNetR : Type
  | ack
  deriving DecidableEq, Repr

/-- Full network query type of `dsProtocol`: `dsHybrid`'s party-activation port beside `fsyncSig`'s
routed network port. -/
abbrev DSFullNetQ (n : ℕ) (M : Type) : Type :=
  DSNetQ n ⊕ RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M)

/-- Full network reply type of `dsProtocol`. -/
abbrev DSFullNetR (n : ℕ) (M : Type) : Type :=
  DSNetR ⊕ RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)

/-- Environment interface for `dsProtocol` with the dummy adversary. -/
abbrev DSExecSpec (n : ℕ) (M : Type) :
    (Fin n × BroadcastInput M) ⊕ RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M) → Type :=
  execSpec n (BroadcastInput M) (BroadcastOutput M)
    (RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
    (RoutedNetR (BroadcastOutput M) (DSFullNetR n M))

/-- The `fsyncSig`-hybrid Dolev–Strong protocol (`[DolevStrong1983]`, §4, Theorem 3, pp. 662–663,
adapted to pull-based UC): honest party inputs record `sender`'s initial message (`broadcast`) or
read the derived decision (`poll`) without calling `fsyncSig`; adversary-scheduled `stepParty i`
activates honest party `i` to read its `fsyncSig` inbox and submit its round batch. Per-party
locality of `DSHybridState` holds by inspection. -/
def dsHybrid (n : ℕ) (sender : Fin n) (t : ℕ) (M : Type) [DecidableEq M] :
    HybridProtocol n (BroadcastInput M) (BroadcastOutput M) (DSNetQ n) DSNetR
      (SyncSigIn n M) (SyncSigOut n M) := fun _ C => {
  State := DSHybridState n M
  init := pure {}
  handle
    | .inl (i, x) => fun stH =>
      if i ∈ C then pure (none, stH)
      else match x with
        | .broadcast m => pure (none, stH.recordSenderInput sender i m)
        | .poll => pure ((stH.decided t i).map .delivered, stH)
    | .inr (.stepParty i) => fun stH =>
      if i ∈ C then pure (.ack, stH)
      else do
        let res? ← ProbOracleComp.query (spec := partySpec n (SyncSigIn n M) (SyncSigOut n M))
          (i, .readInbox)
        match res? with
        | some (.inbox r inbox) =>
          let step := dsRoundCompute sender t i r inbox stH
          match step.2 with
          | some chains =>
            let _ ← ProbOracleComp.query (spec := partySpec n (SyncSigIn n M) (SyncSigOut n M))
              (i, .sendRound r chains)
            return (.ack, step.1)
          | none => return (.ack, step.1)
        | _ => return (.ack, stH) }

/-- The composed `n`-party Dolev–Strong broadcast protocol in the `fsyncSig`-hybrid model:
`compose (dsHybrid n sender t M) (fsyncSig n sender (t + 1) M).toProtocol`. -/
def dsProtocol (n : ℕ) (sender : Fin n) (t : ℕ) (M : Type) [DecidableEq M] :
    Protocol n (BroadcastInput M) (BroadcastOutput M) (DSFullNetQ n M) (DSFullNetR n M) :=
  compose (dsHybrid n sender t M) (fsyncSig n sender (t + 1) M).toProtocol

end Cslib.Crypto.Protocols.UC.DolevStrong

end

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto.Protocols.UC
open Polynomial

/-! ### Honest-execution environment -/

/-- Environment program activating `stepParty i` for every `i` in `ps`. -/
private def stepPartiesProg {n : ℕ} {M : Type} : List (Fin n) → ProbOracleComp (DSExecSpec n M) Unit
  | [] => pure ()
  | i :: rest => do
    let _ ← queryAdv (.inr (.inl (.stepParty i)))
    stepPartiesProg rest

/-- Environment program executing `k` synchronous rounds (activate all `n` parties, then call
`advanceRound`). -/
private def runRoundsProg {n : ℕ} {M : Type} : ℕ → ProbOracleComp (DSExecSpec n M) Unit
  | 0 => pure ()
  | k + 1 => do
    stepPartiesProg (List.finRange n)
    let _ ← queryAdv (.inr (.inr (.inr .advanceRound)))
    runRoundsProg k

/-- Environment program polling every party in `ps` and checking each returns
`some (.delivered (some m))`. -/
private def checkAllDeliveredProg {n : ℕ} {M : Type} [DecidableEq M] (m : M) :
    List (Fin n) → ProbOracleComp (DSExecSpec n M) Bool
  | [] => pure true
  | i :: rest => do
    let out ← queryParty i .poll
    let okRest ← checkAllDeliveredProg m rest
    return (decide (out = some (.delivered (some m))) && okRest)

/-- Canonical honest-execution environment for `dsProtocol n sender t M`: submits `m` to `sender`,
drives all `t + 1` synchronous rounds plus the final decision step, and verifies every party
outputs `some (.delivered (some m))`. -/
def honestBroadcastEnv (n : ℕ) (sender : Fin n) (t : ℕ) (M : Type) [DecidableEq M] (m : M) :
    Environment n (BroadcastInput M) (BroadcastOutput M)
      (RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
      (RoutedNetR (BroadcastOutput M) (DSFullNetR n M)) := fun _ _ => do
  let _ ← queryParty sender (.broadcast m)
  runRoundsProg (t + 1)
  stepPartiesProg (List.finRange n)
  checkAllDeliveredProg m (List.finRange n)

section AutomationAPI

section Basic

variable {n : ℕ} {M : Type}

/-- Conditional unfolding equation for `DSHybridState.decided`. -/
@[scoped grind =]
theorem decided_eq (t : ℕ) (stH : DSHybridState n M) (i : Fin n) :
    stH.decided t i =
      if stH.nextRound i = t + 2 then some (decideSingleton (stH.extracted i)) else none := rfl

/-- `stH.decided t i = some out` iff party `i` has completed round `t + 1` and
`decideSingleton (stH.extracted i) = out`. -/
@[scoped grind =]
theorem decided_eq_some_iff (t : ℕ) (stH : DSHybridState n M) (i : Fin n)
    {out : Option M} :
    stH.decided t i = some out ↔
      stH.nextRound i = t + 2 ∧ decideSingleton (stH.extracted i) = out := by
  dsimp only [DSHybridState.decided]
  split_ifs with h <;> simp [h]

end Basic

variable {n : ℕ} {M : Type} [DecidableEq M]

/-- `stepHonestParty` preserves `senderInput`. -/
@[simp, scoped grind =]
theorem stepHonestParty_senderInput (sender i : Fin n) (t : ℕ)
    (stH : DSHybridState n M) (stS : SyncSigState n M) :
    (stepHonestParty sender t i stH stS).1.senderInput = stH.senderInput := by
  dsimp only [stepHonestParty, dsRoundCompute]
  split_ifs <;> cases h : stH.senderInput <;> simp_all

/-- `stepHonestParty` preserves `fsyncSig`'s `currentRound`. -/
@[scoped grind =]
theorem stepHonestParty_currentRound (sender i : Fin n) (t : ℕ)
    (stH : DSHybridState n M) (stS : SyncSigState n M) :
    (stepHonestParty sender t i stH stS).2.currentRound = stS.currentRound := by
  dsimp only [stepHonestParty, dsRoundCompute, SyncSigState.onInput]
  cases stH.senderInput <;> split_ifs <;> rfl

/-- Exact `nextRound` update of party `i` under `stepHonestParty`. -/
@[scoped grind =]
theorem stepHonestParty_nextRound_self (sender i : Fin n) (t : ℕ)
    (stH : DSHybridState n M) (stS : SyncSigState n M) :
    (stepHonestParty sender t i stH stS).1.nextRound i =
      if stH.nextRound i = stS.currentRound ∧ stS.currentRound ≤ t + 1 ∧
          ¬ (stS.currentRound = 0 ∧ i = sender ∧ stH.senderInput = none)
      then stS.currentRound + 1
      else stH.nextRound i := by
  dsimp only [stepHonestParty, dsRoundCompute]
  split_ifs <;> cases h : stH.senderInput <;> simp_all <;> omega

/-- `stepHonestParty` for party `i` preserves `nextRound p` for every `p ≠ i`. -/
@[scoped grind =]
theorem stepHonestParty_nextRound_of_ne (sender i p : Fin n) (t : ℕ) (hpi : p ≠ i)
    (stH : DSHybridState n M) (stS : SyncSigState n M) :
    (stepHonestParty sender t i stH stS).1.nextRound p = stH.nextRound p := by
  dsimp only [stepHonestParty, dsRoundCompute]
  split_ifs <;> cases stH.senderInput <;> simp [hpi]

/-- `stepHonestParty` for party `i` preserves `extracted p` for every `p ≠ i`. -/
@[scoped grind =]
theorem stepHonestParty_extracted_of_ne (sender i p : Fin n) (t : ℕ) (hpi : p ≠ i)
    (stH : DSHybridState n M) (stS : SyncSigState n M) :
    (stepHonestParty sender t i stH stS).1.extracted p = stH.extracted p := by
  dsimp only [stepHonestParty, dsRoundCompute]
  split_ifs <;> cases stH.senderInput <;> simp [hpi]

/-- `stepHonestParty` is a no-op when `nextRound i ≠ currentRound` or `t + 1 < currentRound`. -/
theorem stepHonestParty_of_noop (sender i : Fin n) (t : ℕ)
    (stH : DSHybridState n M) (stS : SyncSigState n M)
    (h : stH.nextRound i ≠ stS.currentRound ∨ t + 1 < stS.currentRound) :
    stepHonestParty sender t i stH stS = (stH, stS) := by
  dsimp only [stepHonestParty, dsRoundCompute]
  simp only [h, ↓reduceIte]

/-- `stepHonestParty` is a no-op for `sender` at round `0` before `senderInput` is recorded. -/
theorem stepHonestParty_sender_round0_none (sender : Fin n) (t : ℕ)
    (stH : DSHybridState n M) (stS : SyncSigState n M)
    (hr0 : stS.currentRound = 0) (hinp : stH.senderInput = none) :
    stepHonestParty sender t sender stH stS = (stH, stS) := by
  dsimp only [stepHonestParty, dsRoundCompute]
  simp only [hr0, hinp]
  split_ifs <;> rfl

end AutomationAPI

section DecisionHelpers

private theorem decideSingleton_eq_some_iff {M : Type} {xs : List M} {m : M} :
    decideSingleton xs = some m ↔ xs = [m] := by
  cases xs with
  | nil => simp [decideSingleton]
  | cons a tl => cases tl <;> simp [decideSingleton]

private theorem decideSingleton_eq_of_mem_iff {M : Type} {xs ys : List M}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ m, m ∈ xs ↔ m ∈ ys) :
    decideSingleton xs = decideSingleton ys := by
  have hperm := (List.perm_ext_iff_of_nodup hx hy).mpr hiff
  cases h : decideSingleton xs <;> cases hy' : decideSingleton ys
  · rfl
  · simp [decideSingleton,
      List.perm_singleton.mp (decideSingleton_eq_some_iff.mp hy' ▸ hperm)] at h
  · simp [decideSingleton,
      List.perm_singleton.mp (decideSingleton_eq_some_iff.mp h ▸ hperm.symm)] at hy'
  · have := List.perm_singleton.mp (decideSingleton_eq_some_iff.mp hy' ▸ hperm)
    simp_all [decideSingleton]

private theorem decideSingleton_eq_some_of_iff {M : Type} {xs : List M} {m₀ : M}
    (hx : xs.Nodup) (h : ∀ m, m ∈ xs ↔ m = m₀) : decideSingleton xs = some m₀ :=
  decideSingleton_eq_some_iff.mpr <| List.perm_singleton.mp <|
    (List.perm_ext_iff_of_nodup hx (List.nodup_singleton m₀)).mpr fun m =>
      (h m).trans List.mem_singleton.symm

/-- Per-party safety invariant for an honest party `p ∉ C`. Separated from `DSInv` so that
single-party steps frame every untouched party `q ≠ p` in one line (`DSPartyInv.frame`). -/
structure DSPartyInv {n : ℕ} {M : Type} (t : ℕ) (stH : DSHybridState n M)
    (stS : SyncSigState n M) (p : Fin n) : Prop where
  /-- Party `p` has executed all rounds strictly before `currentRound`. -/
  nextRound_ge : stS.currentRound ≤ stH.nextRound p
  /-- Party `p` is at most one round ahead of `currentRound`. -/
  nextRound_le : stH.nextRound p ≤ stS.currentRound + 1
  /-- During active rounds `r < t + 1`, `ready p` tracks whether `p` finished round `r`. -/
  ready_iff : stS.currentRound < t + 1 →
    (stS.ready p = true ↔ stH.nextRound p = stS.currentRound + 1)
  /-- An unready honest party has an empty current-round outbox. -/
  not_ready_outbox : stS.ready p = false → stS.outbox p = []
  /-- Party `p`'s extracted list is duplicate-free. -/
  extracted_nodup : (stH.extracted p).Nodup
  /-- Every message signed by party `p` is in its extracted list. -/
  signed_imp_extracted : ∀ m, m ∈ stS.signed p → m ∈ stH.extracted p
  /-- Every message signed by `p` was either already delivered to all parties in an earlier round
  or sits in `p`'s current-round outbox. -/
  signed_broadcast : ∀ m, m ∈ stS.signed p →
    (∃ r < stS.currentRound, ∀ j : Fin n, ∃ ch ∈ stS.delivered r j, ch.msg = m) ∨
      (stS.currentRound < t + 1 ∧ ∃ ch ∈ stS.outbox p, ch.msg = m)
  /-- Every message delivered to `p` in round `r` is extracted once `p` finishes round `r + 1`. -/
  delivered_imp_extracted : ∀ r, r + 1 < stH.nextRound p →
    ∀ ch ∈ stS.delivered r p, ch.msg ∈ stH.extracted p
  /-- Every message extracted by `p` was either signed by `p` or arrived in round `t` during
  finalization. -/
  extracted_origin : ∀ m, m ∈ stH.extracted p →
    m ∈ stS.signed p ∨ (stH.nextRound p = t + 2 ∧ ∃ ch ∈ stS.delivered t p, ch.msg = m)

scoped grind_pattern DSPartyInv.nextRound_ge => DSPartyInv t stH stS p
scoped grind_pattern DSPartyInv.nextRound_le => DSPartyInv t stH stS p

private theorem DSPartyInv.frame {n : ℕ} {M : Type} {t : ℕ} {stH stH' : DSHybridState n M}
    {stS stS' : SyncSigState n M} {p : Fin n} (h : DSPartyInv t stH stS p)
    (hcr : stS'.currentRound = stS.currentRound) (hdel : stS'.delivered = stS.delivered)
    (hnr : stH'.nextRound p = stH.nextRound p) (hext : stH'.extracted p = stH.extracted p)
    (hrdy : stS'.ready p = stS.ready p) (hob : stS'.outbox p = stS.outbox p)
    (hsig : stS'.signed p = stS.signed p) :
    DSPartyInv t stH' stS' p where
  nextRound_ge := hcr ▸ hnr ▸ h.nextRound_ge
  nextRound_le := hcr ▸ hnr ▸ h.nextRound_le
  ready_iff := hcr ▸ hrdy ▸ hnr ▸ h.ready_iff
  not_ready_outbox := hrdy ▸ hob ▸ h.not_ready_outbox
  extracted_nodup := hext ▸ h.extracted_nodup
  signed_imp_extracted := hsig ▸ hext ▸ h.signed_imp_extracted
  signed_broadcast := hcr ▸ hdel ▸ hob ▸ hsig ▸ h.signed_broadcast
  delivered_imp_extracted := hnr ▸ hdel ▸ hext ▸ h.delivered_imp_extracted
  extracted_origin := hext ▸ hsig ▸ hnr ▸ hdel ▸ h.extracted_origin

end DecisionHelpers

section Theory

variable {n : ℕ} {M : Type} [DecidableEq M]

/-! ### Global inductive invariant `DSInv` -/

/-- Inductive safety invariant relating `DSHybridState` and `SyncSigState` for static corruption
set `C`. -/
structure DSInv (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (stH : DSHybridState n M) (stS : SyncSigState n M) : Prop where
  /-- `fsyncSig` records the static corruption set `C`. -/
  corrupt_eq : stS.corrupt = C
  /-- `currentRound` never exceeds `t + 1`. -/
  round_le : stS.currentRound ≤ t + 1
  /-- Per-party safety invariant for every honest party `p ∉ C`. -/
  party : ∀ p, p ∉ C → DSPartyInv t stH stS p
  /-- Every chain in any party's current outbox is valid for `currentRound`. -/
  outbox_valid : ∀ p ch, ch ∈ stS.outbox p →
    ch.isValid sender C stS.signed stS.currentRound = true
  /-- Every adversary-injected chain is valid for `currentRound`. -/
  injected_valid : ∀ j ch, ch ∈ stS.injected j →
    ch.isValid sender C stS.signed stS.currentRound = true
  /-- Every delivered chain from round `r < currentRound` is valid for round `r`. -/
  delivered_valid : ∀ r, r < stS.currentRound → ∀ j ch, ch ∈ stS.delivered r j →
    ch.isValid sender C stS.signed r = true
  /-- An honest sender signs only its recorded `senderInput`. -/
  honest_sender_only : sender ∉ C → ∀ m, m ∈ stS.signed sender → stH.senderInput = some m
  /-- Once an honest sender advances past round `0`, it has recorded and signed its input. -/
  honest_sender_sent : sender ∉ C → 1 ≤ stH.nextRound sender →
    ∃ m, stH.senderInput = some m ∧ m ∈ stS.signed sender

scoped grind_pattern DSInv.round_le => DSInv sender t C stH stS
scoped grind_pattern DSInv.party => DSInv sender t C stH stS, stH.nextRound p

/-- The initial state of `dsProtocol` satisfies `DSInv`. -/
theorem DSInv.init (sender : Fin n) (t : ℕ) (C : Finset (Fin n)) :
    DSInv sender t C ({} : DSHybridState n M) ({ corrupt := C } : SyncSigState n M) where
  corrupt_eq := rfl
  round_le := Nat.zero_le _
  party _ _ :=
    { nextRound_ge := Nat.le_refl 0, nextRound_le := Nat.zero_le 1
      ready_iff := fun _ => by simp
      not_ready_outbox := fun _ => rfl, extracted_nodup := List.nodup_nil
      signed_imp_extracted := fun _ h => nomatch h
      signed_broadcast := fun _ h => nomatch h
      delivered_imp_extracted := fun _ hr _ _ => absurd hr (Nat.not_lt_zero _)
      extracted_origin := fun _ h => nomatch h }
  outbox_valid _ _ h := nomatch h
  injected_valid _ _ h := nomatch h
  delivered_valid _ hr _ _ _ := absurd hr (Nat.not_lt_zero _)
  honest_sender_only _ _ h := nomatch h
  honest_sender_sent _ h := absurd h (Nat.not_succ_le_zero _)

/-- Recording an honest sender's input preserves `DSInv`. -/
theorem DSInv.recordSenderInput {sender i : Fin n} {t : ℕ} {C : Finset (Fin n)}
    {stH : DSHybridState n M} {stS : SyncSigState n M} (h : DSInv sender t C stH stS) (m : M) :
    DSInv sender t C (stH.recordSenderInput sender i m) stS := by
  dsimp only [DSHybridState.recordSenderInput]
  split_ifs with hc
  · obtain ⟨rfl, hnone⟩ := hc
    have hnone' := Option.isNone_iff_eq_none.mp hnone
    exact { h with
      party := fun p hp => (h.party p hp).frame rfl rfl rfl rfl rfl rfl rfl
      honest_sender_only := fun hs m' hm' => absurd (h.honest_sender_only hs m' hm') (by grind)
      honest_sender_sent := fun hs hge => by
        obtain ⟨_, hm', _⟩ := h.honest_sender_sent hs hge
        grind }
  · exact h

omit [DecidableEq M] in
private theorem mem_update_signed_of_mem {signed : Fin n → List M} {i : Fin n} {ms : List M}
    {p : Fin n} {m : M} (hm : m ∈ signed p) :
    m ∈ Function.update signed i (ms ++ signed i) p := by
  by_cases hip : p = i <;> simp_all

private theorem DSInv.of_activeRoundStep {sender i : Fin n} {t : ℕ} {C : Finset (Fin n)}
    {stH : DSHybridState n M} {stS : SyncSigState n M} (h : DSInv sender t C stH stS) (hi : i ∉ C)
    (hr : stS.currentRound < t + 1) (hnr : stH.nextRound i = stS.currentRound)
    (ext' : List M) (chains : List (SyncSigChain n M))
    (hext_nodup : ext'.Nodup) (hext_sub : ∀ m ∈ stH.extracted i, m ∈ ext')
    (hchains_canSend : ∀ ch ∈ chains, stS.canSendChain sender i ch = true)
    (hchains_ext : ∀ ch ∈ chains, ch.msg ∈ ext')
    (hext_new : ∀ m ∈ ext', m ∈ stH.extracted i ∨ ∃ ch ∈ chains, ch.msg = m)
    (hdeliv : ∀ ch ∈ stS.delivered (stS.currentRound - 1) i, stS.currentRound ≠ 0 → ch.msg ∈ ext')
    (hsender_only : sender ∉ C → i = sender → ∀ ch ∈ chains, stH.senderInput = some ch.msg)
    (hsender_sent : sender ∉ C → 1 ≤ Function.update stH.nextRound i (stS.currentRound + 1) sender →
      ∃ m, stH.senderInput = some m ∧
        m ∈ Function.update stS.signed i (chains.map SyncSigChain.msg ++ stS.signed i) sender) :
    DSInv sender t C
      { stH with
          nextRound := Function.update stH.nextRound i (stS.currentRound + 1)
          extracted := Function.update stH.extracted i ext' }
      (stS.onInput sender (t + 1) i (.sendRound stS.currentRound chains)).2 := by
  have hpI := h.party i hi
  have hnotReady : stS.ready i = false :=
    Bool.eq_false_iff.mpr fun hri => absurd ((hpI.ready_iff hr).mp hri) (by omega)
  set signed' := Function.update stS.signed i (chains.map SyncSigChain.msg ++ stS.signed i)
  have hsub : ∀ p m, m ∈ stS.signed p → m ∈ signed' p := fun _ _ => mem_update_signed_of_mem
  have hmemS : ∀ m, m ∈ signed' i ↔ (∃ ch ∈ chains, ch.msg = m) ∨ m ∈ stS.signed i := fun m => by
    simp [signed']
  have hfilt : chains.filter (stS.canSendChain sender i) = chains :=
    List.filter_eq_self.mpr hchains_canSend
  have hchains_valid : ∀ ch ∈ chains, ch.isValid sender C signed' stS.currentRound = true :=
    fun ch hch => h.corrupt_eq ▸ SyncSigState.isValid_of_canSendChain (hchains_canSend ch hch) hsub
      (fun hne ch₀ hc₀ => h.corrupt_eq ▸ h.delivered_valid (stS.currentRound - 1)
        (Nat.sub_lt (Nat.pos_of_ne_zero hne) Nat.zero_lt_one) i ch₀ hc₀)
      ((hmemS ch.msg).mpr (Or.inl ⟨ch, hch, rfl⟩))
  simp only [SyncSigState.onInput, h.corrupt_eq ▸ hi, hr, hnotReady, and_self]
  rw [hfilt]
  refine {
    corrupt_eq := h.corrupt_eq, round_le := h.round_le
    party := fun p hp => by
      rcases eq_or_ne i p with rfl | hip
      · exact {
          nextRound_ge := by simp
          nextRound_le := by simp
          ready_iff := fun _ => by simp
          not_ready_outbox := fun hfalse => by simp at hfalse
          extracted_nodup := by simpa using hext_nodup
          signed_imp_extracted := fun m hm => by
            simpa using ((hmemS m).mp hm).elim (fun ⟨ch, hch, he⟩ => he ▸ hchains_ext ch hch)
              (fun hold => hext_sub m (hpI.signed_imp_extracted m hold))
          signed_broadcast := fun m hm => ((hmemS m).mp hm).elim
            (fun ⟨ch, hch, he⟩ => Or.inr ⟨hr, ch, by simp [hch], he⟩)
            (fun hold => (hpI.signed_broadcast m hold).elim Or.inl fun ⟨_, ch, hch, _⟩ => by
              simp [hpI.not_ready_outbox hnotReady] at hch)
          delivered_imp_extracted := fun r hlt ch hch => by
            simp only [Function.update_self] at hlt ⊢
            by_cases hprev : r + 1 < stS.currentRound
            · exact hext_sub _ (hpI.delivered_imp_extracted r (by omega) ch hch)
            · exact hdeliv ch ((show r = stS.currentRound - 1 by omega) ▸ hch) (by omega)
          extracted_origin := fun m hm => (hext_new m (by simpa using hm)).elim
            (fun hold => (hpI.extracted_origin m hold).elim
              (fun hs => Or.inl (hsub i m hs)) (fun ⟨heq, _⟩ => by omega))
            (fun hch => Or.inl ((hmemS m).mpr (Or.inl hch))) }
      · exact (h.party p hp).frame rfl rfl (Function.update_of_ne hip.symm ..)
          (Function.update_of_ne hip.symm ..) (Function.update_of_ne hip.symm ..)
          (Function.update_of_ne hip.symm ..) (Function.update_of_ne hip.symm ..)
    outbox_valid := fun p ch hch => by
      rcases eq_or_ne i p with rfl | hip
      · exact hchains_valid ch (by simpa using hch)
      · exact SyncSigChain.isValid_mono hsub (h.outbox_valid p ch (by simpa [hip.symm] using hch))
    injected_valid := fun j ch hch => SyncSigChain.isValid_mono hsub (h.injected_valid j ch hch)
    delivered_valid := fun r hlt j ch hch =>
      SyncSigChain.isValid_mono hsub (h.delivered_valid r hlt j ch hch)
    honest_sender_only := fun hs m hm => by
      rcases eq_or_ne i sender with rfl | his
      · exact ((hmemS m).mp hm).elim (fun ⟨ch, hch, he⟩ => he ▸ hsender_only hs rfl ch hch)
          (h.honest_sender_only hs m)
      · exact h.honest_sender_only hs m (by simpa [signed', his.symm] using hm)
    honest_sender_sent := hsender_sent }

private theorem DSInv.stepHonestParty_round0 {sender i : Fin n} {t : ℕ} {C : Finset (Fin n)}
    {stH : DSHybridState n M} {stS : SyncSigState n M} (h : DSInv sender t C stH stS) (hi : i ∉ C)
    (hr0 : stS.currentRound = 0) (hnr : stH.nextRound i = 0) :
    DSInv sender t C (stepHonestParty sender t i stH stS).1
      (stepHonestParty sender t i stH stS).2 := by
  by_cases his : i = sender
  · subst his
    cases hinp : stH.senderInput with
    | none =>
      rw [stepHonestParty_sender_round0_none i t stH stS hr0 hinp]
      exact h
    | some m₀ =>
      have hbase := h.of_activeRoundStep hi (by omega) (by omega) (List.insert m₀ (stH.extracted i))
        [{ msg := m₀, signers := [i] }] (List.Nodup.insert (a := m₀) (h.party i hi).extracted_nodup)
        (fun _ => List.mem_insert_of_mem)
        (fun ch hch => by
          rw [List.mem_singleton.mp hch]
          simp [SyncSigState.canSendChain, hr0])
        (by simp)
        (fun m hm => (List.mem_insert_iff.mp hm).elim
          (fun he => Or.inr ⟨⟨m₀, [i]⟩, List.mem_singleton_self .., he.symm⟩) Or.inl)
        (fun _ _ h0 => absurd hr0 h0) (by simp [hinp]) (fun _ _ => ⟨m₀, hinp, by simp⟩)
      simpa only [stepHonestParty, dsRoundCompute, hr0, hnr, hinp, ne_eq, not_true_eq_false,
        Nat.not_lt_zero, or_self, ↓reduceIte] using hbase
  · have hbase := h.of_activeRoundStep hi (by omega) (by omega) (stH.extracted i) []
      (h.party i hi).extracted_nodup (fun _ => id) (by simp) (by simp) (fun _ => Or.inl)
      (fun _ _ h0 => absurd hr0 h0) (fun _ heq => absurd heq his)
      (fun hs hge => by
        simpa [Ne.symm his] using h.honest_sender_sent hs (by simpa [Ne.symm his] using hge))
    simpa only [stepHonestParty, dsRoundCompute, hr0, hnr, his, ne_eq, not_true_eq_false,
      Nat.not_lt_zero, or_self, ↓reduceIte, Function.update_eq_self] using hbase

@[local simp, local grind =]
private theorem mem_extractNew {inbox : List (SyncSigChain n M)} {ext : List M} {m : M} :
    m ∈ extractNew inbox ext ↔ m ∈ ext ∨ ∃ ch ∈ inbox, ch.msg = m := by
  simp only [extractNew, List.mem_dedup, List.mem_append, List.mem_map]

@[local grind =]
private theorem mem_relayNew {i : Fin n} {inbox : List (SyncSigChain n M)} {ext : List M}
    {ch' : SyncSigChain n M} :
    ch' ∈ relayNew i inbox ext ↔
      ∃ ch ∈ inbox, ch.msg ∉ ext ∧ ch' = { msg := ch.msg, signers := ch.signers ++ [i] } := by
  simp only [relayNew, List.mem_map, List.mem_filter, decide_eq_true_eq]
  grind

private theorem DSInv.stepHonestParty_relay {sender i : Fin n} {t : ℕ} {C : Finset (Fin n)}
    {stH : DSHybridState n M} {stS : SyncSigState n M} (h : DSInv sender t C stH stS) (hi : i ∉ C)
    (hrpos : stS.currentRound ≠ 0) (hrlt : stS.currentRound < t + 1)
    (hnr : stH.nextRound i = stS.currentRound) :
    DSInv sender t C (stepHonestParty sender t i stH stS).1
      (stepHonestParty sender t i stH stS).2 := by
  let inbox := stS.delivered (stS.currentRound - 1) i
  have hbase := h.of_activeRoundStep hi hrlt hnr (extractNew inbox (stH.extracted i))
    (relayNew i inbox (stH.extracted i)) (List.nodup_dedup _) (by grind)
    (fun ch' hch' => by
      obtain ⟨ch, hch, hnotExt, rfl⟩ := mem_relayNew.mp hch'
      have hvalid := h.delivered_valid (stS.currentRound - 1) (by omega) i ch hch
      have hnotIn : i ∉ ch.signers := fun hin =>
        ((SyncSigChain.isValid_iff.mp hvalid).2.2.2 i hin).elim hi fun hs =>
          hnotExt ((h.party i hi).signed_imp_extracted ch.msg hs)
      simp only [SyncSigState.canSendChain, hrpos, ↓reduceIte, decide_eq_true_eq,
        List.getLast?_concat, List.dropLast_concat]
      exact ⟨trivial, hnotIn, hch⟩)
    (by grind)
    (fun m hm => by
      by_cases hmem : m ∈ stH.extracted i
      · exact Or.inl hmem
      · obtain ⟨ch, hch, rfl⟩ := (mem_extractNew.mp hm).resolve_left hmem
        exact Or.inr ⟨⟨ch.msg, ch.signers ++ [i]⟩, mem_relayNew.mpr ⟨ch, hch, hmem, rfl⟩, rfl⟩)
    (by grind)
    (fun hs his ch' hch' => by
      subst his
      obtain ⟨ch, hch, _, rfl⟩ := mem_relayNew.mp hch'
      exact h.honest_sender_only hs ch.msg
        (SyncSigChain.sender_signed_of_isValid (h.delivered_valid _ (by omega) i ch hch) hs))
    (fun hs _ => by
      obtain ⟨m, hm, hms⟩ := h.honest_sender_sent hs (by grind)
      exact ⟨m, hm, mem_update_signed_of_mem hms⟩)
  simpa only [stepHonestParty, dsRoundCompute, hrpos, hrlt, hnr, ne_eq, not_true_eq_false,
    Nat.not_lt.mpr (Nat.le_of_lt hrlt), or_self, ↓reduceIte, inbox] using hbase

private theorem DSInv.stepHonestParty_final {sender i : Fin n} {t : ℕ} {C : Finset (Fin n)}
    {stH : DSHybridState n M} {stS : SyncSigState n M} (h : DSInv sender t C stH stS) (hi : i ∉ C)
    (hr : stS.currentRound = t + 1) (hnr : stH.nextRound i = t + 1) :
    DSInv sender t C (stepHonestParty sender t i stH stS).1
      (stepHonestParty sender t i stH stS).2 := by
  have hpI := h.party i hi
  simp only [stepHonestParty, dsRoundCompute, hr, hnr, ne_eq, not_true_eq_false, Nat.lt_irrefl,
    or_self, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  exact { h with
    party := fun p hp => by
      rcases eq_or_ne i p with rfl | hip
      · exact {
          nextRound_ge := by simp [hr]
          nextRound_le := by simp [hr]
          ready_iff := fun hlt => by omega
          not_ready_outbox := hpI.not_ready_outbox
          extracted_nodup := by simpa [extractNew] using List.nodup_dedup _
          signed_imp_extracted := fun m hm => by simp [hpI.signed_imp_extracted m hm]
          signed_broadcast := hpI.signed_broadcast
          delivered_imp_extracted := fun r hlt ch hch => by
            by_cases hrt : r = t
            · simp only [Function.update_self, mem_extractNew]
              grind
            · simp only [Function.update_self] at hlt ⊢
              exact mem_extractNew.mpr (Or.inl (hpI.delivered_imp_extracted r (by omega) ch hch))
          extracted_origin := fun m hm =>
            (mem_extractNew.mp (by simpa using hm)).elim
              (fun hold => (hpI.extracted_origin m hold).elim Or.inl fun ⟨heq, _⟩ => by omega)
              (fun ⟨ch, hch, he⟩ => Or.inr ⟨by simp, ch, hch, he⟩) }
      · exact (h.party p hp).frame rfl rfl (Function.update_of_ne hip.symm ..)
          (Function.update_of_ne hip.symm ..) rfl rfl rfl
    honest_sender_sent := fun hs _ => h.honest_sender_sent hs (by grind) }

/-- Executing `stepHonestParty` for any honest party `i ∉ C` preserves `DSInv`. -/
theorem DSInv.stepHonestParty {sender i : Fin n} {t : ℕ} {C : Finset (Fin n)}
    {stH : DSHybridState n M} {stS : SyncSigState n M} (h : DSInv sender t C stH stS) (hi : i ∉ C) :
    DSInv sender t C (stepHonestParty sender t i stH stS).1
      (stepHonestParty sender t i stH stS).2 := by
  by_cases hnr : stH.nextRound i = stS.currentRound
  · by_cases hr0 : stS.currentRound = 0
    · exact h.stepHonestParty_round0 hi hr0 (hnr.trans hr0)
    · by_cases hrlt : stS.currentRound < t + 1
      · exact h.stepHonestParty_relay hi hr0 hrlt hnr
      · have hreq : stS.currentRound = t + 1 := by grind
        exact h.stepHonestParty_final hi hreq (hnr.trans hreq)
  · rw [stepHonestParty_of_noop sender i t stH stS (Or.inl hnr)]
    exact h

private theorem DSInv.onBackdoor_advanceRound {sender : Fin n} {t : ℕ} {C : Finset (Fin n)}
    {stH : DSHybridState n M} {stS : SyncSigState n M} (h : DSInv sender t C stH stS) :
    DSInv sender t C stH (stS.onBackdoor sender (t + 1) .advanceRound).2 := by
  dsimp only [SyncSigState.onBackdoor]
  split_ifs with hc
  · obtain ⟨hrlt, hall⟩ := hc
    have hnr_eq : ∀ i, i ∉ C → stH.nextRound i = stS.currentRound + 1 := fun i hi =>
      ((h.party i hi).ready_iff hrlt).mp (hall i (h.corrupt_eq ▸ hi))
    dsimp only
    exact { h with
      round_le := hrlt
      party := fun p hp =>
        { nextRound_ge := by simp [hnr_eq p hp]
          nextRound_le := by simp [hnr_eq p hp]
          ready_iff := fun _ => by simp [hnr_eq p hp]
          not_ready_outbox := fun _ => rfl
          extracted_nodup := (h.party p hp).extracted_nodup
          signed_imp_extracted := (h.party p hp).signed_imp_extracted
          signed_broadcast := fun m hm => Or.inl <|
            (h.party p hp).signed_broadcast m hm |>.elim
              (fun ⟨r, hlt, hdel⟩ => ⟨r, Nat.lt_succ_of_lt hlt, fun j => by
                simpa [Nat.ne_of_lt hlt] using hdel j⟩)
              (fun ⟨_, ch, hch, hmsg⟩ => ⟨stS.currentRound, Nat.lt_succ_self _, fun j =>
                ⟨ch, by
                  simp only [Function.update_self, List.mem_append, h.corrupt_eq,
                    mem_honestOutboxChains_iff]
                  exact Or.inl ⟨p, hp, hch⟩, hmsg⟩⟩)
          delivered_imp_extracted := fun r hlt ch hch => by
            have hnp := hnr_eq p hp
            exact (h.party p hp).delivered_imp_extracted r (by omega) ch
              (by simpa [show r ≠ stS.currentRound by omega] using hch)
          extracted_origin := fun m hm =>
            ((h.party p hp).extracted_origin m hm).elim Or.inl fun ⟨heq, _⟩ =>
              absurd (heq.symm.trans (hnr_eq p hp)) (by omega) }
      outbox_valid := fun _ _ h => nomatch h
      injected_valid := fun _ _ h => nomatch h
      delivered_valid := fun r hlt j ch hch => by
        dsimp only at hlt hch
        by_cases hreq : r = stS.currentRound
        · subst hreq
          simp only [Function.update_self, List.mem_append, h.corrupt_eq,
            mem_honestOutboxChains_iff] at hch
          exact hch.elim (fun ⟨p, _, hp⟩ => h.outbox_valid p ch hp) (h.injected_valid j ch)
        · exact h.delivered_valid r (by omega) j ch (by simpa [hreq] using hch) }
  · exact h

/-- Any adversary query on `fsyncSig`'s routed network port preserves `DSInv`. -/
theorem DSInv.stepRouted {sender : Fin n} {t : ℕ} {C : Finset (Fin n)}
    {stH : DSHybridState n M} {stS : SyncSigState n M} (h : DSInv sender t C stH stS)
    (q : RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M)) :
    DSInv sender t C stH (stS.stepRouted sender (t + 1) C q).2 := by
  rcases q with ⟨i, x⟩ | bq
  · simp only [SyncSigState.stepRouted_inl]
    split_ifs with hi
    · cases x <;> simpa [SyncSigState.onInput, h.corrupt_eq ▸ hi] using h
    · exact h
  · simp only [SyncSigState.stepRouted_inr]
    cases bq with
    | inspectParty _ => exact h
    | inject recipient ch =>
      dsimp only [SyncSigState.onBackdoor]
      split_ifs with hc
      · dsimp only
        exact { h with
          party := fun p hp => (h.party p hp).frame rfl rfl rfl rfl rfl rfl rfl
          injected_valid := fun j ch' hch' => by
            dsimp only at hch' ⊢
            rcases eq_or_ne j recipient with rfl | hj
            · rcases List.mem_cons.mp (by simpa using hch') with rfl | hmem
              · exact h.corrupt_eq ▸ hc.2.2
              · exact h.injected_valid j ch' hmem
            · exact h.injected_valid j ch' (by simpa [hj] using hch') }
      · exact h
    | advanceRound => exact h.onBackdoor_advanceRound

/-! ### Invariant consequences: validity and agreement -/

private theorem DSInv.extracted_of_honestSigned {sender i p : Fin n} {t : ℕ} {C : Finset (Fin n)}
    {stH : DSHybridState n M} {stS : SyncSigState n M} (h : DSInv sender t C stH stS)
    (hi : i ∉ C) (hpC : p ∉ C) (hnr : stH.nextRound i = t + 2) {m : M} (hpS : m ∈ stS.signed p) :
    m ∈ stH.extracted i := by
  have hround : stS.currentRound = t + 1 := by grind
  rcases (h.party p hpC).signed_broadcast m hpS with ⟨r, hlt, hdel⟩ | ⟨hlt, _⟩
  · obtain ⟨ch, hch, rfl⟩ := hdel i
    exact (h.party i hi).delivered_imp_extracted r (by omega) ch hch
  · omega

/-- Consequence of `DSInv` (honest sender): whenever `sender ∉ C` and honest party `i ∉ C` has
decided (`stH.decided t i = some out`), `sender` must have recorded some `m` and `out = some m`. -/
theorem DSInv.validity_exists {sender i : Fin n} {t : ℕ} {C : Finset (Fin n)}
    {stH : DSHybridState n M} {stS : SyncSigState n M} (h : DSInv sender t C stH stS)
    (hs : sender ∉ C) (hi : i ∉ C) {out : Option M} (hdec : stH.decided t i = some out) :
    ∃ m, stH.senderInput = some m ∧ out = some m := by
  obtain ⟨hnr, rfl⟩ := (decided_eq_some_iff t stH i).mp hdec
  have hround : stS.currentRound = t + 1 := by grind
  obtain ⟨m₀, hinp, hss⟩ := h.honest_sender_sent hs (by grind)
  have hdeliv : ∀ r < t + 1, ∀ ch ∈ stS.delivered r i, ch.msg = m₀ := fun r hlt ch hch =>
    Option.some.inj <| (h.honest_sender_only hs ch.msg <|
      SyncSigChain.sender_signed_of_isValid (h.delivered_valid r (by omega) i ch hch) hs).symm.trans
      hinp
  refine ⟨m₀, hinp, decideSingleton_eq_some_of_iff (h.party i hi).extracted_nodup fun m =>
    ⟨fun hm => ?_, fun heq => heq ▸ h.extracted_of_honestSigned hi hs hnr hss⟩⟩
  rcases (h.party i hi).extracted_origin m hm with hsi | ⟨_, ch, hch, rfl⟩
  · rcases (h.party i hi).signed_broadcast m hsi with ⟨r, hlt, hdel⟩ | ⟨hlt, _⟩
    · obtain ⟨ch, hch, rfl⟩ := hdel i
      exact hdeliv r (by omega) ch hch
    · omega
  · exact hdeliv t (Nat.lt_succ_self t) ch hch

/-- Consequence of `DSInv` (honest sender with known input): if `sender ∉ C`,
`stH.senderInput = some m`, and `stH.decided t i = some out`, then `out = some m`. -/
theorem DSInv.validity {sender i : Fin n} {t : ℕ} {C : Finset (Fin n)}
    {stH : DSHybridState n M} {stS : SyncSigState n M} (h : DSInv sender t C stH stS)
    (hs : sender ∉ C) (hi : i ∉ C) {m : M} (hinp : stH.senderInput = some m)
    {out : Option M} (hdec : stH.decided t i = some out) :
    out = some m := by
  obtain ⟨m', hinp', hout⟩ := h.validity_exists hs hi hdec
  rw [hout, Option.some.inj (hinp'.symm.trans hinp)]

private theorem DSInv.extracted_iff_honestSigned {sender i : Fin n} {t : ℕ} {C : Finset (Fin n)}
    {stH : DSHybridState n M} {stS : SyncSigState n M} (h : DSInv sender t C stH stS)
    (hC : C.card ≤ t) (hi : i ∉ C) (hnr : stH.nextRound i = t + 2) (m : M) :
    m ∈ stH.extracted i ↔ ∃ p : Fin n, p ∉ C ∧ m ∈ stS.signed p := by
  have hround : stS.currentRound = t + 1 := by grind
  constructor
  · intro hm
    rcases (h.party i hi).extracted_origin m hm with hsi | ⟨_, ch, hch, rfl⟩
    · exact ⟨i, hi, hsi⟩
    · obtain ⟨p, _, hpC, hpS⟩ :=
        SyncSigChain.exists_honest_signer_of_card_le (h.delivered_valid t (by omega) i ch hch) hC
      exact ⟨p, hpC, hpS⟩
  · rintro ⟨p, hpC, hpS⟩
    exact h.extracted_of_honestSigned hi hpC hnr hpS

/-- Consequence of `DSInv` (agreement): when `C.card ≤ t`, any two finalized honest parties
`i ∉ C` and `j ∉ C` agree on the same decision `out₁ = out₂`. -/
theorem DSInv.agreement {sender i j : Fin n} {t : ℕ} {C : Finset (Fin n)}
    {stH : DSHybridState n M} {stS : SyncSigState n M} (h : DSInv sender t C stH stS)
    (hC : C.card ≤ t) (hi : i ∉ C) (hj : j ∉ C) {out₁ out₂ : Option M}
    (hdec₁ : stH.decided t i = some out₁) (hdec₂ : stH.decided t j = some out₂) :
    out₁ = out₂ := by
  obtain ⟨hnr₁, rfl⟩ := (decided_eq_some_iff t stH i).mp hdec₁
  obtain ⟨hnr₂, rfl⟩ := (decided_eq_some_iff t stH j).mp hdec₂
  have hiff : ∀ m, m ∈ stH.extracted i ↔ m ∈ stH.extracted j := fun m =>
    (h.extracted_iff_honestSigned hC hi hnr₁ m).trans
      (h.extracted_iff_honestSigned hC hj hnr₂ m).symm
  exact decideSingleton_eq_of_mem_iff (h.party i hi).extracted_nodup
    (h.party j hj).extracted_nodup hiff

/-! ### Call budgets -/

/-- Every activation of `dsHybrid` makes at most `2` subroutine calls. -/
theorem dsHybrid_polyBounded (n : ℕ) (sender : Fin n) (t : ℕ) (M : Type) [DecidableEq M] :
    (dsHybrid n sender t M).PolyBounded 2 := fun κ C => by
  rw [Polynomial.eval_ofNat]
  refine ⟨.pure _ 2, fun q stH => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨⟨i⟩⟩
  · dsimp only [dsHybrid]
    split_ifs <;> first | exact .pure _ 2 | (cases x <;> exact .pure _ 2)
  · dsimp only [dsHybrid]
    split_ifs
    · exact .pure _ 2
    · refine .liftBind _ _ 1 fun r => ?_
      match r with
      | some (.inbox r inbox) =>
        dsimp only
        cases (dsRoundCompute sender t i r inbox stH).2 with
        | none => exact .pure _ 1
        | some _ => exact .liftBind _ _ 0 fun _ => .pure _ 0
      | none | some .ack => exact .pure _ 1

/-- `dsProtocol` has constant polynomial call budget `3`. -/
theorem dsProtocol_polyBounded (n : ℕ) (sender : Fin n) (t : ℕ) (M : Type) [DecidableEq M] :
    (dsProtocol n sender t M).PolyBounded 3 :=
  (compose_polyBounded (dsHybrid_polyBounded n sender t M)
    (fsyncSig_polyBounded n sender (t + 1) M)).mono fun κ => by simp

/-! ### Closed single-step evaluation of `corruptRouter C (dsProtocol ...)` -/

/-- Closed evaluation of `corruptRouter C (dsProtocol ...)` on an environment party query
`.inl (i, x)` (for any `i : Fin n`). -/
theorem closeEval_real_party (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (x : BroadcastInput M) (stH : DSHybridState n M) (stS : SyncSigState n M) :
    Machine.closeEval (((corruptRouter C (dsProtocol n sender t M κ C)).handle
      (.inl (i, x))).run (stH, stS)) =
      if i ∈ C then PMF.pure (none, (stH, stS))
      else PMF.pure (match x with
        | .broadcast m => (none, (stH.recordSenderInput sender i m, stS))
        | .poll => ((stH.decided t i).map .delivered, (stH, stS))) := by
  dsimp only [dsProtocol]
  cases x <;> exact closeEval_corruptRouter_compose_party_pure (dsHybrid n sender t M)
    (fsyncSig n sender (t + 1) M).toProtocol κ C i _ stH _ stS _ fun hi => by
      simp [dsHybrid, StateT.run, hi]

/-- Closed evaluation of `corruptRouter C (dsProtocol ...)` on an adversary-routed party query
`.inr (.inl (i, x))` always returns `.inl none` without changing state. -/
theorem closeEval_real_routed_party (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (x : BroadcastInput M) (stH : DSHybridState n M) (stS : SyncSigState n M) :
    Machine.closeEval (((corruptRouter C (dsProtocol n sender t M κ C)).handle
      (.inr (.inl (i, x)))).run (stH, stS)) = PMF.pure (.inl none, (stH, stS)) := by
  dsimp only [dsProtocol]
  exact closeEval_corruptRouter_compose_routed_party (dsHybrid n sender t M)
    (fsyncSig n sender (t + 1) M).toProtocol κ C i x stH stS fun hi => by
      simp [dsHybrid, StateT.run, hi]

/-- Closed evaluation of `corruptRouter C (dsProtocol ...)` on `stepParty i` (for any `i : Fin n`):
a no-op when `i ∈ C`, and the pure step `stepHonestParty` when `i ∉ C`. -/
theorem closeEval_real_stepParty (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (stH : DSHybridState n M) (stS : SyncSigState n M) :
    Machine.closeEval (((corruptRouter C (dsProtocol n sender t M κ C)).handle
      (.inr (.inr (.inl (.stepParty i))))).run (stH, stS)) =
      PMF.pure (.inr (.inl .ack),
        if i ∈ C then (stH, stS) else stepHonestParty sender t i stH stS) := by
  dsimp only [dsProtocol]
  refine (closeEval_corruptRouter_compose_hybridNet_pure (dsHybrid n sender t M)
    (fsyncSig n sender (t + 1) M).toProtocol κ C (.stepParty i) stH
    (if i ∈ C then stH else (stepHonestParty sender t i stH stS).1) stS
    (if i ∈ C then stS else (stepHonestParty sender t i stH stS).2) .ack ?_).trans
    (by by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] <;> rfl)
  by_cases hi : i ∈ C
  · uc_norm [dsHybrid, StateT.run, hi]
  · simp only [dsHybrid, StateT.run, hi, ↓reduceIte]
    refine (runFrom_liftParty_bind_of_pure _ _
      (runFrom_corruptRouter_toProtocol_queryParty_pure (fsyncSig n sender (t + 1) M) κ C
        hi _ _ _ rfl)).trans ?_
    dsimp only [stepHonestParty]
    cases (dsRoundCompute sender t i stS.currentRound
        (if stS.currentRound = 0 then [] else stS.delivered (stS.currentRound - 1) i) stH).2 with
    | none => uc_norm
    | some chains =>
      refine (runFrom_liftParty_bind_of_pure _ _
        (runFrom_corruptRouter_toProtocol_queryParty_pure (fsyncSig n sender (t + 1) M) κ C
          hi (.sendRound stS.currentRound chains) stS
          (stS.onInput sender (t + 1) i (.sendRound stS.currentRound chains)) rfl)).trans ?_
      uc_norm

/-- Closed evaluation of `corruptRouter C (dsProtocol ...)` on a direct `fsyncSig` routed-network
query `subQ` equals `SyncSigState.stepRouted`. -/
theorem closeEval_real_syncSig (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
    (stH : DSHybridState n M) (stS : SyncSigState n M) :
    Machine.closeEval (((corruptRouter C (dsProtocol n sender t M κ C)).handle
      (.inr (.inr (.inr subQ)))).run (stH, stS)) =
      PMF.pure (.inr (.inr (stS.stepRouted sender (t + 1) C subQ).1),
        (stH, (stS.stepRouted sender (t + 1) C subQ).2)) := by
  dsimp only [dsProtocol]
  exact closeEval_corruptRouter_compose_subNet_routedPure (dsHybrid n sender t M)
    (fsyncSig n sender (t + 1) M) κ C _ _ (fun _ _ _ => rfl) (fun _ _ => rfl) subQ stH stS

/-! ### Reachable-state agreement and validity of `dsProtocol` -/

/-- Reflexive, transitive multi-step invariant relation for `corruptRouter C (dsProtocol ...)`. -/
private structure DSRunRel (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (a b : DSHybridState n M × SyncSigState n M) : Prop where
  inv : DSInv sender t C a.1 a.2 → DSInv sender t C b.1 b.2
  input_mono : ∀ m, a.1.senderInput = some m → b.1.senderInput = some m
  decided_mono : ∀ i, i ∉ C → ∀ out, a.1.decided t i = some out → b.1.decided t i = some out

private theorem DSRunRel.refl {sender : Fin n} {t : ℕ} {C : Finset (Fin n)}
    {a : DSHybridState n M × SyncSigState n M} : DSRunRel sender t C a a :=
  ⟨id, fun _ h => h, fun _ _ _ h => h⟩

private theorem dsRunRel_stepHonest {sender i : Fin n} {t : ℕ} {C : Finset (Fin n)}
    (hi : i ∉ C) (stH : DSHybridState n M) (stS : SyncSigState n M) :
    DSRunRel sender t C (stH, stS) (stepHonestParty sender t i stH stS) := by
  refine ⟨fun h => h.stepHonestParty hi, by grind, fun p hp out hdec => ?_⟩
  rcases eq_or_ne p i with rfl | hpi
  · rw [stepHonestParty_of_noop sender p t stH stS (by grind)]
    exact hdec
  · grind

private theorem dsRunRel_of_mem_support_runFrom {α : Type} (sender : Fin n) (t κ : ℕ)
    (C : Finset (Fin n)) (prog : ProbOracleComp (DSExecSpec n M) α)
    (s : DSHybridState n M × SyncSigState n M)
    {x : α × (corruptRouter C (dsProtocol n sender t M κ C)).State}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C (dsProtocol n sender t M κ C)).runFrom prog s)).support) :
    DSRunRel sender t C s x.2 := by
  refine Machine.mem_support_closeEval_runFrom_invariant
    (corruptRouter C (dsProtocol n sender t M κ C)) (fun _ => True) (DSRunRel sender t C)
    (fun _ => DSRunRel.refl)
    (fun h₁ h₂ => ⟨h₂.inv ∘ h₁.inv, fun m hm => h₂.input_mono m (h₁.input_mono m hm),
      fun i hi out h => h₂.decided_mono i hi out (h₁.decided_mono i hi out h)⟩)
    prog (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) prog) s hx ?_
  intro q s' y _ hy
  rcases s' with ⟨stH', stS'⟩
  rcases q with ⟨i, inp⟩ | ⟨i, inp⟩ | ⟨⟨i⟩⟩ | subQ
  · have hy' := closeEval_real_party sender t κ C i inp stH' stS' ▸ hy
    split_ifs at hy' with hi
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy'
      exact DSRunRel.refl
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy'
      cases inp with
      | broadcast m =>
        refine ⟨fun h => h.recordSenderInput m,
          fun m' hm' => by
            dsimp only at hm'
            simp [DSHybridState.recordSenderInput, hm'],
          fun p _ out h => by
            by_cases hc : i = sender ∧ stH'.senderInput = none <;>
              simpa [DSHybridState.recordSenderInput, hc, DSHybridState.decided] using h⟩
      | poll => exact DSRunRel.refl
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp
      (closeEval_real_routed_party sender t κ C i inp stH' stS' ▸ hy)
    exact DSRunRel.refl
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp
      (closeEval_real_stepParty sender t κ C i stH' stS' ▸ hy)
    split_ifs with hi
    · exact DSRunRel.refl
    · exact dsRunRel_stepHonest hi stH' stS'
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp
      (closeEval_real_syncSig sender t κ C subQ stH' stS' ▸ hy)
    exact ⟨fun h => h.stepRouted subQ, fun _ h => h, fun _ _ _ h => h⟩

/-- Every state reachable from a `DSInv` state (and in particular from the initial state of
`dsProtocol`) via `corruptRouter C (dsProtocol ...)` satisfies `DSInv`. -/
theorem dsInv_of_mem_support_runFrom {α : Type} (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (DSExecSpec n M) α) {stH : DSHybridState n M} {stS : SyncSigState n M}
    (h : DSInv sender t C stH stS) {a : α} {stH' : DSHybridState n M} {stS' : SyncSigState n M}
    (hx : (a, stH', stS') ∈ (Machine.closeEval
      ((corruptRouter C (dsProtocol n sender t M κ C)).runFrom prog (stH, stS))).support) :
    DSInv sender t C stH' stS' :=
  (dsRunRel_of_mem_support_runFrom sender t κ C prog (stH, stS) hx).inv h

/-- Reachable-state agreement for the uncapped `fsyncSig`-hybrid UC adaptation of
`[DolevStrong1983]` (§4, Theorem 3, pp. 662–663), an intermediate step toward UC realization of
`fbc` (`#8377`) in this library's call-bounded UC model (`#6043`, omitting Theorem 3's two-value
relay cap and `O(n²)` communication bound): for every static corruption set `C` with `C.card ≤ t`
(including `sender ∈ C` and dishonest majorities up to `t = n - 1`), along any execution starting
from the initial state of `dsProtocol n sender t M`, any two honest parties `i ∉ C` and `j ∉ C`
that output `some out₁` and `some out₂` on `poll` (at the same or different times) receive
`out₁ = out₂`. -/
theorem dsProtocol_agreement {α β : Type} (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (hC : C.card ≤ t) (prog₁ : ProbOracleComp (DSExecSpec n M) α)
    (prog₂ : ProbOracleComp (DSExecSpec n M) β)
    {a₁ : α} {stH₁ : DSHybridState n M} {stS₁ : SyncSigState n M}
    (hx₁ : (a₁, stH₁, stS₁) ∈ (Machine.closeEval
      ((corruptRouter C (dsProtocol n sender t M κ C)).runFrom prog₁
        (({} : DSHybridState n M), { corrupt := C }))).support)
    {a₂ : β} {stH₂ : DSHybridState n M} {stS₂ : SyncSigState n M}
    (hx₂ : (a₂, stH₂, stS₂) ∈ (Machine.closeEval
      ((corruptRouter C (dsProtocol n sender t M κ C)).runFrom prog₂ (stH₁, stS₁))).support)
    {i j : Fin n} (hi : i ∉ C) (hj : j ∉ C) {out₁ out₂ : BroadcastOutput M}
    (h₁ : (stH₁.decided t i).map .delivered = some out₁)
    (h₂ : (stH₂.decided t j).map .delivered = some out₂) :
    out₁ = out₂ := by
  have hinv₁ := dsInv_of_mem_support_runFrom sender t κ C prog₁ (DSInv.init sender t C) hx₁
  have hrel₂ := dsRunRel_of_mem_support_runFrom sender t κ C prog₂ (stH₁, stS₁) hx₂
  obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
  rw [(hrel₂.inv hinv₁).agreement hC hi hj (hrel₂.decided_mono i hi v₁ hv₁) hv₂]

/-- Reachable-state validity from initialization for the uncapped `fsyncSig`-hybrid UC adaptation
of `[DolevStrong1983]` (§4, Theorem 3, pp. 662–663; intermediate step toward `#8377` in the
call-bounded UC model `#6043`, omitting Theorem 3's two-value relay cap and `O(n²)` communication
bound): when `sender ∉ C`, starting from the initial state of `dsProtocol`, any honest party
`i ∉ C` that outputs `some out` on `poll` outputs `.delivered (some m)` for the sender's recorded
input `stH'.senderInput = some m`. -/
theorem dsProtocol_validity_of_init {α : Type} (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (hs : sender ∉ C) (prog : ProbOracleComp (DSExecSpec n M) α)
    {a : α} {stH' : DSHybridState n M} {stS' : SyncSigState n M}
    (hx : (a, stH', stS') ∈ (Machine.closeEval
      ((corruptRouter C (dsProtocol n sender t M κ C)).runFrom prog
        (({} : DSHybridState n M), { corrupt := C }))).support)
    {i : Fin n} (hi : i ∉ C) {out : BroadcastOutput M}
    (hpoll : (stH'.decided t i).map .delivered = some out) :
    ∃ m, stH'.senderInput = some m ∧ out = .delivered (some m) := by
  have hinv := dsInv_of_mem_support_runFrom sender t κ C prog (DSInv.init sender t C) hx
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hpoll
  obtain ⟨m, hm, rfl⟩ := hinv.validity_exists hs hi hv
  exact ⟨m, hm, rfl⟩

/-- Reachable-state validity after sender submission for the uncapped `fsyncSig`-hybrid UC
adaptation of `[DolevStrong1983]` (§4, Theorem 3, pp. 662–663; intermediate step toward `#8377` in
`#6043`): when `sender ∉ C`, if `sender` submits `m` from the initial state and then any program
`prog` runs to `(stH', stS')`, every honest party `i ∉ C` that outputs `some out` on `poll`
receives `.delivered (some m)`. -/
theorem dsProtocol_validity {α : Type} (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (hs : sender ∉ C) (m : M) (prog : ProbOracleComp (DSExecSpec n M) α)
    {a : α} {stH' : DSHybridState n M} {stS' : SyncSigState n M}
    (hx : (a, stH', stS') ∈ (Machine.closeEval
      ((corruptRouter C (dsProtocol n sender t M κ C)).runFrom prog
        ((({} : DSHybridState n M).recordSenderInput sender sender m), { corrupt := C }))).support)
    {i : Fin n} (hi : i ∉ C) {out : BroadcastOutput M}
    (hpoll : (stH'.decided t i).map .delivered = some out) :
    out = .delivered (some m) := by
  have hrel := dsRunRel_of_mem_support_runFrom sender t κ C prog _ hx
  have hinv := hrel.inv ((DSInv.init sender t C).recordSenderInput m)
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hpoll
  have hinp : stH'.senderInput = some m :=
    hrel.input_mono m (by simp [DSHybridState.recordSenderInput])
  rw [hinv.validity hs hi hinp hv]

/-! ### Honest-execution completeness witness -/

private theorem closeEval_runFrom_bind_pure {α β : Type} {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (p : ProbOracleComp E α) (k : α → ProbOracleComp E β)
    (s s' : M.State) (a : α)
    (hp : Machine.closeEval (M.runFrom p s) = PMF.pure (a, s')) :
    Machine.closeEval (M.runFrom (p >>= k) s) = Machine.closeEval (M.runFrom (k a) s') := by
  rw [Machine.closeEval_runFrom_bind, hp, PMF.pure_bind]

private theorem closeEval_stepPartiesProg (sender : Fin n) (t κ : ℕ) (ps : List (Fin n))
    (hnodup : ps.Nodup) (stH : DSHybridState n M) (stS : SyncSigState n M)
    (hinv : DSInv sender t ∅ stH stS) (hinp : stH.senderInput.isSome)
    (hnr : ∀ i ∈ ps, stH.nextRound i = stS.currentRound) :
    ∃ (stH' : DSHybridState n M) (stS' : SyncSigState n M),
      Machine.closeEval
        ((corruptRouter ∅ (dsProtocol n sender t M κ ∅)).runFrom (stepPartiesProg ps)
          (stH, stS)) = PMF.pure ((), (stH', stS')) ∧
      DSInv sender t ∅ stH' stS' ∧ stS'.currentRound = stS.currentRound ∧
      stH'.senderInput = stH.senderInput ∧
      (∀ i ∈ ps, stH'.nextRound i = stS.currentRound + 1) ∧
      (∀ i ∉ ps, stH'.nextRound i = stH.nextRound i) := by
  induction ps generalizing stH stS with
  | nil =>
    exact ⟨stH, stS, by uc_norm [stepPartiesProg],
      hinv, rfl, rfl, fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl⟩
  | cons i rest ih =>
    obtain ⟨hni, hnrRest⟩ := List.nodup_cons.mp hnodup
    set res := stepHonestParty sender t i stH stS
    have hhi : i ∉ (∅ : Finset (Fin n)) := Finset.notMem_empty i
    have hnr_i := hnr i (List.mem_cons_self ..)
    obtain ⟨stH', stS', heval, hinv', hcr', hsub', hin', hout'⟩ :=
      ih hnrRest res.1 res.2 (hinv.stepHonestParty hhi) (by simpa [res] using hinp) (by grind)
    refine ⟨stH', stS', ?_, hinv', by grind, by grind, ?_, by grind⟩
    · exact (Machine.closeEval_runFrom_query_pure _ _ _ (.inr (.inl .ack)) res _
        ((closeEval_real_stepParty sender t κ ∅ i stH stS).trans
          (congrArg (fun p => PMF.pure (Sum.inr (Sum.inl DSNetR.ack), p))
            (ite_eq_right_iff.mpr fun h => absurd h hhi)))).trans heval
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpr <;> grind

private theorem closeEval_runRoundsProg (sender : Fin n) (t κ : ℕ) :
    ∀ (k : ℕ) (stH : DSHybridState n M) (stS : SyncSigState n M),
    DSInv sender t ∅ stH stS → stH.senderInput.isSome → stS.currentRound + k ≤ t + 1 →
    (∀ i : Fin n, stH.nextRound i = stS.currentRound) →
    ∃ (stH' : DSHybridState n M) (stS' : SyncSigState n M),
      Machine.closeEval
        ((corruptRouter ∅ (dsProtocol n sender t M κ ∅)).runFrom (runRoundsProg k)
          (stH, stS)) = PMF.pure ((), (stH', stS')) ∧
      DSInv sender t ∅ stH' stS' ∧ stS'.currentRound = stS.currentRound + k ∧
      stH'.senderInput = stH.senderInput ∧ (∀ i : Fin n, stH'.nextRound i = stS.currentRound + k)
  | 0, stH, stS, hinv, _, _, hnr =>
    ⟨stH, stS, by uc_norm [runRoundsProg], hinv, rfl, rfl, hnr⟩
  | k + 1, stH, stS, hinv, hinp, hle, hnr => by
    obtain ⟨stH₁, stS₁, heval₁, hinv₁, hcr₁, hsub₁, hnr₁, _⟩ :=
      closeEval_stepPartiesProg sender t κ (List.finRange n) (List.nodup_finRange n) stH stS
        hinv hinp fun i _ => hnr i
    have hall : ∀ i : Fin n, i ∉ stS₁.corrupt → stS₁.ready i = true := fun i hi =>
      ((hinv₁.party i (hinv₁.corrupt_eq ▸ hi)).ready_iff (by omega)).mpr
        (by rw [hnr₁ i (List.mem_finRange i), hcr₁])
    set stS₂ := (stS₁.stepRouted sender (t + 1) ∅ (.inr .advanceRound)).2
    have hcr₂ : stS₂.currentRound = stS.currentRound + 1 := by
      simp only [stS₂, SyncSigState.stepRouted_inr, SyncSigState.onBackdoor]
      split_ifs with hc
      · exact congrArg (· + 1) hcr₁
      · exact absurd ⟨by omega, hall⟩ hc
    obtain ⟨stH', stS', heval₂, hinv', hcr', hsub', hnr'⟩ :=
      closeEval_runRoundsProg sender t κ k stH₁ stS₂ (hinv₁.stepRouted (.inr .advanceRound))
        (hsub₁ ▸ hinp) (by omega) fun i => by rw [hnr₁ i (List.mem_finRange i), hcr₂]
    refine ⟨stH', stS', ?_, hinv', by omega, hsub'.trans hsub₁, by grind⟩
    exact (closeEval_runFrom_bind_pure _ _ _ _ _ _ heval₁).trans
      ((Machine.closeEval_runFrom_query_pure _ _ _ _ _ _
        (closeEval_real_syncSig sender t κ ∅ (.inr .advanceRound) stH₁ stS₁)).trans heval₂)

private theorem closeEval_checkAllDeliveredProg (sender : Fin n) (t κ : ℕ) (m : M)
    (ps : List (Fin n)) (stH : DSHybridState n M) (stS : SyncSigState n M)
    (hdec : ∀ i ∈ ps, stH.decided t i = some (some m)) :
    Machine.closeEval
      ((corruptRouter ∅ (dsProtocol n sender t M κ ∅)).runFrom (checkAllDeliveredProg m ps)
        (stH, stS)) = PMF.pure (true, (stH, stS)) := by
  induction ps with
  | nil => uc_norm [checkAllDeliveredProg]
  | cons i rest ih =>
    have hstep : Machine.closeEval
        (((corruptRouter ∅ (dsProtocol n sender t M κ ∅)).handle (.inl (i, .poll))).run
          (stH, stS)) = PMF.pure (some (.delivered (some m)), (stH, stS)) := by
      refine (closeEval_real_party sender t κ ∅ i .poll stH stS).trans ?_
      simp only [Finset.notMem_empty, ↓reduceIte, hdec i (List.mem_cons_self ..), Option.map_some]
      rfl
    refine (Machine.closeEval_runFrom_query_pure _ _ _ (some (.delivered (some m))) (stH, stS) _
      hstep).trans ((closeEval_runFrom_bind_pure _ _ _ _ (stH, stS) true
        (ih fun p hp => hdec p (List.mem_cons_of_mem i hp))).trans ?_)
    uc_norm
    simp only [decide_true, Bool.and_self]
    rfl

/-- **Honest completeness of `dsProtocol`:** with no corruptions (`C = ∅`), executing
`honestBroadcastEnv n sender t M m` against `dsProtocol n sender t M` and `dummyAdversary` outputs
`PMF.pure true` — every party receives `some (.delivered (some m))`. -/
theorem eval_exec_dolevStrong_honest_complete (sender : Fin n) (t : ℕ) (m : M) (κ : ℕ)
    (z : List Bool) :
    (exec (dsProtocol n sender t M) (dummyAdversary n _ _) ∅
      (honestBroadcastEnv n sender t M m) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  set stH₀ : DSHybridState n M := ({} : DSHybridState n M).recordSenderInput sender sender m
  set stS₀ : SyncSigState n M := { corrupt := ∅ }
  have hsub₀ : stH₀.senderInput = some m := by simp [stH₀, DSHybridState.recordSenderInput]
  obtain ⟨stH₁, stS₁, heval₁, hinv₁, hcr₁, hsub₁, hnr₁⟩ :=
    closeEval_runRoundsProg sender t κ (t + 1) stH₀ stS₀
      ((DSInv.init sender t ∅).recordSenderInput m)
      (by simp [hsub₀]) (by simp [stS₀])
      (fun i => by simp [stH₀, stS₀, DSHybridState.recordSenderInput])
  obtain ⟨stH₂, stS₂, heval₂, hinv₂, _, hsub₂, hnr₂, _⟩ :=
    closeEval_stepPartiesProg sender t κ (List.finRange n) (List.nodup_finRange n) stH₁ stS₁
      hinv₁ (by simp [hsub₁, hsub₀]) fun i _ => by rw [hnr₁ i, hcr₁]
  have hdec : ∀ i ∈ List.finRange n, stH₂.decided t i = some (some m) := fun i hi => by
    have hdecEq : stH₂.decided t i = some (decideSingleton (stH₂.extracted i)) := by
      have := hnr₂ i hi
      grind
    rw [hdecEq, hinv₂.validity (Finset.notMem_empty sender) (Finset.notMem_empty i)
      (hsub₂.trans (hsub₁.trans hsub₀)) hdecEq]
  have hinit : (corruptRouter ∅ (dsProtocol n sender t M κ ∅)).init.eval = PMF.pure ({}, stS₀) := by
    simp only [corruptRouter, dsProtocol, compose, Machine.comp, hybridWrap, dsHybrid,
      fsyncSig, IdealFunctionality.toProtocol, pure_bind, ProbComp.eval_pure]
    rfl
  rw [Machine.eval_run_of_init_pure _ _ hinit]
  have hrun : Machine.closeEval ((corruptRouter ∅ (dsProtocol n sender t M κ ∅)).runFrom
      (honestBroadcastEnv n sender t M m κ z) ({}, stS₀)) = PMF.pure (true, (stH₂, stS₂)) :=
    (Machine.closeEval_runFrom_query_pure _ _ _ none (stH₀, stS₀) _
      ((closeEval_real_party sender t κ ∅ sender (.broadcast m) {} stS₀).trans
        (ite_eq_right_iff.mpr fun h => absurd h (Finset.notMem_empty sender)))).trans
      ((closeEval_runFrom_bind_pure _ _ _ _ _ _ heval₁).trans
        ((closeEval_runFrom_bind_pure _ _ _ _ _ _ heval₂).trans
          (closeEval_checkAllDeliveredProg sender t κ m (List.finRange n) stH₂ stS₂ hdec)))
  exact (congrArg (PMF.map Prod.fst) hrun).trans (PMF.pure_map ..)

end Theory

end Cslib.Crypto.Protocols.UC.DolevStrong
