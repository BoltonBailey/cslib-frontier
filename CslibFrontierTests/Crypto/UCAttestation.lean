/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAttestation.Ports
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

set_option linter.privateModule false

/-!
# Tests for Platform Quote-Signing (`piPlatQuote`, `fplatQuote`, `attestSim`)

Positive, negative, and boundary witnesses covering:
* **Idealized plaintext storage ledger (`sealState`/`unsealState`):** round-trip unsealing,
  tampered-payload rejection, stale epoch-1 rejection on `piPlatQuote` and `fplatQuote` versus
  stale-epoch acceptance on `fplatQuoteNoCounter`, and explicit cleartext payload export with zero
  cryptographic resource calls;
* **Explicit parameter provisioning and verifier-supplied `(pk, hk)`:** pre-registration denial of
  `pollParams` and `attest`, honest verification under released `(pk, hk)`, rejection under
  mismatched verification key `pk'` or mismatched hash key `hk'` in both `piPlatQuote` and
  `(fplatQuote, attestSim)`, and `AttestState.acceptsParams` pre-acceptance boundary;
* **Post-provisioning hardware signing-key compromise (`0 ∈ C`) vs honest isolation (`0 ∉ C`):**
  `C = {0}` adversary retrieves `keys.sk` via `getSecretKey` and produces quotes for both a
  conflicting `prog₂ ≠ prog₁` tag and an uninstalled `eid'` accepted by honest verifier `1` in
  both `piPlatQuote` and `(fplatQuote, compSim (attestSim ...) _)`, while `C = ∅` returns
  `secretKey none` and `fplatQuote` unconditionally overrides `deliverVerify true` on unquoted
  claims;
* **Universally quantified single-session completeness and negative statement mismatch:**
  distinct input tuples (including empty `eid`, distinct and equal payloads) and rejection when
  verifier `1` checks a mismatched `QuoteClaim`;
* **Word port and `VerifyRequest` codec round-trips.**
-/

namespace CslibFrontierTests.Crypto.UCAttestation

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Attestation
open Cslib.ForMathlib.List (upsertAssoc)
open Cslib.Probability Turing.MultiTapeTM

private noncomputable def keyedSig : WordSignatureScheme where
  keyGen _ := pure ([true], [false])
  sign sk msg := pure (sk ++ msg)
  verify pk msg sig := (pk == [true]) && (sig == [false] ++ msg)
  keyGen_ppt := by realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign := by
    intro _ pk sk hkeys msg sig hsig
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys hsig
    obtain ⟨rfl, rfl⟩ := hkeys
    subst hsig
    simp

private def keyedHash (hk x : List Bool) : List Bool := hk ++ x

private theorem keyedSig_attestKeyGen_keys {κ : ℕ} {keys : AttestKeys}
    (hkeys : keys ∈ (attestKeyGen keyedSig κ).eval.support) :
    keys.pk = [true] ∧ keys.sk = [false] := by
  simp only [attestKeyGen, keyedSig, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  obtain ⟨_, -, rfl⟩ := hkeys
  exact ⟨rfl, rfl⟩

private theorem keyedHash_quoteMsg_ne_cons (hk : List Bool) (stmt : QuoteClaim) :
    quoteMsg keyedHash (true :: hk) stmt ≠ quoteMsg keyedHash hk stmt := by
  intro h
  have h1 := congrArg (fun p => p.1) (encQuotePayload.injective h)
  have hlen := congrArg List.length h1
  simp only [Attestation.measure, keyedHash, List.cons_append, List.length_cons,
    List.length_append] at hlen
  omega

private theorem keyedHash_quoteMsg_ne_prog (hk : List Bool) (stmt : QuoteClaim) :
    quoteMsg keyedHash hk { stmt with prog := true :: stmt.prog } ≠ quoteMsg keyedHash hk stmt := by
  intro h
  have h1 := congrArg (fun p => p.1) (encQuotePayload.injective h)
  have h2 := List.append_cancel_left (as := hk) h1
  have h3 := congrArg (fun p => p.2) (encEnclaveIdProg.injective h2)
  have hlen := congrArg List.length h3
  simp only [List.length_cons] at hlen
  omega

private abbrev AttestEnv :=
  Environment 2 AttestInput AttestOutput
    (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR)

private theorem none_bne_some_false : ((none : Option Bool) != some false) = true := rfl

local macro "run_piPlatQuote" : tactic => `(tactic| (
  rw [piPlatQuote, HybridFunctionality.exec_close, absorbAdversary_dummy]
  uc_norm [Machine.run, Machine.link, routeCorrupt, routeNet, HybridFunctionality.toMachine,
    attestHybrid, attestResource, queryParty, queryAdv, StateT.run, StateT.lift,
    AttestSlots.onInput_zero, AttestSlots.onInput_one, AttestSlots.onHost, AttestSlots.onVerifier,
    AttestSlots.getEnclave, AttestSlots.setEnclave, upsertAssoc, List.lookup, Option.map_some,
    Option.isNone, Option.isSome, List.contains, List.elem, List.cons_beq_cons, BEq.rfl,
    beq_self_eq_true, Nat.reduceAdd, Nat.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_or,
    Bool.or_false, Bool.or_true, Bool.true_or, Bool.and_true, Bool.true_and, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, Finset.notMem_empty, Finset.mem_singleton, Fin.isValue,
    zero_ne_one, one_ne_zero, ↓reduceIte]))

local macro "run_fplatQuote_sim" : tactic => `(tactic| (
  rw [exec, execMachine, Machine.run_comp]
  uc_norm [Machine.run, Machine.link, corruptRouter, routeNet, liftAdversary, liftNet,
    Machine.liftRight, IdealFunctionality.toProtocol, fplatQuote, fplatQuoteWith,
    fplatQuoteOnInputWith, fplatQuoteOnBackdoor, attestSim, queryParty, queryAdv, queryNet,
    StateT.run, StateT.lift, AttestState.acceptsParams, hasAcceptedParams,
    AttestState.acceptsQuote, lookupAttestVerify, none_bne_some_false, AttestState.verdict,
    hasQuotedPair, AttestSlots.onInput_zero, AttestSlots.onInput_one, AttestSlots.onHost,
    AttestSlots.onVerifier, AttestSlots.getEnclave, AttestSlots.setEnclave, upsertAssoc,
    List.lookup, Option.map_some, Option.isNone, Option.isSome, List.any_cons, List.any_nil,
    List.cons_beq_cons, BEq.rfl, beq_self_eq_true, Bool.not_true, Bool.not_false, Bool.false_or,
    Bool.or_false, Bool.or_true, Bool.true_or, Bool.and_true, Bool.true_and, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, decide_false, decide_true, and_self,
    Finset.notMem_empty, ↓reduceIte]))

/-! ### Cluster A: Idealized plaintext storage ledger (round-trip, tamper, rollback, cleartext) -/

private def storageLedgerEnv : AttestEnv := fun _ _ => do
  let eid := [true]
  let prog := [false]
  let p1 := [true, false]
  let p2 := [false, true]
  let _ ← queryParty (0 : Fin 2) (.install eid prog)
  let rSeal1 ← queryParty (0 : Fin 2) (.sealState eid p1)
  match rSeal1 with
  | some (.sealed (some blob1)) =>
    let expectedBlob : SealedBlob := { eid := eid, prog := prog, epoch := 1, payload := p1 }
    let rUnseal1 ← queryParty (0 : Fin 2) (.unsealState eid blob1)
    let rTamper ← queryParty (0 : Fin 2) (.unsealState eid { blob1 with payload := p2 })
    let rSeal2 ← queryParty (0 : Fin 2) (.sealState eid p2)
    match rSeal2 with
    | some (.sealed (some blob2)) =>
      let rUnseal2 ← queryParty (0 : Fin 2) (.unsealState eid blob2)
      let rStale ← queryParty (0 : Fin 2) (.unsealState eid blob1)
      return (blob1 == expectedBlob) &&
        (rUnseal1 == some (.unsealed (some p1))) &&
        (rTamper == some (.unsealed none)) &&
        (rUnseal2 == some (.unsealed (some p2))) &&
        (rStale == some (.unsealed none))
    | _ => return false
  | _ => return false

/-- Positive storage round-trip, negative tampered-payload and stale-epoch rejection, and explicit
cleartext-payload boundary on `piPlatQuote S H` for arbitrary `S`, `H`, `κ`, `z`. -/
example (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (κ : ℕ) (z : List Bool) :
    (exec (piPlatQuote S H) (dummyAdversary 2 _ _) ∅ storageLedgerEnv κ z).eval =
      PMF.pure true := by
  have hneBlob :
      (({ eid := [true], prog := [false], epoch := 1, payload := [false, true] } : SealedBlob) ==
        { eid := [true], prog := [false], epoch := 1, payload := [true, false] }) = false := rfl
  unfold storageLedgerEnv
  run_piPlatQuote
  uc_norm [hneBlob, Machine.run, Machine.link, routeCorrupt, routeNet,
    HybridFunctionality.toMachine, attestHybrid, attestResource, queryParty, StateT.run,
    StateT.lift, AttestSlots.onInput_zero, AttestSlots.onHost, AttestSlots.getEnclave,
    AttestSlots.setEnclave, upsertAssoc, List.lookup, Option.map_some, List.contains, List.elem,
    List.cons_beq_cons, BEq.rfl, Nat.reduceAdd, Nat.reduceBEq, Bool.not_true, Bool.not_false,
    Bool.false_or, Bool.or_false, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, Finset.notMem_empty, ↓reduceIte]
  exact PMF.bind_const _ _

/-- Boundary comparison on `fplatQuote` vs `fplatQuoteNoCounter`: tampered blobs are rejected in
both, while stale epoch-1 blobs are rejected on `fplatQuote` (`checkEpoch = true`) and accepted on
`fplatQuoteNoCounter` (`checkEpoch = false`). -/
example :
    let run (checkEpoch : Bool) :=
      let s0 : AttestState := { platformCorrupt := false }
      let (_, s1) := fplatQuoteOnInputWith checkEpoch 0 (.install [true] [false]) s0
      let (oSeal1, s2) := fplatQuoteOnInputWith checkEpoch 0 (.sealState [true] [true, false]) s1
      let blob1 : SealedBlob :=
        { eid := [true], prog := [false], epoch := 1, payload := [true, false] }
      let (oTamper, s3) := fplatQuoteOnInputWith checkEpoch 0
        (.unsealState [true] { blob1 with payload := [false, true] }) s2
      let (_, s4) := fplatQuoteOnInputWith checkEpoch 0 (.sealState [true] [false, true]) s3
      let (oStale, _) := fplatQuoteOnInputWith checkEpoch 0 (.unsealState [true] blob1) s4
      (oSeal1, oTamper, oStale)
    let blob1 : SealedBlob :=
      { eid := [true], prog := [false], epoch := 1, payload := [true, false] }
    run true = (some (.sealed (some blob1)), some (.unsealed none), some (.unsealed none)) ∧
      run false =
        (some (.sealed (some blob1)), some (.unsealed none),
          some (.unsealed (some [true, false]))) := by
  decide

/-- Plaintext storage ledger boundary: `sealState` exports `secret` verbatim in `SealedBlob`
independently of `pub` (requiring no hardware sealing key or cryptographic resource call). -/
example (pub : Option (List Bool × List Bool)) (secret : List Bool) :
    let (_, s1) := ({} : AttestSlots).onInput true pub 0 (.install [true] [false])
    (s1.onInput true pub 0 (.sealState [true] secret)).1 =
      some (.sealed (some { eid := [true], prog := [false], epoch := 1, payload := secret })) := by
  simp [AttestSlots.onInput_zero, AttestSlots.onHost, AttestSlots.getEnclave,
    AttestSlots.setEnclave, upsertAssoc]

/-! ### Cluster B: Explicit parameter provisioning and verifier-supplied `(pk, hk)` -/

private def preReleaseEnv : AttestEnv := fun _ _ => do
  let rParams0 ← queryParty (0 : Fin 2) .pollParams
  let _ ← queryParty (0 : Fin 2) (.install [true] [false])
  let _ ← queryParty (0 : Fin 2) (.attest [true] [] [])
  let _ ← queryAdv (.inr .tickAttest)
  let rQuote0 ← queryParty (0 : Fin 2) .pollQuote
  return (rParams0 == none) && (rQuote0 == none)

/-- Negative pre-registration witness: before `keyGen`/`tickKeyGen`, `pollParams` returns `none`
and `attest`/`tickAttest`/`pollQuote` yields no quote on `piPlatQuote S H`. -/
example (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (κ : ℕ) (z : List Bool) :
    (exec (piPlatQuote S H) (dummyAdversary 2 _ _) ∅ preReleaseEnv κ z).eval =
      PMF.pure true := by
  unfold preReleaseEnv
  run_piPlatQuote
  exact PMF.bind_const _ _

private def verifyParamsEnv : AttestEnv := fun _ _ => do
  let _ ← queryParty (0 : Fin 2) .keyGen
  let _ ← queryAdv (.inr .tickKeyGen)
  let rParams ← queryParty (0 : Fin 2) .pollParams
  match rParams with
  | some (.params pk hk) =>
    let _ ← queryParty (0 : Fin 2) (.install [true] [false])
    let _ ← queryParty (0 : Fin 2) (.attest [true] [true] [false])
    let _ ← queryAdv (.inr .tickAttest)
    let rQuote ← queryParty (0 : Fin 2) .pollQuote
    match rQuote with
    | some (.quote sig) =>
      let stmt : QuoteClaim := { eid := [true], prog := [false], inp := [true], out := [false] }
      let _ ← queryParty (1 : Fin 2) (.verify pk hk stmt sig)
      let _ ← queryAdv (.inr .tickVerify)
      let rGood ← queryParty (1 : Fin 2) .pollVerify
      let _ ← queryParty (1 : Fin 2) (.verify [false] hk stmt sig)
      let _ ← queryAdv (.inr .tickVerify)
      let rBadPk ← queryParty (1 : Fin 2) .pollVerify
      let _ ← queryParty (1 : Fin 2) (.verify pk (true :: hk) stmt sig)
      let _ ← queryAdv (.inr .tickVerify)
      let rBadHk ← queryParty (1 : Fin 2) .pollVerify
      return (rGood == some (.verified true)) &&
        (rBadPk == some (.verified false)) &&
        (rBadHk == some (.verified false))
    | _ => return false
  | _ => return false

/-- Positive provisioned-`(pk, hk)` verification and negative mismatched-`pk'` / mismatched-`hk'`
rejection on `piPlatQuote keyedSig keyedHash` for every `κ` and `z`. -/
example (κ : ℕ) (z : List Bool) :
    (exec (piPlatQuote keyedSig keyedHash) (dummyAdversary 2 _ _) ∅ verifyParamsEnv κ z).eval =
      PMF.pure true := by
  unfold verifyParamsEnv
  run_piPlatQuote
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  obtain ⟨hpk, hsk⟩ := keyedSig_attestKeyGen_keys hkeys
  have hneHk := keyedHash_quoteMsg_ne_cons keys.hk
    { eid := [true], prog := [false], inp := [true], out := [false] }
  have hneSig :
      ([false] ++ quoteMsg keyedHash keys.hk
          { eid := [true], prog := [false], inp := [true], out := [false] }) ≠
        ([false] ++ quoteMsg keyedHash (true :: keys.hk)
          { eid := [true], prog := [false], inp := [true], out := [false] }) := fun h =>
    hneHk (List.append_cancel_left (as := [false]) h).symm
  simp only [attestSign, attestVerify, keyedSig, hpk, hsk, ProbComp.eval_pure, PMF.pure_bind,
    beq_self_eq_true, Bool.true_and, List.cons_beq_cons, beq_false_of_ne hneSig]
  rfl

/-- Ideal-world counterpart of `verifyParamsEnv`: `(fplatQuote, attestSim keyedSig keyedHash)`
accepts under released `(pk, hk)` and rejects under mismatched `pk'` or mismatched `hk'`. -/
example (κ : ℕ) (z : List Bool) :
    (exec fplatQuote.toProtocol (attestSim keyedSig keyedHash) ∅ verifyParamsEnv κ z).eval =
      PMF.pure true := by
  unfold verifyParamsEnv
  run_fplatQuote_sim
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  obtain ⟨hpk, hsk⟩ := keyedSig_attestKeyGen_keys hkeys
  have hneHk := keyedHash_quoteMsg_ne_cons keys.hk
    { eid := [true], prog := [false], inp := [true], out := [false] }
  have hneSig :
      ([false] ++ quoteMsg keyedHash keys.hk
          { eid := [true], prog := [false], inp := [true], out := [false] }) ≠
        ([false] ++ quoteMsg keyedHash (true :: keys.hk)
          { eid := [true], prog := [false], inp := [true], out := [false] }) := fun h =>
    hneHk (List.append_cancel_left (as := [false]) h).symm
  have hneConsHk : keys.hk ≠ true :: keys.hk := fun h => by
    have hlen := congrArg List.length h
    simp only [List.length_cons] at hlen
    omega
  have hft : (false == true) = false := rfl
  simp only [attestSign, attestVerify, keyedSig, hpk, hsk, ProbComp.eval_pure, PMF.pure_bind,
    beq_self_eq_true, Bool.true_and, List.cons_beq_cons, beq_false_of_ne hneSig]
  uc_norm [Machine.run, Machine.link, corruptRouter, routeNet, liftAdversary, liftNet,
    Machine.liftRight, IdealFunctionality.toProtocol, fplatQuote, fplatQuoteWith,
    fplatQuoteOnInputWith, fplatQuoteOnBackdoor, attestSim, queryParty, queryAdv, queryNet,
    StateT.run, StateT.lift, AttestState.acceptsParams, hasAcceptedParams,
    AttestState.acceptsQuote, lookupAttestVerify, none_bne_some_false, AttestState.verdict,
    hasQuotedPair, AttestSlots.onInput_zero, AttestSlots.onInput_one, AttestSlots.onHost,
    AttestSlots.onVerifier, AttestSlots.getEnclave, AttestSlots.setEnclave, upsertAssoc,
    List.lookup, Option.map_some, Option.isNone, Option.isSome, List.any_cons, List.any_nil,
    List.cons_beq_cons, BEq.rfl, beq_self_eq_true, Bool.not_true, Bool.not_false, Bool.false_or,
    Bool.or_false, Bool.or_true, Bool.true_or, Bool.and_true, Bool.true_and, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, decide_false, decide_true, and_self, Finset.notMem_empty,
    ↓reduceIte, attestVerify, keyedSig, hpk, beq_false_of_ne hneSig]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Bool.true_eq_false,
    Bool.false_eq_true, false_and, and_false, true_and, and_true, hneConsHk, hft,
    lookupAttestVerify_cons, lookupAttestVerify_nil, VerifyRequest.mk.injEq, ↓reduceIte,
    BEq.rfl, Bool.and_true]

/-- Pre-acceptance boundary on `AttestState.acceptsParams` / `hasAcceptedParams`: if `(pk, hk)`
already had an accepted verification in `verifyTable`, `deliverKeyGen pk hk` registers it only
when `platformCorrupt = true`. -/
example : ∀ c : Bool,
    let req : VerifyRequest :=
      { pk := [true], hk := [false],
        stmt := { eid := [], prog := [], inp := [], out := [] }, quote := [] }
    let s : AttestState :=
      { platformCorrupt := c, keyGenPending := true, verifyTable := [(true, req)] }
    hasAcceptedParams s.verifyTable [true] [false] = true ∧
      s.acceptsParams [true] [false] = c ∧
      (fplatQuoteOnBackdoor (.deliverKeyGen [true] [false]) s).2.params =
        if c then some ([true], [false]) else none := by
  decide

/-! ### Cluster C: Corrupted-platform key exposure (`0 ∈ C`) vs honest isolation (`0 ∉ C`) -/

private def corruptForgeEnv : AttestEnv := fun _ _ => do
  let _ ← queryAdv (.inl (0, .keyGen))
  let _ ← queryAdv (.inr .tickKeyGen)
  let rParams ← queryAdv (.inl (0, .pollParams))
  let _ ← queryAdv (.inl (0, .install [true] [false]))
  let rSk ← queryAdv (.inr .getSecretKey)
  match rParams, rSk with
  | .inl (some (.params pk hk)), .inr (.secretKey (some sk)) =>
    let stmtConflict : QuoteClaim :=
      { eid := [true], prog := [true], inp := [false], out := [true] }
    let stmtUninst : QuoteClaim :=
      { eid := [false], prog := [true], inp := [], out := [] }
    let sigConflict := sk ++ quoteMsg keyedHash hk stmtConflict
    let sigUninst := sk ++ quoteMsg keyedHash hk stmtUninst
    let _ ← queryParty (1 : Fin 2) (.verify pk hk stmtConflict sigConflict)
    let _ ← queryAdv (.inr .tickVerify)
    let rConflict ← queryParty (1 : Fin 2) .pollVerify
    let _ ← queryParty (1 : Fin 2) (.verify pk hk stmtUninst sigUninst)
    let _ ← queryAdv (.inr .tickVerify)
    let rUninst ← queryParty (1 : Fin 2) .pollVerify
    return (rConflict == some (.verified true)) && (rUninst == some (.verified true))
  | _, _ => return false

/-- Positive `0 ∈ C` (`C = {0}`) witness: corrupted platform retrieves `keys.sk` via
`getSecretKey` and forges quotes for both a conflicting `prog₂ ≠ prog₁` tag on an installed
enclave and an uninstalled `eid'`, both accepted by honest verifier `1` in BOTH `piPlatQuote` and
`(fplatQuote, compSim (attestSim ...) _)`. -/
example (κ : ℕ) (z : List Bool) :
    (exec (piPlatQuote keyedSig keyedHash) (dummyAdversary 2 _ _) {0} corruptForgeEnv κ z).eval =
      PMF.pure true ∧
    (exec fplatQuote.toProtocol
        (compSim (attestSim keyedSig keyedHash) (dummyAdversary 2 _ _))
        {0} corruptForgeEnv κ z).eval =
      PMF.pure true := by
  have hreal :
      (exec (piPlatQuote keyedSig keyedHash) (dummyAdversary 2 _ _) {0} corruptForgeEnv κ z).eval =
        PMF.pure true := by
    have hsm : ∀ {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
        (f : α → β) (x : StateT σ m α) (s : σ),
        (f <$> x) s = Prod.map f id <$> x s := StateT.run_map
    unfold corruptForgeEnv
    rw [piPlatQuote, HybridFunctionality.exec_close, absorbAdversary_dummy]
    uc_norm [Machine.run, Machine.link, routeCorrupt, routeNet, HybridFunctionality.toMachine,
      attestHybrid, attestResource, queryParty, queryAdv, StateT.run, StateT.lift, hsm,
      AttestSlots.onInput_zero, AttestSlots.onInput_one, AttestSlots.onHost, AttestSlots.onVerifier,
      AttestSlots.getEnclave, AttestSlots.setEnclave, upsertAssoc, List.lookup, Option.map_some,
      Option.isNone, Option.isSome, List.cons_beq_cons, BEq.rfl, beq_self_eq_true, Bool.not_true,
      Bool.not_false, Bool.and_true, Bool.true_and, Bool.false_eq_true, Finset.mem_singleton,
      Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte]
    refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
    obtain ⟨hpk, hsk⟩ := keyedSig_attestKeyGen_keys hkeys
    simp only [attestVerify, keyedSig, hpk, hsk, beq_self_eq_true, Bool.and_self]
  exact ⟨hreal, (eval_exec_piPlatQuote_of_mem keyedSig keyedHash (dummyAdversary 2 _ _)
    (Finset.mem_singleton_self (0 : Fin 2)) corruptForgeEnv κ z).symm.trans hreal⟩

private def honestSecretKeyProbeEnv : AttestEnv := fun _ _ => do
  let rSk ← queryAdv (.inr .getSecretKey)
  return rSk == .inr (.secretKey none)

/-- Negative `0 ∉ C` (`C = ∅`) witness: `getSecretKey` returns `none` in both `piPlatQuote S H`
and `(fplatQuote, attestSim S H)` for arbitrary `S`, `H`, `κ`, `z`. -/
example (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (κ : ℕ) (z : List Bool) :
    (exec (piPlatQuote S H) (dummyAdversary 2 _ _) ∅ honestSecretKeyProbeEnv κ z).eval =
      PMF.pure true ∧
    (exec fplatQuote.toProtocol (attestSim S H) ∅ honestSecretKeyProbeEnv κ z).eval =
      PMF.pure true := by
  constructor
  · unfold honestSecretKeyProbeEnv
    run_piPlatQuote
    exact PMF.bind_const _ _
  · unfold honestSecretKeyProbeEnv
    run_fplatQuote_sim
    exact PMF.bind_const _ _

/-- Negative `0 ∉ C` unforgeability witness on `fplatQuote`: even if the backdoor proposes
`deliverVerify true`, `AttestState.verdict` forces `false` for a conflicting `prog₂ ≠ prog₁` claim
that was never quoted. -/
example :
    let stmtGood : QuoteClaim := { eid := [true], prog := [false], inp := [], out := [] }
    let stmtBad : QuoteClaim := { eid := [true], prog := [true], inp := [], out := [] }
    let reqBad : VerifyRequest := { pk := [true], hk := [false], stmt := stmtBad, quote := [true] }
    let s : AttestState :=
      { platformCorrupt := false, params := some ([true], [false]),
        quoteLog := [(stmtGood, [true])], pendingVerify := some reqBad }
    (fplatQuoteOnBackdoor (.deliverVerify true) s).2.verifyOut = some false := by
  decide

/-! ### Cluster D: Parameterized completeness instances and negative statement mismatch -/

/-- Parameterized honest-execution completeness holds across arbitrary `(eid, prog, inp, out,
payload₁, payload₂)`, including empty `eid`, distinct payloads, and equal payloads. -/
example (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (κ : ℕ) (z : List Bool) :
    (exec (piPlatQuote S H) (dummyAdversary 2 _ _) ∅
        (attestHonestEnv [] [true, false] [] [true] [false] [true]) κ z).eval = PMF.pure true ∧
    (exec fplatQuote.toProtocol (attestSim S H) ∅
        (attestHonestEnv [] [true, false] [] [true] [false] [true]) κ z).eval = PMF.pure true ∧
    (exec (piPlatQuote S H) (dummyAdversary 2 _ _) ∅
        (attestHonestEnv [false, true] [] [true] [] [true, true] [true, true]) κ z).eval =
      PMF.pure true :=
  ⟨eval_exec_piPlatQuote_honest_complete S H [] [true, false] [] [true] [false] [true] κ z,
    eval_exec_fplatQuote_honest_complete S H [] [true, false] [] [true] [false] [true] κ z,
    eval_exec_piPlatQuote_honest_complete S H [false, true] [] [true] [] [true, true]
      [true, true] κ z⟩

private def mismatchStmtEnv (eid prog inp out : List Bool) : AttestEnv := fun _ _ => do
  let _ ← queryParty (0 : Fin 2) .keyGen
  let _ ← queryAdv (.inr .tickKeyGen)
  let rParams ← queryParty (0 : Fin 2) .pollParams
  match rParams with
  | some (.params pk hk) =>
    let _ ← queryParty (0 : Fin 2) (.install eid prog)
    let _ ← queryParty (0 : Fin 2) (.attest eid inp out)
    let _ ← queryAdv (.inr .tickAttest)
    let rQuote ← queryParty (0 : Fin 2) .pollQuote
    match rQuote with
    | some (.quote sig) =>
      let badStmt : QuoteClaim := { eid := eid, prog := true :: prog, inp := inp, out := out }
      let _ ← queryParty (1 : Fin 2) (.verify pk hk badStmt sig)
      let _ ← queryAdv (.inr .tickVerify)
      let rVer ← queryParty (1 : Fin 2) .pollVerify
      return rVer == some (.verified false)
    | _ => return false
  | _ => return false

/-- Negative statement-mismatch witness: verifying an honest quote against a modified `prog` tag
returns `some (.verified false)` on `piPlatQuote keyedSig keyedHash` for all inputs. -/
example (eid prog inp out : List Bool) (κ : ℕ) (z : List Bool) :
    (exec (piPlatQuote keyedSig keyedHash) (dummyAdversary 2 _ _) ∅
        (mismatchStmtEnv eid prog inp out) κ z).eval =
      PMF.pure true := by
  unfold mismatchStmtEnv
  run_piPlatQuote
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  obtain ⟨hpk, hsk⟩ := keyedSig_attestKeyGen_keys hkeys
  have hneProg := keyedHash_quoteMsg_ne_prog keys.hk
    { eid := eid, prog := prog, inp := inp, out := out }
  have hneSig :
      ([false] ++ quoteMsg keyedHash keys.hk { eid := eid, prog := prog, inp := inp, out := out }) ≠
        ([false] ++ quoteMsg keyedHash keys.hk
          { eid := eid, prog := true :: prog, inp := inp, out := out }) := fun h =>
    hneProg (List.append_cancel_left (as := [false]) h).symm
  simp only [attestSign, attestVerify, keyedSig, hpk, hsk, ProbComp.eval_pure, PMF.pure_bind,
    beq_self_eq_true, Bool.true_and, beq_false_of_ne hneSig]

/-! ### Codec round-trips and scoped `grind` automation -/

/-- `VerifyRequest`, `AttestInput`, `AttestOutput`, `AttestNetQ`, and `AttestNetR` word codecs
round-trip cleanly on all new constructors. -/
example (req : VerifyRequest) :
    decVerifyRequest.decode (encVerifyRequest req) = req ∧
    attestIOPort.queryDecoder.decode (attestIOPort.query .keyGen) = .keyGen ∧
    attestIOPort.queryDecoder.decode (attestIOPort.query .pollParams) = .pollParams ∧
    attestIOPort.queryDecoder.decode
      (attestIOPort.query (.verify req.pk req.hk req.stmt req.quote)) =
      .verify req.pk req.hk req.stmt req.quote ∧
    attestIOPort.replyDecoder.decode (attestIOPort.reply (.params req.pk req.hk)) =
      .params req.pk req.hk ∧
    attestNetPort.queryDecoder.decode (attestNetPort.query .tickKeyGen) = .tickKeyGen ∧
    attestNetPort.queryDecoder.decode (attestNetPort.query .getSecretKey) = .getSecretKey ∧
    attestNetPort.replyDecoder.decode (attestNetPort.reply (.secretKey (some req.pk))) =
      .secretKey (some req.pk) :=
  ⟨decVerifyRequest.decode_enc req, decAttestInput.decode_enc .keyGen,
    decAttestInput.decode_enc .pollParams,
    decAttestInput.decode_enc (.verify req.pk req.hk req.stmt req.quote),
    decAttestOutput.decode_enc (.params req.pk req.hk),
    decAttestNetQ.decode_enc .tickKeyGen, decAttestNetQ.decode_enc .getSecretKey,
    decAttestNetR.decode_enc (.secretKey (some req.pk))⟩

section
open scoped Cslib.Crypto.Protocols.UC.Attestation

/-- Scoped `grind` equations resolve `lookupAttestVerify` chains directly for external clients. -/
example (req req' : VerifyRequest) (hne : req ≠ req') :
    lookupAttestVerify [(false, req), (true, req')] req' = some true := by
  grind

/-- Scoped `grind` equations preserve `platformCorrupt` across `fplatQuote` transitions. -/
example (s : AttestState) (i : Fin 2) (x : AttestInput) (q : AttestBackQ) :
    (fplatQuoteOnBackdoor q (fplatQuoteOnInputWith true i x s).2).2.platformCorrupt =
      s.platformCorrupt := by
  grind

end

end CslibFrontierTests.Crypto.UCAttestation
