/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAttestation.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict Oracle-PPT Cut Forger for Platform Quote-Signing (`attestCutForger`)

For a signature scheme `S` and keyed hash function `H`, `closeTo_exec_piPlatQuote_of_notMem` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation.lean` bounds honest-platform
(`0 ∉ C`) executions of `piPlatQuote S H` and `fplatQuote` by running `attestForgeMachine` against
the quote-signing oracle. Because `QuoteUnforgeable` quantifies over uniform strict oracle-PPT
forgers (`IsOraclePPT encQuoteForgery`), this module builds the word-level cut forger
`attestCutForger` mirroring `sigCutForger` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/ForgerCertificate.lean`: it places
`attestHybrid` over `attestForgeResource S H` (which holds `(pk, hk)` in its state), runs the
lowered environment `Z` against the corruption-routed machine reading at most `cap e` bits per
reply and `cut e` bits per external quote-oracle reply (via `WordInterface.unitBits`), and proves
the uniform strict oracle-PPT certificate `isOraclePPT_attestCutForger` via
`IsOraclePPTOn.run_interpret_preprocess_open_of_budget` with a query-budget invariant bounding
enclave program lengths and monotonic storage epochs.

The concrete certified-forger advantage bound `advantage_piPlatQuote_le_quoteForge` under
`RepliesFitOn` and the asymptotic computational UC closeness theorem `platQuote_close` live in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation/Realize.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Attestation.attestForgeResource`: forger resource keeping `(pk, hk)`
  in its state.
* `Cslib.Crypto.Protocols.UC.Attestation.attestForgeFamily`: scheduling machine `attestHybrid`
  composed over `attestForgeResource`.
* `Cslib.Crypto.Protocols.UC.Attestation.attestForgeCodec`: state word codec of
  `attestForgeFamily`.
* `Cslib.Crypto.Protocols.UC.Attestation.attestCutForger`: word-level cut quote forger extracted
  from `(C, Z, draw, cut, cap)`.

## Main results

* `Cslib.Crypto.Protocols.UC.Attestation.attestForgeCodec_enc`: explicit framed tuple layout of
  `attestForgeCodec.enc`.
* `Cslib.Crypto.Protocols.UC.Attestation.isOraclePPT_attestCutForger`: uniform strict oracle-PPT
  certificate for `attestCutForger` whenever `H` is polynomial-time computable, `Z` is strict PPT
  at `attestPartyPort` / `attestRealNetPort`, `draw` is strict PPT, and `cut` / `cap` are
  polynomial-time computable.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: context for UC
  polynomial time. The word model, cut forger, and certificate here are library constructions.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib.List (upsertAssoc mem_upsertAssoc_cases)

/-! ### Forger machine family and state codec -/

/-- Forger resource wrapping `attestForgeMachine S H pk hk` with `(pk, hk)` stored in its state so
one machine serves every challenge public key. -/
@[expose] def attestForgeResource (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) :
    Machine (fun _ : Unit × List Bool => List Bool) attestResSpec where
  State := (List Bool × List Bool) × AttestForgeState
  init := pure (([], []), {})
  handle q := fun ((pk, hk), f) =>
    (fun r : attestResSpec q × AttestForgeState => (r.1, ((pk, hk), r.2))) <$>
      ((attestForgeMachine S H pk hk).handle q).run f

/-- Scheduling machine `attestHybrid` composed over `attestForgeResource S H`. -/
@[expose] def attestForgeFamily (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine (fun _ : Unit × List Bool => List Bool)
      (protocolSpec 2 AttestInput AttestOutput AttestNetQ AttestNetR) :=
  (attestHybrid.toMachine κ C).comp (attestForgeResource S H)

private dec_structure encAttestForgeState decAttestForgeState : AttestForgeState where
  reg : Decoder.bool,
  quoted : (Decoder.list decQuoteClaim),
  latch : (Decoder.option (decQuoteClaim.pair Decoder.bits))

/-- Structured view of the full state `(slots, pub, forge)` of `attestForgeFamily`. -/
private structure AttestForgeFull : Type where
  slots : AttestSlots
  pub : List Bool × List Bool
  forge : AttestForgeState

private def AttestForgeFull.toTuple (s : AttestForgeFull) :
    AttestSlots × ((List Bool × List Bool) × AttestForgeState) :=
  (s.slots, s.pub, s.forge)

private dec_structure encAttestForgeFull decAttestForgeFull : AttestForgeFull where
  slots : attestSlotsDecoder,
  pub : decAttestPubKey,
  forge : decAttestForgeState

private abbrev encAttestForgeFullTuple :
    (AttestSlots × ((List Bool × List Bool) × AttestForgeState)) ↪ List Bool :=
  encProd encAttestSlots (encProd encAttestPubKey encAttestForgeState)

private def decAttestForgeFullTuple : Decoder encAttestForgeFullTuple :=
  attestSlotsDecoder.pair (decAttestPubKey.pair decAttestForgeState)

/-- State word codec for `attestForgeFamily`. -/
def attestForgeCodec :
    WordCodec (AttestSlots × ((List Bool × List Bool) × AttestForgeState)) :=
  WordCodec.ofDecoder decAttestForgeFullTuple

/-- `attestForgeCodec.enc` agrees with the framed slots, public-key, and forger-bookkeeping tuple
encoding on every state. -/
theorem attestForgeCodec_enc (slots : AttestSlots) (pub : List Bool × List Bool)
    (forge : AttestForgeState) :
    attestForgeCodec.enc (slots, (pub, forge)) =
      encProd encAttestSlots
        (encProd encAttestPubKey
          (encProd encBool
            (encProd (encList encQuoteClaim)
              (encSilentOption (encProd encQuoteClaim encBits)))))
        (slots, (pub, (forge.reg, (forge.quoted, forge.latch)))) := by
  simp only [attestForgeCodec, WordCodec.ofDecoder, decAttestForgeFullTuple, encProd_apply,
    encAttestForgeState_apply, encAttestForgeStateFields]

private abbrev attestExec :
    WordInterface (execSpec 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR)) :=
  WordInterface.exec attestPartyPort attestRealNetPort

/-! ### Word-level transitions of the routed forger machine -/

private def attestForgePub (s : AttestForgeFull) : Option (List Bool × List Bool) :=
  if s.forge.latch.isSome then none else if s.forge.reg then some s.pub else none

private def attestForgeOnInput (i : Fin 2) (x : AttestInput) (s : AttestForgeFull) :
    Option AttestOutput × AttestForgeFull :=
  let r := s.slots.onInput true (attestForgePub s) i x
  (r.1, { s with slots := r.2 })

private def attestForgeTickKeyGen (s : AttestForgeFull) : AttestForgeFull :=
  if s.slots.keyGenPending then
    if s.forge.latch.isSome then s
    else
      { s with
        slots := if !s.forge.reg then { s.slots with keyGenPending := false } else s.slots
        forge := { s.forge with reg := true } }
  else s

private def attestForgeNeedsSign (s : AttestForgeFull) : Bool :=
  s.slots.pendingAttest.isSome && !s.forge.latch.isSome && s.forge.reg

private def attestForgeAfterSign (s : AttestForgeFull) (sig : List Bool) : AttestForgeFull :=
  let stmt := s.slots.pendingAttest.getD { eid := [], prog := [], inp := [], out := [] }
  { s with
    slots := { s.slots with pendingAttest := none, quoteOut := some sig }
    forge := { s.forge with quoted := stmt :: s.forge.quoted } }

private def attestForgeTickVerify (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (s : AttestForgeFull) : AttestForgeFull :=
  match s.slots.pendingVerify with
  | none => s
  | some req =>
    if s.forge.latch.isSome then
      { s with slots := { s.slots with pendingVerify := none, verifyOut := some false } }
    else
      let ok := attestVerify S H req.hk req.pk req.stmt req.quote
      let forge' := if req.pk == s.pub.1 && req.hk == s.pub.2 && ok &&
          !s.forge.quoted.contains req.stmt then
        { s.forge with latch := some (req.stmt, req.quote) } else s.forge
      { s with
        slots := { s.slots with pendingVerify := none, verifyOut := some ok }
        forge := forge' }

private def attestForgeNetWord (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (limit : ℕ) (s : AttestForgeFull) :
    AttestNetQ → FunctionOracleComp Unit (AttestNetR × AttestForgeFull)
  | .tickKeyGen => pure (.ack, attestForgeTickKeyGen s)
  | .getSecretKey => pure (.secretKey none, s)
  | .listEnclaves => pure (.enclaveList s.slots.enclaveViews, s)
  | .tickAttest =>
    if attestForgeNeedsSign s then do
      let stmt := s.slots.pendingAttest.getD { eid := [], prog := [], inp := [], out := [] }
      let sig ← List.take limit <$> ProbOracleComp.query
        (spec := fun _ : Unit × List Bool => List Bool) ((), encQuoteClaim stmt)
      pure (.ack, attestForgeAfterSign s sig)
    else pure (.ack, s)
  | .tickVerify => pure (.ack, attestForgeTickVerify S H s)

private def attestRoutedForgeWord (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (C : Finset (Fin 2)) (limit : ℕ)
    (channel : Unit ⊕ Unit) (w : List Bool) (s : AttestForgeFull) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  match channel with
  | .inl _ =>
    let q := attestPartyPort.queryDecoder.decode w
    if decide (q.1 ∈ C) then pure (attestPartyPort.reply none, encAttestForgeFull s)
    else
      let r := attestForgeOnInput q.1 q.2 s
      pure (attestPartyPort.reply r.1, encAttestForgeFull r.2)
  | .inr _ =>
    match attestRealNetPort.queryDecoder.decode w with
    | .inl q =>
      if decide (q.1 ∈ C) then
        let r := attestForgeOnInput q.1 q.2 s
        pure (attestRealNetPort.reply (.inl r.1), encAttestForgeFull r.2)
      else pure (attestRealNetPort.reply (.inl none), encAttestForgeFull s)
    | .inr nq =>
      (fun r => (attestRealNetPort.reply (.inr r.1), encAttestForgeFull r.2)) <$>
        attestForgeNetWord S H limit s nq

/-! ### Agreement between `wordHandle` and `attestRoutedForgeWord` -/

private theorem lowerWith_attestForge_party (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) (limit : ℕ)
    (i : Fin 2) (x : AttestInput) (s : AttestForgeFull) :
    (fun r : Option AttestOutput × (AttestSlots × ((List Bool × List Bool) × AttestForgeState)) =>
        (attestPartyPort.reply r.1, attestForgeCodec.enc r.2)) <$>
      ProbOracleComp.lowerWith WordInterface.unitBits limit
        (((routeCorrupt C (attestForgeFamily S H κ C)).handle (.inl (i, x))).run s.toTuple) =
      if decide (i ∈ C) then pure (attestPartyPort.reply none, encAttestForgeFull s)
      else pure (attestPartyPort.reply (attestForgeOnInput i x s).1,
        encAttestForgeFull (attestForgeOnInput i x s).2) := by
  obtain ⟨p, ⟨pk, hk⟩, f⟩ := s
  by_cases hi : i ∈ C <;>
    uc_norm [AttestForgeFull.toTuple, routeCorrupt, attestForgeFamily, Machine.comp,
      HybridFunctionality.toMachine, attestHybrid, attestForgeResource, attestForgeMachine,
      StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, attestForgeOnInput,
      attestForgePub, hi, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem lowerWith_attestForge_net (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) (limit : ℕ)
    (nq : AttestNetQ) (s : AttestForgeFull) :
    (fun r : RoutedNetR AttestOutput AttestNetR ×
          (AttestSlots × ((List Bool × List Bool) × AttestForgeState)) =>
        (attestRealNetPort.reply r.1, attestForgeCodec.enc r.2)) <$>
      ProbOracleComp.lowerWith WordInterface.unitBits limit
        (((routeCorrupt C (attestForgeFamily S H κ C)).handle (.inr (.inr nq))).run s.toTuple) =
      (fun r => (attestRealNetPort.reply (.inr r.1), encAttestForgeFull r.2)) <$>
        attestForgeNetWord S H limit s nq := by
  obtain ⟨⟨kp, enc, pa, qo, pv, vo, sb⟩, ⟨pk, hk⟩, ⟨reg, quoted, latch⟩⟩ := s
  dsimp only [AttestForgeFull.toTuple, routeCorrupt, routeNet, attestForgeFamily, Machine.comp,
    HybridFunctionality.toMachine, attestHybrid, attestForgeResource, attestForgeMachine,
    StateT.run, ProbOracleComp.lowerWith, attestForgeNetWord]
  rcases nq with _ | _ | _ | _ | _
  · rcases kp with _ | _ <;> rcases latch with _ | l <;> rcases reg with _ | _ <;>
      uc_norm [ProbOracleComp.simulate_pure, attestForgeTickKeyGen, Option.isSome_none,
        Option.isSome_some, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · uc_norm [ProbOracleComp.simulate_pure]
  · uc_norm [ProbOracleComp.simulate_pure]
  · rcases pa with _ | stmt
    · uc_norm [ProbOracleComp.simulate_pure, attestForgeNeedsSign]
    · rcases latch with _ | l <;> rcases reg with _ | _ <;>
        uc_norm [ProbOracleComp.simulate_pure, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_map, WordInterface.lowerQuery,
          WordInterface.unitBits, Equiv.prodAssoc_apply, attestForgeNeedsSign,
          attestForgeAfterSign, Option.getD_some, Bool.false_eq_true, ↓reduceIte]
  · rcases pv with _ | req
    · uc_norm [ProbOracleComp.simulate_pure, attestForgeTickVerify]
    · rcases latch with _ | l <;>
        uc_norm [ProbOracleComp.simulate_pure, attestForgeTickVerify, Option.isSome_none,
          Option.isSome_some, Bool.false_eq_true, ↓reduceIte]

private theorem lowerWith_attestForge_corruptParty (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) (limit : ℕ)
    (i : Fin 2) (x : AttestInput) (s : AttestForgeFull) :
    (fun r : RoutedNetR AttestOutput AttestNetR ×
          (AttestSlots × ((List Bool × List Bool) × AttestForgeState)) =>
        (attestRealNetPort.reply r.1, attestForgeCodec.enc r.2)) <$>
      ProbOracleComp.lowerWith WordInterface.unitBits limit
        (((routeCorrupt C (attestForgeFamily S H κ C)).handle (.inr (.inl (i, x)))).run
          s.toTuple) =
      if decide (i ∈ C) then
        let r := attestForgeOnInput i x s
        pure (attestRealNetPort.reply (.inl r.1), encAttestForgeFull r.2)
      else
        pure (attestRealNetPort.reply (.inl none), encAttestForgeFull s) := by
  obtain ⟨p, ⟨pk, hk⟩, f⟩ := s
  by_cases hi : i ∈ C <;>
    uc_norm [AttestForgeFull.toTuple, routeCorrupt, routeNet, attestForgeFamily, Machine.comp,
      HybridFunctionality.toMachine, attestHybrid, attestForgeResource, attestForgeMachine,
      StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, attestForgeOnInput,
      attestForgePub, hi, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem wordHandle_attestForgeRouted (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (p : PPTParam 2)
    (request : (Unit ⊕ Unit) × List Bool) (state : List Bool) :
    wordHandle (fun κ C => routeCorrupt C (attestForgeFamily S H κ C))
        WordInterface.unitBits attestExec (fun _ _ => attestForgeCodec) p request state =
      attestRoutedForgeWord S H p.corrupted p.replyBound request.1 request.2
        (decAttestForgeFull.decode state) := by
  obtain ⟨⟨⟩ | ⟨⟩, w⟩ := request
  · exact lowerWith_attestForge_party S H p.secParam p.corrupted p.replyBound _ _
      (decAttestForgeFull.decode state)
  · have hqEq : attestExec.decodeQuery (.inr ()) w =
        .inr (attestRealNetPort.queryDecoder.decode w) := rfl
    change (fun result => (attestExec.reply (attestExec.decodeQuery (.inr ()) w) result.1,
        attestForgeCodec.enc result.2)) <$>
      ProbOracleComp.lowerWith WordInterface.unitBits p.replyBound
        (((routeCorrupt p.corrupted (attestForgeFamily S H p.secParam p.corrupted)).handle
          (attestExec.decodeQuery (.inr ()) w)).run (attestForgeCodec.decode state)) = _
    dsimp only [attestRoutedForgeWord]
    rw [hqEq]
    cases hq : attestRealNetPort.queryDecoder.decode w with
    | inl q =>
      obtain ⟨i, x⟩ := q
      exact lowerWith_attestForge_corruptParty S H p.secParam p.corrupted p.replyBound i x
        (decAttestForgeFull.decode state)
    | inr nq =>
      exact lowerWith_attestForge_net S H p.secParam p.corrupted p.replyBound nq
        (decAttestForgeFull.decode state)

/-! ### Uniform strict oracle-PPT certificate for `attestRoutedForgeWord` -/

@[local fun_prop]
private theorem computable_attestForgeOnInput :
    ComputableInPolyTime
      (fun x : (Fin 2 × AttestInput) × AttestForgeFull => attestForgeOnInput x.1.1 x.1.2 x.2)
      (encProd attestPartyPort.query encAttestForgeFull)
      (encProd attestPartyPort.reply encAttestForgeFull) := by
  have := computable_attestSlots_onHost true
  have := computable_attestSlots_onVerifier
  realize_ppt [attestForgeOnInput, attestForgePub, AttestSlots.onInput, attestPartyPort,
    WordPort.party]

/-- Input bundle for one activation of `attestRoutedForgeWord`. -/
private structure AttestForgeCall : Type where
  param : PPTParam 2
  channel : Unit ⊕ Unit
  payload : List Bool
  state : List Bool

noncomputable section

private enc_structure encAttestForgeCall : AttestForgeCall where
  param : (encPPTParam 2),
  channel : (encFinite (Unit ⊕ Unit)),
  payload : encBits,
  state : encBits

private theorem isOraclePPTOn_attestForgeNetWord (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPTOn (encProd encAttestForgeCall attestNetPort.query) (encProd encBits encBits)
      (fun z : AttestForgeCall × AttestNetQ =>
        (fun r => (attestRealNetPort.reply (.inr r.1), encAttestForgeFull r.2)) <$>
          attestForgeNetWord S H z.1.param.replyBound
            (decAttestForgeFull.decode z.1.state) z.2) := by
  have : Finite AttestNetQ := Finite.of_equiv _ attestNetQEquiv.symm
  have hcont : ComputableInPolyTime
      (fun p : List QuoteClaim × QuoteClaim => p.1.contains p.2)
      (encProd (encList encQuoteClaim) encQuoteClaim) encBool :=
    ComputableInPolyTime.contains (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have := computable_attestSlots_enclaveViews
  have := computableInPolyTime_quoteMsg hH
  have := S.verify_polyTime
  refine IsOraclePPTOn.finite_cases (tagEncoding := attestNetPort.query)
    (branch := fun nq (z : AttestForgeCall × AttestNetQ) =>
      (fun r => (attestRealNetPort.reply (.inr r.1), encAttestForgeFull r.2)) <$>
        attestForgeNetWord S H z.1.param.replyBound (decAttestForgeFull.decode z.1.state) nq)
    (ComputableInPolyTime.snd encAttestForgeCall attestNetPort.query) fun nq => ?_
  cases nq <;>
    realize_ppt [attestForgeNetWord, attestForgeTickKeyGen, attestForgeNeedsSign,
      attestForgeAfterSign, attestForgeTickVerify, attestVerify, attestRealNetPort, attestNetPort,
      WordPort.sum, WordPort.ofDecoder]

private theorem isOraclePPTOn_attestRoutedForgeWord (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) (C : Finset (Fin 2)) :
    IsOraclePPTOn encAttestForgeCall (encProd encBits encBits)
      (fun x : AttestForgeCall =>
        attestRoutedForgeWord S H C x.param.replyBound x.channel x.payload
          (decAttestForgeFull.decode x.state)) := by
  have hnet := isOraclePPTOn_attestForgeNetWord S hH
  have hmem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2)) encBool :=
    ComputableInPolyTime.of_finite _
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
    (branch := fun chan (x : AttestForgeCall) =>
      attestRoutedForgeWord S H C x.param.replyBound chan x.payload
        (decAttestForgeFull.decode x.state))
    (by realize_ppt) fun chan => ?_
  rcases chan with ⟨⟩ | ⟨⟩
  · dsimp only [attestRoutedForgeWord]
    realize_ppt [attestPartyPort, WordPort.party]
  · refine ((IsOraclePPTOn.of_sum_snd (Op := Unit) (ea := encAttestForgeCall)
      (eb := attestPartyPort.query) (ec := attestNetPort.query) (ed := encProd encBits encBits)
      (f := fun z : AttestForgeCall × ((Fin 2 × AttestInput) ⊕ AttestNetQ) =>
        match z.2 with
        | .inl q =>
          if decide (q.1 ∈ C) then
            let r := attestForgeOnInput q.1 q.2 (decAttestForgeFull.decode z.1.state)
            pure (attestRealNetPort.reply (.inl r.1), encAttestForgeFull r.2)
          else
            pure (attestRealNetPort.reply (.inl none),
              encAttestForgeFull (decAttestForgeFull.decode z.1.state))
        | .inr nq =>
          (fun r => (attestRealNetPort.reply (.inr r.1), encAttestForgeFull r.2)) <$>
            attestForgeNetWord S H z.1.param.replyBound (decAttestForgeFull.decode z.1.state) nq)
      (by realize_ppt [attestRealNetPort, WordPort.sum]) hnet).preprocess
      (prepare := fun x : AttestForgeCall =>
        (x, attestRealNetPort.queryDecoder.decode x.payload))
      (by realize_ppt [attestRealNetPort, WordPort.sum])).of_eq fun x => by
        dsimp only [attestRoutedForgeWord]
        cases attestRealNetPort.queryDecoder.decode x.payload <;> rfl

/-! ### Query-budget invariant and state-word growth bounds -/

private theorem length_encList_upsertAssoc_le {α β : Type} [DecidableEq α]
    (enc : (α × β) ↪ List Bool) (k : α) (v : β) (xs : List (α × β)) :
    (encList enc (upsertAssoc k v xs)).length ≤
      (encList enc xs).length + 2 * (enc (k, v)).length + 2 := by
  induction xs with
  | nil => enc_len [upsertAssoc]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [upsertAssoc]
    split_ifs
    · enc_len
    · enc_len at ih ⊢

private theorem length_encAttestForgeFull (s : AttestForgeFull) :
    (encAttestForgeFull s).length =
      4 * (encList (encProd encBits encEnclaveRecord) s.slots.enclaves).length +
      4 * (encSilentOption encQuoteClaim s.slots.pendingAttest).length +
      4 * (encSilentOption encBits s.slots.quoteOut).length +
      4 * (encSilentOption encVerifyRequest s.slots.pendingVerify).length +
      4 * (encSilentOption encBool s.slots.verifyOut).length +
      2 * (encList encSealedBlob s.slots.sealedBlobs).length +
      4 * s.pub.1.length + 2 * s.pub.2.length +
      2 * (encList encQuoteClaim s.forge.quoted).length +
      (encSilentOption (encProd encQuoteClaim encBits) s.forge.latch).length + 24 := by
  obtain ⟨⟨kp, enc, pa, qo, pv, vo, sb⟩, ⟨pk, hk⟩, ⟨reg, quoted, latch⟩⟩ := s
  enc_len [encAttestForgeFull_apply, encAttestForgeFullFields, encAttestSlots_apply,
    encAttestSlotsFields, encAttestForgeState_apply, encAttestForgeStateFields]

/-- Reachable state invariant along a budget-`M` execution of `attestForgeFamily`: every installed
enclave `eid` and `prog` has length `≤ M`, every enclave epoch is `≤ k`, and pending statements and
verification queries are bounded by `M`. -/
private structure AttestForgeInv (M k : ℕ) (s : AttestForgeFull) : Prop where
  enclaves : ∀ e ∈ s.slots.enclaves,
    e.1.length ≤ M ∧ e.2.prog.length ≤ M ∧ e.2.epoch ≤ k
  pendingAttest : ∀ stmt, s.slots.pendingAttest = some stmt →
    stmt.eid.length ≤ M ∧ stmt.prog.length ≤ M ∧ stmt.inp.length ≤ M ∧ stmt.out.length ≤ M
  pendingVerify : ∀ req, s.slots.pendingVerify = some req →
    (encVerifyRequest req).length ≤ M

private theorem attestForgeInv_mono {M k k' : ℕ} {s : AttestForgeFull}
    (h : AttestForgeInv M k s) (hk : k ≤ k') : AttestForgeInv M k' s :=
  ⟨fun e he => let ⟨h1, h2, h3⟩ := h.enclaves e he; ⟨h1, h2, h3.trans hk⟩,
    h.pendingAttest, h.pendingVerify⟩

private theorem attestForgeInv_init (M : ℕ) (pub : List Bool × List Bool) :
    AttestForgeInv M 0 ⟨{}, pub, {}⟩ :=
  ⟨fun _ h => (List.not_mem_nil h).elim, (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem length_encQuoteClaim_le {M : ℕ} {stmt : QuoteClaim}
    (h1 : stmt.eid.length ≤ M) (h2 : stmt.prog.length ≤ M)
    (h3 : stmt.inp.length ≤ M) (h4 : stmt.out.length ≤ M) :
    (encQuoteClaim stmt).length ≤ 8 * M + 4 := by
  obtain ⟨eid, prog, inp, out⟩ := stmt
  simp only at h1 h2 h3 h4
  enc_len [encQuoteClaim_apply, encQuoteClaimFields]

private theorem length_install_query_le {M : ℕ} {eid prog : List Bool}
    (hq : (attestIOPort.query (.install eid prog)).length ≤ M) :
    eid.length ≤ M ∧ prog.length ≤ M := by
  have hq' : (attestIOPort.query (.install eid prog)).length =
      2 * eid.length + prog.length + 4 := by
    enc_len [attestIOPort, WordPort.ofDecoder, encAttestInput_apply, encAttestInput_toSum,
      encAttestInputPayload]
  omega

private theorem length_sealState_query_le {M : ℕ} {eid payload : List Bool}
    (hq : (attestIOPort.query (.sealState eid payload)).length ≤ M) :
    eid.length ≤ M ∧ payload.length ≤ M := by
  have hq' : (attestIOPort.query (.sealState eid payload)).length =
      2 * eid.length + payload.length + 7 := by
    enc_len [attestIOPort, WordPort.ofDecoder, encAttestInput_apply, encAttestInput_toSum,
      encAttestInputPayload]
  omega

private theorem attestForgeOnHost_install_preserves {M k : ℕ} {eid prog : List Bool}
    {s : AttestForgeFull} (hq : (attestIOPort.query (.install eid prog)).length ≤ M)
    (hinv : AttestForgeInv M k s) :
    AttestForgeInv M (k + 1)
        ⟨(s.slots.onHost true (attestForgePub s) (.install eid prog)).2, s.pub, s.forge⟩ ∧
      (encAttestForgeFull
          ⟨(s.slots.onHost true (attestForgePub s) (.install eid prog)).2, s.pub, s.forge⟩).length ≤
        (encAttestForgeFull s).length + (128 * M + 128) := by
  obtain ⟨heid, hprog⟩ := length_install_query_le hq
  cases hget : s.slots.getEnclave eid with
  | some r =>
    simpa only [AttestSlots.onHost, hget] using
      ⟨attestForgeInv_mono hinv (Nat.le_succ k), Nat.le_add_right _ _⟩
  | none =>
    simp only [AttestSlots.onHost, hget]
    refine ⟨⟨fun e he => ?_, hinv.pendingAttest, hinv.pendingVerify⟩, ?_⟩
    · rcases mem_upsertAssoc_cases he with rfl | hold
      · exact ⟨heid, hprog, Nat.zero_le _⟩
      · exact (attestForgeInv_mono hinv (Nat.le_succ k)).enclaves e hold
    · have h0 : (encNat 0).length = 0 := rfl
      have hup := length_encList_upsertAssoc_le (encProd encBits encEnclaveRecord) eid
        { prog := prog } s.slots.enclaves
      have hrec : (encProd encBits encEnclaveRecord (eid, { prog := prog })).length ≤
          2 * eid.length + 2 * prog.length + 10 := by
        enc_len [encEnclaveRecord_apply, encEnclaveRecordFields, h0]
      rw [length_encAttestForgeFull, length_encAttestForgeFull]
      dsimp only [AttestSlots.setEnclave]
      omega

private theorem attestForgeOnHost_attest_preserves {M k : ℕ} {eid inp out : List Bool}
    {s : AttestForgeFull} (hq : (attestIOPort.query (.attest eid inp out)).length ≤ M)
    (hinv : AttestForgeInv M k s) :
    AttestForgeInv M (k + 1)
        ⟨(s.slots.onHost true (attestForgePub s) (.attest eid inp out)).2, s.pub, s.forge⟩ ∧
      (encAttestForgeFull
          ⟨(s.slots.onHost true (attestForgePub s) (.attest eid inp out)).2,
            s.pub, s.forge⟩).length ≤
        (encAttestForgeFull s).length + (128 * M + 128) := by
  have hql : eid.length ≤ M ∧ inp.length ≤ M ∧ out.length ≤ M := by
    have hq' : (attestIOPort.query (.attest eid inp out)).length =
        2 * eid.length + 2 * inp.length + out.length + 6 := by
      enc_len [attestIOPort, WordPort.ofDecoder, encAttestInput_apply, encAttestInput_toSum,
        encAttestInputPayload]
    omega
  cases hget : s.slots.getEnclave eid with
  | none =>
    simpa only [AttestSlots.onHost, hget] using
      ⟨attestForgeInv_mono hinv (Nat.le_succ k), Nat.le_add_right _ _⟩
  | some r =>
    have hrp : r.prog.length ≤ M := (hinv.enclaves _ (List.mem_of_lookup_eq_some hget)).2.1
    simp only [AttestSlots.onHost, hget]
    split_ifs
    · refine ⟨⟨(attestForgeInv_mono hinv (Nat.le_succ k)).enclaves, fun stmt hst => ?_,
          hinv.pendingVerify⟩, ?_⟩
      · obtain rfl := Option.some.inj hst
        exact ⟨hql.1, hrp, hql.2.1, hql.2.2⟩
      · have hstmt := length_encQuoteClaim_le (stmt := ⟨eid, r.prog, inp, out⟩)
          hql.1 hrp hql.2.1 hql.2.2
        rw [length_encAttestForgeFull, length_encAttestForgeFull]
        enc_len
    · exact ⟨attestForgeInv_mono hinv (Nat.le_succ k), Nat.le_add_right _ _⟩

private theorem attestForgeOnHost_seal_preserves {M k : ℕ} {eid payload : List Bool}
    {s : AttestForgeFull} (hk : k < M)
    (hq : (attestIOPort.query (.sealState eid payload)).length ≤ M)
    (hinv : AttestForgeInv M k s) :
    AttestForgeInv M (k + 1)
        ⟨(s.slots.onHost true (attestForgePub s) (.sealState eid payload)).2, s.pub, s.forge⟩ ∧
      (encAttestForgeFull
          ⟨(s.slots.onHost true (attestForgePub s) (.sealState eid payload)).2,
            s.pub, s.forge⟩).length ≤
        (encAttestForgeFull s).length + (128 * M + 128) := by
  obtain ⟨heid, hpay⟩ := length_sealState_query_le hq
  cases hget : s.slots.getEnclave eid with
  | none =>
    simpa only [AttestSlots.onHost, hget] using
      ⟨attestForgeInv_mono hinv (Nat.le_succ k), Nat.le_add_right _ _⟩
  | some r =>
    obtain ⟨_, hrp, hre⟩ := hinv.enclaves _ (List.mem_of_lookup_eq_some hget)
    dsimp only at hrp hre
    have hepoch : (encNat (r.epoch + 1)).length ≤ M :=
      (length_encNat_le_self (r.epoch + 1)).trans (by omega)
    simp only [AttestSlots.onHost, hget]
    refine ⟨⟨fun e he => ?_, hinv.pendingAttest, hinv.pendingVerify⟩, ?_⟩
    · rcases mem_upsertAssoc_cases he with rfl | hold
      · exact ⟨heid, hrp, Nat.succ_le_succ hre⟩
      · exact (attestForgeInv_mono hinv (Nat.le_succ k)).enclaves e hold
    · have hup := length_encList_upsertAssoc_le (encProd encBits encEnclaveRecord) eid
        { r with epoch := r.epoch + 1, sealed := some payload } s.slots.enclaves
      have hrec : (encProd encBits encEnclaveRecord
          (eid, { r with epoch := r.epoch + 1, sealed := some payload })).length ≤ 8 * M + 8 := by
        enc_len [encEnclaveRecord_apply, encEnclaveRecordFields]
      have hblob : (encSealedBlob
          { eid := eid, prog := r.prog, epoch := r.epoch + 1, payload := payload }).length ≤
          8 * M + 8 := by
        enc_len [encSealedBlob_apply, encSealedBlobFields]
      rw [length_encAttestForgeFull, length_encAttestForgeFull]
      dsimp only [AttestSlots.setEnclave]
      enc_len

private theorem attestForgeIdle_preserves {M k d : ℕ} {s s' : AttestForgeFull}
    (hinv : AttestForgeInv M k s)
    (hlen : (encAttestForgeFull s').length = (encAttestForgeFull s).length)
    (henc : s'.slots.enclaves = s.slots.enclaves := by rfl)
    (hpa : s'.slots.pendingAttest = s.slots.pendingAttest := by rfl)
    (hpv : s'.slots.pendingVerify = s.slots.pendingVerify := by rfl) :
    AttestForgeInv M (k + 1) s' ∧
      (encAttestForgeFull s').length ≤ (encAttestForgeFull s).length + d :=
  ⟨⟨henc ▸ (attestForgeInv_mono hinv (Nat.le_succ k)).enclaves, hpa ▸ hinv.pendingAttest,
    hpv ▸ hinv.pendingVerify⟩, hlen ▸ Nat.le_add_right _ d⟩

private theorem attestForgeOnHost_preserves {M k : ℕ} {x : AttestInput} {s : AttestForgeFull}
    (hk : k < M) (hq : (attestIOPort.query x).length ≤ M) (hinv : AttestForgeInv M k s) :
    AttestForgeInv M (k + 1) ⟨(s.slots.onHost true (attestForgePub s) x).2, s.pub, s.forge⟩ ∧
      (encAttestForgeFull
          ⟨(s.slots.onHost true (attestForgePub s) x).2, s.pub, s.forge⟩).length ≤
        (encAttestForgeFull s).length + (128 * M + 128) := by
  cases x with
  | keyGen =>
    dsimp only [AttestSlots.onHost]
    split_ifs <;> exact attestForgeIdle_preserves hinv (by simp only [length_encAttestForgeFull])
  | install eid prog => exact attestForgeOnHost_install_preserves hq hinv
  | attest eid inp out => exact attestForgeOnHost_attest_preserves hq hinv
  | sealState eid payload => exact attestForgeOnHost_seal_preserves hk hq hinv
  | unsealState eid blob =>
    rw [AttestSlots.onHost_unsealState_snd]
    exact ⟨attestForgeInv_mono hinv (Nat.le_succ k), Nat.le_add_right _ _⟩
  | pollParams | pollQuote | verify _ _ _ _ | pollVerify =>
    exact ⟨attestForgeInv_mono hinv (Nat.le_succ k), Nat.le_add_right _ _⟩

private theorem attestForgeOnInput_preserves {M k : ℕ} {i : Fin 2} {x : AttestInput}
    {s : AttestForgeFull} (hk : k < M) (hq : (attestIOPort.query x).length ≤ M)
    (hinv : AttestForgeInv M k s) :
    AttestForgeInv M (k + 1) (attestForgeOnInput i x s).2 ∧
      (encAttestForgeFull (attestForgeOnInput i x s).2).length ≤
        (encAttestForgeFull s).length + (128 * M + 128) := by
  by_cases hi : i = 0
  · simpa only [attestForgeOnInput, AttestSlots.onInput, hi, ↓reduceIte] using
      attestForgeOnHost_preserves hk hq hinv
  · simp only [attestForgeOnInput, AttestSlots.onInput, hi, ↓reduceIte]
    cases x with
    | verify pk hk' stmt quote =>
      have hreq : (encVerifyRequest ⟨pk, hk', stmt, quote⟩).length ≤ M := by
        have hq' : (attestIOPort.query (.verify pk hk' stmt quote)).length =
            (encVerifyRequest ⟨pk, hk', stmt, quote⟩).length + 8 := by
          enc_len [attestIOPort, WordPort.ofDecoder, encAttestInput_apply, encAttestInput_toSum,
            encAttestInputPayload, encVerifyRequest_apply, encVerifyRequestFields]
        omega
      simp only [AttestSlots.onVerifier]
      split_ifs
      · refine ⟨⟨(attestForgeInv_mono hinv (Nat.le_succ k)).enclaves, hinv.pendingAttest,
            fun req hst => ?_⟩, ?_⟩
        · obtain rfl := Option.some.inj hst
          exact hreq
        · rw [length_encAttestForgeFull, length_encAttestForgeFull]
          enc_len
      · exact ⟨attestForgeInv_mono hinv (Nat.le_succ k), Nat.le_add_right _ _⟩
    | keyGen | pollParams | install _ _ | attest _ _ _ | pollQuote | sealState _ _
      | unsealState _ _ | pollVerify =>
      simp only [AttestSlots.onVerifier]
      exact ⟨attestForgeInv_mono hinv (Nat.le_succ k), Nat.le_add_right _ _⟩

private theorem attestForgeNetWord_preserves (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {M k limit : ℕ} {nq : AttestNetQ}
    {s : AttestForgeFull} (hinv : AttestForgeInv M k s) {res : AttestNetR × AttestForgeFull}
    (hres : res ∈ OracleComp.support (attestForgeNetWord S H limit s nq)) :
    AttestForgeInv M (k + 1) res.2 ∧
      (encAttestForgeFull res.2).length ≤
        (encAttestForgeFull s).length + (128 * M + 4 * limit + 128) := by
  cases nq with
  | tickKeyGen =>
    supp_cases hres [attestForgeNetWord, attestForgeTickKeyGen]
    split_ifs <;> exact attestForgeIdle_preserves hinv (by simp only [length_encAttestForgeFull])
  | getSecretKey | listEnclaves =>
    supp_cases hres [attestForgeNetWord]
    exact ⟨attestForgeInv_mono hinv (Nat.le_succ k), Nat.le_add_right _ _⟩
  | tickAttest =>
    simp only [attestForgeNetWord] at hres
    split_ifs at hres with hneed
    · supp_cases hres with ⟨_, ⟨reply, -, rfl⟩, rfl⟩
      have hcut : (List.take limit reply).length ≤ limit := List.length_take_le limit reply
      cases hpa : s.slots.pendingAttest with
      | none => simp [attestForgeNeedsSign, hpa] at hneed
      | some stmt =>
        obtain ⟨h1, h2, h3, h4⟩ := hinv.pendingAttest stmt hpa
        have hst := length_encQuoteClaim_le h1 h2 h3 h4
        refine ⟨⟨(attestForgeInv_mono hinv (Nat.le_succ k)).enclaves,
            (fun _ h => by cases h), hinv.pendingVerify⟩, ?_⟩
        rw [length_encAttestForgeFull, length_encAttestForgeFull]
        enc_len [attestForgeAfterSign, hpa, Option.getD_some]
    · supp_cases hres
      exact ⟨attestForgeInv_mono hinv (Nat.le_succ k), Nat.le_add_right _ _⟩
  | tickVerify =>
    supp_cases hres [attestForgeNetWord]
    rcases hpv : s.slots.pendingVerify with _ | ⟨pk, hk', stmt, quote⟩
    · simpa only [attestForgeTickVerify, hpv] using
        ⟨attestForgeInv_mono hinv (Nat.le_succ k), Nat.le_add_right _ _⟩
    · have hreq := hinv.pendingVerify _ hpv
      simp only [attestForgeTickVerify, hpv]
      split_ifs <;>
        refine ⟨⟨(attestForgeInv_mono hinv (Nat.le_succ k)).enclaves, hinv.pendingAttest,
          (fun _ h => by cases h)⟩, by
            rw [length_encAttestForgeFull, length_encAttestForgeFull]
            enc_len [encVerifyRequest_apply, encVerifyRequestFields] at hreq ⊢⟩

private theorem length_attestIOPort_le_party (q : Fin 2 × AttestInput) :
    (attestIOPort.query q.2).length ≤ (attestPartyPort.query q).length := by
  have h := length_encProd (encFinEnum (Fin 2)) attestIOPort.query q
  change (attestIOPort.query q.2).length ≤
    (encProd (encFinEnum (Fin 2)) attestIOPort.query q).length
  omega

private theorem length_attestIOPort_le_realNet (q : Fin 2 × AttestInput) :
    (attestIOPort.query q.2).length ≤ (attestRealNetPort.query (.inl q)).length := by
  have h1 := length_attestIOPort_le_party q
  change (attestIOPort.query q.2).length ≤ (false :: attestPartyPort.query q).length
  simp only [List.length_cons]
  omega

/-! ### The cut forger and its strict oracle-PPT certificate -/

/-- Word-level cut quote forger extracted from `(C, Z, draw, cut, cap)`. Given `(κ, pub)`, it
decodes `(pk, hk) := decAttestPubKey.decode pub`, samples `z ← draw κ`, runs `Z κ z` (reading at
most `cap ⟨κ, 0, z⟩` bits per reply) against `routeCorrupt C (attestForgeFamily S H κ C)` (reading
at most `cut ⟨κ, 0, z⟩` bits per external quote-oracle reply), and outputs the latched forgery. -/
@[expose] noncomputable def attestCutForger (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (C : Finset (Fin 2))
    (Z : Environment 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR))
    (draw : Computational.Sampler) (cut cap : EnvParam → ℕ) : QuoteForger :=
  fun κ pub =>
    (fun out : Bool × List Bool =>
        match attestForgeCodec.decode out.2 with
        | (_, _, forge) =>
          forge.latch.getD ({ eid := [], prog := [], inp := [], out := [] }, [])) <$>
      (ProbOracleComp.sample (draw κ) >>= fun z =>
        (wordRunFrom (fun κ C => routeCorrupt C (attestForgeFamily S H κ C))
          WordInterface.unitBits attestPartyPort attestRealNetPort
          (fun _ _ => attestForgeCodec) Z
          (fun e => ⟨e.secParam, cut e, C⟩) (fun e => ⟨e.secParam, cap e, e.aux⟩) ⟨κ, 0, z⟩
          (attestForgeCodec.enc ({}, (decAttestPubKey.decode pub, {}))) :
            FunctionOracleComp Unit (Bool × List Bool)))

private structure AttestForgerCall : Type where
  secParam : ℕ
  pub : List Bool
  aux : List Bool

private enc_structure encAttestForgerCall : AttestForgerCall where
  secParam : encUnary,
  pub : encBits,
  aux : encBits

private theorem attestRoutedForgeWord_preserves (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {C : Finset (Fin 2)} {limit M k : ℕ}
    {req : (Unit ⊕ Unit) × List Bool} {s : AttestForgeFull}
    (hk : k < M) (hinv : AttestForgeInv M k s)
    (hparty : (attestPartyPort.query (attestPartyPort.queryDecoder.decode req.2)).length ≤ M)
    (hnet : (attestRealNetPort.query (attestRealNetPort.queryDecoder.decode req.2)).length ≤ M)
    {res : List Bool × List Bool}
    (hres : res ∈ OracleComp.support (attestRoutedForgeWord S H C limit req.1 req.2 s)) :
    (∃ s' : AttestForgeFull, res.2 = encAttestForgeFull s' ∧ AttestForgeInv M (k + 1) s') ∧
      res.2.length ≤ (encAttestForgeFull s).length + (128 * M + 4 * limit + 128) := by
  dsimp only [attestRoutedForgeWord] at hres
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · split_ifs at hres with hmem <;> supp_cases hres
    · exact ⟨⟨s, rfl, attestForgeInv_mono hinv (Nat.le_succ k)⟩, Nat.le_add_right _ _⟩
    · obtain ⟨hinv', hgro⟩ :=
        attestForgeOnInput_preserves hk ((length_attestIOPort_le_party _).trans hparty) hinv
      exact ⟨⟨_, rfl, hinv'⟩, hgro.trans (by omega)⟩
  · cases hdec : attestRealNetPort.queryDecoder.decode w with
    | inl q =>
      simp only [hdec] at hres hnet
      split_ifs at hres with hmem <;> supp_cases hres
      · obtain ⟨hinv', hgro⟩ :=
          attestForgeOnInput_preserves hk ((length_attestIOPort_le_realNet q).trans hnet) hinv
        exact ⟨⟨_, rfl, hinv'⟩, hgro.trans (by omega)⟩
      · exact ⟨⟨s, rfl, attestForgeInv_mono hinv (Nat.le_succ k)⟩, Nat.le_add_right _ _⟩
    | inr nq =>
      supp_cases hres [hdec] with ⟨r, hr, rfl⟩
      obtain ⟨hinv', hgro⟩ := attestForgeNetWord_preserves S H hinv hr
      exact ⟨⟨r.2, rfl, hinv'⟩, hgro⟩

private theorem isOraclePPTOn_attestWordHandle (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (C : Finset (Fin 2)) {cut : EnvParam → ℕ}
    (hcut : ComputableInPolyTime cut encEnvParam encUnary) :
    IsOraclePPTOn
      (encHandlerCall encAttestForgerCall (encFinite attestExec.Channel) encBits)
      (encProd encBits encBits)
      (fun y : AttestForgerCall × (attestExec.Channel × List Bool) × List Bool =>
        wordHandle (fun κ C => routeCorrupt C (attestForgeFamily S H κ C))
          WordInterface.unitBits attestExec (fun _ _ => attestForgeCodec)
          ⟨y.1.secParam, cut ⟨y.1.secParam, 0, y.1.aux⟩, C⟩ y.2.1 y.2.2) := by
  let param : AttestForgerCall → PPTParam 2 :=
    fun x => ⟨x.secParam, cut ⟨x.secParam, 0, x.aux⟩, C⟩
  have : ComputableInPolyTime (fun _ : AttestForgerCall => C) encAttestForgerCall
      (encFinite (Finset (Fin 2))) := ComputableInPolyTime.const C
  exact ((isOraclePPTOn_attestRoutedForgeWord S hH C).preprocess
    (prepare := fun y : AttestForgerCall × ((Unit ⊕ Unit) × List Bool) × List Bool =>
      (⟨param y.1, y.2.1.1, y.2.1.2, y.2.2⟩ : AttestForgeCall))
    (by
      change ComputableInPolyTime _
        (encHandlerCall encAttestForgerCall (encFinite (Unit ⊕ Unit)) encBits) _
      realize_ppt [encHandlerCall, param])).of_eq fun ⟨x, req, st⟩ =>
    (wordHandle_attestForgeRouted S H (param x) req st).symm

private theorem exists_attestQuery_poly_bound :
    ∃ c d : ℕ, ∀ w : List Bool,
      (attestPartyPort.query (attestPartyPort.queryDecoder.decode w)).length ≤
          c * (w.length + 1) ^ d ∧
        (attestRealNetPort.query (attestRealNetPort.queryDecoder.decode w)).length ≤
          c * (w.length + 1) ^ d := by
  obtain ⟨cP, dP, hP⟩ := (by realize_ppt : ComputableInPolyTime
    (fun w => attestPartyPort.query (attestPartyPort.queryDecoder.decode w))
    encBits encBits).polyBounded_length.exists_le
  obtain ⟨cN, dN, hN⟩ := (by realize_ppt : ComputableInPolyTime
    (fun w => attestRealNetPort.query (attestRealNetPort.queryDecoder.decode w))
    encBits encBits).polyBounded_length.exists_le
  exact ⟨cP + cN, max dP dN, fun w =>
    ⟨(hP w).trans (Nat.mul_le_mul (Nat.le_add_right cP cN)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dP dN))),
     (hN w).trans (Nat.mul_le_mul (Nat.le_add_left cN cP)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dP dN)))⟩⟩

private theorem isOraclePPTOn_attestForgeRun (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (C : Finset (Fin 2))
    {Z : Environment 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR)}
    (hZ : Z.IsPPT attestPartyPort attestRealNetPort)
    {cut cap : EnvParam → ℕ}
    (hcut : ComputableInPolyTime cut encEnvParam encUnary)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    IsOraclePPTOn (Operation := Unit) encAttestForgerCall (encProd encBool encBits)
      (fun x : AttestForgerCall =>
        wordRunFrom (fun κ C => routeCorrupt C (attestForgeFamily S H κ C))
          WordInterface.unitBits attestPartyPort attestRealNetPort
          (fun _ _ => attestForgeCodec) Z
          (fun e => ⟨e.secParam, cut e, C⟩) (fun e => ⟨e.secParam, cap e, e.aux⟩)
          ⟨x.secParam, 0, x.aux⟩
          (attestForgeCodec.enc ({}, (decAttestPubKey.decode x.pub, {})))) := by
  let envOf : AttestForgerCall → EnvParam := fun x => ⟨x.secParam, 0, x.aux⟩
  let envP : AttestForgerCall → EnvParam := fun x => ⟨x.secParam, cap (envOf x), x.aux⟩
  have hEnvP : ComputableInPolyTime envP encAttestForgerCall encEnvParam := by
    realize_ppt [envP, envOf]
  have hCutX : ComputableInPolyTime (fun x => cut (envOf x)) encAttestForgerCall encUnary := by
    realize_ppt [envOf]
  obtain ⟨qC, qD, hqb⟩ := hZ.query_bounds
  let Q (x : AttestForgerCall) : ℕ := qC * ((encEnvParam (envP x)).length + 1) ^ qD
  have hQ : ComputableInPolyTime Q encAttestForgerCall encUnary := by
    have := hEnvP.encoding_comp
    realize_ppt [Q]
  obtain ⟨cN, dN, hnorm⟩ := exists_attestQuery_poly_bound
  let M (x : AttestForgerCall) : ℕ := Q x + cN * (Q x + 1) ^ dN
  have hM_poly : PolyBounded (fun x => (encAttestForgerCall x).length) M := by growth_poly
  refine hZ.run_interpret_preprocess_open_of_budget
    (operationEncoding := encFinite attestExec.Channel) (prepare := envP)
    (handler := fun x req st =>
      wordHandle (fun κ C => routeCorrupt C (attestForgeFamily S H κ C))
        WordInterface.unitBits attestExec (fun _ _ => attestForgeCodec)
        ⟨x.secParam, cut (envOf x), C⟩ req st)
    (initial := fun x => attestForgeCodec.enc ({}, (decAttestPubKey.decode x.pub, {})))
    (budget := Q) (growth := fun x => 128 * M x + 4 * cut (envOf x) + 128)
    hEnvP (isOraclePPTOn_attestWordHandle S hH C hcut)
    (by realize_ppt [attestForgeCodec, WordCodec.ofDecoder, decAttestForgeFullTuple]) hQ
    (fun x => (hqb (envP x)).1) (fun x => (hqb (envP x)).2)
    (fun x k st => ∃ s : AttestForgeFull, st = encAttestForgeFull s ∧ AttestForgeInv (M x) k s)
    (fun x => ⟨⟨{}, decAttestPubKey.decode x.pub, {}⟩, rfl,
      attestForgeInv_init (M x) (decAttestPubKey.decode x.pub)⟩) (by growth_poly)
    fun x k req st hk hreq ⟨s, hst, hinv⟩ res hres => ?_
  subst hst
  have hwh := wordHandle_attestForgeRouted S H ⟨x.secParam, cut (envOf x), C⟩ req
    (encAttestForgeFull s)
  rw [hwh, decAttestForgeFull.decode_enc] at hres
  have hstep : cN * (req.2.length + 1) ^ dN ≤ M x :=
    (Nat.mul_le_mul_left cN (Nat.pow_le_pow_left (Nat.add_le_add_right hreq 1) dN)).trans
      (Nat.le_add_left _ _)
  exact attestRoutedForgeWord_preserves S H (lt_of_lt_of_le hk (Nat.le_add_right _ _)) hinv
    ((hnorm req.2).1.trans hstep) ((hnorm req.2).2.trans hstep) hres

/-- Uniform strict oracle-PPT certificate for `attestCutForger`: for any polynomial-time hash `H`,
strict-PPT environment `Z`, strict-PPT auxiliary-input sampler `draw`, and polynomial-time caps
`cut` and `cap`, `attestCutForger S H C Z draw cut cap` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_attestCutForger (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (C : Finset (Fin 2))
    {Z : Environment 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR)}
    (hZ : Z.IsPPT attestPartyPort attestRealNetPort)
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw)
    {cut cap : EnvParam → ℕ}
    (hcut : ComputableInPolyTime cut encEnvParam encUnary)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    IsOraclePPT encQuoteForgery (attestCutForger S H C Z draw cut cap) := by
  have := (isOraclePPTOn_attestForgeRun S hH C hZ hcut hcap).preprocess
    (input := encProd (encProd encUnary encBits) encBits)
    (prepare := fun p : (ℕ × List Bool) × List Bool => (⟨p.1.1, p.1.2, p.2⟩ : AttestForgerCall))
    (by realize_ppt)
  realize_ppt [attestCutForger, attestForgeCodec, WordCodec.ofDecoder, decAttestForgeFullTuple]

end

end Cslib.Crypto.Protocols.UC.Attestation
