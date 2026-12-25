/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordState
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Protocol
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwineConcrete
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Association-List Word State and UC Equivalence for `authGMW2WordProtocol`

Defines the association-list party word state `AGMWPartyWordState`, two-party hybrid state
`AGMW2HybridWordState`, hybrid protocol `authGMW2HybridWord cap`, and composed protocol
`authGMW2WordProtocol cap := compose (authGMW2HybridWord cap) (fHComMulWord (authGMW2MulCap
cap)).toProtocol` (`#1212`), together with exact UC execution equivalence against
`authGMW2Protocol cap`. Strict-PPT certificates are proved in `AuthGMWFromHComMul.WordState`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AGMWPartyWordState`, `AGMW2HybridWordState`: association-list
  two-party hybrid state mirroring `Fin 2 → AGMWPartyState`.
* `Cslib.Crypto.Protocols.UC.authGMW2HybridWord`: word-state hybrid protocol counterpart of
  `authGMW2Hybrid cap`.
* `Cslib.Crypto.Protocols.UC.authGMW2WordProtocol`: composed `fHComMulWord`-hybrid word-state
  protocol matching `authGMW2Protocol cap`.

## Main results

* `Cslib.Crypto.Protocols.UC.agmwNetHandleWord_local_c_indep`,
  `Cslib.Crypto.Protocols.UC.agmwNetHandleWord_local_peer_indep`: `C`-independence and single-party
  state isolation for all six non-barrier outer-network activations on `AGMW2HybridWordState`.
* `Cslib.Crypto.Protocols.UC.eval_exec_compose_authGMW2HybridWord_eq`: exact UC execution
  equivalence when replacing `authGMW2Hybrid cap` by `authGMW2HybridWord cap` over any subroutine.
* `Cslib.Crypto.Protocols.UC.eval_exec_authGMW2WordProtocol_eq`: exact UC execution equivalence
  between `authGMW2WordProtocol cap` and `authGMW2Protocol cap`.

## Scope and guarantees

All definitions operate in this library's two-party, static-corruption, pull-based UC model
(`Execution.lean`, `Composition.lean`). No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

Every party-port input (`AGMWPartyWordState.stepInput`) and every non-barrier outer-network
activation (`netInitZeroWord`, `netStartWireWord`, `netFinishAndShareWord`, `netStartOpenWord`,
`netSendOpenWord`, `netFinalizeOpenWord`, where `q.localOwner? = some i`) depends only on
whether `i ∈ C` (`agmwNetHandleWord_local_c_indep`) and reads/updates only `st.partyList i`
independently of the peer's word state (`agmwNetHandleWord_local_peer_indep`). Port-`i` query
locality is proved on `agmwPartyLocalStep` in `Protocol.lean`
(`queriesSatisfy_agmwPartyLocalStep`).
Mirroring upstream `authGMW2Hybrid` (intermediate `#1212` idealizations over `fHComMulWord` alone,
without an explicit authenticated channel/broadcast hybrid or per-party wire delivery in
`fAuthGMW`), two outer-network activations remain non-local and `C`-dependent:

* `netFinalizeWireWord` (`AGMWNetQ.finalizeWire w op`): evaluates `netMaybeCanFinalizeWord` on both
  `st.party0` and `st.party1` in one monolithic activation, reading both honest parties' private
  uncommunicated `wireCmd` lists (`agmwFinalizeGuardWord`), short-circuiting `if i ∈ C then pure
  true`, and atomically marking `ready` for all honest parties via `agmwSetReadyWord` iff
  `(ok0 && ok1) = true`.
* `AGMWNetQ.abort` (`agmwSetAbortWord`): branches directly on `0 ∈ C ∨ 1 ∈ C` (i.e. `C.Nonempty`)
  with zero `fHComMulWord` calls (no-op at `C = ∅`; marks the sole honest party aborted when
  `|C| = 1`).

Full decoupling into per-party `finalizeWire`/`abort` activations over a modelled authenticated
channel and per-party wire delivery in `fAuthGMW` remains open under `#1212`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 treat malicious security via the GMW zero-knowledge
  compiler (this construction instead evaluates Boolean circuits via committed authenticated
  shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-- Association-list word state mirroring one party's `AGMWPartyState` in `authGMW2Hybrid`. -/
structure AGMWPartyWordState : Type where
  /-- Association list of committed wire commands `(w, op)` (head wins). -/
  wireCmd : List (ℕ × AuthGMWWireOp 2) := []
  /-- Association list of local input bits `(w, b)` (head wins). -/
  inputVal : List (ℕ × Bool) := []
  /-- Monotone log of local open votes `(w, r)`. -/
  openVote : List (ℕ × Fin 2) := []
  /-- Whether this party has committed its `agmwSlotZero` dummy `false` share. -/
  zeroCommitted : Bool := false
  /-- Monotone log of started wire indices `w`. -/
  started : List ℕ := []
  /-- Monotone log of wire indices `w` whose output share has been committed. -/
  shareCommitted : List ℕ := []
  /-- Association list of locally held additive shares `(w, b)` (head wins). -/
  share : List (ℕ × Bool) := []
  /-- Monotone log of finalized wire indices `w`. -/
  ready : List ℕ := []
  /-- Monotone log of started output-opening pairs `(w, r)`. -/
  openStarted : List (ℕ × Fin 2) := []
  /-- Monotone log of sent output-opening pairs `(w, r)`. -/
  openSent : List (ℕ × Fin 2) := []
  /-- Association list of finalized opened wire bits `(w, b)` (head wins). -/
  opened : List (ℕ × Bool) := []
  /-- Sticky abort flag. -/
  aborted : Bool := false
  deriving DecidableEq, Repr

/-- Combined two-party association-list word state mirroring `Fin 2 → AGMWPartyState`. -/
structure AGMW2HybridWordState : Type where
  /-- Party `0` local word state. -/
  party0 : AGMWPartyWordState := {}
  /-- Party `1` local word state. -/
  party1 : AGMWPartyWordState := {}
  deriving DecidableEq, Repr

/-- Interpret an association-list party word state as `AGMWPartyState`. -/
@[expose] def AGMWPartyWordState.toAGMWPartyState (p : AGMWPartyWordState) : AGMWPartyState where
  wireCmd w := p.wireCmd.lookup w
  inputVal w := p.inputVal.lookup w
  openVote w r := p.openVote.contains (w, r)
  zeroCommitted := p.zeroCommitted
  started w := p.started.contains w
  shareCommitted w := p.shareCommitted.contains w
  share w := (p.share.lookup w).getD false
  ready w := p.ready.contains w
  openStarted w r := p.openStarted.contains (w, r)
  openSent w r := p.openSent.contains (w, r)
  opened w := p.opened.lookup w
  aborted := p.aborted

/-- Read party `i`'s local word state from `AGMW2HybridWordState`. -/
@[expose] def AGMW2HybridWordState.partyList (st : AGMW2HybridWordState) (i : Fin 2) :
    AGMWPartyWordState :=
  if i = 0 then st.party0 else st.party1

/-- Update party `i`'s local word state in `AGMW2HybridWordState`. -/
@[expose] def AGMW2HybridWordState.setParty (st : AGMW2HybridWordState) (i : Fin 2)
    (p : AGMWPartyWordState) : AGMW2HybridWordState :=
  if i = 0 then { st with party0 := p } else { st with party1 := p }

/-- Interpret `AGMW2HybridWordState` as the per-party table `Fin 2 → AGMWPartyState`. -/
@[expose] def AGMW2HybridWordState.toAGMW2HybridState (st : AGMW2HybridWordState) :
    Fin 2 → AGMWPartyState :=
  fun i => (st.partyList i).toAGMWPartyState

/-- Field-wise extensionality for `AGMWPartyState`. -/
theorem agmwPartyState_eq {p₁ p₂ : AGMWPartyState}
    (h1 : p₁.wireCmd = p₂.wireCmd) (h2 : p₁.inputVal = p₂.inputVal)
    (h3 : p₁.openVote = p₂.openVote) (h4 : p₁.zeroCommitted = p₂.zeroCommitted)
    (h5 : p₁.started = p₂.started) (h6 : p₁.shareCommitted = p₂.shareCommitted)
    (h7 : p₁.share = p₂.share) (h8 : p₁.ready = p₂.ready)
    (h9 : p₁.openStarted = p₂.openStarted) (h10 : p₁.openSent = p₂.openSent)
    (h11 : p₁.opened = p₂.opened) (h12 : p₁.aborted = p₂.aborted) :
    p₁ = p₂ := by
  cases p₁; cases p₂
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rfl

/-- Word-state party-input transition mirroring `AGMWPartyState.onInput`. -/
@[expose] def AGMWPartyWordState.stepInput (c : ℕ) (i : Fin 2) (x : AuthGMWInput 2)
    (p : AGMWPartyWordState) : Option AuthGMWOutput × AGMWPartyWordState :=
  match x with
  | .commitInput w owner b =>
    if (decide (w < c) && (p.wireCmd.lookup w).isNone) = true then
      (none,
        { p with
          wireCmd := (w, .input owner) :: p.wireCmd
          inputVal := if i = owner then (w, b) :: p.inputVal else p.inputVal })
    else (none, p)
  | .gate w g =>
    if (decide (w < c) && g.inBounds c && (p.wireCmd.lookup w).isNone) = true then
      (none, { p with wireCmd := (w, .gate g) :: p.wireCmd })
    else (none, p)
  | .openTo w r =>
    if decide (w < c) = true then (none, { p with openVote := (w, r) :: p.openVote }) else (none, p)
  | .queryWire w =>
    if (decide (w < c) && p.ready.contains w) = true then (some .wireReady, p)
    else if p.aborted = true then (some .aborted, p)
    else (none, p)
  | .queryOpen w =>
    if (decide (w < c) && (p.opened.lookup w).isSome) = true then
      (Option.map .opened (p.opened.lookup w), p)
    else if p.aborted = true then (some .aborted, p)
    else (none, p)

/-- Check whether all wire dependencies of `op` are marked ready in `ready`. -/
@[expose] def agmwDepsReady (ready : List ℕ) : AuthGMWWireOp 2 → Bool
  | .input _ | .gate (.const _) => true
  | .gate (.not w₁) => ready.contains w₁
  | .gate (.xor w₁ w₂) | .gate (.and w₁ w₂) => ready.contains w₁ && ready.contains w₂

/-- Word-state guard for `AGMWNetQ.startWire`. -/
@[expose] def agmwStartWireGuardWord (c : ℕ) (p : AGMWPartyWordState) (w : ℕ)
    (op : AuthGMWWireOp 2) : Bool :=
  decide (w < c) && !p.aborted && !p.started.contains w && agmwDepsReady p.ready op

/-- Word-state guard for `AGMWNetQ.finishAndShare`. -/
@[expose] def agmwFinishAndGuardWord (c : ℕ) (p : AGMWPartyWordState) (w : ℕ) : Bool :=
  decide (w < c) && !p.aborted && p.started.contains w && !p.shareCommitted.contains w

/-- Word-state guard for `AGMWNetQ.finalizeWire`. -/
@[expose] def agmwFinalizeGuardWord (c : ℕ) (p : AGMWPartyWordState) (w : ℕ)
    (op : AuthGMWWireOp 2) : Bool :=
  decide (w < c) && !p.aborted && !p.ready.contains w && p.shareCommitted.contains w &&
    decide (p.wireCmd.lookup w = some op)

/-- Word-state guard for `AGMWNetQ.startOpen`. -/
@[expose] def agmwStartOpenGuardWord (c : ℕ) (p : AGMWPartyWordState) (w : ℕ) (r : Fin 2) : Bool :=
  decide (w < c) && !p.aborted && p.ready.contains w && p.zeroCommitted &&
    !p.openStarted.contains (w, r)

/-- Word-state guard for `AGMWNetQ.sendOpen`. -/
@[expose] def agmwSendOpenGuardWord (c : ℕ) (p : AGMWPartyWordState) (w : ℕ) (r : Fin 2) : Bool :=
  decide (w < c) && !p.aborted && p.openStarted.contains (w, r) && !p.openSent.contains (w, r)

/-- Word-state guard for `AGMWNetQ.finalizeOpen`. -/
@[expose] def agmwFinalizeOpenGuardWord
    (c : ℕ) (p : AGMWPartyWordState) (w : ℕ) (r : Fin 2) : Bool :=
  decide (w < c) && !p.aborted && p.openStarted.contains (w, r) && (p.opened.lookup w).isNone

/-- Word-state local additive share computation mirroring `agmwLocalShare`. -/
@[expose] def agmwLocalShareWord (i : Fin 2) (p : AGMWPartyWordState) (w : ℕ) :
    AuthGMWWireOp 2 → Bool
  | .input owner => if i = owner then (p.inputVal.lookup w).getD false else false
  | .gate (.const b) => if i = 0 then b else false
  | .gate (.not w₁) =>
    if i = 0 then !((p.share.lookup w₁).getD false) else (p.share.lookup w₁).getD false
  | .gate (.xor w₁ w₂) => (p.share.lookup w₁).getD false ^^ (p.share.lookup w₂).getD false
  | .gate (.and _ _) => false

/-- Intermediate `#1212` word-state helper: atomically marks wire `w` ready for all honest parties
in `AGMW2HybridWordState` (mirroring `agmwSetReady`). -/
@[expose] def agmwSetReadyWord (C : Finset (Fin 2)) (w : ℕ) (st : AGMW2HybridWordState) :
    AGMW2HybridWordState :=
  { party0 := if 0 ∈ C then st.party0 else { st.party0 with ready := w :: st.party0.ready }
    party1 := if 1 ∈ C then st.party1 else { st.party1 with ready := w :: st.party1.ready } }

/-- Intermediate `#1212` word-state helper: branches on `0 ∈ C ∨ 1 ∈ C` (i.e., `C.Nonempty`) with
no `fHComMulWord` call to mark the sole honest party aborted when `|C| = 1`, and is a no-op when
`C = ∅` (mirroring `agmwSetAbort`). -/
@[expose] def agmwSetAbortWord (C : Finset (Fin 2)) (st : AGMW2HybridWordState) :
    AGMW2HybridWordState :=
  if 0 ∈ C ∨ 1 ∈ C then
    { party0 := if 0 ∈ C then st.party0 else { st.party0 with aborted := true }
      party1 := if 1 ∈ C then st.party1 else { st.party1 with aborted := true } }
  else st

/-- Word-state `initZero` handler. -/
@[expose] def netInitZeroWord (C : Finset (Fin 2)) (i : Fin 2) (st : AGMW2HybridWordState) :
    ProbOracleComp AGMWSubSpec (AGMWNetR × AGMW2HybridWordState) :=
  if i ∈ C then pure (.ack, st)
  else
    let p := st.partyList i
    if (!p.zeroCommitted) = true then do
      let _ ← qAGMWSub i (.commit agmwSlotZero false)
      pure (.ack, st.setParty i { p with zeroCommitted := true })
    else pure (.ack, st)

/-- Word-state `startWire` handler. -/
@[expose] def netStartWireWord (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (w : ℕ)
    (op : AuthGMWWireOp 2) (st : AGMW2HybridWordState) :
    ProbOracleComp AGMWSubSpec (AGMWNetR × AGMW2HybridWordState) :=
  if i ∈ C then pure (.ack, st)
  else
    let p := st.partyList i
    if (agmwStartWireGuardWord c p w op && decide (p.wireCmd.lookup w = some op)) = true then
      match agmwAsAnd op with
      | some (w₁, w₂) => do
        let _ ← qAGMWSub i (.commit (agmwSlotLocAnd w)
          ((p.share.lookup w₁).getD false && (p.share.lookup w₂).getD false))
        let _ ← qAGMWSub i (.proveAnd (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w))
        let _ ← qAGMWSub i (.reqMul (agmwMulAB w) (agmwSpecAB w w₁ w₂))
        let _ ← qAGMWSub i (.reqMul (agmwMulBA w) (agmwSpecBA w w₁ w₂))
        pure (.ack, st.setParty i { p with started := w :: p.started })
      | none => do
        let sh := agmwLocalShareWord i p w op
        let _ ← qAGMWSub i (.commit (agmwSlotShare w) sh)
        let p' : AGMWPartyWordState :=
          { p with
            started := w :: p.started
            shareCommitted := w :: p.shareCommitted
            share := (w, sh) :: p.share }
        match agmwGateOpen i w op with
        | some (ids, _) => do
          let _ ← qAGMWSub i (.openLin ids)
          pure (.ack, st.setParty i p')
        | none => pure (.ack, st.setParty i p')
    else pure (.ack, st)

/-- Word-state `finishAndShare` handler. -/
@[expose] def netFinishAndShareWord (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (w : ℕ)
    (st : AGMW2HybridWordState) :
    ProbOracleComp AGMWSubSpec (AGMWNetR × AGMW2HybridWordState) :=
  if i ∈ C then pure (.ack, st)
  else
    let p := st.partyList i
    if agmwFinishAndGuardWord c p w = true then
      match p.wireCmd.lookup w with
      | some (.gate (.and w₁ w₂)) => do
        let r1 ← qAGMWSub i (.queryMul (agmwMulAB w))
        let r2 ← qAGMWSub i (.queryMul (agmwMulBA w))
        match agmwExtractMulShare r1, agmwExtractMulShare r2 with
        | some u1, some u2 => do
          let sh := (p.share.lookup w₁).getD false && (p.share.lookup w₂).getD false ^^ u1 ^^ u2
          let _ ← qAGMWSub i (.commit (agmwSlotShare w) sh)
          let _ ← qAGMWSub i (.openLin (agmwLinAnd w))
          let p' :=
            { p with
              shareCommitted := w :: p.shareCommitted
              share := (w, sh) :: p.share }
          pure (.ack, st.setParty i p')
        | _, _ => pure (.ack, st)
      | _ => pure (.ack, st)
    else pure (.ack, st)

/-- Intermediate `#1212` word-state finalization check (short-circuits to `pure true` for `i ∈ C`,
mirroring `agmwMaybeCanFinalize`). -/
@[expose] def netMaybeCanFinalizeWord (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (p : AGMWPartyWordState) (w : ℕ) (op : AuthGMWWireOp 2) : ProbOracleComp AGMWSubSpec Bool :=
  if i ∈ C then pure true
  else if agmwFinalizeGuardWord c p w op = true then agmwCheckPeer i w op
  else pure false

/-- Intermediate `#1212` monolithic word-state `finalizeWire` handler: inspects both `st.party0` and
`st.party1` (including uncommunicated `wireCmd` lists), short-circuits on `i ∈ C`, and atomically
updates honest `ready` logs via `agmwSetReadyWord`. -/
@[expose] def netFinalizeWireWord (c : ℕ) (C : Finset (Fin 2)) (w : ℕ) (op : AuthGMWWireOp 2)
    (st : AGMW2HybridWordState) :
    ProbOracleComp AGMWSubSpec (AGMWNetR × AGMW2HybridWordState) := do
  let ok0 ← netMaybeCanFinalizeWord c C 0 st.party0 w op
  let ok1 ← netMaybeCanFinalizeWord c C 1 st.party1 w op
  pure (.ack, if (ok0 && ok1) = true then agmwSetReadyWord C w st else st)

/-- Word-state `startOpen` handler. -/
@[expose] def netStartOpenWord (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (w : ℕ) (r : Fin 2)
    (st : AGMW2HybridWordState) :
    ProbOracleComp AGMWSubSpec (AGMWNetR × AGMW2HybridWordState) :=
  if i ∈ C then pure (.ack, st)
  else
    let p := st.partyList i
    if (agmwStartOpenGuardWord c p w r && p.openVote.contains (w, r)) = true then do
      let _ ← qAGMWSub i (.reqMul (agmwMulPad w r) (agmwSpecPad w r))
      pure (.ack, st.setParty i { p with openStarted := (w, r) :: p.openStarted })
    else pure (.ack, st)

/-- Word-state `sendOpen` handler. -/
@[expose] def netSendOpenWord (c : ℕ) (C : Finset (Fin 2)) (w : ℕ) (r : Fin 2)
    (st : AGMW2HybridWordState) :
    ProbOracleComp AGMWSubSpec (AGMWNetR × AGMW2HybridWordState) :=
  let s := 1 - r
  if s ∈ C then pure (.ack, st)
  else
    let p := st.partyList s
    if agmwSendOpenGuardWord c p w r = true then do
      let rm ← qAGMWSub s (.queryMul (agmwMulPad w r))
      match agmwExtractMulShare rm with
      | some _ => do
        let _ ← qAGMWSub s (.openLin (agmwLinOpen w r))
        pure (.ack, st.setParty s { p with openSent := (w, r) :: p.openSent })
      | none => pure (.ack, st)
    else pure (.ack, st)

/-- Word-state `finalizeOpen` handler. -/
@[expose] def netFinalizeOpenWord (c : ℕ) (C : Finset (Fin 2)) (w : ℕ) (r : Fin 2)
    (st : AGMW2HybridWordState) :
    ProbOracleComp AGMWSubSpec (AGMWNetR × AGMW2HybridWordState) :=
  if r ∈ C then pure (.ack, st)
  else
    let p := st.partyList r
    if agmwFinalizeOpenGuardWord c p w r = true then do
      let rm ← qAGMWSub r (.queryMul (agmwMulPad w r))
      let ro ← qAGMWSub r (.queryOpen (agmwLinOpen w r))
      match agmwExtractMulShare rm, agmwExtractOpened ro with
      | some pad, some d =>
        let p' := { p with opened := (w, (p.share.lookup w).getD false ^^ (d ^^ pad)) :: p.opened }
        pure (.ack, st.setParty r p')
      | _, _ => pure (.ack, st)
    else pure (.ack, st)

/-- Word-state outer network handler mirroring `agmwNetHandle`. -/
@[expose] def agmwNetHandleWord (c : ℕ) (C : Finset (Fin 2)) (q : AGMWNetQ)
    (st : AGMW2HybridWordState) : ProbOracleComp AGMWSubSpec (AGMWNetR × AGMW2HybridWordState) :=
  match q with
  | .initZero i => netInitZeroWord C i st
  | .startWire i w op => netStartWireWord c C i w op st
  | .finishAndShare i w => netFinishAndShareWord c C i w st
  | .finalizeWire w op => netFinalizeWireWord c C w op st
  | .startOpen i w r => netStartOpenWord c C i w r st
  | .sendOpen w r => netSendOpenWord c C w r st
  | .finalizeOpen w r => netFinalizeOpenWord c C w r st
  | .abort => pure (.ack, agmwSetAbortWord C st)

/-- Intermediate `#1212` association-list word-state counterpart of `authGMW2Hybrid cap` (inherits
the monolithic `netFinalizeWireWord` barrier with cross-party `wireCmd` reads and `i ∈ C`
branching, and `C.Nonempty`-gated `agmwSetAbortWord`). -/
@[expose] def authGMW2HybridWord (cap : ℕ → ℕ) :
    HybridProtocol 2 (AuthGMWInput 2) AuthGMWOutput AGMWNetQ AGMWNetR HComMulInput HComMulOutput :=
  fun κ C =>
    { State := AGMW2HybridWordState
      init := pure {}
      handle := fun q st =>
        match q with
        | .inl (i, x) =>
          if i ∈ C then pure (none, st)
          else
            let res := (st.partyList i).stepInput (cap κ) i x
            pure (res.1, st.setParty i res.2)
        | .inr nq => agmwNetHandleWord (cap κ) C nq st }

/-- Intermediate `#1212` composed `fHComMulWord`-hybrid word-state 2-party GMW protocol matching
`authGMW2Protocol` (inheriting `authGMW2HybridWord`'s monolithic `finalizeWire` barrier and
`C.Nonempty`-gated `abort`). -/
@[expose] def authGMW2WordProtocol (cap : ℕ → ℕ) :
    Protocol 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR :=
  compose (authGMW2HybridWord cap) (fHComMulWord (authGMW2MulCap cap)).toProtocol

/-! ### Party locality and `C`-independence for non-barrier word-state activations -/

/-- `C`-independence for the six non-barrier word-state outer-network activations: for any two
static corruption sets `C₁, C₂` agreeing on whether the owning party `i` is corrupted
(`i ∈ C₁ ↔ i ∈ C₂`), `agmwNetHandleWord` returns the identical oracle program. -/
theorem agmwNetHandleWord_local_c_indep {c : ℕ} {C₁ C₂ : Finset (Fin 2)} {q : AGMWNetQ} {i : Fin 2}
    (hq : q.localOwner? = some i) (h : i ∈ C₁ ↔ i ∈ C₂) (st : AGMW2HybridWordState) :
    agmwNetHandleWord c C₁ q st = agmwNetHandleWord c C₂ q st := by
  cases q <;> cases hq
  all_goals simp only [agmwNetHandleWord, netInitZeroWord, netStartWireWord, netFinishAndShareWord,
    netStartOpenWord, netSendOpenWord, netFinalizeOpenWord, h]

private theorem partyList_setParty_self (st : AGMW2HybridWordState) (i : Fin 2)
    (p : AGMWPartyWordState) : (st.setParty i p).partyList i = p := by
  fin_cases i <;> rfl

/-- Peer-state independence for the six non-barrier word-state outer-network activations: whenever
`q.localOwner? = some i`, projecting the output state to `partyList i` depends only on
`st.partyList i` (not on the peer's word state `st.partyList (1 - i)`), for every static
corruption set `C`. -/
theorem agmwNetHandleWord_local_peer_indep {c : ℕ} {C : Finset (Fin 2)} {q : AGMWNetQ} {i : Fin 2}
    (hq : q.localOwner? = some i) {st₁ st₂ : AGMW2HybridWordState}
    (hp : st₁.partyList i = st₂.partyList i) :
    Prod.map id (fun s : AGMW2HybridWordState => s.partyList i) <$> agmwNetHandleWord c C q st₁ =
      Prod.map id (fun s : AGMW2HybridWordState => s.partyList i) <$>
        agmwNetHandleWord c C q st₂ := by
  let proj : AGMWNetR × AGMW2HybridWordState → AGMWNetR × AGMWPartyWordState :=
    Prod.map id fun s => s.partyList i
  have hbind {j : Fin 2} {x : HComMulInput}
      {k₁ k₂ : Option HComMulOutput → ProbOracleComp AGMWSubSpec (AGMWNetR × AGMW2HybridWordState)}
      (hk : ∀ r, proj <$> k₁ r = proj <$> k₂ r) :
      proj <$> (qAGMWSub j x >>= k₁) = proj <$> (qAGMWSub j x >>= k₂) :=
    congrArg (qAGMWSub j x >>= ·) (funext hk)
  have hnoop : proj <$> (pure (.ack, st₁) : ProbOracleComp AGMWSubSpec _) =
      proj <$> pure (.ack, st₂) := by
    simp only [proj, LawfulApplicative.map_pure, Prod.map, id_eq, hp]
  have hset : ∀ p : AGMWPartyWordState,
      proj <$> (pure (.ack, st₁.setParty i p) : ProbOracleComp AGMWSubSpec _) =
        proj <$> pure (.ack, st₂.setParty i p) := fun p => by
    simp only [proj, LawfulApplicative.map_pure, Prod.map, id_eq, partyList_setParty_self]
  change proj <$> agmwNetHandleWord c C q st₁ = proj <$> agmwNetHandleWord c C q st₂
  by_cases hi : i ∈ C
  · cases q <;> cases hq
    all_goals simp only [agmwNetHandleWord, netInitZeroWord, netStartWireWord,
      netFinishAndShareWord, netStartOpenWord, netSendOpenWord, netFinalizeOpenWord,
      ite_eq_left hi, hnoop]
  · cases q <;> cases hq
    all_goals simp only [agmwNetHandleWord, netInitZeroWord, netStartWireWord,
      netFinishAndShareWord, netStartOpenWord, netSendOpenWord, netFinalizeOpenWord,
      ite_eq_right hi, hp]
    all_goals split_ifs
    all_goals try exact hnoop
    · exact hbind fun _ => hset _
    · cases agmwAsAnd _ with
      | some _ => exact hbind fun _ => hbind fun _ => hbind fun _ => hbind fun _ => hset _
      | none =>
        refine hbind fun _ => ?_
        cases agmwGateOpen _ _ _ <;> first | exact hset _ | exact hbind fun _ => hset _
    · rcases (st₂.partyList _).wireCmd.lookup _ with _ | (_ | (_ | _ | _ | ⟨_, _⟩))
      all_goals try exact hnoop
      refine hbind fun r1 => hbind fun r2 => ?_
      cases agmwExtractMulShare r1 <;> cases agmwExtractMulShare r2
      all_goals first | exact hnoop | exact hbind fun _ => hbind fun _ => hset _
    · exact hbind fun _ => hset _
    · refine hbind fun rm => ?_
      cases agmwExtractMulShare rm <;> first | exact hnoop | exact hbind fun _ => hset _
    · refine hbind fun rm => hbind fun ro => ?_
      cases agmwExtractMulShare rm <;> cases agmwExtractOpened ro
      all_goals first | exact hnoop | exact hset _

/-! ### Exact UC execution equivalence -/

/-- `setParty` interprets to `Function.update` on the per-party table. -/
theorem toAGMW2HybridState_setParty (st : AGMW2HybridWordState) (i : Fin 2)
    (p : AGMWPartyWordState) :
    (st.setParty i p).toAGMW2HybridState =
      Function.update st.toAGMW2HybridState i p.toAGMWPartyState := by
  funext j
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp [AGMW2HybridWordState.toAGMW2HybridState, AGMW2HybridWordState.setParty,
      AGMW2HybridWordState.partyList]

/-- `agmwSetReadyWord` interprets to `agmwSetReady`. -/
theorem toAGMW2HybridState_setReady (C : Finset (Fin 2)) (w : ℕ)
    (st : AGMW2HybridWordState) :
    (agmwSetReadyWord C w st).toAGMW2HybridState = agmwSetReady C w st.toAGMW2HybridState := by
  funext i
  dsimp only [AGMW2HybridWordState.toAGMW2HybridState, agmwSetReadyWord, agmwSetReady,
    AGMW2HybridWordState.partyList]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp only [Fin.reduceEq, ↓reduceIte] <;> split_ifs
  · rfl
  · refine agmwPartyState_eq rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl rfl rfl
    funext w'; by_cases hw : w' = w <;>
      simp [AGMWPartyWordState.toAGMWPartyState, hw]
  · rfl
  · refine agmwPartyState_eq rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl rfl rfl
    funext w'; by_cases hw : w' = w <;>
      simp [AGMWPartyWordState.toAGMWPartyState, hw]

/-- `agmwSetAbortWord` interprets to `agmwSetAbort`. -/
theorem toAGMW2HybridState_setAbort (C : Finset (Fin 2)) (st : AGMW2HybridWordState) :
    (agmwSetAbortWord C st).toAGMW2HybridState = agmwSetAbort C st.toAGMW2HybridState := by
  have hne : (0 ∈ C ∨ 1 ∈ C) ↔ C.Nonempty := Fin.exists_fin_two.symm
  by_cases h : 0 ∈ C ∨ 1 ∈ C
  · funext i
    dsimp only [AGMW2HybridWordState.toAGMW2HybridState, agmwSetAbortWord, agmwSetAbort,
      AGMW2HybridWordState.partyList]
    rw [ite_eq_left h, ite_eq_left (hne.mp h)]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte] <;> split_ifs <;> rfl
  · rw [agmwSetAbortWord, agmwSetAbort, ite_eq_right h, ite_eq_right (mt hne.mpr h)]

private theorem toAGMWPartyState_stepInput (c : ℕ) (i : Fin 2) (x : AuthGMWInput 2)
    (p : AGMWPartyWordState) :
    let res := p.stepInput c i x
    (res.1, res.2.toAGMWPartyState) = p.toAGMWPartyState.onInput c i x := by
  dsimp only [AGMWPartyWordState.stepInput, AGMWPartyState.onInput,
    AGMWPartyWordState.toAGMWPartyState]
  cases x with
  | commitInput w owner b =>
    by_cases h : w < c ∧ (p.wireCmd.lookup w).isNone = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, eq_true h, ↓reduceIte]
      refine Prod.ext rfl (agmwPartyState_eq ?_ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      · exact funext fun w' => by by_cases hw : w' = w <;> simp [List.lookup_cons_eq_ite, hw]
      · split_ifs
        · exact funext fun w' => by by_cases hw : w' = w <;> simp [List.lookup_cons_eq_ite, hw]
        · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq, eq_false h, ↓reduceIte]
  | gate w g =>
    by_cases h : w < c ∧ g.inBounds c = true ∧ (p.wireCmd.lookup w).isNone = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, eq_true h, ↓reduceIte]
      refine Prod.ext rfl (agmwPartyState_eq ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      exact funext fun w' => by by_cases hw : w' = w <;> simp [List.lookup_cons_eq_ite, hw]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, eq_false h, ↓reduceIte]
  | openTo w r =>
    by_cases h : w < c
    · simp only [eq_true h, decide_true, ↓reduceIte]
      refine Prod.ext rfl (agmwPartyState_eq rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      funext w' r'
      by_cases he : w' = w <;> by_cases hr : r' = r <;> simp [agmwUpd2, he, hr]
    · simp only [eq_false h, decide_false, Bool.false_eq_true, ↓reduceIte]
  | queryWire w =>
    by_cases h : w < c ∧ p.ready.contains w = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, eq_true h, ↓reduceIte]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, eq_false h, ↓reduceIte]
      split_ifs <;> rfl
  | queryOpen w =>
    by_cases h : w < c ∧ (p.opened.lookup w).isSome = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, eq_true h, ↓reduceIte]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, eq_false h, ↓reduceIte]
      split_ifs <;> rfl

/-- Every word-state guard agrees with its `AGMWPartyState` counterpart under `toAGMWPartyState`. -/
theorem agmwGuards_toAGMWPartyState (c : ℕ) (p : AGMWPartyWordState) (w : ℕ) (r : Fin 2)
    (op : AuthGMWWireOp 2) :
    agmwStartWireGuardWord c p w op = agmwStartWireGuard c p.toAGMWPartyState w op ∧
      agmwFinishAndGuardWord c p w = agmwFinishAndGuard c p.toAGMWPartyState w ∧
      agmwFinalizeGuardWord c p w op = agmwFinalizeGuard c p.toAGMWPartyState w op ∧
      agmwStartOpenGuardWord c p w r = agmwStartOpenGuard c p.toAGMWPartyState w r ∧
      agmwSendOpenGuardWord c p w r = agmwSendOpenGuard c p.toAGMWPartyState w r ∧
      agmwFinalizeOpenGuardWord c p w r = agmwFinalizeOpenGuard c p.toAGMWPartyState w r := by
  have hdeps : agmwDepsReady p.ready op = op.deps.all p.toAGMWPartyState.ready := by
    cases op with
    | input _ => rfl
    | gate g => cases g <;> simp [agmwDepsReady, AuthGMWWireOp.deps,
      AGMWPartyWordState.toAGMWPartyState]
  exact ⟨by simp [agmwStartWireGuardWord, agmwStartWireGuard, hdeps,
    AGMWPartyWordState.toAGMWPartyState], rfl, rfl, rfl, rfl, rfl⟩

private theorem agmwLocalShareWord_eq (i : Fin 2) (p : AGMWPartyWordState) (w : ℕ)
    (op : AuthGMWWireOp 2) :
    agmwLocalShareWord i p w op =
      agmwLocalShare i p.toAGMWPartyState.inputVal p.toAGMWPartyState.share w op := by
  cases op with
  | input _ => rfl
  | gate g => cases g <;> rfl

private theorem map_bind_qsub {α β : Type} (i : Fin 2) (x : HComMulInput)
    (k : Option HComMulOutput → ProbOracleComp AGMWSubSpec α) (g : α → β) :
    g <$> (qAGMWSub i x >>= k) = qAGMWSub i x >>= fun r => g <$> k r :=
  rfl

private theorem pure_ack_setParty_toAGMW2HybridState (st : AGMW2HybridWordState) (i : Fin 2)
    (p' : AGMWPartyWordState) (p : AGMWPartyState) (hp : p'.toAGMWPartyState = p) :
    (pure (AGMWNetR.ack, (st.setParty i p').toAGMW2HybridState) :
        ProbOracleComp AGMWSubSpec (AGMWNetR × (Fin 2 → AGMWPartyState))) =
      pure (AGMWNetR.ack, Function.update st.toAGMW2HybridState i p) := by
  rw [toAGMW2HybridState_setParty, hp]

private theorem pure_ack_noop_toAGMW2HybridState (st : AGMW2HybridWordState) (i : Fin 2) :
    (Prod.map id AGMW2HybridWordState.toAGMW2HybridState <$>
        (pure (AGMWNetR.ack, st) :
          ProbOracleComp AGMWSubSpec (AGMWNetR × AGMW2HybridWordState))) =
      (fun p' => (AGMWNetR.ack, Function.update st.toAGMW2HybridState i p')) <$>
        pure (st.toAGMW2HybridState i) := by
  simp only [LawfulApplicative.map_pure, Prod.map, id_eq, Function.update_eq_self]

private theorem toAGMW2HybridState_netStartWire (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (w : ℕ)
    (op : AuthGMWWireOp 2) (st : AGMW2HybridWordState) :
    Prod.map id AGMW2HybridWordState.toAGMW2HybridState <$> netStartWireWord c C i w op st =
      agmwNetHandle c C (.startWire i w op) st.toAGMW2HybridState := by
  dsimp only [netStartWireWord, agmwNetHandle, AGMWNetQ.localOwner?, agmwPartyLocalStep]
  have hgd := (agmwGuards_toAGMWPartyState c (st.partyList i) w 0 op).1
  by_cases hc : i ∈ C
  · simp only [eq_true hc, ↓reduceIte, LawfulApplicative.map_pure, Prod.map, id_eq]
  · simp only [eq_false hc, ↓reduceIte]
    have hEq : (agmwStartWireGuard c (st.toAGMW2HybridState i) w op &&
        decide ((st.toAGMW2HybridState i).wireCmd w = some op)) =
        (agmwStartWireGuardWord c (st.partyList i) w op &&
          decide ((st.partyList i).wireCmd.lookup w = some op)) := hgd ▸ rfl
    rw [hEq]
    have hUpd (l : List ℕ) : (fun w' => decide (w' ∈ w :: l)) =
        Function.update (fun w' => decide (w' ∈ l)) w true :=
      funext fun w' => by by_cases hw : w' = w <;> simp [hw]
    split_ifs with hg
    · cases has : agmwAsAnd op with
      | some p =>
        simp only [map_bind_qsub, LawfulApplicative.map_pure, Prod.map, id_eq]
        refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
          congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ => ?_))))
        refine pure_ack_setParty_toAGMW2HybridState st i _ _
          (agmwPartyState_eq rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl)
        simpa [AGMW2HybridWordState.toAGMW2HybridState, AGMWPartyWordState.toAGMWPartyState,
          AGMW2HybridWordState.partyList] using hUpd _
      | none =>
        have hsh := agmwLocalShareWord_eq i (st.partyList i) w op
        have hp' : ({ st.partyList i with
            started := w :: (st.partyList i).started
            shareCommitted := w :: (st.partyList i).shareCommitted
            share := (w, agmwLocalShareWord i (st.partyList i) w op) ::
              (st.partyList i).share } : AGMWPartyWordState).toAGMWPartyState =
            { st.toAGMW2HybridState i with
              started := Function.update (st.toAGMW2HybridState i).started w true
              shareCommitted := Function.update (st.toAGMW2HybridState i).shareCommitted w true
              share := Function.update (st.toAGMW2HybridState i).share w
                (agmwLocalShare i (st.toAGMW2HybridState i).inputVal
                  (st.toAGMW2HybridState i).share w op) } := by
          refine agmwPartyState_eq rfl rfl rfl rfl ?_ ?_ ?_ rfl rfl rfl rfl rfl
          · simpa [AGMW2HybridWordState.toAGMW2HybridState, AGMWPartyWordState.toAGMWPartyState,
              AGMW2HybridWordState.partyList] using hUpd _
          · simpa [AGMW2HybridWordState.toAGMW2HybridState, AGMWPartyWordState.toAGMWPartyState,
              AGMW2HybridWordState.partyList] using hUpd _
          · exact funext fun w' => by
              by_cases hw : w' = w
              · simpa only [hw, AGMW2HybridWordState.toAGMW2HybridState,
                  AGMWPartyWordState.toAGMWPartyState, List.lookup_cons_self,
                  Option.getD_some, Function.update_self] using hsh
              · simp [AGMW2HybridWordState.toAGMW2HybridState, AGMWPartyWordState.toAGMWPartyState,
                  AGMW2HybridWordState.partyList, List.lookup_cons_eq_ite, hw]
        cases hgo : agmwGateOpen i w op with
        | some p =>
          simp only [hsh, map_bind_qsub, LawfulApplicative.map_pure, Prod.map, id_eq]
          exact congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
            pure_ack_setParty_toAGMW2HybridState st i _ _ hp'))
        | none =>
          simp only [hsh, map_bind_qsub, LawfulApplicative.map_pure, Prod.map, id_eq]
          exact congrArg (_ >>= ·) (funext fun _ =>
            pure_ack_setParty_toAGMW2HybridState st i _ _ hp')
    · exact pure_ack_noop_toAGMW2HybridState st i

private theorem toAGMW2HybridState_netFinishAndShare (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (w : ℕ) (st : AGMW2HybridWordState) :
    Prod.map id AGMW2HybridWordState.toAGMW2HybridState <$>
        netFinishAndShareWord c C i w st =
      agmwNetHandle c C (.finishAndShare i w) st.toAGMW2HybridState := by
  dsimp only [netFinishAndShareWord, agmwNetHandle, AGMWNetQ.localOwner?, agmwPartyLocalStep]
  have hg := (agmwGuards_toAGMWPartyState c (st.partyList i) w 0 (.input 0)).2.1
  rw [show agmwFinishAndGuard c (st.toAGMW2HybridState i) w =
    agmwFinishAndGuardWord c (st.partyList i) w from hg.symm]
  by_cases hc : i ∈ C
  · simp only [eq_true hc, ↓reduceIte, LawfulApplicative.map_pure, Prod.map, id_eq]
  · by_cases hgd : agmwFinishAndGuardWord c (st.partyList i) w = true
    · simp only [eq_false hc, eq_true hgd, ↓reduceIte]
      dsimp only [AGMW2HybridWordState.toAGMW2HybridState, AGMWPartyWordState.toAGMWPartyState,
        AGMW2HybridWordState.partyList]
      cases hcmd : List.lookup w (if i = 0 then st.party0 else st.party1).wireCmd with
      | none => exact pure_ack_noop_toAGMW2HybridState st i
      | some op =>
        cases op with
        | input _ => exact pure_ack_noop_toAGMW2HybridState st i
        | gate g =>
          cases g with
          | const _ | not _ | xor _ _ => exact pure_ack_noop_toAGMW2HybridState st i
          | and w₁ w₂ =>
            simp only [map_bind_qsub]
            refine congrArg (_ >>= ·) (funext fun r1 => congrArg (_ >>= ·) (funext fun r2 => ?_))
            cases h1 : agmwExtractMulShare r1 <;> cases h2 : agmwExtractMulShare r2
            · exact pure_ack_noop_toAGMW2HybridState st i
            · exact pure_ack_noop_toAGMW2HybridState st i
            · exact pure_ack_noop_toAGMW2HybridState st i
            · simp only [map_bind_qsub, LawfulApplicative.map_pure, Prod.map, id_eq]
              refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ => ?_))
              refine pure_ack_setParty_toAGMW2HybridState st i _ _
                (agmwPartyState_eq rfl rfl rfl rfl rfl ?_ ?_ rfl rfl rfl rfl rfl)
              · funext w'
                by_cases hw : w' = w <;> simp [AGMWPartyWordState.toAGMWPartyState, hw]
              · funext w'
                by_cases hw : w' = w <;> simp [AGMWPartyWordState.toAGMWPartyState,
                  List.lookup_cons_eq_ite, hw]
    · simp only [eq_false hc, eq_false hgd, ↓reduceIte]
      exact pure_ack_noop_toAGMW2HybridState st i

private theorem toAGMW2HybridState_netStartOpen (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (w : ℕ) (r : Fin 2) (st : AGMW2HybridWordState) :
    Prod.map id AGMW2HybridWordState.toAGMW2HybridState <$> netStartOpenWord c C i w r st =
      agmwNetHandle c C (.startOpen i w r) st.toAGMW2HybridState := by
  dsimp only [netStartOpenWord, agmwNetHandle, AGMWNetQ.localOwner?, agmwPartyLocalStep]
  have hg := (agmwGuards_toAGMWPartyState c (st.partyList i) w r (.input 0)).2.2.2.1
  have hEq : (agmwStartOpenGuard c (st.toAGMW2HybridState i) w r &&
        (st.toAGMW2HybridState i).openVote w r) =
      (agmwStartOpenGuardWord c (st.partyList i) w r &&
        (st.partyList i).openVote.contains (w, r)) := by
    simp [hg, AGMW2HybridWordState.toAGMW2HybridState, AGMWPartyWordState.toAGMWPartyState]
  rw [hEq]
  by_cases hc : i ∈ C
  · simp only [eq_true hc, ↓reduceIte, LawfulApplicative.map_pure, Prod.map, id_eq]
  · by_cases hgd : (agmwStartOpenGuardWord c (st.partyList i) w r &&
        (st.partyList i).openVote.contains (w, r)) = true
    · simp only [eq_false hc, eq_true hgd, ↓reduceIte, map_bind_qsub, LawfulApplicative.map_pure,
        Prod.map, id_eq]
      refine congrArg (_ >>= ·) (funext fun _ => pure_ack_setParty_toAGMW2HybridState st i _ _
        (agmwPartyState_eq rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl rfl))
      funext w' r'
      by_cases he : w' = w <;> by_cases hr : r' = r <;>
        simp [AGMW2HybridWordState.toAGMW2HybridState, AGMWPartyWordState.toAGMWPartyState,
          agmwUpd2, he, hr]
    · simp only [eq_false hc, eq_false hgd, ↓reduceIte]
      exact pure_ack_noop_toAGMW2HybridState st i

private theorem toAGMW2HybridState_netSendOpen (c : ℕ) (C : Finset (Fin 2)) (w : ℕ) (r : Fin 2)
    (st : AGMW2HybridWordState) :
    Prod.map id AGMW2HybridWordState.toAGMW2HybridState <$> netSendOpenWord c C w r st =
      agmwNetHandle c C (.sendOpen w r) st.toAGMW2HybridState := by
  dsimp only [netSendOpenWord, agmwNetHandle, AGMWNetQ.localOwner?, agmwPartyLocalStep]
  have hg := (agmwGuards_toAGMWPartyState c (st.partyList (1 - r)) w r (.input 0)).2.2.2.2.1
  rw [show agmwSendOpenGuard c (st.toAGMW2HybridState (1 - r)) w r =
    agmwSendOpenGuardWord c (st.partyList (1 - r)) w r from hg.symm]
  by_cases hc : (1 - r) ∈ C
  · simp only [eq_true hc, ↓reduceIte, LawfulApplicative.map_pure, Prod.map, id_eq]
  · by_cases hgd : agmwSendOpenGuardWord c (st.partyList (1 - r)) w r = true
    · simp only [eq_false hc, eq_true hgd, ↓reduceIte, map_bind_qsub]
      refine congrArg (_ >>= ·) (funext fun rm => ?_)
      cases agmwExtractMulShare rm
      · exact pure_ack_noop_toAGMW2HybridState st (1 - r)
      · simp only [map_bind_qsub, LawfulApplicative.map_pure, Prod.map, id_eq]
        refine congrArg (_ >>= ·) (funext fun _ =>
          pure_ack_setParty_toAGMW2HybridState st (1 - r) _ _
            (agmwPartyState_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl))
        funext w' r'
        by_cases he : w' = w <;> by_cases hr : r' = r <;>
          simp [AGMW2HybridWordState.toAGMW2HybridState, AGMWPartyWordState.toAGMWPartyState,
            agmwUpd2, he, hr]
    · simp only [eq_false hc, eq_false hgd, ↓reduceIte]
      exact pure_ack_noop_toAGMW2HybridState st (1 - r)

private theorem toAGMW2HybridState_netFinalizeOpen (c : ℕ) (C : Finset (Fin 2)) (w : ℕ) (r : Fin 2)
    (st : AGMW2HybridWordState) :
    Prod.map id AGMW2HybridWordState.toAGMW2HybridState <$> netFinalizeOpenWord c C w r st =
      agmwNetHandle c C (.finalizeOpen w r) st.toAGMW2HybridState := by
  dsimp only [netFinalizeOpenWord, agmwNetHandle, AGMWNetQ.localOwner?, agmwPartyLocalStep]
  have hg := (agmwGuards_toAGMWPartyState c (st.partyList r) w r (.input 0)).2.2.2.2.2
  rw [show agmwFinalizeOpenGuard c (st.toAGMW2HybridState r) w r =
    agmwFinalizeOpenGuardWord c (st.partyList r) w r from hg.symm]
  by_cases hc : r ∈ C
  · simp only [eq_true hc, ↓reduceIte, LawfulApplicative.map_pure, Prod.map, id_eq]
  · by_cases hgd : agmwFinalizeOpenGuardWord c (st.partyList r) w r = true
    · simp only [eq_false hc, eq_true hgd, ↓reduceIte, map_bind_qsub]
      refine congrArg (_ >>= ·) (funext fun rm => congrArg (_ >>= ·) (funext fun ro => ?_))
      cases agmwExtractMulShare rm <;> cases agmwExtractOpened ro
      · exact pure_ack_noop_toAGMW2HybridState st r
      · exact pure_ack_noop_toAGMW2HybridState st r
      · exact pure_ack_noop_toAGMW2HybridState st r
      · simp only [LawfulApplicative.map_pure, Prod.map, id_eq]
        refine pure_ack_setParty_toAGMW2HybridState st r _ _
          (agmwPartyState_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl)
        funext w'
        by_cases hw : w' = w <;> simp [AGMW2HybridWordState.toAGMW2HybridState,
          AGMWPartyWordState.toAGMWPartyState, List.lookup_cons_eq_ite, hw]
    · simp only [eq_false hc, eq_false hgd, ↓reduceIte]
      exact pure_ack_noop_toAGMW2HybridState st r

private theorem toAGMW2HybridState_netHandle (c : ℕ) (C : Finset (Fin 2)) (q : AGMWNetQ)
    (st : AGMW2HybridWordState) :
    Prod.map id AGMW2HybridWordState.toAGMW2HybridState <$> agmwNetHandleWord c C q st =
      agmwNetHandle c C q st.toAGMW2HybridState := by
  cases q with
  | initZero i =>
    dsimp only [agmwNetHandleWord, netInitZeroWord, agmwNetHandle, AGMWNetQ.localOwner?,
      agmwPartyLocalStep]
    have hz : (!(st.toAGMW2HybridState i).zeroCommitted) = !(st.partyList i).zeroCommitted := rfl
    by_cases hc : i ∈ C
    · simp only [eq_true hc, ↓reduceIte, LawfulApplicative.map_pure]; rfl
    · simp only [eq_false hc, ↓reduceIte]
      by_cases hzc : (!(st.partyList i).zeroCommitted) = true
      · have hzc' : (!(st.toAGMW2HybridState i).zeroCommitted) = true := hz.trans hzc
        simp only [eq_true hzc, eq_true hzc', ↓reduceIte, map_bind_qsub,
          LawfulApplicative.map_pure, Prod.map, id_eq, toAGMW2HybridState_setParty]
        rfl
      · have hzc' : ¬((!(st.toAGMW2HybridState i).zeroCommitted) = true) := by simpa [hz] using hzc
        simp only [eq_false hzc, eq_false hzc', ↓reduceIte]
        exact pure_ack_noop_toAGMW2HybridState st i
  | startWire i w op => exact toAGMW2HybridState_netStartWire c C i w op st
  | finishAndShare i w => exact toAGMW2HybridState_netFinishAndShare c C i w st
  | finalizeWire w op =>
    dsimp only [agmwNetHandleWord, netFinalizeWireWord, agmwNetHandle, AGMWNetQ.localOwner?,
      netMaybeCanFinalizeWord, agmwMaybeCanFinalize, agmwPartyCanFinalize]
    have hg0 := (agmwGuards_toAGMWPartyState c st.party0 w 0 op).2.2.1
    have hg1 := (agmwGuards_toAGMWPartyState c st.party1 w 0 op).2.2.1
    have hp0 : st.partyList 0 = st.party0 := rfl
    have hp1 : st.partyList 1 = st.party1 := rfl
    simp only [hp0, hp1, AGMW2HybridWordState.toAGMW2HybridState, hg0, hg1, map_bind,
      LawfulApplicative.map_pure]
    congr 1; funext ok0; congr 1; funext ok1
    split_ifs <;> simp [toAGMW2HybridState_setReady]
  | startOpen i w r => exact toAGMW2HybridState_netStartOpen c C i w r st
  | sendOpen w r => exact toAGMW2HybridState_netSendOpen c C w r st
  | finalizeOpen w r => exact toAGMW2HybridState_netFinalizeOpen c C w r st
  | abort =>
    dsimp only [agmwNetHandleWord, agmwNetHandle, AGMWNetQ.localOwner?]
    simp [LawfulApplicative.map_pure, toAGMW2HybridState_setAbort]

private theorem hybridWrap_authGMW2HybridWord_handle_map (cap : ℕ → ℕ) {NQ NR : Type}
    (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × AuthGMWInput 2) ⊕ (AGMWNetQ ⊕ NQ)) (s : AGMW2HybridWordState) :
    ((hybridWrap (NR := NR) (authGMW2Hybrid cap κ C)).handle q).run s.toAGMW2HybridState =
      Prod.map id AGMW2HybridWordState.toAGMW2HybridState <$>
        ((hybridWrap (NQ := NQ) (NR := NR) (authGMW2HybridWord cap κ C)).handle q).run s := by
  rcases q with ⟨i, x⟩ | nq | sq
  · have h1 := hybridWrap_handle_inl (NQ := NQ) (NR := NR)
      (authGMW2Hybrid cap κ C) (i, x) s.toAGMW2HybridState
    have h2 := hybridWrap_handle_inl (NQ := NQ) (NR := NR)
      (authGMW2HybridWord cap κ C) (i, x) s
    rw [h1, h2]
    dsimp only [authGMW2Hybrid, authGMW2HybridWord, StateT.run]
    split_ifs
    · simp [liftParty, OracleComp.interpret_pure, LawfulApplicative.map_pure]; rfl
    · have hst := toAGMWPartyState_stepInput (cap κ) i x (s.partyList i)
      simp only [liftParty, OracleComp.interpret_pure, LawfulApplicative.map_pure, Prod.map,
        id_eq]
      rw [toAGMW2HybridState_setParty]
      exact congrArg pure (Prod.ext (congrArg Prod.fst hst).symm
        (congrArg (Function.update s.toAGMW2HybridState i) (congrArg Prod.snd hst).symm))
  · have h1 := hybridWrap_handle_inr_inl (NQ := NQ) (NR := NR)
      (authGMW2Hybrid cap κ C) nq s.toAGMW2HybridState
    have h2 := hybridWrap_handle_inr_inl (NQ := NQ) (NR := NR)
      (authGMW2HybridWord cap κ C) nq s
    rw [h1, h2]
    dsimp only [authGMW2Hybrid, authGMW2HybridWord, StateT.run]
    rw [← toAGMW2HybridState_netHandle (cap κ) C nq s]
    simp only [liftParty, OracleComp.interpret_map]
    rw [← LawfulFunctor.comp_map, ← LawfulFunctor.comp_map]
    rfl
  · have h1 := hybridWrap_handle_inr_inr (NQ := NQ) (NR := NR)
      (authGMW2Hybrid cap κ C) sq s.toAGMW2HybridState
    have h2 := hybridWrap_handle_inr_inr (NQ := NQ) (NR := NR)
      (authGMW2HybridWord cap κ C) sq s
    rw [h1, h2]
    dsimp only [authGMW2Hybrid, authGMW2HybridWord]
    rw [← LawfulFunctor.comp_map]
    rfl

/-- Exact UC execution equivalence when replacing `authGMW2Hybrid cap` by `authGMW2HybridWord cap`
over any subroutine protocol `σ`. -/
theorem eval_exec_compose_authGMW2HybridWord_eq (cap : ℕ → ℕ) {NQ NR AdvQ AdvR : Type}
    (σ : Protocol 2 HComMulInput HComMulOutput NQ NR)
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput (AGMWNetQ ⊕ RoutedNetQ 2 HComMulInput NQ)
      (AGMWNetR ⊕ RoutedNetR HComMulOutput NR) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (compose (authGMW2HybridWord cap) σ) A C Z κ z).eval =
      (exec (compose (authGMW2Hybrid cap) σ) A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (compose (authGMW2HybridWord cap) σ),
    exec_eq_exec_dummy (compose (authGMW2Hybrid cap) σ)]
  have hInd := kernel_ucDummy_exact_indistinguishableWithin
    (π₁ := compose (authGMW2HybridWord cap) σ) (π₂ := compose (authGMW2Hybrid cap) σ)
    (fun _ _ _ => True)
    (fun _ _ s => PMF.pure (s.1.toAGMW2HybridState, s.2))
    (fun κ C => by
      simp only [compose, Machine.comp, authGMW2HybridWord, authGMW2Hybrid, hybridWrap,
        hybridWrapWith, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      have hi : AGMW2HybridWordState.toAGMW2HybridState {} = fun _ => {} := by
        funext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
      simp [hi])
    (fun _ _ _ _ => trivial)
    (fun κ C q s _ => by
      change AGMW2HybridWordState × (corruptRouter C (σ κ C)).State at s
      have hs1 := hybridWrap_authGMW2HybridWord_handle_map
        (NQ := RoutedNetQ 2 HComMulInput NQ) (NR := RoutedNetR HComMulOutput NR) cap κ C q s.1
      dsimp only [StateT.run] at hs1
      dsimp only [compose, Machine.comp, StateT.run]
      rw [PMF.pure_bind]
      dsimp only
      rw [hs1]
      dsimp only [hybridWrap, hybridWrapWith, authGMW2HybridWord, authGMW2Hybrid]
      rw [Machine.runFrom_map, Machine.closeEval_map, Machine.closeEval_map,
        Machine.closeEval_map]
      simp only [PMF.bind_map, PMF.pure_map]
      rw [PMF.map_comp]
      rfl)
    (fun _ _ _ _ _ _ _ => trivial)
    (fun _ (_ : Unit) _ => True)
  exact Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp
    (hInd κ () ⟨C, absorbAdversary C A Z, z⟩ trivial))

/-- Exact UC execution equivalence between `authGMW2WordProtocol cap` and `authGMW2Protocol cap`
for every adversary, static corruption set, environment, security parameter, and auxiliary word. -/
theorem eval_exec_authGMW2WordProtocol_eq (cap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AdvQ AdvR) (κ : ℕ)
    (z : List Bool) :
    (exec (authGMW2WordProtocol cap) A C Z κ z).eval =
      (exec (authGMW2Protocol cap) A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (authGMW2WordProtocol cap),
    exec_eq_exec_dummy (authGMW2Protocol cap)]
  unfold authGMW2WordProtocol authGMW2Protocol
  rw [exec_compose_dummy, eval_exec_fHComMulWord_eq, ← exec_compose_dummy]
  exact eval_exec_compose_authGMW2HybridWord_eq cap (fHComMul (authGMW2MulCap cap)).toProtocol
    _ C _ κ z

/-! ### Checked locality and cross-party barrier boundary witnesses -/

/-- Positive word-state locality witness: on `.startWire 0 0 (.gate (.const true))`,
`agmwNetHandleWord` is identical across `C = ∅` and `C = {1}` (`agmwNetHandleWord_local_c_indep`)
and independent of `st.party1` (`agmwNetHandleWord_local_peer_indep`), and under matching commands
`agmwSetReadyWord ∅ 0` marks wire `0` ready for both parties. -/
private example (p0 p1a p1b : AGMWPartyWordState) :
    let stA : AGMW2HybridWordState := { party0 := p0, party1 := p1a }
    let stB : AGMW2HybridWordState := { party0 := p0, party1 := p1b }
    let stDone := agmwSetReadyWord ∅ 0 {}
    agmwNetHandleWord 1 ∅ (.startWire 0 0 (.gate (.const true))) stA =
        agmwNetHandleWord 1 {1} (.startWire 0 0 (.gate (.const true))) stA ∧
      Prod.map id (fun s : AGMW2HybridWordState => s.partyList 0) <$>
          agmwNetHandleWord 1 ∅ (.startWire 0 0 (.gate (.const true))) stA =
        Prod.map id (fun s : AGMW2HybridWordState => s.partyList 0) <$>
          agmwNetHandleWord 1 ∅ (.startWire 0 0 (.gate (.const true))) stB ∧
      (stDone.party0.stepInput 1 0 (.queryWire 0)).1 = some .wireReady ∧
      (stDone.party1.stepInput 1 1 (.queryWire 0)).1 = some .wireReady :=
  ⟨agmwNetHandleWord_local_c_indep rfl (by decide) _,
    agmwNetHandleWord_local_peer_indep rfl rfl, rfl, rfl⟩

/-- Negative `#1212` cross-party coupling and `C`-branching witness on `AGMW2HybridWordState`:
when party `0` gets `.gate 0 (.const true)` and party `1` gets `.gate 0 (.const false)`, party `1`
computes the exact same `agmwLocalShareWord` (`false`) and `agmwGateOpen` (`([1], false)`) as for
`.gate (.const true)`, yet `netMaybeCanFinalizeWord` at `C = ∅` returns `pure false` solely by
reading party `1`'s uncommunicated `wireCmd` while returning `pure true` at `C = {1}`; similarly
`agmwSetAbortWord` leaves `party0.aborted = false` at `C = ∅` and flips it to `true` at `C = {1}`
with zero `fHComMulWord` calls. -/
private example :
    let p0 : AGMWPartyWordState :=
      { wireCmd := [(0, .gate (.const true))], started := [0], shareCommitted := [0],
        share := [(0, true)] }
    let p1True : AGMWPartyWordState :=
      { wireCmd := [(0, .gate (.const true))], started := [0], shareCommitted := [0],
        share := [(0, false)] }
    let p1False : AGMWPartyWordState :=
      { wireCmd := [(0, .gate (.const false))], started := [0], shareCommitted := [0],
        share := [(0, false)] }
    agmwLocalShareWord 1 p1True 0 (.gate (.const true)) =
        agmwLocalShareWord 1 p1False 0 (.gate (.const false)) ∧
      agmwGateOpen 1 0 (.gate (.const true)) = agmwGateOpen 1 0 (.gate (.const false)) ∧
      agmwFinalizeGuardWord 1 p0 0 (.gate (.const true)) = true ∧
      agmwFinalizeGuardWord 1 p1False 0 (.gate (.const true)) = false ∧
      netMaybeCanFinalizeWord 1 ∅ 1 p1False 0 (.gate (.const true)) = pure false ∧
      netMaybeCanFinalizeWord 1 {1} 1 p1False 0 (.gate (.const true)) = pure true ∧
      (agmwSetAbortWord ∅ {}).party0.aborted = false ∧
      (agmwSetAbortWord {1} {}).party0.aborted = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Cslib.Crypto.Protocols.UC

end
