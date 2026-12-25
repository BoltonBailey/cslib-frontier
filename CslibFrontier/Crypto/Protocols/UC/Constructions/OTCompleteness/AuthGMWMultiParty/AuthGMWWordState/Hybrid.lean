/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordState
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWProtocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordState

/-!
# Association-List Word State for `n`-Party `authGMWWordProtocol`

Defines the word-state heterogeneous subroutine family `authGMWSubFamilyWord n cap` (combining
`fMultiHComWord n` at session `0` with `pairCount n` pairwise-embedded `fHComMulWord` instances),
the association-list `n`-party hybrid protocol `authGMWHybridWord n cap`, and their composition
`authGMWWordProtocol n cap := composeHetFamily (authGMWHybridWord n cap)
(authGMWSubFamilyWord n cap)` (#1212). Exact UC execution equivalences are proved in
`AuthGMWWordState.HybridEquiv`; uniform strict-PPT certificates for `authGMWSubFamilyWord` and
`authGMWWordProtocol` remain follow-up work under #1212.

## State representation

`AuthGMWPartyState n` stores `ℕ`-indexed total functions, so it cannot directly carry a `WordCodec`.
`AuthGMWWordState.PartyState n` groups its fields into compact prepend-only association-list
records (`WireState n`, `SacState`, `OpenState n`, plus `syncMask` and `syncVerified`), merging
each always-co-updated `(flag, Bool)` pair (`shareCommitted`/`share`,
`syncMaskCommitted`/`syncMaskBit`, `sacStarted`/`sacMask`, `sacProdCommitted`/`sacProd`,
`sacCoinCommitted`/`sacCoinBit`, `sacDOpened`/`sacCoinVal`, `sacVOpened`/`sacDVal`) into a single
`List (K × Bool)` whose presence (`isSome`) encodes the flag and whose value (`getD false`) encodes
the bit. `crossShare` stores one `Fin n → Bool` row per AND wire `w` so `finishAndShare` performs a
single list prepend.

`PartyState.wireCmdAt c w` filters `wireCmd.lookup w` by `AuthGMWWireOp.inBounds c`. On every state
reachable from `{}` this agrees with `wireCmd.lookup w` because `stepInput` only inserts `.input _`
and in-bounds `.gate g` entries; on arbitrary off-image decoded state words it guarantees that
`sacStart`, `sacOpenD`, `sacOpenV`, and `sacVerify` only ever emit subroutine slot indices for
operand wires `w₁, w₂ < cap κ`, giving a state-independent per-activation request-cost bound while
keeping `toHybridState c` an unconditional simulation map.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.WireState`, `SacState`, `OpenState`, `PartyState`,
  `PubState`, `HybridState`: grouped association-list word states for `authGMWHybridWord`.
* `Cslib.Crypto.Protocols.UC.authGMWSubFamilyWord`: word-state subroutine family combining
  `fMultiHComWord n` and pairwise-embedded `fHComMulWord`.
* `Cslib.Crypto.Protocols.UC.authGMWHybridWord`: word-state `n`-party hybrid protocol counterpart
  of `authGMWHybrid n cap`.
* `Cslib.Crypto.Protocols.UC.authGMWWordProtocol`: composed word-state `n`-party protocol matching
  `authGMWProtocol n cap`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.PartyState.wireCmdAt_inBounds`,
  `wireOpAsAnd_wireCmdAt_lt`: unconditional operand-wire bounds on `wireCmdAt c` (including on
  off-image decoded states).

## Scope and guarantees

All definitions and equivalences hold in this library's fixed-`n`, static-corruption, pull-based UC
model (`Execution.lean`, `HetMultiSession.lean`). `authGMWHybridWord` and `authGMWWordProtocol`
preserve the exact intermediate idealizations documented in `AuthGMWProtocol.lean` (monolithic
synchronous `finalizeWire`, `C.Nonempty`-gated `abort`, direct `C`-branching, implicit relay of
`owner`'s `mpGMWPairLinIn` check, and shared `pub` sync and `openReady` transcript); no UC
realization of `fAuthGMW n cap` and no equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Word-state heterogeneous subroutine family -/

/-- Word-state `(pairCount n + 1)`-session subroutine family matching `authGMWSubFamily n cap`,
combining `fMultiHComWord n` (session `0`) with pairwise-embedded `fHComMulWord` instances
(sessions `e.succ`). -/
@[expose] def authGMWSubFamilyWord (n : ℕ) (cap : ℕ → ℕ) :
    (j : Fin (pairCount n + 1)) →
      Protocol n (AuthGMWSubIn n j) (AuthGMWSubOut n j)
        (AuthGMWSubBackQ n j) (AuthGMWSubBackR n j) :=
  Fin.cases (fMultiHComWord n (authGMWMultiCap n cap)).toProtocol fun e =>
    (fHComMulWord (authGMWPairCap cap)).toProtocol.embedPair
      (pair0 e) (pair1 e) (pair0_ne_pair1 e)

namespace AuthGMWWordState

/-! ### Grouped association-list word states -/

/-- Wire-evaluation association-list fields of one party in `authGMWHybridWord`. -/
structure WireState (n : ℕ) : Type where
  /-- Recorded wire-defining commands `(w, op)` (head wins; filtered by `inBounds c` on read). -/
  wireCmd : List (ℕ × AuthGMWWireOp n) := []
  /-- Recorded input bits `(w, b)` for owned input wires (head wins). -/
  inputVal : List (ℕ × Bool) := []
  /-- Whether `false` has been committed at `mpGMWPairZero` in all pairwise banks. -/
  zeroCommitted : Bool := false
  /-- Monotone log of started wire indices. -/
  started : List ℕ := []
  /-- Committed additive shares `(w, sh)` (presence = `shareCommitted`, head wins). -/
  share : List (ℕ × Bool) := []
  /-- Local AND products `(w, loc)` (head wins). -/
  locAnd : List (ℕ × Bool) := []
  /-- Per-wire cross-term share rows `(w, cross)` (head wins). -/
  crossShare : List (ℕ × (Fin n → Bool)) := []
  /-- Monotone log of finalized ready wire indices. -/
  ready : List ℕ := []
  deriving DecidableEq

/-- Sacrificing multiplication-check association-list fields of one party (independent of `n`). -/
structure SacState : Type where
  /-- Sampled sacrifice mask shares `((w, t), a)` (presence = `sacStarted`, head wins). -/
  mask : List ((ℕ × ℕ) × Bool) := []
  /-- Committed sacrifice product shares `((w, t), c)` (presence = `sacProdCommitted`). -/
  prod : List ((ℕ × ℕ) × Bool) := []
  /-- Committed sacrifice coin shares `((w, t), e)` (presence = `sacCoinCommitted`). -/
  coin : List ((ℕ × ℕ) × Bool) := []
  /-- Monotone log of rounds `(w, t)` whose coin share has been opened. -/
  coinOpened : List (ℕ × ℕ) := []
  /-- Reconstructed public coins `((w, t), e)` (presence = `sacDOpened`, head wins). -/
  dOpen : List ((ℕ × ℕ) × Bool) := []
  /-- Reconstructed public masked wires `((w, t), d)` (presence = `sacVOpened`, head wins). -/
  vOpen : List ((ℕ × ℕ) × Bool) := []
  /-- Monotone log of verified sacrifice rounds `(w, t)`. -/
  verified : List (ℕ × ℕ) := []
  deriving DecidableEq, Repr

/-- Output-opening and abort association-list fields of one party in `authGMWHybridWord`. -/
structure OpenState (n : ℕ) : Type where
  /-- Monotone log of opening authorization votes `(w, recipient)`. -/
  openVote : List (ℕ × Fin n) := []
  /-- Monotone log of started opening pairs `(w, recipient)`. -/
  openStarted : List (ℕ × Fin n) := []
  /-- Monotone log of sent padded-share opening pairs `(w, recipient)`. -/
  openSent : List (ℕ × Fin n) := []
  /-- Reconstructed opened wire bits `(w, b)` (head wins). -/
  opened : List (ℕ × Bool) := []
  /-- Sticky abort flag. -/
  aborted : Bool := false
  deriving DecidableEq, Repr

/-- Grouped association-list word state mirroring `AuthGMWPartyState n`. -/
structure PartyState (n : ℕ) : Type where
  /-- Wire-evaluation tables. -/
  wire : WireState n := {}
  /-- Committed sync masks `(sk, r)` (presence = `syncMaskCommitted`, head wins). -/
  syncMask : List (AuthGMWSyncKey n × Bool) := []
  /-- Monotone log of verified sync rounds `sk`. -/
  syncVerified : List (AuthGMWSyncKey n) := []
  /-- Sacrificing multiplication-check tables. -/
  sac : SacState := {}
  /-- Output-opening tables and abort flag. -/
  openSt : OpenState n := {}
  deriving DecidableEq

/-- Association-list public sync and opening-readiness transcript mirroring `AuthGMWPubState n`. -/
structure PubState (n : ℕ) : Type where
  /-- Recorded sync challenge bits `(sk, ch)` (head wins). -/
  syncChallenge : List (AuthGMWSyncKey n × Bool) := []
  /-- Recorded sync response bits `(sk, z)` (head wins). -/
  syncResponse : List (AuthGMWSyncKey n × Bool) := []
  /-- Recorded public opening-readiness announcements `(party, wire, recipient)`. -/
  openReady : List (Fin n × ℕ × Fin n) := []
  deriving DecidableEq, Repr

/-- Combined outer association-list word state mirroring `AuthGMWHybridState n`. -/
structure HybridState (n : ℕ) : Type where
  /-- Per-party local word states. -/
  party : Fin n → PartyState n := fun _ => {}
  /-- Public sync challenge/response and `openReady` transcript. -/
  pub : PubState n := {}

/-- Look up party `p`'s wire command at `w`, ignoring entries violating `AuthGMWWireOp.inBounds c`
so even off-image decoded states only reference operand wires below `c`. -/
@[expose] def PartyState.wireCmdAt {n : ℕ} (c : ℕ) (p : PartyState n) (w : ℕ) :
    Option (AuthGMWWireOp n) :=
  match p.wire.wireCmd.lookup w with
  | some op => if op.inBounds c then some op else none
  | none => none

/-- Every wire command returned by `PartyState.wireCmdAt c` is in bounds for `c`. -/
theorem PartyState.wireCmdAt_inBounds {n c w : ℕ} {p : PartyState n} {op : AuthGMWWireOp n}
    (h : p.wireCmdAt c w = some op) : op.inBounds c = true := by
  dsimp only [PartyState.wireCmdAt] at h
  cases hlk : p.wire.wireCmd.lookup w with
  | none => simp [hlk] at h
  | some op' =>
    simp only [hlk] at h
    split_ifs at h with hb
    exact Option.some.inj h ▸ hb

/-- Interpret `PartyState n` as `AuthGMWPartyState n` at wire capacity `c`. -/
@[expose] def PartyState.toPartyState {n : ℕ} (c : ℕ) (p : PartyState n) : AuthGMWPartyState n where
  wireCmd := p.wireCmdAt c
  inputVal w := p.wire.inputVal.lookup w
  openVote k := p.openSt.openVote.contains k
  zeroCommitted := p.wire.zeroCommitted
  started w := p.wire.started.contains w
  shareCommitted w := (p.wire.share.lookup w).isSome
  share w := (p.wire.share.lookup w).getD false
  locAnd w := (p.wire.locAnd.lookup w).getD false
  crossShare k := ((p.wire.crossShare.lookup k.1).getD fun _ => false) k.2
  syncMaskCommitted sk := (p.syncMask.lookup sk).isSome
  syncMaskBit sk := (p.syncMask.lookup sk).getD false
  syncVerified sk := p.syncVerified.contains sk
  sacStarted k := (p.sac.mask.lookup k).isSome
  sacMask k := (p.sac.mask.lookup k).getD false
  sacProdCommitted k := (p.sac.prod.lookup k).isSome
  sacProd k := (p.sac.prod.lookup k).getD false
  sacCoinCommitted k := (p.sac.coin.lookup k).isSome
  sacCoinBit k := (p.sac.coin.lookup k).getD false
  sacCoinOpened k := p.sac.coinOpened.contains k
  sacDOpened k := (p.sac.dOpen.lookup k).isSome
  sacCoinVal k := (p.sac.dOpen.lookup k).getD false
  sacVOpened k := (p.sac.vOpen.lookup k).isSome
  sacDVal k := (p.sac.vOpen.lookup k).getD false
  sacVerified k := p.sac.verified.contains k
  ready w := p.wire.ready.contains w
  openStarted k := p.openSt.openStarted.contains k
  openSent k := p.openSt.openSent.contains k
  opened w := p.openSt.opened.lookup w
  aborted := p.openSt.aborted

/-- Interpret `PubState n` as `AuthGMWPubState n`. -/
@[expose] def PubState.toPubState {n : ℕ} (pub : PubState n) : AuthGMWPubState n where
  syncChallenge sk := pub.syncChallenge.lookup sk
  syncResponse sk := pub.syncResponse.lookup sk
  openReady k := pub.openReady.contains k

/-- Interpret `HybridState n` as `AuthGMWHybridState n` at wire capacity `c`. -/
@[expose] def HybridState.toHybridState {n : ℕ} (c : ℕ) (st : HybridState n) :
    AuthGMWHybridState n where
  party i := (st.party i).toPartyState c
  pub := st.pub.toPubState

/-! ### Small state-update and query-projection helpers -/

/-- Extract the owner of an optional `.input owner` wire command. -/
@[expose] def wireOpAsInput {n : ℕ} : Option (AuthGMWWireOp n) → Option (Fin n)
  | some (.input owner) => some owner
  | _ => none

/-- Extract the operand pair of an optional `.gate (.and w₁ w₂)` wire command. -/
@[expose] def wireOpAsAnd {n : ℕ} : Option (AuthGMWWireOp n) → Option (ℕ × ℕ)
  | some (.gate (.and w₁ w₂)) => some (w₁, w₂)
  | _ => none

/-- Operand wires returned by `wireOpAsAnd (p.wireCmdAt c w)` are strictly below `c`. -/
theorem wireOpAsAnd_wireCmdAt_lt {n c w w₁ w₂ : ℕ} {p : PartyState n}
    (h : wireOpAsAnd (p.wireCmdAt c w) = some (w₁, w₂)) : w₁ < c ∧ w₂ < c := by
  cases hcmd : p.wireCmdAt c w with
  | none => simp [hcmd, wireOpAsAnd] at h
  | some op =>
    have hb := PartyState.wireCmdAt_inBounds hcmd
    rcases op with _ | (_ | _ | _ | ⟨a, b⟩) <;>
      simp only [hcmd, wireOpAsAnd, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simpa [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds] using hb

/-- Local additive share for a linear gate (returns `false` on `.input` and `.and`). -/
@[expose] def localShareWord {n : ℕ} (i : Fin n) (sh : List (ℕ × Bool)) :
    AuthGMWWireOp n → Bool
  | .gate (.const b) => if i.val = 0 then b else false
  | .gate (.not w₁) =>
    if i.val = 0 then !((sh.lookup w₁).getD false) else (sh.lookup w₁).getD false
  | .gate (.xor w₁ w₂) => (sh.lookup w₁).getD false ^^ (sh.lookup w₂).getD false
  | _ => false

/-- Word-state counterpart of `authGMWSyncSlotReady`. -/
@[expose] def syncSlotReady {n : ℕ} (c : ℕ) (p : PartyState n) (w : ℕ) :
    AuthGMWSyncKind → Bool
  | .share => (p.wire.share.lookup w).isSome
  | .locAnd => (wireOpAsAnd (p.wireCmdAt c w)).isSome && p.wire.started.contains w
  | .cross => (wireOpAsAnd (p.wireCmdAt c w)).isSome && (p.wire.share.lookup w).isSome
  | .sacMask t => (wireOpAsAnd (p.wireCmdAt c w)).isSome && (p.sac.mask.lookup (w, t)).isSome

/-- Word-state counterpart of `authGMWSyncLocalBit`. -/
@[expose] def syncLocalBit {n : ℕ} (p : PartyState n) (w : ℕ) (v : Fin n) :
    AuthGMWSyncKind → Bool
  | .share => (p.wire.share.lookup w).getD false
  | .locAnd => (p.wire.locAnd.lookup w).getD false
  | .cross => ((p.wire.crossShare.lookup w).getD fun _ => false) v
  | .sacMask t => (p.sac.mask.lookup (w, t)).getD false

/-- Word-state counterpart of `authGMWAllSyncVerified`. -/
@[expose] def allSyncVerified {n : ℕ} (κ : ℕ) (p : PartyState n)
    (sender verifier : Fin n) (k : AuthGMWSyncKind) (w : ℕ) : Bool :=
  (List.range (κ + 1)).all fun t => p.syncVerified.contains ⟨sender, verifier, k, w, t⟩

/-- Word-state counterpart of `authGMWAllSacVerified`. -/
@[expose] def allSacVerified {n : ℕ} (κ : ℕ) (p : PartyState n) (w : ℕ) : Bool :=
  (List.range (κ + 1)).all fun t => p.sac.verified.contains (w, t)

/-- Word-state counterpart of `authGMWAllOpenStarted`. -/
@[expose] def allOpenStarted {n : ℕ} (pub : PubState n) (w : ℕ) (r : Fin n) : Bool :=
  (List.finRange n).all fun k => pub.openReady.contains (k, w, r)

/-- Update party `i`'s local state in `HybridState n`. -/
@[expose] def HybridState.updParty {n : ℕ} (st : HybridState n) (i : Fin n) (p : PartyState n) :
    HybridState n :=
  { st with party := Function.update st.party i p }

/-- Update party `i`'s `WireState` in `HybridState n`. -/
@[expose] def HybridState.updWire {n : ℕ} (st : HybridState n) (i : Fin n) (ws : WireState n) :
    HybridState n :=
  st.updParty i { st.party i with wire := ws }

/-- Update party `i`'s `SacState` in `HybridState n`. -/
@[expose] def HybridState.updSac {n : ℕ} (st : HybridState n) (i : Fin n) (sc : SacState) :
    HybridState n :=
  st.updParty i { st.party i with sac := sc }

/-- Update party `i`'s `OpenState` in `HybridState n`. -/
@[expose] def HybridState.updOpen {n : ℕ} (st : HybridState n) (i : Fin n) (os : OpenState n) :
    HybridState n :=
  st.updParty i { st.party i with openSt := os }

/-- Record party `i`'s committed wire share `(w, sh)`. -/
@[expose] def HybridState.updShare {n : ℕ} (st : HybridState n) (i : Fin n) (w : ℕ) (sh : Bool) :
    HybridState n :=
  let ws := (st.party i).wire
  st.updWire i { ws with share := (w, sh) :: ws.share }

/-- Record a public sync challenge bit `(sk, b)`. -/
@[expose] def HybridState.updSyncCh {n : ℕ} (st : HybridState n) (sk : AuthGMWSyncKey n)
    (b : Bool) : HybridState n :=
  { st with pub := { st.pub with syncChallenge := (sk, b) :: st.pub.syncChallenge } }

/-- Record a public sync response bit `(sk, b)`. -/
@[expose] def HybridState.updSyncResp {n : ℕ} (st : HybridState n) (sk : AuthGMWSyncKey n)
    (b : Bool) : HybridState n :=
  { st with pub := { st.pub with syncResponse := (sk, b) :: st.pub.syncResponse } }

/-- Record a public opening-readiness announcement `(i, w, r)`. -/
@[expose] def HybridState.updOpenReady {n : ℕ} (st : HybridState n) (i : Fin n) (w : ℕ)
    (r : Fin n) : HybridState n :=
  { st with pub := { st.pub with openReady := (i, w, r) :: st.pub.openReady } }

/-- Mark wire `w` ready for every honest party `i ∉ C`. -/
@[expose] def HybridState.setReadyAll {n : ℕ} (C : Finset (Fin n)) (w : ℕ) (st : HybridState n) :
    HybridState n :=
  { st with party := fun i =>
      if i ∈ C then st.party i
      else
        let p := st.party i
        { p with wire := { p.wire with ready := w :: p.wire.ready } } }

/-- Set the sticky abort flag for every honest party `i ∉ C` when `C.Nonempty`; no-op when
`C = ∅`. -/
@[expose] def HybridState.setAbortAll {n : ℕ} (C : Finset (Fin n)) (st : HybridState n) :
    HybridState n :=
  if C.Nonempty then
    { st with party := fun i =>
        if i ∈ C then st.party i
        else { st.party i with openSt := { (st.party i).openSt with aborted := true } } }
  else st

/-! ### Party-port and outer-network word-state transitions -/

/-- Word-state party-port transition mirroring `AuthGMWPartyState.onInput`. -/
@[expose] def PartyState.stepInput {n : ℕ} (c : ℕ) (i : Fin n) (x : AuthGMWInput n)
    (p : PartyState n) : Option AuthGMWOutput × PartyState n :=
  match x with
  | .commitInput w owner b =>
    if decide (w < c) && (p.wireCmdAt c w).isNone then
      (none, { p with wire := { p.wire with
        wireCmd := (w, .input owner) :: p.wire.wireCmd
        inputVal := if i = owner then (w, b) :: p.wire.inputVal else p.wire.inputVal } })
    else (none, p)
  | .gate w g =>
    if decide (w < c) && g.inBounds c && (p.wireCmdAt c w).isNone then
      (none, { p with wire := { p.wire with wireCmd := (w, .gate g) :: p.wire.wireCmd } })
    else (none, p)
  | .openTo w r =>
    if decide (w < c) then
      (none, { p with openSt := { p.openSt with openVote := (w, r) :: p.openSt.openVote } })
    else (none, p)
  | .queryWire w =>
    if decide (w < c) && p.wire.ready.contains w then (some .wireReady, p)
    else if p.openSt.aborted then (some .aborted, p)
    else (none, p)
  | .queryOpen w =>
    if decide (w < c) && (p.openSt.opened.lookup w).isSome then
      ((p.openSt.opened.lookup w).map .opened, p)
    else if p.openSt.aborted then (some .aborted, p)
    else (none, p)

/-- Word-state `initZero` branch. -/
@[expose] def netInitZero {n : ℕ} (C : Finset (Fin n)) (i : Fin n) (st : HybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if i ∈ C then pure (.ack, st)
  else
    let ws := (st.party i).wire
    if !ws.zeroCommitted then do
      authGMWQueryPairAllPeers i (.commit mpGMWPairZero false)
      pure (.ack, st.updWire i { ws with zeroCommitted := true })
    else pure (.ack, st)

/-- Word-state `startWire` branch. -/
@[expose] def netStartWire {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w : ℕ)
    (op : AuthGMWWireOp n) (st : HybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if i ∈ C then pure (.ack, st)
  else
    let p := st.party i
    if decide (w < c) && !p.openSt.aborted && !p.wire.started.contains w &&
        op.depsReady p.wire.ready && decide (p.wireCmdAt c w = some op) then
      match wireOpAsInput (some op) with
      | some owner =>
        if p.wire.zeroCommitted then
          let st' := st.updWire i { p.wire with started := w :: p.wire.started }
          if hio : i = owner then do
            authGMWQueryPairAllPeers i (.reqMul (mpGMWMulId κ w .input) (mpGMWSpecIn κ w))
            pure (.ack, st')
          else do
            let _ ← authGMWQueryPair i owner hio
              (.reqMul (mpGMWMulId κ w .input) (mpGMWSpecIn κ w))
            pure (.ack, st')
        else pure (.ack, st)
      | none =>
        match wireOpAsAnd (some op) with
        | some (w₁, w₂) => do
          let loc := (p.wire.share.lookup w₁).getD false && (p.wire.share.lookup w₂).getD false
          let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w .locAnd) loc)
          authGMWForPeers i fun j h => do
            let _ ← authGMWQueryPair i j h (.commit (mpGMWPairSlot κ w .locAnd) loc)
            let _ ← authGMWQueryPair i j h
              (.proveAnd (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
                (mpGMWPairSlot κ w .locAnd))
            let _ ← authGMWQueryPair i j h (.reqMul (mpGMWMulId κ w .ab) (mpGMWSpecAB κ w w₁ w₂))
            let _ ← authGMWQueryPair i j h (.reqMul (mpGMWMulId κ w .ba) (mpGMWSpecBA κ w w₁ w₂))
            pure ()
          pure (.ack, st.updWire i { p.wire with
            started := w :: p.wire.started
            locAnd := (w, loc) :: p.wire.locAnd })
        | none => do
          let sh := localShareWord i p.wire.share op
          let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w .share) sh)
          authGMWQueryPairAllPeers i (.commit (mpGMWPairSlot κ w .share) sh)
          let st' := st.updWire i { p.wire with
            started := w :: p.wire.started
            share := (w, sh) :: p.wire.share }
          match mpGMWGateOpen κ i w op with
          | some (ids, _) => do
            let _ ← authGMWQueryMH i (.openLin ids)
            pure (.ack, st')
          | none => pure (.ack, st')
    else pure (.ack, st)

/-- Word-state `finishInputShare` branch. -/
@[expose] def netFinishInput {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w : ℕ)
    (st : HybridState n) : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if i ∈ C then pure (.ack, st)
  else
    let p := st.party i
    if decide (w < c) && !p.openSt.aborted && p.wire.started.contains w &&
        !(p.wire.share.lookup w).isSome then
      match wireOpAsInput (p.wireCmdAt c w) with
      | some owner =>
        if hio : i = owner then do
          let acc ← (List.finRange n).foldlM
            (fun (acc : Option Bool) j =>
              if h : i ≠ j then do
                let rm ← authGMWQueryPair i j h (.queryMul (mpGMWMulId κ w .input))
                pure (match acc, authGMWExtractMulShare rm with
                  | some a, some r => some (a ^^ r)
                  | _, _ => none)
              else pure acc) (some false)
          match acc with
          | some maskXor => do
            let sh := (p.wire.inputVal.lookup w).getD false ^^ maskXor
            let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w .share) sh)
            authGMWQueryPairAllPeers i (.commit (mpGMWPairSlot κ w .share) sh)
            pure (.ack, st.updShare i w sh)
          | none => pure (.ack, st)
        else do
          let rm ← authGMWQueryPair i owner hio (.queryMul (mpGMWMulId κ w .input))
          match authGMWExtractMulShare rm with
          | some r => do
            let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w .share) r)
            authGMWQueryPairAllPeers i (.commit (mpGMWPairSlot κ w .share) r)
            let _ ← authGMWQueryPair i owner hio (.openLin (mpGMWPairLinIn κ w))
            pure (.ack, st.updShare i w r)
          | none => pure (.ack, st)
      | none => pure (.ack, st)
    else pure (.ack, st)

/-- Word-state `finishAndShare` branch. -/
@[expose] def netFinishAnd {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w : ℕ)
    (st : HybridState n) : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if i ∈ C then pure (.ack, st)
  else
    let p := st.party i
    if decide (w < c) && !p.openSt.aborted && p.wire.started.contains w &&
        !(p.wire.share.lookup w).isSome then
      match wireOpAsAnd (p.wireCmdAt c w) with
      | some _ => do
        let collected ← (List.finRange n).foldlM
          (fun (acc : Bool × (Fin n → Bool)) j =>
            if h : i ≠ j then do
              let r1 ← authGMWQueryPair i j h (.queryMul (mpGMWMulId κ w .ab))
              let r2 ← authGMWQueryPair i j h (.queryMul (mpGMWMulId κ w .ba))
              pure (match authGMWExtractMulShare r1, authGMWExtractMulShare r2 with
                | some u1, some u2 => (acc.1, Function.update acc.2 j (u1 ^^ u2))
                | _, _ => (false, acc.2))
            else pure acc) (true, fun _ => false)
        if collected.1 then do
          let cross := collected.2
          authGMWForPeers i fun j h => do
            let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w (.cross j)) (cross j))
            let _ ← authGMWQueryPair i j h (.commit (mpGMWPairSlot κ w .cross) (cross j))
            let _ ← authGMWQueryPair i j h (.openLin (mpGMWPairLinCross κ w))
            pure ()
          let sh := (p.wire.locAnd.lookup w).getD false ^^ xorPeers i cross
          let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w .share) sh)
          authGMWQueryPairAllPeers i (.commit (mpGMWPairSlot κ w .share) sh)
          let _ ← authGMWQueryMH i (.openLin (mpGMWLinAnd κ w i))
          pure (.ack, st.updWire i { p.wire with
            share := (w, sh) :: p.wire.share
            crossShare := (w, cross) :: p.wire.crossShare })
        else pure (.ack, st)
      | none => pure (.ack, st)
    else pure (.ack, st)

/-- Word-state `sacStart` branch. -/
@[expose] def netSacStart {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if i ∈ C then pure (.ack, st)
  else
    let p := st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.openSt.aborted && p.wire.started.contains w &&
        !(p.sac.mask.lookup (w, t)).isSome then
      match wireOpAsAnd (p.wireCmdAt c w) with
      | some (_, w₂) => do
        let a ← ProbOracleComp.sample unifBool
        let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w (.sacMask t)) a)
        authGMWForPeers i fun j h => do
          let _ ← authGMWQueryPair i j h (.commit (mpGMWPairSlot κ w (.sacMask t)) a)
          let _ ← authGMWQueryPair i j h
            (.reqMul (mpGMWMulId κ w (.sacAY t)) (mpGMWSpecSacAY κ w w₂ t))
          let _ ← authGMWQueryPair i j h
            (.reqMul (mpGMWMulId κ w (.sacYA t)) (mpGMWSpecSacYA κ w w₂ t))
          pure ()
        pure (.ack, st.updSac i { p.sac with mask := ((w, t), a) :: p.sac.mask })
      | none => pure (.ack, st)
    else pure (.ack, st)

/-- Word-state `sacFinishProd` branch. -/
@[expose] def netSacFinishProd {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if i ∈ C then pure (.ack, st)
  else
    let p := st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.openSt.aborted &&
        (p.sac.mask.lookup (w, t)).isSome && !(p.sac.prod.lookup (w, t)).isSome then
      match wireOpAsAnd (p.wireCmdAt c w) with
      | some (_, w₂) => do
        let acc ← (List.finRange n).foldlM
          (fun (acc : Option Bool) j =>
            if h : i ≠ j then do
              let r1 ← authGMWQueryPair i j h (.queryMul (mpGMWMulId κ w (.sacAY t)))
              let r2 ← authGMWQueryPair i j h (.queryMul (mpGMWMulId κ w (.sacYA t)))
              pure (match acc, authGMWExtractMulShare r1, authGMWExtractMulShare r2 with
                | some s, some u1, some u2 => some (s ^^ (u1 ^^ u2))
                | _, _, _ => none)
            else pure acc) (some false)
        match acc with
        | some crossXor => do
          let cProd :=
            ((p.sac.mask.lookup (w, t)).getD false && (p.wire.share.lookup w₂).getD false) ^^
              crossXor
          let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w (.sacProd t)) cProd)
          pure (.ack, st.updSac i { p.sac with prod := ((w, t), cProd) :: p.sac.prod })
        | none => pure (.ack, st)
      | none => pure (.ack, st)
    else pure (.ack, st)

/-- Word-state `sacCommitCoin` branch. -/
@[expose] def netSacCommitCoin {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if i ∈ C then pure (.ack, st)
  else
    let p := st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.openSt.aborted &&
        (p.wire.share.lookup w).isSome && (p.sac.prod.lookup (w, t)).isSome &&
        !(p.sac.coin.lookup (w, t)).isSome then
      match wireOpAsAnd (p.wireCmdAt c w) with
      | some _ => do
        let ok ← (List.finRange n).foldlM (fun ok j =>
          if i ≠ j then do
            let r1 ← authGMWQueryMH i (.queryCommit j (mpGMWMultiSlot n κ w .share))
            let r2 ← authGMWQueryMH i (.queryCommit j (mpGMWMultiSlot n κ w (.sacMask t)))
            let r3 ← authGMWQueryMH i (.queryCommit j (mpGMWMultiSlot n κ w (.sacProd t)))
            pure (ok && allSyncVerified κ p j i (.sacMask t) w &&
              decide (r1 = some (.committed j (mpGMWMultiSlot n κ w .share))) &&
              decide (r2 = some (.committed j (mpGMWMultiSlot n κ w (.sacMask t)))) &&
              decide (r3 = some (.committed j (mpGMWMultiSlot n κ w (.sacProd t)))))
          else pure ok) true
        if ok then do
          let eBit ← ProbOracleComp.sample unifBool
          let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w (.sacCoin t)) eBit)
          pure (.ack, st.updSac i { p.sac with coin := ((w, t), eBit) :: p.sac.coin })
        else pure (.ack, st)
      | none => pure (.ack, st)
    else pure (.ack, st)

/-- Word-state `sacOpenCoin` branch. -/
@[expose] def netSacOpenCoin {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if i ∈ C then pure (.ack, st)
  else
    let p := st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.openSt.aborted &&
        (p.sac.coin.lookup (w, t)).isSome && !p.sac.coinOpened.contains (w, t) then do
      let ok ← (List.finRange n).foldlM (fun ok j =>
        if i ≠ j then do
          let rc ← authGMWQueryMH i (.queryCommit j (mpGMWMultiSlot n κ w (.sacCoin t)))
          pure (ok && decide (rc = some (.committed j (mpGMWMultiSlot n κ w (.sacCoin t)))))
        else pure ok) true
      if ok then do
        let _ ← authGMWQueryMH i (.openLin (mpGMWSacCoinIds n κ w t))
        pure (.ack, st.updSac i { p.sac with coinOpened := (w, t) :: p.sac.coinOpened })
      else pure (.ack, st)
    else pure (.ack, st)

/-- Word-state `sacOpenD` branch. -/
@[expose] def netSacOpenD {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if i ∈ C then pure (.ack, st)
  else
    let p := st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.openSt.aborted &&
        p.sac.coinOpened.contains (w, t) && !(p.sac.dOpen.lookup (w, t)).isSome then
      match wireOpAsAnd (p.wireCmdAt c w) with
      | some (w₁, _) => do
        match ← authGMWCollectPeerMultiOpen i (mpGMWSacCoinIds n κ w t) with
        | some peerE => do
          let e := (p.sac.coin.lookup (w, t)).getD false ^^ peerE
          let _ ← authGMWQueryMH i (.openLin (mpGMWSacDIds n κ w w₁ t e))
          pure (.ack, st.updSac i { p.sac with dOpen := ((w, t), e) :: p.sac.dOpen })
        | none => pure (.ack, st)
      | none => pure (.ack, st)
    else pure (.ack, st)

/-- Word-state `sacOpenV` branch. -/
@[expose] def netSacOpenV {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if i ∈ C then pure (.ack, st)
  else
    let p := st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.openSt.aborted &&
        (p.sac.dOpen.lookup (w, t)).isSome && !(p.sac.vOpen.lookup (w, t)).isSome then
      match wireOpAsAnd (p.wireCmdAt c w) with
      | some (w₁, w₂) => do
        let e := (p.sac.dOpen.lookup (w, t)).getD false
        match ← authGMWCollectPeerMultiOpen i (mpGMWSacDIds n κ w w₁ t e) with
        | some peerD => do
          let d := (p.sac.mask.lookup (w, t)).getD false ^^
            (e && (p.wire.share.lookup w₁).getD false) ^^ peerD
          let _ ← authGMWQueryMH i (.openLin (mpGMWSacVIds n κ w w₂ t e d))
          pure (.ack, st.updSac i { p.sac with vOpen := ((w, t), d) :: p.sac.vOpen })
        | none => pure (.ack, st)
      | none => pure (.ack, st)
    else pure (.ack, st)

/-- Word-state `sacVerify` branch. -/
@[expose] def netSacVerify {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if i ∈ C then pure (.ack, st)
  else
    let p := st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.openSt.aborted &&
        (p.sac.vOpen.lookup (w, t)).isSome && !p.sac.verified.contains (w, t) then
      match wireOpAsAnd (p.wireCmdAt c w) with
      | some (_, w₂) => do
        let e := (p.sac.dOpen.lookup (w, t)).getD false
        let d := (p.sac.vOpen.lookup (w, t)).getD false
        match ← authGMWCollectPeerMultiOpen i (mpGMWSacVIds n κ w w₂ t e d) with
        | some peerV =>
          let vSelf := (p.sac.prod.lookup (w, t)).getD false ^^
            (e && (p.wire.share.lookup w).getD false) ^^
            (d && (p.wire.share.lookup w₂).getD false)
          if !(vSelf ^^ peerV) then
            pure (.ack, st.updSac i { p.sac with verified := (w, t) :: p.sac.verified })
          else pure (.ack, st)
        | none => pure (.ack, st)
      | none => pure (.ack, st)
    else pure (.ack, st)

/-- Word-state `syncCommitMask` branch. -/
@[expose] def netSyncCommitMask {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sk : AuthGMWSyncKey n)
    (st : HybridState n) : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if hne : sk.sender ≠ sk.verifier then
    let p := st.party sk.sender
    if decide (sk.sender ∉ C) && sk.valid κ c && syncSlotReady c p sk.wire sk.kind &&
        !(p.syncMask.lookup sk).isSome then do
      let r ← ProbOracleComp.sample unifBool
      let _ ← authGMWQueryMH sk.sender
        (.commit (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)) r)
      let _ ← authGMWQueryPair sk.sender sk.verifier hne
        (.commit (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) r)
      pure (.ack, st.updParty sk.sender { p with syncMask := (sk, r) :: p.syncMask })
    else pure (.ack, st)
  else pure (.ack, st)

/-- Word-state `syncChallenge` branch. -/
@[expose] def netSyncChallenge {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sk : AuthGMWSyncKey n)
    (cCorrupt : Bool) (st : HybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if hne : sk.verifier ≠ sk.sender then
    if sk.valid κ c && (st.pub.syncChallenge.lookup sk).isNone then
      if sk.verifier ∈ C then pure (.pubBit (some cCorrupt), st.updSyncCh sk cCorrupt)
      else do
        let md := mpGMWMultiSlot n κ sk.wire (sk.kind.multiSlot sk.verifier)
        let mm := mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)
        let pd := mpGMWPairSlot κ sk.wire sk.kind.pairSlot
        let pm := mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)
        let r1 ← authGMWQueryMH sk.verifier (.queryCommit sk.sender md)
        let r2 ← authGMWQueryMH sk.verifier (.queryCommit sk.sender mm)
        let r3 ← authGMWQueryPair sk.verifier sk.sender hne (.queryCommit pd)
        let r4 ← authGMWQueryPair sk.verifier sk.sender hne (.queryCommit pm)
        if decide (r1 = some (.committed sk.sender md)) &&
            decide (r2 = some (.committed sk.sender mm)) &&
            decide (r3 = some (.committed pd)) && decide (r4 = some (.committed pm)) then do
          let ch ← ProbOracleComp.sample unifBool
          pure (.pubBit (some ch), st.updSyncCh sk ch)
        else pure (.pubBit none, st)
    else pure (.pubBit (st.pub.syncChallenge.lookup sk), st)
  else pure (.pubBit none, st)

/-- Word-state `syncRespond` branch. -/
@[expose] def netSyncRespond {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sk : AuthGMWSyncKey n)
    (zCorrupt : Bool) (st : HybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if hne : sk.sender ≠ sk.verifier then
    if sk.valid κ c && (st.pub.syncResponse.lookup sk).isNone then
      match st.pub.syncChallenge.lookup sk with
      | some ch =>
        if sk.sender ∈ C then pure (.pubBit (some zCorrupt), st.updSyncResp sk zCorrupt)
        else
          let p := st.party sk.sender
          if syncSlotReady c p sk.wire sk.kind && (p.syncMask.lookup sk).isSome then do
            let _ ← authGMWQueryMH sk.sender
              (.openLin (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch))
            let _ ← authGMWQueryPair sk.sender sk.verifier hne
              (.openLin (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch))
            let z := (p.syncMask.lookup sk).getD false ^^
              (ch && syncLocalBit p sk.wire sk.verifier sk.kind)
            pure (.pubBit (some z), st.updSyncResp sk z)
          else pure (.pubBit none, st)
      | none => pure (.pubBit none, st)
    else pure (.pubBit (st.pub.syncResponse.lookup sk), st)
  else pure (.pubBit none, st)

/-- Word-state `syncVerify` branch. -/
@[expose] def netSyncVerify {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sk : AuthGMWSyncKey n)
    (st : HybridState n) : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if hne : sk.verifier ≠ sk.sender then
    let p := st.party sk.verifier
    if decide (sk.verifier ∉ C) && sk.valid κ c && !p.syncVerified.contains sk then
      match st.pub.syncChallenge.lookup sk, st.pub.syncResponse.lookup sk with
      | some ch, some z => do
        let mIds := mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch
        let pIds := mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch
        let rm ← authGMWQueryMH sk.verifier (.queryOpen sk.sender mIds)
        let rp ← authGMWQueryPair sk.verifier sk.sender hne (.queryOpen pIds)
        if decide (rm = some (.openedLin sk.sender mIds z)) &&
            decide (rp = some (.openedLin pIds z)) then
          pure (.ack, st.updParty sk.verifier { p with syncVerified := sk :: p.syncVerified })
        else pure (.ack, st)
      | _, _ => pure (.ack, st)
    else pure (.ack, st)
  else pure (.ack, st)

/-- Word-state per-peer readiness check mirroring `authGMWCheckPeerWire`. -/
@[expose] def checkPeerWire {n : ℕ} (κ : ℕ) (i j : Fin n) (hne : i ≠ j)
    (p : PartyState n) (w : ℕ) (op : AuthGMWWireOp n) :
    ProbOracleComp (AuthGMWSubSpec n) Bool :=
  if !allSyncVerified κ p j i .share w then pure false
  else
    match wireOpAsInput (some op) with
    | some owner => do
      let rc ← authGMWQueryMH i (.queryCommit j (mpGMWMultiSlot n κ w .share))
      let okCom := decide (rc = some (.committed j (mpGMWMultiSlot n κ w .share)))
      if i = owner then do
        let ro ← authGMWQueryPair i j hne (.queryOpen (mpGMWPairLinIn κ w))
        pure (okCom && decide (ro = some (.openedLin (mpGMWPairLinIn κ w) false)))
      else pure okCom
    | none =>
      match wireOpAsAnd (some op) with
      | some (w₁, w₂) =>
        if allSyncVerified κ p j i .locAnd w && allSyncVerified κ p j i .cross w then do
          let ra ← authGMWQueryPair i j hne
            (.queryAnd (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
              (mpGMWPairSlot κ w .locAnd))
          let rx ← authGMWQueryPair i j hne (.queryOpen (mpGMWPairLinCross κ w))
          let rm ← authGMWQueryMH i (.queryOpen j (mpGMWLinAnd κ w j))
          pure (decide (ra = some (.andVerified (pairRoleOf j i) (mpGMWPairSlot κ w₁ .share)
              (mpGMWPairSlot κ w₂ .share) (mpGMWPairSlot κ w .locAnd))) &&
            decide (rx = some (.openedLin (mpGMWPairLinCross κ w) false)) &&
            decide (rm = some (.openedLin j (mpGMWLinAnd κ w j) false)))
        else pure false
      | none =>
        match mpGMWGateOpen κ j w op with
        | some (ids, exp) => do
          let ro ← authGMWQueryMH i (.queryOpen j ids)
          pure (decide (ro = some (.openedLin j ids exp)))
        | none => pure false

/-- Word-state per-party readiness check mirroring `authGMWPartyCanFinalize`. -/
@[expose] def partyCanFinalize {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (p : PartyState n) (w : ℕ) (op : AuthGMWWireOp n) :
    ProbOracleComp (AuthGMWSubSpec n) Bool :=
  let sacOk := if (wireOpAsAnd (some op)).isSome then allSacVerified κ p w else true
  if i ∈ C then pure true
  else if decide (w < c) && !p.openSt.aborted && !p.wire.ready.contains w &&
      (p.wire.share.lookup w).isSome && sacOk && decide (p.wireCmdAt c w = some op) then
    (List.finRange n).foldlM (fun ok j =>
      if h : i ≠ j then do let okj ← checkPeerWire κ i j h p w op; pure (ok && okj)
      else pure ok) true
  else pure false

/-- Word-state `finalizeWire` branch. -/
@[expose] def netFinalizeWire {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (w : ℕ)
    (op : AuthGMWWireOp n) (st : HybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) := do
  let ok ← (List.finRange n).foldlM (fun ok i => do
    let oki ← partyCanFinalize κ c C i (st.party i) w op
    pure (ok && oki)) true
  pure (.ack, if ok then st.setReadyAll C w else st)

/-- Word-state `startOpen` branch. -/
@[expose] def netStartOpen {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w : ℕ)
    (r : Fin n) (st : HybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if i ∈ C then
    if decide (w < c) && !st.pub.openReady.contains (i, w, r) then
      pure (.ack, st.updOpenReady i w r)
    else pure (.ack, st)
  else
    let p := st.party i
    let st' := (st.updOpen i { p.openSt with openStarted := (w, r) :: p.openSt.openStarted })
      |>.updOpenReady i w r
    if decide (w < c) && !p.openSt.aborted && p.wire.ready.contains w && p.wire.zeroCommitted &&
        p.openSt.openVote.contains (w, r) && !p.openSt.openStarted.contains (w, r) then
      if hir : i = r then do
        authGMWForPeers i fun j h => do
          let rRole := pairRoleOf r j
          let _ ← authGMWQueryPair i j h
            (.reqMul (mpGMWMulId κ w (.pad rRole)) (mpGMWSpecPad κ w rRole))
          pure ()
        pure (.ack, st')
      else do
        let rRole := pairRoleOf r i
        let _ ← authGMWQueryPair i r hir
          (.reqMul (mpGMWMulId κ w (.pad rRole)) (mpGMWSpecPad κ w rRole))
        pure (.ack, st')
    else pure (.ack, st)

/-- Word-state `sendOpen` branch. -/
@[expose] def netSendOpen {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sender : Fin n) (w : ℕ)
    (r : Fin n) (st : HybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if hne : sender ≠ r then
    if sender ∈ C then pure (.ack, st)
    else
      let p := st.party sender
      if decide (w < c) && !p.openSt.aborted && p.openSt.openStarted.contains (w, r) &&
          !p.openSt.openSent.contains (w, r) && allOpenStarted st.pub w r then do
        let rRole := pairRoleOf r sender
        let rm ← authGMWQueryPair sender r hne (.queryMul (mpGMWMulId κ w (.pad rRole)))
        match authGMWExtractMulShare rm with
        | some _ => do
          let _ ← authGMWQueryPair sender r hne (.openLin (mpGMWPairLinOpen κ w rRole))
          pure (.ack, st.updOpen sender { p.openSt with openSent := (w, r) :: p.openSt.openSent })
        | none => pure (.ack, st)
      else pure (.ack, st)
  else pure (.ack, st)

/-- Word-state `finalizeOpen` branch. -/
@[expose] def netFinalizeOpen {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (w : ℕ) (r : Fin n)
    (st : HybridState n) : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  if r ∈ C then pure (.ack, st)
  else
    let p := st.party r
    if decide (w < c) && !p.openSt.aborted && p.openSt.openStarted.contains (w, r) &&
        (p.openSt.opened.lookup w).isNone then do
      let acc ← (List.finRange n).foldlM (fun (acc : Option Bool) j =>
        if h : r ≠ j then do
          let rRole := pairRoleOf r j
          let rm ← authGMWQueryPair r j h (.queryMul (mpGMWMulId κ w (.pad rRole)))
          let ro ← authGMWQueryPair r j h (.queryOpen (mpGMWPairLinOpen κ w rRole))
          pure (match acc, authGMWExtractMulShare rm,
              authGMWExtractPairOpened (mpGMWPairLinOpen κ w rRole) ro with
            | some a, some pad, some d => some (a ^^ (d ^^ pad))
            | _, _, _ => none)
        else pure acc) (some false)
      match acc with
      | some peerXor =>
        pure (.ack, st.updOpen r { p.openSt with
          opened := (w, (p.wire.share.lookup w).getD false ^^ peerXor) :: p.openSt.opened })
      | none => pure (.ack, st)
    else pure (.ack, st)

/-- Word-state outer network handler mirroring `authGMWNetHandle`. -/
@[expose] def netHandleWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (st : HybridState n) : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  match q with
  | .initZero i => netInitZero C i st
  | .startWire i w op => netStartWire κ c C i w op st
  | .finishInputShare i w => netFinishInput κ c C i w st
  | .finishAndShare i w => netFinishAnd κ c C i w st
  | .sacStart i w t => netSacStart κ c C i w t st
  | .sacFinishProd i w t => netSacFinishProd κ c C i w t st
  | .sacCommitCoin i w t => netSacCommitCoin κ c C i w t st
  | .sacOpenCoin i w t => netSacOpenCoin κ c C i w t st
  | .sacOpenD i w t => netSacOpenD κ c C i w t st
  | .sacOpenV i w t => netSacOpenV κ c C i w t st
  | .sacVerify i w t => netSacVerify κ c C i w t st
  | .syncCommitMask sk => netSyncCommitMask κ c C sk st
  | .syncChallenge sk b => netSyncChallenge κ c C sk b st
  | .syncRespond sk b => netSyncRespond κ c C sk b st
  | .syncVerify sk => netSyncVerify κ c C sk st
  | .finalizeWire w op => netFinalizeWire κ c C w op st
  | .startOpen i w r => netStartOpen κ c C i w r st
  | .sendOpen s w r => netSendOpen κ c C s w r st
  | .finalizeOpen w r => netFinalizeOpen κ c C w r st
  | .abort => pure (.ack, st.setAbortAll C)

end AuthGMWWordState

/-! ### Word-state hybrid and composed protocol -/

/-- Association-list word-state counterpart of `authGMWHybrid n cap`. -/
@[expose] def authGMWHybridWord (n : ℕ) (cap : ℕ → ℕ) :
    HetMultiHybridProtocol (pairCount n + 1) n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWNetQ n) AuthGMWNetR (AuthGMWSubIn n) (AuthGMWSubOut n) := fun κ C => {
  State := AuthGMWWordState.HybridState n
  init := pure {}
  handle
    | .inl (i, x) => fun st =>
      if i ∈ C then pure (none, st)
      else
        let res := (st.party i).stepInput (cap κ) i x
        pure (res.1, st.updParty i res.2)
    | .inr q => AuthGMWWordState.netHandleWord κ (cap κ) C q }

/-- Composed `n`-party word-state protocol matching `authGMWProtocol n cap`, running
`authGMWHybridWord n cap` over `authGMWSubFamilyWord n cap` (`fMultiHComWord n` and
pairwise-embedded `fHComMulWord`). -/
@[expose] def authGMWWordProtocol (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (AuthGMWInput n) AuthGMWOutput (AuthGMWCompNetQ n) (AuthGMWCompNetR n) :=
  composeHetFamily (authGMWHybridWord n cap) (authGMWSubFamilyWord n cap)

/-! ### Checked boundary witness -/

/- `PartyState.stepInput` and `wireCmdAt` boundary check at `n = 3`: `cap = 0` rejects writes, and
an off-image out-of-bounds AND entry is filtered out by `wireCmdAt 2` while an in-bounds entry is
retained. -/
private example :
    let p0 : AuthGMWWordState.PartyState 3 := {}
    let pBad : AuthGMWWordState.PartyState 3 :=
      { wire := { wireCmd := [(0, .gate (.and 0 9)), (1, .gate (.and 0 1))] } }
    (p0.stepInput 0 0 (.commitInput 0 0 true)).2.wire.wireCmd = [] ∧
      pBad.wireCmdAt 2 0 = none ∧
      pBad.wireCmdAt 2 1 = some (.gate (.and 0 1)) := by
  decide

end Cslib.Crypto.Protocols.UC

end
