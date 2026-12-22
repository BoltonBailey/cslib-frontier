/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ComposeStep
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWLayout
public import CslibFrontier.Crypto.Protocols.UC.HetMultiSession
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# General `n`-Party `fAuthGMW` Protocol over `fMultiHCom` and Pairwise `fHComMul`

Defines the general `n`-party hybrid protocol `authGMWHybrid n cap` and its heterogeneous
multi-session composition `authGMWProtocol n cap := composeHetFamily (authGMWHybrid n cap)
(authGMWSubFamily n cap)` over session `0` (`fMultiHCom n (authGMWMultiCap n cap)`) and
`pairCount n` pairwise `fHComMul` sessions (`(fHComMul (authGMWPairCap cap)).toProtocol.embedPair`),
targeting `fAuthGMW n cap` in this library's call-bounded, static-corruption, pull-based UC port
model (`Execution.lean`, adapting [Canetti2020], Sections 4 and 6.3; oracle call and coin counts
only, with unbounded local computation and no claim of PPT ITM UC).

Slot layout, parity/sacrifice algebra (`parityOn_and_eq_diag_xor_cross`, `parityOn_sacrifice_eq`,
`sacrifice_soundness_pmf`), and share-algebra steps are re-exported from `AuthGMWLayout.lean`;
end-to-end `UC.exec` execution witnesses (honest `C = ∅` AND-gate evaluation and `C = {1, 2}`
collusion regression) live in `AuthGMWHonest.lean` and `AuthGMWCollusion.lean`; the straight-line
dummy-adversary simulator `authGMWSim`, its call-budget bound, and closed ideal-execution step laws
live in `AuthGMWSim.lean`. Call-bounded UC realization of `fAuthGMW n cap` is not proved here or in
`AuthGMWSim.lean`.

## Protocol overview and model scope

Each logical wire `w < cap κ` is held as additive Boolean shares `(s_{w, i})_{i : Fin n}` with
`x_w = parityOn Finset.univ s_w`, committed in `fMultiHCom n` (`mpGMWMultiSlot n κ w .share`) and
each pairwise `fHComMul` session (`mpGMWPairSlot κ w .share`). Cross-functionality consistency for
`share`, `locAnd`, `cross`, and sacrifice mask `sacMask t` slots uses `κ + 1`-round masked XOR
checks (`syncCommitMask`, `syncChallenge`, `syncRespond`, `syncVerify`). `initZero` commits `false`
at `mpGMWPairZero` for `0 × 0` pads; `commitInput` shares random masks via `0 × 0` `reqMul`; linear
gates (`const`, `not`, `xor`) open `mpGMWGateOpen` in `fMultiHCom n`; `and` gates combine local
`proveAnd` products with pairwise `reqMul` cross-terms via `mpGMWLinAnd` and run a global
`(κ + 1)`-round sacrificing multiplication check (`sacStart`, `sacFinishProd`, `sacCommitCoin`,
`sacOpenCoin`, `sacOpenD`, `sacOpenV`, `sacVerify`) over `fMultiHCom n` so any additive error
injected between colluding corrupt parties is caught by every honest party with error probability
`2^{-(κ + 1)}`; and `openTo w r` masks each peer share with a fresh `0 × 0` pad in
`fHComMul({j, r})`. Private state lives in `AuthGMWHybridState.party`; `finalizeWire`, `sendOpen`,
and `abort` are synchronous public-control barriers matching `fAuthGMW`'s global `wires`,
unanimous `openVote`, and `aborted` flags.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSubIn`, `AuthGMWSubOut`, `AuthGMWSubBackQ`,
  `AuthGMWSubBackR`, `AuthGMWSubState`, `authGMWSubFamily`: heterogeneous subroutine family.
* `Cslib.Crypto.Protocols.UC.AuthGMWPartyState`, `AuthGMWPubState`, `AuthGMWHybridState`,
  `AuthGMWNetQ`, `AuthGMWNetR`, `AuthGMWCompNetQ`, `AuthGMWCompNetR`, `AuthGMWRealQ`,
  `AuthGMWRealR`, `authGMWNetHandle`, `authGMWHybrid`, `authGMWProtocol`, `authGMWHybridBudget`,
  `authGMWProtocolBudget`: hybrid/composed protocol and explicit call budgets.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMWSubFamily_polyBounded`, `authGMWHybrid_polyBounded`,
  `authGMWProtocol_polyBounded`: constant-in-`κ` polynomial call-budget bounds.
* `Cslib.Crypto.Protocols.UC.closeEval_authGMWReal_party`, `closeEval_authGMWReal_routedParty`,
  `closeEval_authGMWReal_subNet_multiHCom`, `closeEval_authGMWReal_subNet_pairMul`,
  `closeEval_authGMWReal_net_eq`, `closeEval_authGMWReal_net_abort`: closed single-step laws.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Heterogeneous subroutine family (`fMultiHCom n` + pairwise `fHComMul`) -/

/-- Session-indexed party input types of `authGMWSubFamily n cap`. -/
abbrev AuthGMWSubIn (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiHComInput n) (fun _ => HComMulInput)
/-- Session-indexed party output types of `authGMWSubFamily n cap`. -/
abbrev AuthGMWSubOut (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiHComOutput n) (fun _ => HComMulOutput)
/-- Session-indexed backdoor query types of `authGMWSubFamily n cap`. -/
abbrev AuthGMWSubBackQ (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiHComBackdoor n) (fun _ => HComMulBackdoor)
/-- Session-indexed backdoor reply types of `authGMWSubFamily n cap`. -/
abbrev AuthGMWSubBackR (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (Option (MultiHComOutput n)) (fun _ => HComMulBackR)

/-- Heterogeneous `(pairCount n + 1)`-session family combining `fMultiHCom n` (index `0`) with
pairwise embedded `fHComMul` instances (indices `e.succ`). -/
@[expose] def authGMWSubFamily (n : ℕ) (cap : ℕ → ℕ) :
    (j : Fin (pairCount n + 1)) →
      Protocol n (AuthGMWSubIn n j) (AuthGMWSubOut n j)
        (AuthGMWSubBackQ n j) (AuthGMWSubBackR n j) :=
  Fin.cases (fMultiHCom n (authGMWMultiCap n cap)).toProtocol fun e =>
    (fHComMul (authGMWPairCap cap)).toProtocol.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)

/-- Subroutine session-router state of `authGMWProtocol n cap` at `(κ, C)`. -/
abbrev AuthGMWSubState (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) : Type :=
  (j : Fin (pairCount n + 1)) → (authGMWSubFamily n cap j κ C).State

/-- Every session in `authGMWSubFamily n cap` has constant polynomial call budget `1`. -/
theorem authGMWSubFamily_polyBounded (n : ℕ) (cap : ℕ → ℕ) (j : Fin (pairCount n + 1)) :
    (authGMWSubFamily n cap j).PolyBounded 1 := by
  refine Fin.cases ?_ ?_ j
  · exact (fMultiHCom_polyBounded n (authGMWMultiCap n cap)).mono fun κ => by
      simp only [Polynomial.eval_zero, Polynomial.eval_one]
      exact Nat.zero_le 1
  · intro e
    exact (fHComMul_polyBounded (authGMWPairCap cap)).embedPair
      (pair0 e) (pair1 e) (pair0_ne_pair1 e)

/-! ### Per-party state, public sync state, and network interface -/

/-- Local private state of one party in `authGMWHybrid n cap`. -/
@[ext]
structure AuthGMWPartyState (n : ℕ) : Type where
  /-- Write-once wire-defining command submitted by this party. -/
  wireCmd : ℕ → Option (AuthGMWWireOp n) := fun _ => none
  /-- Write-once input bit submitted by this party when it owns an input wire. -/
  inputVal : ℕ → Option Bool := fun _ => none
  /-- Monotone opening authorization votes indexed by `(wire, recipient)`. -/
  openVote : ℕ × Fin n → Bool := fun _ => false
  /-- Whether this party has committed `false` at `mpGMWPairZero` in all pairwise banks. -/
  zeroCommitted : Bool := false
  /-- Whether this party has started executing wire `w`. -/
  started : ℕ → Bool := fun _ => false
  /-- Whether this party has committed its additive share of wire `w`. -/
  shareCommitted : ℕ → Bool := fun _ => false
  /-- Local additive share for each wire with `shareCommitted w = true`. -/
  share : ℕ → Bool := fun _ => false
  /-- Local AND product `s_{w₁, i} && s_{w₂, i}` stored during AND gate `w`. -/
  locAnd : ℕ → Bool := fun _ => false
  /-- Combined cross-term share `u_{AB} ^^ u_{BA}` with each peer `j ≠ i` on AND gate `w`. -/
  crossShare : ℕ × Fin n → Bool := fun _ => false
  /-- Whether this party has committed its sync mask for `sk`. -/
  syncMaskCommitted : AuthGMWSyncKey n → Bool := fun _ => false
  /-- Random sync mask bit sampled for `sk`. -/
  syncMaskBit : AuthGMWSyncKey n → Bool := fun _ => false
  /-- Whether this party (as verifier) has verified sync round `sk`. -/
  syncVerified : AuthGMWSyncKey n → Bool := fun _ => false
  /-- Whether sacrifice round `(w, t)` has sampled and committed `a_{t, i}`. -/
  sacStarted : ℕ × ℕ → Bool := fun _ => false
  /-- Random sacrifice mask share `a_{t, i}` for `(w, t)`. -/
  sacMask : ℕ × ℕ → Bool := fun _ => false
  /-- Whether sacrifice round `(w, t)` has committed `c_{t, i}` in `fMultiHCom n`. -/
  sacProdCommitted : ℕ × ℕ → Bool := fun _ => false
  /-- Sacrifice product share `c_{t, i}` of `a_t · y` for `(w, t)`. -/
  sacProd : ℕ × ℕ → Bool := fun _ => false
  /-- Whether sacrifice round `(w, t)` has committed coin share `e_{t, i}` in `fMultiHCom n`. -/
  sacCoinCommitted : ℕ × ℕ → Bool := fun _ => false
  /-- Random sacrifice coin share `e_{t, i}` for `(w, t)`. -/
  sacCoinBit : ℕ × ℕ → Bool := fun _ => false
  /-- Whether sacrifice round `(w, t)` has opened coin share `e_{t, i}`. -/
  sacCoinOpened : ℕ × ℕ → Bool := fun _ => false
  /-- Whether sacrifice round `(w, t)` has reconstructed `e_t` and opened `d_{t, i}`. -/
  sacDOpened : ℕ × ℕ → Bool := fun _ => false
  /-- Reconstructed public sacrifice coin `e_t` for `(w, t)`. -/
  sacCoinVal : ℕ × ℕ → Bool := fun _ => false
  /-- Whether sacrifice round `(w, t)` has reconstructed `d_t` and opened `v_{t, i}`. -/
  sacVOpened : ℕ × ℕ → Bool := fun _ => false
  /-- Reconstructed public masked wire `d_t` for `(w, t)`. -/
  sacDVal : ℕ × ℕ → Bool := fun _ => false
  /-- Whether sacrifice round `(w, t)` verified `⊕_j v_{t, j} = false`. -/
  sacVerified : ℕ × ℕ → Bool := fun _ => false
  /-- Whether wire `w` has passed the synchronous readiness barrier. -/
  ready : ℕ → Bool := fun _ => false
  /-- Whether this party has requested the `0 × 0` opening pad(s) for `(w, r)`. -/
  openStarted : ℕ × Fin n → Bool := fun _ => false
  /-- Whether this party (as sender `≠ r`) has opened the padded share for `(w, r)`. -/
  openSent : ℕ × Fin n → Bool := fun _ => false
  /-- Reconstructed logical bit for each wire already opened to this party. -/
  opened : ℕ → Option Bool := fun _ => none
  /-- Sticky abort flag (already-ready wires and already-opened bits persist). -/
  aborted : Bool := false

/-- Public point-to-point sync challenge/response transcript of `authGMWHybrid n cap`. -/
@[ext]
structure AuthGMWPubState (n : ℕ) : Type where
  /-- Write-once challenge bit for sync round `sk`. -/
  syncChallenge : AuthGMWSyncKey n → Option Bool := fun _ => none
  /-- Write-once masked opening response for sync round `sk`. -/
  syncResponse : AuthGMWSyncKey n → Option Bool := fun _ => none

/-- Combined outer state of `authGMWHybrid n cap`. -/
@[ext]
structure AuthGMWHybridState (n : ℕ) : Type where
  /-- Per-party local states. -/
  party : Fin n → AuthGMWPartyState n := fun _ => {}
  /-- Public sync challenge/response messages. -/
  pub : AuthGMWPubState n := {}

/-- Update party `i`'s local state in `AuthGMWHybridState`. -/
@[expose] def AuthGMWHybridState.updParty {n : ℕ} (st : AuthGMWHybridState n) (i : Fin n)
    (p : AuthGMWPartyState n) : AuthGMWHybridState n :=
  { st with party := Function.update st.party i p }

/-- Pure local party-port transition of `authGMWHybrid n cap` for honest party `i`. -/
@[expose] def AuthGMWPartyState.onInput {n : ℕ} (c : ℕ) (i : Fin n) (x : AuthGMWInput n)
    (p : AuthGMWPartyState n) : Option AuthGMWOutput × AuthGMWPartyState n :=
  match x with
  | .commitInput w owner b =>
    if w < c ∧ (p.wireCmd w).isNone then
      (none, { p with
        wireCmd := Function.update p.wireCmd w (some (.input owner))
        inputVal := if i = owner then Function.update p.inputVal w (some b) else p.inputVal })
    else (none, p)
  | .gate w g =>
    if w < c ∧ g.inBounds c ∧ (p.wireCmd w).isNone then
      (none, { p with wireCmd := Function.update p.wireCmd w (some (.gate g)) })
    else (none, p)
  | .openTo w r =>
    if w < c then (none, { p with openVote := Function.update p.openVote (w, r) true })
    else (none, p)
  | .queryWire w =>
    if w < c ∧ p.ready w then (some .wireReady, p)
    else if p.aborted then (some .aborted, p)
    else (none, p)
  | .queryOpen w =>
    if w < c ∧ (p.opened w).isSome then ((p.opened w).map .opened, p)
    else if p.aborted then (some .aborted, p)
    else (none, p)

/-- Outer network scheduling queries of `authGMWHybrid n cap`. -/
inductive AuthGMWNetQ (n : ℕ) : Type
  | initZero (i : Fin n)
  | startWire (i : Fin n) (w : ℕ) (op : AuthGMWWireOp n)
  | finishInputShare (i : Fin n) (w : ℕ)
  | finishAndShare (i : Fin n) (w : ℕ)
  | sacStart (i : Fin n) (w t : ℕ)
  | sacFinishProd (i : Fin n) (w t : ℕ)
  | sacCommitCoin (i : Fin n) (w t : ℕ)
  | sacOpenCoin (i : Fin n) (w t : ℕ)
  | sacOpenD (i : Fin n) (w t : ℕ)
  | sacOpenV (i : Fin n) (w t : ℕ)
  | sacVerify (i : Fin n) (w t : ℕ)
  | syncCommitMask (sk : AuthGMWSyncKey n)
  | syncChallenge (sk : AuthGMWSyncKey n) (corruptBit : Bool)
  | syncRespond (sk : AuthGMWSyncKey n) (corruptBit : Bool)
  | syncVerify (sk : AuthGMWSyncKey n)
  | finalizeWire (w : ℕ) (op : AuthGMWWireOp n)
  | startOpen (i : Fin n) (w : ℕ) (recipient : Fin n)
  | sendOpen (sender : Fin n) (w : ℕ) (recipient : Fin n)
  | finalizeOpen (w : ℕ) (recipient : Fin n)
  | abort
  deriving DecidableEq, Repr

/-- Outer network replies of `authGMWHybrid n cap`: acknowledgement or public sync bit. -/
inductive AuthGMWNetR : Type | ack | pubBit (b : Option Bool) deriving DecidableEq, Repr

/-- Subroutine party-port oracle spec of `authGMWHybrid n cap`. -/
abbrev AuthGMWSubSpec (n : ℕ) :=
  hetMultiPartySpec (pairCount n + 1) n (AuthGMWSubIn n) (AuthGMWSubOut n)
/-- Composed network-query type of `authGMWProtocol n cap`. -/
abbrev AuthGMWCompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 1) (AuthGMWNetQ n)
    fun j => RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j)
/-- Composed network-reply type of `authGMWProtocol n cap`. -/
abbrev AuthGMWCompNetR (n : ℕ) : Type :=
  AuthGMWNetR ⊕ ((j : Fin (pairCount n + 1)) × RoutedNetR (AuthGMWSubOut n j) (AuthGMWSubBackR n j))
/-- Routed adversary-query type of `authGMWProtocol n cap` under `dummyAdversary`. -/
abbrev AuthGMWRealQ (n : ℕ) : Type := RoutedNetQ n (AuthGMWInput n) (AuthGMWCompNetQ n)
/-- Routed adversary-reply type of `authGMWProtocol n cap` under `dummyAdversary`. -/
abbrev AuthGMWRealR (n : ℕ) : Type := RoutedNetR AuthGMWOutput (AuthGMWCompNetR n)

/-! ### Hybrid protocol `authGMWHybrid` and composed protocol `authGMWProtocol` -/

/-- Query session `0` (`fMultiHCom n`) from honest party `i`. -/
@[expose] def authGMWQueryMH {n : ℕ} (i : Fin n) (x : MultiHComInput n) :
    ProbOracleComp (AuthGMWSubSpec n) (Option (MultiHComOutput n)) :=
  ProbOracleComp.query (spec := AuthGMWSubSpec n) ⟨0, i, x⟩

/-- Query pairwise `fHComMul({i, j})` from honest party `i`. -/
@[expose] def authGMWQueryPair {n : ℕ} (i j : Fin n) (hne : i ≠ j) (x : HComMulInput) :
    ProbOracleComp (AuthGMWSubSpec n) (Option HComMulOutput) :=
  ProbOracleComp.query (spec := AuthGMWSubSpec n) ⟨(findPair i j hne).succ, i, x⟩

/-- Run a subroutine action for every peer `j ≠ i` in canonical `List.finRange n` order. -/
@[expose] def authGMWForPeers {n : ℕ} (i : Fin n)
    (f : (j : Fin n) → i ≠ j → ProbOracleComp (AuthGMWSubSpec n) Unit) :
    ProbOracleComp (AuthGMWSubSpec n) Unit :=
  (List.finRange n).foldlM (fun _ j => if h : i ≠ j then f j h else pure ()) ()

/-- Send `x` to every pairwise `fHComMul({i, j})` session (`j ≠ i`). -/
@[expose] def authGMWQueryPairAllPeers {n : ℕ} (i : Fin n) (x : HComMulInput) :
    ProbOracleComp (AuthGMWSubSpec n) Unit :=
  authGMWForPeers i fun j h => do let _ ← authGMWQueryPair i j h x; pure ()

/-- Extract the share bit from an `HComMulOutput.mulShare` reply. -/
@[expose] def authGMWExtractMulShare : Option HComMulOutput → Option Bool
  | some (.mulShare _ b) => some b | _ => none

/-- Extract the opened bit from a pairwise `fHComMul` `openedLin` reply matching `ids`. -/
@[expose] def authGMWExtractPairOpened (ids : List ℕ) : Option HComMulOutput → Option Bool
  | some (.openedLin ids' b) => if ids' = ids then some b else none | _ => none

/-- Extract the opened bit from an `fMultiHCom` `openedLin` reply matching `(sender, ids)`. -/
@[expose] def authGMWExtractMultiOpened {n : ℕ} (sender : Fin n) (ids : List ℕ) :
    Option (MultiHComOutput n) → Option Bool
  | some (.openedLin s ids' b) => if s = sender && ids' = ids then some b else none | _ => none

/-- Collect and XOR all peers' `fMultiHCom` openings of `ids` as observed by party `i`. -/
@[expose] def authGMWCollectPeerMultiOpen {n : ℕ} (i : Fin n) (ids : List ℕ) :
    ProbOracleComp (AuthGMWSubSpec n) (Option Bool) :=
  (List.finRange n).foldlM (fun (acc : Option Bool) j =>
    if i ≠ j then do
      let ro ← authGMWQueryMH i (.queryOpen j ids)
      pure (match acc, authGMWExtractMultiOpened j ids ro with
        | some a, some b => some (a ^^ b)
        | _, _ => none)
    else pure acc) (some false)

/-- Whether party `p` has committed the local slot for `(w, k)`. -/
@[expose] def authGMWSyncSlotReady {n : ℕ} (p : AuthGMWPartyState n) (w : ℕ) :
    AuthGMWSyncKind → Bool
  | .share => p.shareCommitted w
  | .locAnd => match p.wireCmd w with | some (.gate (.and _ _)) => p.started w | _ => false
  | .cross => match p.wireCmd w with | some (.gate (.and _ _)) => p.shareCommitted w | _ => false
  | .sacMask t =>
    match p.wireCmd w with | some (.gate (.and _ _)) => p.sacStarted (w, t) | _ => false

/-- Local bit held by party `p` for sync kind `k` on wire `w` toward verifier `v`. -/
@[expose] def authGMWSyncLocalBit {n : ℕ} (p : AuthGMWPartyState n) (w : ℕ) (v : Fin n) :
    AuthGMWSyncKind → Bool
  | .share => p.share w
  | .locAnd => p.locAnd w
  | .cross => p.crossShare (w, v)
  | .sacMask t => p.sacMask (w, t)

/-- Whether verifier `p` has verified all `κ + 1` sync rounds of `(sender, verifier, k, w)`. -/
@[expose] def authGMWAllSyncVerified {n : ℕ} (κ : ℕ) (p : AuthGMWPartyState n)
    (sender verifier : Fin n) (k : AuthGMWSyncKind) (w : ℕ) : Bool :=
  (List.range (κ + 1)).all fun t => p.syncVerified ⟨sender, verifier, k, w, t⟩

/-- Whether party `p` has verified all `κ + 1` sacrifice rounds on AND wire `w`. -/
@[expose] def authGMWAllSacVerified {n : ℕ} (κ : ℕ) (p : AuthGMWPartyState n) (w : ℕ) : Bool :=
  (List.range (κ + 1)).all fun t => p.sacVerified (w, t)

/-- Whether every honest party has executed `startOpen` for `(w, r)`. -/
@[expose] def authGMWAllOpenStarted {n : ℕ} (C : Finset (Fin n)) (st : AuthGMWHybridState n)
    (w : ℕ) (r : Fin n) : Bool :=
  (List.finRange n).all fun k => decide (k ∈ C) || (st.party k).openStarted (w, r)

/-- Record a public sync challenge bit in `AuthGMWHybridState`. -/
@[expose] def authGMWUpdSyncCh {n : ℕ} (st : AuthGMWHybridState n) (sk : AuthGMWSyncKey n)
    (b : Bool) : AuthGMWHybridState n :=
  let sc := Function.update st.pub.syncChallenge sk (some b)
  { st with pub := { st.pub with syncChallenge := sc } }

/-- Record a public sync response bit in `AuthGMWHybridState`. -/
@[expose] def authGMWUpdSyncResp {n : ℕ} (st : AuthGMWHybridState n) (sk : AuthGMWSyncKey n)
    (b : Bool) : AuthGMWHybridState n :=
  let sr := Function.update st.pub.syncResponse sk (some b)
  { st with pub := { st.pub with syncResponse := sr } }

/-- Record party `i`'s committed wire share in `AuthGMWHybridState`. -/
@[expose] def authGMWUpdShare {n : ℕ} (st : AuthGMWHybridState n) (i : Fin n) (w : ℕ)
    (sh : Bool) : AuthGMWHybridState n :=
  let p := st.party i
  st.updParty i { p with
    shareCommitted := Function.update p.shareCommitted w true
    share := Function.update p.share w sh }

/-- `startWire` branch of `authGMWNetHandle`. -/
@[expose] def authGMWHandleStartWire {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ) (op : AuthGMWWireOp n)
    (st : AuthGMWHybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n) :=
  let p := st.party i
  if decide (w < c) && !p.aborted && !p.started w && op.deps.all p.ready &&
      decide (p.wireCmd w = some op) then
    match op with
    | .input owner =>
      if p.zeroCommitted then
        if hio : i = owner then do
          authGMWQueryPairAllPeers i (.reqMul (mpGMWMulId κ w .input) (mpGMWSpecIn κ w))
          pure (.ack, st.updParty i { p with started := Function.update p.started w true })
        else do
          let _ ← authGMWQueryPair i owner hio (.reqMul (mpGMWMulId κ w .input) (mpGMWSpecIn κ w))
          pure (.ack, st.updParty i { p with started := Function.update p.started w true })
      else pure (.ack, st)
    | .gate (.and w₁ w₂) => do
      let loc := p.share w₁ && p.share w₂
      let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w .locAnd) loc)
      authGMWForPeers i fun j h => do
        let _ ← authGMWQueryPair i j h (.commit (mpGMWPairSlot κ w .locAnd) loc)
        let _ ← authGMWQueryPair i j h
          (.proveAnd (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
            (mpGMWPairSlot κ w .locAnd))
        let _ ← authGMWQueryPair i j h (.reqMul (mpGMWMulId κ w .ab) (mpGMWSpecAB κ w w₁ w₂))
        let _ ← authGMWQueryPair i j h (.reqMul (mpGMWMulId κ w .ba) (mpGMWSpecBA κ w w₁ w₂))
        pure ()
      pure (.ack, st.updParty i { p with
        started := Function.update p.started w true
        locAnd := Function.update p.locAnd w loc })
    | .gate g => do
      let sh := mpGMWLocalShare i p.share g
      let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w .share) sh)
      authGMWQueryPairAllPeers i (.commit (mpGMWPairSlot κ w .share) sh)
      let p' := { p with
        started := Function.update p.started w true
        shareCommitted := Function.update p.shareCommitted w true
        share := Function.update p.share w sh }
      match mpGMWGateOpen κ i w (.gate g) with
      | some (ids, _) => do
        let _ ← authGMWQueryMH i (.openLin ids)
        pure (.ack, st.updParty i p')
      | none => pure (.ack, st.updParty i p')
  else pure (.ack, st)

/-- `finishInputShare` branch of `authGMWNetHandle`. -/
@[expose] def authGMWHandleFinishInput {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (st : AuthGMWHybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n) :=
  let p := st.party i
  if decide (w < c) && !p.aborted && p.started w && !p.shareCommitted w then
    match p.wireCmd w with
    | some (.input owner) =>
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
          let sh := (p.inputVal w).getD false ^^ maskXor
          let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w .share) sh)
          authGMWQueryPairAllPeers i (.commit (mpGMWPairSlot κ w .share) sh)
          pure (.ack, authGMWUpdShare st i w sh)
        | none => pure (.ack, st)
      else do
        let rm ← authGMWQueryPair i owner hio (.queryMul (mpGMWMulId κ w .input))
        match authGMWExtractMulShare rm with
        | some r => do
          let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w .share) r)
          authGMWQueryPairAllPeers i (.commit (mpGMWPairSlot κ w .share) r)
          let _ ← authGMWQueryPair i owner hio (.openLin (mpGMWPairLinIn κ w))
          pure (.ack, authGMWUpdShare st i w r)
        | none => pure (.ack, st)
    | _ => pure (.ack, st)
  else pure (.ack, st)

/-- `finishAndShare` branch of `authGMWNetHandle`. -/
@[expose] def authGMWHandleFinishAnd {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (st : AuthGMWHybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n) :=
  let p := st.party i
  if decide (w < c) && !p.aborted && p.started w && !p.shareCommitted w then
    match p.wireCmd w with
    | some (.gate (.and _ _)) => do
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
        let sh := p.locAnd w ^^ xorPeers i cross
        let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w .share) sh)
        authGMWQueryPairAllPeers i (.commit (mpGMWPairSlot κ w .share) sh)
        let _ ← authGMWQueryMH i (.openLin (mpGMWLinAnd κ w i))
        let crossTbl := fun k : ℕ × Fin n => if k.1 = w then cross k.2 else p.crossShare k
        pure (.ack, st.updParty i { p with
          shareCommitted := Function.update p.shareCommitted w true
          share := Function.update p.share w sh
          crossShare := crossTbl })
      else pure (.ack, st)
    | _ => pure (.ack, st)
  else pure (.ack, st)

/-- `sacStart` and `sacFinishProd` branches of `authGMWNetHandle`. -/
@[expose] def authGMWHandleSacStartProd {n : ℕ} (κ c : ℕ) (q : AuthGMWNetQ n)
    (st : AuthGMWHybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n) :=
  match q with
  | .sacStart i w t =>
    let p := st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.started w &&
        !p.sacStarted (w, t) then
      match p.wireCmd w with
      | some (.gate (.and _ w₂)) => do
        let a ← ProbOracleComp.sample unifBool
        let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w (.sacMask t)) a)
        authGMWForPeers i fun j h => do
          let _ ← authGMWQueryPair i j h (.commit (mpGMWPairSlot κ w (.sacMask t)) a)
          let _ ← authGMWQueryPair i j h
            (.reqMul (mpGMWMulId κ w (.sacAY t)) (mpGMWSpecSacAY κ w w₂ t))
          let _ ← authGMWQueryPair i j h
            (.reqMul (mpGMWMulId κ w (.sacYA t)) (mpGMWSpecSacYA κ w w₂ t))
          pure ()
        pure (.ack, st.updParty i { p with
          sacStarted := Function.update p.sacStarted (w, t) true
          sacMask := Function.update p.sacMask (w, t) a })
      | _ => pure (.ack, st)
    else pure (.ack, st)
  | .sacFinishProd i w t =>
    let p := st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.sacStarted (w, t) &&
        !p.sacProdCommitted (w, t) then
      match p.wireCmd w with
      | some (.gate (.and _ w₂)) => do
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
          let cProd := (p.sacMask (w, t) && p.share w₂) ^^ crossXor
          let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w (.sacProd t)) cProd)
          pure (.ack, st.updParty i { p with
            sacProdCommitted := Function.update p.sacProdCommitted (w, t) true
            sacProd := Function.update p.sacProd (w, t) cProd })
        | none => pure (.ack, st)
      | _ => pure (.ack, st)
    else pure (.ack, st)
  | _ => pure (.ack, st)

/-- `sacCommitCoin` and `sacOpenCoin` branches of `authGMWNetHandle`. -/
@[expose] def authGMWHandleSacCoin {n : ℕ} (κ c : ℕ) (q : AuthGMWNetQ n)
    (st : AuthGMWHybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n) :=
  match q with
  | .sacCommitCoin i w t =>
    let p := st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.shareCommitted w &&
        p.sacProdCommitted (w, t) && !p.sacCoinCommitted (w, t) then
      match p.wireCmd w with
      | some (.gate (.and _ _)) => do
        let ok ← (List.finRange n).foldlM (fun ok j =>
          if i ≠ j then do
            let r1 ← authGMWQueryMH i (.queryCommit j (mpGMWMultiSlot n κ w .share))
            let r2 ← authGMWQueryMH i (.queryCommit j (mpGMWMultiSlot n κ w (.sacMask t)))
            let r3 ← authGMWQueryMH i (.queryCommit j (mpGMWMultiSlot n κ w (.sacProd t)))
            pure (ok && authGMWAllSyncVerified κ p j i (.sacMask t) w &&
              decide (r1 = some (.committed j (mpGMWMultiSlot n κ w .share))) &&
              decide (r2 = some (.committed j (mpGMWMultiSlot n κ w (.sacMask t)))) &&
              decide (r3 = some (.committed j (mpGMWMultiSlot n κ w (.sacProd t)))))
          else pure ok) true
        if ok then do
          let eBit ← ProbOracleComp.sample unifBool
          let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot n κ w (.sacCoin t)) eBit)
          pure (.ack, st.updParty i { p with
            sacCoinCommitted := Function.update p.sacCoinCommitted (w, t) true
            sacCoinBit := Function.update p.sacCoinBit (w, t) eBit })
        else pure (.ack, st)
      | _ => pure (.ack, st)
    else pure (.ack, st)
  | .sacOpenCoin i w t =>
    let p := st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.sacCoinCommitted (w, t) &&
        !p.sacCoinOpened (w, t) then do
      let ok ← (List.finRange n).foldlM (fun ok j =>
        if i ≠ j then do
          let rc ← authGMWQueryMH i (.queryCommit j (mpGMWMultiSlot n κ w (.sacCoin t)))
          pure (ok && decide (rc = some (.committed j (mpGMWMultiSlot n κ w (.sacCoin t)))))
        else pure ok) true
      if ok then do
        let _ ← authGMWQueryMH i (.openLin (mpGMWSacCoinIds n κ w t))
        pure (.ack, st.updParty i { p with
          sacCoinOpened := Function.update p.sacCoinOpened (w, t) true })
      else pure (.ack, st)
    else pure (.ack, st)
  | _ => pure (.ack, st)

/-- `sacOpenD`, `sacOpenV`, and `sacVerify` branches of `authGMWNetHandle`. -/
@[expose] def authGMWHandleSacOpenVerify {n : ℕ} (κ c : ℕ) (q : AuthGMWNetQ n)
    (st : AuthGMWHybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n) :=
  match q with
  | .sacOpenD i w t =>
    let p := st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.sacCoinOpened (w, t) &&
        !p.sacDOpened (w, t) then
      match p.wireCmd w with
      | some (.gate (.and w₁ _)) => do
        match ← authGMWCollectPeerMultiOpen i (mpGMWSacCoinIds n κ w t) with
        | some peerE => do
          let e := p.sacCoinBit (w, t) ^^ peerE
          let _ ← authGMWQueryMH i (.openLin (mpGMWSacDIds n κ w w₁ t e))
          pure (.ack, st.updParty i { p with
            sacDOpened := Function.update p.sacDOpened (w, t) true
            sacCoinVal := Function.update p.sacCoinVal (w, t) e })
        | none => pure (.ack, st)
      | _ => pure (.ack, st)
    else pure (.ack, st)
  | .sacOpenV i w t =>
    let p := st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.sacDOpened (w, t) &&
        !p.sacVOpened (w, t) then
      match p.wireCmd w with
      | some (.gate (.and w₁ w₂)) => do
        let e := p.sacCoinVal (w, t)
        match ← authGMWCollectPeerMultiOpen i (mpGMWSacDIds n κ w w₁ t e) with
        | some peerD => do
          let d := p.sacMask (w, t) ^^ (e && p.share w₁) ^^ peerD
          let _ ← authGMWQueryMH i (.openLin (mpGMWSacVIds n κ w w₂ t e d))
          pure (.ack, st.updParty i { p with
            sacVOpened := Function.update p.sacVOpened (w, t) true
            sacDVal := Function.update p.sacDVal (w, t) d })
        | none => pure (.ack, st)
      | _ => pure (.ack, st)
    else pure (.ack, st)
  | .sacVerify i w t =>
    let p := st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.sacVOpened (w, t) &&
        !p.sacVerified (w, t) then
      match p.wireCmd w with
      | some (.gate (.and _ w₂)) => do
        let e := p.sacCoinVal (w, t)
        let d := p.sacDVal (w, t)
        match ← authGMWCollectPeerMultiOpen i (mpGMWSacVIds n κ w w₂ t e d) with
        | some peerV =>
          let vSelf := p.sacProd (w, t) ^^ (e && p.share w) ^^ (d && p.share w₂)
          if !(vSelf ^^ peerV) then
            pure (.ack, st.updParty i { p with
              sacVerified := Function.update p.sacVerified (w, t) true })
          else pure (.ack, st)
        | none => pure (.ack, st)
      | _ => pure (.ack, st)
    else pure (.ack, st)
  | _ => pure (.ack, st)

/-- Per-peer readiness check invoked by `authGMWPartyCanFinalize`. -/
@[expose] def authGMWCheckPeerWire {n : ℕ} (κ : ℕ) (i j : Fin n) (hne : i ≠ j)
    (p : AuthGMWPartyState n) (w : ℕ) (op : AuthGMWWireOp n) :
    ProbOracleComp (AuthGMWSubSpec n) Bool :=
  if !authGMWAllSyncVerified κ p j i .share w then pure false
  else
    match op with
    | .input owner => do
      let rc ← authGMWQueryMH i (.queryCommit j (mpGMWMultiSlot n κ w .share))
      let okCom := decide (rc = some (.committed j (mpGMWMultiSlot n κ w .share)))
      if i = owner then do
        let ro ← authGMWQueryPair i j hne (.queryOpen (mpGMWPairLinIn κ w))
        pure (okCom && decide (ro = some (.openedLin (mpGMWPairLinIn κ w) false)))
      else pure okCom
    | .gate (.and w₁ w₂) =>
      if authGMWAllSyncVerified κ p j i .locAnd w &&
          authGMWAllSyncVerified κ p j i .cross w then do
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
    | .gate _ =>
      match mpGMWGateOpen κ j w op with
      | some (ids, exp) => do
        let ro ← authGMWQueryMH i (.queryOpen j ids)
        pure (decide (ro = some (.openedLin j ids exp)))
      | none => pure false

/-- Per-party readiness check invoked by `finalizeWire`. -/
@[expose] def authGMWPartyCanFinalize {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (p : AuthGMWPartyState n) (w : ℕ) (op : AuthGMWWireOp n) :
    ProbOracleComp (AuthGMWSubSpec n) Bool :=
  let sacOk := match op with | .gate (.and _ _) => authGMWAllSacVerified κ p w | _ => true
  if i ∈ C then pure true
  else if decide (w < c) && !p.aborted && !p.ready w && p.shareCommitted w && sacOk &&
      decide (p.wireCmd w = some op) then
    (List.finRange n).foldlM (fun ok j =>
      if h : i ≠ j then do let okj ← authGMWCheckPeerWire κ i j h p w op; pure (ok && okj)
      else pure ok) true
  else pure false

/-- Cross-functionality sync branches of `authGMWNetHandle`. -/
@[expose] def authGMWHandleSync {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (st : AuthGMWHybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n) :=
  match q with
  | .syncCommitMask sk =>
    if hne : sk.sender ≠ sk.verifier then
      let p := st.party sk.sender
      if sk.sender ∉ C && sk.valid κ c && authGMWSyncSlotReady p sk.wire sk.kind &&
          !p.syncMaskCommitted sk then do
        let r ← ProbOracleComp.sample unifBool
        let _ ← authGMWQueryMH sk.sender
          (.commit (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)) r)
        let _ ← authGMWQueryPair sk.sender sk.verifier hne
          (.commit (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) r)
        pure (.ack, st.updParty sk.sender { p with
          syncMaskCommitted := Function.update p.syncMaskCommitted sk true
          syncMaskBit := Function.update p.syncMaskBit sk r })
      else pure (.ack, st)
    else pure (.ack, st)
  | .syncChallenge sk cCorrupt =>
    if hne : sk.verifier ≠ sk.sender then
      if sk.valid κ c && (st.pub.syncChallenge sk).isNone then
        if sk.verifier ∈ C then pure (.pubBit (some cCorrupt), authGMWUpdSyncCh st sk cCorrupt)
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
            pure (.pubBit (some ch), authGMWUpdSyncCh st sk ch)
          else pure (.pubBit none, st)
      else pure (.pubBit (st.pub.syncChallenge sk), st)
    else pure (.pubBit none, st)
  | .syncRespond sk zCorrupt =>
    if hne : sk.sender ≠ sk.verifier then
      if sk.valid κ c && (st.pub.syncResponse sk).isNone then
        match st.pub.syncChallenge sk with
        | some ch =>
          if sk.sender ∈ C then pure (.pubBit (some zCorrupt), authGMWUpdSyncResp st sk zCorrupt)
          else
            let p := st.party sk.sender
            if authGMWSyncSlotReady p sk.wire sk.kind && p.syncMaskCommitted sk then do
              let _ ← authGMWQueryMH sk.sender
                (.openLin (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch))
              let _ ← authGMWQueryPair sk.sender sk.verifier hne
                (.openLin (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch))
              let z := p.syncMaskBit sk ^^ (ch && authGMWSyncLocalBit p sk.wire sk.verifier sk.kind)
              pure (.pubBit (some z), authGMWUpdSyncResp st sk z)
            else pure (.pubBit none, st)
        | none => pure (.pubBit none, st)
      else pure (.pubBit (st.pub.syncResponse sk), st)
    else pure (.pubBit none, st)
  | .syncVerify sk =>
    if hne : sk.verifier ≠ sk.sender then
      let p := st.party sk.verifier
      if sk.verifier ∉ C && sk.valid κ c && !p.syncVerified sk then
        match st.pub.syncChallenge sk, st.pub.syncResponse sk with
        | some ch, some z => do
          let mIds := mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch
          let pIds := mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch
          let rm ← authGMWQueryMH sk.verifier (.queryOpen sk.sender mIds)
          let rp ← authGMWQueryPair sk.verifier sk.sender hne (.queryOpen pIds)
          if decide (rm = some (.openedLin sk.sender mIds z)) &&
              decide (rp = some (.openedLin pIds z)) then
            pure (.ack, st.updParty sk.verifier
              { p with syncVerified := Function.update p.syncVerified sk true })
          else pure (.ack, st)
        | _, _ => pure (.ack, st)
      else pure (.ack, st)
    else pure (.ack, st)
  | _ => pure (.ack, st)

/-- Outer network activation handler of `authGMWHybrid n cap` at `(κ, c)` and corruption set `C`. -/
@[expose] def authGMWNetHandle {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (st : AuthGMWHybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n) :=
  match q with
  | .initZero i =>
    if i ∈ C then pure (.ack, st)
    else
      let p := st.party i
      if !p.zeroCommitted then do
        authGMWQueryPairAllPeers i (.commit mpGMWPairZero false)
        pure (.ack, st.updParty i { p with zeroCommitted := true })
      else pure (.ack, st)
  | .startWire i w op =>
    if i ∈ C then pure (.ack, st) else authGMWHandleStartWire κ c i w op st
  | .finishInputShare i w =>
    if i ∈ C then pure (.ack, st) else authGMWHandleFinishInput κ c i w st
  | .finishAndShare i w =>
    if i ∈ C then pure (.ack, st) else authGMWHandleFinishAnd κ c i w st
  | .sacStart i _ _ | .sacFinishProd i _ _ =>
    if i ∈ C then pure (.ack, st) else authGMWHandleSacStartProd κ c q st
  | .sacCommitCoin i _ _ | .sacOpenCoin i _ _ =>
    if i ∈ C then pure (.ack, st) else authGMWHandleSacCoin κ c q st
  | .sacOpenD i _ _ | .sacOpenV i _ _ | .sacVerify i _ _ =>
    if i ∈ C then pure (.ack, st) else authGMWHandleSacOpenVerify κ c q st
  | .syncCommitMask _ | .syncChallenge _ _ | .syncRespond _ _ | .syncVerify _ =>
    authGMWHandleSync κ c C q st
  | .finalizeWire w op => do
    let ok ← (List.finRange n).foldlM (fun ok i => do
      let oki ← authGMWPartyCanFinalize κ c C i (st.party i) w op
      pure (ok && oki)) true
    pure (.ack, if ok then
      { st with party := fun i =>
        if i ∈ C then st.party i
        else { st.party i with ready := Function.update (st.party i).ready w true } } else st)
  | .startOpen i w r =>
    if i ∈ C then pure (.ack, st)
    else
      let p := st.party i
      let st' := st.updParty i { p with openStarted := Function.update p.openStarted (w, r) true }
      if decide (w < c) && !p.aborted && p.ready w && p.zeroCommitted &&
          p.openVote (w, r) && !p.openStarted (w, r) then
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
  | .sendOpen sender w r =>
    if hne : sender ≠ r then
      if sender ∈ C then pure (.ack, st)
      else
        let p := st.party sender
        if decide (w < c) && !p.aborted && p.openStarted (w, r) && !p.openSent (w, r) &&
            authGMWAllOpenStarted C st w r then do
          let rRole := pairRoleOf r sender
          let rm ← authGMWQueryPair sender r hne (.queryMul (mpGMWMulId κ w (.pad rRole)))
          match authGMWExtractMulShare rm with
          | some _ => do
            let _ ← authGMWQueryPair sender r hne (.openLin (mpGMWPairLinOpen κ w rRole))
            pure (.ack, st.updParty sender { p with
              openSent := Function.update p.openSent (w, r) true })
          | none => pure (.ack, st)
        else pure (.ack, st)
    else pure (.ack, st)
  | .finalizeOpen w r =>
    if r ∈ C then pure (.ack, st)
    else
      let p := st.party r
      if decide (w < c) && !p.aborted && p.openStarted (w, r) && (p.opened w).isNone then do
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
          pure (.ack, st.updParty r { p with
            opened := Function.update p.opened w (some (p.share w ^^ peerXor)) })
        | none => pure (.ack, st)
      else pure (.ack, st)
  | .abort =>
    pure (.ack, { st with party := fun i =>
      if i ∈ C then st.party i else { st.party i with aborted := true } })

/-- General `n`-party heterogeneous hybrid protocol targeting `fAuthGMW n cap` from `fMultiHCom n`
and `pairCount n` pairwise `fHComMul` sessions. -/
@[expose] def authGMWHybrid (n : ℕ) (cap : ℕ → ℕ) :
    HetMultiHybridProtocol (pairCount n + 1) n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWNetQ n) AuthGMWNetR (AuthGMWSubIn n) (AuthGMWSubOut n) := fun κ C => {
  State := AuthGMWHybridState n
  init := pure {}
  handle
    | .inl (i, x) => fun st =>
      if i ∈ C then pure (none, st)
      else
        let res := (st.party i).onInput (cap κ) i x
        pure (res.1, st.updParty i res.2)
    | .inr q => authGMWNetHandle κ (cap κ) C q }

/-- General `n`-party protocol composing `authGMWHybrid n cap` with `fMultiHCom n` and pairwise
embedded `fHComMul` sessions via `composeHetFamily`.

Model idealization note: `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.sendOpen`, and
`AuthGMWNetQ.abort` are synchronous public-control barriers rather than explicit message-passing
agreement rounds: `finalizeWire` and `abort` inspect all honest parties' local states and update
their `ready` or `aborted` flags atomically (matching `fAuthGMW`'s global `wires` and `aborted`
flags), and `sendOpen` checks `authGMWAllOpenStarted` so no honest sender releases a padded share
before every honest party has started opening `(w, r)` (matching `fAuthGMW`'s unanimous `openVote`
requirement and preventing split-vote share recombination across linearly related wires or
multiple corrupted recipients). -/
@[expose] def authGMWProtocol (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (AuthGMWInput n) AuthGMWOutput (AuthGMWCompNetQ n) (AuthGMWCompNetR n) :=
  composeHetFamily (authGMWHybrid n cap) (authGMWSubFamily n cap)

/-! ### Explicit call-budget bounds -/

/-- Per-activation call budget of `authGMWHybrid n cap` (constant in `κ`, quadratic in `n`). -/
@[expose] def authGMWHybridBudget (n : ℕ) : ℕ := 3 * n * n + 6 * n + 5

/-- Per-activation call budget of `authGMWProtocol n cap` (constant in `κ`, polynomial in `n`). -/
@[expose] def authGMWProtocolBudget (n : ℕ) : ℕ :=
  (authGMWHybridBudget n + 1) * (pairCount n + 2) + (pairCount n + 1)

private theorem qb_qMH {n : ℕ} (i : Fin n) (x : MultiHComInput n) :
    OracleComp.IsQueryBounded (authGMWQueryMH i x) 1 :=
  OracleComp.IsCostBounded.query (spec := probOracleSpec (AuthGMWSubSpec n)) (cost := fun _ => 1)
    (Sum.inr ⟨0, i, x⟩)

private theorem qb_qPair {n : ℕ} (i j : Fin n) (hne : i ≠ j) (x : HComMulInput) :
    OracleComp.IsQueryBounded (authGMWQueryPair i j hne x) 1 :=
  OracleComp.IsCostBounded.query (spec := probOracleSpec (AuthGMWSubSpec n)) (cost := fun _ => 1)
    (Sum.inr ⟨(findPair i j hne).succ, i, x⟩)

private theorem qb_foldlM_fin {n k : ℕ} {β : Type}
    (f : β → Fin n → ProbOracleComp (AuthGMWSubSpec n) β)
    (hf : ∀ b j, OracleComp.IsQueryBounded (f b j) k) (b0 : β) :
    OracleComp.IsQueryBounded ((List.finRange n).foldlM f b0) (n * k) := by
  simpa only [List.length_finRange] using OracleComp.IsCostBounded.foldlM hf b0 (List.finRange n)

private theorem qb_forPeers {n k : ℕ} (i : Fin n)
    (f : (j : Fin n) → i ≠ j → ProbOracleComp (AuthGMWSubSpec n) Unit)
    (hf : ∀ j (h : i ≠ j), OracleComp.IsQueryBounded (f j h) k) :
    OracleComp.IsQueryBounded (authGMWForPeers i f) (n * k) :=
  qb_foldlM_fin _ (fun _ j => by split_ifs with h <;> [exact hf j h; exact .pure _ k]) ()

private theorem qb_qPairAllPeers {n : ℕ} (i : Fin n) (x : HComMulInput) :
    OracleComp.IsQueryBounded (authGMWQueryPairAllPeers i x) n := by
  simpa only [authGMWQueryPairAllPeers, Nat.mul_one] using
    qb_forPeers i _ fun j h => (qb_qPair i j h x).bind_pure

private theorem qb_collectPeerMultiOpen {n : ℕ} (i : Fin n) (ids : List ℕ) :
    OracleComp.IsQueryBounded (authGMWCollectPeerMultiOpen i ids) n := by
  simpa only [authGMWCollectPeerMultiOpen, Nat.mul_one] using
    qb_foldlM_fin (k := 1) _ (fun _ j => by
      split_ifs <;> [exact (qb_qMH i _).bind_pure; exact .pure _ 1]) (some false)

private theorem qb_handleStartWire {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ) (op : AuthGMWWireOp n)
    (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (authGMWHandleStartWire κ c i w op st) (4 * n + 2) := by
  unfold authGMWHandleStartWire
  by_cases hg : (decide (w < c) && !(st.party i).aborted && !(st.party i).started w &&
      op.deps.all (st.party i).ready && decide ((st.party i).wireCmd w = some op)) = true
  · rw [ite_eq_left hg]
    cases op with
    | input owner =>
      dsimp only
      by_cases hz : (st.party i).zeroCommitted = true
      · rw [ite_eq_left hz]
        by_cases hio : i = owner
        · rw [dite_eq_left hio]
          exact (qb_qPairAllPeers i _).bind_pure.mono (by omega)
        · rw [dite_eq_right hio]
          exact (qb_qPair i owner hio _).bind_pure.mono (by omega)
      · rw [ite_eq_right hz]
        exact .pure _ (4 * n + 2)
    | gate g =>
      cases g with
      | and w₁ w₂ =>
        refine ((qb_qMH i _).bind (m := 4 * n) fun _ => ?_).mono (by omega)
        exact ((qb_forPeers (k := 4) i _ fun j h =>
          ((qb_qPair i j h _).bind (m := 3) fun _ => (qb_qPair i j h _).bind (m := 2) fun _ =>
            (qb_qPair i j h _).bind (m := 1) fun _ =>
              (qb_qPair i j h _).bind_pure).mono (by omega)).bind_pure).mono (by omega)
      | const _ | not _ | xor _ _ =>
        exact ((qb_qMH i _).bind fun _ =>
          (qb_qPairAllPeers i _).bind fun _ => (qb_qMH i _).bind_pure).mono (by omega)
  · rw [ite_eq_right hg]
    exact .pure _ (4 * n + 2)

private theorem qb_handleFinishInput {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (authGMWHandleFinishInput κ c i w st) (2 * n + 2) := by
  dsimp only [authGMWHandleFinishInput]
  split_ifs
  · rcases (st.party i).wireCmd w with _ | (_ | _)
    · exact .pure _ (2 * n + 2)
    · rename_i owner
      dsimp only
      split_ifs with hio
      · refine ((qb_foldlM_fin (k := 1) _ (fun _ j => by
            split_ifs with h <;> [exact (qb_qPair i j h _).bind_pure; exact .pure _ 1])
            (some false)).bind (m := n + 1) fun acc => ?_).mono (by omega)
        cases acc with
        | none => exact .pure _ (n + 1)
        | some _ =>
          exact ((qb_qMH i _).bind fun _ => (qb_qPairAllPeers i _).bind_pure).mono (by omega)
      · refine ((qb_qPair i owner hio _).bind (m := n + 2) fun rm => ?_).mono (by omega)
        cases authGMWExtractMulShare rm with
        | none => exact .pure _ (n + 2)
        | some _ =>
          exact ((qb_qMH i _).bind fun _ => (qb_qPairAllPeers i _).bind fun _ =>
            (qb_qPair i owner hio _).bind_pure).mono (by omega)
    · exact .pure _ (2 * n + 2)
  · exact .pure _ (2 * n + 2)

private theorem qb_handleFinishAnd {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (authGMWHandleFinishAnd κ c i w st) (6 * n + 2) := by
  dsimp only [authGMWHandleFinishAnd]
  split_ifs
  · rcases (st.party i).wireCmd w with _ | (_ | (_ | _ | _ | ⟨_, _⟩))
    all_goals try exact .pure _ (6 * n + 2)
    refine ((qb_foldlM_fin (k := 2) _ (fun _ j => by
        split_ifs with h
        · exact ((qb_qPair i j h _).bind (m := 1) fun _ =>
            (qb_qPair i j h _).bind_pure).mono (by omega)
        · exact .pure _ 2) (true, fun _ => false)).bind (m := 4 * n + 2) fun collected =>
        ?_).mono (by omega)
    split_ifs
    · refine ((qb_forPeers (k := 3) i _ fun j h =>
          ((qb_qMH i _).bind (m := 2) fun _ => (qb_qPair i j h _).bind (m := 1) fun _ =>
            (qb_qPair i j h _).bind_pure).mono (by omega)).bind (m := n + 2) fun _ => ?_).mono
          (by omega)
      exact ((qb_qMH i _).bind fun _ => (qb_qPairAllPeers i _).bind fun _ =>
        (qb_qMH i _).bind_pure).mono (by omega)
    · exact .pure _ (4 * n + 2)
  · exact .pure _ (6 * n + 2)

private theorem qb_handleSacStartProd {n : ℕ} (κ c : ℕ) (q : AuthGMWNetQ n)
    (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (authGMWHandleSacStartProd κ c q st) (3 * n + 2) := by
  cases q with
  | sacStart i w t =>
    dsimp only [authGMWHandleSacStartProd]
    split_ifs
    · rcases (st.party i).wireCmd w with _ | (_ | (_ | _ | _ | ⟨_, _⟩))
      all_goals try exact .pure _ (3 * n + 2)
      refine ((Machine.isQueryBounded_sample unifBool_isQueryBounded).bind (m := 3 * n + 1)
        fun _ => ((qb_qMH i _).bind (m := 3 * n) fun _ => ?_).mono (by omega)).mono (by omega)
      exact (qb_forPeers (k := 3) i _ fun j h =>
        ((qb_qPair i j h _).bind (m := 2) fun _ => (qb_qPair i j h _).bind (m := 1) fun _ =>
          (qb_qPair i j h _).bind_pure).mono (by omega)).bind_pure.mono (by omega)
    · exact .pure _ (3 * n + 2)
  | sacFinishProd i w t =>
    dsimp only [authGMWHandleSacStartProd]
    split_ifs
    · rcases (st.party i).wireCmd w with _ | (_ | (_ | _ | _ | ⟨_, _⟩))
      all_goals try exact .pure _ (3 * n + 2)
      refine ((qb_foldlM_fin (k := 2) _ (fun _ j => by
        split_ifs with h
        · exact ((qb_qPair i j h _).bind (m := 1) fun _ =>
            (qb_qPair i j h _).bind_pure).mono (by omega)
        · exact .pure _ 2) (some false)).bind (m := 1) fun acc => ?_).mono (by omega)
      cases acc with
      | none => exact .pure _ 1
      | some _ => exact (qb_qMH i _).bind_pure
    · exact .pure _ (3 * n + 2)
  | _ => exact .pure _ (3 * n + 2)

private theorem qb_handleSacCoin {n : ℕ} (κ c : ℕ) (q : AuthGMWNetQ n)
    (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (authGMWHandleSacCoin κ c q st) (3 * n + 2) := by
  cases q with
  | sacCommitCoin i w t =>
    dsimp only [authGMWHandleSacCoin]
    split_ifs
    · rcases (st.party i).wireCmd w with _ | (_ | (_ | _ | _ | ⟨_, _⟩))
      all_goals try exact .pure _ (3 * n + 2)
      refine ((qb_foldlM_fin (k := 3) _ (fun _ j => by
        split_ifs
        · exact ((qb_qMH i _).bind (m := 2) fun _ => (qb_qMH i _).bind (m := 1) fun _ =>
            (qb_qMH i _).bind_pure).mono (by omega)
        · exact .pure _ 3) true).bind (m := 2) fun ok => ?_).mono (by omega)
      split_ifs
      · exact ((Machine.isQueryBounded_sample unifBool_isQueryBounded).bind (m := 1) fun _ =>
          (qb_qMH i _).bind_pure).mono (by omega)
      · exact .pure _ 2
    · exact .pure _ (3 * n + 2)
  | sacOpenCoin i w t =>
    dsimp only [authGMWHandleSacCoin]
    split_ifs
    · refine ((qb_foldlM_fin (k := 1) _ (fun _ j => by
        split_ifs <;> [exact (qb_qMH i _).bind_pure; exact .pure _ 1]) true).bind (m := 1)
        fun ok => ?_).mono (by omega)
      split_ifs <;> [exact (qb_qMH i _).bind_pure; exact .pure _ 1]
    · exact .pure _ (3 * n + 2)
  | _ => exact .pure _ (3 * n + 2)

private theorem qb_handleSacOpenVerify {n : ℕ} (κ c : ℕ) (q : AuthGMWNetQ n)
    (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (authGMWHandleSacOpenVerify κ c q st) (n + 1) := by
  cases q with
  | sacOpenD i w t | sacOpenV i w t =>
    dsimp only [authGMWHandleSacOpenVerify]
    split_ifs
    · rcases (st.party i).wireCmd w with _ | (_ | (_ | _ | _ | ⟨_, _⟩))
      all_goals try exact .pure _ (n + 1)
      refine ((qb_collectPeerMultiOpen i _).bind (m := 1) fun acc => ?_).mono (by omega)
      cases acc with
      | none => exact .pure _ 1
      | some _ => exact (qb_qMH i _).bind_pure
    · exact .pure _ (n + 1)
  | sacVerify i w t =>
    dsimp only [authGMWHandleSacOpenVerify]
    split_ifs
    · rcases (st.party i).wireCmd w with _ | (_ | (_ | _ | _ | ⟨_, _⟩))
      all_goals try exact .pure _ (n + 1)
      refine ((qb_collectPeerMultiOpen i _).bind (m := 0) fun acc => ?_).mono (by omega)
      cases acc with
      | none => exact .pure _ 0
      | some _ => dsimp only; split_ifs <;> exact .pure _ 0
    · exact .pure _ (n + 1)
  | _ => exact .pure _ (n + 1)

private theorem qb_checkPeerWire {n : ℕ} (κ : ℕ) (i j : Fin n) (hne : i ≠ j)
    (p : AuthGMWPartyState n) (w : ℕ) (op : AuthGMWWireOp n) :
    OracleComp.IsQueryBounded (authGMWCheckPeerWire κ i j hne p w op) 3 := by
  unfold authGMWCheckPeerWire
  by_cases hs : (!authGMWAllSyncVerified κ p j i .share w) = true
  · rw [ite_eq_left hs]
    exact .pure _ 3
  · rw [ite_eq_right hs]
    cases op with
    | input owner =>
      refine ((qb_qMH i _).bind (m := 1) fun _ => ?_).mono (by omega)
      split_ifs <;> [exact (qb_qPair i j hne _).bind_pure; exact .pure _ 1]
    | gate g =>
      cases g with
      | and _ _ =>
        dsimp only
        split_ifs
        · exact ((qb_qPair i j hne _).bind (m := 2) fun _ =>
            (qb_qPair i j hne _).bind (m := 1) fun _ => (qb_qMH i _).bind_pure).mono (by omega)
        · exact .pure _ 3
      | const _ | not _ | xor _ _ => exact (qb_qMH i _).bind_pure.mono (by omega)

private theorem qb_handleSync {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (authGMWHandleSync κ c C q st) 5 := by
  cases q with
  | syncCommitMask sk =>
    dsimp only [authGMWHandleSync]
    split_ifs with hne
    · exact ((Machine.isQueryBounded_sample unifBool_isQueryBounded).bind (m := 2) fun _ =>
        (qb_qMH sk.sender _).bind (m := 1) fun _ =>
          (qb_qPair sk.sender sk.verifier hne _).bind_pure).mono (by omega)
    all_goals exact .pure _ 5
  | syncChallenge sk _ =>
    dsimp only [authGMWHandleSync]
    split_ifs with hne
    all_goals try exact .pure _ 5
    refine ((qb_qMH sk.verifier _).bind (m := 4) fun _ =>
      (qb_qMH sk.verifier _).bind (m := 3) fun _ =>
        (qb_qPair sk.verifier sk.sender hne _).bind (m := 2) fun _ =>
          (qb_qPair sk.verifier sk.sender hne _).bind (m := 1) fun _ => ?_).mono (by omega)
    split_ifs
    · exact (Machine.isQueryBounded_sample unifBool_isQueryBounded).bind_pure
    · exact .pure _ 1
  | syncRespond sk _ =>
    dsimp only [authGMWHandleSync]
    by_cases hne : sk.sender ≠ sk.verifier
    · rw [dite_eq_left hne]
      by_cases hv : (sk.valid κ c && (st.pub.syncResponse sk).isNone) = true
      · rw [ite_eq_left hv]
        cases st.pub.syncChallenge sk with
        | none => exact .pure _ 5
        | some _ =>
          dsimp only
          by_cases hs : sk.sender ∈ C
          · rw [ite_eq_left hs]
            exact .pure _ 5
          · rw [ite_eq_right hs]
            split_ifs
            · exact ((qb_qMH sk.sender _).bind (m := 1) fun _ =>
                (qb_qPair sk.sender sk.verifier hne _).bind_pure).mono (by omega)
            · exact .pure _ 5
      · rw [ite_eq_right hv]
        exact .pure _ 5
    · rw [dite_eq_right hne]
      exact .pure _ 5
  | syncVerify sk =>
    dsimp only [authGMWHandleSync]
    split_ifs with hne
    all_goals try exact .pure _ 5
    cases st.pub.syncChallenge sk <;> cases st.pub.syncResponse sk
    all_goals dsimp only
    all_goals try exact .pure _ 5
    refine ((qb_qMH sk.verifier _).bind (m := 1) fun _ =>
      (qb_qPair sk.verifier sk.sender hne _).bind (m := 0) fun _ => ?_).mono (by omega)
    split_ifs <;> exact .pure _ 0
  | _ => exact .pure _ 5

private theorem qb_finalizeWire {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (w : ℕ)
    (op : AuthGMWWireOp n) (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (authGMWNetHandle κ c C (.finalizeWire w op) st)
      (authGMWHybridBudget n) := by
  dsimp only [authGMWNetHandle]
  have hp : ∀ i : Fin n, OracleComp.IsQueryBounded
      (authGMWPartyCanFinalize κ c C i (st.party i) w op) (3 * n) := fun i => by
    dsimp only [authGMWPartyCanFinalize]
    split_ifs
    · exact .pure _ (3 * n)
    · exact (qb_foldlM_fin (k := 3) _ (fun _ j => by
        split_ifs with h <;> [exact (qb_checkPeerWire κ i j h ..).bind_pure; exact .pure _ 3])
        true).mono (Nat.le_of_eq (Nat.mul_comm n 3))
    · exact .pure _ (3 * n)
  have hle : n * (3 * n) ≤ authGMWHybridBudget n := by
    have hmul : n * (3 * n) = 3 * n * n := by
      rw [Nat.mul_left_comm, Nat.mul_assoc]
    unfold authGMWHybridBudget
    omega
  exact (qb_foldlM_fin (k := 3 * n) _ (fun _ i => (hp i).bind_pure) true).bind_pure.mono hle

private theorem qb_finalizeOpen {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (w : ℕ) (r : Fin n)
    (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (authGMWNetHandle κ c C (.finalizeOpen w r) st)
      (authGMWHybridBudget n) := by
  dsimp only [authGMWNetHandle]
  split_ifs
  all_goals try exact .pure _ _
  have hle : n * 2 + 0 ≤ authGMWHybridBudget n := by
    unfold authGMWHybridBudget
    omega
  refine ((qb_foldlM_fin (k := 2) _ (fun _ j => by
      split_ifs with h
      · exact ((qb_qPair r j h _).bind (m := 1) fun _ =>
          (qb_qPair r j h _).bind_pure).mono (by omega)
      · exact .pure _ 2) (some false)).bind (m := 0) fun acc => ?_).mono hle
  cases acc <;> exact .pure _ 0

private theorem qb_authGMWNetHandle {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (authGMWNetHandle κ c C q st) (authGMWHybridBudget n) := by
  have hb : ∀ k, k ≤ 3 * n * n + 6 * n + 5 → k ≤ authGMWHybridBudget n := fun _ h => h
  cases q with
  | abort => exact .pure _ _
  | initZero i =>
    dsimp only [authGMWNetHandle]
    split_ifs
    · exact .pure _ _
    · exact (qb_qPairAllPeers i _).bind_pure.mono (hb _ (by omega))
    · exact .pure _ _
  | startWire i w op =>
    dsimp only [authGMWNetHandle]
    split_ifs <;> [exact .pure _ _; exact (qb_handleStartWire κ c i w op st).mono (hb _ (by omega))]
  | finishInputShare i w =>
    dsimp only [authGMWNetHandle]
    split_ifs <;> [exact .pure _ _; exact (qb_handleFinishInput κ c i w st).mono (hb _ (by omega))]
  | finishAndShare i w =>
    dsimp only [authGMWNetHandle]
    split_ifs <;> [exact .pure _ _; exact (qb_handleFinishAnd κ c i w st).mono (hb _ (by omega))]
  | sacStart i w t =>
    dsimp only [authGMWNetHandle]
    split_ifs
    · exact .pure _ _
    · exact (qb_handleSacStartProd κ c (.sacStart i w t) st).mono (hb _ (by omega))
  | sacFinishProd i w t =>
    dsimp only [authGMWNetHandle]
    split_ifs
    · exact .pure _ _
    · exact (qb_handleSacStartProd κ c (.sacFinishProd i w t) st).mono (hb _ (by omega))
  | sacCommitCoin i w t =>
    dsimp only [authGMWNetHandle]
    split_ifs
    · exact .pure _ _
    · exact (qb_handleSacCoin κ c (.sacCommitCoin i w t) st).mono (hb _ (by omega))
  | sacOpenCoin i w t =>
    dsimp only [authGMWNetHandle]
    split_ifs
    · exact .pure _ _
    · exact (qb_handleSacCoin κ c (.sacOpenCoin i w t) st).mono (hb _ (by omega))
  | sacOpenD i w t =>
    dsimp only [authGMWNetHandle]
    split_ifs
    · exact .pure _ _
    · exact (qb_handleSacOpenVerify κ c (.sacOpenD i w t) st).mono (hb _ (by omega))
  | sacOpenV i w t =>
    dsimp only [authGMWNetHandle]
    split_ifs
    · exact .pure _ _
    · exact (qb_handleSacOpenVerify κ c (.sacOpenV i w t) st).mono (hb _ (by omega))
  | sacVerify i w t =>
    dsimp only [authGMWNetHandle]
    split_ifs
    · exact .pure _ _
    · exact (qb_handleSacOpenVerify κ c (.sacVerify i w t) st).mono (hb _ (by omega))
  | syncCommitMask sk => exact (qb_handleSync κ c C (.syncCommitMask sk) st).mono (hb _ (by omega))
  | syncChallenge sk cb =>
    exact (qb_handleSync κ c C (.syncChallenge sk cb) st).mono (hb _ (by omega))
  | syncRespond sk cb => exact (qb_handleSync κ c C (.syncRespond sk cb) st).mono (hb _ (by omega))
  | syncVerify sk => exact (qb_handleSync κ c C (.syncVerify sk) st).mono (hb _ (by omega))
  | finalizeWire w op => exact qb_finalizeWire κ c C w op st
  | startOpen i w r =>
    dsimp only [authGMWNetHandle]
    by_cases hi : i ∈ C
    · rw [ite_eq_left hi]
      exact .pure _ _
    · rw [ite_eq_right hi]
      split_ifs with _ hir
      · exact (qb_forPeers (k := 1) i _ fun j h => (qb_qPair i j h _).bind_pure).bind_pure.mono
          (hb _ (by omega))
      · exact (qb_qPair i r hir _).bind_pure.mono (hb _ (by omega))
      · exact .pure _ _
  | sendOpen sender w r =>
    dsimp only [authGMWNetHandle]
    split_ifs with hne
    all_goals try exact .pure _ _
    refine ((qb_qPair sender r hne _).bind (m := 1) fun rm => ?_).mono (hb _ (by omega))
    cases authGMWExtractMulShare rm with
    | none => exact .pure _ 1
    | some _ => exact (qb_qPair sender r hne _).bind_pure
  | finalizeOpen w r => exact qb_finalizeOpen κ c C w r st

/-- `authGMWHybrid n cap` makes at most `authGMWHybridBudget n` calls per activation (constant in
`κ` and independent of `cap`). -/
theorem authGMWHybrid_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    (authGMWHybrid n cap).PolyBounded (Polynomial.C (authGMWHybridBudget n)) := fun κ C => by
  rw [Polynomial.eval_C]
  refine ⟨.pure _ (authGMWHybridBudget n), fun q st => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · dsimp only [authGMWHybrid, StateT.run]
    split_ifs <;> exact .pure _ (authGMWHybridBudget n)
  · exact qb_authGMWNetHandle κ (cap κ) C q st

/-- `authGMWProtocol n cap` has constant-in-`κ` polynomial call budget `authGMWProtocolBudget n`. -/
theorem authGMWProtocol_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    (authGMWProtocol n cap).PolyBounded (Polynomial.C (authGMWProtocolBudget n)) := by
  have h := composeHetFamily_polyBounded (authGMWHybrid_polyBounded n cap)
    (authGMWSubFamily_polyBounded n cap)
  refine h.mono fun κ => ?_
  simp only [authGMWProtocolBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one]
  rw [Nat.mul_one]
  have h2 : pairCount n + 1 + 1 = pairCount n + 2 := by omega
  rw [h2]

/-! ### Closed single-step evaluation laws -/

private abbrev authGMWWrap (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :=
  pkgMultiHybridWrap
    (NQ := fun j => RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
    (hetReplyPkg (pairCount n + 1) (AuthGMWSubOut n) (AuthGMWSubBackR n)).inj
    (authGMWHybrid n cap κ C)

private theorem liftHetMultiParty_pure' {n : ℕ} {α : Type} (a : α) :
    liftHetMultiParty (m := pairCount n + 1) (n := n)
      (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
      (NQ := fun j => RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
      (NR := fun j => RoutedNetR (AuthGMWSubOut n j) (AuthGMWSubBackR n j))
      (pure a) = pure a :=
  OracleComp.interpret_pure _ a

private theorem closeEval_authGMWProtocol_inl (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : AuthGMWInput n) (st : AuthGMWHybridState n)
    (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((authGMWProtocol n cap κ C).handle (.inl (i, x))).run (st, sub)) =
      if i ∈ C then PMF.pure (none, (st, sub))
      else
        let res := (st.party i).onInput (cap κ) i x
        PMF.pure (res.1, (st.updParty i res.2, sub)) := by
  let R := hetSessionRouter C fun j => authGMWSubFamily n cap j κ C
  let subR : R.State := sub
  refine (Machine.closeEval_comp_handle (authGMWWrap n cap κ C) R
    (Sum.inl (i, x)) st subR).trans ?_
  dsimp only [authGMWWrap, pkgMultiHybridWrap, authGMWHybrid, StateT.run]
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
  all_goals
    change (Machine.closeEval (R.runFrom (liftHetMultiParty (pure _)) subR)).map _ = _
    rw [liftHetMultiParty_pure', Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl

/-- Closed single-step evaluation of `corruptRouter C (authGMWProtocol n cap κ C)` on a party-port
input. -/
theorem closeEval_authGMWReal_party (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : AuthGMWInput n) (st : AuthGMWHybridState n)
    (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (authGMWProtocol n cap κ C)).handle
        (.inl (i, x))).run (st, sub)) =
      if i ∈ C then PMF.pure (none, (st, sub))
      else
        let res := (st.party i).onInput (cap κ) i x
        PMF.pure (res.1, (st.updParty i res.2, sub)) := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, corruptRouter]
    exact Machine.closeEval_pure (none, (st, sub))
  · simp only [corruptRouter, hi, ↓reduceIte]
    exact (closeEval_authGMWProtocol_inl n cap κ C i x st sub).trans (ite_eq_right hi)

/-- Closed single-step evaluation of `corruptRouter C (authGMWProtocol n cap κ C)` on an
adversary-routed party input: always returns `.inl none` without changing state. -/
theorem closeEval_authGMWReal_routedParty (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : AuthGMWInput n) (st : AuthGMWHybridState n)
    (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (authGMWProtocol n cap κ C)).handle
        (.inr (.inl (i, x)))).run (st, sub)) =
      PMF.pure (.inl none, (st, sub)) := by
  by_cases hi : i ∈ C
  · refine (closeEval_corruptRouter_inr_inl_mem C (authGMWProtocol n cap κ C) hi x
      (st, sub)).trans ?_
    exact (congrArg (PMF.map _) ((closeEval_authGMWProtocol_inl n cap κ C i x st sub).trans
      (ite_eq_left hi))).trans (PMF.pure_map _ _)
  · exact closeEval_corruptRouter_inr_inl_notMem C (authGMWProtocol n cap κ C) hi _ _

private theorem closeEval_authGMWReal_subNet_gen {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (j : Fin (pairCount n + 1)) (subQ : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
    (st : AuthGMWHybridState n) (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (authGMWProtocol n cap κ C)).handle
        (.inr (.inr (.sub j subQ)))).run (st, sub)) =
      (Machine.closeEval (((corruptRouter C (authGMWSubFamily n cap j κ C)).handle
        (.inr subQ)).run (sub j))).map
          fun (r, sj') => (.inr (.inr ⟨j, r⟩), (st, Function.update sub j sj')) := by
  let R := hetSessionRouter C fun m => authGMWSubFamily n cap m κ C
  let subR : R.State := sub
  refine (closeEval_corruptRouter_inr_inr C (authGMWProtocol n cap κ C) (.sub j subQ)
    (st, sub)).trans ?_
  refine (congrArg (PMF.map _) (Machine.closeEval_comp_handle (authGMWWrap n cap κ C) R
    (Sum.inr (.sub j subQ)) st subR)).trans ?_
  have hrun : Machine.closeEval (R.runFrom (((authGMWWrap n cap κ C).handle
      (Sum.inr (.sub j subQ))).run st) subR) =
      (Machine.closeEval (((corruptRouter C (authGMWSubFamily n cap j κ C)).handle
        (.inr subQ)).run (sub j))).map
          fun (r, sj') => ((Sum.inr ⟨j, r⟩, st), Function.update sub j sj') := by
    change Machine.closeEval (R.runFrom
      ((fun r => (Sum.inr (Sigma.mk (β := fun m => RoutedNetR (AuthGMWSubOut n m)
          (AuthGMWSubBackR n m)) j r), st)) <$>
        ProbOracleComp.query
          (spec := hetSessionSpec n (AuthGMWSubIn n) (AuthGMWSubOut n)
            (fun m => RoutedNetQ n (AuthGMWSubIn n m) (AuthGMWSubBackQ n m))
            (fun m => RoutedNetR (AuthGMWSubOut n m) (AuthGMWSubBackR n m)))
          ⟨j, Sum.inr subQ⟩) subR) = _
    rw [Machine.runFrom_map, Machine.closeEval_map, Machine.runFrom_query]
    have hpar := congrArg Machine.closeEval
      (SSP.parFinDep_handle (fun m => corruptRouter C (authGMWSubFamily n cap m κ C))
        j (Sum.inr subQ) subR)
    exact (congrArg (PMF.map _) (hpar.trans (Machine.closeEval_map _ _))).trans (PMF.map_comp _ _ _)
  exact (congrArg (PMF.map _) ((congrArg (PMF.map _) hrun).trans (PMF.map_comp _ _ _))).trans
    (PMF.map_comp _ _ _)

/-- Closed single-step evaluation of `corruptRouter C (authGMWProtocol n cap κ C)` on a direct
`fMultiHCom n` subroutine query (session `0`). -/
theorem closeEval_authGMWReal_subNet_multiHCom (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n)) (st : AuthGMWHybridState n)
    (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (authGMWProtocol n cap κ C)).handle
        (.inr (.inr (.sub 0 subQ)))).run (st, sub)) =
      let res := routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ (sub 0)
      PMF.pure (.inr (.inr ⟨0, res.1⟩), (st, Function.update sub 0 res.2)) := by
  have h0 : Machine.closeEval
      (((corruptRouter C (authGMWSubFamily n cap 0 κ C)).handle (.inr subQ)).run (sub 0)) =
      PMF.pure (routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ (sub 0)) :=
    (congrArg Machine.closeEval
      ((fMultiHCom n (authGMWMultiCap n cap)).corruptRouter_handle_inr_run_pure
        κ C (fun _ _ _ => rfl) (fun _ _ => rfl) subQ (sub 0))).trans (Machine.closeEval_pure _)
  exact (closeEval_authGMWReal_subNet_gen cap κ C 0 subQ st sub).trans
    ((congrArg (PMF.map _) h0).trans (PMF.pure_map _ _))

/-- Closed single-step evaluation of `corruptRouter C (authGMWProtocol n cap κ C)` on a direct
pairwise `fHComMul` subroutine query (session `e.succ`). -/
theorem closeEval_authGMWReal_subNet_pairMul (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComMulInput HComMulBackdoor)
    (st : AuthGMWHybridState n) (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (authGMWProtocol n cap κ C)).handle
        (.inr (.inr (.sub e.succ subQ)))).run (st, sub)) =
      (((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)).routedStep
          C subQ |>.run (sub e.succ)).eval.map
        fun (r, hm') => (.inr (.inr ⟨e.succ, r⟩), (st, Function.update sub e.succ hm')) := by
  have he : Machine.closeEval
      (((corruptRouter C (authGMWSubFamily n cap e.succ κ C)).handle (.inr subQ)).run
        (sub e.succ)) =
      (((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)).routedStep
        C subQ |>.run (sub e.succ)).eval := by
    have hpe : authGMWSubFamily n cap e.succ =
        ((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e)
          (pair0_ne_pair1 e)).toProtocol :=
      (IdealFunctionality.toProtocol_embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)
        (fHComMul (authGMWPairCap cap))).symm
    have hswap (P : Protocol n HComMulInput HComMulOutput HComMulBackdoor HComMulBackR)
        (hP : P = ((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e)
          (pair0_ne_pair1 e)).toProtocol) :
        ∀ (s : (P κ C).State) (hS : (P κ C).State = HComMulState),
          Machine.closeEval (((corruptRouter C (P κ C)).handle (.inr subQ)).run s) =
            ((((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e)
              (pair0_ne_pair1 e)).routedStep C subQ).run (cast hS s)).eval.map
                fun (r, hm') => (r, cast hS.symm hm') := by
      subst hP
      intro s _
      have hre := ((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e)
        (pair0_ne_pair1 e)).routedStep_eq_corruptRouter κ C subQ s
      exact ((congrArg Machine.closeEval hre).trans (Machine.closeEval_sample _)).trans
        (PMF.map_id _).symm
    exact (hswap _ hpe (sub e.succ) rfl).trans (PMF.map_id _)
  exact (closeEval_authGMWReal_subNet_gen cap κ C e.succ subQ st sub).trans
    (congrArg (PMF.map _) he)

/-- General closed single-step evaluation of `corruptRouter C (authGMWProtocol n cap κ C)` on any
outer-network scheduling query `.outer q`: reduces directly to running `authGMWNetHandle` against
`hetSessionRouter`. -/
theorem closeEval_authGMWReal_net_eq (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : AuthGMWNetQ n) (st : AuthGMWHybridState n) (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (authGMWProtocol n cap κ C)).handle
        (.inr (.inr (.outer q)))).run (st, sub)) =
      (Machine.closeEval ((hetSessionRouter C fun j => authGMWSubFamily n cap j κ C).runFrom
        (liftHetMultiParty (authGMWNetHandle κ (cap κ) C q st)) sub)).map
          fun ((r, st'), sub') => (.inr (.inl r), (st', sub')) := by
  let R := hetSessionRouter C fun j => authGMWSubFamily n cap j κ C
  let subR : R.State := sub
  refine (closeEval_corruptRouter_inr_inr C (authGMWProtocol n cap κ C) (.outer q)
    (st, sub)).trans ?_
  refine (congrArg (PMF.map _) (Machine.closeEval_comp_handle (authGMWWrap n cap κ C) R
    (Sum.inr (.outer q)) st subR)).trans ?_
  have hrun : Machine.closeEval (R.runFrom (((authGMWWrap n cap κ C).handle
      (Sum.inr (.outer q))).run st) subR) =
      (Machine.closeEval (R.runFrom (liftHetMultiParty (authGMWNetHandle κ (cap κ) C q st))
        subR)).map (Prod.map (fun p => (Sum.inl p.1, p.2)) id) := by
    dsimp only [authGMWWrap, pkgMultiHybridWrap, authGMWHybrid, StateT.run, Functor.map, StateT.map]
    rw [liftHetMultiParty_bind, Machine.runFrom_bind, Machine.closeEval_bind]
    change _ = (Machine.closeEval (R.runFrom (liftHetMultiParty
      (authGMWNetHandle κ (cap κ) C q st)) subR)).bind _
    congr 1
  exact (congrArg (PMF.map _) ((congrArg (PMF.map _) hrun).trans (PMF.map_comp _ _ _))).trans
    (PMF.map_comp _ _ _)

/-- Closed single-step evaluation of `corruptRouter C (authGMWProtocol n cap κ C)` on the
synchronous outer-network abort tick `.abort`. -/
theorem closeEval_authGMWReal_net_abort (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (st : AuthGMWHybridState n) (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (authGMWProtocol n cap κ C)).handle
        (.inr (.inr (.outer .abort)))).run (st, sub)) =
      PMF.pure (.inr (.inl .ack),
        ({ st with party := fun i =>
            if i ∈ C then st.party i else { st.party i with aborted := true } }, sub)) := by
  let R := hetSessionRouter C fun j => authGMWSubFamily n cap j κ C
  let subR : R.State := sub
  let p' : Fin n → AuthGMWPartyState n := fun i =>
    if i ∈ C then st.party i else { st.party i with aborted := true }
  let st' : AuthGMWHybridState n := { st with party := p' }
  refine (closeEval_authGMWReal_net_eq n cap κ C .abort st sub).trans ?_
  change (Machine.closeEval (R.runFrom (liftHetMultiParty (pure (AuthGMWNetR.ack, st')))
    subR)).map _ = _
  rw [liftHetMultiParty_pure', Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

/-- Single-call evaluation of `hetSessionRouter` on an honest `fMultiHCom` party query (session
`0`). -/
theorem runFrom_authGMWSub_qMH {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (hi : i ∉ C) (x : MultiHComInput n) (sub : AuthGMWSubState n cap κ C) :
    (hetSessionRouter C fun j => authGMWSubFamily n cap j κ C).runFrom
      (liftHetMultiParty (authGMWQueryMH i x)) sub =
      let res := (sub 0).stepInput i x
      pure (res.1, Function.update sub 0 res.2) := by
  let R := hetSessionRouter C fun j => authGMWSubFamily n cap j κ C
  let subR : R.State := sub
  let c : HetSubSessionCall (pairCount n + 1) n (AuthGMWSubIn n) := ⟨0, i, x⟩
  change R.runFrom (liftHetMultiParty (OracleComp.query (Sum.inr c))) subR = _
  rw [liftHetMultiParty_query_inr]
  refine (Machine.runFrom_query R ⟨0, Sum.inl (i, x)⟩ subR).trans ?_
  change ((SSP.parFinDep (fun m => corruptRouter C (authGMWSubFamily n cap m κ C))).handle
    ⟨0, Sum.inl (i, x)⟩).run subR = _
  refine (SSP.parFinDep_handle (fun m => corruptRouter C (authGMWSubFamily n cap m κ C))
    0 (Sum.inl (i, x)) subR).trans ?_
  have h0 : ((corruptRouter C (authGMWSubFamily n cap 0 κ C)).handle (.inl (i, x))).run (sub 0) =
      pure ((sub 0).stepInput i x) := by
    have h := (fMultiHCom n (authGMWMultiCap n cap)).corruptRouter_handle_inl_run_pure
      κ C (fun _ _ _ => rfl) i x (sub 0)
    simp only [hi, ↓reduceIte] at h
    exact h
  change (fun p => (p.1, Function.update subR 0 p.2)) <$>
    ((corruptRouter C (authGMWSubFamily n cap 0 κ C)).handle (.inl (i, x))).run (sub 0) = _
  rw [h0]
  rfl

/-- Single-call evaluation of `hetSessionRouter` on an honest pairwise `fHComMul` party query
(session `(findPair i j hne).succ`). -/
theorem runFrom_authGMWSub_qPair {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i j : Fin n) (hne : i ≠ j) (hi : i ∉ C) (x : HComMulInput)
    (sub : AuthGMWSubState n cap κ C) :
    let e := findPair i j hne
    (hetSessionRouter C fun m => authGMWSubFamily n cap m κ C).runFrom
      (liftHetMultiParty (authGMWQueryPair i j hne x)) sub =
      let res := (sub e.succ).stepInput (pairRoleOf i j) x
      pure (res.1, Function.update sub e.succ res.2) := by
  intro e
  let R := hetSessionRouter C fun m => authGMWSubFamily n cap m κ C
  let subR : R.State := sub
  let c : HetSubSessionCall (pairCount n + 1) n (AuthGMWSubIn n) := ⟨e.succ, i, x⟩
  change R.runFrom (liftHetMultiParty (OracleComp.query (Sum.inr c))) subR = _
  rw [liftHetMultiParty_query_inr]
  refine (Machine.runFrom_query R ⟨e.succ, Sum.inl (i, x)⟩ subR).trans ?_
  change ((SSP.parFinDep (fun m => corruptRouter C (authGMWSubFamily n cap m κ C))).handle
    ⟨e.succ, Sum.inl (i, x)⟩).run subR = _
  refine (SSP.parFinDep_handle (fun m => corruptRouter C (authGMWSubFamily n cap m κ C))
    e.succ (Sum.inl (i, x)) subR).trans ?_
  have he : ((corruptRouter C (authGMWSubFamily n cap e.succ κ C)).handle
      (.inl (i, x))).run (sub e.succ) = pure ((sub e.succ).stepInput (pairRoleOf i j) x) := by
    have hpe : authGMWSubFamily n cap e.succ =
        ((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e)
          (pair0_ne_pair1 e)).toProtocol :=
      (IdealFunctionality.toProtocol_embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)
        (fHComMul (authGMWPairCap cap))).symm
    have hswap (P : Protocol n HComMulInput HComMulOutput HComMulBackdoor HComMulBackR)
        (hP : P = ((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e)
          (pair0_ne_pair1 e)).toProtocol) :
        ∀ (s : (P κ C).State) (hS : (P κ C).State = HComMulState),
          ((corruptRouter C (P κ C)).handle (.inl (i, x))).run s =
            pure (let res := (cast hS s).stepInput (pairRoleOf i j) x;
              (res.1, cast hS.symm res.2)) := by
      subst hP
      intro s hS
      cases hS
      have h1 := ((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e)
        (pair0_ne_pair1 e)).corruptRouter_handle_inl_run_pure κ C
        (onIn := fun p y st =>
          match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) p with
          | some role => st.stepInput role y
          | none => (none, st))
        (fun p y st => by
          dsimp only [IdealFunctionality.embedPair, StateT.run]
          cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) p <;> rfl)
        i x s
      have hidx : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i = some (pairRoleOf i j) :=
        pairIndex_findPair_self hne
      rw [ite_eq_right hi, hidx] at h1
      exact h1
    exact hswap _ hpe (sub e.succ) rfl
  change (fun p => (p.1, Function.update subR e.succ p.2)) <$>
    ((corruptRouter C (authGMWSubFamily n cap e.succ κ C)).handle (.inl (i, x))).run (sub e.succ) =
    _
  rw [he]
  rfl

end Cslib.Crypto.Protocols.UC

end
