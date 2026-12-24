/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWProtocol
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Straight-Line UC Simulator for General `n`-Party `authGMWProtocol`

Defines the computable straight-line dummy-adversary simulator `authGMWSim n cap` for
`authGMWProtocol n cap` against `fAuthGMW n cap` in this library's call-bounded,
static-corruption, pull-based UC port model (`Execution.lean`, adapting [Canetti2020], Section 4;
oracle and coin calls are bounded while local computation is unbounded), together with its
constant-in-`κ` call-budget bound `authGMWSim_polyBounded` (`n + 2` calls per activation) and
closed single-step evaluation laws for the ideal execution machine. This module defines the
simulator and proves its call-budget bound and `Machine.closeEval` step laws only; it does not
prove UC realization or a real/ideal indistinguishability bound against `fAuthGMW n cap`.

## Pivot-party simulation strategy

When all parties are corrupted (`Finset.univ \ C = ∅`, including `n = 0`), `authGMWSim` simulates
`fMultiHCom n`, every pairwise `fHComMul` session, and the public sync transcript directly without
querying `fAuthGMW`.

When at least one party is honest, let `h₀ := (Finset.univ \ C).min'` be the canonical honest pivot
party (`AuthGMWSim.pivot? C = some h₀`). Every non-pivot honest party `h ∈ (Finset.univ \ C) \ {h₀}`
is simulated faithfully with dummy input `false` on its own input wires (its real input bit is
absorbed into the `0 × 0` `input` mask on edge `{h₀, h}`, and its cross-term shares on `{h₀, h}`
are fixed as role `1`'s uniform share in `simPairBackdoor`). Only the pivot `h₀` holds
secret-shifted shares, with four lazily sampled coin families:

* `syncCommitMask` / `syncRespond` (for `sk.sender = h₀`): commit dummy `false`, sample the public
  masked response `z ← unifBool` at `syncRespond`.
* `sacStart` / `sacOpenD` (for `h₀`): commit dummy `false` for `sacMask t`, sample
  `d₀ ← unifBool` at `sacOpenD`; at `sacOpenV`, program `v₀` from the non-pivot shares and the
  corrupt-only multiplicative errors `sacDeltaZ` and `sacDeltaC`.
* `sacCommitCoin` / `sacOpenCoin` (for `h₀`): commit dummy `false` for `sacCoin t`, sample
  `e₀ ← unifBool` at `sacOpenCoin` (after every party has committed its coin share).
* `computeMul` on `pad 1` of `{h₀, h}` / `sendOpen h₀ w r`: for honest `r`, defer the `0 × 0` pad
  and sample the padded opening `d ← unifBool` at `sendOpen`; for corrupt `r ∈ C`, the unanimous
  `authGMWAllOpenStarted` barrier ensures every honest party voted `openTo w r`, so the simulator
  submits corrupt `openTo` votes, calls `deliverOpen w r`, queries `v` via `r`'s `queryOpen w`, and
  programs `h₀`'s padded share to `(v ^^ ⊕_{k ≠ h₀} s_k) ^^ pad`.

At `finalizeWire w op`, when every honest party passes `partyCanFinalizePure`, the simulator submits
each corrupt party's vote (extracting `owner`'s input bit when `op = .input owner` with `owner ∈ C`)
and calls `deliverWire w op`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSimState`: private state of `authGMWSim n cap`.
* `Cslib.Crypto.Protocols.UC.authGMWSimBudget`: per-activation call budget `n + 2`.
* `Cslib.Crypto.Protocols.UC.authGMWSim`: straight-line dummy-adversary UC simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMWSim_polyBounded`: constant-in-`κ` polynomial call budget
  `Polynomial.C (authGMWSimBudget n)` for `authGMWSim n cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-- Private state of the straight-line simulator `authGMWSim n cap`. -/
@[ext]
structure AuthGMWSimState (n : ℕ) : Type where
  /-- Shadow outer hybrid state (control flags, public sync transcript, and non-pivot shares). -/
  st : AuthGMWHybridState n := {}
  /-- Shadow `fMultiHCom n` state (exact for non-pivot parties; exact metadata/openings for pivot).
  -/
  mh : MultiHComState n
  /-- Shadow pairwise `fHComMul` states indexed by `Fin (pairCount n)`. -/
  hm : Fin (pairCount n) → HComMulState
  /-- Simulated `d_{t, h₀}` opening sampled when the pivot runs `sacOpenD`. -/
  pivotSacD : ℕ × ℕ → Bool := fun _ => false
  /-- Simulated `v_{t, h₀}` opening programmed when the pivot runs `sacOpenV`. -/
  pivotSacV : ℕ × ℕ → Bool := fun _ => false
  /-- Simulated padded-opening bit sampled when the pivot runs `sendOpen` to an honest recipient. -/
  pivotOpenD : ℕ × Fin n → Bool := fun _ => false

/-- Per-activation call budget of `authGMWSim n cap` (constant in `κ`, linear in `n`). -/
@[expose] def authGMWSimBudget (n : ℕ) : ℕ := n + 2

namespace AuthGMWSim

/-! ### Abbreviations, edge/pivot helpers, and pure subroutine updaters -/

/-- Family of pairwise `fHComMul` states across all unordered pairs of `Fin n`. -/
abbrev PairMap (n : ℕ) : Type := Fin (pairCount n) → HComMulState

/-- Ideal-functionality network oracle spec exposed to `authGMWSim n cap`. -/
abbrev IdealNetSpec (n : ℕ) :=
  netSpec (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (RoutedNetR AuthGMWOutput (AuthGMWBackR n))

/-- Combined ideal-world state of `execMachine (fAuthGMW n cap).toProtocol (authGMWSim n cap)`. -/
abbrev IdealState (n : ℕ) : Type := AuthGMWSimState n × AuthGMWState n

/-- Party occupying `role : Fin 2` in pairwise session `e`. -/
@[expose] def edgeParty {n : ℕ} (e : Fin (pairCount n)) (role : Fin 2) : Fin n :=
  pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role

/-- Restriction of static corruption set `C` to pairwise session `e`. -/
@[expose] def edgeCorrupt {n : ℕ} (C : Finset (Fin n)) (e : Fin (pairCount n)) : Finset (Fin 2) :=
  pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C

/-- Select `role`'s bit from an additive share pair `(u, v)`. -/
@[expose] def roleShare (role : Fin 2) (uv : Bool × Bool) : Bool :=
  if role = 0 then uv.1 else uv.2

/-- Canonical smallest honest party when `Finset.univ \ C` is nonempty. -/
@[expose] def pivot? {n : ℕ} (C : Finset (Fin n)) : Option (Fin n) :=
  if h : (Finset.univ \ C).Nonempty then some ((Finset.univ \ C).min' h) else none

/-- Whether `i` is the canonical honest pivot party for `C`. -/
@[expose] def isPivot {n : ℕ} (C : Finset (Fin n)) (i : Fin n) : Bool :=
  decide (pivot? C = some i)

/-- Whether multiplication session ID `mId` has offset `4` (the `.pad 1` role). -/
@[expose] def isPad1MulId (κ mId : ℕ) : Bool :=
  decide (mId % mpGMWMulStride κ = 4)

/-- Initial simulator state for `(n, κ, c, C)`. -/
@[expose] def initState (n κ c : ℕ) (C : Finset (Fin n)) : AuthGMWSimState n :=
  { mh := MultiHComState.init n (mpGMWMultiStride n κ * c)
    hm := fun e => HComMulState.init (1 + mpGMWPairStride κ * c) (edgeCorrupt C e) }

/-- Read a committed bit from `fMultiHCom`, defaulting to `false` when uncommitted. -/
@[expose] def mhBit {n : ℕ} (mh : MultiHComState n) (k : Fin n) (id : ℕ) : Bool :=
  ((mh.bank k).bits id).getD false

/-- Apply `MultiHComState.stepInput` and return only the reply. -/
@[expose] def mhReply {n : ℕ} (mh : MultiHComState n) (i : Fin n) (x : MultiHComInput n) :
    Option (MultiHComOutput n) :=
  (mh.stepInput i x).1

/-- Commit bit `b` at slot `id` in party `i`'s `fMultiHCom` bank. -/
@[expose] def mhCommit {n : ℕ} (mh : MultiHComState n) (i : Fin n) (id : ℕ) (b : Bool) :
    MultiHComState n :=
  (mh.stepInput i (.commit id b)).2

/-- Record opened XOR value `v` for `ids` in party `i`'s `fMultiHCom` bank. -/
@[expose] def mhSetOpened {n : ℕ} (mh : MultiHComState n) (i : Fin n) (ids : List ℕ) (v : Bool) :
    MultiHComState n :=
  let bk := mh.bank i
  { bank := Function.update mh.bank i { bk with opened := Function.update bk.opened ids (some v) } }

/-- Commit party `i`'s `cross j` slot in `fMultiHCom` for every peer `j ≠ i`. -/
@[expose] def mhCommitCrossAll {n : ℕ} (κ w : ℕ) (i : Fin n) (cross : Fin n → Bool)
    (mh : MultiHComState n) : MultiHComState n :=
  (List.finRange n).foldl (fun acc j =>
    if i ≠ j then mhCommit acc i (mpGMWMultiSlot n κ w (.cross j)) (cross j) else acc) mh

/-- Apply `HComMulState.stepInput` and return only the updated state. -/
@[expose] def hmStep (role : Fin 2) (x : HComMulInput) (s : HComMulState) : HComMulState :=
  (s.stepInput role x).2

/-- Record opened XOR value `v` for `ids` in bank `role` of an `HComMulState`. -/
@[expose] def hmSetOpened (s : HComMulState) (role : Fin 2) (ids : List ℕ) (v : Bool) :
    HComMulState :=
  let bk := s.hcomAnd.hcom.bank role
  let bk' : HComState := { bk with opened := Function.update bk.opened ids (some v) }
  { s with
    hcomAnd := { s.hcomAnd with hcom := { bank := Function.update s.hcomAnd.hcom.bank role bk' } } }

/-- Transition an `.idle` AND-proof slot `(role, idD)` to `.pending idA idB` in `HComMulState`. -/
@[expose] def hmSimProveAnd (role : Fin 2) (idA idB idD : ℕ) (s : HComMulState) : HComMulState :=
  if s.hcomAnd.andSlots role idD = .idle then
    { s with hcomAnd := s.hcomAnd.setAnd role idD (.pending idA idB) }
  else s

/-- Query the pairwise `fHComMul` session shared by `i` and `j ≠ i` as `i`. -/
@[expose] def pairReply {n : ℕ} (hm : PairMap n) (i j : Fin n) (hne : i ≠ j)
    (x : HComMulInput) : Option HComMulOutput :=
  ((hm (findPair i j hne)).stepInput (pairRoleOf i j) x).1

/-- Read `i`'s computed multiplication share on edge `{i, j}` (defaulting to `false`). -/
@[expose] def pairMulShare {n : ℕ} (hm : PairMap n) (i j : Fin n) (hne : i ≠ j)
    (mId : ℕ) : Bool :=
  match ((hm (findPair i j hne)).mulSlots mId).shares with
  | some uv => roleShare (pairRoleOf i j) uv
  | none => false

/-- Update the single pairwise session `{i, j}` using `i`'s role. -/
@[expose] def updPair {n : ℕ} (i j : Fin n) (hne : i ≠ j)
    (g : Fin 2 → HComMulState → HComMulState) (hm : PairMap n) : PairMap n :=
  let e := findPair i j hne
  Function.update hm e (g (pairRoleOf i j) (hm e))

/-- Update every pairwise session incident to `i` using `(role_i, peer)`. -/
@[expose] def applyPairPeers {n : ℕ} (i : Fin n)
    (g : Fin 2 → Fin n → HComMulState → HComMulState) (hm : PairMap n) : PairMap n :=
  fun e =>
    match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
    | some role => g role (edgeParty e (1 - role)) (hm e)
    | none => hm e

/-! ### Pure peer-collection and readiness predicates -/

/-- Fold optional Boolean values across all peers `j ≠ i` with XOR, returning `none` if any peer
returns `none`. -/
@[expose] def foldOptXorPeers {n : ℕ} (i : Fin n) (f : (j : Fin n) → i ≠ j → Option Bool) :
    Option Bool :=
  (List.finRange n).foldl (fun acc j =>
    if h : i ≠ j then
      match acc, f j h with
      | some a, some b => some (a ^^ b)
      | _, _ => none
    else acc) (some false)

/-- Conjunction of a peer predicate `P j h` across all `j ≠ i` in `List.finRange n` order. -/
@[expose] def allPeers {n : ℕ} (i : Fin n) (P : (j : Fin n) → i ≠ j → Bool) : Bool :=
  (List.finRange n).foldl (fun ok j => if h : i ≠ j then ok && P j h else ok) true

/-- Pure counterpart of `authGMWCollectPeerMultiOpen`. -/
@[expose] def collectPeerMHOpen {n : ℕ} (mh : MultiHComState n) (i : Fin n) (ids : List ℕ) :
    Option Bool :=
  foldOptXorPeers i fun j _ => authGMWExtractMultiOpened j ids (mhReply mh i (.queryOpen j ids))

/-- Collect and XOR all peers' `queryMul mId` shares for party `i`. -/
@[expose] def collectPeerMul {n : ℕ} (hm : PairMap n) (i : Fin n) (mId : ℕ) : Option Bool :=
  foldOptXorPeers i fun j h => authGMWExtractMulShare (pairReply hm i j h (.queryMul mId))

/-- Collect and XOR `u₁ ^^ u₂` from `queryMul m1` and `queryMul m2` across all peers `j ≠ i`. -/
@[expose] def collectPeerMulPairXor {n : ℕ} (hm : PairMap n) (i : Fin n) (m1 m2 : ℕ) :
    Option Bool :=
  foldOptXorPeers i fun j h =>
    match authGMWExtractMulShare (pairReply hm i j h (.queryMul m1)),
        authGMWExtractMulShare (pairReply hm i j h (.queryMul m2)) with
    | some u1, some u2 => some (u1 ^^ u2)
    | _, _ => none

/-- Collect the per-peer cross-term table `u₁ ^^ u₂` for `finishAndShare`. -/
@[expose] def collectPeerCross {n : ℕ} (hm : PairMap n) (i : Fin n) (m1 m2 : ℕ) :
    Bool × (Fin n → Bool) :=
  (List.finRange n).foldl (fun (acc : Bool × (Fin n → Bool)) j =>
    if h : i ≠ j then
      match authGMWExtractMulShare (pairReply hm i j h (.queryMul m1)),
          authGMWExtractMulShare (pairReply hm i j h (.queryMul m2)) with
      | some u1, some u2 => (acc.1, Function.update acc.2 j (u1 ^^ u2))
      | _, _ => (false, acc.2)
    else acc) (true, fun _ => false)

/-- Collect and XOR `d ^^ pad` from all peers `j ≠ r` for `finalizeOpen w r`. -/
@[expose] def collectPeerOpen {n : ℕ} (κ w : ℕ) (hm : PairMap n) (r : Fin n) : Option Bool :=
  foldOptXorPeers r fun j h =>
    let rRole := pairRoleOf r j
    match authGMWExtractMulShare (pairReply hm r j h (.queryMul (mpGMWMulId κ w (.pad rRole)))),
        authGMWExtractPairOpened (mpGMWPairLinOpen κ w rRole)
          (pairReply hm r j h (.queryOpen (mpGMWPairLinOpen κ w rRole))) with
    | some pad, some d => some (d ^^ pad)
    | _, _ => none

/-- Pure peer-commitment and `.sacMask` sync guard of `sacCommitCoin`. -/
@[expose] def sacCommitCoinOk {n : ℕ} (κ w t : ℕ) (i : Fin n) (p : AuthGMWPartyState n)
    (mh : MultiHComState n) : Bool :=
  allPeers i fun j _ =>
    let s1 := mpGMWMultiSlot n κ w .share
    let s2 := mpGMWMultiSlot n κ w (.sacMask t)
    let s3 := mpGMWMultiSlot n κ w (.sacProd t)
    authGMWAllSyncVerified κ p j i (.sacMask t) w &&
      decide (mhReply mh i (.queryCommit j s1) = some (.committed j s1)) &&
      decide (mhReply mh i (.queryCommit j s2) = some (.committed j s2)) &&
      decide (mhReply mh i (.queryCommit j s3) = some (.committed j s3))

/-- Pure peer-coin-commitment guard of `sacOpenCoin`. -/
@[expose] def sacOpenCoinOk {n : ℕ} (κ w t : ℕ) (i : Fin n) (mh : MultiHComState n) : Bool :=
  allPeers i fun j _ =>
    let sc := mpGMWMultiSlot n κ w (.sacCoin t)
    decide (mhReply mh i (.queryCommit j sc) = some (.committed j sc))

/-- Pure counterpart of `authGMWCheckPeerWire`. -/
@[expose] def checkPeerWirePure {n : ℕ} (κ : ℕ) (i j : Fin n) (hne : i ≠ j)
    (p : AuthGMWPartyState n) (mh : MultiHComState n) (hm : PairMap n)
    (w : ℕ) (op : AuthGMWWireOp n) : Bool :=
  if !authGMWAllSyncVerified κ p j i .share w then false
  else
    match op with
    | .input owner =>
      let okCom := decide (mhReply mh i (.queryCommit j (mpGMWMultiSlot n κ w .share)) =
        some (.committed j (mpGMWMultiSlot n κ w .share)))
      if i = owner then
        okCom && decide (pairReply hm i j hne (.queryOpen (mpGMWPairLinIn κ w)) =
          some (.openedLin (mpGMWPairLinIn κ w) false))
      else okCom
    | .gate (.and w₁ w₂) =>
      if authGMWAllSyncVerified κ p j i .locAnd w &&
          authGMWAllSyncVerified κ p j i .cross w then
        let ra := pairReply hm i j hne
          (.queryAnd (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
            (mpGMWPairSlot κ w .locAnd))
        let rx := pairReply hm i j hne (.queryOpen (mpGMWPairLinCross κ w))
        let rm := mhReply mh i (.queryOpen j (mpGMWLinAnd κ w j))
        decide (ra = some (.andVerified (pairRoleOf j i) (mpGMWPairSlot κ w₁ .share)
            (mpGMWPairSlot κ w₂ .share) (mpGMWPairSlot κ w .locAnd))) &&
          decide (rx = some (.openedLin (mpGMWPairLinCross κ w) false)) &&
          decide (rm = some (.openedLin j (mpGMWLinAnd κ w j) false))
      else false
    | .gate _ =>
      match mpGMWGateOpen κ j w op with
      | some (ids, exp) => decide (mhReply mh i (.queryOpen j ids) = some (.openedLin j ids exp))
      | none => false

/-- Pure counterpart of `authGMWPartyCanFinalize`. -/
@[expose] def partyCanFinalizePure {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (p : AuthGMWPartyState n) (mh : MultiHComState n) (hm : PairMap n)
    (w : ℕ) (op : AuthGMWWireOp n) : Bool :=
  let sacOk := match op with | .gate (.and _ _) => authGMWAllSacVerified κ p w | _ => true
  if i ∈ C then true
  else if decide (w < c) && !p.aborted && !p.ready w && p.shareCommitted w && sacOk &&
      decide (p.wireCmd w = some op) then
    allPeers i fun j h => checkPeerWirePure κ i j h p mh hm w op
  else false

/-- Pure all-party readiness check of `finalizeWire`. -/
@[expose] def canFinalizePure {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (st : AuthGMWHybridState n) (mh : MultiHComState n) (hm : PairMap n)
    (w : ℕ) (op : AuthGMWWireOp n) : Bool :=
  (List.finRange n).foldl
    (fun ok i => ok && partyCanFinalizePure κ c C i (st.party i) mh hm w op) true

/-- Pure commitment-receipt guard for honest `syncChallenge`. -/
@[expose] def syncChalReady {n : ℕ} (κ : ℕ) (sk : AuthGMWSyncKey n)
    (hne : sk.verifier ≠ sk.sender) (mh : MultiHComState n) (hm : PairMap n) : Bool :=
  let md := mpGMWMultiSlot n κ sk.wire (sk.kind.multiSlot sk.verifier)
  let mm := mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)
  let pd := mpGMWPairSlot κ sk.wire sk.kind.pairSlot
  let pm := mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)
  decide (mhReply mh sk.verifier (.queryCommit sk.sender md) = some (.committed sk.sender md)) &&
    decide (mhReply mh sk.verifier (.queryCommit sk.sender mm) = some (.committed sk.sender mm)) &&
    decide (pairReply hm sk.verifier sk.sender hne (.queryCommit pd) = some (.committed pd)) &&
    decide (pairReply hm sk.verifier sk.sender hne (.queryCommit pm) = some (.committed pm))

/-- Pure opening-match guard for honest `syncVerify`. -/
@[expose] def syncVerReady {n : ℕ} (κ : ℕ) (sk : AuthGMWSyncKey n)
    (hne : sk.verifier ≠ sk.sender) (ch z : Bool) (mh : MultiHComState n)
    (hm : PairMap n) : Bool :=
  let mIds := mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch
  let pIds := mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch
  decide (mhReply mh sk.verifier (.queryOpen sk.sender mIds) =
      some (.openedLin sk.sender mIds z)) &&
    decide (pairReply hm sk.verifier sk.sender hne (.queryOpen pIds) =
      some (.openedLin pIds z))

/-- Set `ready w := true` for every honest party `i ∉ C`. -/
@[expose] def setReadyAll {n : ℕ} (C : Finset (Fin n)) (w : ℕ)
    (st : AuthGMWHybridState n) : AuthGMWHybridState n :=
  { st with party := fun i =>
      if i ∈ C then st.party i
      else { st.party i with ready := Function.update (st.party i).ready w true } }

/-- Set `aborted := true` for every honest party `i ∉ C`. -/
@[expose] def setAbortAll {n : ℕ} (C : Finset (Fin n))
    (st : AuthGMWHybridState n) : AuthGMWHybridState n :=
  { st with party := fun i =>
      if i ∈ C then st.party i else { st.party i with aborted := true } }

/-! ### Corrupt-only multiplicative errors and input extraction -/

/-- Canonical cross-term share assigned to corrupt party `k ∈ C` toward peer `j` when comparing
`z` against an exact product sharing of `x` and `y`. -/
@[expose] def corruptExpectedCross {n : ℕ} (C : Finset (Fin n)) (x y : Fin n → Bool)
    (hm : PairMap n) (m1 m2 : ℕ) (k j : Fin n) : Bool :=
  if h : k ≠ j then
    if j ∈ C then if k < j then (x k && y j) ^^ (y k && x j) else false
    else pairMulShare hm k j h m1 ^^ pairMulShare hm k j h m2
  else false

/-- Additive multiplicative error `⊕_i z_i ^^ (⊕_i x_i && ⊕_i y_i)` computed purely from corrupt
parties' committed shares `x, y, z` and corrupt-side `fHComMul` shares at `(m1, m2)`. -/
@[expose] def corruptMulDelta {n : ℕ} (C : Finset (Fin n)) (x y z : Fin n → Bool)
    (hm : PairMap n) (m1 m2 : ℕ) : Bool :=
  ((List.finRange n).filter (· ∈ C)).foldl (fun acc k =>
    acc ^^ (z k ^^ ((x k && y k) ^^ xorPeers k (corruptExpectedCross C x y hm m1 m2 k)))) false

/-- Corrupt-only multiplicative error `Δz` on AND wire `w` with inputs `(w₁, w₂)`. -/
@[expose] def sacDeltaZ {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (mh : MultiHComState n)
    (hm : PairMap n) (w w₁ w₂ : ℕ) : Bool :=
  corruptMulDelta C
    (fun k => mhBit mh k (mpGMWMultiSlot n κ w₁ .share))
    (fun k => mhBit mh k (mpGMWMultiSlot n κ w₂ .share))
    (fun k => mhBit mh k (mpGMWMultiSlot n κ w .share))
    hm (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)

/-- Corrupt-only multiplicative error `Δc_t` on sacrifice round `(w, t)` with second input `w₂`. -/
@[expose] def sacDeltaC {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (mh : MultiHComState n)
    (hm : PairMap n) (w w₂ t : ℕ) : Bool :=
  corruptMulDelta C
    (fun k => mhBit mh k (mpGMWMultiSlot n κ w (.sacMask t)))
    (fun k => mhBit mh k (mpGMWMultiSlot n κ w₂ .share))
    (fun k => mhBit mh k (mpGMWMultiSlot n κ w (.sacProd t)))
    hm (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t))

/-- Programmed `sacOpenV` opening bit for the honest pivot `h₀`. -/
@[expose] def pivotSacVVal {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (mh : MultiHComState n) (hm : PairMap n) (w w₁ w₂ t : ℕ) (e d : Bool) : Bool :=
  xorPeers h₀ (fun k => xorBits (mh.bank k).bits (mpGMWSacVIds n κ w w₂ t e d)) ^^
    sacDeltaC κ C mh hm w w₂ t ^^ (e && sacDeltaZ κ C mh hm w w₁ w₂)

/-- Extracted input bit of a corrupted `owner ∈ C` on wire `w`, combining the pivot's `0 × 0` mask
from `owner` with every other party's committed `fMultiHCom` share. -/
@[expose] def extractCorruptInput {n : ℕ} (κ : ℕ) (h₀ owner : Fin n)
    (mh : MultiHComState n) (hm : PairMap n) (w : ℕ) : Bool :=
  let r0 := if h : owner ≠ h₀ then pairMulShare hm owner h₀ h (mpGMWMulId κ w .input) else false
  r0 ^^ xorPeers h₀ (fun k => mhBit mh k (mpGMWMultiSlot n κ w .share))

/-- Ideal-functionality vote submitted on behalf of corrupt party `j ∈ C` at `finalizeWire`. -/
@[expose] def corruptWireVote {n : ℕ} (κ : ℕ) (h₀ j : Fin n) (mh : MultiHComState n)
    (hm : PairMap n) (w : ℕ) : AuthGMWWireOp n → AuthGMWInput n
  | .input owner =>
    .commitInput w owner (if j = owner then extractCorruptInput κ h₀ owner mh hm w else false)
  | .gate g => .gate w g

/-! ### Simulated pairwise `fHComMul` backdoor and routed handler -/

/-- Simulated pairwise `fHComMul` backdoor step on session `e`: defers the `unifBool` sample on
`.pad 1` when `pair0 e` is the honest pivot and both endpoints are honest, and otherwise samples
role `1`'s share `v` directly on both-honest `computeMul` (storing `(v ^^ (a && b), v)`). -/
@[expose] def simPairBackdoor {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (e : Fin (pairCount n))
    (q : HComMulBackdoor) (s : HComMulState) : ProbComp (HComMulBackR × HComMulState) :=
  match q with
  | .computeMul mId corruptShare =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      if slot.shares.isNone && !(slot.aborted 0 && slot.aborted 1) then
        match slot.req 0, slot.req 1 with
        | some sp0, some sp1 =>
          if sp0 = sp1 then
            match (s.hcomAnd.hcom.bank 0).bits sp0.idA, (s.hcomAnd.hcom.bank 1).bits sp0.idB with
            | some a, some b =>
              if s.corrupt = ∅ then
                if isPivot C (pair0 e) && isPad1MulId κ mId then
                  pure (.ack, s.setMul mId { slot with shares := some (false, false) })
                else do
                  let v ← unifBool
                  pure (.ack, s.setMul mId { slot with shares := some (v ^^ (a && b), v) })
              else
                pure (.ack, s.setMul mId
                  { slot with shares := some (s.corruptMulShares a b corruptShare) })
            | _, _ => pure (.ack, s)
          else pure (.ack, s)
        | _, _ => pure (.ack, s)
      else pure (.ack, s)
    else pure (.ack, s)
  | _ => s.stepBackdoor q

/-- Simulated routed query handler for pairwise `fHComMul` session `e`. -/
@[expose] def simPairRouted {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (e : Fin (pairCount n))
    (subQ : RoutedNetQ n HComMulInput HComMulBackdoor) (s : HComMulState) :
    ProbComp (RoutedNetR HComMulOutput HComMulBackR × HComMulState) :=
  match subQ with
  | .inl (i, x) =>
    if i ∈ C then
      match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
      | some role =>
        let res := s.stepInput role x
        pure (.inl res.1, res.2)
      | none => pure (.inl none, s)
    else pure (.inl none, s)
  | .inr bq => do
    let res ← simPairBackdoor κ C e bq s
    pure (.inr res.1, res.2)

/-! ### Ideal-oracle helpers and outer-network simulator transition -/

/-- Read `votes i` from an `AuthGMWBackR.wireStatus` reply. -/
@[expose] def wireVote {n : ℕ} (i : Fin n) : AuthGMWBackR n → Bool
  | .wireStatus votes _ _ => votes i
  | _ => false

/-- Read `votes i` from an `AuthGMWBackR.openStatus` reply. -/
@[expose] def openVote {n : ℕ} (i : Fin n) : AuthGMWBackR n → Bool
  | .openStatus votes _ _ => votes i
  | _ => false

/-- Submit a corrupted-party input `(i, x)` to `fAuthGMW n cap`. -/
@[expose] def qIdealParty {n : ℕ} (i : Fin n) (x : AuthGMWInput n) :
    ProbOracleComp (IdealNetSpec n) (Option AuthGMWOutput) := do
  let r ← queryNet (NetQ := RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (NetR := RoutedNetR AuthGMWOutput (AuthGMWBackR n)) (.inl (i, x))
  match r with
  | .inl out => pure out
  | .inr _ => pure none

/-- Submit a backdoor query `bq` to `fAuthGMW n cap`. -/
@[expose] def qIdealBack {n : ℕ} (bq : AuthGMWBackQ n) :
    ProbOracleComp (IdealNetSpec n) (AuthGMWBackR n) := do
  let r ← queryNet (NetQ := RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (NetR := RoutedNetR AuthGMWOutput (AuthGMWBackR n)) (.inr bq)
  match r with
  | .inr br => pure br
  | .inl _ => pure .ack

/-- Submit `f j` to `fAuthGMW` for every corrupted party `j ∈ C` in `List.finRange n` order. -/
@[expose] def forCorrupt {n : ℕ} (C : Finset (Fin n)) (f : Fin n → AuthGMWInput n) :
    ProbOracleComp (IdealNetSpec n) Unit :=
  (List.finRange n).foldlM (fun _ j =>
    if j ∈ C then do let _ ← qIdealParty j (f j); pure () else pure ()) ()

/-- Pure simulator state update for `startWire i w op` once `fAuthGMW` confirms `i`'s vote. -/
@[expose] def simStartWireBody {n : ℕ} (κ : ℕ) (i : Fin n) (w : ℕ) (op : AuthGMWWireOp n)
    (s : AuthGMWSimState n) : AuthGMWSimState n :=
  let p := s.st.party i
  let pBase := { p with
    wireCmd := Function.update p.wireCmd w (some op)
    started := Function.update p.started w true }
  match op with
  | .input owner =>
    if p.zeroCommitted then
      let req := HComMulInput.reqMul (mpGMWMulId κ w .input) (mpGMWSpecIn κ w)
      let hm' :=
        if hio : i = owner then applyPairPeers i (fun role _ => hmStep role req) s.hm
        else updPair i owner hio (fun role => hmStep role req) s.hm
      { s with st := s.st.updParty i pBase, hm := hm' }
    else s
  | .gate (.and w₁ w₂) =>
    let loc := p.share w₁ && p.share w₂
    let mh' := mhCommit s.mh i (mpGMWMultiSlot n κ w .locAnd) loc
    let hm' := applyPairPeers i (fun role _ h =>
      let h1 := hmStep role (.commit (mpGMWPairSlot κ w .locAnd) loc) h
      let h2 := hmSimProveAnd role (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
        (mpGMWPairSlot κ w .locAnd) h1
      let h3 := hmStep role (.reqMul (mpGMWMulId κ w .ab) (mpGMWSpecAB κ w w₁ w₂)) h2
      hmStep role (.reqMul (mpGMWMulId κ w .ba) (mpGMWSpecBA κ w w₁ w₂)) h3) s.hm
    { s with st := s.st.updParty i { pBase with locAnd := Function.update p.locAnd w loc }
             mh := mh', hm := hm' }
  | .gate g =>
    let sh := mpGMWLocalShare i p.share g
    let mh1 := mhCommit s.mh i (mpGMWMultiSlot n κ w .share) sh
    let hm' := applyPairPeers i
      (fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) sh)) s.hm
    let mh' := match mpGMWGateOpen κ i w (.gate g) with
      | some (ids, exp) => mhSetOpened mh1 i ids exp
      | none => mh1
    let p' := { pBase with
      shareCommitted := Function.update p.shareCommitted w true
      share := Function.update p.share w sh }
    { s with st := s.st.updParty i p', mh := mh', hm := hm' }

/-- Pure simulator state update for `finishInputShare i w` (honest `i`). -/
@[expose] def simFinishInput {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (s : AuthGMWSimState n) : AuthGMWSimState n :=
  let p := s.st.party i
  if decide (w < c) && !p.aborted && p.started w && !p.shareCommitted w then
    match p.wireCmd w with
    | some (.input owner) =>
      if hio : i = owner then
        match collectPeerMul s.hm i (mpGMWMulId κ w .input) with
        | some maskXor =>
          { s with
            st := authGMWUpdShare s.st i w maskXor
            mh := mhCommit s.mh i (mpGMWMultiSlot n κ w .share) maskXor
            hm := applyPairPeers i
              (fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) maskXor)) s.hm }
        | none => s
      else
        match authGMWExtractMulShare
            (pairReply s.hm i owner hio (.queryMul (mpGMWMulId κ w .input))) with
        | some r =>
          let hm1 := applyPairPeers i
            (fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) r)) s.hm
          let hm2 := updPair i owner hio
            (fun role h => hmSetOpened h role (mpGMWPairLinIn κ w) false) hm1
          { s with
            st := authGMWUpdShare s.st i w r
            mh := mhCommit s.mh i (mpGMWMultiSlot n κ w .share) r
            hm := hm2 }
        | none => s
    | _ => s
  else s

/-- Pure simulator state update for `finishAndShare i w` (honest `i`). -/
@[expose] def simFinishAnd {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (s : AuthGMWSimState n) : AuthGMWSimState n :=
  let p := s.st.party i
  if decide (w < c) && !p.aborted && p.started w && !p.shareCommitted w then
    match p.wireCmd w with
    | some (.gate (.and _ _)) =>
      let collected := collectPeerCross s.hm i (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)
      if collected.1 then
        let cross := collected.2
        let mh1 := mhCommitCrossAll κ w i cross s.mh
        let hm1 := applyPairPeers i (fun role j h =>
          hmSetOpened (hmStep role (.commit (mpGMWPairSlot κ w .cross) (cross j)) h)
            role (mpGMWPairLinCross κ w) false) s.hm
        let sh := p.locAnd w ^^ xorPeers i cross
        let mh2 := mhSetOpened (mhCommit mh1 i (mpGMWMultiSlot n κ w .share) sh)
          i (mpGMWLinAnd κ w i) false
        let hm2 := applyPairPeers i
          (fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) sh)) hm1
        let crossTbl := fun k : ℕ × Fin n => if k.1 = w then cross k.2 else p.crossShare k
        { s with
          st := s.st.updParty i { p with
            shareCommitted := Function.update p.shareCommitted w true
            share := Function.update p.share w sh
            crossShare := crossTbl }
          mh := mh2, hm := hm2 }
      else s
    | _ => s
  else s

/-- Pure body of `sacStart i w t` given sampled (or dummy) mask bit `a`. -/
@[expose] def simSacStartBody {n : ℕ} (κ : ℕ) (i : Fin n) (w w₂ t : ℕ) (a : Bool)
    (s : AuthGMWSimState n) : AuthGMWSimState n :=
  let p := s.st.party i
  let mh' := mhCommit s.mh i (mpGMWMultiSlot n κ w (.sacMask t)) a
  let hm' := applyPairPeers i (fun role _ h =>
    let h1 := hmStep role (.commit (mpGMWPairSlot κ w (.sacMask t)) a) h
    let h2 := hmStep role (.reqMul (mpGMWMulId κ w (.sacAY t)) (mpGMWSpecSacAY κ w w₂ t)) h1
    hmStep role (.reqMul (mpGMWMulId κ w (.sacYA t)) (mpGMWSpecSacYA κ w w₂ t)) h2) s.hm
  { s with
    st := s.st.updParty i { p with
      sacStarted := Function.update p.sacStarted (w, t) true
      sacMask := Function.update p.sacMask (w, t) a }
    mh := mh', hm := hm' }

/-- Simulator handler for `sacStart`, `sacFinishProd`, `sacCommitCoin`, `sacOpenCoin`, `sacOpenD`,
`sacOpenV`, and `sacVerify` (honest caller `i`). -/
@[expose] def simSac {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (s : AuthGMWSimState n) : ProbOracleComp (IdealNetSpec n) (AuthGMWSimState n) :=
  match q with
  | .sacStart i w t =>
    let p := s.st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.started w &&
        !p.sacStarted (w, t) then
      match p.wireCmd w with
      | some (.gate (.and _ w₂)) =>
        if isPivot C i then pure (simSacStartBody κ i w w₂ t false s)
        else do
          let a ← ProbOracleComp.sample unifBool
          pure (simSacStartBody κ i w w₂ t a s)
      | _ => pure s
    else pure s
  | .sacFinishProd i w t =>
    let p := s.st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.sacStarted (w, t) &&
        !p.sacProdCommitted (w, t) then
      match p.wireCmd w with
      | some (.gate (.and _ w₂)) =>
        match collectPeerMulPairXor s.hm i
            (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) with
        | some crossXor =>
          let cProd := (p.sacMask (w, t) && p.share w₂) ^^ crossXor
          pure { s with
            st := s.st.updParty i { p with
              sacProdCommitted := Function.update p.sacProdCommitted (w, t) true
              sacProd := Function.update p.sacProd (w, t) cProd }
            mh := mhCommit s.mh i (mpGMWMultiSlot n κ w (.sacProd t)) cProd }
        | none => pure s
      | _ => pure s
    else pure s
  | .sacCommitCoin i w t =>
    let p := s.st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.shareCommitted w &&
        p.sacProdCommitted (w, t) && !p.sacCoinCommitted (w, t) then
      match p.wireCmd w with
      | some (.gate (.and _ _)) =>
        if sacCommitCoinOk κ w t i p s.mh then
          let mk := fun eBit => { s with
            st := s.st.updParty i { p with
              sacCoinCommitted := Function.update p.sacCoinCommitted (w, t) true
              sacCoinBit := Function.update p.sacCoinBit (w, t) eBit }
            mh := mhCommit s.mh i (mpGMWMultiSlot n κ w (.sacCoin t)) eBit }
          if isPivot C i then pure (mk false)
          else do
            let eBit ← ProbOracleComp.sample unifBool
            pure (mk eBit)
        else pure s
      | _ => pure s
    else pure s
  | .sacOpenCoin i w t =>
    let p := s.st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.sacCoinCommitted (w, t) &&
        !p.sacCoinOpened (w, t) && sacOpenCoinOk κ w t i s.mh then
      if isPivot C i then do
        let eBit ← ProbOracleComp.sample unifBool
        pure { s with
          st := s.st.updParty i { p with
            sacCoinOpened := Function.update p.sacCoinOpened (w, t) true
            sacCoinBit := Function.update p.sacCoinBit (w, t) eBit }
          mh := mhSetOpened s.mh i (mpGMWSacCoinIds n κ w t) eBit }
      else
        pure { s with
          st := s.st.updParty i { p with
            sacCoinOpened := Function.update p.sacCoinOpened (w, t) true }
          mh := mhSetOpened s.mh i (mpGMWSacCoinIds n κ w t) (p.sacCoinBit (w, t)) }
    else pure s
  | .sacOpenD i w t =>
    let p := s.st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.sacCoinOpened (w, t) &&
        !p.sacDOpened (w, t) then
      match p.wireCmd w with
      | some (.gate (.and w₁ _)) =>
        match collectPeerMHOpen s.mh i (mpGMWSacCoinIds n κ w t) with
        | some peerE =>
          let e := p.sacCoinBit (w, t) ^^ peerE
          let st' := s.st.updParty i { p with
            sacDOpened := Function.update p.sacDOpened (w, t) true
            sacCoinVal := Function.update p.sacCoinVal (w, t) e }
          if isPivot C i then do
            let d0 ← ProbOracleComp.sample unifBool
            pure { s with
              st := st'
              mh := mhSetOpened s.mh i (mpGMWSacDIds n κ w w₁ t e) d0
              pivotSacD := Function.update s.pivotSacD (w, t) d0 }
          else
            let di := p.sacMask (w, t) ^^ (e && p.share w₁)
            pure { s with st := st', mh := mhSetOpened s.mh i (mpGMWSacDIds n κ w w₁ t e) di }
        | none => pure s
      | _ => pure s
    else pure s
  | .sacOpenV i w t =>
    let p := s.st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.sacDOpened (w, t) &&
        !p.sacVOpened (w, t) then
      match p.wireCmd w with
      | some (.gate (.and w₁ w₂)) =>
        let e := p.sacCoinVal (w, t)
        match collectPeerMHOpen s.mh i (mpGMWSacDIds n κ w w₁ t e) with
        | some peerD =>
          if isPivot C i then
            let d := s.pivotSacD (w, t) ^^ peerD
            let v0 := pivotSacVVal κ C i s.mh s.hm w w₁ w₂ t e d
            pure { s with
              st := s.st.updParty i { p with
                sacVOpened := Function.update p.sacVOpened (w, t) true
                sacDVal := Function.update p.sacDVal (w, t) d }
              mh := mhSetOpened s.mh i (mpGMWSacVIds n κ w w₂ t e d) v0
              pivotSacV := Function.update s.pivotSacV (w, t) v0 }
          else
            let d := p.sacMask (w, t) ^^ (e && p.share w₁) ^^ peerD
            let vi := p.sacProd (w, t) ^^ (e && p.share w) ^^ (d && p.share w₂)
            pure { s with
              st := s.st.updParty i { p with
                sacVOpened := Function.update p.sacVOpened (w, t) true
                sacDVal := Function.update p.sacDVal (w, t) d }
              mh := mhSetOpened s.mh i (mpGMWSacVIds n κ w w₂ t e d) vi }
        | none => pure s
      | _ => pure s
    else pure s
  | .sacVerify i w t =>
    let p := s.st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.sacVOpened (w, t) &&
        !p.sacVerified (w, t) then
      match p.wireCmd w with
      | some (.gate (.and _ w₂)) =>
        let e := p.sacCoinVal (w, t)
        let d := p.sacDVal (w, t)
        match collectPeerMHOpen s.mh i (mpGMWSacVIds n κ w w₂ t e d) with
        | some peerV =>
          let vSelf :=
            if isPivot C i then s.pivotSacV (w, t)
            else p.sacProd (w, t) ^^ (e && p.share w) ^^ (d && p.share w₂)
          if !(vSelf ^^ peerV) then
            pure { s with st := s.st.updParty i { p with
              sacVerified := Function.update p.sacVerified (w, t) true } }
          else pure s
        | none => pure s
      | _ => pure s
    else pure s
  | _ => pure s

/-- Pure body of `syncCommitMask sk` given sampled (or dummy) mask bit `r`. -/
@[expose] def simSyncCommitBody {n : ℕ} (κ : ℕ) (sk : AuthGMWSyncKey n)
    (hne : sk.sender ≠ sk.verifier) (r : Bool) (s : AuthGMWSimState n) : AuthGMWSimState n :=
  let p := s.st.party sk.sender
  { s with
    st := s.st.updParty sk.sender { p with
      syncMaskCommitted := Function.update p.syncMaskCommitted sk true
      syncMaskBit := Function.update p.syncMaskBit sk r }
    mh := mhCommit s.mh sk.sender
      (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)) r
    hm := updPair sk.sender sk.verifier hne
      (fun role => hmStep role (.commit (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) r))
      s.hm }

/-- Pure body of honest `syncRespond sk` given challenge `ch` and response `z`. -/
@[expose] def simSyncRespondBody {n : ℕ} (κ : ℕ) (sk : AuthGMWSyncKey n)
    (hne : sk.sender ≠ sk.verifier) (ch z : Bool) (s : AuthGMWSimState n) : AuthGMWSimState n :=
  { s with
    st := authGMWUpdSyncResp s.st sk z
    mh := mhSetOpened s.mh sk.sender
      (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch) z
    hm := updPair sk.sender sk.verifier hne
      (fun role h => hmSetOpened h role
        (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch) z) s.hm }

/-- Simulator handler for cross-functionality sync branches. -/
@[expose] def simSync {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (s : AuthGMWSimState n) :
    ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimState n) :=
  match q with
  | .syncCommitMask sk =>
    if hne : sk.sender ≠ sk.verifier then
      let p := s.st.party sk.sender
      if sk.sender ∉ C && sk.valid κ c && authGMWSyncSlotReady p sk.wire sk.kind &&
          !p.syncMaskCommitted sk then
        if isPivot C sk.sender then pure (.ack, simSyncCommitBody κ sk hne false s)
        else do
          let r ← ProbOracleComp.sample unifBool
          pure (.ack, simSyncCommitBody κ sk hne r s)
      else pure (.ack, s)
    else pure (.ack, s)
  | .syncChallenge sk cCorrupt =>
    if hne : sk.verifier ≠ sk.sender then
      if sk.valid κ c && (s.st.pub.syncChallenge sk).isNone then
        if sk.verifier ∈ C then
          pure (.pubBit (some cCorrupt), { s with st := authGMWUpdSyncCh s.st sk cCorrupt })
        else if syncChalReady κ sk hne s.mh s.hm then do
          let ch ← ProbOracleComp.sample unifBool
          pure (.pubBit (some ch), { s with st := authGMWUpdSyncCh s.st sk ch })
        else pure (.pubBit none, s)
      else pure (.pubBit (s.st.pub.syncChallenge sk), s)
    else pure (.pubBit none, s)
  | .syncRespond sk zCorrupt =>
    if hne : sk.sender ≠ sk.verifier then
      if sk.valid κ c && (s.st.pub.syncResponse sk).isNone then
        match s.st.pub.syncChallenge sk with
        | some ch =>
          if sk.sender ∈ C then
            pure (.pubBit (some zCorrupt), { s with st := authGMWUpdSyncResp s.st sk zCorrupt })
          else
            let p := s.st.party sk.sender
            if authGMWSyncSlotReady p sk.wire sk.kind && p.syncMaskCommitted sk then
              if isPivot C sk.sender then do
                let z ← ProbOracleComp.sample unifBool
                pure (.pubBit (some z), simSyncRespondBody κ sk hne ch z s)
              else
                let z := p.syncMaskBit sk ^^
                  (ch && authGMWSyncLocalBit p sk.wire sk.verifier sk.kind)
                pure (.pubBit (some z), simSyncRespondBody κ sk hne ch z s)
            else pure (.pubBit none, s)
        | none => pure (.pubBit none, s)
      else pure (.pubBit (s.st.pub.syncResponse sk), s)
    else pure (.pubBit none, s)
  | .syncVerify sk =>
    if hne : sk.verifier ≠ sk.sender then
      let p := s.st.party sk.verifier
      if sk.verifier ∉ C && sk.valid κ c && !p.syncVerified sk then
        match s.st.pub.syncChallenge sk, s.st.pub.syncResponse sk with
        | some ch, some z =>
          if syncVerReady κ sk hne ch z s.mh s.hm then
            let p' := { p with syncVerified := Function.update p.syncVerified sk true }
            pure (.ack, { s with st := s.st.updParty sk.verifier p' })
          else pure (.ack, s)
        | _, _ => pure (.ack, s)
      else pure (.ack, s)
    else pure (.ack, s)
  | _ => pure (.ack, s)

/-- Pure body of `sendOpen sender w r` recording padded opening bit `d`. -/
@[expose] def simSendOpenBody {n : ℕ} (κ : ℕ) (sender r : Fin n) (hne : sender ≠ r)
    (w : ℕ) (d : Bool) (s : AuthGMWSimState n) : AuthGMWSimState n :=
  let p := s.st.party sender
  let rRole := pairRoleOf r sender
  { s with
    st := s.st.updParty sender { p with openSent := Function.update p.openSent (w, r) true }
    hm := updPair sender r hne
      (fun role h => hmSetOpened h role (mpGMWPairLinOpen κ w rRole) d) s.hm }

/-- Simulator handler for `startOpen`, `sendOpen`, and `finalizeOpen`. -/
@[expose] def simOpen {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (s : AuthGMWSimState n) : ProbOracleComp (IdealNetSpec n) (AuthGMWSimState n) :=
  match q with
  | .startOpen i w r =>
    if i ∈ C then pure s
    else
      let p := s.st.party i
      if decide (w < c) && !p.aborted && p.ready w && p.zeroCommitted &&
          !p.openStarted (w, r) then do
        let br ← qIdealBack (.queryOpen w r)
        if openVote i br then
          let st' := s.st.updParty i
            { p with openStarted := Function.update p.openStarted (w, r) true }
          let hm' :=
            if hir : i = r then
              applyPairPeers i (fun role j =>
                let rRole := pairRoleOf r j
                hmStep role (.reqMul (mpGMWMulId κ w (.pad rRole)) (mpGMWSpecPad κ w rRole))) s.hm
            else
              let rRole := pairRoleOf r i
              updPair i r hir (fun role =>
                hmStep role (.reqMul (mpGMWMulId κ w (.pad rRole)) (mpGMWSpecPad κ w rRole))) s.hm
          pure { s with st := st', hm := hm' }
        else pure s
      else pure s
  | .sendOpen sender w r =>
    if hne : sender ≠ r then
      if sender ∈ C then pure s
      else
        let p := s.st.party sender
        if decide (w < c) && !p.aborted && p.openStarted (w, r) && !p.openSent (w, r) &&
            authGMWAllOpenStarted C s.st w r then
          let rRole := pairRoleOf r sender
          match authGMWExtractMulShare
              (pairReply s.hm sender r hne (.queryMul (mpGMWMulId κ w (.pad rRole)))) with
          | some pad =>
            if isPivot C sender then
              if r ∈ C then do
                forCorrupt C fun _ => .openTo w r
                let _ ← qIdealBack (.deliverOpen w r)
                let out ← qIdealParty r (.queryOpen w)
                let v := match out with | some (.opened b) => b | _ => false
                let sh0 := v ^^ xorPeers sender
                  (fun k => mhBit s.mh k (mpGMWMultiSlot n κ w .share))
                let rPad := pairMulShare s.hm r sender hne.symm (mpGMWMulId κ w (.pad rRole))
                pure (simSendOpenBody κ sender r hne w (sh0 ^^ rPad) s)
              else do
                let d ← ProbOracleComp.sample unifBool
                pure { simSendOpenBody κ sender r hne w d s with
                  pivotOpenD := Function.update s.pivotOpenD (w, r) d }
            else
              pure (simSendOpenBody κ sender r hne w (p.share w ^^ pad) s)
          | none => pure s
        else pure s
    else pure s
  | .finalizeOpen w r =>
    if r ∈ C then pure s
    else
      let p := s.st.party r
      if decide (w < c) && !p.aborted && p.openStarted (w, r) && (p.opened w).isNone then
        match collectPeerOpen κ w s.hm r with
        | some _ => do
          forCorrupt C fun _ => .openTo w r
          let _ ← qIdealBack (.deliverOpen w r)
          let p' := { p with opened := Function.update p.opened w (some false) }
          pure { s with st := s.st.updParty r p' }
        | none => pure s
      else pure s
  | _ => pure s

/-- Outer-network handler of `authGMWSim n cap`. -/
@[expose] def simNet {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (s : AuthGMWSimState n) :
    ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimState n) :=
  match q with
  | .initZero i =>
    if i ∈ C then pure (.ack, s)
    else
      let p := s.st.party i
      if !p.zeroCommitted then
        pure (.ack, { s with
          st := s.st.updParty i { p with zeroCommitted := true }
          hm := applyPairPeers i
            (fun role _ => hmStep role (.commit mpGMWPairZero false)) s.hm })
      else pure (.ack, s)
  | .startWire i w op =>
    if i ∈ C then pure (.ack, s)
    else
      let p := s.st.party i
      if decide (w < c) && !p.aborted && !p.started w && op.deps.all p.ready then do
        let br ← qIdealBack (.queryWire w op)
        pure (.ack, if wireVote i br then simStartWireBody κ i w op s else s)
      else pure (.ack, s)
  | .finishInputShare i w =>
    pure (.ack, if i ∈ C then s else simFinishInput κ c i w s)
  | .finishAndShare i w =>
    pure (.ack, if i ∈ C then s else simFinishAnd κ c i w s)
  | .sacStart i _ _ | .sacFinishProd i _ _ | .sacCommitCoin i _ _ | .sacOpenCoin i _ _
  | .sacOpenD i _ _ | .sacOpenV i _ _ | .sacVerify i _ _ =>
    if i ∈ C then pure (.ack, s)
    else (fun s' => (.ack, s')) <$> simSac κ c C q s
  | .syncCommitMask _ | .syncChallenge _ _ | .syncRespond _ _ | .syncVerify _ =>
    simSync κ c C q s
  | .finalizeWire w op =>
    match pivot? C with
    | none => pure (.ack, s)
    | some h₀ =>
      if canFinalizePure κ c C s.st s.mh s.hm w op then do
        forCorrupt C fun j => corruptWireVote κ h₀ j s.mh s.hm w op
        let _ ← qIdealBack (.deliverWire w op)
        pure (.ack, { s with st := setReadyAll C w s.st })
      else pure (.ack, s)
  | .startOpen _ _ _ | .sendOpen _ _ _ | .finalizeOpen _ _ =>
    (fun s' => (.ack, s')) <$> simOpen κ c C q s
  | .abort =>
    if (pivot? C).isNone then pure (.ack, s)
    else do
      let _ ← qIdealBack .abort
      pure (.ack, { s with st := setAbortAll C s.st })

/-- Simulated subroutine query handler for session `j : Fin (pairCount n + 1)`. -/
@[expose] def simSub {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) :
    (j : Fin (pairCount n + 1)) →
      RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j) →
      AuthGMWSimState n →
      ProbOracleComp (IdealNetSpec n) (AuthGMWRealR n × AuthGMWSimState n) :=
  Fin.cases
    (fun subQ s =>
      let res := routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ s.mh
      pure (.inr (.inr ⟨0, res.1⟩), { s with mh := res.2 }))
    (fun e subQ s => do
      let res ← ProbOracleComp.sample (simPairRouted κ C e subQ (s.hm e))
      pure (.inr (.inr ⟨e.succ, res.1⟩), { s with hm := Function.update s.hm e res.2 }))

end AuthGMWSim

/-- Straight-line dummy-adversary UC simulator for `authGMWProtocol n cap` against
`fAuthGMW n cap`. -/
@[expose] def authGMWSim (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (AuthGMWRealQ n) (AuthGMWRealR n) := fun κ C => {
  State := AuthGMWSimState n
  init := pure (AuthGMWSim.initState n κ (cap κ) C)
  handle
    | .inl _ => fun s => pure (.inl none, s)
    | .inr (.outer q) => fun s =>
      (fun res => (.inr (.inl res.1), res.2)) <$> AuthGMWSim.simNet κ (cap κ) C q s
    | .inr (.sub j subQ) => AuthGMWSim.simSub κ C j subQ }

/-! ### Explicit call-budget bound (`n + 2`) -/

section Budget

open AuthGMWSim

private theorem qb_qIdealParty {n : ℕ} (i : Fin n) (x : AuthGMWInput n) :
    OracleComp.IsQueryBounded (qIdealParty i x) 1 :=
  ((OracleComp.IsCostBounded.query (spec := probOracleSpec (IdealNetSpec n))
    (cost := fun _ => 1) (Sum.inr (.inl (i, x)))).bind (m := 0) fun r => by
      cases r <;> exact .pure _ 0).mono (by omega)

private theorem qb_qIdealBack {n : ℕ} (bq : AuthGMWBackQ n) :
    OracleComp.IsQueryBounded (qIdealBack bq) 1 :=
  ((OracleComp.IsCostBounded.query (spec := probOracleSpec (IdealNetSpec n))
    (cost := fun _ => 1) (Sum.inr (.inr bq))).bind (m := 0) fun r => by
      cases r <;> exact .pure _ 0).mono (by omega)

private theorem qb_forCorrupt {n : ℕ} (C : Finset (Fin n)) (f : Fin n → AuthGMWInput n) :
    OracleComp.IsQueryBounded (forCorrupt C f) n := by
  have haux : ∀ l : List (Fin n), OracleComp.IsQueryBounded
      (l.foldlM (fun _ j =>
        if j ∈ C then do let _ ← qIdealParty j (f j); pure () else pure ()) ()) l.length := by
    intro l
    induction l with
    | nil => exact .pure _ 0
    | cons j rest ih =>
      simp only [List.foldlM_cons, List.length_cons]
      have hstep : OracleComp.IsQueryBounded
          (if j ∈ C then do let _ ← qIdealParty j (f j); pure () else pure ()) 1 := by
        split_ifs
        · exact (qb_qIdealParty j (f j)).bind_pure
        · exact .pure _ 1
      exact (hstep.bind fun _ => ih).mono (by omega)
  simpa only [forCorrupt, List.length_finRange] using haux (List.finRange n)

private theorem qb_sample_bool {n : ℕ} {α : Type} (f : Bool → α) :
    OracleComp.IsQueryBounded
      (spec := probOracleSpec (IdealNetSpec n))
      (ProbOracleComp.sample unifBool >>= fun b => pure (f b)) 1 :=
  (Machine.isQueryBounded_sample unifBool_isQueryBounded).bind_pure

private theorem qb_simSac {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (s : AuthGMWSimState n) :
    OracleComp.IsQueryBounded (simSac κ c C q s) 1 := by
  cases q <;> dsimp only [simSac]
  all_goals repeat' (first
    | exact .pure _ 1
    | exact qb_sample_bool _
    | split)

private theorem qb_simSync {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (s : AuthGMWSimState n) :
    OracleComp.IsQueryBounded (simSync κ c C q s) 1 := by
  cases q <;> dsimp only [simSync]
  all_goals repeat' (first
    | exact .pure _ 1
    | exact qb_sample_bool _
    | split)

private theorem qb_simOpen {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (s : AuthGMWSimState n) :
    OracleComp.IsQueryBounded (simOpen κ c C q s) (n + 2) := by
  cases q <;> dsimp only [simOpen]
  all_goals repeat' (first
    | exact .pure _ _
    | exact (qb_sample_bool _).mono (by omega)
    | exact ((qb_qIdealBack _).bind (m := 0) fun _ => by split <;> exact .pure _ 0).mono (by omega)
    | exact ((qb_forCorrupt C _).bind (m := 1) fun _ =>
        (qb_qIdealBack _).bind_pure).mono (by omega)
    | exact ((qb_forCorrupt C _).bind (m := 2) fun _ =>
        ((qb_qIdealBack _).bind (m := 1) fun _ =>
          (qb_qIdealParty _ _).bind_pure).mono (by omega)).mono (by omega)
    | split)

private theorem qb_simNet {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (s : AuthGMWSimState n) :
    OracleComp.IsQueryBounded (simNet κ c C q s) (authGMWSimBudget n) := by
  unfold authGMWSimBudget
  cases q <;> dsimp only [simNet]
  all_goals repeat' (first
    | exact .pure _ _
    | exact (qb_qIdealBack _).bind_pure.mono (by omega)
    | exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (qb_simSac κ c C _ s)).mono (by omega)
    | exact (qb_simSync κ c C _ s).mono (show 1 ≤ n + 2 by omega)
    | exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (qb_simOpen κ c C _ s)
    | exact ((qb_forCorrupt C _).bind (m := 1) fun _ =>
        (qb_qIdealBack _).bind_pure).mono (by omega)
    | split)

private theorem qb_simPairBackdoor {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (e : Fin (pairCount n))
    (q : HComMulBackdoor) (s : HComMulState) :
    OracleComp.IsQueryBounded (simPairBackdoor κ C e q s) 1 := by
  cases q with
  | computeMul mId cs =>
    dsimp only [simPairBackdoor]
    repeat' (first
      | exact .pure _ 1
      | exact unifBool_isQueryBounded.bind_pure
      | split)
  | hcomAnd _ => exact .pure _ 1
  | queryMul _ | abortMul _ _ =>
    dsimp only [simPairBackdoor, HComMulState.stepBackdoor]
    split_ifs <;> exact .pure _ 1
  | commitMulOut _ _ | deliverMul _ _ =>
    dsimp only [simPairBackdoor, HComMulState.stepBackdoor]
    repeat' (first | exact .pure _ 1 | split)

private theorem qb_simSub {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (j : Fin (pairCount n + 1))
    (subQ : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j)) (s : AuthGMWSimState n) :
    OracleComp.IsQueryBounded (simSub κ C j subQ s) 1 := by
  refine Fin.cases (fun _ => .pure _ 1) (fun e subQ => ?_) j subQ
  have hr : OracleComp.IsQueryBounded (simPairRouted κ C e subQ (s.hm e)) 1 := by
    rcases subQ with ⟨i, x⟩ | bq
    · dsimp only [simPairRouted]
      repeat' (first | exact .pure _ 1 | split)
    · exact (qb_simPairBackdoor κ C e bq (s.hm e)).bind_pure
  exact (Machine.isQueryBounded_sample hr).bind_pure

end Budget

/-- `authGMWSim n cap` has constant-in-`κ` polynomial call budget `authGMWSimBudget n` (`n + 2`). -/
theorem authGMWSim_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    (authGMWSim n cap).PolyBounded (Polynomial.C (authGMWSimBudget n)) := fun κ C => by
  rw [Polynomial.eval_C]
  refine ⟨.pure _ (authGMWSimBudget n), fun q s => ?_⟩
  rcases q with _ | (nq | ⟨j, subQ⟩)
  · exact .pure _ _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (qb_simNet κ (cap κ) C nq s)
  · exact (qb_simSub κ C j subQ s).mono (by unfold authGMWSimBudget; omega)

/-! ### Closed single-step evaluation laws for the ideal execution machine -/

namespace AuthGMWSim

/-- Evaluate a simulator `IdealNetSpec n` computation against `fAuthGMW n cap` from `sF`. -/
@[expose] noncomputable def simRun {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n)) {α : Type}
    (prog : ProbOracleComp (IdealNetSpec n) α) (sF : AuthGMWState n) :
    PMF (α × AuthGMWState n) :=
  ProbOracleComp.runWith (idealNetOracle (fAuthGMW n cap) C) prog sF

/-- Pure return law for `simRun`. -/
theorem simRun_pure {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n)) {α : Type} (a : α)
    (sF : AuthGMWState n) : simRun cap C (pure a) sF = PMF.pure (a, sF) :=
  ProbOracleComp.runWith_pure _ a sF

/-- Bind law for `simRun`. -/
theorem simRun_bind {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n)) {α β : Type}
    (p : ProbOracleComp (IdealNetSpec n) α) (k : α → ProbOracleComp (IdealNetSpec n) β)
    (sF : AuthGMWState n) :
    simRun cap C (p >>= k) sF = (simRun cap C p sF).bind fun y => simRun cap C (k y.1) y.2 :=
  ProbOracleComp.runWith_bind _ p k sF

/-- Map law for `simRun`. -/
theorem simRun_map {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n)) {α β : Type}
    (f : α → β) (p : ProbOracleComp (IdealNetSpec n) α) (sF : AuthGMWState n) :
    simRun cap C (f <$> p) sF = (simRun cap C p sF).map fun y => (f y.1, y.2) :=
  ProbOracleComp.runWith_map _ f p sF

/-- Private-sample law for `simRun`. -/
theorem simRun_sample {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n)) {α : Type}
    (p : ProbComp α) (sF : AuthGMWState n) :
    simRun cap C (ProbOracleComp.sample p) sF = p.eval.map fun a => (a, sF) :=
  ProbOracleComp.runWith_sample _ p sF

/-- Corrupted-party query law for `simRun`. -/
theorem simRun_party_mem {n : ℕ} (cap : ℕ → ℕ) {C : Finset (Fin n)} {i : Fin n} (hi : i ∈ C)
    (x : AuthGMWInput n) (sF : AuthGMWState n) :
    simRun cap C (qIdealParty i x) sF = PMF.pure (sF.onInput i x) := by
  simp only [simRun, qIdealParty, queryNet, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, idealNetOracle_inl, hi, ↓reduceIte, fAuthGMW, StateT.run,
    ProbOracleComp.runWith_pure, pmf_norm]

/-- Backdoor query law for `simRun`. -/
theorem simRun_back {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n)) (bq : AuthGMWBackQ n)
    (sF : AuthGMWState n) :
    simRun cap C (qIdealBack bq) sF = PMF.pure (sF.onBackdoor bq) := by
  simp only [simRun, qIdealBack, queryNet, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, idealNetOracle_inr, fAuthGMW, StateT.run,
    ProbOracleComp.runWith_pure, pmf_norm]

/-- Pure state from applying `f j` on `fAuthGMW` for every `j ∈ C` in `List.finRange n`. -/
@[expose] def applyCorruptInputs {n : ℕ} (C : Finset (Fin n)) (f : Fin n → AuthGMWInput n)
    (sF : AuthGMWState n) : AuthGMWState n :=
  (List.finRange n).foldl (fun acc j => if j ∈ C then (acc.onInput j (f j)).2 else acc) sF

private theorem simRun_forCorrupt_list {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (f : Fin n → AuthGMWInput n) (l : List (Fin n)) (sF : AuthGMWState n) :
    simRun cap C (l.foldlM (fun _ j =>
      if j ∈ C then do let _ ← qIdealParty j (f j); pure () else pure ()) ()) sF =
      PMF.pure ((), l.foldl (fun acc j => if j ∈ C then (acc.onInput j (f j)).2 else acc) sF) := by
  induction l generalizing sF with
  | nil => exact simRun_pure cap C () sF
  | cons j rest ih =>
    simp only [List.foldlM_cons, List.foldl_cons, simRun_bind]
    by_cases hj : j ∈ C
    · simp only [hj, ↓reduceIte, simRun_bind, simRun_party_mem cap hj, PMF.pure_bind,
        simRun_pure, ih]
    · simp only [hj, ↓reduceIte, simRun_pure, PMF.pure_bind, ih]

/-- `forCorrupt` evaluates deterministically to `applyCorruptInputs`. -/
theorem simRun_forCorrupt {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (f : Fin n → AuthGMWInput n) (sF : AuthGMWState n) :
    simRun cap C (forCorrupt C f) sF = PMF.pure ((), applyCorruptInputs C f sF) :=
  simRun_forCorrupt_list cap C f (List.finRange n) sF

/-- Initial state distribution of the ideal execution machine. -/
theorem eval_ideal_init {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (execMachine (fAuthGMW n cap).toProtocol (authGMWSim n cap) κ C).init.eval =
      PMF.pure (initState n κ (cap κ) C, ({ cap := cap κ } : AuthGMWState n)) := by
  change ((pure ({ cap := cap κ } : AuthGMWState n) : ProbComp _) >>= fun sF =>
    (pure (initState n κ (cap κ) C) : ProbComp _) >>= fun sS => pure (sS, sF)).eval = _
  simp only [pure_bind, ProbComp.eval_pure]

/-- Closed evaluation of the ideal execution machine on a party-port input. -/
theorem closeEval_ideal_party {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : AuthGMWInput n) (s : AuthGMWSimState n) (sF : AuthGMWState n) :
    Machine.closeEval (((execMachine (fAuthGMW n cap).toProtocol (authGMWSim n cap) κ C).handle
        (.inl (i, x))).run (s, sF)) =
      if i ∈ C then PMF.pure (none, (s, sF))
      else PMF.pure ((sF.onInput i x).1, (s, (sF.onInput i x).2)) := by
  refine (closeEval_execMachine_ideal_inl (fAuthGMW n cap) (authGMWSim n cap) κ C i x
    (s, sF)).trans ?_
  by_cases hi : i ∈ C <;> uc_norm [hi, ↓reduceIte, fAuthGMW, StateT.run]

/-- Closed evaluation of the ideal execution machine on an adversary-routed party input. -/
theorem closeEval_ideal_routedParty {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : AuthGMWInput n) (s : AuthGMWSimState n) (sF : AuthGMWState n) :
    Machine.closeEval (((execMachine (fAuthGMW n cap).toProtocol (authGMWSim n cap) κ C).handle
        (.inr (.inl (i, x)))).run (s, sF)) =
      PMF.pure (.inl none, (s, sF)) :=
  (closeEval_execMachine_ideal_inr (fAuthGMW n cap) (authGMWSim n cap) κ C
    (.inl (i, x)) s sF).trans <|
  (congrArg (PMF.map _) (ProbOracleComp.runWith_pure _ ((.inl none : AuthGMWRealR n), s) sF)).trans
    (PMF.pure_map _ _)

/-- Closed evaluation of the ideal execution machine on a direct `fMultiHCom` subroutine query. -/
theorem closeEval_ideal_subNet_mh {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n))
    (s : AuthGMWSimState n) (sF : AuthGMWState n) :
    Machine.closeEval (((execMachine (fAuthGMW n cap).toProtocol (authGMWSim n cap) κ C).handle
        (.inr (.inr (.sub 0 subQ)))).run (s, sF)) =
      let res := routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ s.mh
      PMF.pure (.inr (.inr ⟨0, res.1⟩), ({ s with mh := res.2 }, sF)) :=
  (closeEval_execMachine_ideal_inr (fAuthGMW n cap) (authGMWSim n cap) κ C
    (.inr (.sub 0 subQ)) s sF).trans <|
  (congrArg (PMF.map _) (ProbOracleComp.runWith_pure _ _ sF)).trans (PMF.pure_map _ _)

/-- Closed evaluation of the ideal execution machine on a direct pairwise `fHComMul` query. -/
theorem closeEval_ideal_subNet_pair {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComMulInput HComMulBackdoor)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) :
    Machine.closeEval (((execMachine (fAuthGMW n cap).toProtocol (authGMWSim n cap) κ C).handle
        (.inr (.inr (.sub e.succ subQ)))).run (s, sF)) =
      (simPairRouted κ C e subQ (s.hm e)).eval.map fun res =>
        (.inr (.inr ⟨e.succ, res.1⟩), ({ s with hm := Function.update s.hm e res.2 }, sF)) := by
  refine (closeEval_execMachine_ideal_inr (fAuthGMW n cap) (authGMWSim n cap) κ C
    (.inr (.sub e.succ subQ)) s sF).trans ?_
  change PMF.map (fun x : (AuthGMWRealR n × AuthGMWSimState n) × AuthGMWState n =>
      (x.1.1, x.1.2, x.2))
    (simRun cap C
      (ProbOracleComp.sample (simPairRouted κ C e subQ (s.hm e)) >>= fun res =>
        pure (.inr (.inr ⟨e.succ, res.1⟩), { s with hm := Function.update s.hm e res.2 })) sF) = _
  rw [simRun_bind, simRun_sample, PMF.bind_map, PMF.map_bind]
  simp only [Function.comp_apply, simRun_pure, PMF.pure_map]
  rfl

/-- Closed evaluation of the ideal execution machine on an outer-network query `q`. -/
theorem closeEval_ideal_net {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : AuthGMWNetQ n) (s : AuthGMWSimState n) (sF : AuthGMWState n) :
    Machine.closeEval (((execMachine (fAuthGMW n cap).toProtocol (authGMWSim n cap) κ C).handle
        (.inr (.inr (.outer q)))).run (s, sF)) =
      (simRun cap C (simNet κ (cap κ) C q s) sF).map fun ((rep, s'), sF') =>
        (.inr (.inl rep), (s', sF')) :=
  (closeEval_execMachine_ideal_inr (fAuthGMW n cap) (authGMWSim n cap) κ C
    (.inr (.outer q)) s sF).trans <|
  (congrArg (PMF.map _) (ProbOracleComp.runWith_map _
    (fun res : AuthGMWNetR × AuthGMWSimState n => ((.inr (.inl res.1) : AuthGMWRealR n), res.2))
    (simNet κ (cap κ) C q s) sF)).trans (PMF.map_comp _ _ _)

end AuthGMWSim

end Cslib.Crypto.Protocols.UC

end
