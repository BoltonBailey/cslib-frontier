/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSim
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Ports
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.AndWordState

/-!
# Association-List Word State and Transitions for `hComMulSimWord`

Defines the word-state straight-line simulator `hComMulSimWord` counterpart of `hComMulSim`
(`HComMulSim.lean`, #1212), together with its internal association-list state
records, total `Decoder` codecs, and `List.range`-fold transition helpers under
`Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal`.

Three representation choices keep additive encoded-state growth and outgoing request cost
independent of both the current state and `PPTParam.replyBound` (even on arbitrary off-trace
decoded states):

1. **In-bounds `MulSpec` filtering (`reqGet`):** `initR` and `startOT1` store a `MulSpec` returned
   by `queryMul` only when `sp.inBounds c = true`, and `reqGet` filters lookups by `inBounds c`.
   Against `fHComMul cap` (and `fHComMulWord cap`), every recorded request satisfies `inBounds c`,
   so no reachable transition changes, while stored specs and outgoing `reqMul` queries stay bounded
   by `encNat c`.
2. **Split, width-normalized OT tables (`MulOTWordState`):** per-session `OTState (List Bool)`
   fields live in four separate prepend-only lists (`msgs`, `choice`, `deliv`, `abort`) without
   storing `msgLen`, and `MulOTWordState.get` normalizes sender messages through
   `fitOTMessages (mulOTLen κ)`. Updating one field never re-copies another field's payload, and
   `populateP1ChoicesWord` always copies width-`mulOTLen κ` vectors.
3. **Compact party-`0` OT marker and trailing `hcom`:** `hComMulSim` never reads `p0.bits` or
   `p1.bits` and only stores all-zero pairs in `p0.otData`, so `MulP0SimWord.otStarted` tracks only
   the started `(mId, j)` pairs. `hcom : HComAndWordState` is the trailing unframed field of
   `HComMulSimWordState`. Although `HComAndWordState.toHComAndState_andSlots` is already public,
   `andSlotIsIdle` and `andSlotIsVerified` inspect AND-slot status via
   `HComAndWordState.stepBackdoor` on scratch copies as a polytime-reuse convenience without
   modifying `AndWordState.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComMulSimWord`: word-state straight-line simulator counterpart of
  `hComMulSim`.
* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.HComMulSimWordState`,
  `encHComMulSimWordState`, `hcomMulSimWordStateDecoder`, `simHandleWord`: internal word state,
  binary framing codec, and single-activation handler consumed by `HComMulSimWord.EquivCore` and
  follow-up equivalence and strict-PPT modules (#1212).

## Scope and guarantees

All definitions operate inside the two-party static-corruption pull-based word-port UC model
(`WordInterface.lean` and `PPT.lean`); no equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

open Turing.MultiTapeTM Cslib.BitString

/-! ### Word-state records and total decoders -/

/-- Cached `(es, ys, as)` triple opened by simulated honest party `0` in a linear check. -/
structure ChalTriple : Type where
  /-- Challenge bit vector. -/
  es : List Bool
  /-- Opened `y` bit vector. -/
  ys : List Bool
  /-- Opened `A` bit vector. -/
  as : List Bool
  deriving DecidableEq, Repr

/-- Framed tuple encoding and total decoder for `ChalTriple`. -/
dec_structure encChalTriple chalTripleDecoder : ChalTriple where
  es : Decoder.bits, ys : Decoder.bits, as : Decoder.bits

/-- Association-list word state mirroring the fields of `MulP0State` accessed by `hComMulSim`. -/
structure MulP0SimWord : Type where
  /-- Recorded multiplication requests keyed by `mId`. -/
  req : List (ℕ × MulSpec) := []
  /-- Recorded shared-mask markers keyed by `mId`. -/
  rBit : List (ℕ × Bool) := []
  /-- Started `(mId, j)` OT sessions (always holding all-zero masks in `hComMulSim`). -/
  otStarted : List (ℕ × ℕ) := []
  /-- Pairs `(mId, j)` whose Sub-check 1 response has been issued. -/
  chal1Done : List (ℕ × ℕ) := []
  /-- Sampled Sub-check 2 challenges keyed by `(mId, j)`. -/
  chal2 : List ((ℕ × ℕ) × List Bool) := []
  /-- Sub-check 2 verification outcomes keyed by `(mId, j)`. -/
  sessOk : List ((ℕ × ℕ) × Bool) := []
  /-- Opened Beaver masks `d` keyed by `mId`. -/
  beaverD : List (ℕ × Bool) := []
  /-- Simulated committed Beaver output shares `u` keyed by `mId`. -/
  beaverU : List (ℕ × Bool) := []
  /-- Delivered output shares keyed by `mId`. -/
  outShare : List (ℕ × Bool) := []
  /-- Aborted multiplication session indices `mId`. -/
  aborted : List ℕ := []
  deriving DecidableEq, Repr

/-- Framed tuple encoding and total decoder for `MulP0SimWord`. -/
dec_structure encMulP0SimWord mulP0SimWordDecoder : MulP0SimWord where
  req : (Decoder.list (Decoder.nat.pair mulSpecDecoder)),
  rBit : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  otStarted : (Decoder.list (Decoder.nat.pair Decoder.nat)),
  chal1Done : (Decoder.list (Decoder.nat.pair Decoder.nat)),
  chal2 : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bits)),
  sessOk : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  beaverD : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  beaverU : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  outShare : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  aborted : (Decoder.list Decoder.nat)

/-- Association-list word state mirroring the fields of `MulP1State` accessed by `hComMulSim`. -/
structure MulP1SimWord : Type where
  /-- Recorded multiplication requests keyed by `mId`. -/
  req : List (ℕ × MulSpec) := []
  /-- Recorded OT choice bits keyed by `(mId, j)`. -/
  choice : List ((ℕ × ℕ) × Bool) := []
  /-- Recorded received OT vectors keyed by `(mId, j)`. -/
  recvV : List ((ℕ × ℕ) × List Bool) := []
  /-- Pairs `(mId, j)` whose party-`0` commitments passed `check0Com`. -/
  ready0 : List (ℕ × ℕ) := []
  /-- Sampled Sub-check 1 challenges keyed by `(mId, j)`. -/
  chal1 : List ((ℕ × ℕ) × List Bool) := []
  /-- Sub-check 1 verification outcomes keyed by `(mId, j)`. -/
  check1Ok : List ((ℕ × ℕ) × Bool) := []
  /-- Sub-check 2 verification outcomes keyed by `(mId, j)`. -/
  check2Ok : List ((ℕ × ℕ) × Bool) := []
  /-- Opened Beaver masks `e` keyed by `mId`. -/
  beaverE : List (ℕ × Bool) := []
  /-- Simulated committed Beaver output shares `v` keyed by `mId`. -/
  beaverV : List (ℕ × Bool) := []
  /-- Delivered output shares keyed by `mId`. -/
  outShare : List (ℕ × Bool) := []
  /-- Aborted multiplication session indices `mId`. -/
  aborted : List ℕ := []
  deriving DecidableEq, Repr

/-- Framed tuple encoding and total decoder for `MulP1SimWord`. -/
dec_structure encMulP1SimWord mulP1SimWordDecoder : MulP1SimWord where
  req : (Decoder.list (Decoder.nat.pair mulSpecDecoder)),
  choice : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  recvV : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bits)),
  ready0 : (Decoder.list (Decoder.nat.pair Decoder.nat)),
  chal1 : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bits)),
  check1Ok : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  check2Ok : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  beaverE : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  beaverV : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  outShare : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  aborted : (Decoder.list Decoder.nat)

/-- Split prepend-only association-list word state for `MulOTSID → FixedLenOTState` at fixed width
`mulOTLen κ`. -/
structure MulOTWordState : Type where
  /-- Sender message pairs keyed by `MulOTSID`. -/
  msgs : List (MulOTSID × OTMessages (List Bool)) := []
  /-- Receiver choice bits keyed by `MulOTSID`. -/
  choice : List (MulOTSID × Bool) := []
  /-- Delivered OT session identifiers. -/
  deliv : List MulOTSID := []
  /-- Aborted OT session identifiers. -/
  abort : List MulOTSID := []
  deriving DecidableEq, Repr

/-- Framed tuple encoding and total decoder for `MulOTWordState`. -/
dec_structure encMulOTWordState mulOTWordStateDecoder : MulOTWordState where
  msgs : (Decoder.list (mulOTSIDDecoder.pair otBitsMsgsDecoder)),
  choice : (Decoder.list (mulOTSIDDecoder.pair Decoder.bool)),
  deliv : (Decoder.list mulOTSIDDecoder),
  abort : (Decoder.list mulOTSIDDecoder)

/-- Association-list word state for `hComMulSimWord`, placing `hcom` last so it is unframed. -/
structure HComMulSimWordState : Type where
  /-- Simulated local state of party `0`. -/
  p0 : MulP0SimWord := {}
  /-- Simulated local state of party `1`. -/
  p1 : MulP1SimWord := {}
  /-- Simulated multi-session fixed-length string-OT state. -/
  ot : MulOTWordState := {}
  /-- Cached Sub-check 1 `(es, ys, as)` triples keyed by `(mId, j)`. -/
  chal1Data : List ((ℕ × ℕ) × ChalTriple) := []
  /-- Cached Sub-check 2 `(es, ys, as)` triples keyed by `(mId, j)`. -/
  chal2Data : List ((ℕ × ℕ) × ChalTriple) := []
  /-- Simulated internal `fHComAnd` word state (trailing, unframed). -/
  hcom : HComAndWordState
  deriving DecidableEq, Repr

/-- Framed tuple encoding and total decoder for `HComMulSimWordState`. -/
dec_structure encHComMulSimWordState hcomMulSimWordStateDecoder : HComMulSimWordState where
  p0 : mulP0SimWordDecoder,
  p1 : mulP1SimWordDecoder,
  ot : mulOTWordStateDecoder,
  chal1Data : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair chalTripleDecoder)),
  chal2Data : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair chalTripleDecoder)),
  hcom : hcomAndWordStateDecoder

/-- Initial simulator word state for user capacity `c` and security parameter `κ`. -/
@[expose] def HComMulSimWordState.init (c κ : ℕ) : HComMulSimWordState :=
  { hcom := HComAndWordState.init (c + c * mulSlotStride κ) }

/-- Finite four-value summary of polling a single opening or OT delivery. -/
inductive OpenPoll : Type
  | waiting
  | opened (b : Bool)
  | aborted
  deriving DecidableEq, Repr

/-- Binary encoding, total decoder, and sum equivalence for `OpenPoll`. -/
dec_inductive encOpenPoll openPollDecoder openPollEquiv : OpenPoll where
  | waiting
  | opened : Decoder.bool
  | aborted

/-- Binary encoding, total decoder, and sum equivalence for `CheckLoopRes`. -/
dec_inductive encCheckLoopRes checkLoopResDecoder checkLoopResEquiv : CheckLoopRes where
  | waiting
  | passed : Decoder.bits
  | failed

/-- Binary encoding, total decoder, and sum equivalence for `HonestCheckRes`. -/
dec_inductive encHonestCheckRes honestCheckResDecoder honestCheckResEquiv : HonestCheckRes where
  | waiting
  | passed : Decoder.bits, Decoder.bits
  | failed

/-! ### Pure lookup, bit-vector, layout, and `HComAndWordState` helpers -/

/-- Look up `mId` in a request table, discarding entries outside `MulSpec.inBounds c`. -/
@[expose] def reqGet (c : ℕ) (l : List (ℕ × MulSpec)) (mId : ℕ) : Option MulSpec :=
  match l.lookup mId with
  | some sp => if sp.inBounds c then some sp else none
  | none => none

/-- Classify an `Option HComAndOutput` opening poll into the finite `OpenPoll` summary. -/
@[expose] def classifyOpen : Option HComAndOutput → OpenPoll
  | some (.openedLin _ b) => .opened b
  | some .aborted => .aborted
  | _ => .waiting

/-- Classify an `Option (OTOutput (List Bool))` poll against expected width `L`. -/
@[expose] def classifyOT (L : ℕ) : Option (OTOutput (List Bool)) → OpenPoll
  | some (.delivered vs) => .opened (decide (vs.length = L))
  | some .aborted => .aborted
  | none => .waiting

/-- Extract party `i`'s request from an `HComMulBackR.mulStatus` reply. -/
@[expose] def extractMulReq (r : HComMulBackR) (i : Fin 2) : Option MulSpec :=
  match r with
  | .mulStatus req _ _ _ => req i
  | _ => none

/-- Derive corrupt receiver `1`'s `K`-bit OT mask slice from cached `(es, ys, as)` and `(v0, c')`.
-/
@[expose] def deriveV (K : ℕ) (v0 c' : Bool) (tr : ChalTriple) : List Bool :=
  (List.range K).map fun t =>
    ((tr.as.getD t false ^^ (tr.es.getD t false && v0)) ^^ (tr.ys.getD t false && c'))

/-- Derive `K`-bit linear-check vector `A` from a delivered OT output `(c', vs)` and `(es, ys)`. -/
@[expose] def deriveA (K vShift : ℕ) (c' : Bool) (vs es ys : List Bool) : List Bool :=
  (List.range K).map fun t =>
    ((vs.getD (vShift + t + 1) false ^^ (es.getD t false && vs.getD 0 false)) ^^
      (ys.getD t false && c'))

/-- Arithmetic progression `[base, base + stride, …, base + (K - 1) * stride]`. -/
@[expose] def strideSlots (base stride K : ℕ) : List ℕ :=
  (List.range K).map fun j => base + j * stride

/-- Shifted `linY` opening list (`shift = 0` gives `linY1`, `shift = K` gives `linY2`). -/
@[expose] def linYShift (c κ mId j shift t : ℕ) (e : Bool) : List ℕ :=
  slotMaskR c κ mId j (shift + t) :: (if e then [slotR c κ mId] else [])

/-- Shifted `linA` opening list (`shift = 0` gives `linA1`, `shift = K` gives `linA2`). -/
@[expose] def linAShift (c κ mId j shift t : ℕ) (e : Bool) : List ℕ :=
  slotMaskU c κ mId j (shift + t + 1) :: (if e then [slotMaskU c κ mId j 0] else [])

/-- Check `l.lookup (mId, j) == some true` for all `j < K`. -/
@[expose] def allLookupTrue (l : List ((ℕ × ℕ) × Bool)) (mId K : ℕ) : Bool :=
  (List.range K).foldl (fun acc j => acc && (l.lookup (mId, j) == some true)) true

/-- Check `l.contains (mId, j)` for all `j < K`. -/
@[expose] def allContainsPair (l : List (ℕ × ℕ)) (mId K : ℕ) : Bool :=
  (List.range K).foldl (fun acc j => acc && l.contains (mId, j)) true

/-- Clear `sender`'s abort flag on a scratch copy of `h` so `queryAnd` distinguishes `.idle` from
`.aborted` via `HComAndWordState.stepBackdoor`. -/
@[expose] def clearBankAbort (h : HComAndWordState) (sender : Fin 2) : HComAndWordState :=
  let bk := h.hcom.bank sender
  { h with hcom := h.hcom.setBank sender { bk with aborted := false } }

/-- Test whether `h.toHComAndState.andSlots sender idD = .idle` via `stepBackdoor`. -/
@[expose] def andSlotIsIdle (h : HComAndWordState) (sender : Fin 2) (idD : ℕ) : Bool :=
  ((clearBankAbort h sender).stepBackdoor (.queryAnd sender idD)).1.isNone

/-- Test whether `h.toHComAndState.andSlots sender idD` is `.verified _ _` via `stepBackdoor`
(`abortAnd` leaves only `.verified` slots non-aborted). -/
@[expose] def andSlotIsVerified (h : HComAndWordState) (sender : Fin 2) (idD : ℕ) : Bool :=
  ((h.stepBackdoor (.abortAnd sender idD)).2.stepBackdoor (.queryAnd sender idD)).1 !=
    some .aborted

/-- Overwrite `k` consecutive slots `base, …, base + k - 1` in bank `sender` with `bs`. -/
@[expose] def setBitsRangeWord (sender : Fin 2) (base : ℕ) (bs : List Bool) (k : ℕ)
    (h : HComAndWordState) : HComAndWordState :=
  (List.range k).foldl (fun acc t => acc.setBankBit sender (base + t) (bs.getD t false)) h

/-- Commit `false` to `k` consecutive slots `base, …, base + k - 1` via `stepInput`. -/
@[expose] def commitZerosRangeWord (party : Fin 2) (base k : ℕ) (h : HComAndWordState) :
    HComAndWordState :=
  (List.range k).foldl (fun acc t => (acc.stepInput party (.commit (base + t) false)).2) h

/-- Poll commitment receipts for `k` consecutive slots `base, …, base + k - 1`. -/
@[expose] def pollRangeWord (party : Fin 2) (base k : ℕ) (h : HComAndWordState) : Bool :=
  (List.range k).foldl (fun acc t =>
    if !acc then false
    else (h.stepInput party (.queryCommit (base + t))).1 == some (.committed (base + t))) true

/-- Record `k` shifted `(linY, linA)` linear-check openings in bank `0`. -/
@[expose] def setOpenedPairWord (c κ mId j shift : ℕ) (es ys as : List Bool) (k : ℕ)
    (h : HComAndWordState) : HComAndWordState :=
  (List.range k).foldl (fun acc t =>
    let e := es.getD t false
    (acc.setBankOpened 0 (linYShift c κ mId j shift t e) (ys.getD t false)).setBankOpened
      0 (linAShift c κ mId j shift t e) (as.getD t false)) h

/-- Record `k` Sub-check 2 `linB2` openings in bank `1`. -/
@[expose] def setOpenedB2Word (c κ mId j : ℕ) (es ys as : List Bool) (k : ℕ)
    (h : HComAndWordState) : HComAndWordState :=
  (List.range k).foldl (fun acc t =>
    acc.setBankOpened 1 (linB2 c κ mId j t (es.getD t false) (ys.getD t false))
      (as.getD t false)) h

/-- Open `k` Sub-check 2 `linB2` combinations in bank `1` via `stepInput`. -/
@[expose] def openB2Word (c κ mId j : ℕ) (es ys : List Bool) (k : ℕ)
    (h : HComAndWordState) : HComAndWordState :=
  (List.range k).foldl (fun acc t =>
    (acc.stepInput 1 (.openLin (linB2 c κ mId j t (es.getD t false) (ys.getD t false)))).2) h

/-- Combine two `OpenPoll` results for one step of `checkRecvWord`. -/
@[expose] def checkRecvStep (acc : CheckLoopRes) (py pa : OpenPoll)
    (vNext v0 e ch : Bool) : CheckLoopRes :=
  match acc with
  | .waiting => .waiting
  | .failed => .failed
  | .passed ys =>
    match py, pa with
    | .opened y, .opened a =>
      if a == ((vNext ^^ (e && v0)) ^^ (y && ch)) then .passed (ys ++ [y]) else .failed
    | .aborted, _ | _, .aborted => .failed
    | _, _ => .waiting

/-- Word-state counterpart of `checkRecvPure` for shifted `(linYShift, linAShift)`. -/
@[expose] def checkRecvWord (c κ mId j shift : ℕ) (es vs : List Bool) (ch : Bool) (k : ℕ)
    (h : HComAndWordState) : CheckLoopRes :=
  (List.range k).foldl (fun acc t =>
    let e := es.getD t false
    let py := classifyOpen (h.stepInput 1 (.queryOpen (linYShift c κ mId j shift t e))).1
    let pa := classifyOpen (h.stepInput 1 (.queryOpen (linAShift c κ mId j shift t e))).1
    checkRecvStep acc py pa (vs.getD (shift + t + 1) false) (vs.getD 0 false) e ch) (.passed [])

/-- Combine two `OpenPoll` results for one step of `checkRecvHonestWord`. -/
@[expose] def checkRecvHonestStep (acc : HonestCheckRes) (py pa : OpenPoll) : HonestCheckRes :=
  match acc with
  | .waiting => .waiting
  | .failed => .failed
  | .passed ys as =>
    match py, pa with
    | .opened y, .opened a => .passed (ys ++ [y]) (as ++ [a])
    | .aborted, _ | _, .aborted => .failed
    | _, _ => .waiting

/-- Word-state counterpart of `checkRecvHonestPure` for shifted `(linYShift, linAShift)`. -/
@[expose] def checkRecvHonestWord (c κ mId j shift : ℕ) (es : List Bool) (k : ℕ)
    (h : HComAndWordState) : HonestCheckRes :=
  (List.range k).foldl (fun acc t =>
    let e := es.getD t false
    let py := classifyOpen (h.stepInput 1 (.queryOpen (linYShift c κ mId j shift t e))).1
    let pa := classifyOpen (h.stepInput 1 (.queryOpen (linAShift c κ mId j shift t e))).1
    checkRecvHonestStep acc py pa) (.passed [] [])

/-- Combine one `OpenPoll` result for `verifyB2SimWord`. -/
@[expose] def verifyB2Step (acc : CheckLoopRes) (pb : OpenPoll) (a : Bool) : CheckLoopRes :=
  match acc with
  | .waiting => .waiting
  | .failed => .failed
  | .passed _ =>
    match pb with
    | .opened b => if b == a then .passed [] else .failed
    | .aborted => .failed
    | .waiting => .waiting

/-- Word-state counterpart of `verifyB2SimPure`. -/
@[expose] def verifyB2SimWord (c κ mId j : ℕ) (tr : ChalTriple) (k : ℕ)
    (h : HComAndWordState) : CheckLoopRes :=
  (List.range k).foldl (fun acc t =>
    let pb := classifyOpen
      (h.stepInput 0 (.queryOpen (linB2 c κ mId j t (tr.es.getD t false)
        (tr.ys.getD t false)))).1
    verifyB2Step acc pb (tr.as.getD t false)) (.passed [])

/-! ### `MulOTWordState` operations and `populateP1ChoicesWord` -/

/-- Interpret `ot` at session `sid` as a `FixedLenOTState` of width `mulOTLen κ`, normalizing any
stored sender messages via `fitOTMessages`. -/
@[expose] def MulOTWordState.get (κ : ℕ) (ot : MulOTWordState) (sid : MulOTSID) :
    FixedLenOTState where
  msgLen := mulOTLen κ
  ot :=
    { senderMsgs := (ot.msgs.lookup sid).map (fitOTMessages (mulOTLen κ))
      receiverChoice := ot.choice.lookup sid
      delivered := ot.deliv.contains sid
      aborted := ot.abort.contains sid }

/-- Receiver `1`'s observable output for session `sid` using `fitOTMessages`. -/
@[expose] def MulOTWordState.recvOut (κ : ℕ) (ot : MulOTWordState) (sid : MulOTSID) :
    Option (OTOutput (List Bool)) :=
  if ot.abort.contains sid then some .aborted
  else if ot.deliv.contains sid then
    match ot.msgs.lookup sid, ot.choice.lookup sid with
    | some msgs, some b => some (.delivered ((fitOTMessages (mulOTLen κ) msgs).select b))
    | _, _ => none
  else none

/-- Public `OTStatus` flags for session `sid`. -/
@[expose] def MulOTWordState.statusOf (ot : MulOTWordState) (sid : MulOTSID) : OTStatus where
  senderReady := (ot.msgs.lookup sid).isSome
  receiverReady := (ot.choice.lookup sid).isSome
  delivered := ot.deliv.contains sid
  aborted := ot.abort.contains sid

/-- Word-state counterpart of `multiOTStepIn` at security parameter `κ`. -/
@[expose] def MulOTWordState.stepIn (κ : ℕ) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) (ot : MulOTWordState) :
    Option (OTOutput (List Bool)) × MulOTWordState :=
  if i = 0 then
    match req.input with
    | .send msgs =>
      if (ot.msgs.lookup req.ssid).isNone then
        (none, { ot with msgs := (req.ssid, fitOTMessages (mulOTLen κ) msgs) :: ot.msgs })
      else (none, ot)
    | .choose _ | .query => (none, ot)
  else
    match req.input with
    | .choose b =>
      if (ot.choice.lookup req.ssid).isNone then
        (none, { ot with choice := (req.ssid, b) :: ot.choice })
      else (none, ot)
    | .query => (ot.recvOut κ req.ssid, ot)
    | .send _ => (none, ot)

/-- Word-state counterpart of `multiOTStepBack`. -/
@[expose] def MulOTWordState.stepBack (q : SubSessionBackdoor MulOTSID OTBackdoor)
    (ot : MulOTWordState) :
    OTBackdoorReply × MulOTWordState :=
  match q.query with
  | .query => (.status (ot.statusOf q.ssid), ot)
  | .deliver =>
    if (ot.msgs.lookup q.ssid).isSome && (ot.choice.lookup q.ssid).isSome &&
        !ot.abort.contains q.ssid then
      (.ack, { ot with deliv := q.ssid :: ot.deliv })
    else (.ack, ot)
  | .abort =>
    if !ot.deliv.contains q.ssid then (.ack, { ot with abort := q.ssid :: ot.abort })
    else (.ack, ot)

/-- Single-repetition body of `populateP1ChoicesWord`. -/
@[expose] def populateP1Step (c κ mId : ℕ) (sp : MulSpec) (cs : List Bool) (ot : MulOTWordState)
    (acc : MulP1SimWord × HComAndWordState) (j : ℕ) : MulP1SimWord × HComAndWordState :=
  let L := mulOTLen κ
  let ch := cs.getD j false
  let vs := match ot.msgs.lookup ⟨sp, mId, j⟩ with
    | some msgs => (fitOTMessages L msgs).select ch
    | none => List.replicate L false
  let h1 := acc.2.setBankBit 1 (slotChoiceC c κ mId j) ch
  let h2 := setBitsRangeWord 1 (slotRecvV c κ mId j 0) vs L h1
  ({ acc.1 with
      choice := ((mId, j), ch) :: acc.1.choice
      recvV := ((mId, j), vs) :: acc.1.recvV }, h2)

/-- Word-state counterpart of `populateP1Choices`. -/
@[expose] def populateP1ChoicesWord (c κ mId : ℕ) (sp : MulSpec) (cs : List Bool)
    (ot : MulOTWordState)
    (k : ℕ) (st : MulP1SimWord × HComAndWordState) : MulP1SimWord × HComAndWordState :=
  (List.range k).foldl (populateP1Step c κ mId sp cs ot) st

/-! ### State abstraction into `HComMulSimState` -/

/-- Interpret `MulP0SimWord` as `MulP0State` at `(c, κ)`. -/
@[expose] def MulP0SimWord.toP0State (c κ : ℕ) (p : MulP0SimWord) : MulP0State where
  bits _ := none
  req mId := reqGet c p.req mId
  rBit mId := p.rBit.lookup mId
  otData mId j :=
    if p.otStarted.contains (mId, j) then
      some (List.replicate (2 * mulCheckReps κ) false, List.replicate (mulOTLen κ) false)
    else none
  chal1Done mId j := p.chal1Done.contains (mId, j)
  chal2 mId j := p.chal2.lookup (mId, j)
  sessOk mId j := p.sessOk.lookup (mId, j)
  beaverD mId := p.beaverD.lookup mId
  beaverU mId := p.beaverU.lookup mId
  outShare mId := p.outShare.lookup mId
  aborted mId := p.aborted.contains mId

/-- Interpret `MulP1SimWord` as `MulP1State` at capacity `c`. -/
@[expose] def MulP1SimWord.toP1State (c : ℕ) (p : MulP1SimWord) : MulP1State where
  bits _ := none
  req mId := reqGet c p.req mId
  choice mId j := p.choice.lookup (mId, j)
  recvV mId j := p.recvV.lookup (mId, j)
  ready0 mId j := p.ready0.contains (mId, j)
  chal1 mId j := p.chal1.lookup (mId, j)
  check1Ok mId j := p.check1Ok.lookup (mId, j)
  check2Ok mId j := p.check2Ok.lookup (mId, j)
  beaverE mId := p.beaverE.lookup mId
  beaverV mId := p.beaverV.lookup mId
  outShare mId := p.outShare.lookup mId
  aborted mId := p.aborted.contains mId

/-- Interpret `HComMulSimWordState` as `HComMulSimState` at `(c, κ)`. -/
@[expose] def HComMulSimWordState.toSimState (c κ : ℕ) (s : HComMulSimWordState) :
    HComMulSimState where
  hyb := { p0 := s.p0.toP0State c κ, p1 := s.p1.toP1State c }
  hcom := s.hcom.toHComAndState
  ot := s.ot.get κ
  chal1Data mId j := (s.chal1Data.lookup (mId, j)).map fun t => (t.es, t.ys, t.as)
  chal2Data mId j := (s.chal2Data.lookup (mId, j)).map fun t => (t.es, t.ys, t.as)

/-! ### Sampling and subroutine handlers -/

/-- Return `bs` when `some bs`, or sample `uniformBits K` when `none`. -/
@[expose] def sampleOrPure (K : ℕ) (o : Option (List Bool)) :
    ProbOracleComp HComMulIdealNetSpec (List Bool) :=
  match o with
  | some bs => pure bs
  | none => ProbOracleComp.sample (uniformBits K)

/-- Pure optional derivation of `A` from an already-delivered corrupt receiver OT session. -/
@[expose] def deriveA? (κ vShift : ℕ) (C : Finset (Fin 2)) (ot : MulOTWordState)
    (sid : MulOTSID)
    (es ys : List Bool) : Option (List Bool) :=
  if (1 : Fin 2) ∈ C && ot.deliv.contains sid && !ot.abort.contains sid then
    match ot.choice.lookup sid, ot.msgs.lookup sid with
    | some c', some msgs =>
      some (deriveA (mulCheckReps κ) vShift c' ((fitOTMessages (mulOTLen κ) msgs).select c') es ys)
    | _, _ => none
  else none

/-- Word-state handler for subroutine `0` (`fHComAnd`) party traffic. -/
@[expose] def simSub0PartyWord (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComAndInput)
    (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec
      (RoutedNetR HComAndOutput (Option HComAndOutput) × HComMulSimWordState) :=
  if i ∉ C then pure (.inl none, s)
  else
    let peer := 1 - i
    match x with
    | .commit id b =>
      let hcom' := (s.hcom.stepInput i (.commit id b)).2
      if id < c then do
        let _ ← qIdealParty i (.commit id b)
        return (.inl none, { s with hcom := hcom' })
      else pure (.inl none, { s with hcom := hcom' })
    | .openLin ids =>
      let hcom' := (s.hcom.stepInput i (.openLin ids)).2
      if ids.all (· < c) then do
        let _ ← qIdealParty i (.openLin ids)
        return (.inl none, { s with hcom := hcom' })
      else pure (.inl none, { s with hcom := hcom' })
    | .proveAnd idA idB idD =>
      let hcom' := (s.hcom.stepInput i (.proveAnd idA idB idD)).2
      if idA < c && idB < c && idD < c && andSlotIsIdle s.hcom i idD then do
        let _ ← qIdealParty i (.proveAnd idA idB idD)
        return (.inl none, { s with hcom := hcom' })
      else pure (.inl none, { s with hcom := hcom' })
    | .queryCommit id =>
      if peer ∉ C && id < c then do
        let o ← qIdealParty i (.queryCommit id)
        return (.inl (o.bind HComMulOutput.toAnd?), s)
      else pure (.inl (s.hcom.stepInput i (.queryCommit id)).1, s)
    | .queryOpen ids =>
      if peer ∉ C && ids.all (· < c) then do
        let o ← qIdealParty i (.queryOpen ids)
        return (.inl (o.bind HComMulOutput.toAnd?), s)
      else pure (.inl (s.hcom.stepInput i (.queryOpen ids)).1, s)
    | .queryAnd idA idB idD =>
      if peer ∉ C && idD < c then
        if idA < c && idB < c then do
          let o ← qIdealParty i (.queryAnd idA idB idD)
          return (.inl (o.bind HComMulOutput.toAnd?), s)
        else do
          let o ← qIdealHComBack (.queryAnd peer idD)
          if o == some .aborted || (s.hcom.hcom.bank peer).aborted then
            return (.inl (some .aborted), s)
          else return (.inl none, s)
      else pure (.inl (s.hcom.stepInput i (.queryAnd idA idB idD)).1, s)

/-- Word-state handler for subroutine `0` (`fHComAnd`) backdoor traffic. -/
@[expose] def simSub0BackWord (c : ℕ) (C : Finset (Fin 2)) (bq : HComAndBackdoor)
    (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec
      (RoutedNetR HComAndOutput (Option HComAndOutput) × HComMulSimWordState) :=
  match bq with
  | .hcom ⟨sender, .queryCommit id⟩ =>
    if sender ∉ C && id < c then do
      let o ← qIdealHComBack bq
      return (.inr o, s)
    else pure (.inr (s.hcom.stepBackdoor bq).1, s)
  | .hcom ⟨sender, .queryOpen ids⟩ =>
    if sender ∉ C && ids.all (· < c) then do
      let o ← qIdealHComBack bq
      return (.inr o, s)
    else pure (.inr (s.hcom.stepBackdoor bq).1, s)
  | .hcom ⟨_, .deliverCommit id⟩ =>
    let hcom' := (s.hcom.stepBackdoor bq).2
    if id < c then do
      let _ ← qIdealBack (.hcomAnd bq)
      return (.inr none, { s with hcom := hcom' })
    else pure (.inr none, { s with hcom := hcom' })
  | .hcom ⟨_, .deliverOpen ids⟩ =>
    let hcom' := (s.hcom.stepBackdoor bq).2
    if ids.all (· < c) then do
      let _ ← qIdealBack (.hcomAnd bq)
      return (.inr none, { s with hcom := hcom' })
    else pure (.inr none, { s with hcom := hcom' })
  | .hcom ⟨_, .abort⟩ => do
    let hcom' := (s.hcom.stepBackdoor bq).2
    let _ ← qIdealBack (.hcomAnd bq)
    return (.inr none, { s with hcom := hcom' })
  | .queryAnd sender idD =>
    if sender ∉ C && idD < c then do
      let o ← qIdealHComBack bq
      return (.inr o, s)
    else pure (.inr (s.hcom.stepBackdoor bq).1, s)
  | .deliverAnd _ idD =>
    let hcom' := (s.hcom.stepBackdoor bq).2
    if idD < c then do
      let _ ← qIdealBack (.hcomAnd bq)
      return (.inr none, { s with hcom := hcom' })
    else pure (.inr none, { s with hcom := hcom' })
  | .abortAnd sender idD =>
    let hcom' := (s.hcom.stepBackdoor bq).2
    let isVer := andSlotIsVerified s.hcom sender idD
    if idD < c && !(decide (sender ∈ C) && isVer) then do
      let _ ← qIdealBack (.hcomAnd bq)
      return (.inr none, { s with hcom := hcom' })
    else pure (.inr none, { s with hcom := hcom' })

/-- Word-state counterpart of `hComMulSimSub0`. -/
@[expose] def simSub0Word (c : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor) (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec
      (RoutedNetR HComAndOutput (Option HComAndOutput) × HComMulSimWordState) :=
  match subQ with
  | .inl (i, x) => simSub0PartyWord c C i x s
  | .inr bq => simSub0BackWord c C bq s

/-- Guard triggering lazy OT-output sampling on `.deliver` for session `sid`. -/
@[expose] def sub1LazyGuard (c κ : ℕ) (C : Finset (Fin 2)) (sid : MulOTSID)
    (s : HComMulSimWordState) : Bool :=
  decide ((0 : Fin 2) ∉ C) && decide ((1 : Fin 2) ∈ C) && decide (sid.mId < c) &&
    decide (sid.rep < mulCheckReps κ) && (reqGet c s.p0.req sid.mId == some sid.spec) &&
    (s.ot.msgs.lookup sid).isSome && !s.ot.deliv.contains sid && !s.ot.abort.contains sid

/-- Word-state handler for subroutine `1` (multi-session string OT) backdoor traffic. -/
@[expose] def simSub1BackWord (c κ : ℕ) (C : Finset (Fin 2))
    (bq : SubSessionBackdoor MulOTSID OTBackdoor) (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComMulSimWordState) :=
  if bq.query == .deliver && sub1LazyGuard c κ C bq.ssid s then
    match s.ot.choice.lookup bq.ssid with
    | some c' => do
      let K := mulCheckReps κ
      let sid := bq.ssid
      let v0 ← ProbOracleComp.sample unifBool
      let v1 ← sampleOrPure K ((s.chal1Data.lookup (sid.mId, sid.rep)).map (deriveV K v0 c'))
      let v2 ← sampleOrPure K ((s.chal2Data.lookup (sid.mId, sid.rep)).map (deriveV K v0 c'))
      let vs := v0 :: (v1 ++ v2)
      let ot' := { s.ot with msgs := (sid, ⟨vs, vs⟩) :: s.ot.msgs, deliv := sid :: s.ot.deliv }
      return (.inr .ack, { s with ot := ot' })
    | none => pure (.inr .ack, s)
  else
    let r := s.ot.stepBack bq
    pure (.inr r.1, { s with ot := r.2 })

/-- Word-state counterpart of `hComMulSimSub1`. -/
@[expose] def simSub1Word (c κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor))
    (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComMulSimWordState) :=
  match subQ with
  | .inl (i, x) =>
    if i ∈ C then
      let r := s.ot.stepIn κ i x
      pure (.inl r.1, { s with ot := r.2 })
    else pure (.inl none, s)
  | .inr bq => simSub1BackWord c κ C bq s

/-! ### Outer party-`0` word-state handlers -/

/-- Word-state `initR` branch (honest party `0`). -/
@[expose] def simInitRWord (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  if (0 : Fin 2) ∉ C && mId < c && (s.p0.rBit.lookup mId).isNone && !s.p0.aborted.contains mId then
    do
      let r ← qIdealBack (.queryMul mId)
      match extractMulReq r 0 with
      | some sp =>
        if sp.inBounds c then
          let hcom' := (s.hcom.stepInput 0 (.commit (slotR c κ mId) false)).2
          let p0' := { s.p0 with req := (mId, sp) :: s.p0.req, rBit := (mId, false) :: s.p0.rBit }
          return (.ack, { s with p0 := p0', hcom := hcom' })
        else return (.ack, s)
      | none => return (.ack, s)
  else pure (.ack, s)

/-- Word-state `startOT0` branch (pure). -/
@[expose] def simStartOT0Pure (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    HComMulSimWordState :=
  let K := mulCheckReps κ
  let L := mulOTLen κ
  if (0 : Fin 2) ∉ C && mId < c && j < K && !s.p0.otStarted.contains (mId, j) &&
      !s.p0.aborted.contains mId && (s.p0.rBit.lookup mId).isSome then
    match reqGet c s.p0.req mId with
    | some sp =>
      let zsU := List.replicate L false
      let h1 := commitZerosRangeWord 0 (slotMaskR c κ mId j 0) (2 * K) s.hcom
      let h2 := commitZerosRangeWord 0 (slotMaskU c κ mId j 0) L h1
      let ot' := (s.ot.stepIn κ 0 ⟨⟨sp, mId, j⟩, .send ⟨zsU, zsU⟩⟩).2
      { s with p0 := { s.p0 with otStarted := (mId, j) :: s.p0.otStarted }, hcom := h2, ot := ot' }
    | none => s
  else s

/-- Word-state `respondChal1` branch. -/
@[expose] def simRespondChal1Word (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (es : List Bool)
    (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  let K := mulCheckReps κ
  if (0 : Fin 2) ∉ C && mId < c && j < K && s.p0.otStarted.contains (mId, j) &&
      !s.p0.chal1Done.contains (mId, j) && decide (es.length = K) &&
      !s.p0.aborted.contains mId then
    match reqGet c s.p0.req mId with
    | some sp => do
      let ys ← ProbOracleComp.sample (uniformBits K)
      let as ← sampleOrPure K (deriveA? κ 0 C s.ot ⟨sp, mId, j⟩ es ys)
      let hcom' := setOpenedPairWord c κ mId j 0 es ys as K s.hcom
      return (.ack, { s with
        p0 := { s.p0 with chal1Done := (mId, j) :: s.p0.chal1Done }
        chal1Data := ((mId, j), ⟨es, ys, as⟩) :: s.chal1Data
        hcom := hcom' })
    | none => pure (.ack, s)
  else pure (.ack, s)

/-- Word-state `sendChal2` branch. -/
@[expose] def simSendChal2Word (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  let K := mulCheckReps κ
  let L := mulOTLen κ
  if (0 : Fin 2) ∉ C && mId < c && j < K && !s.p0.aborted.contains mId then
    match s.p0.chal2.lookup (mId, j) with
    | some es => pure (.challenge (some es), s)
    | none =>
      if s.p0.otStarted.contains (mId, j) then
        match reqGet c s.p0.req mId with
        | some sp =>
          let oc := (s.hcom.stepInput 0 (.queryCommit (slotChoiceC c κ mId j))).1
          let ov := pollRangeWord 0 (slotRecvV c κ mId j 0) L s.hcom
          if oc == some (.committed (slotChoiceC c κ mId j)) && ov then do
            let es ← ProbOracleComp.sample (uniformBits K)
            let ys ← ProbOracleComp.sample (uniformBits K)
            let as ← sampleOrPure K (deriveA? κ K C s.ot ⟨sp, mId, j⟩ es ys)
            let hcom' := setOpenedPairWord c κ mId j K es ys as K s.hcom
            return (.challenge (some es), { s with
              p0 := { s.p0 with chal2 := ((mId, j), es) :: s.p0.chal2 }
              chal2Data := ((mId, j), ⟨es, ys, as⟩) :: s.chal2Data
              hcom := hcom' })
          else pure (.challenge none, s)
        | none => pure (.challenge none, s)
      else pure (.challenge none, s)
  else pure (.challenge none, s)

/-- Word-state `verifyChal2` branch. -/
@[expose] def simVerifyChal2Word (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  let K := mulCheckReps κ
  if (0 : Fin 2) ∉ C && mId < c && j < K && (s.p0.sessOk.lookup (mId, j)).isNone &&
      !s.p0.aborted.contains mId then
    match s.chal2Data.lookup (mId, j) with
    | some tr =>
      match verifyB2SimWord c κ mId j tr K s.hcom with
      | .waiting => pure (.ack, s)
      | .passed _ =>
        pure (.ack, { s with p0 := { s.p0 with sessOk := ((mId, j), true) :: s.p0.sessOk } })
      | .failed => do
        let _ ← qIdealBack (.abortMul mId 0)
        return (.ack, { s with p0 := { s.p0 with
          sessOk := ((mId, j), false) :: s.p0.sessOk
          aborted := mId :: s.p0.aborted } })
    | none => pure (.ack, s)
  else pure (.ack, s)

/-- Word-state `openD` branch. -/
@[expose] def simOpenDWord (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  if (0 : Fin 2) ∉ C && mId < c && (s.p0.beaverD.lookup mId).isNone &&
      !s.p0.aborted.contains mId && allLookupTrue s.p0.sessOk mId (mulCheckReps κ) &&
      (s.p0.rBit.lookup mId).isSome then
    match reqGet c s.p0.req mId with
    | some sp => do
      let oc ← qIdealHComBack (.hcom ⟨0, .queryCommit sp.idA⟩)
      if oc == some (.committed sp.idA) then
        let d ← ProbOracleComp.sample unifBool
        let hcom' := s.hcom.setBankOpened 0 (linD c κ mId sp.idA) d
        return (.ack, { s with
          p0 := { s.p0 with beaverD := (mId, d) :: s.p0.beaverD }, hcom := hcom' })
      else return (.ack, s)
    | none => pure (.ack, s)
  else pure (.ack, s)

/-- Compute corrupt party `1`'s extracted Beaver share `V₁ ⊕ (d ∧ C₁)` in `commitU`. -/
@[expose] def extractShare1 (c κ mId : ℕ) (d : Bool) (h : HComAndWordState) : Bool :=
  let K := mulCheckReps κ
  let st := 2 * mulOTLen κ
  let bits := h.hcom.bank1.bits
  let V1 := xorBitsWord bits (strideSlots (slotR c κ mId + 2) st K)
  let C1 := xorBitsWord bits (strideSlots (slotR c κ mId + 1) st K)
  V1 ^^ (d && C1)

/-- Word-state `commitU` branch. -/
@[expose] def simCommitUWord (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  if (0 : Fin 2) ∉ C && mId < c && (s.p0.beaverU.lookup mId).isNone &&
      !s.p0.aborted.contains mId && (s.p0.rBit.lookup mId).isSome then
    match reqGet c s.p0.req mId, s.p0.beaverD.lookup mId with
    | some sp, some d => do
      let ocu ← qIdealHComBack (.hcom ⟨0, .queryCommit sp.idU⟩)
      if ocu != some (.committed sp.idU) then
        match classifyOpen (s.hcom.stepInput 0 (.queryOpen (linE c κ mId sp.idB))).1 with
        | .opened e =>
          let hcom' := s.hcom.setBankOpened 0 (linCheckU c κ mId sp.idU e) (d && e)
          let s' := { s with
            p0 := { s.p0 with beaverU := (mId, false) :: s.p0.beaverU }, hcom := hcom' }
          if (1 : Fin 2) ∈ C then
            let _ ← qIdealParty 1 (.reqMul mId sp)
            let _ ← qIdealBack (.computeMul mId (extractShare1 c κ mId d s.hcom))
            let _ ← qIdealBack (.commitMulOut mId 0)
            return (.ack, s')
          else
            let _ ← qIdealBack (.computeMul mId false)
            let _ ← qIdealBack (.commitMulOut mId 0)
            return (.ack, s')
        | .aborted =>
          let _ ← qIdealBack (.abortMul mId 0)
          return (.ack, { s with p0 := { s.p0 with aborted := mId :: s.p0.aborted } })
        | .waiting => return (.ack, s)
      else return (.ack, s)
    | _, _ => pure (.ack, s)
  else pure (.ack, s)

/-- Word-state `finish0` branch. -/
@[expose] def simFinish0Word (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  if (0 : Fin 2) ∉ C && mId < c && (s.p0.outShare.lookup mId).isNone &&
      !s.p0.aborted.contains mId then
    match reqGet c s.p0.req mId, s.p0.beaverD.lookup mId, s.p0.beaverU.lookup mId with
    | some sp, some d, some uSim =>
      match classifyOpen (s.hcom.stepInput 0 (.queryOpen (linCheckV c κ mId sp.idV d))).1 with
      | .opened false => do
        let _ ← qIdealBack (.deliverMul mId 0)
        return (.ack, { s with p0 := { s.p0 with outShare := (mId, uSim) :: s.p0.outShare } })
      | .opened true | .aborted => do
        let _ ← qIdealBack (.abortMul mId 0)
        return (.ack, { s with p0 := { s.p0 with aborted := mId :: s.p0.aborted } })
      | .waiting => pure (.ack, s)
    | _, _, _ => pure (.ack, s)
  else pure (.ack, s)

/-! ### Outer party-`1` word-state handlers -/

/-- Word-state `startOT1` branch. -/
@[expose] def simStartOT1Word (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  if (1 : Fin 2) ∉ C && mId < c && j < mulCheckReps κ &&
      (s.p1.choice.lookup (mId, j)).isNone && !s.p1.aborted.contains mId then do
    let r ← qIdealBack (.queryMul mId)
    match extractMulReq r 1 with
    | some sp =>
      if sp.inBounds c then
        let ot' := (s.ot.stepIn κ 1 ⟨⟨sp, mId, j⟩, .choose false⟩).2
        let p1' := { s.p1 with
          req := (mId, sp) :: s.p1.req
          choice := ((mId, j), false) :: s.p1.choice }
        return (.ack, { s with p1 := p1', ot := ot' })
      else return (.ack, s)
    | none => return (.ack, s)
  else pure (.ack, s)

/-- Word-state `commitOT1` branch. -/
@[expose] def simCommitOT1Word (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  let L := mulOTLen κ
  if (1 : Fin 2) ∉ C && mId < c && j < mulCheckReps κ &&
      (s.p1.recvV.lookup (mId, j)).isNone && !s.p1.aborted.contains mId &&
      (s.p1.choice.lookup (mId, j)).isSome then
    match reqGet c s.p1.req mId with
    | some sp =>
      match classifyOT L (s.ot.recvOut κ ⟨sp, mId, j⟩) with
      | .opened true =>
        let zs := List.replicate L false
        let h1 := (s.hcom.stepInput 1 (.commit (slotChoiceC c κ mId j) false)).2
        let h2 := commitZerosRangeWord 1 (slotRecvV c κ mId j 0) L h1
        pure (.ack, { s with
          p1 := { s.p1 with recvV := ((mId, j), zs) :: s.p1.recvV }, hcom := h2 })
      | .aborted => do
        let _ ← qIdealBack (.abortMul mId 1)
        return (.ack, { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } })
      | .opened false | .waiting => pure (.ack, s)
    | none => pure (.ack, s)
  else pure (.ack, s)

/-- Word-state `check0Com` branch. -/
@[expose] def simCheck0ComWord (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  let K := mulCheckReps κ
  let L := mulOTLen κ
  if (1 : Fin 2) ∉ C && mId < c && j < K && (s.p1.recvV.lookup (mId, j)).isSome &&
      !s.p1.ready0.contains (mId, j) && !s.p1.aborted.contains mId then
    let oR := (s.hcom.stepInput 1 (.queryCommit (slotR c κ mId))).1
    let okR := pollRangeWord 1 (slotMaskR c κ mId j 0) (2 * K) s.hcom
    let okU := pollRangeWord 1 (slotMaskU c κ mId j 0) L s.hcom
    if oR == some (.committed (slotR c κ mId)) && okR && okU then
      let rd' := (mId, j) :: s.p1.ready0
      let p1a := { s.p1 with ready0 := rd' }
      if (0 : Fin 2) ∈ C && allContainsPair rd' mId K then
        match reqGet c s.p1.req mId with
        | some sp => do
          let cs ← ProbOracleComp.sample (uniformBits K)
          let res := populateP1ChoicesWord c κ mId sp cs s.ot K (p1a, s.hcom)
          return (.ack, { s with p1 := res.1, hcom := res.2 })
        | none => pure (.ack, { s with p1 := p1a })
      else pure (.ack, { s with p1 := p1a })
    else pure (.ack, s)
  else pure (.ack, s)

/-- Word-state `sendChal1` branch. -/
@[expose] def simSendChal1Word (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  let K := mulCheckReps κ
  if (1 : Fin 2) ∉ C && mId < c && j < K && !s.p1.aborted.contains mId then
    match s.p1.chal1.lookup (mId, j) with
    | some es => pure (.challenge (some es), s)
    | none =>
      if allContainsPair s.p1.ready0 mId K then do
        let es ← ProbOracleComp.sample (uniformBits K)
        return (.challenge (some es),
          { s with p1 := { s.p1 with chal1 := ((mId, j), es) :: s.p1.chal1 } })
      else pure (.challenge none, s)
  else pure (.challenge none, s)

/-- Collapse `CheckLoopRes` or `HonestCheckRes` into `OpenPoll` (`opened true` = passed). -/
@[expose] def check1Outcome (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (ch : Bool)
    (vs es : List Bool)
    (h : HComAndWordState) : OpenPoll :=
  let K := mulCheckReps κ
  if (0 : Fin 2) ∈ C then
    match checkRecvWord c κ mId j 0 es vs ch K h with
    | .waiting => .waiting
    | .passed _ => .opened true
    | .failed => .aborted
  else
    match checkRecvHonestWord c κ mId j 0 es K h with
    | .waiting => .waiting
    | .passed _ _ => .opened true
    | .failed => .aborted

/-- Word-state `verifyChal1` branch. -/
@[expose] def simVerifyChal1Word (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  if (1 : Fin 2) ∉ C && mId < c && j < mulCheckReps κ &&
      (s.p1.check1Ok.lookup (mId, j)).isNone && !s.p1.aborted.contains mId then
    match s.p1.choice.lookup (mId, j), s.p1.recvV.lookup (mId, j), s.p1.chal1.lookup (mId, j) with
    | some ch, some vs, some es =>
      match check1Outcome c κ C mId j ch vs es s.hcom with
      | .opened _ =>
        pure (.ack, { s with p1 := { s.p1 with check1Ok := ((mId, j), true) :: s.p1.check1Ok } })
      | .aborted => do
        let _ ← qIdealBack (.abortMul mId 1)
        return (.ack, { s with p1 := { s.p1 with
          check1Ok := ((mId, j), false) :: s.p1.check1Ok
          aborted := mId :: s.p1.aborted } })
      | .waiting => pure (.ack, s)
    | _, _, _ => pure (.ack, s)
  else pure (.ack, s)

/-- Pure Sub-check 2 outcome for `respondChal2`: `(status, updatedHCom)`. -/
@[expose] def check2Outcome (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (ch : Bool)
    (vs es : List Bool)
    (h : HComAndWordState) : OpenPoll × HComAndWordState :=
  let K := mulCheckReps κ
  if (0 : Fin 2) ∈ C then
    match checkRecvWord c κ mId j K es vs ch K h with
    | .waiting => (.waiting, h)
    | .passed ys => (.opened true, openB2Word c κ mId j es ys K h)
    | .failed => (.aborted, h)
  else
    match checkRecvHonestWord c κ mId j K es K h with
    | .waiting => (.waiting, h)
    | .passed ys as => (.opened true, setOpenedB2Word c κ mId j es ys as K h)
    | .failed => (.aborted, h)

/-- Word-state `respondChal2` branch. -/
@[expose] def simRespondChal2Word (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (es : List Bool)
    (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  let K := mulCheckReps κ
  if (1 : Fin 2) ∉ C && mId < c && j < K && (s.p1.check1Ok.lookup (mId, j) == some true) &&
      (s.p1.check2Ok.lookup (mId, j)).isNone && decide (es.length = K) &&
      !s.p1.aborted.contains mId then
    match s.p1.choice.lookup (mId, j), s.p1.recvV.lookup (mId, j) with
    | some ch, some vs =>
      let res := check2Outcome c κ C mId j ch vs es s.hcom
      match res.1 with
      | .opened _ =>
        pure (.ack, { s with
          p1 := { s.p1 with check2Ok := ((mId, j), true) :: s.p1.check2Ok }, hcom := res.2 })
      | .aborted => do
        let _ ← qIdealBack (.abortMul mId 1)
        return (.ack, { s with p1 := { s.p1 with
          check2Ok := ((mId, j), false) :: s.p1.check2Ok
          aborted := mId :: s.p1.aborted } })
      | .waiting => pure (.ack, s)
    | _, _ => pure (.ack, s)
  else pure (.ack, s)

/-- Word-state `openE` branch. -/
@[expose] def simOpenEWord (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  if (1 : Fin 2) ∉ C && mId < c && (s.p1.beaverE.lookup mId).isNone &&
      !s.p1.aborted.contains mId && allLookupTrue s.p1.check2Ok mId (mulCheckReps κ) then
    match reqGet c s.p1.req mId with
    | some sp => do
      let oc ← qIdealHComBack (.hcom ⟨1, .queryCommit sp.idB⟩)
      if oc == some (.committed sp.idB) then
        let e ← ProbOracleComp.sample unifBool
        let hcom' := s.hcom.setBankOpened 1 (linE c κ mId sp.idB) e
        return (.ack, { s with
          p1 := { s.p1 with beaverE := (mId, e) :: s.p1.beaverE }, hcom := hcom' })
      else return (.ack, s)
    | none => pure (.ack, s)
  else pure (.ack, s)

/-- Compute corrupt party `0`'s extracted Beaver share `U₀ ⊕ (e ∧ R₀) ⊕ (d ∧ e)` in `commitV`. -/
@[expose] def extractShare0 (c κ mId : ℕ) (d e : Bool) (h : HComAndWordState) : Bool :=
  let K := mulCheckReps κ
  let bits := h.hcom.bank0.bits
  let R0 := (bits.lookup (slotR c κ mId)).getD false
  let U0 := xorBitsWord bits (strideSlots (slotR c κ mId + 1 + 2 * K) (2 * mulOTLen κ) K)
  (U0 ^^ (e && R0)) ^^ (d && e)

/-- Word-state `commitV` branch. -/
@[expose] def simCommitVWord (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  if (1 : Fin 2) ∉ C && mId < c && (s.p1.beaverV.lookup mId).isNone &&
      !s.p1.aborted.contains mId then
    match reqGet c s.p1.req mId, s.p1.beaverE.lookup mId with
    | some sp, some e => do
      let ocv ← qIdealHComBack (.hcom ⟨1, .queryCommit sp.idV⟩)
      if ocv != some (.committed sp.idV) then
        match classifyOpen (s.hcom.stepInput 1 (.queryOpen (linD c κ mId sp.idA))).1 with
        | .opened d =>
          let hcom' := s.hcom.setBankOpened 1 (linCheckV c κ mId sp.idV d) false
          let s' := { s with
            p1 := { s.p1 with beaverV := (mId, false) :: s.p1.beaverV }, hcom := hcom' }
          if (0 : Fin 2) ∈ C then
            let _ ← qIdealParty 0 (.reqMul mId sp)
            let _ ← qIdealBack (.computeMul mId (extractShare0 c κ mId d e s.hcom))
            let _ ← qIdealBack (.commitMulOut mId 1)
            return (.ack, s')
          else
            let _ ← qIdealBack (.computeMul mId false)
            let _ ← qIdealBack (.commitMulOut mId 1)
            return (.ack, s')
        | .aborted =>
          let _ ← qIdealBack (.abortMul mId 1)
          return (.ack, { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } })
        | .waiting => return (.ack, s)
      else return (.ack, s)
    | _, _ => pure (.ack, s)
  else pure (.ack, s)

/-- Combine the two opening polls of `finish1` into `OpenPoll` (`opened true` = deliver). -/
@[expose] def finish1Poll (pd pw : OpenPoll) (e : Bool) : OpenPoll :=
  match pd, pw with
  | .opened d, .opened w => if w == (d && e) then .opened true else .aborted
  | .aborted, _ | _, .aborted => .aborted
  | _, _ => .waiting

/-- Word-state `finish1` branch. -/
@[expose] def simFinish1Word (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  if (1 : Fin 2) ∉ C && mId < c && (s.p1.outShare.lookup mId).isNone &&
      !s.p1.aborted.contains mId then
    match reqGet c s.p1.req mId, s.p1.beaverE.lookup mId, s.p1.beaverV.lookup mId with
    | some sp, some e, some vSim =>
      let pd := classifyOpen (s.hcom.stepInput 1 (.queryOpen (linD c κ mId sp.idA))).1
      let pw := classifyOpen (s.hcom.stepInput 1 (.queryOpen (linCheckU c κ mId sp.idU e))).1
      match finish1Poll pd pw e with
      | .opened _ => do
        let _ ← qIdealBack (.deliverMul mId 1)
        return (.ack, { s with p1 := { s.p1 with outShare := (mId, vSim) :: s.p1.outShare } })
      | .aborted => do
        let _ ← qIdealBack (.abortMul mId 1)
        return (.ack, { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } })
      | .waiting => pure (.ack, s)
    | _, _, _ => pure (.ack, s)
  else pure (.ack, s)

/-- Word-state `abortParty` branch for either party `p : Fin 2`. -/
@[expose] def simAbortPartyWord (c : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (p : Fin 2)
    (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  if p = 0 then
    if (0 : Fin 2) ∉ C && mId < c && (s.p0.outShare.lookup mId).isNone then do
      match ← qIdealBack (.queryMul mId) with
      | .mulStatus req _ _ _ =>
        if (req 0).isSome then
          let _ ← qIdealBack (.abortMul mId 0)
          return (.ack, { s with p0 := { s.p0 with aborted := mId :: s.p0.aborted } })
        else return (.ack, s)
      | _ => return (.ack, s)
    else pure (.ack, s)
  else
    if (1 : Fin 2) ∉ C && mId < c && (s.p1.outShare.lookup mId).isNone then do
      match ← qIdealBack (.queryMul mId) with
      | .mulStatus req _ _ _ =>
        if (req 1).isSome then
          let _ ← qIdealBack (.abortMul mId 1)
          return (.ack, { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } })
        else return (.ack, s)
      | _ => return (.ack, s)
    else pure (.ack, s)

/-- Word-state dispatcher for outer `MulNetQ` scheduling queries. -/
@[expose] def simNetWord (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ) (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState) :=
  match q with
  | .initR mId => simInitRWord c κ C mId s
  | .startOT0 mId j => pure (.ack, simStartOT0Pure c κ C mId j s)
  | .startOT1 mId j => simStartOT1Word c κ C mId j s
  | .commitOT1 mId j => simCommitOT1Word c κ C mId j s
  | .check0Com mId j => simCheck0ComWord c κ C mId j s
  | .sendChal1 mId j => simSendChal1Word c κ C mId j s
  | .respondChal1 mId j es => simRespondChal1Word c κ C mId j es s
  | .verifyChal1 mId j => simVerifyChal1Word c κ C mId j s
  | .sendChal2 mId j => simSendChal2Word c κ C mId j s
  | .respondChal2 mId j es => simRespondChal2Word c κ C mId j es s
  | .verifyChal2 mId j => simVerifyChal2Word c κ C mId j s
  | .openD mId => simOpenDWord c κ C mId s
  | .openE mId => simOpenEWord c κ C mId s
  | .commitU mId => simCommitUWord c κ C mId s
  | .commitV mId => simCommitVWord c κ C mId s
  | .finish0 mId => simFinish0Word c κ C mId s
  | .finish1 mId => simFinish1Word c κ C mId s
  | .abortParty mId p => simAbortPartyWord c C mId p s

/-- Single-activation handler of `hComMulSimWord cap`. -/
@[expose] def simHandleWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComMulInput HComMulCompNetQ) (s : HComMulSimWordState) :
    ProbOracleComp HComMulIdealNetSpec
      (RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimWordState) :=
  match q with
  | .inl _ => pure (.inl none, s)
  | .inr (.outer nq) =>
    (fun p => (.inr (.inl p.1), p.2)) <$> simNetWord (cap κ) κ C nq s
  | .inr (.sub 0 subQ) =>
    (fun p => (.inr (.inr ⟨0, p.1⟩), p.2)) <$> simSub0Word (cap κ) C subQ s
  | .inr (.sub 1 subQ) =>
    (fun p => (.inr (.inr ⟨1, p.1⟩), p.2)) <$> simSub1Word (cap κ) κ C subQ s

end Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

namespace Cslib.Crypto.Protocols.UC

/-- Word-state lazy straight-line simulator counterpart of `hComMulSim cap`. -/
@[expose] def hComMulSimWord (cap : ℕ → ℕ) :
    Adversary 2
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)
      (RoutedNetQ 2 HComMulInput HComMulBackdoor)
      (RoutedNetR HComMulOutput HComMulBackR) :=
  fun κ C =>
    { State := HComMulSimWord.Internal.HComMulSimWordState
      init := pure (HComMulSimWord.Internal.HComMulSimWordState.init (cap κ) κ)
      handle := HComMulSimWord.Internal.simHandleWord cap κ C }

end Cslib.Crypto.Protocols.UC

end
