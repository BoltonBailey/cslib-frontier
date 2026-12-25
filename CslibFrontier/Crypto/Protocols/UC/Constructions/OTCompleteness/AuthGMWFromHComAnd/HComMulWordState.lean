/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulPorts
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.AndWordState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Elem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Filter
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwineConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Association-List Word State and Strict-PPT Certificate for `fHComMulWord`

Strict-PPT certificate and word-state counterpart (`fHComMulWord`) of the two-party ideal
XOR-homomorphic bit-commitment functionality with committed-AND proofs and cross-party committed
multiplication, `fHComMul`, from
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/AuthGMWFromHComAnd/HComMul.lean`
(#1212).

`HComMulState` stores `ℕ`-indexed tables (`HComAndState` plus `mulSlots : ℕ → MulSlot`), so it
cannot directly carry a `WordCodec`. Its word-state representation `HComMulWordState` embeds
`HComAndWordState` (as its trailing unframed field), stores the static corruption set as two
Boolean flags (no `Decoder.finite`), and splits `mulSlots` into per-field association lists with
binary `encNat` session keys.

Because `IdealFunctionality.PPTCertificate.preserve_onBackdoor` bounds additive encoded-state
growth by a function of the request word alone while `commitMulOut mId i` writes the previously
stored output slot `idOut ∈ {sp.idU, sp.idV}` into bank `i`'s commitment list, party `0`'s
`reqMul mId sp` step records a prepaid framing-credit entry
`(mId, ((idOut, idOut), (idOut, idOut)))`
for each output slot, and `commitMulOut mId i` releases that entry via `List.filter` (releasing at
least `36 * |encNat idOut|` bits to pay for the at most `32 * |encNat idOut| + 40` bits added to
`hcomAnd`). A reachable-state invariant guarantees the credit entry is always present whenever
`idOut` is still uncommitted, yielding exact UC execution equivalence via
`kernel_ucDummy_exact_indistinguishableWithin`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.fHComMulWord`, `HComMulWordState.canComputeMul`: word-state ideal
  functionality counterpart of `fHComMul` and its `computeMul` eligibility guard.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_fHComMulWord_eq`: exact UC execution equivalence with
  `fHComMul`.
* `Cslib.Crypto.Protocols.UC.fHComMulWord_isPPT`,
  `Cslib.Crypto.Protocols.UC.fHComMulWord_exists_linear_cert`: uniform strict-PPT certificate
  for `fHComMulWord` over `(hcomMulPartyPort, hcomMulBackPort)` and routed linear-in-request
  reply/state growth certificate.

## Scope and guarantees

1. **Exact UC execution equivalence:** `eval_exec_fHComMulWord_eq` establishes identical output
   distributions against `fHComMul` for every adversary `A`, static corruption set `C`,
   environment `Z`, security parameter `κ`, and auxiliary input `z`.
2. **Uniform strict-PPT certificate:** for any `cap : ℕ → ℕ` computable in polynomial time from
   unary `κ` to binary `encNat`, `fHComMulWord_isPPT` certifies `IdealFunctionality.IsPPT` over
   `hcomMulPartyPort` and `hcomMulBackPort`.

These results hold in this library's static-corruption, two-party, pull-based word-port UC model;
no equivalence with interactive Turing machine UC [Canetti2020] is claimed. Matching `fHComMul`,
`computeMul` fires only when both parties are corrupted (`C = Finset.univ`) or some honest party has
not aborted `mId`, `commitMulOut mId i` requires `!isAbort i mId` (leaving `idU` or `idV` occupied
if run before a later abort), and `abortMul mId i` requires `(reqLookup i mId).isSome` and
`!isDeliv i mId` while remaining available at `C = ∅` and selectively per party under the library's
pull-model network-drop convention.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Word-state representation and codecs -/

/-- Prepaid framing credit for one deferred `commitMulOut` slot index: four copies nested as
`((id, id), (id, id))` encode in `9 * |encNat id| + 4` bits, contributing at least
`36 * |encNat id|` bits inside a framed `encList` field to pay for inserting `(id, share)` into
`HComAndWordState`. -/
abbrev OutCredit : Type := (ℕ × ℕ) × (ℕ × ℕ)

/-- Binary encoding of `OutCredit` as nested pairs of binary `encNat` indices. -/
abbrev encOutCredit : OutCredit ↪ List Bool :=
  encProd (encProd encNat encNat) (encProd encNat encNat)

/-- Total decoder for `encOutCredit`. -/
def outCreditDecoder : Decoder encOutCredit :=
  (Decoder.nat.pair Decoder.nat).pair (Decoder.nat.pair Decoder.nat)

/-- Prepaid framing credit `((id, id), (id, id))` for output slot `id`. -/
def mkOutCredit (id : ℕ) : OutCredit := ((id, id), (id, id))

/-- Per-session share and monotone status-flag lists for `fHComMulWord`. -/
structure MulFlagsWord : Type where
  /-- Association list of computed share pairs `(mId, (u, v))` (head wins). -/
  shares : List (ℕ × (Bool × Bool)) := []
  /-- Sessions whose party-`0` output share has been committed. -/
  outCom0 : List ℕ := []
  /-- Sessions whose party-`1` output share has been committed. -/
  outCom1 : List ℕ := []
  /-- Sessions delivered to party `0`. -/
  deliv0 : List ℕ := []
  /-- Sessions delivered to party `1`. -/
  deliv1 : List ℕ := []
  /-- Sessions aborted for party `0`. -/
  abort0 : List ℕ := []
  /-- Sessions aborted for party `1`. -/
  abort1 : List ℕ := []
  deriving DecidableEq, Repr

/-- Framed binary encoding and total decoder for `MulFlagsWord`. -/
dec_structure encMulFlagsWord mulFlagsWordDecoder : MulFlagsWord where
  shares : (Decoder.list (Decoder.nat.pair (Decoder.bool.pair Decoder.bool))),
  outCom0 : (Decoder.list Decoder.nat),
  outCom1 : (Decoder.list Decoder.nat),
  deliv0 : (Decoder.list Decoder.nat),
  deliv1 : (Decoder.list Decoder.nat),
  abort0 : (Decoder.list Decoder.nat),
  abort1 : (Decoder.list Decoder.nat)

/-- Association-list word state for `fHComMul`, placing `hcomAnd` last so it is unframed. -/
structure HComMulWordState : Type where
  /-- Whether party `0` is statically corrupted. -/
  corrupt0 : Bool := false
  /-- Whether party `1` is statically corrupted. -/
  corrupt1 : Bool := false
  /-- Association list of party-`0` multiplication requests (head wins). -/
  req0 : List (ℕ × MulSpec) := []
  /-- Association list of party-`1` multiplication requests (head wins). -/
  req1 : List (ℕ × MulSpec) := []
  /-- Prepaid framing credits for bank-`0` output slots. -/
  outRes0 : List (ℕ × OutCredit) := []
  /-- Prepaid framing credits for bank-`1` output slots. -/
  outRes1 : List (ℕ × OutCredit) := []
  /-- Per-session share and status-flag lists. -/
  flags : MulFlagsWord := {}
  /-- Underlying committed-AND commitment word state. -/
  hcomAnd : HComAndWordState
  deriving DecidableEq, Repr

/-- Framed binary encoding and total decoder for `HComMulWordState`. -/
dec_structure encHComMulWordState hcomMulWordStateDecoder : HComMulWordState where
  corrupt0 : Decoder.bool,
  corrupt1 : Decoder.bool,
  req0 : (Decoder.list (Decoder.nat.pair mulSpecDecoder)),
  req1 : (Decoder.list (Decoder.nat.pair mulSpecDecoder)),
  outRes0 : (Decoder.list (Decoder.nat.pair outCreditDecoder)),
  outRes1 : (Decoder.list (Decoder.nat.pair outCreditDecoder)),
  flags : mulFlagsWordDecoder,
  hcomAnd : hcomAndWordStateDecoder

/-- Two-party request table `Fin 2 → Option MulSpec` from its two entries. -/
@[expose] def mkMulReq (r0 r1 : Option MulSpec) : Fin 2 → Option MulSpec :=
  (finTwoArrowEquiv (Option MulSpec)).symm (r0, r1)

/-- Two-party flag table `Fin 2 → Bool` from its two entries. -/
@[expose] def mkBool2 (b0 b1 : Bool) : Fin 2 → Bool :=
  fun i => if i = 0 then b0 else b1

private def dropKey {α : Type} (k : ℕ) (l : List (ℕ × α)) : List (ℕ × α) :=
  l.filter fun e => e.1 != k

/-- Slot capacity of the underlying commitment banks. -/
@[expose] def HComMulWordState.cap (s : HComMulWordState) : ℕ :=
  s.hcomAnd.hcom.bank0.cap

/-- Static corruption set encoded by the two corruption flags. -/
@[expose] def HComMulWordState.corruptSet (s : HComMulWordState) : Finset (Fin 2) :=
  Finset.univ.filter fun i => if i = 0 then s.corrupt0 else s.corrupt1

private def HComMulWordState.reqLookup (s : HComMulWordState) (i : Fin 2) (mId : ℕ) :
    Option MulSpec :=
  if i = 0 then s.req0.lookup mId else s.req1.lookup mId

/-- Prepaid framing credits for bank `i`. -/
@[expose] def HComMulWordState.outRes (s : HComMulWordState) (i : Fin 2) : List (ℕ × OutCredit) :=
  if i = 0 then s.outRes0 else s.outRes1

private def HComMulWordState.isDeliv (s : HComMulWordState) (i : Fin 2) (mId : ℕ) : Bool :=
  if i = 0 then s.flags.deliv0.contains mId else s.flags.deliv1.contains mId

private def HComMulWordState.isAbort (s : HComMulWordState) (i : Fin 2) (mId : ℕ) : Bool :=
  if i = 0 then s.flags.abort0.contains mId else s.flags.abort1.contains mId

/-- Interpret session `mId` of `HComMulWordState` as a `MulSlot`. -/
@[expose] def HComMulWordState.mulSlot (s : HComMulWordState) (mId : ℕ) : MulSlot where
  req := mkMulReq (s.req0.lookup mId) (s.req1.lookup mId)
  shares := s.flags.shares.lookup mId
  outCommitted := mkBool2 (s.flags.outCom0.contains mId) (s.flags.outCom1.contains mId)
  delivered := mkBool2 (s.flags.deliv0.contains mId) (s.flags.deliv1.contains mId)
  aborted := mkBool2 (s.flags.abort0.contains mId) (s.flags.abort1.contains mId)

/-- Interpret `HComMulWordState` as `HComMulState`. -/
@[expose] def HComMulWordState.toHComMulState (s : HComMulWordState) : HComMulState where
  corrupt := s.corruptSet
  hcomAnd := s.hcomAnd.toHComAndState
  mulSlots := s.mulSlot

/-- Initial `HComMulWordState` with slot capacity `c` and corruption set `C`. -/
@[expose] def HComMulWordState.init (c : ℕ) (C : Finset (Fin 2)) : HComMulWordState where
  corrupt0 := decide ((0 : Fin 2) ∈ C)
  corrupt1 := decide ((1 : Fin 2) ∈ C)
  hcomAnd := HComAndWordState.init c

private def HComMulWordState.addReq (s : HComMulWordState) (i : Fin 2) (mId : ℕ) (sp : MulSpec) :
    HComMulWordState :=
  if i = 0 then
    { s with
      req0 := (mId, sp) :: s.req0
      outRes0 := (mId, mkOutCredit sp.idU) :: s.outRes0
      outRes1 := (mId, mkOutCredit sp.idV) :: s.outRes1 }
  else
    { s with req1 := (mId, sp) :: s.req1 }

/-- Record the computed share pair `uv` for session `mId`. -/
@[expose] def HComMulWordState.addShares (s : HComMulWordState) (mId : ℕ) (uv : Bool × Bool) :
    HComMulWordState :=
  { s with flags := { s.flags with shares := (mId, uv) :: s.flags.shares } }

private def HComMulWordState.addOutCom (s : HComMulWordState) (i : Fin 2) (mId : ℕ) :
    HComMulWordState :=
  if i = 0 then
    { s with
      outRes0 := dropKey mId s.outRes0
      flags := { s.flags with outCom0 := mId :: s.flags.outCom0 } }
  else
    { s with
      outRes1 := dropKey mId s.outRes1
      flags := { s.flags with outCom1 := mId :: s.flags.outCom1 } }

private def HComMulWordState.addDeliv (s : HComMulWordState) (i : Fin 2) (mId : ℕ) :
    HComMulWordState :=
  if i = 0 then { s with flags := { s.flags with deliv0 := mId :: s.flags.deliv0 } }
  else { s with flags := { s.flags with deliv1 := mId :: s.flags.deliv1 } }

private def HComMulWordState.addAbort (s : HComMulWordState) (i : Fin 2) (mId : ℕ) :
    HComMulWordState :=
  if i = 0 then { s with flags := { s.flags with abort0 := mId :: s.flags.abort0 } }
  else { s with flags := { s.flags with abort1 := mId :: s.flags.abort1 } }

private def HComMulWordState.setBankBit (s : HComMulWordState) (i : Fin 2) (id : ℕ) (b : Bool) :
    HComMulWordState :=
  { s with hcomAnd := s.hcomAnd.setBankBit i id b }

/-! ### Word-state transitions and `fHComMulWord` -/

private def HComMulWordState.stepHComAnd (i : Fin 2) (x : HComAndInput) (s : HComMulWordState) :
    Option HComMulOutput × HComMulWordState :=
  let res := s.hcomAnd.stepInput i x
  (res.1.map HComAndOutput.toMul, { s with hcomAnd := res.2 })

/-- Word-state party-port transition matching `HComMulState.stepInput`. -/
def HComMulWordState.stepInput (i : Fin 2) (x : HComMulInput) (s : HComMulWordState) :
    Option HComMulOutput × HComMulWordState :=
  match x with
  | .commit id b => s.stepHComAnd i (.commit id b)
  | .openLin ids => s.stepHComAnd i (.openLin ids)
  | .queryCommit id =>
    if id < s.cap then s.stepHComAnd i (.queryCommit id) else (none, s)
  | .queryOpen ids =>
    if ids.all (· < s.cap) then s.stepHComAnd i (.queryOpen ids) else (none, s)
  | .proveAnd idA idB idD => s.stepHComAnd i (.proveAnd idA idB idD)
  | .queryAnd idA idB idD =>
    if idA < s.cap && idB < s.cap && idD < s.cap then s.stepHComAnd i (.queryAnd idA idB idD)
    else (none, s)
  | .reqMul mId sp =>
    if mId < s.cap && sp.inBounds s.cap && (s.reqLookup i mId).isNone then
      (none, s.addReq i mId sp)
    else (none, s)
  | .queryMul mId =>
    if mId < s.cap then
      if s.isDeliv i mId then
        match s.flags.shares.lookup mId with
        | some (u, v) => (some (.mulShare mId (if i = 0 then u else v)), s)
        | none => (none, s)
      else if s.isAbort i mId then (some .aborted, s)
      else (none, s)
    else (none, s)

private def HComMulWordState.pickMulShares (s : HComMulWordState) (coin a b cs : Bool) :
    Bool × Bool :=
  if !s.corrupt0 && !s.corrupt1 then (coin, coin ^^ (a && b))
  else if s.corrupt0 then (cs, cs ^^ (a && b))
  else (cs ^^ (a && b), cs)

/-- Whether multiplication session `mId` may compute shares in word state `s`: either both
parties are corrupted, or some honest party has not aborted `mId`. -/
@[expose] def HComMulWordState.canComputeMul (s : HComMulWordState) (mId : ℕ) : Bool :=
  (s.corrupt0 && s.corrupt1) ||
    (!s.corrupt0 && !s.flags.abort0.contains mId) ||
    (!s.corrupt1 && !s.flags.abort1.contains mId)

/-- Word-state `computeMul` transition with explicit coin `coin`. -/
def HComMulWordState.stepComputeMul (s : HComMulWordState) (coin : Bool) (mId : ℕ)
    (cs : Bool) : HComMulWordState :=
  if mId < s.cap && (s.flags.shares.lookup mId).isNone && s.canComputeMul mId then
    match s.req0.lookup mId, s.req1.lookup mId with
    | some sp0, some sp1 =>
      if sp0 == sp1 then
        match s.hcomAnd.hcom.bank0.bits.lookup sp0.idA,
            s.hcomAnd.hcom.bank1.bits.lookup sp0.idB with
        | some a, some b => s.addShares mId (s.pickMulShares coin a b cs)
        | _, _ => s
      else s
    | _, _ => s
  else s

/-- Word-state `commitMulOut` transition, releasing the prepaid output credit. -/
def HComMulWordState.stepCommitMulOut (s : HComMulWordState) (mId : ℕ) (i : Fin 2) :
    HComMulWordState :=
  if mId < s.cap && !s.isAbort i mId then
    match s.req0.lookup mId, s.flags.shares.lookup mId with
    | some sp, some (u, v) =>
      let idOut := if i = 0 then sp.idU else sp.idV
      let share := if i = 0 then u else v
      if ((s.hcomAnd.hcom.bank i).bits.lookup idOut).isNone &&
          ((s.outRes i).lookup mId == some (mkOutCredit idOut)) then
        (s.addOutCom i mId).setBankBit i idOut share
      else s
    | _, _ => s
  else s

/-- Word-state `deliverMul` transition. -/
def HComMulWordState.stepDeliverMul (s : HComMulWordState) (mId : ℕ) (i : Fin 2) :
    HComMulWordState :=
  if mId < s.cap && !s.isAbort i mId && !s.isDeliv i mId then
    match s.req0.lookup mId, s.flags.shares.lookup mId with
    | some sp, some (u, v) =>
      if (s.corrupt0 || s.flags.outCom0.contains mId) &&
          (s.corrupt1 || s.flags.outCom1.contains mId) &&
          (s.hcomAnd.hcom.bank0.bits.lookup sp.idU == some u) &&
          (s.hcomAnd.hcom.bank1.bits.lookup sp.idV == some v) then
        s.addDeliv i mId
      else s
    | _, _ => s
  else s

/-- Word-state `abortMul` transition. -/
def HComMulWordState.stepAbortMul (s : HComMulWordState) (mId : ℕ) (i : Fin 2) :
    HComMulWordState :=
  if mId < s.cap && (s.reqLookup i mId).isSome && !s.isDeliv i mId then s.addAbort i mId else s

/-- Word-state backdoor transition with explicit `computeMul` coin `coin`. -/
@[expose] def HComMulWordState.stepBackdoorWith (s : HComMulWordState) (coin : Bool)
    (q : HComMulBackdoor) : HComMulBackR × HComMulWordState :=
  match q with
  | .hcomAnd bq =>
    let res := s.hcomAnd.stepBackdoor bq
    (.hcomAnd res.1, { s with hcomAnd := res.2 })
  | .queryMul mId =>
    if mId < s.cap then
      (.mulStatus (mkMulReq (s.req0.lookup mId) (s.req1.lookup mId))
        (s.flags.shares.lookup mId).isSome
        (mkBool2 (s.flags.deliv0.contains mId) (s.flags.deliv1.contains mId))
        (mkBool2 (s.flags.abort0.contains mId) (s.flags.abort1.contains mId)), s)
    else
      (.mulStatus (fun _ => none) false (fun _ => false) (fun _ => false), s)
  | .computeMul mId cs => (.ack, s.stepComputeMul coin mId cs)
  | .commitMulOut mId i => (.ack, s.stepCommitMulOut mId i)
  | .deliverMul mId i => (.ack, s.stepDeliverMul mId i)
  | .abortMul mId i => (.ack, s.stepAbortMul mId i)

/-- Word-state backdoor transition matching `HComMulState.stepBackdoor`. -/
@[expose] def HComMulWordState.stepBackdoor (q : HComMulBackdoor) (s : HComMulWordState) :
    ProbComp (HComMulBackR × HComMulWordState) :=
  match q with
  | .computeMul _ _ =>
    if !s.corrupt0 && !s.corrupt1 then do
      let u ← unifBool
      pure (s.stepBackdoorWith u q)
    else pure (s.stepBackdoorWith false q)
  | _ => pure (s.stepBackdoorWith false q)

/-- Word-state ideal functionality corresponding to `fHComMul cap`. -/
def fHComMulWord (cap : ℕ → ℕ) :
    IdealFunctionality 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR where
  State := HComMulWordState
  init κ C := pure (HComMulWordState.init (cap κ) C)
  onInput i x s := pure (s.stepInput i x)
  onBackdoor q s := s.stepBackdoor q

/-! ### Reachable-state credit invariant and exact simulation -/

/-- Every recorded party-`0` request whose output slot in bank `i` is still uncommitted retains its
prepaid framing-credit entry in `outRes i`. -/
@[expose] def HComMulWordState.WF (s : HComMulWordState) : Prop :=
  ∀ (mId : ℕ) (sp : MulSpec) (i : Fin 2),
    s.req0.lookup mId = some sp →
    (s.hcomAnd.hcom.bank i).bits.lookup (if i = 0 then sp.idU else sp.idV) = none →
    (s.outRes i).lookup mId = some (mkOutCredit (if i = 0 then sp.idU else sp.idV))

private theorem lookup_dropKey {α : Type} (k a : ℕ) (l : List (ℕ × α)) :
    (dropKey k l).lookup a = if a = k then none else l.lookup a := by
  have h := List.lookup_filter_not_contains l [k] a
  have hpred : (fun e : ℕ × α => e.1 != k) = (fun e => !([k].contains e.1)) := by
    funext e
    by_cases he : e.1 = k <;> simp [he]
  simpa only [dropKey, hpred, List.contains_cons, List.contains_nil, Bool.or_false,
    beq_iff_eq] using h

/-- Party `0` is corrupt iff flag `corrupt0` is set. -/
theorem HComMulWordState.mem_corruptSet_zero (s : HComMulWordState) :
    (0 : Fin 2) ∈ s.corruptSet ↔ s.corrupt0 = true := by
  simp [HComMulWordState.corruptSet]

/-- Party `1` is corrupt iff flag `corrupt1` is set. -/
theorem HComMulWordState.mem_corruptSet_one (s : HComMulWordState) :
    (1 : Fin 2) ∈ s.corruptSet ↔ s.corrupt1 = true := by
  simp [HComMulWordState.corruptSet]

/-- The corruption set is empty iff both corruption flags are clear. -/
theorem HComMulWordState.corruptSet_eq_empty_iff (s : HComMulWordState) :
    s.corruptSet = ∅ ↔ (!s.corrupt0 && !s.corrupt1) = true := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    have h0 := mt (HComMulWordState.mem_corruptSet_zero s).mpr (h 0)
    have h1 := mt (HComMulWordState.mem_corruptSet_one s).mpr (h 1)
    cases hc0 : s.corrupt0 <;> cases hc1 : s.corrupt1 <;> simp_all
  · intro h i
    fin_cases i <;> simp_all [HComMulWordState.corruptSet]

/-- `toHComMulState` preserves the slot capacity. -/
theorem HComMulWordState.toHComMulState_cap (s : HComMulWordState) :
    s.toHComMulState.cap = s.cap := by
  simp [HComMulState.cap, HComMulWordState.toHComMulState, HComMulWordState.cap,
    HCom2WordState.toHCom2State, HCom2WordState.bank, HComWordState.toHComState]

/-- `toHComMulState` reads committed bits by association-list lookup. -/
theorem HComMulWordState.toHComMulState_bank_bits (s : HComMulWordState) (i : Fin 2) (id : ℕ) :
    (s.toHComMulState.hcomAnd.hcom.bank i).bits id = (s.hcomAnd.hcom.bank i).bits.lookup id := by
  simp [HComMulWordState.toHComMulState, HCom2WordState.toHCom2State, HComWordState.toHComState]

private theorem mkMulReq_apply (r0 r1 : Option MulSpec) (i : Fin 2) :
    mkMulReq r0 r1 i = if i = 0 then r0 else r1 := by
  fin_cases i <;> rfl

/-- `HComMulWordState.init` interprets to `HComMulState.init`. -/
theorem HComMulWordState.toHComMulState_init (c : ℕ) (C : Finset (Fin 2)) :
    (HComMulWordState.init c C).toHComMulState = HComMulState.init c C := by
  dsimp only [HComMulWordState.toHComMulState, HComMulWordState.init, HComMulState.init]
  congr 1
  · ext i
    fin_cases i <;> simp [HComMulWordState.corruptSet]
  · exact HComAndWordState.toHComAndState_init c
  · funext mId
    dsimp only [HComMulWordState.mulSlot]
    congr 1 <;>
      (funext i
       fin_cases i <;> rfl)

private theorem toHComMulState_eq_setMul {s s' : HComMulWordState} {mId : ℕ} {slot : MulSlot}
    (hc : s'.corruptSet = s.corruptSet) (hh : s'.hcomAnd = s.hcomAnd)
    (hself : s'.mulSlot mId = slot) (hne : ∀ k, k ≠ mId → s'.mulSlot k = s.mulSlot k) :
    s'.toHComMulState = s.toHComMulState.setMul mId slot := by
  dsimp only [HComMulWordState.toHComMulState, HComMulState.setMul]
  rw [hc, hh]
  congr 1
  funext k
  by_cases hk : k = mId
  · subst hk
    rw [Function.update_self, hself]
  · rw [Function.update_of_ne hk, hne k hk]

private theorem toHComMulState_addReq (s : HComMulWordState) (i : Fin 2) (mId : ℕ)
    (sp : MulSpec) :
    (s.addReq i mId sp).toHComMulState =
      s.toHComMulState.setMul mId
        { s.mulSlot mId with req := Function.update (s.mulSlot mId).req i (some sp) } := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    refine toHComMulState_eq_setMul rfl rfl ?_ (fun k hk => ?_)
  · simp only [HComMulWordState.addReq, ↓reduceIte, HComMulWordState.mulSlot,
      List.lookup_cons_eq_ite]
    congr 1
    funext j
    fin_cases j <;> rfl
  · simp [HComMulWordState.addReq, HComMulWordState.mulSlot, List.lookup_cons_eq_ite, hk]
  · simp only [HComMulWordState.addReq, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      HComMulWordState.mulSlot, List.lookup_cons_eq_ite]
    congr 1
    funext j
    fin_cases j <;> rfl
  · simp [HComMulWordState.addReq, HComMulWordState.mulSlot, List.lookup_cons_eq_ite, hk]

/-- `addShares` interprets to `HComMulState.setMul` on the `shares` field. -/
theorem HComMulWordState.toHComMulState_addShares (s : HComMulWordState) (mId : ℕ)
    (uv : Bool × Bool) :
    (s.addShares mId uv).toHComMulState =
      s.toHComMulState.setMul mId { s.mulSlot mId with shares := some uv } :=
  toHComMulState_eq_setMul rfl rfl
    (by simp [HComMulWordState.addShares, HComMulWordState.mulSlot])
    (fun k hk => by
      simp [HComMulWordState.addShares, HComMulWordState.mulSlot, List.lookup_cons_eq_ite, hk])

private theorem mkBool2_update_zero (b0 b1 : Bool) :
    Function.update (mkBool2 b0 b1) 0 true = mkBool2 true b1 := by
  funext j
  fin_cases j <;> rfl

private theorem mkBool2_update_one (b0 b1 : Bool) :
    Function.update (mkBool2 b0 b1) 1 true = mkBool2 b0 true := by
  funext j
  fin_cases j <;> rfl

private theorem toHComMulState_addOutCom (s : HComMulWordState) (i : Fin 2) (mId : ℕ) :
    (s.addOutCom i mId).toHComMulState =
      s.toHComMulState.setMul mId
        { s.mulSlot mId with
          outCommitted := Function.update (s.mulSlot mId).outCommitted i true } := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    refine toHComMulState_eq_setMul rfl rfl ?_ (fun k hk => ?_) <;>
    simp [HComMulWordState.addOutCom, HComMulWordState.mulSlot, mkBool2_update_zero,
      mkBool2_update_one, *]

private theorem toHComMulState_addDeliv (s : HComMulWordState) (i : Fin 2) (mId : ℕ) :
    (s.addDeliv i mId).toHComMulState =
      s.toHComMulState.setMul mId
        { s.mulSlot mId with delivered := Function.update (s.mulSlot mId).delivered i true } := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    refine toHComMulState_eq_setMul rfl rfl ?_ (fun k hk => ?_) <;>
    simp [HComMulWordState.addDeliv, HComMulWordState.mulSlot, mkBool2_update_zero,
      mkBool2_update_one, *]

private theorem toHComMulState_addAbort (s : HComMulWordState) (i : Fin 2) (mId : ℕ) :
    (s.addAbort i mId).toHComMulState =
      s.toHComMulState.setMul mId
        { s.mulSlot mId with aborted := Function.update (s.mulSlot mId).aborted i true } := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    refine toHComMulState_eq_setMul rfl rfl ?_ (fun k hk => ?_) <;>
    simp [HComMulWordState.addAbort, HComMulWordState.mulSlot, mkBool2_update_zero,
      mkBool2_update_one, *]

private theorem toHComMulState_setBankBit (s : HComMulWordState) (i : Fin 2) (id : ℕ) (b : Bool) :
    (s.setBankBit i id b).toHComMulState = s.toHComMulState.setBankBit i id b := by
  dsimp only [HComMulWordState.setBankBit, HComMulWordState.toHComMulState,
    HComMulState.setBankBit]
  congr 1
  rw [HComAndWordState.toHComAndState_setBankBit]

private theorem stepHComAnd_toHComMulState (i : Fin 2) (x : HComAndInput)
    (s : HComMulWordState) :
    let res := s.stepHComAnd i x
    (res.1, res.2.toHComMulState) = s.toHComMulState.stepHComAnd i x := by
  dsimp only [HComMulWordState.stepHComAnd, HComMulState.stepHComAnd]
  rcases Prod.ext_iff.mp (HComAndWordState.stepInput_toHComAndState i x s.hcomAnd) with ⟨h1, h2⟩
  refine Prod.ext (congrArg (Option.map HComAndOutput.toMul) h1) ?_
  dsimp only [HComMulWordState.toHComMulState]
  exact congrArg (fun h => ({ corrupt := s.corruptSet, hcomAnd := h, mulSlots := s.mulSlot } :
    HComMulState)) h2

/-- `HComMulWordState.stepInput` commutes with `toHComMulState`. -/
theorem HComMulWordState.stepInput_toHComMulState (i : Fin 2) (x : HComMulInput)
    (s : HComMulWordState) :
    let res := s.stepInput i x
    (res.1, res.2.toHComMulState) = s.toHComMulState.stepInput i x := by
  cases x with
  | commit _ _ | openLin _ | proveAnd _ _ _ => exact stepHComAnd_toHComMulState i _ s
  | queryCommit _ | queryOpen _ | queryAnd _ _ _ =>
    dsimp only [HComMulWordState.stepInput, HComMulState.stepInput]
    rw [HComMulWordState.toHComMulState_cap]
    split_ifs
    · exact stepHComAnd_toHComMulState i _ s
    · rfl
  | reqMul mId sp =>
    dsimp only [HComMulWordState.stepInput, HComMulState.stepInput]
    have hreq : (s.toHComMulState.mulSlots mId).req i = s.reqLookup i mId :=
      mkMulReq_apply _ _ i
    rw [HComMulWordState.toHComMulState_cap, hreq]
    split_ifs
    · exact Prod.ext rfl (toHComMulState_addReq s i mId sp)
    · rfl
  | queryMul mId =>
    dsimp only [HComMulWordState.stepInput, HComMulState.stepInput]
    rw [HComMulWordState.toHComMulState_cap]
    have hd : (s.toHComMulState.mulSlots mId).delivered i = s.isDeliv i mId := rfl
    have ha : (s.toHComMulState.mulSlots mId).aborted i = s.isAbort i mId := rfl
    have hsh : (s.toHComMulState.mulSlots mId).shares = s.flags.shares.lookup mId := rfl
    rw [hd, ha, hsh]
    cases s.flags.shares.lookup mId <;> split_ifs <;> rfl

private theorem stepComputeMul_coin_irrel (s : HComMulWordState) (coin : Bool) (mId : ℕ)
    (cs : Bool) (hc : (!s.corrupt0 && !s.corrupt1) = false) :
    s.stepComputeMul coin mId cs = s.stepComputeMul false mId cs := by
  simp only [HComMulWordState.stepComputeMul, HComMulWordState.pickMulShares, hc,
    Bool.false_eq_true, ↓reduceIte]

private theorem eval_stepBackdoor_eq (q : HComMulBackdoor) (s : HComMulWordState) :
    (s.stepBackdoor q).eval =
      unifBool.eval.bind (fun u => PMF.pure (s.stepBackdoorWith u q)) := by
  cases q with
  | computeMul mId cs =>
    dsimp only [HComMulWordState.stepBackdoor]
    by_cases hc : (!s.corrupt0 && !s.corrupt1) = true
    · simp only [hc, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
    · have hcf : (!s.corrupt0 && !s.corrupt1) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        HComMulWordState.stepBackdoorWith, stepComputeMul_coin_irrel s _ mId cs hcf,
        PMF.bind_const]
  | hcomAnd _ | queryMul _ | commitMulOut _ _ | deliverMul _ _ | abortMul _ _ =>
    simp [HComMulWordState.stepBackdoor, HComMulWordState.stepBackdoorWith, ProbComp.eval_pure,
      PMF.bind_const]

/-- `toHComMulState` maps `HComMulWordState.canComputeMul` to `HComMulState.canComputeMul`. -/
theorem HComMulWordState.toHComMulState_canComputeMul (s : HComMulWordState) (mId : ℕ) :
    s.toHComMulState.canComputeMul (s.toHComMulState.mulSlots mId) = s.canComputeMul mId := by
  have hc0 : decide ((0 : Fin 2) ∈ s.toHComMulState.corrupt) = s.corrupt0 :=
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (HComMulWordState.mem_corruptSet_zero s))
  have hc1 : decide ((1 : Fin 2) ∈ s.toHComMulState.corrupt) = s.corrupt1 :=
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (HComMulWordState.mem_corruptSet_one s))
  have hnc0 : decide ((0 : Fin 2) ∉ s.toHComMulState.corrupt) = !s.corrupt0 := by
    rw [decide_not, hc0]
  have hnc1 : decide ((1 : Fin 2) ∉ s.toHComMulState.corrupt) = !s.corrupt1 := by
    rw [decide_not, hc1]
  have ha0 : (s.toHComMulState.mulSlots mId).aborted 0 = s.flags.abort0.contains mId := rfl
  have ha1 : (s.toHComMulState.mulSlots mId).aborted 1 = s.flags.abort1.contains mId := rfl
  simp only [HComMulState.canComputeMul, HComMulWordState.canComputeMul, hc0, hc1, hnc0, hnc1, ha0,
    ha1]

private theorem eval_stepComputeMul_toHComMulState (mId : ℕ) (cs : Bool) (s : HComMulWordState) :
    (s.stepBackdoor (.computeMul mId cs)).eval.map
        (Prod.map _root_.id HComMulWordState.toHComMulState) =
      (s.toHComMulState.stepBackdoor (.computeMul mId cs)).eval := by
  rw [eval_stepBackdoor_eq, PMF.map_bind]
  dsimp only [HComMulWordState.stepBackdoorWith, HComMulWordState.stepComputeMul,
    HComMulState.stepBackdoor]
  rw [HComMulWordState.toHComMulState_cap, HComMulWordState.toHComMulState_canComputeMul]
  have hr0 : (s.toHComMulState.mulSlots mId).req 0 = s.req0.lookup mId := rfl
  have hr1 : (s.toHComMulState.mulSlots mId).req 1 = s.req1.lookup mId := rfl
  have hsh : (s.toHComMulState.mulSlots mId).shares = s.flags.shares.lookup mId := rfl
  have hb0 : ∀ id, (s.toHComMulState.hcomAnd.hcom.bank 0).bits id =
      s.hcomAnd.hcom.bank0.bits.lookup id := HComMulWordState.toHComMulState_bank_bits s 0
  have hb1 : ∀ id, (s.toHComMulState.hcomAnd.hcom.bank 1).bits id =
      s.hcomAnd.hcom.bank1.bits.lookup id := HComMulWordState.toHComMulState_bank_bits s 1
  simp only [hr0, hr1, hsh, hb0, hb1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    and_assoc]
  by_cases hcap : mId < s.cap
  · simp only [hcap, true_and, ↓reduceIte]
    by_cases hcond : (s.flags.shares.lookup mId).isNone = true ∧ s.canComputeMul mId = true
    · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
      cases s.req0.lookup mId <;> cases s.req1.lookup mId <;>
        try solve | simp [ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
      rename_i sp0 sp1
      by_cases hsp : sp0 = sp1
      · subst hsp
        simp only [↓reduceIte]
        cases s.hcomAnd.hcom.bank0.bits.lookup sp0.idA <;>
          cases s.hcomAnd.hcom.bank1.bits.lookup sp0.idB <;>
          try solve | simp [ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
        rename_i a b
        by_cases hempty : s.corruptSet = ∅
        · have hc := (HComMulWordState.corruptSet_eq_empty_iff s).mp hempty
          have he' : s.toHComMulState.corrupt = ∅ := hempty
          simp only [he', HComMulWordState.pickMulShares, hc, ↓reduceIte, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq,
            HComMulWordState.toHComMulState_addShares]
          rfl
        · have hc : (!s.corrupt0 && !s.corrupt1) = false :=
            Bool.eq_false_iff.mpr (mt (HComMulWordState.corruptSet_eq_empty_iff s).mpr hempty)
          have he' : s.toHComMulState.corrupt ≠ ∅ := hempty
          have hpick : ∀ u, s.pickMulShares u a b cs =
              s.toHComMulState.corruptMulShares a b cs := fun _ => by
            simp only [HComMulWordState.pickMulShares, hc, Bool.false_eq_true, ↓reduceIte,
              HComMulState.corruptMulShares, HComMulWordState.toHComMulState,
              HComMulWordState.mem_corruptSet_zero]
          simp only [he', hpick, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply,
            id_eq, HComMulWordState.toHComMulState_addShares, PMF.bind_const]
          rfl
      · simp [hsp, ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
    · simp only [hcond, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
      rfl
  · simp only [hcap, false_and, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
    rfl

private theorem stepCommitMulOut_toHComMulState (mId : ℕ) (i : Fin 2) (s : HComMulWordState)
    (hwf : s.WF) :
    pure (.ack, (s.stepCommitMulOut mId i).toHComMulState) =
      s.toHComMulState.stepBackdoor (.commitMulOut mId i) := by
  dsimp only [HComMulWordState.stepCommitMulOut, HComMulState.stepBackdoor]
  rw [HComMulWordState.toHComMulState_cap]
  have hr0 : (s.toHComMulState.mulSlots mId).req 0 = s.req0.lookup mId := rfl
  have hsh : (s.toHComMulState.mulSlots mId).shares = s.flags.shares.lookup mId := rfl
  have ha : (s.toHComMulState.mulSlots mId).aborted i = s.isAbort i mId := rfl
  rw [hr0, hsh, ha]
  by_cases hcap : mId < s.cap <;> by_cases hna : (!s.isAbort i mId) = true
  · have hg : (decide (mId < s.cap) && !s.isAbort i mId) = true := by
      rw [hna, decide_eq_true hcap, Bool.and_self]
    rw [ite_eq_left hg, ite_eq_left hcap, ite_eq_left hna]
    cases h0 : s.req0.lookup mId <;> cases hs : s.flags.shares.lookup mId <;> try rfl
    rename_i sp uv
    rcases uv with ⟨u, v⟩
    dsimp only
    rw [HComMulWordState.toHComMulState_bank_bits]
    by_cases hbit : (s.hcomAnd.hcom.bank i).bits.lookup (if i = 0 then sp.idU else sp.idV) = none
    · have hres := hwf mId sp i h0 hbit
      simp only [hbit, Option.isNone_none, hres, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        toHComMulState_setBankBit, toHComMulState_addOutCom]
      simp only [HComMulWordState.toHComMulState, HComMulWordState.mulSlot, hs]
    · have hne : ((s.hcomAnd.hcom.bank i).bits.lookup
          (if i = 0 then sp.idU else sp.idV)).isNone = false :=
        Option.isNone_eq_false_iff.mpr (Option.isSome_iff_ne_none.mpr hbit)
      simp [hbit, hne]
  all_goals simp [hcap, hna]

private theorem stepDeliverMul_toHComMulState (mId : ℕ) (i : Fin 2) (s : HComMulWordState) :
    pure (.ack, (s.stepDeliverMul mId i).toHComMulState) =
      s.toHComMulState.stepBackdoor (.deliverMul mId i) := by
  dsimp only [HComMulWordState.stepDeliverMul, HComMulState.stepBackdoor]
  rw [HComMulWordState.toHComMulState_cap]
  have ha : (s.toHComMulState.mulSlots mId).aborted i = s.isAbort i mId := rfl
  have hd : (s.toHComMulState.mulSlots mId).delivered i = s.isDeliv i mId := rfl
  have hr0 : (s.toHComMulState.mulSlots mId).req 0 = s.req0.lookup mId := rfl
  have hsh : (s.toHComMulState.mulSlots mId).shares = s.flags.shares.lookup mId := rfl
  rw [ha, hd, hr0, hsh]
  by_cases hcap : mId < s.cap <;>
    by_cases hok : (!s.isAbort i mId && !s.isDeliv i mId) = true
  · have hg : (decide (mId < s.cap) && !s.isAbort i mId && !s.isDeliv i mId) = true := by
      rw [Bool.and_assoc, hok, decide_eq_true hcap, Bool.and_self]
    rw [ite_eq_left hg, ite_eq_left hcap, ite_eq_left hok]
    cases h0 : s.req0.lookup mId <;> cases hs : s.flags.shares.lookup mId <;> try rfl
    rename_i sp uv
    rcases uv with ⟨u, v⟩
    dsimp only
    have hcond :
        (((s.corrupt0 || s.flags.outCom0.contains mId) &&
            (s.corrupt1 || s.flags.outCom1.contains mId) &&
            (s.hcomAnd.hcom.bank0.bits.lookup sp.idU == some u) &&
            (s.hcomAnd.hcom.bank1.bits.lookup sp.idV == some v)) = true) ↔
        (((0 : Fin 2) ∈ s.toHComMulState.corrupt ∨
            (s.toHComMulState.mulSlots mId).outCommitted 0 = true) ∧
          ((1 : Fin 2) ∈ s.toHComMulState.corrupt ∨
            (s.toHComMulState.mulSlots mId).outCommitted 1 = true) ∧
          (s.toHComMulState.hcomAnd.hcom.bank 0).bits sp.idU = some u ∧
          (s.toHComMulState.hcomAnd.hcom.bank 1).bits sp.idV = some v) := by
      rw [HComMulWordState.toHComMulState_bank_bits, HComMulWordState.toHComMulState_bank_bits]
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc,
        HComMulWordState.toHComMulState, HComMulWordState.mem_corruptSet_zero,
        HComMulWordState.mem_corruptSet_one,
        HComMulWordState.mulSlot, mkBool2, HCom2WordState.bank, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide]
    by_cases hc : ((s.corrupt0 || s.flags.outCom0.contains mId) &&
        (s.corrupt1 || s.flags.outCom1.contains mId) &&
        (s.hcomAnd.hcom.bank0.bits.lookup sp.idU == some u) &&
        (s.hcomAnd.hcom.bank1.bits.lookup sp.idV == some v)) = true
    · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc), toHComMulState_addDeliv]
      simp only [HComMulWordState.toHComMulState, HComMulWordState.mulSlot, hs]
    · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc)]
  all_goals
    simp [hcap, hok]

/-- On `WF` states, `HComMulWordState.stepBackdoor` commutes with `toHComMulState` in law. -/
theorem HComMulWordState.eval_stepBackdoor_toHComMulState (q : HComMulBackdoor)
    (s : HComMulWordState)
    (hwf : s.WF) :
    (s.stepBackdoor q).eval.map (Prod.map _root_.id HComMulWordState.toHComMulState) =
      (s.toHComMulState.stepBackdoor q).eval := by
  cases q with
  | hcomAnd bq =>
    simp only [HComMulWordState.stepBackdoor, HComMulWordState.stepBackdoorWith,
      HComMulState.stepBackdoor, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
    rcases Prod.ext_iff.mp (HComAndWordState.stepBackdoor_toHComAndState bq s.hcomAnd) with ⟨h1, h2⟩
    refine congrArg PMF.pure (Prod.ext (congrArg HComMulBackR.hcomAnd h1) ?_)
    dsimp only [HComMulWordState.toHComMulState]
    exact congrArg (fun h => ({ corrupt := s.corruptSet, hcomAnd := h, mulSlots := s.mulSlot } :
      HComMulState)) h2
  | queryMul mId =>
    simp only [HComMulWordState.stepBackdoor, HComMulWordState.stepBackdoorWith,
      HComMulState.stepBackdoor, HComMulWordState.toHComMulState_cap, ProbComp.eval_pure,
      PMF.pure_map]
    split_ifs <;> rfl
  | computeMul mId cs => exact eval_stepComputeMul_toHComMulState mId cs s
  | commitMulOut mId i =>
    simp only [HComMulWordState.stepBackdoor, HComMulWordState.stepBackdoorWith,
      ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
    rw [← stepCommitMulOut_toHComMulState mId i s hwf, ProbComp.eval_pure]
  | deliverMul mId i =>
    simp only [HComMulWordState.stepBackdoor, HComMulWordState.stepBackdoorWith,
      ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
    rw [← stepDeliverMul_toHComMulState mId i s, ProbComp.eval_pure]
  | abortMul mId i =>
    simp only [HComMulWordState.stepBackdoor, HComMulWordState.stepBackdoorWith,
      HComMulWordState.stepAbortMul, HComMulState.stepBackdoor, HComMulState.abortMulSlot,
      HComMulWordState.toHComMulState_cap, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
    have hreq : (s.toHComMulState.mulSlots mId).req i = s.reqLookup i mId := mkMulReq_apply _ _ i
    have hd : (s.toHComMulState.mulSlots mId).delivered i = s.isDeliv i mId := rfl
    rw [hreq, hd]
    by_cases hcap : mId < s.cap <;>
      by_cases hok : ((s.reqLookup i mId).isSome && !s.isDeliv i mId) = true
    · have hg :
          (decide (mId < s.cap) && (s.reqLookup i mId).isSome && !s.isDeliv i mId) = true := by
        rw [Bool.and_assoc, hok, decide_eq_true hcap, Bool.and_self]
      rw [ite_eq_left hg, ite_eq_left hcap, ite_eq_left hok]
      simp only [ProbComp.eval_pure, toHComMulState_addAbort]
      rfl
    all_goals simp [hcap, hok, ProbComp.eval_pure]

/-! ### Preservation of `WF` -/

private theorem wf_setHComAnd_of_bits_mono (s : HComMulWordState) (hwf : s.WF)
    (h' : HComAndWordState)
    (hmono : ∀ (k : Fin 2) (id : ℕ),
      (h'.hcom.bank k).bits.lookup id = none → (s.hcomAnd.hcom.bank k).bits.lookup id = none) :
    ({ s with hcomAnd := h' } : HComMulWordState).WF :=
  fun mId sp i hreq hnone => hwf mId sp i hreq (hmono i _ hnone)

private theorem wf_stepHComAnd (s : HComMulWordState) (hwf : s.WF) (i : Fin 2) (x : HComAndInput) :
    (s.stepHComAnd i x).2.WF := by
  refine wf_setHComAnd_of_bits_mono s hwf _ fun k id hnone => ?_
  have hsim := (Prod.ext_iff.mp (HComAndWordState.stepInput_toHComAndState i x s.hcomAnd)).2
  have h1 : ((s.hcomAnd.toHComAndState.stepInput i x).2.hcom.bank k).bits id = none := by
    rw [← hsim, HComAndWordState.toHComAndState_hcom]
    exact hnone
  have h2 := HComAndState.stepInput_bits_none_of_none _ i x h1
  rwa [HComAndWordState.toHComAndState_hcom] at h2

/-- `HComMulWordState.stepInput` preserves `WF`. -/
theorem HComMulWordState.wf_stepInput (s : HComMulWordState) (hwf : s.WF) (i : Fin 2)
    (x : HComMulInput) :
    (s.stepInput i x).2.WF := by
  cases x with
  | commit _ _ | openLin _ | proveAnd _ _ _ => exact wf_stepHComAnd s hwf i _
  | queryCommit _ | queryOpen _ | queryAnd _ _ _ =>
    dsimp only [HComMulWordState.stepInput]
    split_ifs
    · exact wf_stepHComAnd s hwf i _
    · exact hwf
  | reqMul mId sp =>
    dsimp only [HComMulWordState.stepInput]
    split_ifs
    · intro mId' sp' j hreq hnone
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · dsimp only [HComMulWordState.addReq, ↓reduceIte] at hreq hnone ⊢
        by_cases hm : mId' = mId
        · subst hm
          simp only [List.lookup_cons_eq_ite, ↓reduceIte, Option.some.injEq] at hreq
          subst sp'
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [HComMulWordState.outRes]
        · simp only [List.lookup_cons_eq_ite, hm, ↓reduceIte] at hreq
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
            simpa [HComMulWordState.outRes, List.lookup_cons_eq_ite, hm] using
              hwf mId' sp' _ hreq hnone
      · exact hwf mId' sp' j hreq hnone
    · exact hwf
  | queryMul mId =>
    dsimp only [HComMulWordState.stepInput]
    cases s.flags.shares.lookup mId <;> split_ifs <;> exact hwf

private theorem wf_stepCommitMulOut (s : HComMulWordState) (hwf : s.WF) (mId : ℕ) (i : Fin 2) :
    (s.stepCommitMulOut mId i).WF := by
  dsimp only [HComMulWordState.stepCommitMulOut]
  by_cases hcap : (decide (mId < s.cap) && !s.isAbort i mId) = true
  · rw [ite_eq_left hcap]
    cases h0 : s.req0.lookup mId with
    | none => exact hwf
    | some sp =>
      cases s.flags.shares.lookup mId with
      | none => exact hwf
      | some uv =>
        rcases uv with ⟨u, v⟩
        dsimp only
        by_cases hg : (((s.hcomAnd.hcom.bank i).bits.lookup
            (if i = 0 then sp.idU else sp.idV)).isNone &&
            ((s.outRes i).lookup mId ==
              some (mkOutCredit (if i = 0 then sp.idU else sp.idV)))) = true
        · rw [ite_eq_left hg]
          intro mId' sp' j hreq hnone
          have hreq' : s.req0.lookup mId' = some sp' := by
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact hreq
          have hbit : (s.hcomAnd.hcom.bank j).bits.lookup
              (if j = 0 then sp'.idU else sp'.idV) = none ∧
              ¬(j = i ∧ (if j = 0 then sp'.idU else sp'.idV) =
                (if i = 0 then sp.idU else sp.idV)) := by
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
              rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
              simp only [HComMulWordState.setBankBit, HComAndWordState.setBankBit,
                HCom2WordState.setBankBit, HComMulWordState.addOutCom, HCom2WordState.setBank,
                HCom2WordState.bank, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
                List.lookup_cons_eq_ite] at hnone ⊢
            · by_cases heq : sp'.idU = sp.idU <;> simp_all
            · exact ⟨hnone, fun h => absurd h.1 (by decide)⟩
            · exact ⟨hnone, fun h => absurd h.1 (by decide)⟩
            · by_cases heq : sp'.idV = sp.idV <;> simp_all
          have hprev := hwf mId' sp' j hreq' hbit.1
          by_cases hji : j = i
          · subst hji
            have hm : mId' ≠ mId := fun heq => by
              subst heq
              have hsp : sp' = sp := Option.some.inj (hreq'.symm.trans h0)
              subst hsp
              exact hbit.2 ⟨rfl, rfl⟩
            rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
              simpa [HComMulWordState.setBankBit, HComAndWordState.setBankBit,
                HComMulWordState.addOutCom, HComMulWordState.outRes, lookup_dropKey, hm] using
                hprev
          · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
              rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
              first | exact absurd rfl hji | exact hprev
        · rw [ite_eq_right hg]
          exact hwf
  · rw [ite_eq_right hcap]
    exact hwf

/-- `HComMulWordState.stepBackdoorWith` preserves `WF`. -/
theorem HComMulWordState.wf_stepBackdoorWith (s : HComMulWordState) (hwf : s.WF) (coin : Bool)
    (q : HComMulBackdoor) : (s.stepBackdoorWith coin q).2.WF := by
  cases q with
  | hcomAnd bq =>
    refine wf_setHComAnd_of_bits_mono s hwf _ fun k id hnone => ?_
    have hsim := (Prod.ext_iff.mp (HComAndWordState.stepBackdoor_toHComAndState bq s.hcomAnd)).2
    have h1 : ((s.hcomAnd.toHComAndState.stepBackdoor bq).2.hcom.bank k).bits id = none := by
      rw [← hsim, HComAndWordState.toHComAndState_hcom]
      exact hnone
    rw [HComAndState.stepBackdoor_bits, HComAndWordState.toHComAndState_hcom] at h1
    exact h1
  | queryMul _ =>
    dsimp only [HComMulWordState.stepBackdoorWith]
    split_ifs <;> exact hwf
  | computeMul mId cs =>
    dsimp only [HComMulWordState.stepBackdoorWith, HComMulWordState.stepComputeMul]
    split_ifs
    · cases s.req0.lookup mId <;> cases s.req1.lookup mId <;> try exact hwf
      dsimp only
      split_ifs
      · cases s.hcomAnd.hcom.bank0.bits.lookup _ <;>
          cases s.hcomAnd.hcom.bank1.bits.lookup _ <;> exact hwf
      · exact hwf
    · exact hwf
  | commitMulOut mId i => exact wf_stepCommitMulOut s hwf mId i
  | deliverMul mId i =>
    dsimp only [HComMulWordState.stepBackdoorWith, HComMulWordState.stepDeliverMul]
    split_ifs
    · cases s.req0.lookup mId <;> cases s.flags.shares.lookup mId <;> try exact hwf
      dsimp only
      split_ifs
      · fin_cases i <;> exact hwf
      · exact hwf
    · exact hwf
  | abortMul mId i =>
    dsimp only [HComMulWordState.stepBackdoorWith, HComMulWordState.stepAbortMul]
    split_ifs
    · fin_cases i <;> exact hwf
    · exact hwf

/-- `HComMulWordState.init` satisfies `WF`. -/
theorem HComMulWordState.wf_init (c : ℕ) (C : Finset (Fin 2)) : (HComMulWordState.init c C).WF := by
  intro _ _ _ hreq
  simp [HComMulWordState.init] at hreq

private theorem mem_support_stepBackdoor {q : HComMulBackdoor} {s : HComMulWordState}
    {r : HComMulBackR × HComMulWordState} (hr : r ∈ (s.stepBackdoor q).eval.support) :
    ∃ u : Bool, r = s.stepBackdoorWith u q := by
  rw [eval_stepBackdoor_eq] at hr
  supp_cases hr
  exact ⟨_, rfl⟩

/-- Exact UC execution equivalence between `fHComMulWord cap` and `fHComMul cap`. -/
theorem eval_exec_fHComMulWord_eq (cap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput AdvQ AdvR) (κ : ℕ)
    (z : List Bool) :
    (exec (fHComMulWord cap).toProtocol A C Z κ z).eval =
      (exec (fHComMul cap).toProtocol A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (fHComMulWord cap).toProtocol,
    exec_eq_exec_dummy (fHComMul cap).toProtocol]
  refine Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp
    (kernel_ucDummy_exact_indistinguishableWithin
      (π₁ := (fHComMulWord cap).toProtocol) (π₂ := (fHComMul cap).toProtocol)
      (fun _ _ => HComMulWordState.WF)
      (fun _ _ s => PMF.pure (HComMulWordState.toHComMulState s)) ?_ ?_ ?_ ?_
      (fun _ (_ : Unit) _ => True) κ () ⟨C, absorbAdversary C A Z, z⟩ trivial))
  · intro κ C
    simp [IdealFunctionality.toProtocol, fHComMul, fHComMulWord, ProbComp.eval_pure,
      HComMulWordState.toHComMulState_init]
  · intro κ C s hs
    simp only [IdealFunctionality.toProtocol, fHComMulWord, ProbComp.eval_pure] at hs
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hs
    exact HComMulWordState.wf_init (cap κ) C
  · intro κ C q s hs
    change HComMulWordState at s
    rcases q with ⟨i, x⟩ | bq <;>
      simp only [IdealFunctionality.toProtocol, fHComMulWord, fHComMul, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    · exact congrArg PMF.pure (HComMulWordState.stepInput_toHComMulState i x s)
    · exact HComMulWordState.eval_stepBackdoor_toHComMulState bq s hs
  · intro κ C q s hs y hy
    change HComMulWordState at s
    rcases q with ⟨i, x⟩ | bq
    · simp only [IdealFunctionality.toProtocol, fHComMulWord, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_pure] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact HComMulWordState.wf_stepInput s hs i x
    · simp only [IdealFunctionality.toProtocol, fHComMulWord, StateT.run,
        Machine.closeEval_sample] at hy
      obtain ⟨u, rfl⟩ := mem_support_stepBackdoor hy
      exact HComMulWordState.wf_stepBackdoorWith s hs u bq

/-! ### Polynomial-time transitions -/

@[local fun_prop]
private theorem computable_mkMulReq :
    ComputableInPolyTime (fun p : Option MulSpec × Option MulSpec => mkMulReq p.1 p.2)
      (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec)) encMulReq :=
  ComputableInPolyTime.of_eq fun _ => by simp [mkMulReq, encMulReq]

@[local fun_prop]
private theorem computable_mkBool2 :
    ComputableInPolyTime (fun p : Bool × Bool => mkBool2 p.1 p.2)
      (encProd encBool encBool) (encBitString 2) :=
  .of_finite _

@[local fun_prop]
private theorem computable_mkOutCredit :
    ComputableInPolyTime mkOutCredit encNat encOutCredit := by
  realize_ppt [mkOutCredit]

@[local fun_prop]
private theorem computable_dropKey_outCredit :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × OutCredit) => dropKey p.1 p.2)
      (encProd encNat (encList (encProd encNat encOutCredit)))
      (encList (encProd encNat encOutCredit)) := by
  have htest : ComputableInPolyTime (fun p : ℕ × (ℕ × OutCredit) => p.2.1 != p.1)
      (encProd encNat (encProd encNat encOutCredit)) encBool := by
    realize_ppt
  exact ComputableInPolyTime.filterWith htest (.fst _ _) (.snd _ _)

@[local fun_prop]
private theorem computable_mulSpec_inBounds :
    ComputableInPolyTime (fun p : ℕ × MulSpec => p.2.inBounds p.1)
      (encProd encNat encMulSpec) encBool := by
  have h : ComputableInPolyTime
      (fun p : ℕ × MulSpec =>
        decide (p.2.idA < p.1) && decide (p.2.idB < p.1) &&
        decide (p.2.idU < p.1) && decide (p.2.idV < p.1) &&
        !decide (p.2.idU = p.2.idA) && !decide (p.2.idV = p.2.idB))
      (encProd encNat encMulSpec) encBool := by
    realize_ppt
  refine h.of_enc_eq fun ⟨c, sp⟩ => congrArg encBool ?_
  apply Bool.eq_iff_iff.mpr
  simp [MulSpec.inBounds, and_assoc]

/-- Reading the slot capacity is polynomial-time. -/
@[fun_prop]
theorem computable_hcomMulWord_cap :
    ComputableInPolyTime HComMulWordState.cap encHComMulWordState encNat := by
  realize_ppt [HComMulWordState.cap]

/-- Reading commitment bank `i` is polynomial-time. -/
@[fun_prop]
theorem computable_hcomMulWord_bank :
    ComputableInPolyTime (fun p : HComMulWordState × Fin 2 => p.1.hcomAnd.hcom.bank p.2)
      (encProd encHComMulWordState (encFinEnum (Fin 2))) encHComWordState := by
  realize_ppt [HCom2WordState.bank]

@[local fun_prop]
private theorem computable_hcomMulWord_reqLookup :
    ComputableInPolyTime (fun p : HComMulWordState × Fin 2 × ℕ => p.1.reqLookup p.2.1 p.2.2)
      (encProd encHComMulWordState (encProd (encFinEnum (Fin 2)) encNat))
      (encSilentOption encMulSpec) := by
  realize_ppt [HComMulWordState.reqLookup]

@[local fun_prop]
private theorem computable_hcomMulWord_outRes :
    ComputableInPolyTime (fun p : HComMulWordState × Fin 2 => p.1.outRes p.2)
      (encProd encHComMulWordState (encFinEnum (Fin 2)))
      (encList (encProd encNat encOutCredit)) := by
  realize_ppt [HComMulWordState.outRes]

@[local fun_prop]
private theorem computable_hcomMulWord_isDeliv :
    ComputableInPolyTime (fun p : HComMulWordState × Fin 2 × ℕ => p.1.isDeliv p.2.1 p.2.2)
      (encProd encHComMulWordState (encProd (encFinEnum (Fin 2)) encNat)) encBool := by
  realize_ppt [HComMulWordState.isDeliv]

@[local fun_prop]
private theorem computable_hcomMulWord_isAbort :
    ComputableInPolyTime (fun p : HComMulWordState × Fin 2 × ℕ => p.1.isAbort p.2.1 p.2.2)
      (encProd encHComMulWordState (encProd (encFinEnum (Fin 2)) encNat)) encBool := by
  realize_ppt [HComMulWordState.isAbort]

@[local fun_prop]
private theorem computable_hcomMulWord_addReq :
    ComputableInPolyTime
      (fun p : HComMulWordState × Fin 2 × ℕ × MulSpec => p.1.addReq p.2.1 p.2.2.1 p.2.2.2)
      (encProd encHComMulWordState (encProd (encFinEnum (Fin 2)) (encProd encNat encMulSpec)))
      encHComMulWordState := by
  realize_ppt [HComMulWordState.addReq]

/-- `addShares` is polynomial-time. -/
@[fun_prop]
theorem computable_hcomMulWord_addShares :
    ComputableInPolyTime
      (fun p : HComMulWordState × ℕ × (Bool × Bool) => p.1.addShares p.2.1 p.2.2)
      (encProd encHComMulWordState (encProd encNat (encProd encBool encBool)))
      encHComMulWordState := by
  realize_ppt [HComMulWordState.addShares]

@[local fun_prop]
private theorem computable_hcomMulWord_addOutCom :
    ComputableInPolyTime (fun p : HComMulWordState × Fin 2 × ℕ => p.1.addOutCom p.2.1 p.2.2)
      (encProd encHComMulWordState (encProd (encFinEnum (Fin 2)) encNat))
      encHComMulWordState := by
  realize_ppt [HComMulWordState.addOutCom]

@[local fun_prop]
private theorem computable_hcomMulWord_addDeliv :
    ComputableInPolyTime (fun p : HComMulWordState × Fin 2 × ℕ => p.1.addDeliv p.2.1 p.2.2)
      (encProd encHComMulWordState (encProd (encFinEnum (Fin 2)) encNat))
      encHComMulWordState := by
  realize_ppt [HComMulWordState.addDeliv]

@[local fun_prop]
private theorem computable_hcomMulWord_addAbort :
    ComputableInPolyTime (fun p : HComMulWordState × Fin 2 × ℕ => p.1.addAbort p.2.1 p.2.2)
      (encProd encHComMulWordState (encProd (encFinEnum (Fin 2)) encNat))
      encHComMulWordState := by
  realize_ppt [HComMulWordState.addAbort]

@[local fun_prop]
private theorem computable_hcomMulWord_setBankBit :
    ComputableInPolyTime
      (fun p : HComMulWordState × Fin 2 × ℕ × Bool => p.1.setBankBit p.2.1 p.2.2.1 p.2.2.2)
      (encProd encHComMulWordState (encProd (encFinEnum (Fin 2)) (encProd encNat encBool)))
      encHComMulWordState := by
  have hset : ComputableInPolyTime
      (fun p : HComMulWordState × Fin 2 × ℕ × Bool =>
        p.1.hcomAnd.setBankBit p.2.1 p.2.2.1 p.2.2.2)
      (encProd encHComMulWordState (encProd (encFinEnum (Fin 2)) (encProd encNat encBool)))
      encHComAndWordState :=
    computable_hcomAndWord_setBankBit
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [HComMulWordState.setBankBit]

@[local fun_prop]
private theorem computable_hcomMulWord_stepHComAnd :
    ComputableInPolyTime
      (fun p : HComMulWordState × Fin 2 × HComAndInput => p.1.stepHComAnd p.2.1 p.2.2)
      (encProd encHComMulWordState (encProd (encFinEnum (Fin 2)) encHComAndInput))
      (encProd (encSilentOption encHComMulOutput) encHComMulWordState) := by
  have hAnd := computable_hcomAndWord_stepInput
  realize_ppt [HComMulWordState.stepHComAnd]

/-- `HComMulWordState.stepInput` is polynomial-time over `hcomMulPartyPort`. -/
theorem computable_hcomMulWord_stepInput :
    ComputableInPolyTime
      (fun p : (Fin 2 × HComMulInput) × HComMulWordState => p.2.stepInput p.1.1 p.1.2)
      (encProd hcomMulPartyPort.query encHComMulWordState)
      (encProd hcomMulPartyPort.reply encHComMulWordState) := by
  change ComputableInPolyTime _
    (encProd (encProd (encFinEnum (Fin 2)) encHComMulInput) encHComMulWordState)
    (encProd (encSilentOption encHComMulOutput) encHComMulWordState)
  have helim : ComputableInPolyTime
      (fun p : (HComMulWordState × Fin 2) × HComMulInput => p.1.1.stepInput p.1.2 p.2)
      (encProd (encProd encHComMulWordState (encFinEnum (Fin 2))) encHComMulInput)
      (encProd (encSilentOption encHComMulOutput) encHComMulWordState) := by
    refine (encHComMulInput_elim_polyTime
      (g0 := fun p : (HComMulWordState × Fin 2) × (ℕ × Bool) =>
        p.1.1.stepInput p.1.2 (.commit p.2.1 p.2.2))
      (g1 := fun p : (HComMulWordState × Fin 2) × List ℕ =>
        p.1.1.stepInput p.1.2 (.openLin p.2))
      (g2 := fun p : (HComMulWordState × Fin 2) × ℕ =>
        p.1.1.stepInput p.1.2 (.queryCommit p.2))
      (g3 := fun p : (HComMulWordState × Fin 2) × List ℕ =>
        p.1.1.stepInput p.1.2 (.queryOpen p.2))
      (g4 := fun p : (HComMulWordState × Fin 2) × (ℕ × ℕ × ℕ) =>
        p.1.1.stepInput p.1.2 (.proveAnd p.2.1 p.2.2.1 p.2.2.2))
      (g5 := fun p : (HComMulWordState × Fin 2) × (ℕ × ℕ × ℕ) =>
        p.1.1.stepInput p.1.2 (.queryAnd p.2.1 p.2.2.1 p.2.2.2))
      (g6 := fun p : (HComMulWordState × Fin 2) × (ℕ × MulSpec) =>
        p.1.1.stepInput p.1.2 (.reqMul p.2.1 p.2.2))
      (g7 := fun p : (HComMulWordState × Fin 2) × ℕ =>
        p.1.1.stepInput p.1.2 (.queryMul p.2))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
    all_goals realize_ppt [HComMulWordState.stepInput]
  have hperm : ComputableInPolyTime
      (fun p : (Fin 2 × HComMulInput) × HComMulWordState => ((p.2, p.1.1), p.1.2))
      (encProd (encProd (encFinEnum (Fin 2)) encHComMulInput) encHComMulWordState)
      (encProd (encProd encHComMulWordState (encFinEnum (Fin 2))) encHComMulInput) := by
    realize_ppt
  exact helim.comp hperm

@[local fun_prop]
private theorem computable_hcomMulWord_stepComputeMul :
    ComputableInPolyTime
      (fun p : (HComMulWordState × Bool) × (ℕ × Bool) =>
        p.1.1.stepComputeMul p.1.2 p.2.1 p.2.2)
      (encProd (encProd encHComMulWordState encBool) (encProd encNat encBool))
      encHComMulWordState := by
  realize_ppt [HComMulWordState.stepComputeMul, HComMulWordState.canComputeMul,
    HComMulWordState.pickMulShares]

@[local fun_prop]
private theorem computable_hcomMulWord_stepCommitMulOut :
    ComputableInPolyTime
      (fun p : HComMulWordState × (ℕ × Fin 2) => p.1.stepCommitMulOut p.2.1 p.2.2)
      (encProd encHComMulWordState (encProd encNat (encFinEnum (Fin 2))))
      encHComMulWordState := by
  realize_ppt [HComMulWordState.stepCommitMulOut]

@[local fun_prop]
private theorem computable_hcomMulWord_stepDeliverMul :
    ComputableInPolyTime
      (fun p : HComMulWordState × (ℕ × Fin 2) => p.1.stepDeliverMul p.2.1 p.2.2)
      (encProd encHComMulWordState (encProd encNat (encFinEnum (Fin 2))))
      encHComMulWordState := by
  realize_ppt [HComMulWordState.stepDeliverMul]

@[local fun_prop]
private theorem computable_hcomMulWord_stepAbortMul :
    ComputableInPolyTime
      (fun p : HComMulWordState × (ℕ × Fin 2) => p.1.stepAbortMul p.2.1 p.2.2)
      (encProd encHComMulWordState (encProd encNat (encFinEnum (Fin 2))))
      encHComMulWordState := by
  realize_ppt [HComMulWordState.stepAbortMul]

/-- `HComMulWordState.stepBackdoorWith` is polynomial-time over `hcomMulBackPort`. -/
theorem computable_hcomMulWord_stepBackdoorWith :
    ComputableInPolyTime
      (fun p : (HComMulBackdoor × HComMulWordState) × Bool => p.1.2.stepBackdoorWith p.2 p.1.1)
      (encProd (encProd hcomMulBackPort.query encHComMulWordState) encBool)
      (encProd hcomMulBackPort.reply encHComMulWordState) := by
  have hAnd := computable_hcomAndWord_stepBackdoor
  change ComputableInPolyTime _
    (encProd (encProd encHComMulBackdoor encHComMulWordState) encBool)
    (encProd encHComMulBackR encHComMulWordState)
  have helim : ComputableInPolyTime
      (fun p : (HComMulWordState × Bool) × HComMulBackdoor => p.1.1.stepBackdoorWith p.1.2 p.2)
      (encProd (encProd encHComMulWordState encBool) encHComMulBackdoor)
      (encProd encHComMulBackR encHComMulWordState) := by
    refine (encHComMulBackdoor_elim_polyTime
      (g0 := fun p : (HComMulWordState × Bool) × HComAndBackdoor =>
        p.1.1.stepBackdoorWith p.1.2 (.hcomAnd p.2))
      (g1 := fun p : (HComMulWordState × Bool) × ℕ =>
        p.1.1.stepBackdoorWith p.1.2 (.queryMul p.2))
      (g2 := fun p : (HComMulWordState × Bool) × (ℕ × Bool) =>
        p.1.1.stepBackdoorWith p.1.2 (.computeMul p.2.1 p.2.2))
      (g3 := fun p : (HComMulWordState × Bool) × (ℕ × Fin 2) =>
        p.1.1.stepBackdoorWith p.1.2 (.commitMulOut p.2.1 p.2.2))
      (g4 := fun p : (HComMulWordState × Bool) × (ℕ × Fin 2) =>
        p.1.1.stepBackdoorWith p.1.2 (.deliverMul p.2.1 p.2.2))
      (g5 := fun p : (HComMulWordState × Bool) × (ℕ × Fin 2) =>
        p.1.1.stepBackdoorWith p.1.2 (.abortMul p.2.1 p.2.2))
      ?_ ?_ ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, q⟩ => by cases q <;> rfl
    all_goals realize_ppt [HComMulWordState.stepBackdoorWith]
  have hperm : ComputableInPolyTime
      (fun p : (HComMulBackdoor × HComMulWordState) × Bool => ((p.1.2, p.2), p.1.1))
      (encProd (encProd encHComMulBackdoor encHComMulWordState) encBool)
      (encProd (encProd encHComMulWordState encBool) encHComMulBackdoor) := by
    realize_ppt
  exact helim.comp hperm

/-! ### Encoded-state growth bounds -/

private theorem length_encMulFlagsWord (f : MulFlagsWord) :
    (encMulFlagsWord f).length =
      2 * (encList (encProd encNat (encProd encBool encBool)) f.shares).length +
      2 * (encList encNat f.outCom0).length +
      2 * (encList encNat f.outCom1).length +
      2 * (encList encNat f.deliv0).length +
      2 * (encList encNat f.deliv1).length +
      2 * (encList encNat f.abort0).length +
      (encList encNat f.abort1).length + 6 := by
  enc_len [encMulFlagsWord_apply, encMulFlagsWordFields]

/-- Encoded length of `HComMulWordState` by fields. -/
theorem length_encHComMulWordState (s : HComMulWordState) :
    (encHComMulWordState s).length =
      2 * (encList (encProd encNat encMulSpec) s.req0).length +
      2 * (encList (encProd encNat encMulSpec) s.req1).length +
      2 * (encList (encProd encNat encOutCredit) s.outRes0).length +
      2 * (encList (encProd encNat encOutCredit) s.outRes1).length +
      2 * (encMulFlagsWord s.flags).length +
      (encHComAndWordState s.hcomAnd).length + 11 := by
  enc_len [encHComMulWordState_apply, encHComMulWordStateFields]

private theorem length_encOutCredit_mk (id : ℕ) :
    (encOutCredit (mkOutCredit id)).length = 9 * (encNat id).length + 4 := by
  enc_len [mkOutCredit, encOutCredit]

private theorem length_hcomAndInput_le_hcomMulInput (x : HComAndInput) :
    (encHComAndInput x).length ≤ (encHComMulInput (match x with
      | .commit id b => .commit id b
      | .openLin ids => .openLin ids
      | .queryCommit id => .queryCommit id
      | .queryOpen ids => .queryOpen ids
      | .proveAnd a b d => .proveAnd a b d
      | .queryAnd a b d => .queryAnd a b d)).length := by
  cases x <;> rw [encHComAndInput_apply, encHComMulInput_apply] <;>
    enc_len [encHComAndInput_toSum, encHComMulInput_toSum]

private theorem length_stepHComAnd_le (i : Fin 2) {x : HComAndInput} {y : HComMulInput}
    (hin : (encHComAndInput x).length ≤ (encHComMulInput y).length) (s : HComMulWordState) :
    (encHComMulWordState (s.stepHComAnd i x).2).length ≤
      (encHComMulWordState s).length + 64 * (hcomMulPartyPort.query (i, y)).length + 192 := by
  have h1 := length_encHComAndWordState_stepInput_le (i, x) s.hcomAnd
  have h2 : (hcomAndPartyPort.query (i, x)).length ≤ (hcomMulPartyPort.query (i, y)).length := by
    change (encProd (encFinEnum (Fin 2)) encHComAndInput (i, x)).length ≤
      (encProd (encFinEnum (Fin 2)) encHComMulInput (i, y)).length
    enc_len [hin]
  dsimp only [HComMulWordState.stepHComAnd]
  rw [length_encHComMulWordState, length_encHComMulWordState]
  dsimp only at h1 ⊢
  omega

private theorem length_addReq_le (s : HComMulWordState) (i : Fin 2) (mId : ℕ) (sp : MulSpec) :
    (encHComMulWordState (s.addReq i mId sp)).length ≤
      (encHComMulWordState s).length +
        64 * (hcomMulPartyPort.query (i, .reqMul mId sp)).length + 192 := by
  have hq : (encNat mId).length + (encMulSpec sp).length ≤
      (hcomMulPartyPort.query (i, .reqMul mId sp)).length := by
    change (encNat mId).length + (encMulSpec sp).length ≤
      (encProd (encFinEnum (Fin 2)) encHComMulInput (i, .reqMul mId sp)).length
    enc_len [encHComMulInput_apply, encHComMulInput_toSum]
  have hsp : (encNat sp.idU).length + (encNat sp.idV).length ≤ (encMulSpec sp).length := by
    rw [encMulSpec_apply]
    enc_len [encMulSpecFields]
  have hcU := length_encOutCredit_mk sp.idU
  have hcV := length_encOutCredit_mk sp.idV
  dsimp only [HComMulWordState.addReq]
  split_ifs <;>
    (rw [length_encHComMulWordState, length_encHComMulWordState]
     dsimp only
     enc_len [encList_cons, hcU, hcV, hsp, hq])

/-- `stepInput` grows the encoded state linearly in the party query. -/
theorem HComMulWordState.length_stepInput_le (q : Fin 2 × HComMulInput) (s : HComMulWordState) :
    (encHComMulWordState (s.stepInput q.1 q.2).2).length ≤
      (encHComMulWordState s).length + 64 * (hcomMulPartyPort.query q).length + 192 := by
  rcases q with ⟨i, x⟩
  cases x with
  | commit id b =>
    exact length_stepHComAnd_le i (length_hcomAndInput_le_hcomMulInput (.commit id b)) s
  | openLin ids =>
    exact length_stepHComAnd_le i (length_hcomAndInput_le_hcomMulInput (.openLin ids)) s
  | proveAnd a b d =>
    exact length_stepHComAnd_le i (length_hcomAndInput_le_hcomMulInput (.proveAnd a b d)) s
  | queryCommit id =>
    dsimp only [HComMulWordState.stepInput]
    split_ifs
    · exact length_stepHComAnd_le i (length_hcomAndInput_le_hcomMulInput (.queryCommit id)) s
    · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | queryOpen ids =>
    dsimp only [HComMulWordState.stepInput]
    split_ifs
    · exact length_stepHComAnd_le i (length_hcomAndInput_le_hcomMulInput (.queryOpen ids)) s
    · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | queryAnd a b d =>
    dsimp only [HComMulWordState.stepInput]
    split_ifs
    · exact length_stepHComAnd_le i (length_hcomAndInput_le_hcomMulInput (.queryAnd a b d)) s
    · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | reqMul mId sp =>
    dsimp only [HComMulWordState.stepInput]
    split_ifs
    · exact length_addReq_le s i mId sp
    · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | queryMul mId =>
    dsimp only [HComMulWordState.stepInput]
    cases s.flags.shares.lookup mId <;> split_ifs <;>
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

private theorem length_addOutCom_setBankBit_le (s : HComMulWordState) (i : Fin 2)
    (mId idOut : ℕ) (share : Bool) (hres : (s.outRes i).lookup mId = some (mkOutCredit idOut)) :
    (encHComMulWordState ((s.addOutCom i mId).setBankBit i idOut share)).length ≤
      (encHComMulWordState s).length + 192 := by
  have hdrop : (encList (encProd encNat encOutCredit) (dropKey mId (s.outRes i))).length +
        (2 * (encProd encNat encOutCredit (mId, mkOutCredit idOut)).length + 1) ≤
      (encList (encProd encNat encOutCredit) (s.outRes i)).length :=
    length_encList_filter_add_le _ _ (List.mem_of_lookup_eq_some hres) (bne_self_eq_false' ..)
  have hpair : (encProd encNat encOutCredit (mId, mkOutCredit idOut)).length =
      2 * (encNat mId).length + 9 * (encNat idOut).length + 5 := by
    enc_len [length_encOutCredit_mk idOut]
  rw [hpair] at hdrop
  have hbank := length_encHComAndWordState_setBankBit_le s.hcomAnd i idOut share
  have hcons : ∀ l : List ℕ, (encList encNat (mId :: l)).length =
      (encList encNat l).length + 2 * (encNat mId).length + 1 :=
    fun l => by enc_len [encList_cons]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    (simp only [HComMulWordState.setBankBit,
       HComMulWordState.addOutCom, HComMulWordState.outRes,
       ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hdrop ⊢
     rw [length_encHComMulWordState, length_encHComMulWordState,
       length_encMulFlagsWord, length_encMulFlagsWord]
     dsimp only
     rw [hcons]
     omega)

private theorem length_stepCommitMulOut_le (s : HComMulWordState) (mId : ℕ) (i : Fin 2) :
    (encHComMulWordState (s.stepCommitMulOut mId i)).length ≤
      (encHComMulWordState s).length + 192 := by
  dsimp only [HComMulWordState.stepCommitMulOut]
  by_cases hcap : (decide (mId < s.cap) && !s.isAbort i mId) = true
  · rw [ite_eq_left hcap]
    cases s.req0.lookup mId with
    | none => exact Nat.le_add_right _ _
    | some sp =>
      cases s.flags.shares.lookup mId with
      | none => exact Nat.le_add_right _ _
      | some uv =>
        rcases uv with ⟨u, v⟩
        dsimp only
        by_cases hg : (((s.hcomAnd.hcom.bank i).bits.lookup
            (if i = 0 then sp.idU else sp.idV)).isNone &&
            ((s.outRes i).lookup mId ==
              some (mkOutCredit (if i = 0 then sp.idU else sp.idV)))) = true
        · rw [ite_eq_left hg]
          exact length_addOutCom_setBankBit_le s i mId _ _
            (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hg).2)
        · rw [ite_eq_right hg]
          exact Nat.le_add_right _ _
  · rw [ite_eq_right hcap]
    exact Nat.le_add_right _ _

private theorem length_addFlag_le (s : HComMulWordState) (f' : MulFlagsWord) (mId : ℕ)
    (q : HComMulBackdoor) (hm : (encNat mId).length ≤ (hcomMulBackPort.query q).length)
    (hf : (encMulFlagsWord f').length ≤
      (encMulFlagsWord s.flags).length + 8 * (encNat mId).length + 32) :
    (encHComMulWordState { s with flags := f' }).length ≤
      (encHComMulWordState s).length + 64 * (hcomMulBackPort.query q).length + 192 := by
  rw [length_encHComMulWordState, length_encHComMulWordState]
  dsimp only
  omega

/-- `addShares` grows the encoded state linearly in the `computeMul` query. -/
theorem HComMulWordState.length_addShares_le (s : HComMulWordState) (mId : ℕ) (cs : Bool)
    (uv : Bool × Bool) :
    (encHComMulWordState (s.addShares mId uv)).length ≤
      (encHComMulWordState s).length +
        64 * (hcomMulBackPort.query (.computeMul mId cs)).length + 192 := by
  refine length_addFlag_le s _ mId _ ?_ ?_
  · change (encNat mId).length ≤ (encHComMulBackdoor (.computeMul mId cs)).length
    enc_len [encHComMulBackdoor_apply, encHComMulBackdoor_toSum]
  · rw [length_encMulFlagsWord, length_encMulFlagsWord]
    dsimp only
    enc_len [encList_cons]

private theorem length_addFlagList_le (s : HComMulWordState) (isDeliv : Bool) (i : Fin 2)
    (mId : ℕ) :
    (encHComMulWordState (if isDeliv then s.addDeliv i mId else s.addAbort i mId)).length ≤
      (encHComMulWordState s).length +
        64 * (hcomMulBackPort.query
          (if isDeliv then .deliverMul mId i else .abortMul mId i)).length + 192 := by
  have hm : (encNat mId).length ≤ (hcomMulBackPort.query
      (if isDeliv then .deliverMul mId i else .abortMul mId i)).length := by
    cases isDeliv <;>
      (simp only [↓reduceIte, Bool.false_eq_true]
       change (encNat mId).length ≤ (encHComMulBackdoor _).length
       enc_len [encHComMulBackdoor_apply, encHComMulBackdoor_toSum])
  cases isDeliv <;>
    simp only [HComMulWordState.addDeliv, HComMulWordState.addAbort, ↓reduceIte,
      Bool.false_eq_true] at hm ⊢ <;>
    split_ifs <;>
    (refine length_addFlag_le s _ mId _ hm ?_
     rw [length_encMulFlagsWord, length_encMulFlagsWord]
     dsimp only
     enc_len [encList_cons])

/-- `stepBackdoorWith` grows the encoded state linearly in the backdoor query. -/
theorem HComMulWordState.length_stepBackdoorWith_le (coin : Bool) (q : HComMulBackdoor)
    (s : HComMulWordState) :
    (encHComMulWordState (s.stepBackdoorWith coin q).2).length ≤
      (encHComMulWordState s).length + 64 * (hcomMulBackPort.query q).length + 192 := by
  cases q with
  | hcomAnd bq =>
    have h1 := length_encHComAndWordState_stepBackdoor_le bq s.hcomAnd
    have h2 : (hcomAndBackPort.query bq).length ≤ (hcomMulBackPort.query (.hcomAnd bq)).length := by
      change (encHComAndBackdoor bq).length ≤ (encHComMulBackdoor (.hcomAnd bq)).length
      enc_len [encHComMulBackdoor_apply, encHComMulBackdoor_toSum]
    dsimp only [HComMulWordState.stepBackdoorWith]
    rw [length_encHComMulWordState, length_encHComMulWordState]
    dsimp only
    omega
  | queryMul _ =>
    dsimp only [HComMulWordState.stepBackdoorWith]
    split_ifs <;> exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | computeMul mId cs =>
    dsimp only [HComMulWordState.stepBackdoorWith, HComMulWordState.stepComputeMul]
    cases s.req0.lookup mId <;> cases s.req1.lookup mId <;>
      dsimp only <;> split_ifs <;> try omega
    cases s.hcomAnd.hcom.bank0.bits.lookup _ with
    | none => exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    | some _ =>
      cases s.hcomAnd.hcom.bank1.bits.lookup _ with
      | none => exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      | some _ => exact HComMulWordState.length_addShares_le s mId cs _
  | commitMulOut mId i =>
    have h := length_stepCommitMulOut_le s mId i
    dsimp only [HComMulWordState.stepBackdoorWith]
    omega
  | deliverMul mId i =>
    dsimp only [HComMulWordState.stepBackdoorWith, HComMulWordState.stepDeliverMul]
    have hself : (encHComMulWordState s).length ≤
        (encHComMulWordState s).length +
          64 * (hcomMulBackPort.query (.deliverMul mId i)).length + 192 := by omega
    cases s.req0.lookup mId with
    | none => split_ifs <;> exact hself
    | some sp =>
      cases s.flags.shares.lookup mId with
      | none => split_ifs <;> exact hself
      | some uv =>
        dsimp only
        split_ifs
        · exact length_addFlagList_le s true i mId
        all_goals exact hself
  | abortMul mId i =>
    dsimp only [HComMulWordState.stepBackdoorWith, HComMulWordState.stepAbortMul]
    split_ifs
    · exact length_addFlagList_le s false i mId
    · omega

/-! ### Strict-PPT certificate -/

private theorem onBackdoor_wordStep_isPPTOn (cap : ℕ → ℕ) :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep hcomMulBackPort (WordCodec.ofDecoder hcomMulWordStateDecoder)
        (fHComMulWord cap).onBackdoor) := by
  have _ := hcomMulBackPort.queryDecoder.computableInPolyTime
  have _ := hcomMulWordStateDecoder.computableInPolyTime
  have hdec : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × Bool =>
        ((hcomMulBackPort.queryDecoder.decode p.1.1, hcomMulWordStateDecoder.decode p.1.2), p.2))
      (encProd (encProd encBits encBits) encBool)
      (encProd (encProd hcomMulBackPort.query encHComMulWordState) encBool) := by
    realize_ppt
  have hW : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × Bool =>
        let r := (hcomMulWordStateDecoder.decode p.1.2).stepBackdoorWith p.2
          (hcomMulBackPort.queryDecoder.decode p.1.1)
        (hcomMulBackPort.reply r.1, encHComMulWordState r.2))
      (encProd (encProd encBits encBits) encBool) (encProd encBits encBits) :=
    (computable_hcomMulWord_stepBackdoorWith.comp hdec).of_enc_eq fun _ => rfl
  refine ((isPPTOn_uniform_bool (encProd encBits encBits)).map_pair hW).congr fun p => ?_
  dsimp only [IdealFunctionality.wordStep, fHComMulWord, StateT.run, WordCodec.ofDecoder]
  rw [ProbComp.eval_bind, ProbComp.eval_map, eval_stepBackdoor_eq, PMF.map_bind,
    ProbComp.eval_uniform, eval_unifBool]
  simp only [ProbComp.eval_pure, PMF.pure_map]

private noncomputable def fHComMulWordCert {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (fHComMulWord cap).PPTCertificate hcomMulPartyPort hcomMulBackPort :=
  have hc0 : ComputableInPolyTime (fun C : Finset (Fin 2) => decide ((0 : Fin 2) ∈ C))
      (encFinite (Finset (Fin 2))) encBool := .of_finite _
  have hc1 : ComputableInPolyTime (fun C : Finset (Fin 2) => decide ((1 : Fin 2) ∈ C))
      (encFinite (Finset (Fin 2))) encBool := .of_finite _
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) => HComMulWordState.init (cap p.1) p.2)
      (encProd encUnary (encFinite (Finset (Fin 2)))) encHComMulWordState := by
    realize_ppt [HComMulWordState.init, HComAndWordState.init, HCom2WordState.init,
      HComWordState.init]
  { stateCodec := WordCodec.ofDecoder hcomMulWordStateDecoder
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      dsimp only [fHComMulWord]
      simp only [map_pure]
      rfl
    onInput := IdealFunctionality.wordStep_isPPTOn hcomMulWordStateDecoder
      (fun p : (Fin 2 × HComMulInput) × HComMulWordState => p.2.stepInput p.1.1 p.1.2)
      (fun q => (fHComMulWord cap).onInput q.1 q.2) (fun _ _ => rfl)
      computable_hcomMulWord_stepInput
    onBackdoor := onBackdoor_wordStep_isPPTOn cap
    normalize := hcomMulWordStateDecoder.computableInPolyTime.encoding_comp
    growth := fun req =>
      64 * ((hcomMulPartyPort.query (hcomMulPartyPort.queryDecoder.decode req)).length +
        (hcomMulBackPort.query (hcomMulBackPort.queryDecoder.decode req)).length) + 192
    growth_poly := ((PolyBounded.const 64).mul
      (hcomMulPartyPort.queryDecoder.computableInPolyTime.polyBounded_length.add
        hcomMulBackPort.queryDecoder.computableInPolyTime.polyBounded_length)).add (.const 192)
    preserve_onInput := fun req s result hres => by
      simp only [fHComMulWord, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact (HComMulWordState.length_stepInput_le _ s).trans (by
        dsimp only
        omega)
    preserve_onBackdoor := fun req s result hres => by
      simp only [fHComMulWord, StateT.run] at hres
      obtain ⟨u, rfl⟩ := mem_support_stepBackdoor hres
      exact (HComMulWordState.length_stepBackdoorWith_le u _ s).trans (by
        dsimp only
        omega) }

/-- In the word-port UC model over `(hcomMulPartyPort, hcomMulBackPort)`, `fHComMulWord cap` is
uniform strict PPT whenever `cap` is computable in polynomial time from unary `κ` to binary
`encNat`. -/
theorem fHComMulWord_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    (fHComMulWord cap).IsPPT hcomMulPartyPort hcomMulBackPort :=
  ⟨fHComMulWordCert hcap⟩

private theorem length_encHComAndOutput_toMul_le (o : Option HComAndOutput) :
    (encSilentOption encHComMulOutput (o.map HComAndOutput.toMul)).length ≤
      2 * (encSilentOption encHComAndOutput o).length + 4 := by
  cases o with
  | none => decide
  | some a =>
    rw [Option.map_some, encOption_some, encOption_some, encHComMulOutput_apply,
      encHComAndOutput_apply]
    cases a <;>
      · dsimp only [HComAndOutput.toMul]
        enc_len [encHComAndOutput_toSum, encHComMulOutput_toSum, encUnit_apply]

private theorem length_reply_stepHComAnd_le (i : Fin 2) {x : HComAndInput} {y : HComMulInput}
    (hin : (encHComAndInput x).length ≤ (encHComMulInput y).length) (s : HComMulWordState) :
    (hcomMulPartyPort.reply (s.stepHComAnd i x).1).length ≤
      32 * (hcomMulPartyPort.query (i, y)).length + 80 := by
  have h1 := length_encHComAndWordState_reply_stepInput_le (i, x) s.hcomAnd
  have h2 : (hcomAndPartyPort.query (i, x)).length ≤ (hcomMulPartyPort.query (i, y)).length := by
    change (encProd (encFinEnum (Fin 2)) encHComAndInput _).length ≤
      (encProd (encFinEnum (Fin 2)) encHComMulInput _).length
    enc_len [hin]
  have h3 := length_encHComAndOutput_toMul_le (s.hcomAnd.stepInput i x).1
  change (encSilentOption encHComMulOutput
    ((s.hcomAnd.stepInput i x).1.map HComAndOutput.toMul)).length ≤ _
  change (encSilentOption encHComAndOutput (s.hcomAnd.stepInput i x).1).length ≤ _ at h1
  omega

/-- `stepInput` replies are linear in the party query. -/
theorem HComMulWordState.length_reply_stepInput_le (i : Fin 2) (x : HComMulInput)
    (s : HComMulWordState) :
    (hcomMulPartyPort.reply (s.stepInput i x).1).length ≤
      32 * (hcomMulPartyPort.query (i, x)).length + 80 := by
  have hNone : (hcomMulPartyPort.reply none).length ≤ 80 := by decide
  have hAb : (hcomMulPartyPort.reply (some .aborted)).length ≤ 80 := by decide
  cases x with
  | commit id b =>
    exact length_reply_stepHComAnd_le i (length_hcomAndInput_le_hcomMulInput (.commit id b)) s
  | openLin ids =>
    exact length_reply_stepHComAnd_le i (length_hcomAndInput_le_hcomMulInput (.openLin ids)) s
  | proveAnd a b d =>
    exact length_reply_stepHComAnd_le i (length_hcomAndInput_le_hcomMulInput (.proveAnd a b d)) s
  | queryCommit id =>
    dsimp only [HComMulWordState.stepInput]
    split_ifs
    · exact length_reply_stepHComAnd_le i
        (length_hcomAndInput_le_hcomMulInput (.queryCommit id)) s
    · exact hNone.trans (Nat.le_add_left 80 _)
  | queryOpen ids =>
    dsimp only [HComMulWordState.stepInput]
    split_ifs
    · exact length_reply_stepHComAnd_le i (length_hcomAndInput_le_hcomMulInput (.queryOpen ids)) s
    · exact hNone.trans (Nat.le_add_left 80 _)
  | queryAnd idA idB idD =>
    dsimp only [HComMulWordState.stepInput]
    split_ifs
    · exact length_reply_stepHComAnd_le i
        (length_hcomAndInput_le_hcomMulInput (.queryAnd idA idB idD)) s
    · exact hNone.trans (Nat.le_add_left 80 _)
  | reqMul _ _ =>
    dsimp only [HComMulWordState.stepInput]
    split_ifs <;> exact hNone.trans (Nat.le_add_left 80 _)
  | queryMul mId =>
    dsimp only [HComMulWordState.stepInput]
    have hm : (encNat mId).length ≤ (hcomMulPartyPort.query (i, .queryMul mId)).length := by
      change (encNat mId).length ≤ (encProd (encFinEnum (Fin 2)) encHComMulInput _).length
      rw [length_encProd, encHComMulInput_apply]
      enc_len [encHComMulInput_toSum]
    split_ifs
    all_goals
      first
      | exact hNone.trans (Nat.le_add_left 80 _)
      | exact hAb.trans (Nat.le_add_left 80 _)
      | (cases s.flags.shares.lookup mId with
        | none => exact hNone.trans (Nat.le_add_left 80 _)
        | some _ =>
          change (encSilentOption encHComMulOutput (some _)).length ≤ _
          rw [encOption_some, encHComMulOutput_apply]
          enc_len [encHComMulOutput_toSum])

private theorem length_reqLookup_two_le_encList (mId : ℕ) (l : List (ℕ × MulSpec)) :
    2 * (encSilentOption encMulSpec (l.lookup mId)).length ≤
      (encList (encProd encNat encMulSpec) l).length + 2 := by
  cases hlk : l.lookup mId with
  | none => simp
  | some sp =>
    have hmem := length_two_encElem_le_encList (encProd encNat encMulSpec)
      (List.mem_of_lookup_eq_some hlk)
    rw [encOption_some]
    enc_len at hmem ⊢

/-- `stepBackdoorWith` replies are bounded by the encoded state plus a linear query term. -/
theorem HComMulWordState.length_reply_stepBackdoorWith_le (u : Bool) (bq : HComMulBackdoor)
    (s : HComMulWordState) :
    (hcomMulBackPort.reply (s.stepBackdoorWith u bq).1).length ≤
      (encHComMulWordState s).length + 64 * (hcomMulBackPort.query bq).length + 256 := by
  have hS := length_encHComMulWordState s
  have hAck : (hcomMulBackPort.reply .ack).length ≤ 256 := by decide
  have hMulNil : (hcomMulBackPort.reply
      (.mulStatus (fun _ => none) false (fun _ => false) (fun _ => false))).length ≤ 256 := by
    decide
  cases bq with
  | hcomAnd aq =>
    have ha := length_encHComAndWordState_reply_stepBackdoor_le aq s.hcomAnd
    have hq : (hcomAndBackPort.query aq).length ≤ (hcomMulBackPort.query (.hcomAnd aq)).length := by
      change (encHComAndBackdoor aq).length ≤ (encHComMulBackdoor (.hcomAnd aq)).length
      rw [encHComMulBackdoor_apply]
      enc_len [encHComMulBackdoor_toSum]
    dsimp only [HComMulWordState.stepBackdoorWith]
    change (encHComMulBackR (.hcomAnd (s.hcomAnd.stepBackdoor aq).1)).length ≤ _
    change (encSilentOption encHComAndOutput (s.hcomAnd.stepBackdoor aq).1).length ≤ _ at ha
    rw [encHComMulBackR_apply]
    enc_len [encHComMulBackR_toSum]
  | queryMul mId =>
    dsimp only [HComMulWordState.stepBackdoorWith]
    change (encHComMulBackR _).length ≤ _
    split_ifs
    · have hr0 := length_reqLookup_two_le_encList mId s.req0
      have hr1 := length_reqLookup_two_le_encList mId s.req1
      have hmr : (encMulReq (mkMulReq (s.req0.lookup mId) (s.req1.lookup mId))).length =
          2 * (encSilentOption encMulSpec (s.req0.lookup mId)).length +
          (encSilentOption encMulSpec (s.req1.lookup mId)).length + 1 := by
        change (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec)
          (s.req0.lookup mId, s.req1.lookup mId)).length = _
        rw [length_encProd]
        dsimp only
        omega
      have h21 : ∀ b0 b1 : Bool, (encBitString 2 (mkBool2 b0 b1)).length = 2 := fun b0 b1 => by
        cases b0 <;> cases b1 <;> rfl
      rw [encHComMulBackR_apply]
      enc_len [encHComMulBackR_toSum, hmr, h21]
    · exact hMulNil.trans (Nat.le_add_left 256 _)
  | computeMul _ _ | commitMulOut _ _ | deliverMul _ _ | abortMul _ _ =>
    exact hAck.trans (Nat.le_add_left 256 _)

private theorem length_corruptRouter_fHComMulWord_step_le {cap : ℕ → ℕ} (p : PPTParam 2)
    (q : (Fin 2 × HComMulInput) ⊕ RoutedNetQ 2 HComMulInput HComMulBackdoor)
    (s : HComMulWordState)
    (r : protocolSpec 2 HComMulInput HComMulOutput (RoutedNetQ 2 HComMulInput HComMulBackdoor)
      (RoutedNetR HComMulOutput HComMulBackR) q)
    (s' : HComMulWordState)
    (hy : (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((UC.corruptRouter p.corrupted
        ((fHComMulWord cap).toProtocol p.secParam p.corrupted)).handle q).run s))) :
    ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).reply q r).length ≤
      (encHComMulWordState s).length +
        64 * ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).request q).length +
          256 ∧
    (encHComMulWordState s').length ≤
      (encHComMulWordState s).length +
        64 * ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).request q).length +
          256 := by
  have h0 : (hcomMulPartyPort.reply none).length = 0 := rfl
  have hSumNone : (hcomMulIdealNetPort.reply (Sum.inl none)).length ≤ 16 := by
    decide
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · by_cases hi : i ∈ p.corrupted
    · simp only [UC.corruptRouter, IdealFunctionality.toProtocol, fHComMulWord, hi,
        ↓reduceIte, StateT.run_pure] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
      constructor
      · simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net, h0, Nat.zero_le]
      · omega
    · dsimp only [UC.corruptRouter, UC.routeCorrupt, IdealFunctionality.toProtocol, fHComMulWord,
        StateT.run] at hy
      simp only [hi, ↓reduceIte, ProbOracleComp.sample_pure] at hy
      have heq := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
      have hrep := heq.1 ▸ HComMulWordState.length_reply_stepInput_le i x s
      have hst := heq.2 ▸ HComMulWordState.length_stepInput_le (i, x) s
      simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
        Sum.elim_inl] at hrep hst ⊢
      constructor <;> omega
  · by_cases hi : i ∈ p.corrupted
    · dsimp only [UC.corruptRouter, UC.routeNet, IdealFunctionality.toProtocol, fHComMulWord] at hy
      simp only [hi, ↓reduceIte, StateT.run_map] at hy
      dsimp only [StateT.run] at hy
      rw [ProbOracleComp.sample_pure, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_pure] at hy
      obtain ⟨⟨r0, s0⟩, hmem, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hmemEq : r0 = (s.stepInput i x).1 ∧ s0 = (s.stepInput i x).2 :=
        Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hmem)
      have hrep := hmemEq.1 ▸ HComMulWordState.length_reply_stepInput_le i x s
      have hst := hmemEq.2 ▸ HComMulWordState.length_stepInput_le (i, x) s
      simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net, WordPort.sum,
        Sum.elim_inr, encSum_inl, List.length_cons]
      constructor <;> omega
    · simp only [UC.corruptRouter, UC.routeNet, IdealFunctionality.toProtocol, fHComMulWord, hi,
        ↓reduceIte, StateT.run_pure] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
      exact ⟨hSumNone.trans (Nat.le_add_left _ _ |>.trans (Nat.le_add_right _ _)), by omega⟩
  · dsimp only [UC.corruptRouter, UC.routeNet, IdealFunctionality.toProtocol, fHComMulWord] at hy
    rw [StateT.run_map] at hy
    dsimp only [StateT.run] at hy
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, ← ProbOracleComp.lowerWith,
      ProbOracleComp.lowerWith_sample] at hy
    obtain ⟨⟨r0, s0⟩, hmem, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    have hmem' : (r0, s0) ∈ (s.stepBackdoor bq).eval.support := by
      simpa only [OracleComp.support, ProbOracleComp.support_sample] using hmem
    obtain ⟨u, hu⟩ := mem_support_stepBackdoor hmem'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have huEq : r0 = (s.stepBackdoorWith u bq).1 ∧ s0 = (s.stepBackdoorWith u bq).2 :=
      Prod.mk.inj hu
    have hrep := huEq.1 ▸ HComMulWordState.length_reply_stepBackdoorWith_le u bq s
    have hst := huEq.2 ▸ HComMulWordState.length_stepBackdoorWith_le u bq s
    simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net, WordPort.sum,
      Sum.elim_inr, encSum_inr, List.length_cons]
    constructor <;> omega

/-- Uniform strict-PPT certificate for `corruptRouter C ((fHComMulWord cap).toProtocol κ C)`
with explicit linear-in-request reply and encoded-state growth bounds for downstream
`PPTCertificate.isPPT_comp_of_steady` consumers. -/
theorem fHComMulWord_exists_linear_cert {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∃ cert : PPTCertificate
      (fun κ C => UC.corruptRouter C ((fHComMulWord cap).toProtocol κ C))
      WordInterface.empty
      (WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort),
      ∀ (p : PPTParam 2) q s
        (y : protocolSpec 2 HComMulInput HComMulOutput (RoutedNetQ 2 HComMulInput HComMulBackdoor)
          (RoutedNetR HComMulOutput HComMulBackR) q ×
          ((fHComMulWord cap).toProtocol p.secParam p.corrupted).State),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
          (((UC.corruptRouter p.corrupted
            ((fHComMulWord cap).toProtocol p.secParam p.corrupted)).handle q).run s)) →
        ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).reply q y.1).length ≤
          ((cert.codec p.secParam p.corrupted).enc s).length +
            64 * ((WordInterface.protocol hcomMulPartyPort
              hcomMulIdealNetPort).request q).length + 256 ∧
        ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
          ((cert.codec p.secParam p.corrupted).enc s).length +
            64 * ((WordInterface.protocol hcomMulPartyPort
              hcomMulIdealNetPort).request q).length + 256 := by
  have hparty : ComputableInPolyTime (fun w => (hcomMulPartyPort.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)) :=
    (ComputableInPolyTime.of_finite (fun i : Fin 2 => i)).comp
      ((ComputableInPolyTime.fst _ _).comp hcomMulPartyPort.queryDecoder.computableInPolyTime)
  let cert : PPTCertificate
      (fun κ C => UC.corruptRouter C ((fHComMulWord cap).toProtocol κ C))
      WordInterface.empty
      (WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort) :=
    (fHComMulWordCert hcap).toProtocol.routeCorrupt hparty
  refine ⟨cert, fun p q s y hy => ?_⟩
  rcases y with ⟨r, s'⟩
  exact length_corruptRouter_fHComMulWord_step_le p q s r s' hy

/-! ### Checked non-vacuity witnesses -/

/- `fHComMulWord_exists_linear_cert` instantiates cleanly on constant slot capacity `4`,
yielding a `PPTCertificate` with explicit linear-in-request reply and state bounds. -/
private example :
    ∃ cert : PPTCertificate
      (fun κ C => UC.corruptRouter C ((fHComMulWord (fun _ => 4)).toProtocol κ C))
      WordInterface.empty
      (WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort),
      ∀ (p : PPTParam 2) q s
        (y : protocolSpec 2 HComMulInput HComMulOutput
          (RoutedNetQ 2 HComMulInput HComMulBackdoor)
          (RoutedNetR HComMulOutput HComMulBackR) q ×
          ((fHComMulWord (fun _ => 4)).toProtocol p.secParam p.corrupted).State),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
          (((UC.corruptRouter p.corrupted
            ((fHComMulWord (fun _ => 4)).toProtocol p.secParam p.corrupted)).handle
            q).run s)) →
        ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).reply q y.1).length ≤
          ((cert.codec p.secParam p.corrupted).enc s).length +
            64 * ((WordInterface.protocol hcomMulPartyPort
              hcomMulIdealNetPort).request q).length + 256 ∧
        ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
          ((cert.codec p.secParam p.corrupted).enc s).length +
            64 * ((WordInterface.protocol hcomMulPartyPort
              hcomMulIdealNetPort).request q).length + 256 :=
  fHComMulWord_exists_linear_cert (.const 4)

/- Boundary check (`cap = 0`): `fHComMulWord_exists_linear_cert (.const 0)` yields a concrete
certificate and bounds a `corruptRouter` query on the initial state `HComMulWordState.init 0 ∅`. -/
private example :
    ∃ cert : PPTCertificate
      (fun κ C => UC.corruptRouter C ((fHComMulWord (fun _ => 0)).toProtocol κ C))
      WordInterface.empty
      (WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort),
      ∀ (y : protocolSpec 2 HComMulInput HComMulOutput
          (RoutedNetQ 2 HComMulInput HComMulBackdoor)
          (RoutedNetR HComMulOutput HComMulBackR) (.inl (0, .queryMul 0)) ×
          ((fHComMulWord (fun _ => 0)).toProtocol 0 ∅).State),
        let p : PPTParam 2 := ⟨0, 0, ∅⟩
        let s : ((fHComMulWord (fun _ => 0)).toProtocol 0 ∅).State :=
          HComMulWordState.init 0 ∅
        y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
          (((UC.corruptRouter p.corrupted
            ((fHComMulWord (fun _ => 0)).toProtocol p.secParam p.corrupted)).handle
            (.inl (0, .queryMul 0))).run s)) →
        ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).reply
            (.inl (0, .queryMul 0)) y.1).length ≤
          ((cert.codec p.secParam p.corrupted).enc s).length +
            64 * ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).request
              (.inl (0, .queryMul 0))).length + 256 ∧
        ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
          ((cert.codec p.secParam p.corrupted).enc s).length +
            64 * ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).request
              (.inl (0, .queryMul 0))).length + 256 := by
  obtain ⟨cert, hcert⟩ := fHComMulWord_exists_linear_cert (.const 0)
  exact ⟨cert, fun y hy => hcert ⟨0, 0, ∅⟩ (.inl (0, .queryMul 0))
    (HComMulWordState.init 0 ∅) y hy⟩

/- `fHComMulWord_isPPT` instantiates on a constant slot capacity and lifts to a strict-PPT
protocol via `IdealFunctionality.IsPPT.toProtocol`. -/
private example :
    (fHComMulWord (fun _ => 4)).toProtocol.IsPPT hcomMulPartyPort hcomMulBackPort :=
  (fHComMulWord_isPPT (.const 4)).toProtocol

/- Word-state multiplication trace (with committed input bits placed via `setBankBit` since
`HComAndWordState.stepInput` is opaque across the module boundary): both parties hold `true`,
request `mId = 0`, compute shares `(true, false)` with coin `true`, release both prepaid credits
via `commitMulOut`, deliver to party `1`, and read back `mulShare 0 false`. -/
private example :
    let sp : MulSpec := ⟨0, 1, 2, 3⟩
    let s0 := HComMulWordState.init 4 ∅
    let s1 := s0.setBankBit 0 0 true
    let s2 := s1.setBankBit 1 1 true
    let s3 := (s2.stepInput 0 (.reqMul 0 sp)).2
    let s4 := (s3.stepInput 1 (.reqMul 0 sp)).2
    let s5 := (s4.stepBackdoorWith true (.computeMul 0 false)).2
    let s6 := (s5.stepBackdoorWith false (.commitMulOut 0 0)).2
    let s7 := (s6.stepBackdoorWith false (.commitMulOut 0 1)).2
    let s8 := (s7.stepBackdoorWith false (.deliverMul 0 1)).2
    let s9 := (((HComMulWordState.init 4 {0}).setBankBit 0 0 true).stepInput 1 (.reqMul 0 sp)).2
    let s10 := ((s9.stepAbortMul 0 1).setBankBit 1 1 true |>.stepInput 0 (.reqMul 0 sp)).2
    (s8.stepInput 1 (.queryMul 0)).1 = some (.mulShare 0 false) ∧
      s8.outRes0 = [] ∧ s8.outRes1 = [] ∧
      s0.stepAbortMul 0 0 = s0 ∧
      (s10.stepComputeMul false 0 false).flags.shares = [] :=
  ⟨by decide, by decide, by decide, rfl, by decide⟩

end Cslib.Crypto.Protocols.UC

end
