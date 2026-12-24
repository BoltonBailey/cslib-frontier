/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing

/-!
# Ideal Two-Party XOR-Homomorphic Commitment with Cross-Party Multiplication (`fHComMul`)

This module defines the two-party ideal functionality `fHComMul (cap : ℕ → ℕ)` extending
`fHComAnd cap` (`CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment`) with
cross-party committed bit multiplication in this library's static-corruption, pull-only,
call-bounded UC execution model (`CslibFrontier.Crypto.Protocols.UC.Execution`).

## Functionality overview

`fHComMul cap` exports all bidirectional XOR-homomorphic bit-commitment and unilateral
committed-AND operations of `fHComAnd cap`, plus cross-party multiplication sessions indexed by
`mId < cap κ`:

* Both parties submit `reqMul mId idA idB idU idV` (write-once per `(mId, party)`) naming committed
  input slots `idA` (in bank `0`, bit `a`) and `idB` (in bank `1`, bit `b`) and output share slots
  `idU` (bank `0`) and `idV` (bank `1`), all `< cap κ` with `idU ≠ idA` and `idV ≠ idB`.
* Once both parties agree on `(idA, idB, idU, idV)`, both `idA` (bank `0`) and `idB` (bank `1`)
  are committed, and not both parties have already aborted `mId`
  (`!(slot.aborted 0 && slot.aborted 1)`), the backdoor action `computeMul mId corruptShare` fixes
  additive shares `(u, v)` satisfying `u ^^ v = (a && b)`:
  - when both parties are honest (`C = ∅`), `u` is sampled uniformly via `unifBool` and
    `v := u ^^ (a && b)`;
  - when `0 ∈ C`, `u := corruptShare` and `v := u ^^ (a && b)`;
  - when `0 ∉ C` and `1 ∈ C`, `v := corruptShare` and `u := v ^^ (a && b)`.
* Per-party `commitMulOut mId i` commits non-aborted party `i`'s (`!slot.aborted i`) computed share
  (`u` for `i = 0`, `v` for `i = 1`) into bank `i`'s output slot (`idU` or `idV`) when unused and
  records `MulSlot.outCommitted i = true`, so subsequent `openLin`, `proveAnd`, or `reqMul` calls
  can immediately reference the committed share. Once `abortMul mId i` sets `slot.aborted i`,
  `commitMulOut mId i` is a no-op and cannot mutate bank `i`.
* Per-party `deliverMul mId i` marks `mId` delivered to undelivered, non-aborted party `i` once
  both `idU` (bank `0`) and `idV` (bank `1`) hold the computed shares `(u, v)` and every honest
  party's output slot was freshly written by this session's `commitMulOut` (preventing
  equality-test leaks on pre-committed or reused honest output slots, while still allowing a
  corrupt party to commit its own share via `commit`), so party `i` reads
  `some (.mulShare mId share)` on `queryMul mId`.
* Per-party `abortMul mId i` sets a sticky abort flag for undelivered party `i` (persisting
  already-delivered outputs). Backdoor `queryMul mId` exposes only request/computed/delivery/abort
  metadata and never leaks share bits.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MulSpec`, `HComMulInput`, `HComMulOutput`, `HComMulBackdoor`,
  `HComMulBackR`, `MulSlot`, `HComMulState`: interface, backdoor, and state types for `fHComMul`.
* `Cslib.Crypto.Protocols.UC.fHComMul`: the two-party ideal functionality.

## Main results

* `Cslib.Crypto.Protocols.UC.fHComMul_isBounded`,
  `Cslib.Crypto.Protocols.UC.fHComMul_polyBounded`: constant call-budget bound `1` (`unifBool` on
  honest `computeMul`, `0` calls everywhere else).
* `Cslib.Crypto.Protocols.UC.HComMulState.stepInput_corrupt`,
  `Cslib.Crypto.Protocols.UC.HComMulState.stepInput_queryCommit_snd`,
  `Cslib.Crypto.Protocols.UC.HComMulState.stepInput_queryOpen_snd`,
  `Cslib.Crypto.Protocols.UC.HComMulState.stepInput_queryAnd_snd`,
  `Cslib.Crypto.Protocols.UC.HComMulState.stepInput_queryMul_snd`: corruption-set and read-only
  query preservation for `HComMulState.stepInput`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and ideal
  functionalities in this library's call-bounded static-corruption port model.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: UC
  homomorphic bit commitment interface extended here.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial

/-! ### Interface, backdoor, and state types -/

/-- Specification of one cross-party committed multiplication: multiply bank `0`'s `idA` by bank
`1`'s `idB`, placing additive shares into bank `0`'s `idU` and bank `1`'s `idV`. -/
structure MulSpec : Type where
  /-- Input commitment slot in bank `0`. -/
  idA : ℕ
  /-- Input commitment slot in bank `1`. -/
  idB : ℕ
  /-- Output share commitment slot in bank `0`. -/
  idU : ℕ
  /-- Output share commitment slot in bank `1`. -/
  idV : ℕ
  deriving DecidableEq, Repr

/-- Whether every slot in a `MulSpec` lies strictly below `c` with distinct output slots. -/
def MulSpec.inBounds (c : ℕ) (sp : MulSpec) : Bool :=
  decide (sp.idA < c ∧ sp.idB < c ∧ sp.idU < c ∧ sp.idV < c ∧ sp.idU ≠ sp.idA ∧ sp.idV ≠ sp.idB)

/-- Party inputs to `fHComMul`: all `fHComAnd` commands plus `reqMul` and `queryMul`. -/
inductive HComMulInput : Type
  | commit (id : ℕ) (b : Bool)
  | openLin (ids : List ℕ)
  | queryCommit (id : ℕ)
  | queryOpen (ids : List ℕ)
  | proveAnd (idA idB idD : ℕ)
  | queryAnd (idA idB idD : ℕ)
  | reqMul (mId : ℕ) (spec : MulSpec)
  | queryMul (mId : ℕ)
  deriving DecidableEq, Repr

/-- Party outputs of `fHComMul`: extends `HComAndOutput` with `mulShare`. -/
inductive HComMulOutput : Type
  | committed (id : ℕ)
  | openedLin (ids : List ℕ) (val : Bool)
  | andVerified (sender : Fin 2) (idA idB idD : ℕ)
  | mulShare (mId : ℕ) (share : Bool)
  | aborted
  deriving DecidableEq, Repr

/-- Embed `HComAndOutput` into `HComMulOutput`. -/
def HComAndOutput.toMul : HComAndOutput → HComMulOutput
  | .committed id => .committed id
  | .openedLin ids v => .openedLin ids v
  | .andVerified sender idA idB idD => .andVerified sender idA idB idD
  | .aborted => .aborted

/-- Backdoor queries of `fHComMul`. -/
inductive HComMulBackdoor : Type
  | hcomAnd (q : HComAndBackdoor)
  | queryMul (mId : ℕ)
  | computeMul (mId : ℕ) (corruptShare : Bool)
  | commitMulOut (mId : ℕ) (party : Fin 2)
  | deliverMul (mId : ℕ) (party : Fin 2)
  | abortMul (mId : ℕ) (party : Fin 2)
  deriving DecidableEq, Repr

/-- Non-leaking backdoor replies of `fHComMul`. -/
inductive HComMulBackR : Type
  | hcomAnd (out : Option HComAndOutput)
  | mulStatus (req : Fin 2 → Option MulSpec) (computed : Bool)
      (delivered aborted : Fin 2 → Bool)
  | ack

/-- Per-session state of one cross-party multiplication slot `mId` in `fHComMul`. -/
@[ext]
structure MulSlot : Type where
  /-- Write-once multiplication specification requested by each party. -/
  req : Fin 2 → Option MulSpec := fun _ => none
  /-- Computed additive share pair `(u, v)` once `computeMul` has fired. -/
  shares : Option (Bool × Bool) := none
  /-- Per-party flag recording that this session's `commitMulOut` freshly wrote the output slot. -/
  outCommitted : Fin 2 → Bool := fun _ => false
  /-- Per-party delivery flags (monotone; persist after abort). -/
  delivered : Fin 2 → Bool := fun _ => false
  /-- Per-party sticky abort flags. -/
  aborted : Fin 2 → Bool := fun _ => false

/-- Private state of `fHComMul cap`. -/
@[ext]
structure HComMulState : Type where
  /-- Static corruption set captured at initialization. -/
  corrupt : Finset (Fin 2)
  /-- Underlying `fHComAnd` state (bidirectional commitment banks + unilateral AND slots). -/
  hcomAnd : HComAndState
  /-- Per-session cross-party multiplication slots indexed by `mId < cap`. -/
  mulSlots : ℕ → MulSlot := fun _ => {}

/-- Initial `HComMulState` with capacity `c` and corruption set `C`. -/
def HComMulState.init (c : ℕ) (C : Finset (Fin 2)) : HComMulState :=
  { corrupt := C, hcomAnd := HComAndState.init c }

/-- Slot capacity of `HComMulState` (read from bank `0`). -/
def HComMulState.cap (s : HComMulState) : ℕ :=
  (s.hcomAnd.hcom.bank 0).cap

/-- Update multiplication slot `mId` in `HComMulState`. -/
def HComMulState.setMul (s : HComMulState) (mId : ℕ) (slot : MulSlot) : HComMulState :=
  { s with mulSlots := Function.update s.mulSlots mId slot }

/-- Write committed bit `b` at slot `id` in bank `party` of `HComMulState`. -/
def HComMulState.setBankBit (s : HComMulState) (party : Fin 2) (id : ℕ) (b : Bool) :
    HComMulState :=
  let bSt := s.hcomAnd.hcom.bank party
  let bSt' : HComState := { bSt with bits := Function.update bSt.bits id (some b) }
  { s with
    hcomAnd :=
      { s.hcomAnd with hcom := { bank := Function.update s.hcomAnd.hcom.bank party bSt' } } }

/-! ### Party-port and backdoor transitions -/

/-- Lift an `HComAndInput` step through `HComMulState`. -/
def HComMulState.stepHComAnd (i : Fin 2) (x : HComAndInput) (s : HComMulState) :
    Option HComMulOutput × HComMulState :=
  let res := s.hcomAnd.stepInput i x
  (res.1.map HComAndOutput.toMul, { s with hcomAnd := res.2 })

/-- Pure party-port step of `fHComMul`. -/
def HComMulState.stepInput (i : Fin 2) (x : HComMulInput) (s : HComMulState) :
    Option HComMulOutput × HComMulState :=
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
    let slot := s.mulSlots mId
    if mId < s.cap && sp.inBounds s.cap && (slot.req i).isNone then
      (none, s.setMul mId { slot with req := Function.update slot.req i (some sp) })
    else (none, s)
  | .queryMul mId =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      if slot.delivered i then
        match slot.shares with
        | some (u, v) => (some (.mulShare mId (if i = 0 then u else v)), s)
        | none => (none, s)
      else if slot.aborted i then (some .aborted, s)
      else (none, s)
    else (none, s)

/-- Pure deterministic share computation for `computeMul` when at least one party is corrupt:
the corrupt party's target share is `corruptShare` and the peer's share is
`corruptShare ^^ (a && b)`. -/
def HComMulState.corruptMulShares (s : HComMulState) (a b corruptShare : Bool) : Bool × Bool :=
  if (0 : Fin 2) ∈ s.corrupt then (corruptShare, corruptShare ^^ (a && b))
  else (corruptShare ^^ (a && b), corruptShare)

/-- Probabilistic backdoor step of `fHComMul` (`unifBool` only on honest `computeMul`, pure
everywhere else). -/
def HComMulState.stepBackdoor (q : HComMulBackdoor) (s : HComMulState) :
    ProbComp (HComMulBackR × HComMulState) :=
  match q with
  | .hcomAnd bq =>
    let res := s.hcomAnd.stepBackdoor bq
    pure (.hcomAnd res.1, { s with hcomAnd := res.2 })
  | .queryMul mId =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      pure (.mulStatus slot.req slot.shares.isSome slot.delivered slot.aborted, s)
    else
      pure (.mulStatus (fun _ => none) false (fun _ => false) (fun _ => false), s)
  | .computeMul mId corruptShare =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      if slot.shares.isNone && !(slot.aborted 0 && slot.aborted 1) then
        match slot.req 0, slot.req 1 with
        | some sp0, some sp1 =>
          if sp0 = sp1 then
            match (s.hcomAnd.hcom.bank 0).bits sp0.idA, (s.hcomAnd.hcom.bank 1).bits sp0.idB with
            | some a, some b =>
              if s.corrupt = ∅ then do
                let u ← unifBool
                pure (.ack, s.setMul mId { slot with shares := some (u, u ^^ (a && b)) })
              else
                let uv := s.corruptMulShares a b corruptShare
                pure (.ack, s.setMul mId { slot with shares := some uv })
            | _, _ => pure (.ack, s)
          else pure (.ack, s)
        | _, _ => pure (.ack, s)
      else pure (.ack, s)
    else pure (.ack, s)
  | .commitMulOut mId i =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      if !slot.aborted i then
        match slot.req 0, slot.shares with
        | some sp, some (u, v) =>
          let idOut := if i = 0 then sp.idU else sp.idV
          let share := if i = 0 then u else v
          if (s.hcomAnd.hcom.bank i).bits idOut = none then
            let slot' := { slot with outCommitted := Function.update slot.outCommitted i true }
            pure (.ack, (s.setMul mId slot').setBankBit i idOut share)
          else pure (.ack, s)
        | _, _ => pure (.ack, s)
      else pure (.ack, s)
    else pure (.ack, s)
  | .deliverMul mId i =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      if !slot.aborted i && !slot.delivered i then
        match slot.req 0, slot.shares with
        | some sp, some (u, v) =>
          if ((0 : Fin 2) ∈ s.corrupt ∨ slot.outCommitted 0 = true) ∧
              ((1 : Fin 2) ∈ s.corrupt ∨ slot.outCommitted 1 = true) ∧
              (s.hcomAnd.hcom.bank 0).bits sp.idU = some u ∧
              (s.hcomAnd.hcom.bank 1).bits sp.idV = some v then
            let slot' := { slot with delivered := Function.update slot.delivered i true }
            pure (.ack, s.setMul mId slot')
          else pure (.ack, s)
        | _, _ => pure (.ack, s)
      else pure (.ack, s)
    else pure (.ack, s)
  | .abortMul mId i =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      if !slot.delivered i then
        let slot' := { slot with aborted := Function.update slot.aborted i true }
        pure (.ack, s.setMul mId slot')
      else pure (.ack, s)
    else pure (.ack, s)

/-- Ideal two-party XOR-homomorphic bit-commitment functionality extended with unilateral
committed-AND proofs and cross-party committed multiplication (`fHComMul cap`). -/
def fHComMul (cap : ℕ → ℕ) :
    IdealFunctionality 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR where
  State := HComMulState
  init κ C := pure (HComMulState.init (cap κ) C)
  onInput i x s := pure (s.stepInput i x)
  onBackdoor q s := s.stepBackdoor q

/-! ### Call-budget bounds -/

/-- `fHComMul cap` makes at most `1` coin call per activation (`unifBool` on honest `computeMul`).
-/
theorem fHComMul_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fHComMul cap).toProtocol κ C).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | bq
  · exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 1)
  · refine Machine.isQueryBounded_sample ?_
    cases bq with
    | hcomAnd _ => exact OracleComp.IsCostBounded.pure _ 1
    | queryMul _ | abortMul _ _ =>
      dsimp only [fHComMul, StateT.run, HComMulState.stepBackdoor]
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ 1
    | commitMulOut mId _ | deliverMul mId _ =>
      dsimp only [fHComMul, StateT.run, HComMulState.stepBackdoor]
      split_ifs
      all_goals try (cases (s.mulSlots mId).req 0 <;> cases (s.mulSlots mId).shares <;>
        dsimp only <;> try split_ifs)
      all_goals exact OracleComp.IsCostBounded.pure _ 1
    | computeMul mId cs =>
      dsimp only [fHComMul, StateT.run, HComMulState.stepBackdoor]
      split_ifs
      all_goals try (cases (s.mulSlots mId).req 0 <;> cases (s.mulSlots mId).req 1 <;>
        dsimp only <;> try split_ifs <;>
        try (cases (s.hcomAnd.hcom.bank 0).bits _ <;> cases (s.hcomAnd.hcom.bank 1).bits _ <;>
          dsimp only))
      all_goals first
        | exact (unifBool_isQueryBounded.bind (m := 0) fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        | exact OracleComp.IsCostBounded.pure _ 1

/-- `fHComMul cap` has constant call budget `1`. -/
theorem fHComMul_polyBounded (cap : ℕ → ℕ) :
    (fHComMul cap).toProtocol.PolyBounded 1 := fun κ C => by
  rw [Polynomial.eval_one]
  exact fHComMul_isBounded cap κ C

/-! ### `stepInput` state-preservation, unfolding, and monotonicity lemmas -/

/-- `HComMulState.stepInput` preserves the captured corruption set `corrupt`. -/
theorem HComMulState.stepInput_corrupt (s : HComMulState) (i : Fin 2) (x : HComMulInput) :
    (s.stepInput i x).2.corrupt = s.corrupt := by
  cases x <;>
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput] <;>
    repeat' (first | rfl | split)

/-- `HComMulState.stepInput` on `.queryCommit` leaves the state unchanged. -/
theorem HComMulState.stepInput_queryCommit_snd (s : HComMulState) (i : Fin 2) (id : ℕ) :
    (s.stepInput i (.queryCommit id)).2 = s := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput]
  split_ifs <;> rfl

/-- `HComMulState.stepInput` on `.queryOpen` leaves the state unchanged. -/
theorem HComMulState.stepInput_queryOpen_snd (s : HComMulState) (i : Fin 2) (ids : List ℕ) :
    (s.stepInput i (.queryOpen ids)).2 = s := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput]
  split_ifs <;> rfl

/-- `HComMulState.stepInput` on `.queryAnd` leaves the state unchanged. -/
theorem HComMulState.stepInput_queryAnd_snd (s : HComMulState) (i : Fin 2) (idA idB idD : ℕ) :
    (s.stepInput i (.queryAnd idA idB idD)).2 = s := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput]
  cases s.hcomAnd.andSlots (1 - i) idD <;> dsimp only <;> split_ifs <;> rfl

/-- `HComMulState.stepInput` on `.queryMul` leaves the state unchanged. -/
theorem HComMulState.stepInput_queryMul_snd (s : HComMulState) (i : Fin 2) (mId : ℕ) :
    (s.stepInput i (.queryMul mId)).2 = s := by
  dsimp only [HComMulState.stepInput]
  split_ifs <;> cases (s.mulSlots mId).shares <;> rfl

/-- `HComMulState.stepInput` on `.commit` at a fresh in-bounds slot returns `none` and updates the
bank via `HComMulState.setBankBit`. -/
theorem HComMulState.stepInput_commit_eq {s : HComMulState} {i : Fin 2} {id : ℕ} {b : Bool}
    (hlt : id < (s.hcomAnd.hcom.bank i).cap)
    (hnone : (s.hcomAnd.hcom.bank i).bits id = none) :
    s.stepInput i (.commit id b) = (none, s.setBankBit i id b) := by
  simp [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender, HComMulState.setBankBit, hlt, hnone]

/-- `HComMulState.stepInput` on `.openLin` when all slots in `ids` are committed returns `none` and
records `xorBits` in bank `i`'s `opened` table. -/
theorem HComMulState.stepInput_openLin_eq {s : HComMulState} {i : Fin 2} {ids : List ℕ}
    (hall : (s.hcomAnd.hcom.bank i).allCommitted ids = true) :
    s.stepInput i (.openLin ids) =
      (none, { s with hcomAnd := { s.hcomAnd with hcom :=
        { bank := Function.update s.hcomAnd.hcom.bank i
            { s.hcomAnd.hcom.bank i with
              opened := Function.update (s.hcomAnd.hcom.bank i).opened ids
                (some (xorBits (s.hcomAnd.hcom.bank i).bits ids)) } } } }) := by
  simp [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender, hall]

/-- `HComMulState.stepInput` on `.proveAnd` when `HComAndState.andHolds` holds returns `none` and
transitions an `.idle` AND slot `(i, idD)` to `.pending idA idB`. -/
theorem HComMulState.stepInput_proveAnd_eq {s : HComMulState} {i : Fin 2} {idA idB idD : ℕ}
    (hh : s.hcomAnd.andHolds i idA idB idD = true) :
    s.stepInput i (.proveAnd idA idB idD) =
      (none, if s.hcomAnd.andSlots i idD = .idle then
        { s with hcomAnd := s.hcomAnd.setAnd i idD (.pending idA idB) } else s) := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput]
  simp only [hh, Bool.and_true, decide_eq_true_eq]
  split_ifs <;> rfl

/-- `HComMulState.stepInput` on `.reqMul` for a fresh in-bounds request returns `none` and records
`some sp` via `HComMulState.setMul`. -/
theorem HComMulState.stepInput_reqMul_eq {s : HComMulState} {i : Fin 2} {mId : ℕ} {sp : MulSpec}
    (hlt : mId < s.cap) (hsp : sp.inBounds s.cap = true)
    (hnone : (s.mulSlots mId).req i = none) :
    s.stepInput i (.reqMul mId sp) =
      (none, s.setMul mId
        { s.mulSlots mId with req := Function.update (s.mulSlots mId).req i (some sp) }) := by
  simp [HComMulState.stepInput, hlt, hsp, hnone]

/-- `HComMulState.setBankBit` is a write-once extension on `bits` when slot `id` in bank `party` is
uncommitted. -/
theorem HComMulState.setBankBit_bits_mono {s : HComMulState} {party : Fin 2} {id : ℕ} {b : Bool}
    (hnone : (s.hcomAnd.hcom.bank party).bits id = none)
    {r : Fin 2} {id' : ℕ} {v : Bool}
    (hv : (s.hcomAnd.hcom.bank r).bits id' = some v) :
    ((s.setBankBit party id b).hcomAnd.hcom.bank r).bits id' = some v := by
  dsimp only [HComMulState.setBankBit]
  by_cases hr : r = party
  · subst hr
    rw [Function.update_self]
    exact update_option_mono hnone hv
  · rwa [Function.update_of_ne hr]

/-- `HComMulState.setBankBit` preserves `opened` on every bank. -/
theorem HComMulState.setBankBit_opened (hs : HComMulState) (role : Fin 2) (id : ℕ)
    (b : Bool) (r : Fin 2) :
    ((hs.setBankBit role id b).hcomAnd.hcom.bank r).opened =
      (hs.hcomAnd.hcom.bank r).opened := by
  by_cases h : r = role <;> simp [HComMulState.setBankBit, h]

/-- `HComMulState.setBankBit` preserves `cap` on every bank. -/
theorem HComMulState.setBankBit_bank_cap (hs : HComMulState) (role : Fin 2) (id : ℕ)
    (b : Bool) (r : Fin 2) :
    ((hs.setBankBit role id b).hcomAnd.hcom.bank r).cap = (hs.hcomAnd.hcom.bank r).cap := by
  by_cases h : r = role <;> simp [HComMulState.setBankBit, h]

/-- `HComMulState.setBankBit` preserves the entire bank on other roles `r ≠ role`. -/
theorem HComMulState.setBankBit_bank_of_ne (hs : HComMulState) {role r : Fin 2} (hr : r ≠ role)
    (id : ℕ) (b : Bool) :
    (hs.setBankBit role id b).hcomAnd.hcom.bank r = hs.hcomAnd.hcom.bank r :=
  Function.update_of_ne hr _ _

/-! ### Checked boundary witnesses -/

/-- Sanity witness: `corruptMulShares` computes additive shares `(u, v)` with `u ^^ v = a && b`,
`setBankBit` stores the share in the target bank, and `deliverMul` refuses to deliver when an
honest party's output slot was pre-committed rather than written by `commitMulOut` (even when the
pre-committed bit happens to equal the computed share). -/
private example :
    let s0 := HComMulState.init 4 {0}
    let s1 := (s0.stepInput 0 (.commit 0 true)).2
    let s2 := (s1.stepInput 1 (.commit 1 true)).2
    let sp : MulSpec := ⟨0, 1, 2, 3⟩
    let s3 := (s2.stepInput 0 (.reqMul 0 sp)).2
    let s4 := (s3.stepInput 1 (.reqMul 0 sp)).2
    let uv := s4.corruptMulShares true true true
    let s5 := ((s4.setMul 0 { s4.mulSlots 0 with shares := some uv }).setBankBit 0 2 true
      ).setBankBit 1 3 false
    uv = (true, false) ∧ (s5.hcomAnd.hcom.bank 0).bits 2 = some true ∧
      s5.stepBackdoor (.deliverMul 0 0) = pure (.ack, s5) :=
  ⟨rfl, rfl, rfl⟩

/-- Positive and negative abort-guard witnesses for `computeMul` and `commitMulOut`:
when party `0` has aborted `mId = 0` while party `1` has not, `computeMul 0 false` still populates
`shares` and `commitMulOut 0 1` still commits party `1`'s share into bank `1` at `idV = 3`,
whereas `commitMulOut 0 0` is a no-op leaving bank `0` at `idU = 2` empty (`none`); when both
parties have aborted `mId = 0`, `computeMul 0 false` is a no-op leaving `shares = none`. -/
private example :
    let s0 := HComMulState.init 4 {1}
    let s1 := (s0.stepInput 0 (.commit 0 true)).2
    let s2 := (s1.stepInput 1 (.commit 1 true)).2
    let sp : MulSpec := ⟨0, 1, 2, 3⟩
    let s3 := (s2.stepInput 0 (.reqMul 0 sp)).2
    let s4 := (s3.stepInput 1 (.reqMul 0 sp)).2
    let sAb0 := s4.setMul 0
      { s4.mulSlots 0 with aborted := Function.update (s4.mulSlots 0).aborted 0 true }
    let sComp := sAb0.setMul 0 { sAb0.mulSlots 0 with shares := some (true, false) }
    let sOut1 := (sComp.setMul 0 { sComp.mulSlots 0 with
        outCommitted := Function.update (sComp.mulSlots 0).outCommitted 1 true }).setBankBit
      1 3 false
    let sAb01 := sAb0.setMul 0 { sAb0.mulSlots 0 with
        aborted := Function.update (sAb0.mulSlots 0).aborted 1 true }
    sAb0.stepBackdoor (.computeMul 0 false) = pure (.ack, sComp) ∧
      sComp.stepBackdoor (.commitMulOut 0 1) = pure (.ack, sOut1) ∧
      (sOut1.hcomAnd.hcom.bank 1).bits 3 = some false ∧
      sComp.stepBackdoor (.commitMulOut 0 0) = pure (.ack, sComp) ∧
      (sComp.hcomAnd.hcom.bank 0).bits 2 = none ∧
      sAb01.stepBackdoor (.computeMul 0 false) = pure (.ack, sAb01) ∧
      (sAb01.mulSlots 0).shares = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Cslib.Crypto.Protocols.UC
