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
  are committed, and `s.canComputeMul slot` holds (either both parties are corrupted,
  `s.corrupt = Finset.univ`, or some honest party `i ∉ s.corrupt` has `!slot.aborted i`), the
  backdoor action `computeMul mId corruptShare` fixes additive shares `(u, v)` satisfying
  `u ^^ v = (a && b)`:
  - when both parties are honest (`C = ∅`), `u` is sampled uniformly via `unifBool` and
    `v := u ^^ (a && b)`;
  - when `0 ∈ C`, `u := corruptShare` and `v := u ^^ (a && b)`;
  - when `0 ∉ C` and `1 ∈ C`, `v := corruptShare` and `u := v ^^ (a && b)`.
  Blocking `computeMul` once every honest party has aborted prevents computing shares from a
  post-abort honest input commitment.
* Per-party `commitMulOut mId i` commits non-aborted party `i`'s (`!slot.aborted i`) computed share
  (`u` for `i = 0`, `v` for `i = 1`) into bank `i`'s output slot (`idU` or `idV`) when unused and
  records `MulSlot.outCommitted i = true`, so subsequent `openLin`, `proveAnd`, or `reqMul` calls
  can immediately reference the committed share. Once `abortMul mId i` sets `slot.aborted i`,
  `commitMulOut mId i` is a no-op and cannot mutate bank `i`; if `commitMulOut mId i` runs before
  a later `abortMul mId i`, the write-once bank slot `idU` or `idV` remains occupied (with
  `outCommitted i = true`).
* Per-party `deliverMul mId i` marks `mId` delivered to undelivered, non-aborted party `i` once
  both `idU` (bank `0`) and `idV` (bank `1`) hold the computed shares `(u, v)` and every honest
  party's output slot was freshly written by this session's `commitMulOut` (preventing
  equality-test leaks on pre-committed or reused honest output slots, while still allowing a
  corrupt party to commit its own share via `commit`), so party `i` reads
  `some (.mulShare mId share)` on `queryMul mId`.
* Per-party `abortMul mId i` sets a sticky abort flag for undelivered party `i` once party `i` has
  requested `mId` (`(slot.req i).isSome && !slot.delivered i`), persisting already-delivered
  outputs and rejecting pre-`reqMul` aborts on idle slots. Following this library's pull-model
  network-drop convention (`fot`, `fHComAnd`, `fsfe`, `fAuthGMW`), `abortMul mId i` (and forwarded
  `fHComAnd` aborts) may fire even when `C = ∅` and selectively per party (including after
  `deliverMul mId (1 - i)` delivers to the peer); honest-run completeness of `hComMulProtocol` at
  `C = ∅` is proved separately in `HComMulCompleteness.lean` (`eval_exec_hComMulHonestEnv`).
  Backdoor `queryMul mId` exposes only request/computed/delivery/abort metadata and never leaks
  share bits.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MulSpec`, `HComMulInput`, `HComMulOutput`, `HComMulBackdoor`,
  `HComMulBackR`, `MulSlot`, `HComMulState`, `HComMulState.canComputeMul`,
  `HComMulState.abortMulSlot`: interface, backdoor, state types, `computeMul` eligibility guard,
  and in-range `abortMul` slot update for `fHComMul`.
* `Cslib.Crypto.Protocols.UC.fHComMul`: the two-party ideal functionality.

## Main results

* `Cslib.Crypto.Protocols.UC.HComMulState.canComputeMul_iff`: characterization of
  `HComMulState.canComputeMul` (`s.corrupt = Finset.univ` or some honest party has not aborted).
* `Cslib.Crypto.Protocols.UC.HComMulState.stepBackdoor_computeMul_honest`,
  `Cslib.Crypto.Protocols.UC.HComMulState.stepBackdoor_computeMul_corrupt`: honest-branch and
  corrupt-branch `computeMul` backdoor transition equations guarded by
  `HComMulState.canComputeMul`.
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

/-- Whether multiplication slot `slot` may compute shares in state `s`: either both parties are
corrupted (`s.corrupt = Finset.univ`), or some honest party `i ∉ s.corrupt` has not aborted. -/
def HComMulState.canComputeMul (s : HComMulState) (slot : MulSlot) : Bool :=
  (decide ((0 : Fin 2) ∈ s.corrupt) && decide ((1 : Fin 2) ∈ s.corrupt)) ||
    (decide ((0 : Fin 2) ∉ s.corrupt) && !slot.aborted 0) ||
    (decide ((1 : Fin 2) ∉ s.corrupt) && !slot.aborted 1)

/-- `s.canComputeMul slot = true` iff every party is corrupted or some honest party has not aborted
`slot`. -/
theorem HComMulState.canComputeMul_iff (s : HComMulState) (slot : MulSlot) :
    s.canComputeMul slot = true ↔
      s.corrupt = Finset.univ ∨ ∃ i ∉ s.corrupt, slot.aborted i = false := by
  have huniv : s.corrupt = Finset.univ ↔
      (0 : Fin 2) ∈ s.corrupt ∧ (1 : Fin 2) ∈ s.corrupt :=
    ⟨fun h => ⟨h ▸ Finset.mem_univ 0, h ▸ Finset.mem_univ 1⟩,
     fun ⟨h0, h1⟩ => Finset.eq_univ_iff_forall.mpr fun i => by fin_cases i <;> assumption⟩
  simp only [HComMulState.canComputeMul, huniv, Fin.exists_fin_two, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  tauto

/-- When neither party has aborted `slot`, `canComputeMul` holds regardless of `s.corrupt`. -/
@[simp]
theorem HComMulState.canComputeMul_mk_aborted_false (s : HComMulState)
    (req : Fin 2 → Option MulSpec) (shares : Option (Bool × Bool))
    (outCommitted delivered : Fin 2 → Bool) :
    s.canComputeMul { req, shares, outCommitted, delivered, aborted := fun _ => false } = true := by
  by_cases h0 : (0 : Fin 2) ∈ s.corrupt <;> by_cases h1 : (1 : Fin 2) ∈ s.corrupt <;>
    simp [HComMulState.canComputeMul, h0, h1]

/-- `canComputeMul` depends only on `s.corrupt` and `slot.aborted`. -/
theorem HComMulState.canComputeMul_congr {s₁ s₂ : HComMulState} {slot₁ slot₂ : MulSlot}
    (hc : s₁.corrupt = s₂.corrupt) (ha : slot₁.aborted = slot₂.aborted) :
    s₁.canComputeMul slot₁ = s₂.canComputeMul slot₂ := by
  simp only [HComMulState.canComputeMul, hc, ha]

/-- Pure in-range `abortMul mId i` update on `HComMulState`: sets `aborted i := true` on slot
`mId` when `(slot.req i).isSome && !slot.delivered i`, leaving `s` unchanged otherwise. -/
def HComMulState.abortMulSlot (s : HComMulState) (mId : ℕ) (i : Fin 2) : HComMulState :=
  let slot := s.mulSlots mId
  if (slot.req i).isSome && !slot.delivered i then
    s.setMul mId { slot with aborted := Function.update slot.aborted i true }
  else s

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
      if slot.shares.isNone && s.canComputeMul slot then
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
    if mId < s.cap then pure (.ack, s.abortMulSlot mId i) else pure (.ack, s)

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

/-- `HComMulState.stepBackdoor` on `.computeMul` when `s.corrupt = ∅` and all guards hold samples
`u ← unifBool` and stores additive shares `(u, u ^^ (a && b))`. -/
theorem HComMulState.stepBackdoor_computeMul_honest {s : HComMulState} {mId : ℕ} {sp : MulSpec}
    {a b corruptShare : Bool} (hm : mId < s.cap) (hsh : (s.mulSlots mId).shares = none)
    (hcan : s.canComputeMul (s.mulSlots mId) = true)
    (hq0 : (s.mulSlots mId).req 0 = some sp) (hq1 : (s.mulSlots mId).req 1 = some sp)
    (ha : (s.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : (s.hcomAnd.hcom.bank 1).bits sp.idB = some b) (hcor : s.corrupt = ∅) :
    s.stepBackdoor (.computeMul mId corruptShare) =
      (unifBool >>= fun u => pure (.ack, s.setMul mId
        { s.mulSlots mId with shares := some (u, u ^^ (a && b)) })) := by
  simp only [HComMulState.stepBackdoor, hm, hsh, hcan, Option.isNone_none, Bool.and_self,
    ↓reduceIte, hq0, hq1, ha, hb, hcor]

/-- `HComMulState.stepBackdoor` on `.computeMul` when `s.corrupt ≠ ∅` and all guards hold
deterministically stores `s.corruptMulShares a b corruptShare`. -/
theorem HComMulState.stepBackdoor_computeMul_corrupt {s : HComMulState} {mId : ℕ} {sp : MulSpec}
    {a b corruptShare : Bool} (hm : mId < s.cap) (hsh : (s.mulSlots mId).shares = none)
    (hcan : s.canComputeMul (s.mulSlots mId) = true)
    (hq0 : (s.mulSlots mId).req 0 = some sp) (hq1 : (s.mulSlots mId).req 1 = some sp)
    (ha : (s.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : (s.hcomAnd.hcom.bank 1).bits sp.idB = some b) (hne : s.corrupt ≠ ∅) :
    s.stepBackdoor (.computeMul mId corruptShare) =
      pure (.ack, s.setMul mId
        { s.mulSlots mId with shares := some (s.corruptMulShares a b corruptShare) }) := by
  simp only [HComMulState.stepBackdoor, hm, hsh, hcan, Option.isNone_none, Bool.and_self,
    ↓reduceIte, hq0, hq1, ha, hb, hne]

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

/-- Positive and negative abort-guard witnesses for `computeMul` and `commitMulOut` at `C = {0}`:
1. When sole honest party `1` requests `mId = 0`, aborts (`abortMul 0 1`), and later commits secret
   bit `true` at slot `1`, `canComputeMul` is `false` and `computeMul 0 false` is a no-op
   (`shares = none`) even though corrupt party `0` has not aborted (`aborted 0 = false`).
2. When `computeMul 0 false` fires before `abortMul 0 1`, post-abort `commitMulOut 0 1` is a no-op
   leaving honest bank `1` at `idV = 3` empty (`none`) so honest party `1`'s subsequent
   `commit 3 false` succeeds, whereas `commitMulOut 0 0` still writes `idU = 2` in bank `0`. -/
private example :
    let sp : MulSpec := ⟨0, 1, 2, 3⟩
    let s0 := HComMulState.init 4 {0}
    let sReq1 := (s0.stepInput 1 (.reqMul 0 sp)).2
    let sAb1 := sReq1.setMul 0
      { sReq1.mulSlots 0 with aborted := Function.update (sReq1.mulSlots 0).aborted 1 true }
    let sPost := (((sAb1.stepInput 1 (.commit 1 true)).2.stepInput 0 (.commit 0 true)).2.stepInput
      0 (.reqMul 0 sp)).2
    let sReady := (((sReq1.stepInput 0 (.commit 0 true)).2.stepInput 1 (.commit 1 true)).2.stepInput
      0 (.reqMul 0 sp)).2
    let sComp := sReady.setMul 0 { sReady.mulSlots 0 with shares := some (false, true) }
    let sCompAb1 := sComp.setMul 0
      { sComp.mulSlots 0 with aborted := Function.update (sComp.mulSlots 0).aborted 1 true }
    let sOut0 := (sCompAb1.setMul 0 { sCompAb1.mulSlots 0 with
      outCommitted := Function.update (sCompAb1.mulSlots 0).outCommitted 0 true }).setBankBit
      0 2 false
    sReq1.stepBackdoor (.abortMul 0 1) = pure (.ack, sAb1) ∧
      (sPost.mulSlots 0).aborted 0 = false ∧
      sPost.canComputeMul (sPost.mulSlots 0) = false ∧
      sPost.stepBackdoor (.computeMul 0 false) = pure (.ack, sPost) ∧
      (sPost.mulSlots 0).shares = none ∧
      sReady.canComputeMul (sReady.mulSlots 0) = true ∧
      sReady.stepBackdoor (.computeMul 0 false) = pure (.ack, sComp) ∧
      sCompAb1.stepBackdoor (.commitMulOut 0 1) = pure (.ack, sCompAb1) ∧
      (sCompAb1.hcomAnd.hcom.bank 1).bits 3 = none ∧
      ((sCompAb1.stepInput 1 (.commit 3 false)).2.hcomAnd.hcom.bank 1).bits 3 = some false ∧
      sCompAb1.stepBackdoor (.commitMulOut 0 0) = pure (.ack, sOut0) ∧
      (sOut0.hcomAnd.hcom.bank 0).bits 2 = some false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `C = ∅` single-party-aborted and both-aborted `canComputeMul` / `computeMul` / `commitMulOut`
boundary witnesses (plus `C = Finset.univ` both-corrupt `canComputeMul = true`):
1. At `C = ∅` when only party `1` has aborted `mId = 0`, `canComputeMul` remains `true`,
   `computeMul 0 false` still samples shares via `unifBool`, `commitMulOut 0 0` commits party `0`'s
   share into bank `0` at `idU = 2`, and `commitMulOut 0 1` is a no-op leaving bank `1` at `idV = 3`
   empty (`none`).
2. When both parties have aborted `mId = 0` at `C = ∅`, `canComputeMul` is `false` and
   `computeMul 0 false` is a no-op (`shares = none`). -/
private example :
    let sp : MulSpec := ⟨0, 1, 2, 3⟩
    let s0 := HComMulState.init 4 ∅
    let sReady := ((((s0.stepInput 0 (.commit 0 true)).2.stepInput 1 (.commit 1 true)).2.stepInput
      0 (.reqMul 0 sp)).2.stepInput 1 (.reqMul 0 sp)).2
    let sAb1 := sReady.setMul 0
      { sReady.mulSlots 0 with aborted := Function.update (sReady.mulSlots 0).aborted 1 true }
    let sComp := sAb1.setMul 0 { sAb1.mulSlots 0 with shares := some (false, true) }
    let sOut0 := (sComp.setMul 0 { sComp.mulSlots 0 with
      outCommitted := Function.update (sComp.mulSlots 0).outCommitted 0 true }).setBankBit
      0 2 false
    let sAb01 := sAb1.setMul 0
      { sAb1.mulSlots 0 with aborted := Function.update (sAb1.mulSlots 0).aborted 0 true }
    sAb1.canComputeMul (sAb1.mulSlots 0) = true ∧
      sAb1.stepBackdoor (.computeMul 0 false) =
        (do
          let u ← unifBool
          pure (.ack, sAb1.setMul 0 { sAb1.mulSlots 0 with shares := some (u, u ^^ true) })) ∧
      sComp.stepBackdoor (.commitMulOut 0 0) = pure (.ack, sOut0) ∧
      (sOut0.hcomAnd.hcom.bank 0).bits 2 = some false ∧
      sComp.stepBackdoor (.commitMulOut 0 1) = pure (.ack, sComp) ∧
      (sComp.hcomAnd.hcom.bank 1).bits 3 = none ∧
      sAb01.canComputeMul (sAb01.mulSlots 0) = false ∧
      sAb01.stepBackdoor (.computeMul 0 false) = pure (.ack, sAb01) ∧
      (sAb01.mulSlots 0).shares = none ∧
      (HComMulState.init 4 Finset.univ).canComputeMul { aborted := fun _ => true } = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pre-`reqMul` abort rejection and disclosed post-`reqMul` selective `C = ∅` abort boundary:
`abortMul 0 0` is a no-op before party `0` submits `reqMul 0` (even if party `1` already submitted
`reqMul 0`), whereas after both submit `reqMul 0` and party `1`'s share is delivered, `abortMul 0 0`
selectively aborts party `0` (blocking subsequent `deliverMul 0 0` and causing `queryMul 0` to
return `some .aborted`) while `abortMul 0 1` is a no-op and party `1` retains
`some (.mulShare 0 false)`. -/
private example :
    let sp : MulSpec := ⟨0, 1, 2, 3⟩
    let s0 := HComMulState.init 4 ∅
    let sOnly1 := (s0.stepInput 1 (.reqMul 0 sp)).2
    let sBoth := (sOnly1.stepInput 0 (.reqMul 0 sp)).2
    let sDel1 := ((sBoth.setMul 0 { sBoth.mulSlots 0 with
      shares := some (true, false)
      outCommitted := fun _ => true
      delivered := Function.update (fun _ => false) 1 true }).setBankBit 0 2 true).setBankBit
      1 3 false
    let sSelAb0 := sDel1.setMul 0
      { sDel1.mulSlots 0 with aborted := Function.update (fun _ => false) 0 true }
    s0.stepBackdoor (.abortMul 0 0) = pure (.ack, s0) ∧
      (s0.stepInput 0 (.queryMul 0)).1 = none ∧
      sOnly1.stepBackdoor (.abortMul 0 0) = pure (.ack, sOnly1) ∧
      sDel1.stepBackdoor (.abortMul 0 0) = pure (.ack, sSelAb0) ∧
      sSelAb0.stepBackdoor (.deliverMul 0 0) = pure (.ack, sSelAb0) ∧
      sSelAb0.stepBackdoor (.abortMul 0 1) = pure (.ack, sSelAb0) ∧
      (sSelAb0.stepInput 0 (.queryMul 0)).1 = some .aborted ∧
      (sSelAb0.stepInput 1 (.queryMul 0)).1 = some (.mulShare 0 false) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Cslib.Crypto.Protocols.UC
