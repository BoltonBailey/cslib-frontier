/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.DynStringOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulLayout
public import CslibFrontier.Crypto.Protocols.UC.HetMultiSession
public import CslibFrontier.Languages.Probabilistic.BitString.UniformBits

/-!
# Cross-Party Committed-Multiplication Protocol in the `(fHComAnd, fotFixedLen)`-Hybrid Model

This module defines the two-party heterogeneous hybrid protocol `hComMulHybrid cap` realizing
`fHComMul cap` from two subroutines behind `UC.composeHetFamily`:

* Session `0 : Fin 2`: `fHComAnd (mulExtCap cap)` (bidirectional XOR-homomorphic bit commitment
  with unilateral committed-AND verification).
* Session `1 : Fin 2`: `(fotFixedLen mulOTLen).multiSession MulOTSID` (dynamic multi-session
  fixed-length string OT of width `mulOTLen κ = 2 * (κ + 1) + 1`, indexed by `⟨sp, mId, j⟩` so
  disagreeing honest multiplication specs `sp₀ ≠ sp₁` automatically run in disjoint OT sessions).

## Protocol overview (per multiplication slot `mId < cap κ`, `K := κ + 1`)

1. **Random-correlation generation (`initR`, `startOT0`, `startOT1`, `commitOT1`):**
   Party `0` commits a shared random bit `R` (`slotR`). Across `K` independent OT sessions
   `⟨sp, mId, j⟩` (`j < K`), party `0` samples `2K` check masks `r_1^{(j)}, …, r_{2K}^{(j)}` and
   `2K + 1` OT masks `u_0^{(j)}, …, u_{2K}^{(j)}`, commits them in `fHComAnd`, and inputs
   `(u^{(j)}, u^{(j)} ⊕ (R :: r^{(j)}))` to `fotFixedLen`. Party `1` samples `c^{(j)}`, runs
   `fotFixedLen` on `⟨sp, mId, j⟩` to obtain `v_0^{(j)}, …, v_{2K}^{(j)}`, and commits
   `(c^{(j)}, v^{(j)})` in `fHComAnd`.
2. **Commitment barrier and two-sided `K`-mask linear checks (`check0Com`, `sendChal1`,
   `respondChal1`, `verifyChal1`, `sendChal2`, `respondChal2`, `verifyChal2`):**
   - Party `1` checks that all `K` sessions of `0`'s commitments are delivered before sampling any
     challenge `e^{(1, j)} ∈ {0, 1}^K` (`sendChal1`). Party `0` opens `y_t = r_{t+1} ⊕ (e_t ∧ R)`
     and `A_t = u_{t+1} ⊕ (e_t ∧ u_0)` (`t < K`), and party `1` verifies locally
     `A_t = v_{t+1} ⊕ (e_t ∧ v_0) ⊕ (y_t ∧ c^{(j)})`.
   - Party `0` checks `1`'s commitments on session `j`, samples `e^{(0, j)} ∈ {0, 1}^K`, and opens
     `y_t = r_{K+t+1} ⊕ (e_t ∧ R)` and `A_t = u_{K+t+1} ⊕ (e_t ∧ u_0)` (`t < K`). Party `1`
     locally checks `A_t = v_{K+t+1} ⊕ (e_t ∧ v_0) ⊕ (y_t ∧ c^{(j)})` and opens
     `B_t = v_{K+t+1} ⊕ (e_t ∧ v_0) ⊕ (y_t ∧ c^{(j)})`; party `0` verifies `B_t = A_t`.
3. **Exact Beaver consumption (`openD`, `openE`, `commitU`, `commitV`, `finish0`, `finish1`):**
   With `C := ⨁_j c^{(j)}`, `U := ⨁_j u_0^{(j)}`, `V := ⨁_j v_0^{(j)}`:
   party `0` opens `d = a ⊕ R`; party `1` opens `e = b ⊕ C`; party `0` commits
   `u = U ⊕ (e ∧ R) ⊕ (d ∧ e)` at `idU` and opens `idU ⊕ U ⊕ (e ∧ R) = d ∧ e`; party `1` commits
   `v = V ⊕ (d ∧ C)` at `idV` and opens `idV ⊕ V ⊕ (d ∧ C) = false`; each party finishes upon
   verifying the peer's Beaver opening.

Honest party `0` and party `1` states (`MulP0State`, `MulP1State`) are strictly isolated: every
party activation and outer network query touches only one party's state and queries only that
party's subroutine ports. Every activation makes at most `4 * κ + 8` calls (independent of
`cap κ`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComMulSubIn`, `HComMulSubOut`, `HComMulIdealNQ`,
  `HComMulIdealNR`, `CheckLoopRes`: heterogeneous subroutine port interfaces and check-loop
  result type.
* `Cslib.Crypto.Protocols.UC.hComMulHybrid`, `hComMulIdealSubs`, `hComMulProtocol`: the
  two-session heterogeneous hybrid protocol and its composition with ideal `(fHComAnd,
  fotFixedLen.multiSession)`.

## Main results

* `Cslib.Crypto.Protocols.UC.hComMulHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.hComMulIdealSubs_polyBounded`,
  `Cslib.Crypto.Protocols.UC.hComMulProtocol_polyBounded`: capacity-independent call budgets.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.BitString

/-! ### Subroutine interfaces -/

/-- Session-indexed party input types for `hComMulHybrid`: session `0` is `fHComAnd`, session `1`
is `(fotFixedLen mulOTLen).multiSession MulOTSID`. -/
def HComMulSubIn : Fin 2 → Type
  | 0 => HComAndInput
  | 1 => SubSessionInput MulOTSID (OTInput (List Bool))

/-- Session-indexed party output types for `hComMulHybrid`. -/
def HComMulSubOut : Fin 2 → Type
  | 0 => HComAndOutput
  | 1 => OTOutput (List Bool)

/-- Ideal subroutine network-query family for `hComMulProtocol`. -/
def HComMulIdealNQ : Fin 2 → Type
  | 0 => HComAndBackdoor
  | 1 => SubSessionBackdoor MulOTSID OTBackdoor

/-- Ideal subroutine network-reply family for `hComMulProtocol`. -/
def HComMulIdealNR : Fin 2 → Type
  | 0 => Option HComAndOutput
  | 1 => OTBackdoorReply

/-! ### Subroutine loops and protocol handlers -/

/-- Subroutine party-port oracle spec of `hComMulHybrid`. -/
abbrev MulPartySpec := hetMultiPartySpec 2 2 HComMulSubIn HComMulSubOut

/-- Send an `HComAndInput` to subroutine session `0` (`fHComAnd`) on `party`'s port. -/
def qHComAnd (party : Fin 2) (x : HComAndInput) :
    ProbOracleComp MulPartySpec (Option HComAndOutput) :=
  ProbOracleComp.query (spec := MulPartySpec) ⟨0, party, x⟩

/-- Send an `OTInput (List Bool)` to subroutine session `1` (`fotFixedLen`) on `party`'s port. -/
def qOT (party : Fin 2) (sid : MulOTSID) (x : OTInput (List Bool)) :
    ProbOracleComp MulPartySpec (Option (OTOutput (List Bool))) :=
  ProbOracleComp.query (spec := MulPartySpec) ⟨1, party, ⟨sid, x⟩⟩

/-- Commit `bs[0], …, bs[k-1]` to `slotFn 0, …, slotFn (k-1)` in `fHComAnd` for `party`. -/
def commitListLoop (party : Fin 2) (slotFn : ℕ → ℕ) (bs : List Bool) :
    ℕ → ProbOracleComp MulPartySpec Unit
  | 0 => pure ()
  | k + 1 => do
    commitListLoop party slotFn bs k
    let _ ← qHComAnd party (.commit (slotFn k) (bs.getD k false))
    return ()

/-- Poll `fHComAnd` receipts for `slotFn 0, …, slotFn (k-1)` on `party`'s port. -/
def pollCommitsLoop (party : Fin 2) (slotFn : ℕ → ℕ) :
    ℕ → ProbOracleComp MulPartySpec Bool
  | 0 => pure true
  | k + 1 => do
    let ok ← pollCommitsLoop party slotFn k
    if !ok then return false
    else do
      let out ← qHComAnd party (.queryCommit (slotFn k))
      return (out == some (.committed (slotFn k)))

/-- Open `k` pairs `(linY t e_t, linA t e_t)` in `fHComAnd` on party `0`'s port. -/
def openCheckPairLoop (linY linA : ℕ → Bool → List ℕ) (es : List Bool) :
    ℕ → ProbOracleComp MulPartySpec Unit
  | 0 => pure ()
  | k + 1 => do
    openCheckPairLoop linY linA es k
    let e := es.getD k false
    let _ ← qHComAnd 0 (.openLin (linY k e))
    let _ ← qHComAnd 0 (.openLin (linA k e))
    return ()

/-- Outcome of checking `K` linear check pairs `(y_t, A_t)` against receiver's `(v, c)`. -/
inductive CheckLoopRes : Type
  | waiting
  | passed (ys : List Bool)
  | failed
  deriving DecidableEq, Repr

/-- Receiver-side loop polling `(linY t e_t, linA t e_t)` and checking against `(vs, ch)`. -/
def checkRecvLoop (linY linA : ℕ → Bool → List ℕ) (vShift : ℕ)
    (es vs : List Bool) (ch : Bool) : ℕ → ProbOracleComp MulPartySpec CheckLoopRes
  | 0 => pure (.passed [])
  | k + 1 => do
    let prev ← checkRecvLoop linY linA vShift es vs ch k
    match prev with
    | .waiting => return .waiting
    | .failed => return .failed
    | .passed ys => do
      let e := es.getD k false
      let oy ← qHComAnd 1 (.queryOpen (linY k e))
      let oa ← qHComAnd 1 (.queryOpen (linA k e))
      match oy, oa with
      | some (.openedLin _ y), some (.openedLin _ a) =>
        let expect := ((vs.getD (vShift + k + 1) false ^^ (e && vs.getD 0 false)) ^^ (y && ch))
        if a == expect then return .passed (ys ++ [y]) else return .failed
      | some .aborted, _ | _, some .aborted => return .failed
      | _, _ => return .waiting

/-- Party `1` opens `k` linear combinations `linB2 c κ mId j t e_t y_t`. -/
def openB2Loop (c κ mId j : ℕ) (es ys : List Bool) :
    ℕ → ProbOracleComp MulPartySpec Unit
  | 0 => pure ()
  | k + 1 => do
    openB2Loop c κ mId j es ys k
    let _ ← qHComAnd 1 (.openLin (linB2 c κ mId j k (es.getD k false) (ys.getD k false)))
    return ()

/-- Party `0` polls `k` openings `linB2` from party `1` and checks equality with `A_t`. -/
def verifyB2Loop (c κ mId j : ℕ) (R : Bool) (rMasks uMasks es : List Bool) :
    ℕ → ProbOracleComp MulPartySpec CheckLoopRes
  | 0 => pure (.passed [])
  | k + 1 => do
    let prev ← verifyB2Loop c κ mId j R rMasks uMasks es k
    match prev with
    | .waiting => return .waiting
    | .failed => return .failed
    | .passed _ => do
      let K := mulCheckReps κ
      let e := es.getD k false
      let y := rMasks.getD (K + k) false ^^ (e && R)
      let a := uMasks.getD (K + k + 1) false ^^ (e && uMasks.getD 0 false)
      let ob ← qHComAnd 0 (.queryOpen (linB2 c κ mId j k e y))
      match ob with
      | some (.openedLin _ b) => if b == a then return .passed [] else return .failed
      | some .aborted => return .failed
      | _ => return .waiting

/-- Party-port handler of `hComMulHybrid` (isolated to party `i`). -/
def hComMulPartyHandle (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComMulInput)
    (s : HComMulHybridState) :
    ProbOracleComp MulPartySpec (Option HComMulOutput × HComMulHybridState) :=
  if i ∈ C then pure (none, s)
  else match x with
    | .commit id b =>
      let cur := if i = 0 then s.p0.bits id else s.p1.bits id
      if id < c && cur.isNone then do
        let _ ← qHComAnd i (.commit id b)
        if i = 0 then
          let p0' := { s.p0 with bits := Function.update s.p0.bits id (some b) }
          return (none, { s with p0 := p0' })
        else
          let p1' := { s.p1 with bits := Function.update s.p1.bits id (some b) }
          return (none, { s with p1 := p1' })
      else pure (none, s)
    | .openLin ids =>
      let bits := if i = 0 then s.p0.bits else s.p1.bits
      if ids.all (fun id => id < c && (bits id).isSome) then do
        let _ ← qHComAnd i (.openLin ids)
        return (none, s)
      else pure (none, s)
    | .queryCommit id =>
      if id < c then do
        let out ← qHComAnd i (.queryCommit id)
        return (out.map HComAndOutput.toMul, s)
      else pure (none, s)
    | .queryOpen ids =>
      if ids.all (· < c) then do
        let out ← qHComAnd i (.queryOpen ids)
        return (out.map HComAndOutput.toMul, s)
      else pure (none, s)
    | .proveAnd idA idB idD =>
      let bits := if i = 0 then s.p0.bits else s.p1.bits
      if idA < c && idB < c && idD < c &&
          (bits idA).isSome && (bits idB).isSome && (bits idD).isSome then do
        let _ ← qHComAnd i (.proveAnd idA idB idD)
        return (none, s)
      else pure (none, s)
    | .queryAnd idA idB idD =>
      if idA < c && idB < c && idD < c then do
        let out ← qHComAnd i (.queryAnd idA idB idD)
        return (out.map HComAndOutput.toMul, s)
      else pure (none, s)
    | .reqMul mId sp =>
      if mId < c && sp.inBounds c then
        if i = 0 then
          if (s.p0.req mId).isNone then
            let p0' := { s.p0 with req := Function.update s.p0.req mId (some sp) }
            pure (none, { s with p0 := p0' })
          else pure (none, s)
        else
          if (s.p1.req mId).isNone then
            let p1' := { s.p1 with req := Function.update s.p1.req mId (some sp) }
            pure (none, { s with p1 := p1' })
          else pure (none, s)
      else pure (none, s)
    | .queryMul mId =>
      if mId < c then
        if i = 0 then
          match s.p0.outShare mId with
          | some u => pure (some (.mulShare mId u), s)
          | none => pure (if s.p0.aborted mId then some .aborted else none, s)
        else
          match s.p1.outShare mId with
          | some v => pure (some (.mulShare mId v), s)
          | none => pure (if s.p1.aborted mId then some .aborted else none, s)
      else pure (none, s)

/-- Party-`0` outer network handler (reads/writes only `s.p0` and queries only port `0`). -/
def hComMulNetP0 (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ) (s : HComMulHybridState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridState) :=
  let K := mulCheckReps κ
  let L := mulOTLen κ
  if (0 : Fin 2) ∈ C then
    match q with
    | .sendChal2 _ _ => pure (.challenge none, s)
    | _ => pure (.ack, s)
  else match q with
    | .initR mId =>
      if mId < c && (s.p0.req mId).isSome && (s.p0.rBit mId).isNone && !s.p0.aborted mId then do
        let R ← ProbOracleComp.sample unifBool
        let _ ← qHComAnd 0 (.commit (slotR c κ mId) R)
        let p0' := { s.p0 with rBit := Function.update s.p0.rBit mId (some R) }
        return (.ack, { s with p0 := p0' })
      else pure (.ack, s)
    | .startOT0 mId j =>
      if mId < c && j < K && (s.p0.otData mId j).isNone && !s.p0.aborted mId then
        match s.p0.req mId, s.p0.rBit mId with
        | some sp, some R => do
          let rMasks ← ProbOracleComp.sample (uniformBits (2 * K))
          let uMasks ← ProbOracleComp.sample (uniformBits L)
          commitListLoop 0 (slotMaskR c κ mId j) rMasks (2 * K)
          commitListLoop 0 (slotMaskU c κ mId j) uMasks L
          let m1 := List.zipWith (· ^^ ·) uMasks (R :: rMasks)
          let _ ← qOT 0 ⟨sp, mId, j⟩ (.send ⟨uMasks, m1⟩)
          let od' := Function.update s.p0.otData mId
            (Function.update (s.p0.otData mId) j (some (rMasks, uMasks)))
          return (.ack, { s with p0 := { s.p0 with otData := od' } })
        | _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .respondChal1 mId j es =>
      if mId < c && j < K && (s.p0.otData mId j).isSome && !s.p0.chal1Done mId j &&
          es.length = K && !s.p0.aborted mId then do
        openCheckPairLoop (linY1 c κ mId j) (linA1 c κ mId j) es K
        let c1' := Function.update s.p0.chal1Done mId
          (Function.update (s.p0.chal1Done mId) j true)
        return (.ack, { s with p0 := { s.p0 with chal1Done := c1' } })
      else pure (.ack, s)
    | .sendChal2 mId j =>
      if mId < c && j < K && !s.p0.aborted mId then
        match s.p0.chal2 mId j with
        | some es => pure (.challenge (some es), s)
        | none =>
          if (s.p0.otData mId j).isSome then do
            let oc ← qHComAnd 0 (.queryCommit (slotChoiceC c κ mId j))
            let ov ← pollCommitsLoop 0 (slotRecvV c κ mId j) L
            if oc == some (.committed (slotChoiceC c κ mId j)) && ov then do
              let es ← ProbOracleComp.sample (uniformBits K)
              openCheckPairLoop (linY2 c κ mId j) (linA2 c κ mId j) es K
              let c2' := Function.update s.p0.chal2 mId
                (Function.update (s.p0.chal2 mId) j (some es))
              return (.challenge (some es), { s with p0 := { s.p0 with chal2 := c2' } })
            else return (.challenge none, s)
          else pure (.challenge none, s)
      else pure (.challenge none, s)
    | .verifyChal2 mId j =>
      if mId < c && j < K && (s.p0.sessOk mId j).isNone && !s.p0.aborted mId then
        match s.p0.rBit mId, s.p0.otData mId j, s.p0.chal2 mId j with
        | some R, some (rMasks, uMasks), some es => do
          match ← verifyB2Loop c κ mId j R rMasks uMasks es K with
          | .waiting => return (.ack, s)
          | .passed _ =>
            let ok' := Function.update s.p0.sessOk mId
              (Function.update (s.p0.sessOk mId) j (some true))
            return (.ack, { s with p0 := { s.p0 with sessOk := ok' } })
          | .failed =>
            let ok' := Function.update s.p0.sessOk mId
              (Function.update (s.p0.sessOk mId) j (some false))
            let p0' := { s.p0 with sessOk := ok', aborted := Function.update s.p0.aborted mId true }
            return (.ack, { s with p0 := p0' })
        | _, _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .openD mId =>
      if mId < c && (s.p0.beaverD mId).isNone && !s.p0.aborted mId &&
          allNat (fun j => s.p0.sessOk mId j == some true) K then
        match s.p0.req mId, s.p0.rBit mId with
        | some sp, some R =>
          match s.p0.bits sp.idA with
          | some a => do
            let _ ← qHComAnd 0 (.openLin (linD c κ mId sp.idA))
            let bd' := Function.update s.p0.beaverD mId (some (a ^^ R))
            return (.ack, { s with p0 := { s.p0 with beaverD := bd' } })
          | none => pure (.ack, s)
        | _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .commitU mId =>
      if mId < c && (s.p0.beaverU mId).isNone && !s.p0.aborted mId then
        match s.p0.req mId, s.p0.rBit mId, s.p0.beaverD mId with
        | some sp, some R, some d =>
          if (s.p0.bits sp.idU).isNone then do
            let oe ← qHComAnd 0 (.queryOpen (linE c κ mId sp.idB))
            match oe with
            | some (.openedLin _ e) =>
              let u := ((p0XorU s.p0 mId K ^^ (e && R)) ^^ (d && e))
              let _ ← qHComAnd 0 (.commit sp.idU u)
              let _ ← qHComAnd 0 (.openLin (linCheckU c κ mId sp.idU e))
              let p0' := { s.p0 with
                bits := Function.update s.p0.bits sp.idU (some u)
                beaverU := Function.update s.p0.beaverU mId (some u) }
              return (.ack, { s with p0 := p0' })
            | some .aborted =>
              let p0' := { s.p0 with aborted := Function.update s.p0.aborted mId true }
              return (.ack, { s with p0 := p0' })
            | _ => return (.ack, s)
          else pure (.ack, s)
        | _, _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .finish0 mId =>
      if mId < c && (s.p0.outShare mId).isNone && !s.p0.aborted mId then
        match s.p0.req mId, s.p0.beaverD mId, s.p0.beaverU mId with
        | some sp, some d, some u => do
          let ov ← qHComAnd 0 (.queryOpen (linCheckV c κ mId sp.idV d))
          match ov with
          | some (.openedLin _ false) =>
            let p0' := { s.p0 with outShare := Function.update s.p0.outShare mId (some u) }
            return (.ack, { s with p0 := p0' })
          | some (.openedLin _ true) | some .aborted =>
            let p0' := { s.p0 with aborted := Function.update s.p0.aborted mId true }
            return (.ack, { s with p0 := p0' })
          | _ => return (.ack, s)
        | _, _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .abortParty mId _ =>
      if mId < c && (s.p0.outShare mId).isNone then
        if (s.p0.req mId).isSome then
          let p0' := { s.p0 with aborted := Function.update s.p0.aborted mId true }
          pure (.ack, { s with p0 := p0' })
        else pure (.ack, s)
      else pure (.ack, s)
    | _ => pure (.ack, s)

/-- Party-`1` outer network handler (reads/writes only `s.p1` and queries only port `1`). -/
def hComMulNetP1 (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ) (s : HComMulHybridState) :
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridState) :=
  let K := mulCheckReps κ
  let L := mulOTLen κ
  if (1 : Fin 2) ∈ C then
    match q with
    | .sendChal1 _ _ => pure (.challenge none, s)
    | _ => pure (.ack, s)
  else match q with
    | .startOT1 mId j =>
      if mId < c && j < K && (s.p1.choice mId j).isNone && !s.p1.aborted mId then
        match s.p1.req mId with
        | some sp => do
          let ch ← ProbOracleComp.sample unifBool
          let _ ← qOT 1 ⟨sp, mId, j⟩ (.choose ch)
          let ch' := Function.update s.p1.choice mId (Function.update (s.p1.choice mId) j (some ch))
          return (.ack, { s with p1 := { s.p1 with choice := ch' } })
        | none => pure (.ack, s)
      else pure (.ack, s)
    | .commitOT1 mId j =>
      if mId < c && j < K && (s.p1.recvV mId j).isNone && !s.p1.aborted mId then
        match s.p1.req mId, s.p1.choice mId j with
        | some sp, some ch => do
          let out ← qOT 1 ⟨sp, mId, j⟩ .query
          match out with
          | some (.delivered vs) =>
            if vs.length = L then do
              let _ ← qHComAnd 1 (.commit (slotChoiceC c κ mId j) ch)
              commitListLoop 1 (slotRecvV c κ mId j) vs L
              let rv' := Function.update s.p1.recvV mId
                (Function.update (s.p1.recvV mId) j (some vs))
              return (.ack, { s with p1 := { s.p1 with recvV := rv' } })
            else return (.ack, s)
          | some .aborted =>
            let p1' := { s.p1 with aborted := Function.update s.p1.aborted mId true }
            return (.ack, { s with p1 := p1' })
          | none => return (.ack, s)
        | _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .check0Com mId j =>
      if mId < c && j < K && (s.p1.recvV mId j).isSome && !s.p1.ready0 mId j &&
          !s.p1.aborted mId then do
        let oR ← qHComAnd 1 (.queryCommit (slotR c κ mId))
        let okR ← pollCommitsLoop 1 (slotMaskR c κ mId j) (2 * K)
        let okU ← pollCommitsLoop 1 (slotMaskU c κ mId j) L
        if oR == some (.committed (slotR c κ mId)) && okR && okU then
          let rd' := Function.update s.p1.ready0 mId (Function.update (s.p1.ready0 mId) j true)
          return (.ack, { s with p1 := { s.p1 with ready0 := rd' } })
        else return (.ack, s)
      else pure (.ack, s)
    | .sendChal1 mId j =>
      if mId < c && j < K && !s.p1.aborted mId then
        match s.p1.chal1 mId j with
        | some es => pure (.challenge (some es), s)
        | none =>
          if allNat (fun j' => s.p1.ready0 mId j') K then do
            let es ← ProbOracleComp.sample (uniformBits K)
            let c1' := Function.update s.p1.chal1 mId
              (Function.update (s.p1.chal1 mId) j (some es))
            return (.challenge (some es), { s with p1 := { s.p1 with chal1 := c1' } })
          else pure (.challenge none, s)
      else pure (.challenge none, s)
    | .verifyChal1 mId j =>
      if mId < c && j < K && (s.p1.check1Ok mId j).isNone && !s.p1.aborted mId then
        match s.p1.choice mId j, s.p1.recvV mId j, s.p1.chal1 mId j with
        | some ch, some vs, some es => do
          match ← checkRecvLoop (linY1 c κ mId j) (linA1 c κ mId j) 0 es vs ch K with
          | .waiting => return (.ack, s)
          | .passed _ =>
            let ok' := Function.update s.p1.check1Ok mId
              (Function.update (s.p1.check1Ok mId) j (some true))
            return (.ack, { s with p1 := { s.p1 with check1Ok := ok' } })
          | .failed =>
            let ok' := Function.update s.p1.check1Ok mId
              (Function.update (s.p1.check1Ok mId) j (some false))
            let p1' := { s.p1 with
              check1Ok := ok'
              aborted := Function.update s.p1.aborted mId true }
            return (.ack, { s with p1 := p1' })
        | _, _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .respondChal2 mId j es =>
      if mId < c && j < K && s.p1.check1Ok mId j == some true &&
          (s.p1.check2Ok mId j).isNone && es.length = K && !s.p1.aborted mId then
        match s.p1.choice mId j, s.p1.recvV mId j with
        | some ch, some vs => do
          match ← checkRecvLoop (linY2 c κ mId j) (linA2 c κ mId j) K es vs ch K with
          | .waiting => return (.ack, s)
          | .passed ys => do
            openB2Loop c κ mId j es ys K
            let ok' := Function.update s.p1.check2Ok mId
              (Function.update (s.p1.check2Ok mId) j (some true))
            return (.ack, { s with p1 := { s.p1 with check2Ok := ok' } })
          | .failed =>
            let ok' := Function.update s.p1.check2Ok mId
              (Function.update (s.p1.check2Ok mId) j (some false))
            let p1' := { s.p1 with
              check2Ok := ok'
              aborted := Function.update s.p1.aborted mId true }
            return (.ack, { s with p1 := p1' })
        | _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .openE mId =>
      if mId < c && (s.p1.beaverE mId).isNone && !s.p1.aborted mId &&
          allNat (fun j => s.p1.check2Ok mId j == some true) K then
        match s.p1.req mId with
        | some sp =>
          match s.p1.bits sp.idB with
          | some b => do
            let _ ← qHComAnd 1 (.openLin (linE c κ mId sp.idB))
            let be' := Function.update s.p1.beaverE mId (some (b ^^ p1XorC s.p1 mId K))
            return (.ack, { s with p1 := { s.p1 with beaverE := be' } })
          | none => pure (.ack, s)
        | none => pure (.ack, s)
      else pure (.ack, s)
    | .commitV mId =>
      if mId < c && (s.p1.beaverV mId).isNone && !s.p1.aborted mId then
        match s.p1.req mId, s.p1.beaverE mId with
        | some sp, some _ =>
          if (s.p1.bits sp.idV).isNone then do
            let od ← qHComAnd 1 (.queryOpen (linD c κ mId sp.idA))
            match od with
            | some (.openedLin _ d) =>
              let v := p1XorV s.p1 mId K ^^ (d && p1XorC s.p1 mId K)
              let _ ← qHComAnd 1 (.commit sp.idV v)
              let _ ← qHComAnd 1 (.openLin (linCheckV c κ mId sp.idV d))
              let p1' := { s.p1 with
                bits := Function.update s.p1.bits sp.idV (some v)
                beaverV := Function.update s.p1.beaverV mId (some v) }
              return (.ack, { s with p1 := p1' })
            | some .aborted =>
              let p1' := { s.p1 with aborted := Function.update s.p1.aborted mId true }
              return (.ack, { s with p1 := p1' })
            | _ => return (.ack, s)
          else pure (.ack, s)
        | _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .finish1 mId =>
      if mId < c && (s.p1.outShare mId).isNone && !s.p1.aborted mId then
        match s.p1.req mId, s.p1.beaverE mId, s.p1.beaverV mId with
        | some sp, some e, some v => do
          let od ← qHComAnd 1 (.queryOpen (linD c κ mId sp.idA))
          let ou ← qHComAnd 1 (.queryOpen (linCheckU c κ mId sp.idU e))
          match od, ou with
          | some (.openedLin _ d), some (.openedLin _ w) =>
            if w == (d && e) then
              let p1' := { s.p1 with outShare := Function.update s.p1.outShare mId (some v) }
              return (.ack, { s with p1 := p1' })
            else
              let p1' := { s.p1 with aborted := Function.update s.p1.aborted mId true }
              return (.ack, { s with p1 := p1' })
          | some .aborted, _ | _, some .aborted =>
            let p1' := { s.p1 with aborted := Function.update s.p1.aborted mId true }
            return (.ack, { s with p1 := p1' })
          | _, _ => return (.ack, s)
        | _, _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .abortParty mId _ =>
      if mId < c && (s.p1.outShare mId).isNone then
        if (s.p1.req mId).isSome then
          let p1' := { s.p1 with aborted := Function.update s.p1.aborted mId true }
          pure (.ack, { s with p1 := p1' })
        else pure (.ack, s)
      else pure (.ack, s)
    | _ => pure (.ack, s)

/-- Outer network dispatch routing every `MulNetQ` to its strictly owning party handler. -/
def hComMulNetHandle (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    (s : HComMulHybridState) : ProbOracleComp MulPartySpec (MulNetR × HComMulHybridState) :=
  match q with
  | .initR _ | .startOT0 _ _ | .respondChal1 _ _ _ | .sendChal2 _ _ | .verifyChal2 _ _
  | .openD _ | .commitU _ | .finish0 _ | .abortParty _ 0 =>
    hComMulNetP0 c κ C q s
  | .startOT1 _ _ | .commitOT1 _ _ | .check0Com _ _ | .sendChal1 _ _ | .verifyChal1 _ _
  | .respondChal2 _ _ _ | .openE _ | .commitV _ | .finish1 _ | .abortParty _ 1 =>
    hComMulNetP1 c κ C q s

/-- Heterogeneous two-session hybrid protocol realizing `fHComMul cap` from `fHComAnd (mulExtCap
cap)` (session `0`) and `(fotFixedLen mulOTLen).multiSession MulOTSID` (session `1`). -/
def hComMulHybrid (cap : ℕ → ℕ) :
    HetMultiHybridProtocol 2 2 HComMulInput HComMulOutput MulNetQ MulNetR
      HComMulSubIn HComMulSubOut :=
  fun κ C =>
    { State := HComMulHybridState
      init := pure {}
      handle
        | .inl (i, x) => hComMulPartyHandle (cap κ) C i x
        | .inr q => hComMulNetHandle (cap κ) κ C q }

/-- The two ideal subroutine protocols instantiated by `hComMulProtocol cap`. -/
def hComMulIdealSubs (cap : ℕ → ℕ) :
    (j : Fin 2) → Protocol 2 (HComMulSubIn j) (HComMulSubOut j)
      (HComMulIdealNQ j) (HComMulIdealNR j)
  | 0 => (fHComAnd (mulExtCap cap)).toProtocol
  | 1 => ((fotFixedLen mulOTLen).multiSession MulOTSID).toProtocol

/-- The `(fHComAnd, fotFixedLen.multiSession)`-hybrid protocol realizing `fHComMul cap`. -/
abbrev hComMulProtocol (cap : ℕ → ℕ) :=
  composeHetFamily (hComMulHybrid cap) (hComMulIdealSubs cap)

/-! ### Capacity-independent call-budget bounds -/

private theorem qb_qHComAnd (party : Fin 2) (x : HComAndInput) :
    OracleComp.IsQueryBounded (qHComAnd party x) 1 :=
  OracleComp.IsCostBounded.query (spec := probOracleSpec MulPartySpec) (cost := fun _ => 1)
    (Sum.inr ⟨0, party, x⟩)

private theorem qb_qOT (party : Fin 2) (sid : MulOTSID) (x : OTInput (List Bool)) :
    OracleComp.IsQueryBounded (qOT party sid x) 1 :=
  OracleComp.IsCostBounded.query (spec := probOracleSpec MulPartySpec) (cost := fun _ => 1)
    (Sum.inr ⟨1, party, ⟨sid, x⟩⟩)

private theorem qb_commitList (party : Fin 2) (slotFn : ℕ → ℕ) (bs : List Bool) :
    ∀ k, OracleComp.IsQueryBounded (commitListLoop party slotFn bs k) k
  | 0 => .pure _ _
  | k + 1 =>
    ((qb_commitList party slotFn bs k).bind fun _ =>
      (qb_qHComAnd party _).bind (m := 0) fun _ => .pure _ _).mono (by omega)

private theorem qb_pollCommits (party : Fin 2) (slotFn : ℕ → ℕ) :
    ∀ k, OracleComp.IsQueryBounded (pollCommitsLoop party slotFn k) k
  | 0 => .pure _ _
  | k + 1 =>
    ((qb_pollCommits party slotFn k).bind (m := 1) fun ok => by
      cases ok
      · exact .pure _ _
      · exact ((qb_qHComAnd party _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
    ).mono (by omega)

private theorem qb_openCheckPair (linY linA : ℕ → Bool → List ℕ) (es : List Bool) :
    ∀ k, OracleComp.IsQueryBounded (openCheckPairLoop linY linA es k) (2 * k)
  | 0 => .pure _ _
  | k + 1 =>
    ((qb_openCheckPair linY linA es k).bind fun _ =>
      (qb_qHComAnd 0 _).bind fun _ =>
        (qb_qHComAnd 0 _).bind (m := 0) fun _ => .pure _ _).mono (by omega)

private theorem qb_checkRecv (linY linA : ℕ → Bool → List ℕ) (vShift : ℕ)
    (es vs : List Bool) (ch : Bool) :
    ∀ k, OracleComp.IsQueryBounded (checkRecvLoop linY linA vShift es vs ch k) (2 * k)
  | 0 => .pure _ _
  | k + 1 =>
    ((qb_checkRecv linY linA vShift es vs ch k).bind (m := 2) fun prev => by
      cases prev with
      | waiting | failed => exact .pure _ _
      | passed ys =>
        exact ((qb_qHComAnd 1 _).bind fun oy =>
          (qb_qHComAnd 1 _).bind (m := 0) fun oa => by
            cases oy <;> cases oa <;> (try cases ‹HComAndOutput›) <;>
              (try cases ‹HComAndOutput›) <;> dsimp only <;> (try split_ifs) <;>
              exact .pure _ _).mono (by omega)).mono (by omega)

private theorem qb_openB2 (c κ mId j : ℕ) (es ys : List Bool) :
    ∀ k, OracleComp.IsQueryBounded (openB2Loop c κ mId j es ys k) k
  | 0 => .pure _ _
  | k + 1 =>
    ((qb_openB2 c κ mId j es ys k).bind fun _ =>
      (qb_qHComAnd 1 _).bind (m := 0) fun _ => .pure _ _).mono (by omega)

private theorem qb_verifyB2 (c κ mId j : ℕ) (R : Bool) (rMasks uMasks es : List Bool) :
    ∀ k, OracleComp.IsQueryBounded (verifyB2Loop c κ mId j R rMasks uMasks es k) k
  | 0 => .pure _ _
  | k + 1 =>
    ((qb_verifyB2 c κ mId j R rMasks uMasks es k).bind (m := 1) fun prev => by
      cases prev with
      | waiting | failed => exact .pure _ _
      | passed _ =>
        exact ((qb_qHComAnd 0 _).bind (m := 0) fun ob => by
          cases ob with
          | none => exact .pure _ _
          | some o => cases o <;> dsimp only <;> (try split_ifs) <;> exact .pure _ _).mono
          (by omega)).mono (by omega)

private theorem qb_partyHandle (c κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (x : HComMulInput) (s : HComMulHybridState) :
    OracleComp.IsQueryBounded (hComMulPartyHandle c C i x s) (4 * κ + 8) := by
  dsimp only [hComMulPartyHandle]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]; exact .pure _ _
  · simp only [hi, ↓reduceIte]
    cases x with
    | commit _ _ | openLin _ | queryCommit _ | queryOpen _ | proveAnd _ _ _ | queryAnd _ _ _ =>
      dsimp only; split_ifs
      all_goals first
        | exact ((qb_qHComAnd i _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
        | exact .pure _ _
    | reqMul _ _ => dsimp only; split_ifs <;> exact .pure _ _
    | queryMul mId =>
      dsimp only; split_ifs
      all_goals first
        | (cases s.p0.outShare mId <;> exact .pure _ _)
        | (cases s.p1.outShare mId <;> exact .pure _ _)

private theorem qb_commit_open_step {α : Type} (p : Fin 2) (q : HComAndInput)
    (c1 c2 : Bool → HComAndInput) (retOk : Bool → α) (retAb retWait : α) (n : ℕ) (hn : 3 ≤ n) :
    OracleComp.IsQueryBounded (do
      let o ← qHComAnd p q
      match o with
      | some (.openedLin _ b) =>
        let _ ← qHComAnd p (c1 b)
        let _ ← qHComAnd p (c2 b)
        pure (retOk b)
      | some .aborted => pure retAb
      | _ => pure retWait) n :=
  ((qb_qHComAnd p q).bind (m := 2) fun o => by
    rcases o with _ | (_ | _ | _ | _) <;> try exact .pure _ _
    exact ((qb_qHComAnd p _).bind fun _ =>
      (qb_qHComAnd p _).bind (m := 0) fun _ => .pure _ _).mono (by omega)).mono (by omega)

private theorem qb_netP0 (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ) (s : HComMulHybridState) :
    OracleComp.IsQueryBounded (hComMulNetP0 c κ C q s) (4 * κ + 8) := by
  have hK : mulCheckReps κ = κ + 1 := rfl
  have hL : mulOTLen κ = 2 * (κ + 1) + 1 := rfl
  dsimp only [hComMulNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte]
    cases q <;> exact .pure _ _
  simp only [h0, ↓reduceIte]
  cases q <;> dsimp only <;> repeat' (first | exact .pure _ _ | split)
  · exact ((Machine.isQueryBounded_sample unifBool_isQueryBounded).bind fun _ =>
      (qb_qHComAnd 0 _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
  · exact ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind fun rM =>
      (Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind fun uM =>
      (qb_commitList 0 _ rM _).bind fun _ => (qb_commitList 0 _ uM _).bind fun _ =>
      (qb_qOT 0 _ _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
  · exact ((qb_openCheckPair _ _ _ _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
  · exact ((qb_qHComAnd 0 _).bind fun _ =>
      (qb_pollCommits 0 _ _).bind (m := 2 * mulCheckReps κ + 1) fun _ => by
        split <;> try exact .pure _ _
        exact ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind fun es =>
          (qb_openCheckPair _ _ es _).bind (m := 0) fun _ => .pure _ _).mono (by omega)).mono
      (by omega)
  · exact ((qb_verifyB2 c κ _ _ _ _ _ _ _).bind (m := 0) fun r => by
      cases r <;> exact .pure _ _).mono (by omega)
  · exact ((qb_qHComAnd 0 _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
  · exact qb_commit_open_step 0 _ _ _ _ _ _ _ (by omega)
  · exact ((qb_qHComAnd 0 _).bind (m := 0) fun ov => by
      rcases ov with _ | (_ | _ | _ | _) <;> try exact .pure _ _
      cases ‹Bool› <;> exact .pure _ _).mono (by omega)

private theorem qb_netP1 (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ) (s : HComMulHybridState) :
    OracleComp.IsQueryBounded (hComMulNetP1 c κ C q s) (4 * κ + 8) := by
  have hK : mulCheckReps κ = κ + 1 := rfl
  have hL : mulOTLen κ = 2 * (κ + 1) + 1 := rfl
  dsimp only [hComMulNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, ↓reduceIte]
    cases q <;> exact .pure _ _
  simp only [h1, ↓reduceIte]
  cases q <;> dsimp only <;> repeat' (first | exact .pure _ _ | split)
  · exact ((Machine.isQueryBounded_sample unifBool_isQueryBounded).bind fun _ =>
      (qb_qOT 1 _ _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
  · exact ((qb_qOT 1 _ _).bind (m := 1 + mulOTLen κ) fun out => by
      rcases out with _ | (vs | _) <;> try exact .pure _ _
      dsimp only
      split <;> try exact .pure _ _
      exact ((qb_qHComAnd 1 _).bind fun _ =>
        (qb_commitList 1 _ vs _).bind (m := 0) fun _ => .pure _ _).mono (by omega)).mono (by omega)
  · exact ((qb_qHComAnd 1 _).bind fun _ => (qb_pollCommits 1 _ _).bind fun _ =>
      (qb_pollCommits 1 _ _).bind (m := 0) fun _ => by
        split <;> exact .pure _ _).mono (by omega)
  · exact ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind
      (m := 0) fun _ => .pure _ _).mono (by omega)
  · exact ((qb_checkRecv _ _ 0 _ _ _ _).bind (m := 0) fun r => by
      cases r <;> exact .pure _ _).mono (by omega)
  · exact ((qb_checkRecv _ _ _ _ _ _ _).bind (m := mulCheckReps κ) fun r => by
      rcases r with _ | ys | _ <;> try exact .pure _ _
      exact ((qb_openB2 c κ _ _ _ ys _).bind (m := 0) fun _ => .pure _ _).mono (by omega)).mono
      (by omega)
  · exact ((qb_qHComAnd 1 _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
  · exact qb_commit_open_step 1 _ _ _ _ _ _ _ (by omega)
  · exact ((qb_qHComAnd 1 _).bind fun _ => (qb_qHComAnd 1 _).bind (m := 0) fun _ => by
      repeat' (first | exact .pure _ _ | split)).mono (by omega)

/-- `hComMulHybrid cap` makes at most `4 * κ + 8` calls per activation (independent of `cap`). -/
theorem hComMulHybrid_polyBounded (cap : ℕ → ℕ) :
    (hComMulHybrid cap).PolyBounded (4 * Polynomial.X + 8) := fun κ C => by
  have hev : (4 * Polynomial.X + 8 : Polynomial ℕ).eval κ = 4 * κ + 8 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  rw [hev]
  refine ⟨.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · exact qb_partyHandle (cap κ) κ C i x s
  · dsimp only [hComMulHybrid, StateT.run]
    cases q with
    | initR _ | startOT0 _ _ | respondChal1 _ _ _ | sendChal2 _ _ | verifyChal2 _ _
    | openD _ | commitU _ | finish0 _ =>
      dsimp only [hComMulNetHandle]; exact qb_netP0 (cap κ) κ C _ s
    | startOT1 _ _ | commitOT1 _ _ | check0Com _ _ | sendChal1 _ _ | verifyChal1 _ _
    | respondChal2 _ _ _ | openE _ | commitV _ | finish1 _ =>
      dsimp only [hComMulNetHandle]; exact qb_netP1 (cap κ) κ C _ s
    | abortParty mId p =>
      fin_cases p
      · dsimp only [hComMulNetHandle]; exact qb_netP0 (cap κ) κ C (.abortParty mId 0) s
      · dsimp only [hComMulNetHandle]; exact qb_netP1 (cap κ) κ C (.abortParty mId 1) s

/-- Both ideal subroutines of `hComMulProtocol cap` are deterministic with call budget `0`. -/
theorem hComMulIdealSubs_polyBounded (cap : ℕ → ℕ) (j : Fin 2) :
    (hComMulIdealSubs cap j).PolyBounded 0 := by
  fin_cases j
  · exact fHComAnd_polyBounded (mulExtCap cap)
  · exact IdealFunctionality.multiSession_polyBounded_of_zero MulOTSID
      (fotFixedLen_polyBounded mulOTLen)

/-- Capacity-independent call budget `4 * X + 9` for `hComMulProtocol cap`. -/
theorem hComMulProtocol_polyBounded (cap : ℕ → ℕ) :
    (hComMulProtocol cap).PolyBounded (4 * Polynomial.X + 9) :=
  (composeHetFamily_polyBounded (hComMulHybrid_polyBounded cap)
    (hComMulIdealSubs_polyBounded cap)).mono fun κ => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_ofNat]
      omega

end Cslib.Crypto.Protocols.UC
