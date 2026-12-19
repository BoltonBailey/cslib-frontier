/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.Protocol
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Passive-OT Two-Party GMW Protocol, Simulator, and Activation Call Bound

This module defines `gmwPassiveProtocol` (the `gmwHybrid C_circ` hybrid composed with honest
`fot Bool` sessions `sessionRouter ∅`) and its explicit `2`-call-per-activation simulator
`gmwPassiveSim`, proving the uniform per-activation call budget `gmwPassiveSim_isBounded`.

## Model boundary

* `gmwHybrid` keeps corrupted parties' input sharing, local gate evaluation, and output
  reconstruction honest; hardcoding `sessionRouter ∅` prevents active OT table injection or
  party-`1` OT receiver drops while preserving corrupted-party `readView` inspection under
  `corruptRouter C`. Hence `gmwPassiveProtocol` models full semi-honest / passive corruption with
  scheduling and abort in the `fot`-hybrid model (not active GMW with passive OT).
* At `C = ∅`, `gmwPassiveProtocol C_circ κ ∅ = gmwFotProtocol C_circ κ ∅` definitionally
  (`gmwPassiveProtocol_empty`). Because `sessionRouter ∅` and `(fot Bool).toProtocol κ ∅` are
  hardcoded, `gmwPassiveProtocol` cannot plug into `UC.Realizes.composeMulti` to instantiate
  `fot Bool` for `C ≠ ∅`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMW2PC.GMWPassiveNetQ`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.GMWPassiveNetR`: network request and reply ports of
  `gmwPassiveProtocol` behind `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveProtocol`: `gmwHybrid C_circ` composed with honest
  `fot Bool` sessions (`sessionRouter ∅`).
* `Cslib.Crypto.Protocols.UC.GMW2PC.GMWPassiveSimState`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveSim`: simulator state and explicit `2`-call-per-
  activation simulator for `gmwPassiveProtocol C_circ`.

## Main results

* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveProtocol_empty`: definitional equality with
  `gmwFotProtocol` at `C = ∅`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveSim_isBounded`: uniform `2`-call-per-activation
  bound on `gmwPassiveSim` across all `κ` and `C : Finset (Fin 2)`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.GMW2PC

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability

/-- Network request port of `gmwPassiveProtocol` (and `gmwFotProtocol`) behind `dummyAdversary`.
-/
abbrev GMWPassiveNetQ (n gCount : ℕ) : Type :=
  RoutedNetQ 2 (SFEInput (BitString n))
    (MultiNetQ (2 * gCount) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor))

/-- Network reply port of `gmwPassiveProtocol` (and `gmwFotProtocol`) behind `dummyAdversary`. -/
abbrev GMWPassiveNetR (n k gCount : ℕ) : Type :=
  RoutedNetR (SFEOutput (BitString k))
    (GMWNetR n k gCount ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)

/-- Passive-OT composition of `gmwHybrid C_circ` with honest `fot Bool` sessions
(`sessionRouter ∅`). Unlike `gmwFotProtocol`, `sessionRouter ∅` prevents active OT table
injection or party-`1` OT receiver drops while preserving corrupted-party `readView` inspection
under `corruptRouter C`; at `C = ∅` both protocols are definitionally equal. Note that
`gmwHybrid` keeps corrupted parties' input sharing, local gates, and output reconstruction honest,
and hardcoding `(fot Bool).toProtocol κ ∅` prevents plugging into `UC.Realizes.composeMulti` for
`C ≠ ∅`. -/
noncomputable def gmwPassiveProtocol {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    Protocol 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (MultiNetQ (2 * C_circ.size) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor))
      (GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) :=
  fun κ C =>
    (multiHybridWrap (gmwHybrid C_circ κ C)).comp
      (sessionRouter ∅ fun (_ : Fin (2 * C_circ.size)) => (fot Bool).toProtocol κ ∅)

/-- At `C = ∅`, `gmwPassiveProtocol C_circ` is definitionally equal to `gmwFotProtocol C_circ`.
-/
@[simp] theorem gmwPassiveProtocol_empty {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) :
    gmwPassiveProtocol C_circ κ ∅ = gmwFotProtocol C_circ κ ∅ := rfl

/-- Internal state maintained by `gmwPassiveSim` mirroring visible control flags, corrupted-party
shares/views, and per-session `OTStatus` flags without seeing honest inputs. -/
@[ext]
structure GMWPassiveSimState (n k gCount : ℕ) : Type where
  /-- Whether each party's input-sharing mask has been sampled. -/
  hasMask : Fin 2 → Bool := fun _ => false
  /-- Number of completed circuit gates. -/
  gateDone : ℕ := 0
  /-- Whether the current nonlinear gate has completed `prepMulGate`. -/
  curPrep : Bool := false
  /-- Whether each party's output has been delivered. -/
  delivered : Fin 2 → Bool := fun _ => false
  /-- Whether execution has aborted. -/
  aborted : Bool := false
  /-- Recorded input of party `0` when `0 ∈ C`. -/
  in0 : Option (BitString n) := none
  /-- Recorded input of party `1` when `1 ∈ C`. -/
  in1 : Option (BitString n) := none
  /-- Simulated input-sharing masks when `C ≠ ∅`. -/
  masks : Fin 2 → Option (BitString n) := fun _ => none
  /-- Simulated multiplication-gate masks when `0 ∈ C`. -/
  gateMasks : Fin gCount → Option BitPair := fun _ => none
  /-- Simulated gate shares for party `0` when `0 ∈ C`. -/
  gateShare0 : Fin gCount → Option Bool := fun _ => none
  /-- Simulated gate shares for party `1` when `1 ∈ C`. -/
  gateShare1 : Fin gCount → Option Bool := fun _ => none
  /-- Simulated OT sender tables recorded for party `0` when `0 ∈ C`. -/
  gateOTSent : Fin gCount → Option OTPair := fun _ => none
  /-- Simulated OT receiver choices recorded for party `1` when `1 ∈ C`. -/
  gateOTChoices : Fin gCount → Option BitPair := fun _ => none
  /-- Pending simulated OT outputs for party `1` when `1 ∈ C`. -/
  gateOTPending : Fin gCount → Option BitPair := fun _ => none
  /-- Completed simulated OT outputs recorded for party `1` when `1 ∈ C`. -/
  gateOTOut : Fin gCount → Option BitPair := fun _ => none
  /-- Peer output wire share for party `0` when `0 ∈ C`. -/
  peerOut0 : Option (BitString k) := none
  /-- Peer output wire share for party `1` when `1 ∈ C`. -/
  peerOut1 : Option (BitString k) := none
  /-- Simulated status of each underlying `fot` session. -/
  ot : Fin (2 * gCount) → OTStatus := fun _ => ⟨false, false, false, false⟩

/-- Whether both parties' input-sharing masks have been sampled. -/
def GMWPassiveSimState.inputsShared {n k gCount : ℕ}
    (s : GMWPassiveSimState n k gCount) : Bool :=
  s.hasMask 0 && s.hasMask 1

/-- Whether the simulator can advance a gate step (`evalLocalGate` or `prepMulGate`). -/
def GMWPassiveSimState.canStepGate {n k gCount : ℕ}
    (s : GMWPassiveSimState n k gCount) : Bool :=
  !s.aborted && s.inputsShared && !s.curPrep

/-- Whether a nonlinear gate is prepared and awaiting `finishMulGate`. -/
def GMWPassiveSimState.canFinishMul {n k gCount : ℕ}
    (s : GMWPassiveSimState n k gCount) : Bool :=
  !s.aborted && s.inputsShared && s.curPrep

/-- Whether all circuit gates have completed and outputs can be delivered. -/
def GMWPassiveSimState.canDeliver {n k gCount : ℕ}
    (s : GMWPassiveSimState n k gCount) : Bool :=
  !s.aborted && s.inputsShared && decide (s.gateDone = gCount)

/-- Simulated wire share for party `0`. -/
def GMWPassiveSimState.wireShare0 {n k gCount : ℕ}
    (s : GMWPassiveSimState n k gCount) : Wire (2 * n) gCount → Bool :=
  wireShare (inputShare0 s.in0 (s.masks 0) (s.masks 1)) s.gateShare0

/-- Simulated wire share for party `1`. -/
def GMWPassiveSimState.wireShare1 {n k gCount : ℕ}
    (s : GMWPassiveSimState n k gCount) : Wire (2 * n) gCount → Bool :=
  wireShare (inputShare1 s.in1 (s.masks 0) (s.masks 1)) s.gateShare1

/-- Corrupted-party view reconstructed from `GMWPassiveSimState`. -/
def GMWPassiveSimState.extractView {n k gCount : ℕ}
    (s : GMWPassiveSimState n k gCount) (i : Fin 2) : GMWPartyView n k gCount :=
  if i = 0 then
    .party0 {
      input := s.in0
      ownMask := s.masks 0
      peerInShare := s.masks 1
      gateMasks := s.gateMasks
      wireShares := s.gateShare0
      otSent := s.gateOTSent
      peerOutShare := s.peerOut0 }
  else
    .party1 {
      input := s.in1
      ownMask := s.masks 1
      peerInShare := s.masks 0
      wireShares := s.gateShare1
      otChoices := s.gateOTChoices
      otReceived := s.gateOTOut
      peerOutShare := s.peerOut1 }

attribute [gmw_simps]
  GMWControl.inputsShared GMWState.wireShare0 GMWState.wireShare1 GMWState.extractView
  GMWPassiveSimState.wireShare0 GMWPassiveSimState.wireShare1 GMWPassiveSimState.extractView

/-- Pure status-only transition of an `OTBackdoor` command on `OTStatus`. -/
def stepOTStatus (q : OTBackdoor) (st : OTStatus) : OTBackdoorReply × OTStatus :=
  match q with
  | .query => (.status st, st)
  | .deliver =>
    if st.senderReady && st.receiverReady && !st.aborted then
      (.ack, { st with delivered := true })
    else (.ack, st)
  | .abort =>
    if !st.delivered then (.ack, { st with aborted := true }) else (.ack, st)

/-- Simulator transition for `GMWNetQ.evalLocalGate`. -/
def simStepEvalLocalGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (s : GMWPassiveSimState n k C_circ.size) : GMWPassiveSimState n k C_circ.size :=
  if s.canStepGate then
    if hlt : s.gateDone < C_circ.size then
      let g : Fin C_circ.size := ⟨s.gateDone, hlt⟩
      match C_circ.program.lines g with
      | ⟨.const b, _⟩ =>
        { s with
          gateDone := s.gateDone + 1
          curPrep := false
          gateShare0 := if 0 ∈ C then Function.update s.gateShare0 g (some b) else s.gateShare0
          gateShare1 :=
            if 1 ∈ C then Function.update s.gateShare1 g (some false) else s.gateShare1 }
      | ⟨.not, ws⟩ =>
        { s with
          gateDone := s.gateDone + 1
          curPrep := false
          gateShare0 := if 0 ∈ C then Function.update s.gateShare0 g
            (some !(s.wireShare0 (ws 0))) else s.gateShare0
          gateShare1 := if 1 ∈ C then Function.update s.gateShare1 g
            (some (s.wireShare1 (ws 0))) else s.gateShare1 }
      | ⟨.and, _⟩ | ⟨.or, _⟩ => s
    else s
  else s

/-- Simulator handler for `GMWNetQ.prepMulGate`. -/
noncomputable def simStepPrepMulGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (s : GMWPassiveSimState n k C_circ.size) :
    ProbOracleComp
      (netSpec (RoutedNetQ 2 (SFEInput (BitString n)) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput (BitString k)) (SFEBackdoorReply 2)))
      ((GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) ×
        GMWPassiveSimState n k C_circ.size) :=
  if s.canStepGate then
    if hlt : s.gateDone < C_circ.size then
      let g : Fin C_circ.size := ⟨s.gateDone, hlt⟩
      match binaryWires (C_circ.program.lines g) with
      | some (_, w₀, w₁) =>
        let ot1 := Function.update s.ot (slot g false)
          { s.ot (slot g false) with senderReady := true, receiverReady := true }
        let ot2 := Function.update ot1 (slot g true)
          { ot1 (slot g true) with senderReady := true, receiverReady := true }
        if 0 ∈ C then do
          let r ← ProbOracleComp.sample ($ᵗ Bool)
          let sc ← ProbOracleComp.sample ($ᵗ Bool)
          let a₀ := s.wireShare0 w₀
          let b₀ := s.wireShare0 w₁
          let a₁ := s.wireShare1 w₀
          let b₁ := s.wireShare1 w₁
          let pend := if 1 ∈ C then Function.update s.gateOTPending g
            (some ⟨xor r (a₀ && b₁), xor sc (a₁ && b₀)⟩) else s.gateOTPending
          let ch := if 1 ∈ C then Function.update s.gateOTChoices g (some ⟨b₁, a₁⟩)
            else s.gateOTChoices
          return (.inl .ack, { s with
            curPrep := true
            gateMasks := Function.update s.gateMasks g (some ⟨r, sc⟩)
            gateOTSent := Function.update s.gateOTSent g
              (some ⟨⟨r, xor r a₀⟩, ⟨sc, xor sc b₀⟩⟩)
            gateOTChoices := ch
            gateOTPending := pend
            ot := ot2 })
        else if 1 ∈ C then do
          let t₀ ← ProbOracleComp.sample ($ᵗ Bool)
          let t₁ ← ProbOracleComp.sample ($ᵗ Bool)
          return (.inl .ack, { s with
            curPrep := true
            gateOTChoices := Function.update s.gateOTChoices g
              (some ⟨s.wireShare1 w₁, s.wireShare1 w₀⟩)
            gateOTPending := Function.update s.gateOTPending g (some ⟨t₀, t₁⟩)
            ot := ot2 })
        else
          pure (.inl .ack, { s with curPrep := true, ot := ot2 })
      | none => pure (.inl .ack, s)
    else pure (.inl .ack, s)
  else pure (.inl .ack, s)

/-- Simulator handler for `GMWNetQ.finishMulGate`. -/
def simStepFinishMulGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (s : GMWPassiveSimState n k C_circ.size) :
    ProbOracleComp
      (netSpec (RoutedNetQ 2 (SFEInput (BitString n)) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput (BitString k)) (SFEBackdoorReply 2)))
      ((GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) ×
        GMWPassiveSimState n k C_circ.size) :=
  if s.canFinishMul then
    if hlt : s.gateDone < C_circ.size then
      let g : Fin C_circ.size := ⟨s.gateDone, hlt⟩
      match binaryWires (C_circ.program.lines g) with
      | some (op, w₀, w₁) =>
        let st0 := s.ot (slot g false)
        let st1 := s.ot (slot g true)
        if st0.aborted || st1.aborted then do
          let _ ← ProbOracleComp.query (.inr .abort)
          return (.inl .ack, { s with aborted := true })
        else if st0.delivered && st1.delivered then
          let masks := (s.gateMasks g).getD ⟨false, false⟩
          let pend := (s.gateOTPending g).getD ⟨false, false⟩
          let gs0 := if 0 ∈ C then Function.update s.gateShare0 g
            (some (mulShare0 op (s.wireShare0 w₀) (s.wireShare0 w₁) masks.fstBit masks.sndBit))
            else s.gateShare0
          let gs1 := if 1 ∈ C then Function.update s.gateShare1 g
            (some (mulShare1 op (s.wireShare1 w₀) (s.wireShare1 w₁) pend.fstBit pend.sndBit))
            else s.gateShare1
          let gout := if 1 ∈ C then Function.update s.gateOTOut g (some pend) else s.gateOTOut
          pure (.inl .ack, { s with
            gateDone := s.gateDone + 1
            curPrep := false
            gateShare0 := gs0
            gateShare1 := gs1
            gateOTOut := gout })
        else pure (.inl .ack, s)
      | none => pure (.inl .ack, s)
    else pure (.inl .ack, s)
  else pure (.inl .ack, s)

/-- Simulator handler for `GMWNetQ.deliverOutput i`. -/
def simStepDeliverOutput {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (i : Fin 2) (s : GMWPassiveSimState n k C_circ.size) :
    ProbOracleComp
      (netSpec (RoutedNetQ 2 (SFEInput (BitString n)) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput (BitString k)) (SFEBackdoorReply 2)))
      ((GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) ×
        GMWPassiveSimState n k C_circ.size) :=
  if s.canDeliver then do
    let _ ← ProbOracleComp.query (.inr (.deliver i))
    let s1 := { s with delivered := Function.update s.delivered i true }
    if i ∈ C then do
      let r ← ProbOracleComp.query (.inl (i, .query))
      match r with
      | .inl (some (.output y)) =>
        if i = 0 then
          return (.inl .ack, { s1 with
            peerOut0 := some (fun j =>
              xor (s1.wireShare0 (C_circ.outputs (finProdFinEquiv (0, j)))) (y j)) })
        else
          return (.inl .ack, { s1 with
            peerOut1 := some (fun j =>
              xor (y j) (s1.wireShare1 (C_circ.outputs (finProdFinEquiv (1, j))))) })
      | _ => return (.inl .ack, s1)
    else return (.inl .ack, s1)
  else pure (.inl .ack, s)

/-- Outer `GMWNetQ` activation handler for `gmwPassiveSim`. -/
noncomputable def simHandleOuter {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (gq : GMWNetQ) (s : GMWPassiveSimState n k C_circ.size) :
    ProbOracleComp
      (netSpec (RoutedNetQ 2 (SFEInput (BitString n)) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput (BitString k)) (SFEBackdoorReply 2)))
      ((GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) ×
        GMWPassiveSimState n k C_circ.size) :=
  match gq with
  | .shareInput i => do
    let r ← ProbOracleComp.query (.inr .query)
    match r with
    | .inr (.status st) =>
      if st.submitted i && !(s.hasMask i) && !s.aborted then
        if 0 ∈ C ∨ 1 ∈ C then do
          let m ← ProbOracleComp.sample ($ᵗ BitString n)
          return (.inl .ack, { s with
            hasMask := Function.update s.hasMask i true
            masks := Function.update s.masks i (some m) })
        else return (.inl .ack, { s with hasMask := Function.update s.hasMask i true })
      else return (.inl .ack, s)
    | _ => return (.inl .ack, s)
  | .evalLocalGate => pure (.inl .ack, simStepEvalLocalGate C_circ C s)
  | .prepMulGate => simStepPrepMulGate C_circ C s
  | .finishMulGate => simStepFinishMulGate C_circ C s
  | .deliverOutput i => simStepDeliverOutput C_circ C i s
  | .abort => do
    let _ ← ProbOracleComp.query (.inr .abort)
    return (.inl .ack, { s with aborted := true })
  | .readView i =>
    if i ∈ C then pure (.inl (.view (some (s.extractView i))), s)
    else pure (.inl (.view none), s)

/-- Explicit `2`-call-per-activation simulator for `gmwPassiveProtocol C_circ` (and hence
`gmwFotProtocol C_circ` at `C = ∅`) realizing `fsfe (circuitFunctionality 2 n k C_circ)`. -/
noncomputable def gmwPassiveSim {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    Adversary 2 (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size)
      (RoutedNetQ 2 (SFEInput (BitString n)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (BitString k)) (SFEBackdoorReply 2)) :=
  fun _ C => {
    State := GMWPassiveSimState n k C_circ.size
    init := pure {}
    handle := fun q s =>
      match q with
      | .inl (i, inp) => do
        let s' := if i ∈ C then
            match inp with
            | .input val =>
              if i = 0 then (if s.in0.isNone then { s with in0 := some val } else s)
              else (if s.in1.isNone then { s with in1 := some val } else s)
            | .query => s
          else s
        let r ← ProbOracleComp.query (.inl (i, inp))
        match r with
        | .inl o => return (.inl o, s')
        | .inr _ => return (.inl none, s')
      | .inr (.outer gq) => (fun p => (.inr p.1, p.2)) <$> simHandleOuter C_circ C gq s
      | .inr (.sub _ (.inl _)) => pure (.inr (.inr (.inl none)), s)
      | .inr (.sub j (.inr bq)) =>
        let p := stepOTStatus bq (s.ot j)
        pure (.inr (.inr (.inr p.1)), { s with ot := Function.update s.ot j p.2 })
  }

/-- Every activation of `gmwPassiveSim C_circ` at every `κ` and `C` makes at most `2`
calls (and `0` at initialization). -/
theorem gmwPassiveSim_isBounded {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2)) :
    (gmwPassiveSim C_circ κ C).IsBounded 2 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 2, fun q s => ?_⟩
  rcases q with ⟨i, inp⟩ | ⟨gq | ⟨j, sq⟩⟩
  · exact OracleComp.IsCostBounded.liftBind _ _ 1 fun r => by
      cases r <;> exact OracleComp.IsCostBounded.pure _ 1
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    cases gq with
    | shareInput i =>
      refine OracleComp.IsCostBounded.liftBind _ _ 1 fun r => ?_
      rcases r with _ | _ | st <;> dsimp only <;> (try split_ifs) <;> first
        | exact OracleComp.IsCostBounded.pure _ 1
        | exact (Machine.isQueryBounded_sample (ProbComp.isQueryBounded_uniform _)).bind
            fun _ => OracleComp.IsCostBounded.pure _ 0
    | evalLocalGate | readView _ | abort =>
      dsimp only [simHandleOuter]
      repeat first
        | exact OracleComp.IsCostBounded.pure _ 2
        | exact OracleComp.IsCostBounded.liftBind _ _ 1 fun _ => OracleComp.IsCostBounded.pure _ 1
        | split
    | prepMulGate =>
      dsimp only [simHandleOuter, simStepPrepMulGate]
      repeat first
        | exact OracleComp.IsCostBounded.pure _ 2
        | exact (Machine.isQueryBounded_sample (ProbComp.isQueryBounded_uniform _)).bind
            fun _ => (Machine.isQueryBounded_sample (ProbComp.isQueryBounded_uniform _)).bind
              fun _ => OracleComp.IsCostBounded.pure _ 0
        | split
    | finishMulGate =>
      dsimp only [simHandleOuter, simStepFinishMulGate]
      repeat first
        | exact OracleComp.IsCostBounded.pure _ 2
        | exact OracleComp.IsCostBounded.liftBind _ _ 1 fun _ => OracleComp.IsCostBounded.pure _ 1
        | split
    | deliverOutput i =>
      dsimp only [simHandleOuter, simStepDeliverOutput]
      split_ifs <;> first
        | exact OracleComp.IsCostBounded.pure _ 2
        | exact OracleComp.IsCostBounded.liftBind _ _ 1 fun _ => OracleComp.IsCostBounded.pure _ 1
        | exact OracleComp.IsCostBounded.liftBind _ _ 1 fun _ =>
            OracleComp.IsCostBounded.liftBind _ _ 0 fun r => by
              rcases r with ⟨_ | ⟨_ | _⟩⟩ | _ <;> exact OracleComp.IsCostBounded.pure _ 0
  · cases sq <;> exact OracleComp.IsCostBounded.pure _ 2

end Cslib.Crypto.Protocols.UC.GMW2PC
