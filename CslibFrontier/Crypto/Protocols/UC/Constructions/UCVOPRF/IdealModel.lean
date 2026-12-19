/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.IdealModel
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Model
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Sim
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Function-Table Ideal Execution Model for Verifiable `2HashDH` UC VOPRF

This module lifts the ideal execution `(fvoprf gen outBits, compSim voprfSim A)` onto a clean
function-table `StateT _ PMF` handler `voprfIdealFnHandler` parameterized by a fixed sampled group
description `d : F.Desc` for every static corruption set `C : Finset (Fin 2)`. Together with
`eval_exec_voprfReal_eq_realFn` (`Model.lean`), both real and ideal executions share the exact
outer sampling `(gen κ).eval.bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>`
and absorbed program `absorbAdversary C A Z κ z`.

Because `voprfSimInitCore` samples the honest-server secret key `simKey ← (ZMod (F.order d))ˣ`
lazily on the first simulator activation when `0 ∉ C`, the lift couples the lazy initialization to
the eager outer `k` sampling via a one-sample probabilistic state kernel `vIdealFnKernel` and
`ProbOracleComp.runWith_map_fst_simulation_of_invariant`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFIdealFnState`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfInitIdealFnState`,
  `Cslib.Crypto.Protocols.UC.VOPRF.stepVHChalFn`,
  `Cslib.Crypto.Protocols.UC.VOPRF.stepVROOtherFn`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfIdealFnSync`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfIdealFnSampleH2`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfIdealFnROStep`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfIdealFnNetStep`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfIdealFnHandler`.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.eval_exec_voprfIdeal_eq_idealFn`: universal function-table
  presentation of the ideal VOPRF execution for every `C : Finset (Fin 2)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC dummy adversary and black-box
  simulation.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Ideal function-table state and handler -/

/-- Function-table state of `(fvoprf, voprfSim)` for fixed group description `d`. -/
structure VOPRFIdealFnState (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  /-- Honest-server nonzero secret key exponent sampled by `voprfSim` when `0 ∉ C`. -/
  simKey : (ZMod (F.order d))ˣ := 1
  /-- Committed server public key (`none` at init; write-once via `publishPK` / `registerPK`). -/
  committedKey : Option (List Bool) := none
  /-- Server-authorized tickets in `fvoprf`. -/
  allowed : ℕ := 0
  /-- Consumed tickets in `fvoprf`. -/
  used : ℕ := 0
  /-- Pending honest-client input in `fvoprf`. -/
  pending : Option (List Bool) := none
  /-- Ready honest-client digest in `fvoprf` (projected from `DeliveredEval.value`). -/
  ready : Option ℕ := none
  /-- Lazy `fvoprf` random-function table. -/
  table : Option (List Bool) × List Bool → Option ℕ := fun _ => none
  /-- Trapdoor `H₁(d, x)` unit table. -/
  h1 : List Bool → Option (ZMod (F.order d))ˣ := fun _ => none
  /-- Local `H₂(x, u)` digest cache. -/
  h2 : List Bool × List Bool → Option ℕ := fun _ => none
  /-- Local programmable `H_chal(d, tr)` cache. -/
  hChal : DLEQTranscript → Option (ZMod (F.order d)) := fun _ => none
  /-- Lazy cache for `H₁(d', x)` and `H_chal(d', tr)` on foreign group descriptions `d' ≠ d`. -/
  roOther : VOPRFROQuery F → Option VOPRFROValue := fun _ => none
  /-- Simulated pending blinded message `(r_sim, r_sim • g)`. -/
  simBlinded : Option (IdealBlinded F d) := none
  /-- Simulated honest server outgoing response `(b_sim, π_sim)`. -/
  simResp : Option VOPRFServerResp := none
  /-- Number of blinded requests answered by the simulated honest server. -/
  serverUsed : ℕ := 0

/-- Initial ideal function-table state for fixed `d` and nonzero honest-server key `k`. -/
@[expose] def voprfInitIdealFnState (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) : VOPRFIdealFnState F d where
  simKey := k

open Classical in
/-- Evaluate one `H_chal(d, tr)` query lazily on a function table. -/
@[expose] noncomputable def stepVHChalFn (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (tr : DLEQTranscript) (hChal : DLEQTranscript → Option (ZMod (F.order d))) :
    PMF (ZMod (F.order d) × (DLEQTranscript → Option (ZMod (F.order d)))) :=
  RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d))) tr hChal

open Classical in
/-- Evaluate one foreign-group (`d' ≠ d`) `voprfRO` query lazily on a function table. -/
@[expose] noncomputable def stepVROOtherFn (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (roQ : VOPRFROQuery F) (roOther : VOPRFROQuery F → Option VOPRFROValue) :
    PMF (VOPRFROValue × (VOPRFROQuery F → Option VOPRFROValue)) :=
  RandomOracle.answer (fun q => (voprfROSample F outBits κ q).eval) roQ roOther

/-- Synchronize `simBlinded` with `s.pending` for an honest client (`1 ∉ C`). -/
@[expose] noncomputable def voprfIdealFnSync (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (s : VOPRFIdealFnState F d) : PMF (VOPRFIdealFnState F d) :=
  if (1 : Fin 2) ∈ C then PMF.pure s
  else if s.pending.isSome then
    match s.simBlinded with
    | some _ => PMF.pure s
    | none => (sampleUnitElem F d).eval.map fun (r, w) =>
        { s with simBlinded := some { blind := r, blindedMsg := w } }
  else PMF.pure { s with simBlinded := none }

open Classical in
/-- Sample a fresh `outBits κ`-bit digest and store it in `s.h2` at `(x, u)`. -/
@[expose] noncomputable def voprfIdealFnSampleH2 (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) (x u : List Bool) (s : VOPRFIdealFnState F d) :
    PMF (VOPRFROValue × VOPRFIdealFnState F d) :=
  (dyadicSample outBits κ).eval.map fun y =>
    (.digest y, { s with h2 := Function.update s.h2 (x, u) (some y) })

open Classical in
/-- Function-table step of `voprfSimHandleRO` against `fvoprf`. -/
@[expose] noncomputable def voprfIdealFnROStep (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : VOPRFROQuery F) (s : VOPRFIdealFnState F d) :
    PMF (VOPRFROValue × VOPRFIdealFnState F d) :=
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then
      (stepH1Fn F d x s.h1).map fun (t, h1') =>
        (.groupElem (F.encode d (t • F.generator d)), { s with h1 := h1' })
    else
      (stepVROOtherFn F outBits κ (.hashGroup d' x) s.roOther).map fun (v, ro') =>
        (v, { s with roOther := ro' })
  | .hashOut x u => match s.h2 (x, u) with
    | some y => PMF.pure (.digest y, s)
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        if F.isElem (d, u) then
          (stepH1Fn F d x s.h1).bind fun (t, h1') =>
            (stepTableFn outBits κ (some (unblindWord F d (.ofUnit t) u), x) s.table).map
              fun (y, tab') => (.digest y, { s with
                h1 := h1', table := tab', h2 := Function.update s.h2 (x, u) (some y) })
        else voprfIdealFnSampleH2 F outBits κ d x u s
      else if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C then
        (stepH1Fn F d x s.h1).bind fun (t, h1') =>
          let s₁ := { s with h1 := h1' }
          let pk := F.encode d ((s.simKey : ZMod (F.order d)) • F.generator d)
          if u == blindWord F d (.ofUnit t) pk then
            if s.used < s.allowed then
              (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
                (.digest y, { s₁ with
                  used := s.used + 1, table := tab',
                  h2 := Function.update s.h2 (x, u) (some y) })
            else voprfIdealFnSampleH2 F outBits κ d x u s₁
          else voprfIdealFnSampleH2 F outBits κ d x u s₁
      else voprfIdealFnSampleH2 F outBits κ d x u s
  | .hashChal d' tr =>
    if F.encDesc d' == F.encDesc d then
      (stepVHChalFn F d tr s.hChal).map fun (ch, hChal') =>
        (.chal ch.val, { s with hChal := hChal' })
    else
      (stepVROOtherFn F outBits κ (.hashChal d' tr) s.roOther).map fun (v, ro') =>
        (v, { s with roOther := ro' })

open Classical in
/-- Function-table step of `voprfSimHandleNet` against `fvoprf`. -/
@[expose] noncomputable def voprfIdealFnNetStep (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (netQ : VOPRFNetQ) (s : VOPRFIdealFnState F d) :
    PMF (VOPRFNetR F.Desc × VOPRFIdealFnState F d) :=
  match netQ with
  | .readParams => PMF.pure (.params d s.committedKey, s)
  | .publishPK =>
    if (0 : Fin 2) ∉ C ∧ s.committedKey.isNone then
      let pk := F.encode d ((s.simKey : ZMod (F.order d)) • F.generator d)
      PMF.pure (.ack, { s with committedKey := some pk })
    else PMF.pure (.ack, s)
  | .registerPK pk =>
    if (0 : Fin 2) ∈ C ∧ s.committedKey.isNone ∧ F.isElem (d, pk) = true ∧
        pk ≠ F.encode d 0 then
      PMF.pure (.ack, { s with committedKey := some pk })
    else PMF.pure (.ack, s)
  | .readBlinded => PMF.pure (.blinded (s.simBlinded.map (·.blindedMsg)), s)
  | .readResponse => PMF.pure (.response s.simResp, s)
  | .deliverToServer a => match s.committedKey with
    | none => PMF.pure (.ack, s)
    | some pk =>
      if allowVDeliverToServer F C d s.serverUsed s.allowed s.simResp
          (s.simBlinded.map (·.blindedMsg)) a then
        let b := F.smul (d, (s.simKey : ZMod (F.order d)).val, a)
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
          let tr := dleqCommitTranscript F d pk a b r
          (stepVHChalFn F d tr s.hChal).map fun (cz, hChal') =>
            let sResp := dleqRespond F d r cz (s.simKey : ZMod (F.order d))
            (.ack, { s with
              hChal := hChal'
              simResp := some { evalElem := b, proof := { chal := cz.val, resp := sResp } }
              serverUsed := s.serverUsed + 1 })
      else PMF.pure (.ack, s)
  | .deliverToClient resp => match s.committedKey, s.simBlinded with
    | some pk, some sb =>
      if allowVDeliverToClient F C d s.simResp resp then
        let tr := dleqVerifyTranscript F d pk sb.blindedMsg resp.evalElem resp.proof
        (stepVHChalFn F d tr s.hChal).bind fun (ch, hChal') =>
          let s₁ := { s with hChal := hChal' }
          if ch.val == resp.proof.chal then
            if (0 : Fin 2) ∈ C then
              if unblindWord F d (.ofUnit sb.blind) resp.evalElem == pk then
                match s.pending with
                | none => PMF.pure (.ack, { s₁ with simBlinded := none })
                | some inp =>
                  (stepTableFn outBits κ (some pk, inp) s.table).map fun (y, tab') =>
                    (.ack, { s₁ with
                      pending := none, ready := some y, table := tab', simBlinded := none })
              else PMF.pure (.ack, s₁)
            else
              match s.pending with
              | none => PMF.pure (.ack, { s₁ with simResp := none, simBlinded := none })
              | some inp =>
                if s.used < s.allowed then
                  (stepTableFn outBits κ (none, inp) s.table).map fun (y, tab') =>
                    (.ack, { s₁ with
                      pending := none, used := s.used + 1, ready := some y, table := tab',
                      simResp := none, simBlinded := none })
                else PMF.pure (.ack, { s₁ with simResp := none, simBlinded := none })
          else PMF.pure (.ack, s₁)
      else PMF.pure (.ack, s)
    | _, _ => PMF.pure (.ack, s)

/-- Function-table execution handler of `(fvoprf, voprfSim)` for every `C` and fixed `d`. -/
@[expose] noncomputable def voprfIdealFnHandler (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      StateT (VOPRFIdealFnState F d) PMF (VOPRFExecSpec F q)
  | .inl (i, x), s =>
    if i ∈ C then PMF.pure (none, s)
    else if i = 0 then match x with
      | .params => PMF.pure (s.committedKey.map (.params d), s)
      | .allow => PMF.pure (none, { s with allowed := s.allowed + 1 })
      | .serverEval inp =>
        (stepTableFn outBits κ (none, inp) s.table).map fun (y, tab') =>
          (some (.value y), { s with table := tab' })
      | .eval _ | .poll => PMF.pure (none, s)
    else match x with
      | .params => PMF.pure (s.committedKey.map (.params d), s)
      | .eval inp => match s.pending with
        | none => PMF.pure (none, { s with pending := some inp, ready := none })
        | some _ => PMF.pure (none, s)
      | .poll => PMF.pure (s.ready.map .value, s)
      | .serverEval _ | .allow => PMF.pure (none, s)
  | .inr (.inl _), s => PMF.pure (.inl none, s)
  | .inr (.inr (.inl netQ)), s =>
    (voprfIdealFnSync F C d s).bind fun s₁ =>
      (voprfIdealFnNetStep F outBits κ C d netQ s₁).map fun (r, s₂) => (.inr (.inl r), s₂)
  | .inr (.inr (.inr (.inl (i, roQ)))), s =>
    if i ∈ C then
      (voprfIdealFnSync F C d s).bind fun s₁ =>
        (voprfIdealFnROStep F outBits κ C d roQ s₁).map fun (v, s₂) =>
          (.inr (.inr (.inl (some v))), s₂)
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr roQ))), s =>
    (voprfIdealFnSync F C d s).bind fun s₁ =>
      (voprfIdealFnROStep F outBits κ C d roQ s₁).map fun (v, s₂) => (.inr (.inr (.inr v)), s₂)

/-! ### Bridging `execMachine (fvoprf ...) (voprfSim ...)` to `voprfIdealFnHandler` -/

private noncomputable def voprfIdealHandler (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      StateT (VOPRFSimState F × VOPRFState F.Desc (List Bool)) PMF (VOPRFExecSpec F q) :=
  fun q st =>
    Machine.closeEval
      (((execMachine (fvoprf gen outBits).toProtocol
        (voprfSim F outBits) κ C).handle q).run st)

private noncomputable def fvoprfNetHandler (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : VOPRFIdealNetQ) → StateT (VOPRFState F.Desc (List Bool)) PMF (VOPRFIdealNetR F) :=
  fun q f =>
    Machine.closeEval
      (((corruptRouter C ((fvoprf gen outBits).toProtocol κ C)).handle (.inr q)).run f)

private theorem fvoprfNetHandler_inr (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : VOPRFBackQ (List Bool)) (f : VOPRFState F.Desc (List Bool)) :
    fvoprfNetHandler F gen outBits κ C (.inr q) f =
      (fvoprfOnBackdoor outBits q f).eval.map fun r => (.inr r.1, r.2) := by
  uc_norm [fvoprfNetHandler, corruptRouter_handle_inr_inr]
  uc_norm [fvoprf, IdealFunctionality.toProtocol, StateT.run]

private theorem fvoprfNetHandler_inl_of_mem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (x : VOPRFInput) (f : VOPRFState F.Desc (List Bool)) :
    fvoprfNetHandler F gen outBits κ C (.inl (i, x)) f =
      (fvoprfOnInput outBits i x f).eval.map fun r => (.inl r.1, r.2) := by
  uc_norm [fvoprfNetHandler, corruptRouter_handle_inr_inl_of_mem C _ hi]
  uc_norm [fvoprf, IdealFunctionality.toProtocol, StateT.run]

private theorem voprfIdealHandler_inl_of_mem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (x : VOPRFInput)
    (st : VOPRFSimState F × VOPRFState F.Desc (List Bool)) :
    voprfIdealHandler F gen outBits κ C (.inl (i, x)) st = PMF.pure (none, st) := by
  uc_norm [voprfIdealHandler, execMachine_handle_inl_of_mem _ _ _ _ hi]

private theorem voprfIdealHandler_inl_of_notMem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (x : VOPRFInput)
    (sim : VOPRFSimState F) (f : VOPRFState F.Desc (List Bool)) :
    voprfIdealHandler F gen outBits κ C (.inl (i, x)) (sim, f) =
      (fvoprfOnInput outBits i x f).eval.map fun r => (r.1, (sim, r.2)) := by
  unfold voprfIdealHandler
  erw [execMachine_handle_inl_of_notMem _ _ _ _ hi]
  uc_norm [fvoprf, IdealFunctionality.toProtocol, StateT.run]

private theorem voprfIdealHandler_inr (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (sim : VOPRFSimState F) (f : VOPRFState F.Desc (List Bool)) :
    voprfIdealHandler F gen outBits κ C (.inr q) (sim, f) =
      (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
        (voprfSimHandle F outBits C q sim) f).map (Equiv.prodAssoc _ _ _) := by
  unfold voprfIdealHandler
  erw [execMachine_handle_inr]
  uc_norm
  exact congrArg (PMF.map (Equiv.prodAssoc _ _ _))
    (closeEval_runFrom_liftNet
      (corruptRouter C ((fvoprf gen outBits).toProtocol κ C))
      (voprfSimHandle F outBits C q sim) f)

open Classical in
private noncomputable def decodeSimKey (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) : (ZMod (F.order d))ˣ :=
  if hu : IsUnit (n : ZMod (F.order d)) then hu.unit else 1

private theorem decodeSimKey_val (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) :
    decodeSimKey F d (k : ZMod (F.order d)).val = k := by
  have hu : IsUnit (((k : ZMod (F.order d)).val : ℕ) : ZMod (F.order d)) := by
    rw [ZMod.natCast_zmod_val]; exact k.isUnit
  simp only [decodeSimKey, hu, ↓reduceDIte]
  exact Units.val_injective (by simp)

private def VCoreInv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc)
    (c : VOPRFSimCore F) : Prop :=
  c.desc = d ∧
  ((0 : Fin 2) ∉ C → ∃ k : (ZMod (F.order d))ˣ, c.simKey = (k : ZMod (F.order d)).val) ∧
  (∀ x sc, c.h1Trapdoor.lookup x = some sc → ∃ t : (ZMod (F.order d))ˣ, sc = .ofUnit t) ∧
  (∀ tr ch, c.hChalCache.lookup tr = some ch → ch < F.order d) ∧
  (∀ sc msg, c.simBlinded = some (sc, msg) → ∃ r : (ZMod (F.order d))ˣ, sc = .ofUnit r)

private def VFStateInv (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2))
    (d : F.Desc) (f : VOPRFState F.Desc (List Bool)) : Prop :=
  f.secParam = κ ∧ f.param = d ∧
  f.serverCorrupt = decide ((0 : Fin 2) ∈ C) ∧ f.clientCorrupt = decide ((1 : Fin 2) ∈ C)

private def VIdealInv (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2))
    (d : F.Desc) (st : VOPRFSimState F × VOPRFState F.Desc (List Bool)) : Prop :=
  st.1.secParam = κ ∧ VFStateInv F κ C d st.2 ∧ ∀ c, st.1.core = some c → VCoreInv F C d c

private noncomputable def toVIdealFnCore (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (c : VOPRFSimCore F) (f : VOPRFState F.Desc (List Bool)) :
    VOPRFIdealFnState F d where
  simKey := k
  committedKey := f.committedKey
  allowed := f.allowed
  used := f.used
  pending := f.pending
  ready := f.ready.map (·.value)
  table := RandomOracle.ofList f.table
  h1 x := (RandomOracle.ofList c.h1Trapdoor x).map (decodeUnit F d)
  h2 := RandomOracle.ofList c.h2Cache
  hChal tr := (RandomOracle.ofList c.hChalCache tr).map (Nat.cast : ℕ → ZMod (F.order d))
  roOther := RandomOracle.ofList c.roOther
  simBlinded := c.simBlinded.map fun p => { blind := decodeUnit F d p.1, blindedMsg := p.2 }
  simResp := c.simResp
  serverUsed := c.serverUsed

private noncomputable def toVIdealFnC (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k₀ : (ZMod (F.order d))ˣ) (c : VOPRFSimCore F)
    (f : VOPRFState F.Desc (List Bool)) : VOPRFIdealFnState F d :=
  toVIdealFnCore F d (if (0 : Fin 2) ∈ C then k₀ else decodeSimKey F d c.simKey) c f

private noncomputable def vIdealFnKernel (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k₀ : (ZMod (F.order d))ˣ)
    (st : VOPRFSimState F × VOPRFState F.Desc (List Bool)) : PMF (VOPRFIdealFnState F d) :=
  if (0 : Fin 2) ∈ C then
    PMF.pure (toVIdealFnCore F d k₀ (st.1.core.getD { desc := d }) st.2)
  else
    match st.1.core with
    | some c => PMF.pure (toVIdealFnCore F d (decodeSimKey F d c.simKey) c st.2)
    | none => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun k =>
        toVIdealFnCore F d k { desc := d, simKey := (k : ZMod (F.order d)).val } st.2

open Classical in
private theorem evalVTable_map_ofList {Param : Type} (outBits : ℕ → ℕ)
    (κ : ℕ) (key : Option (List Bool) × List Bool) (f : VOPRFState Param (List Bool))
    (hsec : f.secParam = κ) :
    (VOPRF.evalTable outBits key f).eval.map (fun r => (r.1, RandomOracle.ofList r.2.table)) =
      stepTableFn outBits κ key (RandomOracle.ofList f.table) := by
  uc_norm [VOPRF.evalTable, evalRandomOracleOn, eval_evalRandomOracle, hsec, stepTableFn,
    ← RandomOracle.memoize_map_ofList _ key f.table]
  have hbeq : (instBEqOfDecidableEq : BEq (List Bool)) = List.instBEq := by
    change ({ beq := fun a b => decide (a = b) } : BEq (List Bool)) = { beq := List.beq }
    congr 1; funext a b
    induction a generalizing b with
    | nil => cases b <;> rfl
    | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys =>
        cases x <;> cases y <;> simp [List.beq, ih]
  rw [hbeq, ← PMF.bind_pure_comp]; rfl

open Classical in
private theorem evalVTable_map_step {Param β : Type} (outBits : ℕ → ℕ)
    (κ : ℕ) (key : Option (List Bool) × List Bool) (f₁ : VOPRFState Param (List Bool))
    (hsec : f₁.secParam = κ) (g : ℕ × VOPRFState Param (List Bool) → β)
    (h : ℕ × (Option (List Bool) × List Bool → Option ℕ) → β)
    (heq : ∀ y tab, g (y, { f₁ with table := tab }) = h (y, RandomOracle.ofList tab)) :
    (VOPRF.evalTable outBits key f₁).eval.bind (fun r => PMF.pure (g r)) =
      (stepTableFn outBits κ key (RandomOracle.ofList f₁.table)).map h := by
  rw [← evalVTable_map_ofList outBits κ key f₁ hsec, ← PMF.bind_pure_comp, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨y, f₂⟩ hm => ?_
  rcases VOPRF.evalTable_mem_support outBits key f₁ hm with ⟨tab, rfl⟩
  exact congrArg PMF.pure (heq y tab)

private theorem fvoprfOnInput_vfstate_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (i : Fin 2) (x : VOPRFInput) (f : VOPRFState F.Desc (List Bool))
    (hf : VFStateInv F κ C d f) {out : Option (VOPRFOutput F.Desc (List Bool))}
    {f' : VOPRFState F.Desc (List Bool)}
    (h : (out, f') ∈ (fvoprfOnInput outBits i x f).eval.support) : VFStateInv F κ C d f' :=
  fvoprfOnInput_inv outBits (VFStateInv F κ C d)
    (fun _ hs => hs) (fun _ hs _ => hs) (fun _ _ hs => hs)
    (fun _ _ _ _ hs _ hm => by
      rcases VOPRF.evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩; exact hs)
    i x f hf h

private theorem fvoprfOnBackdoor_vfstate_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (q : VOPRFBackQ (List Bool)) (f : VOPRFState F.Desc (List Bool))
    (hf : VFStateInv F κ C d f) {out : VOPRFBackR F.Desc (List Bool)}
    {f' : VOPRFState F.Desc (List Bool)}
    (h : (out, f') ∈ (fvoprfOnBackdoor outBits q f).eval.support) : VFStateInv F κ C d f' :=
  fvoprfOnBackdoor_inv outBits (VFStateInv F κ C d)
    (fun _ _ hs _ => hs)
    (fun _ _ _ _ _ hs _ _ hm => by
      rcases VOPRF.evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩; exact hs)
    (fun _ _ _ _ _ hs _ _ _ hm => by
      rcases VOPRF.evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩; exact hs)
    (fun _ _ _ _ _ hs _ hm => by
      rcases VOPRF.evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩; exact hs)
    q f hf h

private theorem runWith_voprfSimWithCore {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (fallback : α)
    (k : VOPRFStatus F.Desc (List Bool) → VOPRFSimCore F → VSimProg F (α × VOPRFSimCore F))
    (sim : VOPRFSimState F) (f : VOPRFState F.Desc (List Bool)) :
    ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
        (voprfSimWithCore F C fallback k sim) f =
      ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
        (do
          let c₀ ← voprfSimInitCore F C f.toStatus sim
          let c₁ ← voprfSimSyncBlinded F C f.toStatus c₀
          let (r, c₂) ← k f.toStatus c₁
          return (r, { sim with core := some c₂ })) f := by
  rw [voprfSimWithCore_eq, ProbOracleComp.runWith_bind]
  dsimp only [fvoprfNetHandler]
  erw [runWith_voprfSimQueryStatus_fvoprf F gen outBits κ C f]
  rw [PMF.pure_bind]

private theorem voprfSimInitCore_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (sim : VOPRFSimState F) (f : VOPRFState F.Desc (List Bool)) (hfd : f.param = d)
    (hcore : ∀ c, sim.core = some c → VCoreInv F C d c)
    {c₀ : VOPRFSimCore F} {f₀ : VOPRFState F.Desc (List Bool)}
    (h : (c₀, f₀) ∈ (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimInitCore F C f.toStatus sim) f).support) :
    VCoreInv F C d c₀ ∧ f₀ = f := by
  unfold voprfSimInitCore at h
  cases hc : sim.core with
  | some c =>
    supp_cases h [hc, runWith_norm]
    exact ⟨hcore c₀ hc, rfl⟩
  | none =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · supp_cases h [hc, h0, runWith_norm]
      exact ⟨⟨hfd, fun hn => absurd h0 hn, (fun _ _ hl => by cases hl),
        (fun _ _ hl => by cases hl), (fun _ _ he => by cases he)⟩, rfl⟩
    · supp_cases h [hc, h0, runWith_norm] with ⟨k, rfl, rfl⟩
      subst hfd
      exact ⟨⟨rfl, fun _ => ⟨k, rfl⟩, (fun _ _ hl => by cases hl),
        (fun _ _ hl => by cases hl), (fun _ _ he => by cases he)⟩, rfl⟩

private theorem runWith_voprfSimInitCore (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k₀ : (ZMod (F.order d))ˣ) (sim : VOPRFSimState F) (f : VOPRFState F.Desc (List Bool))
    (hfd : f.param = d) :
    (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
        (voprfSimInitCore F C f.toStatus sim) f).map (fun r => toVIdealFnC F C d k₀ r.1 r.2) =
      vIdealFnKernel F C d k₀ (sim, f) := by
  subst hfd
  unfold voprfSimInitCore vIdealFnKernel toVIdealFnC
  cases hc : sim.core with
  | some c =>
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp [h0]
  | none =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp [h0, VOPRFState.toStatus]
    · simp only [h0, ↓reduceIte, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
        ProbComp.eval_uniform, pmf_norm]
      rw [← PMF.bind_pure_comp]
      congr 1
      funext k
      exact congrArg PMF.pure (congrArg (fun k' => toVIdealFnCore F f.param k'
        { desc := f.param, simKey := k.val.val } f)
        (decodeSimKey_val F f.param k))

private theorem voprfSimSyncBlinded_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (c : VOPRFSimCore F) (f : VOPRFState F.Desc (List Bool)) (hc : VCoreInv F C d c)
    {c₁ : VOPRFSimCore F} {f₁ : VOPRFState F.Desc (List Bool)}
    (h : (c₁, f₁) ∈ (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimSyncBlinded F C f.toStatus c) f).support) :
    VCoreInv F C d c₁ ∧ c₁.simKey = c.simKey ∧ f₁ = f := by
  unfold voprfSimSyncBlinded at h
  by_cases h1 : (1 : Fin 2) ∈ C
  · supp_cases h [h1, runWith_norm]; exact ⟨hc, rfl, rfl⟩
  · simp only [h1, ↓reduceIte] at h
    split_ifs at h
    · cases hb : c.simBlinded with
      | some _ => supp_cases h [hb, runWith_norm]; exact ⟨hc, rfl, rfl⟩
      | none =>
        supp_cases h [hb, runWith_norm] with ⟨⟨r, w⟩, -, rfl, rfl⟩
        rcases hc with ⟨hcd, hsk, hh1, hch, -⟩
        refine ⟨⟨hcd, hsk, hh1, hch, fun sc msg heq => ?_⟩, rfl, rfl⟩
        cases heq; subst hcd; exact ⟨r, rfl⟩
    · supp_cases h [runWith_norm]
      exact ⟨⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, fun _ _ heq => by cases heq⟩, rfl, rfl⟩

private theorem runWith_voprfSimSyncBlinded (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (c : VOPRFSimCore F) (f : VOPRFState F.Desc (List Bool))
    (hcd : c.desc = d) :
    (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimSyncBlinded F C f.toStatus c) f).map (fun r => toVIdealFnCore F d k r.1 r.2) =
      voprfIdealFnSync F C d (toVIdealFnCore F d k c f) := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · uc_norm [voprfSimSyncBlinded, voprfIdealFnSync, h1, ↓reduceIte, runWith_norm]
  · by_cases hp : f.pending.isSome = true
    · cases hb : c.simBlinded with
      | some _ =>
        uc_norm [voprfSimSyncBlinded, voprfIdealFnSync, h1, VOPRFState.toStatus, toVIdealFnCore,
          hp, hb, ↓reduceIte, runWith_norm, Option.map_some]
      | none =>
        subst hcd
        uc_norm [voprfSimSyncBlinded, voprfIdealFnSync, h1, VOPRFState.toStatus, toVIdealFnCore,
          hp, hb, ↓reduceIte, runWith_norm, sampleUnitElem, ProbComp.eval_uniform, Option.map_none,
          Option.map_some, decodeUnit_ofUnit]
    · uc_norm [voprfSimSyncBlinded, voprfIdealFnSync, h1, VOPRFState.toStatus, toVIdealFnCore,
        hp, Bool.false_eq_true, ↓reduceIte, runWith_norm, Option.map_none]

private theorem voprfSimEnsureH1_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x : List Bool) (c : VOPRFSimCore F) (f : VOPRFState F.Desc (List Bool)) (hc : VCoreInv F C d c)
    {sc : UnitScalar} {c₁ : VOPRFSimCore F} {f₁ : VOPRFState F.Desc (List Bool)}
    (h : ((sc, c₁), f₁) ∈ (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimEnsureH1 F x c) f).support) :
    (∃ t : (ZMod (F.order d))ˣ, sc = .ofUnit t) ∧ VCoreInv F C d c₁ ∧ c₁.simKey = c.simKey ∧
      f₁ = f := by
  rcases hc with ⟨hcd, hsk, hh1, hch, hsb⟩
  unfold voprfSimEnsureH1 at h
  cases hl : c.h1Trapdoor.lookup x with
  | some sc₀ =>
    supp_cases h [hl, runWith_norm]
    exact ⟨hh1 x sc hl, ⟨hcd, hsk, hh1, hch, hsb⟩, rfl, rfl⟩
  | none =>
    supp_cases h [hl, runWith_norm] with ⟨⟨t, _⟩, -, ⟨rfl, rfl⟩, rfl⟩
    subst hcd
    refine ⟨⟨t, rfl⟩, ⟨rfl, hsk, fun x' sc' hlu => ?_, hch, hsb⟩, rfl, rfl⟩
    rw [List.lookup_cons] at hlu
    by_cases hx : (x' == x) = true
    · rw [hx] at hlu; cases hlu; exact ⟨t, rfl⟩
    · simp only [Bool.not_eq_true] at hx; rw [hx] at hlu; exact hh1 x' sc' hlu

open Classical in
private theorem runWith_voprfSimEnsureH1 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (x : List Bool) (c : VOPRFSimCore F)
    (f : VOPRFState F.Desc (List Bool)) (hcd : c.desc = d) :
    (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C) (voprfSimEnsureH1 F x c) f).map
        (fun r => (decodeUnit F d r.1.1, toVIdealFnCore F d k r.1.2 r.2)) =
      (stepH1Fn F d x (toVIdealFnCore F d k c f).h1).map fun (t, h1') =>
        (t, { toVIdealFnCore F d k c f with h1 := h1' }) := by
  subst hcd
  unfold voprfSimEnsureH1 stepH1Fn
  cases hlk : c.h1Trapdoor.lookup x with
  | some sc =>
    simp only [RandomOracle.answer, toVIdealFnCore, RandomOracle.ofList, hlk, Option.map_some,
      ProbOracleComp.runWith_pure, PMF.pure_map]
  | none =>
    rw [RandomOracle.answer_of_none _ _ x (by simp [toVIdealFnCore, RandomOracle.ofList, hlk])]
    simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, sampleUnitElem,
      ProbComp.eval_uniform, pmf_norm]
    congr 1; funext t
    simp only [decodeUnit_ofUnit, toVIdealFnCore, RandomOracle.ofList_cons]
    congr 1; refine Prod.ext rfl ?_
    simp only [VOPRFIdealFnState.mk.injEq, true_and, and_true]
    funext x'
    by_cases hx : x' = x
    · subst hx; simp [Function.update, decodeUnit_ofUnit]
    · simp [Function.update_of_ne hx]

private theorem voprfSimEnsureHChal_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (tr : DLEQTranscript) (c : VOPRFSimCore F) (f : VOPRFState F.Desc (List Bool))
    (hc : VCoreInv F C d c)
    {ch : ℕ} {c₁ : VOPRFSimCore F} {f₁ : VOPRFState F.Desc (List Bool)}
    (h : ((ch, c₁), f₁) ∈ (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimEnsureHChal F tr c) f).support) :
    ch < F.order d ∧ VCoreInv F C d c₁ ∧ c₁.simKey = c.simKey ∧ f₁ = f := by
  rcases hc with ⟨hcd, hsk, hh1, hch, hsb⟩
  unfold voprfSimEnsureHChal at h
  cases hl : c.hChalCache.lookup tr with
  | some ch₀ =>
    supp_cases h [hl, runWith_norm]
    exact ⟨hch tr ch hl, ⟨hcd, hsk, hh1, hch, hsb⟩, rfl, rfl⟩
  | none =>
    supp_cases h [hl, runWith_norm] with ⟨cz, ⟨rfl, rfl⟩, rfl⟩
    subst hcd
    refine ⟨cz.val_lt, ⟨rfl, hsk, hh1, fun tr' ch' hlu => ?_, hsb⟩, rfl, rfl⟩
    rw [List.lookup_cons] at hlu
    by_cases ht : (tr' == tr) = true
    · rw [ht] at hlu; cases hlu; exact cz.val_lt
    · simp only [Bool.not_eq_true] at ht; rw [ht] at hlu; exact hch tr' ch' hlu

open Classical in
private theorem runWith_voprfSimEnsureHChal (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (tr : DLEQTranscript) (c : VOPRFSimCore F)
    (f : VOPRFState F.Desc (List Bool)) (hcd : c.desc = d) :
    (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C) (voprfSimEnsureHChal F tr c) f).map
        (fun r => ((r.1.1 : ZMod (F.order d)), toVIdealFnCore F d k r.1.2 r.2)) =
      (stepVHChalFn F d tr (toVIdealFnCore F d k c f).hChal).map fun (cz, hChal') =>
        (cz, { toVIdealFnCore F d k c f with hChal := hChal' }) := by
  subst hcd
  unfold voprfSimEnsureHChal stepVHChalFn
  cases hlk : c.hChalCache.lookup tr with
  | some ch =>
    simp only [RandomOracle.answer, toVIdealFnCore, RandomOracle.ofList, hlk, Option.map_some,
      ProbOracleComp.runWith_pure, PMF.pure_map]
  | none =>
    rw [RandomOracle.answer_of_none _ _ tr (by simp [toVIdealFnCore, RandomOracle.ofList, hlk])]
    simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
      ProbComp.eval_uniform, pmf_norm]
    congr 1; funext cz
    simp only [ZMod.natCast_zmod_val, toVIdealFnCore, RandomOracle.ofList_cons]
    congr 1; refine Prod.ext rfl ?_
    simp only [VOPRFIdealFnState.mk.injEq, true_and, and_true]
    funext tr'
    by_cases ht : tr' = tr
    · subst ht; simp [Function.update]
    · simp [Function.update_of_ne ht]

open Classical in
private theorem bind_ensureH1_eq_stepH1Fn (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (x : List Bool) (c : VOPRFSimCore F)
    (f : VOPRFState F.Desc (List Bool)) (hc : VCoreInv F C d c) {β : Type}
    (lhs : (UnitScalar × VOPRFSimCore F) × VOPRFState F.Desc (List Bool) → PMF β)
    (rhs : (ZMod (F.order d))ˣ × (List Bool → Option (ZMod (F.order d))ˣ) → PMF β)
    (hcont : ∀ t tr h1',
      (fun x => (RandomOracle.ofList tr x).map (decodeUnit F d)) = h1' →
      lhs ((.ofUnit t, { c with h1Trapdoor := tr }), f) = rhs (t, h1')) :
    (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
        (voprfSimEnsureH1 F x c) f).bind lhs =
      (stepH1Fn F d x (toVIdealFnCore F d k c f).h1).bind rhs := by
  have hstep := runWith_voprfSimEnsureH1 F gen outBits κ C d k x c f hc.1
  have hbind : ((ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimEnsureH1 F x c) f).map
      fun r => (decodeUnit F d r.1.1, toVIdealFnCore F d k r.1.2 r.2)).bind
      (fun p => rhs (p.1, p.2.h1)) =
      (stepH1Fn F d x (toVIdealFnCore F d k c f).h1).bind rhs := by
    rw [hstep, PMF.bind_map]
    rfl
  rw [← hbind, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨sc, c₁⟩, f₁⟩ hmem => ?_
  obtain ⟨⟨t, rfl⟩, -, -, rfl⟩ := voprfSimEnsureH1_keep F gen outBits κ C d x c f hc hmem
  have htr : ∃ tr, c₁ = { c with h1Trapdoor := tr } := by
    unfold voprfSimEnsureH1 at hmem
    cases hl : c.h1Trapdoor.lookup x with
    | some _ =>
      supp_cases hmem [hl, runWith_norm]
      exact ⟨c₁.h1Trapdoor, rfl⟩
    | none =>
      supp_cases hmem [hl, runWith_norm] with ⟨⟨_, _⟩, -, -, rfl⟩
      exact ⟨_, rfl⟩
  obtain ⟨tr, rfl⟩ := htr
  simpa only [Function.comp_apply, decodeUnit_ofUnit, toVIdealFnCore] using hcont t tr _ rfl

open Classical in
private theorem bind_ensureHChal_eq_stepVHChalFn (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (tr : DLEQTranscript) (c : VOPRFSimCore F)
    (f : VOPRFState F.Desc (List Bool)) (hc : VCoreInv F C d c) {β : Type}
    (lhs : (ℕ × VOPRFSimCore F) × VOPRFState F.Desc (List Bool) → PMF β)
    (rhs : ZMod (F.order d) × (DLEQTranscript → Option (ZMod (F.order d))) → PMF β)
    (hcont : ∀ ch hcList hChal', ch < F.order d →
      (fun tr => (RandomOracle.ofList hcList tr).map (Nat.cast : ℕ → ZMod (F.order d))) = hChal' →
      lhs ((ch, { c with hChalCache := hcList }), f) = rhs ((ch : ZMod (F.order d)), hChal')) :
    (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
        (voprfSimEnsureHChal F tr c) f).bind lhs =
      (stepVHChalFn F d tr (toVIdealFnCore F d k c f).hChal).bind rhs := by
  have hstep := runWith_voprfSimEnsureHChal F gen outBits κ C d k tr c f hc.1
  have hbind : ((ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimEnsureHChal F tr c) f).map
      fun r => ((r.1.1 : ZMod (F.order d)), toVIdealFnCore F d k r.1.2 r.2)).bind
      (fun p => rhs (p.1, p.2.hChal)) =
      (stepVHChalFn F d tr (toVIdealFnCore F d k c f).hChal).bind rhs := by
    rw [hstep, PMF.bind_map]
    rfl
  rw [← hbind, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨ch, c₁⟩, f₁⟩ hmem => ?_
  obtain ⟨hlt, -, -, rfl⟩ := voprfSimEnsureHChal_keep F gen outBits κ C d tr c f hc hmem
  have hhc : ∃ hcList, c₁ = { c with hChalCache := hcList } := by
    unfold voprfSimEnsureHChal at hmem
    cases hl : c.hChalCache.lookup tr with
    | some _ =>
      supp_cases hmem [hl, runWith_norm]
      exact ⟨c₁.hChalCache, rfl⟩
    | none =>
      supp_cases hmem [hl, runWith_norm] with ⟨_, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨_, rfl⟩
  obtain ⟨hcList, rfl⟩ := hhc
  simpa only [Function.comp_apply, toVIdealFnCore] using hcont ch hcList _ hlt rfl

open Classical in
private theorem runWith_voprfSimOtherRO {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (q : VOPRFROQuery F) (samp : ProbComp α) (wrap : α → VOPRFROValue)
    (hsamp : samp.eval.map wrap = (voprfROSample F outBits κ q).eval)
    (c : VOPRFSimCore F) (f : VOPRFState F.Desc (List Bool)) :
    (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (match c.roOther.lookup q with
        | some v => pure (v, c)
        | none => do
          let a ← ProbOracleComp.sample samp
          return (wrap a, { c with roOther := (q, wrap a) :: c.roOther })) f).map
        (fun r => (r.1.1, toVIdealFnCore F d k r.1.2 r.2)) =
      (stepVROOtherFn F outBits κ q (toVIdealFnCore F d k c f).roOther).map fun (v, ro') =>
        (v, { toVIdealFnCore F d k c f with roOther := ro' }) := by
  dsimp only [stepVROOtherFn, toVIdealFnCore, RandomOracle.ofList]
  cases hlk : c.roOther.lookup q with
  | some v =>
    rw [@RandomOracle.answer_of_some (VOPRFROQuery F) _ _ _ _ q v hlk,
      ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_map]
  | none =>
    rw [@RandomOracle.answer_of_none (VOPRFROQuery F) _ _ _ _ q hlk, ← hsamp]
    simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, pmf_norm]
    congr 1; funext a
    simp only [RandomOracle.ofList_cons, Function.comp_apply]

open Classical in
private theorem runWith_voprfSimSampleH2 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (x u : List Bool) (c : VOPRFSimCore F)
    (f : VOPRFState F.Desc (List Bool)) :
    (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
        (voprfSimSampleH2 F outBits κ x u c) f).map
        (fun r => (r.1.1, toVIdealFnCore F d k r.1.2 r.2)) =
      voprfIdealFnSampleH2 F outBits κ d x u (toVIdealFnCore F d k c f) := by
  unfold voprfSimSampleH2 voprfIdealFnSampleH2
  simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, pmf_norm]
  congr 1; funext y
  simp [toVIdealFnCore, RandomOracle.ofList_cons]

open Classical in
private theorem runWith_voprfSimHandleRO_c0 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (x u : List Bool) (c : VOPRFSimCore F)
    (f : VOPRFState F.Desc (List Bool)) (hsec : f.secParam = κ) (hc : VCoreInv F C d c)
    (hsc : f.serverCorrupt = decide ((0 : Fin 2) ∈ C))
    (hlk : c.h2Cache.lookup (x, u) = none) (h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) :
    (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimHandleRO F outBits κ C f.toStatus (.hashOut x u) c) f).map
        (fun r => (r.1.1, toVIdealFnCore F d k r.1.2 r.2)) =
      voprfIdealFnROStep F outBits κ C d (.hashOut x u) (toVIdealFnCore F d k c f) := by
  have hcd := hc.1; subst hcd
  have hh2 : (toVIdealFnCore F c.desc k c f).h2 (x, u) = none := by
    simp [toVIdealFnCore, RandomOracle.ofList, hlk]
  simp only [voprfIdealFnROStep, hh2, h01, not_false_eq_true, and_self, ↓reduceIte]
  by_cases he : F.isElem (c.desc, u) = true
  · rw [voprfSimHandleRO_hashOut_corruptServer F outBits κ h01 f.toStatus hlk he]
    simp only [he, ↓reduceIte, ProbOracleComp.runWith_bind, PMF.map_bind]
    have hsc' : f.serverCorrupt = true := by rw [hsc]; exact decide_eq_true h01.1
    refine bind_ensureH1_eq_stepH1Fn F gen outBits κ C c.desc k x c f hc _ _
      fun t tr h1' hh1 => ?_
    uc_norm [runWith_norm, fvoprfNetHandler_inr, fvoprfOnBackdoor, hsc', ↓reduceIte]
    refine evalVTable_map_step outBits κ _ f hsec _ _ fun _ _ => ?_
    simp only [toVIdealFnCore, RandomOracle.ofList_cons, hh1]
  · have hnf : F.isElem (c.desc, u) = false := Bool.eq_false_iff.mpr he
    rw [voprfSimHandleRO_hashOut_corruptServer_notElem F outBits κ h01 f.toStatus hlk hnf]
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    exact runWith_voprfSimSampleH2 F gen outBits κ C c.desc k x u c f

open Classical in
private theorem runWith_voprfSimHandleRO_c1 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (x u : List Bool) (c : VOPRFSimCore F)
    (f : VOPRFState F.Desc (List Bool)) (hsec : f.secParam = κ) (hc : VCoreInv F C d c)
    (hkey : c.simKey = (k : ZMod (F.order d)).val)
    (hsc : f.serverCorrupt = decide ((0 : Fin 2) ∈ C))
    (hcc : f.clientCorrupt = decide ((1 : Fin 2) ∈ C))
    (hlk : c.h2Cache.lookup (x, u) = none) (h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C) :
    (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimHandleRO F outBits κ C f.toStatus (.hashOut x u) c) f).map
        (fun r => (r.1.1, toVIdealFnCore F d k r.1.2 r.2)) =
      voprfIdealFnROStep F outBits κ C d (.hashOut x u) (toVIdealFnCore F d k c f) := by
  have hcd := hc.1; subst hcd
  have hh2 : (toVIdealFnCore F c.desc k c f).h2 (x, u) = none := by
    simp [toVIdealFnCore, RandomOracle.ofList, hlk]
  rw [voprfSimHandleRO_hashOut_corruptClient F outBits κ h10 f.toStatus hlk]
  simp only [voprfIdealFnROStep, hh2, h10, false_and, not_false_eq_true, and_self, ↓reduceIte,
    hkey, ZMod.natCast_zmod_val, ProbOracleComp.runWith_bind, PMF.map_bind]
  have hsc' : f.serverCorrupt = false := by rw [hsc]; exact decide_eq_false h10.1
  have hcc' : f.clientCorrupt = true := by rw [hcc]; exact decide_eq_true h10.2
  have hsk : (toVIdealFnCore F c.desc k c f).simKey = k := rfl
  rw [hsk]
  refine bind_ensureH1_eq_stepH1Fn F gen outBits κ C c.desc k x c f hc _ _
    fun t tr h1' hh1 => ?_
  by_cases hu : (u == blindWord F c.desc (.ofUnit t)
      (F.encode c.desc ((k : ZMod (F.order c.desc)) • F.generator c.desc))) = true
  · simp only [hu, ↓reduceIte]
    by_cases hlt : f.used < f.allowed
    · have hlt' : (toVIdealFnCore F c.desc k c f).used <
          (toVIdealFnCore F c.desc k c f).allowed := hlt
      simp only [hlt', ↓reduceIte]
      uc_norm [runWith_norm, fvoprfNetHandler_inl_of_mem F gen outBits κ C h10.2, fvoprfOnInput,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff, hcc', hsc', Bool.not_false, true_and, hlt,
        ↓reduceIte]
      refine evalVTable_map_step outBits κ (none, x)
        { f with serverCorrupt := false, clientCorrupt := true, used := f.used + 1 } hsec _ _
        fun _ _ => ?_
      simp only [toVIdealFnCore, RandomOracle.ofList_cons, hh1]
    · have hlt' : ¬ (toVIdealFnCore F c.desc k c f).used <
          (toVIdealFnCore F c.desc k c f).allowed := hlt
      simp only [hlt', ↓reduceIte]
      uc_norm [runWith_norm, fvoprfNetHandler_inl_of_mem F gen outBits κ C h10.2, fvoprfOnInput,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff, hcc', hsc', Bool.not_false, true_and, hlt,
        ↓reduceIte, voprfSimSampleH2, voprfIdealFnSampleH2, toVIdealFnCore,
        RandomOracle.ofList_cons, hh1]
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    have hst : { toVIdealFnCore F c.desc k c f with simKey := k, h1 := h1' } =
        toVIdealFnCore F c.desc k { c with h1Trapdoor := tr } f := by
      simp only [toVIdealFnCore, hh1]
    rw [hst]
    exact runWith_voprfSimSampleH2 F gen outBits κ C c.desc k x u { c with h1Trapdoor := tr } f

open Classical in
private theorem runWith_voprfSimHandleRO (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (roQ : VOPRFROQuery F) (c : VOPRFSimCore F)
    (f : VOPRFState F.Desc (List Bool)) (hsec : f.secParam = κ) (hc : VCoreInv F C d c)
    (hkey : (0 : Fin 2) ∉ C → c.simKey = (k : ZMod (F.order d)).val)
    (hsc : f.serverCorrupt = decide ((0 : Fin 2) ∈ C))
    (hcc : f.clientCorrupt = decide ((1 : Fin 2) ∈ C)) :
    (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimHandleRO F outBits κ C f.toStatus roQ c) f).map
        (fun r => (r.1.1, toVIdealFnCore F d k r.1.2 r.2)) =
      voprfIdealFnROStep F outBits κ C d roQ (toVIdealFnCore F d k c f) := by
  have hcd := hc.1; subst hcd
  cases roQ with
  | hashGroup d' x =>
    rw [voprfSimHandleRO_hashGroup]
    dsimp only [voprfIdealFnROStep]
    by_cases hdd : F.encDesc d' == F.encDesc c.desc
    · simp only [hdd, ↓reduceIte, ProbOracleComp.runWith_bind, PMF.map_bind]
      rw [← PMF.bind_pure_comp]
      exact bind_ensureH1_eq_stepH1Fn F gen outBits κ C c.desc k x c f hc _ _
        fun _ _ _ hh1 => by
          simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Function.comp_apply,
            blindWord_ofUnit_encode, toVIdealFnCore, hh1]
    · simp only [hdd, Bool.false_eq_true, ↓reduceIte]
      exact runWith_voprfSimOtherRO F gen outBits κ C c.desc k (.hashGroup d' x)
        (sampleUnitElem F d') (fun p => .groupElem p.2) (by simp [voprfROSample]) c f
  | hashOut x u =>
    cases hlk : c.h2Cache.lookup (x, u) with
    | some y =>
      rw [voprfSimHandleRO_hashOut_of_some F outBits κ C f.toStatus hlk]
      simp only [voprfIdealFnROStep, toVIdealFnCore, RandomOracle.ofList, hlk,
        ProbOracleComp.runWith_pure, PMF.pure_map]
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · exact runWith_voprfSimHandleRO_c0 F gen outBits κ C c.desc k x u c f hsec hc hsc hlk h01
      · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · exact runWith_voprfSimHandleRO_c1 F gen outBits κ C c.desc k x u c f hsec hc
            (hkey h10.1) hsc hcc hlk h10
        · rw [voprfSimHandleRO_hashOut_fresh F outBits κ h01 h10 f.toStatus hlk]
          simp only [voprfIdealFnROStep, toVIdealFnCore, RandomOracle.ofList, hlk, h01, h10,
            ↓reduceIte]
          exact runWith_voprfSimSampleH2 F gen outBits κ C c.desc k x u c f
  | hashChal d' tr =>
    rw [voprfSimHandleRO_hashChal]
    dsimp only [voprfIdealFnROStep]
    by_cases hdd : F.encDesc d' == F.encDesc c.desc
    · simp only [hdd, ↓reduceIte, ProbOracleComp.runWith_bind, PMF.map_bind]
      rw [← PMF.bind_pure_comp]
      exact bind_ensureHChal_eq_stepVHChalFn F gen outBits κ C c.desc k tr c f hc _ _
        fun _ _ _ hlt hhc => by
          simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Function.comp_apply,
            ZMod.val_natCast_of_lt hlt, toVIdealFnCore, hhc]
    · simp only [hdd, Bool.false_eq_true, ↓reduceIte]
      exact runWith_voprfSimOtherRO F gen outBits κ C c.desc k (.hashChal d' tr)
        (ProbComp.uniform (ZMod (F.order d'))) (fun ch => .chal ch.val)
        (by simp [voprfROSample]) c f

open Classical in
private theorem runWith_voprfSimHandleNet_deliverServer (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (a : List Bool) (c : VOPRFSimCore F)
    (f : VOPRFState F.Desc (List Bool)) (hc : VCoreInv F C d c)
    (hkey : (0 : Fin 2) ∉ C → c.simKey = (k : ZMod (F.order d)).val) :
    (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimHandleNet F C f.toStatus (.deliverToServer a) c) f).map
        (fun r => (r.1.1, toVIdealFnCore F d k r.1.2 r.2)) =
      voprfIdealFnNetStep F outBits κ C d (.deliverToServer a) (toVIdealFnCore F d k c f) := by
  have hcd := hc.1
  subst hcd
  cases hpk : f.committedKey with
  | none => simp [voprfSimHandleNet, voprfIdealFnNetStep, toVIdealFnCore, VOPRFState.toStatus, hpk]
  | some pk =>
    have hmap : Option.map (·.blindedMsg) (toVIdealFnCore F c.desc k c f).simBlinded =
        Option.map Prod.snd c.simBlinded := by
      dsimp only [toVIdealFnCore]; cases c.simBlinded <;> rfl
    simp only [voprfSimHandleNet, voprfIdealFnNetStep, VOPRFState.toStatus, hpk]
    rw [show (toVIdealFnCore F c.desc k c f).committedKey = some pk from hpk,
      show (toVIdealFnCore F c.desc k c f).serverUsed = c.serverUsed from rfl,
      show (toVIdealFnCore F c.desc k c f).allowed = f.allowed from rfl,
      show (toVIdealFnCore F c.desc k c f).simResp = c.simResp from rfl, hmap]
    by_cases ha : allowVDeliverToServer F C c.desc c.serverUsed f.allowed c.simResp
        (c.simBlinded.map Prod.snd) a = true
    · have h0 : (0 : Fin 2) ∉ C := by
        simp only [allowVDeliverToServer, Bool.and_eq_true, decide_eq_true_eq] at ha
        exact ha.1.1.1.1
      have hkEq := hkey h0
      simp only [ha, ↓reduceIte, hkEq, ZMod.natCast_zmod_val, ProbOracleComp.runWith_sample_bind,
        ProbComp.eval_uniform, PMF.map_bind]
      congr 1; funext r
      rw [ProbOracleComp.runWith_bind, PMF.map_bind, ← PMF.bind_pure_comp]
      refine bind_ensureHChal_eq_stepVHChalFn F gen outBits κ C c.desc k _ c f hc _ _
        fun ch hcList hChal' hlt hhc => ?_
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Function.comp_apply,
        ZMod.val_natCast_of_lt hlt, toVIdealFnCore, hpk, hhc]
    · simp [ha]

open Classical in
private theorem runWith_voprfSimHandleNet_deliverClient (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (resp : VOPRFServerResp) (c : VOPRFSimCore F)
    (f : VOPRFState F.Desc (List Bool)) (hsec : f.secParam = κ) (hc : VCoreInv F C d c)
    (hsc : f.serverCorrupt = decide ((0 : Fin 2) ∈ C)) :
    (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimHandleNet F C f.toStatus (.deliverToClient resp) c) f).map
        (fun r => (r.1.1, toVIdealFnCore F d k r.1.2 r.2)) =
      voprfIdealFnNetStep F outBits κ C d (.deliverToClient resp) (toVIdealFnCore F d k c f) := by
  have hcd := hc.1; subst hcd
  cases hpk : f.committedKey with
  | none => simp [voprfSimHandleNet, voprfIdealFnNetStep, toVIdealFnCore, VOPRFState.toStatus, hpk]
  | some pk =>
    cases hb : c.simBlinded with
    | none =>
      simp [voprfSimHandleNet, voprfIdealFnNetStep, toVIdealFnCore, VOPRFState.toStatus, hpk, hb]
    | some p =>
      rcases p with ⟨sc, aSim⟩
      obtain ⟨r, rfl⟩ := hc.2.2.2.2 sc aSim hb
      by_cases hcond : allowVDeliverToClient F C c.desc c.simResp resp = true
      · have hpk' : (toVIdealFnCore F c.desc k c f).committedKey = some pk := hpk
        have hsb' : (toVIdealFnCore F c.desc k c f).simBlinded = some ⟨r, aSim⟩ := by
          simp [toVIdealFnCore, hb, decodeUnit_ofUnit]
        have hsr' : (toVIdealFnCore F c.desc k c f).simResp = c.simResp := rfl
        simp only [voprfSimHandleNet, voprfIdealFnNetStep, VOPRFState.toStatus,
          hpk, hpk', hb, hsb', hsr', hcond, ↓reduceIte, ProbOracleComp.runWith_bind, PMF.map_bind]
        refine bind_ensureHChal_eq_stepVHChalFn F gen outBits κ C c.desc k _ c f hc _ _
          fun ch hcList hChal' hlt hhc => ?_
        simp only [ZMod.val_natCast_of_lt hlt]
        by_cases hch : (ch == resp.proof.chal) = true
        · simp only [hch, ↓reduceIte]
          by_cases h0 : (0 : Fin 2) ∈ C
          · simp only [h0, ↓reduceIte]
            by_cases hu : (unblindWord F c.desc (.ofUnit r) resp.evalElem == pk) = true
            · simp only [hu, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
                fvoprfNetHandler_inr, fvoprfOnBackdoor, hpk]
              have hsc' : f.serverCorrupt = true := by rw [hsc]; exact decide_eq_true h0
              cases hp : f.pending with
              | none =>
                simp only [hp, ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runWith_pure,
                  PMF.pure_map, toVIdealFnCore, hpk, hhc, Option.map_none]
              | some inp =>
                have hp' : (toVIdealFnCore F c.desc k c f).pending = some inp := hp
                uc_norm [hp, hp', hsc', ↓reduceIte, runWith_norm]
                refine evalVTable_map_step outBits κ (some pk, inp)
                  { f with committedKey := some pk, serverCorrupt := true, pending := none } hsec
                  _ _ fun _ _ => ?_
                simp only [toVIdealFnCore, hhc, Option.map_some, Option.map_none]
            · simp only [hu, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
                PMF.pure_map, toVIdealFnCore, hpk, hb, hhc, Option.map_some, decodeUnit_ofUnit]
          · simp only [h0, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              fvoprfNetHandler_inr, fvoprfOnBackdoor, hpk]
            have hsc' : f.serverCorrupt = false := by rw [hsc]; exact decide_eq_false h0
            cases hp : f.pending with
            | none =>
              simp only [hp, ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runWith_pure,
                PMF.pure_map, toVIdealFnCore, hpk, hhc, Option.map_none]
            | some inp =>
              have hp' : (toVIdealFnCore F c.desc k c f).pending = some inp := hp
              by_cases hltU : f.used < f.allowed
              · have hltU' : (toVIdealFnCore F c.desc k c f).used <
                    (toVIdealFnCore F c.desc k c f).allowed := hltU
                uc_norm [hp, hp', hsc', hltU, hltU', Bool.false_eq_true, ↓reduceIte, runWith_norm]
                refine evalVTable_map_step outBits κ (none, inp)
                  { f with
                      committedKey := some pk
                      serverCorrupt := false
                      pending := none
                      used := f.used + 1 } hsec _ _ fun _ _ => ?_
                simp only [toVIdealFnCore, hhc, Option.map_some, Option.map_none]
              · simp only [hp, hsc', hltU, Bool.false_eq_true, ↓reduceIte,
                  ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure,
                  toVIdealFnCore, hpk, hhc, Option.map_none]
        · simp only [hch, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
            PMF.pure_map, toVIdealFnCore, hpk, hb, hhc, Option.map_some, decodeUnit_ofUnit]
      · simp only [voprfSimHandleNet, voprfIdealFnNetStep, VOPRFState.toStatus, toVIdealFnCore,
          hpk, hb, Option.map_some, decodeUnit_ofUnit]
        rw [ite_eq_right hcond, ite_eq_right hcond]
        simp only [ProbOracleComp.runWith_pure, PMF.pure_map, hpk, hb, Option.map_some,
          decodeUnit_ofUnit]

open Classical in
private theorem runWith_voprfSimHandleNet (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (netQ : VOPRFNetQ) (c : VOPRFSimCore F)
    (f : VOPRFState F.Desc (List Bool)) (hsec : f.secParam = κ) (hc : VCoreInv F C d c)
    (hkey : (0 : Fin 2) ∉ C → c.simKey = (k : ZMod (F.order d)).val)
    (hsc : f.serverCorrupt = decide ((0 : Fin 2) ∈ C)) :
    (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimHandleNet F C f.toStatus netQ c) f).map
        (fun r => (r.1.1, toVIdealFnCore F d k r.1.2 r.2)) =
      voprfIdealFnNetStep F outBits κ C d netQ (toVIdealFnCore F d k c f) := by
  have hcd := hc.1
  cases netQ with
  | readParams =>
    subst hcd
    simp [voprfSimHandleNet, voprfIdealFnNetStep, toVIdealFnCore, VOPRFState.toStatus]
  | readBlinded =>
    simp only [voprfSimHandleNet, voprfIdealFnNetStep, toVIdealFnCore, ProbOracleComp.runWith_pure,
      PMF.pure_map]
    cases c.simBlinded <;> rfl
  | readResponse => simp [voprfSimHandleNet, voprfIdealFnNetStep, toVIdealFnCore]
  | publishPK =>
    subst hcd
    dsimp only [voprfSimHandleNet, voprfIdealFnNetStep, toVIdealFnCore]
    split_ifs with h1 h2 h2
    · simp only [hkey h1.1, ZMod.natCast_zmod_val, h2.2, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, fvoprfNetHandler_inr, fvoprfOnBackdoor, ProbComp.eval_pure,
        PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure, ↓reduceIte]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  | registerPK pk =>
    subst hcd
    dsimp only [voprfSimHandleNet, voprfIdealFnNetStep, toVIdealFnCore]
    split_ifs with h1 h2 h2
    · simp only [h2.2.1, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        fvoprfNetHandler_inr, fvoprfOnBackdoor, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
        ProbOracleComp.runWith_pure, ↓reduceIte]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  | deliverToServer a =>
    exact runWith_voprfSimHandleNet_deliverServer F gen outBits κ C d k a c f hc hkey
  | deliverToClient resp =>
    exact runWith_voprfSimHandleNet_deliverClient F gen outBits κ C d k resp c f hsec hc hsc

private theorem voprfSimHandleRO_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : VOPRFROQuery F) (c : VOPRFSimCore F) (f : VOPRFState F.Desc (List Bool))
    (hc : VCoreInv F C d c) (hf : VFStateInv F κ C d f)
    {v : VOPRFROValue} {c' : VOPRFSimCore F} {f' : VOPRFState F.Desc (List Bool)}
    (h : ((v, c'), f') ∈ (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimHandleRO F outBits κ C f.toStatus roQ c) f).support) :
    VCoreInv F C d c' ∧ c'.simKey = c.simKey ∧ VFStateInv F κ C d f' := by
  have hsample : ∀ x u c₀ f₀, VCoreInv F C d c₀ → VFStateInv F κ C d f₀ →
      ∀ {v₀ c₁ f₁}, ((v₀, c₁), f₁) ∈ (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
        (voprfSimSampleH2 F outBits κ x u c₀) f₀).support →
        VCoreInv F C d c₁ ∧ c₁.simKey = c₀.simKey ∧ VFStateInv F κ C d f₁ := by
    intro x u c₀ f₀ hc₀ hf₀ v₀ c₁ f₁ hm
    supp_cases hm [voprfSimSampleH2, runWith_norm] with ⟨_, -, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨hc₀, rfl, hf₀⟩
  cases roQ with
  | hashGroup d' x =>
    rw [voprfSimHandleRO_hashGroup] at h
    split_ifs at h
    · supp_cases h [runWith_norm] with ⟨⟨⟨_, _⟩, _⟩, hm, ⟨rfl, rfl⟩, rfl⟩
      obtain ⟨-, hc₁, hk₁, rfl⟩ := voprfSimEnsureH1_keep F gen outBits κ C d x c f hc hm
      exact ⟨hc₁, hk₁, hf⟩
    · cases hlk : c.roOther.lookup (.hashGroup d' x) <;>
        supp_cases h [hlk, runWith_norm] <;> exact ⟨hc, rfl, hf⟩
  | hashChal d' tr =>
    rw [voprfSimHandleRO_hashChal] at h
    split_ifs at h
    · supp_cases h [runWith_norm] with ⟨⟨⟨_, _⟩, _⟩, hm, ⟨rfl, rfl⟩, rfl⟩
      obtain ⟨-, hc₁, hk₁, rfl⟩ := voprfSimEnsureHChal_keep F gen outBits κ C d tr c f hc hm
      exact ⟨hc₁, hk₁, hf⟩
    · cases hlk : c.roOther.lookup (.hashChal d' tr) <;>
        supp_cases h [hlk, runWith_norm] <;> exact ⟨hc, rfl, hf⟩
  | hashOut x u =>
    cases hlk : c.h2Cache.lookup (x, u) with
    | some y =>
      rw [voprfSimHandleRO_hashOut_of_some F outBits κ C f.toStatus hlk] at h
      supp_cases h [runWith_norm]
      exact ⟨hc, rfl, hf⟩
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · by_cases he : F.isElem (c.desc, u) = true
        · rw [voprfSimHandleRO_hashOut_corruptServer F outBits κ h01 f.toStatus hlk he] at h
          supp_cases h [runWith_norm] with ⟨⟨⟨sc, c₁⟩, f₁⟩, hm1, hm2⟩
          obtain ⟨-, hc₁, hk₁, rfl⟩ := voprfSimEnsureH1_keep F gen outBits κ C d x c f hc hm1
          rcases hm2 with ⟨⟨out, f₂⟩, hb, hm3⟩
          supp_cases hb [fvoprfNetHandler_inr] with ⟨⟨out', f₂'⟩, hb', hEq⟩
          rcases hEq with ⟨rfl, rfl⟩
          have hf₂ := fvoprfOnBackdoor_vfstate_inv F outBits κ C d _ f₁ hf hb'
          cases out' with
          | status _ =>
            obtain ⟨h1, h2, h3⟩ := hsample x u c₁ f₂' hc₁ hf₂ hm3
            exact ⟨h1, h2.trans hk₁, h3⟩
          | evalResult val => cases val with
            | none =>
              obtain ⟨h1, h2, h3⟩ := hsample x u c₁ f₂' hc₁ hf₂ hm3
              exact ⟨h1, h2.trans hk₁, h3⟩
            | some _ =>
              supp_cases hm3 [runWith_norm]
              exact ⟨hc₁, hk₁, hf₂⟩
        · have hnf : F.isElem (c.desc, u) = false := Bool.eq_false_iff.mpr he
          rw [voprfSimHandleRO_hashOut_corruptServer_notElem F outBits κ h01 f.toStatus hlk hnf]
            at h
          exact hsample x u c f hc hf h
      · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · rw [voprfSimHandleRO_hashOut_corruptClient F outBits κ h10 f.toStatus hlk] at h
          supp_cases h [runWith_norm] with ⟨⟨⟨sc, c₁⟩, f₁⟩, hm1, hm2⟩
          obtain ⟨-, hc₁, hk₁, rfl⟩ := voprfSimEnsureH1_keep F gen outBits κ C d x c f hc hm1
          split_ifs at hm2
          · supp_cases hm2 [runWith_norm, fvoprfNetHandler_inl_of_mem F gen outBits κ C h10.2]
              with ⟨⟨out, f₂⟩, hi, hm3⟩
            rcases hi with ⟨⟨out', f₂'⟩, hi', hEq⟩
            cases hEq
            have hf₂ := fvoprfOnInput_vfstate_inv F outBits κ C d 1 (.eval x) f₁ hf hi'
            cases out' with
            | none =>
              obtain ⟨h1, h2, h3⟩ := hsample x u c₁ f₂' hc₁ hf₂ hm3
              exact ⟨h1, h2.trans hk₁, h3⟩
            | some v => cases v with
              | params _ _ =>
                obtain ⟨h1, h2, h3⟩ := hsample x u c₁ f₂' hc₁ hf₂ hm3
                exact ⟨h1, h2.trans hk₁, h3⟩
              | value _ =>
                supp_cases hm3 [runWith_norm]
                exact ⟨hc₁, hk₁, hf₂⟩
          · obtain ⟨h1, h2, h3⟩ := hsample x u c₁ f₁ hc₁ hf hm2
            exact ⟨h1, h2.trans hk₁, h3⟩
        · rw [voprfSimHandleRO_hashOut_fresh F outBits κ h01 h10 f.toStatus hlk] at h
          exact hsample x u c f hc hf h

private theorem voprfSimHandleNet_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (netQ : VOPRFNetQ) (c : VOPRFSimCore F) (f : VOPRFState F.Desc (List Bool))
    (hc : VCoreInv F C d c) (hf : VFStateInv F κ C d f)
    {r : VOPRFNetR F.Desc} {c' : VOPRFSimCore F} {f' : VOPRFState F.Desc (List Bool)}
    (h : ((r, c'), f') ∈ (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimHandleNet F C f.toStatus netQ c) f).support) :
    VCoreInv F C d c' ∧ c'.simKey = c.simKey ∧ VFStateInv F κ C d f' := by
  cases netQ with
  | readParams | readBlinded | readResponse =>
    supp_cases h [voprfSimHandleNet, runWith_norm]
    exact ⟨hc, rfl, hf⟩
  | publishPK | registerPK _ =>
    simp only [voprfSimHandleNet] at h
    split_ifs at h
    · supp_cases h [runWith_norm, fvoprfNetHandler_inr] with ⟨⟨_, f₂⟩, hb, h2⟩
      rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
      rcases hb with ⟨⟨_, _⟩, hb', hEq⟩
      cases hEq
      exact ⟨hc, rfl, fvoprfOnBackdoor_vfstate_inv F outBits κ C d _ f hf hb'⟩
    · supp_cases h [runWith_norm]
      exact ⟨hc, rfl, hf⟩
  | deliverToServer a =>
    simp only [voprfSimHandleNet] at h
    cases hpk : f.toStatus.committedKey with
    | none =>
      supp_cases h [hpk, runWith_norm]
      exact ⟨hc, rfl, hf⟩
    | some pk =>
      simp only [hpk] at h
      by_cases ha : allowVDeliverToServer F C c.desc c.serverUsed f.toStatus.allowed c.simResp
          (c.simBlinded.map Prod.snd) a = true
      · simp only [ha, ↓reduceIte] at h
        supp_cases h [runWith_norm] with ⟨_, ⟨⟨_, c₁⟩, f₁⟩, hm1, ⟨rfl, rfl⟩, rfl⟩
        obtain ⟨-, hc₁, hk₁, rfl⟩ := voprfSimEnsureHChal_keep F gen outBits κ C d _ c f hc hm1
        exact ⟨hc₁, hk₁, hf⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        supp_cases h [runWith_norm]
        exact ⟨hc, rfl, hf⟩
  | deliverToClient resp =>
    simp only [voprfSimHandleNet] at h
    cases hpk : f.toStatus.committedKey with
    | none =>
      supp_cases h [hpk, runWith_norm]
      exact ⟨hc, rfl, hf⟩
    | some pk =>
      cases hsb : c.simBlinded with
      | none =>
        supp_cases h [hpk, hsb, runWith_norm]
        exact ⟨hc, rfl, hf⟩
      | some p =>
        simp only [hpk, hsb] at h
        by_cases ha : allowVDeliverToClient F C c.desc c.simResp resp = true
        · simp only [ha, ↓reduceIte] at h
          supp_cases h [runWith_norm] with ⟨⟨⟨ch, c₁⟩, f₁⟩, hm1, hm2⟩
          obtain ⟨-, hc₁, hk₁, rfl⟩ := voprfSimEnsureHChal_keep F gen outBits κ C d _ c f hc hm1
          rcases hc₁ with ⟨hd₁, hh1₁, hch₁, hro₁, hsb₁⟩
          split_ifs at hm2
          · supp_cases hm2 [runWith_norm, fvoprfNetHandler_inr] with
              ⟨⟨_, f₂⟩, hb, ⟨⟨rfl, rfl⟩, rfl⟩⟩
            rcases hb with ⟨⟨_, _⟩, hb', hEq⟩
            cases hEq
            exact ⟨⟨hd₁, hh1₁, hch₁, hro₁, fun _ _ heq => nomatch heq⟩, hk₁,
              fvoprfOnBackdoor_vfstate_inv F outBits κ C d _ f₁ hf hb'⟩
          · supp_cases hm2 [runWith_norm]
            exact ⟨⟨hd₁, hh1₁, hch₁, hro₁, hsb₁⟩, hk₁, hf⟩
          · supp_cases hm2 [runWith_norm, fvoprfNetHandler_inr] with
              ⟨⟨_, f₂⟩, hb, ⟨⟨rfl, rfl⟩, rfl⟩⟩
            rcases hb with ⟨⟨_, _⟩, hb', hEq⟩
            cases hEq
            exact ⟨⟨hd₁, hh1₁, hch₁, hro₁, fun _ _ heq => nomatch heq⟩, hk₁,
              fvoprfOnBackdoor_vfstate_inv F outBits κ C d _ f₁ hf hb'⟩
          · supp_cases hm2 [runWith_norm]
            exact ⟨⟨hd₁, hh1₁, hch₁, hro₁, hsb₁⟩, hk₁, hf⟩
        · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
          supp_cases h [runWith_norm]
          exact ⟨hc, rfl, hf⟩

private theorem voprfSimWithCore_keep {α β : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (fallback : β) (wrap : α → β)
    (k : VOPRFStatus F.Desc (List Bool) → VOPRFSimCore F → VSimProg F (α × VOPRFSimCore F))
    (sim : VOPRFSimState F) (f : VOPRFState F.Desc (List Bool)) (hinv : VIdealInv F κ C d (sim, f))
    (hk : ∀ c₁, VCoreInv F C d c₁ →
      ∀ {r c₂ f₂}, ((r, c₂), f₂) ∈ (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
        (k f.toStatus c₁) f).support → VCoreInv F C d c₂ ∧ c₂.simKey = c₁.simKey ∧
          VFStateInv F κ C d f₂)
    {a : β} {sim' : VOPRFSimState F} {f' : VOPRFState F.Desc (List Bool)}
    (hy : (a, (sim', f')) ∈ ((ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
      (voprfSimWithCore F C fallback
        (fun st c => do let (r, c') ← k st c; return (wrap r, c')) sim) f).map
      (Equiv.prodAssoc _ _ _)).support) :
    VIdealInv F κ C d (sim', f') := by
  rcases hinv with ⟨hsimSec, hf, hcore⟩
  simp only [runWith_voprfSimWithCore] at hy
  supp_cases hy [runWith_norm] with ⟨⟨⟨_, _⟩, _⟩, ⟨⟨c₀, f₀⟩, hi0, ⟨⟨c₁, f₁⟩, hs1, h2⟩⟩, -, rfl, rfl⟩
  obtain ⟨hc₀, hf₀⟩ := voprfSimInitCore_keep F gen outBits κ C d sim f hf.2.1 hcore hi0
  subst f₀
  obtain ⟨hc₁, -, hf₁⟩ := voprfSimSyncBlinded_keep F gen outBits κ C d c₀ f hc₀ hs1
  subst f₁
  rcases h2 with ⟨_, ⟨⟨⟨r, c₂⟩, f₂⟩, hn, rfl⟩, hEq⟩
  rcases Prod.mk.inj hEq with ⟨hEq1, rfl⟩
  rcases Prod.mk.inj hEq1 with ⟨-, hsim⟩
  cases hsim
  obtain ⟨hc₂, -, hf₂⟩ := hk c₁ hc₁ hn
  exact ⟨hsimSec, hf₂, fun _ h => by cases h; exact hc₂⟩

private theorem voprfSimWithCore_step {α β : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k₀ : (ZMod (F.order d))ˣ) (fallback : β) (wrap : α → β)
    (k : VOPRFStatus F.Desc (List Bool) → VOPRFSimCore F → VSimProg F (α × VOPRFSimCore F))
    (stepFn : VOPRFIdealFnState F d → PMF (α × VOPRFIdealFnState F d))
    (sim : VOPRFSimState F) (f : VOPRFState F.Desc (List Bool)) (hinv : VIdealInv F κ C d (sim, f))
    (hkKeep : ∀ c₁, VCoreInv F C d c₁ →
      ∀ {r c₂ f₂}, ((r, c₂), f₂) ∈ (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
        (k f.toStatus c₁) f).support → c₂.simKey = c₁.simKey)
    (hk : ∀ (key : (ZMod (F.order d))ˣ) c₁, VCoreInv F C d c₁ →
      ((0 : Fin 2) ∉ C → c₁.simKey = (key : ZMod (F.order d)).val) →
      (ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
        (k f.toStatus c₁) f).map (fun r => (r.1.1, toVIdealFnCore F d key r.1.2 r.2)) =
        stepFn (toVIdealFnCore F d key c₁ f)) :
    ((ProbOracleComp.runWith (fvoprfNetHandler F gen outBits κ C)
        (voprfSimWithCore F C fallback
          (fun st c => do let (r, c') ← k st c; return (wrap r, c')) sim) f).map
        (Equiv.prodAssoc _ _ _)).bind (fun r => (vIdealFnKernel F C d k₀ r.2).map (r.1, ·)) =
      (vIdealFnKernel F C d k₀ (sim, f)).bind fun s₀ =>
        (voprfIdealFnSync F C d s₀).bind fun s₁ =>
          (stepFn s₁).map fun (r, s₂) => (wrap r, s₂) := by
  rcases hinv with ⟨-, hf, hcore⟩
  rw [← runWith_voprfSimInitCore F gen outBits κ C d k₀ sim f hf.2.1, PMF.bind_map]
  simp only [runWith_voprfSimWithCore, ProbOracleComp.runWith_bind, PMF.bind_map, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨c₀, f₀⟩ hi0 => ?_
  obtain ⟨hc₀, hf₀⟩ := voprfSimInitCore_keep F gen outBits κ C d sim f hf.2.1 hcore hi0
  subst f₀
  let key : (ZMod (F.order d))ˣ := if (0 : Fin 2) ∈ C then k₀ else decodeSimKey F d c₀.simKey
  have hkey0 : (0 : Fin 2) ∉ C → c₀.simKey = (key : ZMod (F.order d)).val := fun h0 => by
    obtain ⟨k', hk'⟩ := hc₀.2.1 h0
    simp only [key, h0, ↓reduceIte, hk', decodeSimKey_val]
  change _ = (voprfIdealFnSync F C d (toVIdealFnCore F d key c₀ f)).bind fun s₁ =>
    (stepFn s₁).map fun (r, s₂) => (wrap r, s₂)
  rw [← runWith_voprfSimSyncBlinded F gen outBits κ C d key c₀ f hc₀.1, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨c₁, f₁⟩ hs1 => ?_
  obtain ⟨hc₁, hk1, hf₁⟩ := voprfSimSyncBlinded_keep F gen outBits κ C d c₀ f hc₀ hs1
  subst f₁
  have hkey1 : (0 : Fin 2) ∉ C → c₁.simKey = (key : ZMod (F.order d)).val :=
    fun h0 => hk1.trans (hkey0 h0)
  dsimp only [Function.comp_apply]
  rw [← hk key c₁ hc₁ hkey1, PMF.map_comp, ← PMF.bind_pure_comp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨r, c₂⟩, f₂⟩ hn => ?_
  have hk2 : c₂.simKey = c₀.simKey := (hkKeep c₁ hc₁ hn).trans hk1
  have hker : vIdealFnKernel F C d k₀ ({ sim with core := some c₂ }, f₂) =
      PMF.pure (toVIdealFnCore F d key c₂ f₂) := by
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp [vIdealFnKernel, key, h0, hk2]
  simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind, Equiv.prodAssoc,
    Equiv.coe_fn_mk, hker, Function.comp_apply]

private theorem ideal_vhandle_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (st : VOPRFSimState F × VOPRFState F.Desc (List Bool)) (hinv : VIdealInv F κ C d st)
    {a : VOPRFExecSpec F q} {st' : VOPRFSimState F × VOPRFState F.Desc (List Bool)}
    (hy : (a, st') ∈ (voprfIdealHandler F gen outBits κ C q st).support) :
    VIdealInv F κ C d st' := by
  rcases st with ⟨sim, f⟩
  rcases st' with ⟨sim', f'⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · by_cases hi : i ∈ C
    · rw [voprfIdealHandler_inl_of_mem F gen outBits κ C hi] at hy
      supp_cases hy
      exact hinv
    · rw [voprfIdealHandler_inl_of_notMem F gen outBits κ C hi] at hy
      supp_cases hy with ⟨⟨_, _⟩, hm, -, rfl, rfl⟩
      exact ⟨hinv.1, fvoprfOnInput_vfstate_inv F outBits κ C d i x f hinv.2.1 hm, hinv.2.2⟩
  · rw [voprfIdealHandler_inr] at hy
    supp_cases hy [voprfSimHandle, runWith_norm]
    exact hinv
  · rw [voprfIdealHandler_inr, voprfSimHandle] at hy
    exact voprfSimWithCore_keep F gen outBits κ C d (.inr (.inl .ack))
      (fun r => (Sum.inr (Sum.inl r) :
        RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))
      (fun st c => voprfSimHandleNet F C st netQ c) sim f hinv
      (fun c₁ hc₁ {_ _ _} h =>
        voprfSimHandleNet_keep F gen outBits κ C d netQ c₁ f hc₁ hinv.2.1 h) hy
  · rw [voprfIdealHandler_inr, voprfSimHandle] at hy
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte] at hy
      exact voprfSimWithCore_keep F gen outBits κ C d (.inr (.inr (.inl none)))
        (fun v => (Sum.inr (Sum.inr (Sum.inl (some v))) :
          RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))
        (fun st c => voprfSimHandleRO F outBits sim.secParam C st roQ c) sim f hinv
        (fun c₁ hc₁ {_ _ _} h => by
          rw [hinv.1] at h
          exact voprfSimHandleRO_keep F gen outBits κ C d roQ c₁ f hc₁ hinv.2.1 h) hy
    · simp only [hi, ↓reduceIte] at hy
      supp_cases hy [runWith_norm]
      exact hinv
  · rw [voprfIdealHandler_inr, voprfSimHandle] at hy
    exact voprfSimWithCore_keep F gen outBits κ C d (.inr (.inr (.inr (.digest 0))))
      (fun v => (Sum.inr (Sum.inr (Sum.inr v)) :
        RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))
      (fun st c => voprfSimHandleRO F outBits sim.secParam C st roQ c) sim f hinv
      (fun c₁ hc₁ {_ _ _} h => by
        rw [hinv.1] at h
        exact voprfSimHandleRO_keep F gen outBits κ C d roQ c₁ f hc₁ hinv.2.1 h) hy

private theorem ideal_vhandle_step_inl_core (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (i : Fin 2) (x : VOPRFInput) (c : VOPRFSimCore F)
    (f : VOPRFState F.Desc (List Bool)) (hf : VFStateInv F κ C d f) :
    (if i ∈ C then PMF.pure (none, f) else (fvoprfOnInput outBits i x f).eval).map
        (fun r => (r.1, toVIdealFnCore F d k c r.2)) =
      voprfIdealFnHandler F outBits κ C d (.inl (i, x)) (toVIdealFnCore F d k c f) := by
  rcases hf with ⟨hsec, hfd, hsc, hcc⟩
  by_cases hi : i ∈ C
  · simp [voprfIdealFnHandler, hi]
  · simp only [voprfIdealFnHandler, hi, ↓reduceIte]
    by_cases h0 : i = 0
    · subst h0
      cases x with
      | params => simp [fvoprfOnInput, toVIdealFnCore, hfd]
      | allow | eval _ | poll => simp [fvoprfOnInput, toVIdealFnCore]
      | serverEval inp =>
        simp only [fvoprfOnInput, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
          PMF.pure_map, toVIdealFnCore]
        exact evalVTable_map_step outBits κ (none, inp) f hsec _ _ fun _ _ => rfl
    · have h1 : i = 1 := by omega
      subst h1
      have hcc' : f.clientCorrupt = false := by rw [hcc]; exact decide_eq_false hi
      cases x with
      | params => simp [fvoprfOnInput, h0, toVIdealFnCore, hfd]
      | poll =>
        simp only [fvoprfOnInput, h0, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
          toVIdealFnCore, Option.map_map]
        rfl
      | serverEval _ | allow => simp [fvoprfOnInput, h0, toVIdealFnCore]
      | eval inp =>
        cases hp : f.pending <;> simp [fvoprfOnInput, h0, hcc', hp, toVIdealFnCore]

private theorem ideal_vhandle_step_inl (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k₀ : (ZMod (F.order d))ˣ) (i : Fin 2) (x : VOPRFInput) (sim : VOPRFSimState F)
    (f : VOPRFState F.Desc (List Bool)) (hf : VFStateInv F κ C d f) :
    (voprfIdealHandler F gen outBits κ C (.inl (i, x)) (sim, f)).bind
        (fun r => (vIdealFnKernel F C d k₀ r.2).map (r.1, ·)) =
      (vIdealFnKernel F C d k₀ (sim, f)).bind
        (voprfIdealFnHandler F outBits κ C d (.inl (i, x))) := by
  have hbase : voprfIdealHandler F gen outBits κ C (.inl (i, x)) (sim, f) =
      (if i ∈ C then PMF.pure (none, f) else (fvoprfOnInput outBits i x f).eval).map
        fun r => (r.1, (sim, r.2)) := by
    by_cases hi : i ∈ C
    · rw [voprfIdealHandler_inl_of_mem F gen outBits κ C hi]; simp [hi]
    · rw [voprfIdealHandler_inl_of_notMem F gen outBits κ C hi]; simp [hi]
  rw [hbase, PMF.bind_map]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [vIdealFnKernel, h0, ↓reduceIte, PMF.pure_bind, PMF.pure_map, Function.comp_def]
    simpa only [← PMF.bind_pure_comp, Function.comp_def] using
      ideal_vhandle_step_inl_core F outBits κ C d k₀ i x (sim.core.getD { desc := d }) f hf
  · cases hc : sim.core with
    | some c =>
      simp only [vIdealFnKernel, h0, hc, ↓reduceIte, PMF.pure_bind, PMF.pure_map,
        Function.comp_def]
      simpa only [← PMF.bind_pure_comp, Function.comp_def] using
        ideal_vhandle_step_inl_core F outBits κ C d (decodeSimKey F d c.simKey) i x c f hf
    | none =>
      simp only [vIdealFnKernel, h0, hc, ↓reduceIte, PMF.bind_map, Function.comp_def]
      conv_rhs =>
        arg 2; ext k
        rw [← ideal_vhandle_step_inl_core F outBits κ C d k i x
          { desc := d, simKey := (k : ZMod (F.order d)).val } f hf]
      simp only [Function.comp_def, ← PMF.bind_pure_comp]
      pmf_swap

private theorem ideal_vhandle_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k₀ : (ZMod (F.order d))ˣ)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (st : VOPRFSimState F × VOPRFState F.Desc (List Bool)) (hinv : VIdealInv F κ C d st) :
    (voprfIdealHandler F gen outBits κ C q st).bind
        (fun r => (vIdealFnKernel F C d k₀ r.2).map (r.1, ·)) =
      (vIdealFnKernel F C d k₀ st).bind (voprfIdealFnHandler F outBits κ C d q) := by
  rcases st with ⟨sim, f⟩
  rcases hinv with ⟨hsimSec, hf, hcore⟩
  rcases hf with ⟨hsec, hfd, hsc, hcc⟩
  have hinv' : VIdealInv F κ C d (sim, f) := ⟨hsimSec, ⟨hsec, hfd, hsc, hcc⟩, hcore⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact ideal_vhandle_step_inl F gen outBits κ C d k₀ i x sim f ⟨hsec, hfd, hsc, hcc⟩
  · rw [voprfIdealHandler_inr]
    simp only [voprfSimHandle, runWith_norm, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
    rfl
  · rw [voprfIdealHandler_inr, voprfSimHandle]
    exact voprfSimWithCore_step F gen outBits κ C d k₀ (.inr (.inl .ack))
      (fun r => (Sum.inr (Sum.inl r) :
        RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))
      (fun st c => voprfSimHandleNet F C st netQ c) _ sim f hinv'
      (fun c₁ hc₁ {_ _ _} h =>
        (voprfSimHandleNet_keep F gen outBits κ C d netQ c₁ f hc₁ ⟨hsec, hfd, hsc, hcc⟩ h).2.1)
      (fun key c₁ hc₁ hkey =>
        runWith_voprfSimHandleNet F gen outBits κ C d key netQ c₁ f hsec hc₁ hkey hsc)
  · rw [voprfIdealHandler_inr, voprfSimHandle]
    by_cases hi : i ∈ C
    · have hrhs : (vIdealFnKernel F C d k₀ (sim, f)).bind
          (voprfIdealFnHandler F outBits κ C d (.inr (.inr (.inr (.inl (i, roQ)))))) =
          (vIdealFnKernel F C d k₀ (sim, f)).bind fun s₀ =>
            (voprfIdealFnSync F C d s₀).bind fun s₁ =>
              (voprfIdealFnROStep F outBits κ C d roQ s₁).map fun (r, s₂) =>
                (.inr (.inr (.inl (some r))), s₂) := by
        congr 1
        funext s₀
        simp [voprfIdealFnHandler, hi]
      rw [hrhs]
      simp only [hi, ↓reduceIte]
      exact voprfSimWithCore_step F gen outBits κ C d k₀ (.inr (.inr (.inl none)))
        (fun v => (Sum.inr (Sum.inr (Sum.inl (some v))) :
          RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))
        (fun st c => voprfSimHandleRO F outBits sim.secParam C st roQ c) _ sim f hinv'
        (fun c₁ hc₁ {_ _ _} h => by
          rw [hsimSec] at h
          exact (voprfSimHandleRO_keep F gen outBits κ C d roQ c₁ f hc₁
            ⟨hsec, hfd, hsc, hcc⟩ h).2.1)
        fun key c₁ hc₁ hkey => by
          rw [hsimSec]
          exact runWith_voprfSimHandleRO F gen outBits κ C d key roQ c₁ f hsec hc₁ hkey hsc hcc
    · simp only [hi, ↓reduceIte, runWith_norm, PMF.pure_bind, ← PMF.bind_pure_comp,
        Function.comp_def]
      congr 1
      funext s₀
      simp [voprfIdealFnHandler, hi]
  · rw [voprfIdealHandler_inr, voprfSimHandle]
    exact voprfSimWithCore_step F gen outBits κ C d k₀ (.inr (.inr (.inr (.digest 0))))
      (fun v => (Sum.inr (Sum.inr (Sum.inr v)) :
        RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))
      (fun st c => voprfSimHandleRO F outBits sim.secParam C st roQ c) _ sim f hinv'
      (fun c₁ hc₁ {_ _ _} h => by
        rw [hsimSec] at h
        exact (voprfSimHandleRO_keep F gen outBits κ C d roQ c₁ f hc₁
          ⟨hsec, hfd, hsc, hcc⟩ h).2.1)
      fun key c₁ hc₁ hkey => by
        rw [hsimSec]
        exact runWith_voprfSimHandleRO F gen outBits κ C d key roQ c₁ f hsec hc₁ hkey hsc hcc

/-- **Universal function-table ideal execution equation:** for every corruption set `C`, adversary
`A`, environment `Z`, and `(κ, z)`, the ideal `(fvoprf, compSim voprfSim A)` execution equals
sampling `d ← gen κ` and uniform nonzero `k : (ZMod (F.order d))ˣ` and running `voprfIdealFnHandler`
from `voprfInitIdealFnState F d k`. -/
theorem eval_exec_voprfIdeal_eq_idealFn (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fvoprf gen outBits).toProtocol
        (compSim (voprfSim F outBits) A) C Z κ z).eval =
      (gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>
          (ProbOracleComp.runWith (voprfIdealFnHandler F outBits κ C d)
            (absorbAdversary C A Z κ z) (voprfInitIdealFnState F d k)).map Prod.fst := by
  rw [exec_compSim]
  simp only [exec, SSP.eval_run_eq_runWith]
  change ((((pure ({ secParam := κ } : VOPRFSimState F)) >>= fun sim =>
      ((fvoprf gen outBits).init κ C) >>= fun f => pure (sim, f)).eval)).bind
    (fun s : VOPRFSimState F × VOPRFState F.Desc (List Bool) =>
      (ProbOracleComp.runWith (voprfIdealHandler F gen outBits κ C)
        (absorbAdversary C A Z κ z) s).map Prod.fst) = _
  uc_norm [fvoprf]
  congr 1
  funext d
  let f₀ : VOPRFState F.Desc (List Bool) :=
    { secParam := κ, param := d, committedKey := none,
      serverCorrupt := decide ((0 : Fin 2) ∈ C), clientCorrupt := decide ((1 : Fin 2) ∈ C) }
  have hsim : ∀ k₀ : (ZMod (F.order d))ˣ,
      (ProbOracleComp.runWith (voprfIdealHandler F gen outBits κ C)
        (absorbAdversary C A Z κ z) ({ secParam := κ }, f₀)).map Prod.fst =
      (vIdealFnKernel F C d k₀ ({ secParam := κ }, f₀)).bind fun s' =>
        (ProbOracleComp.runWith (voprfIdealFnHandler F outBits κ C d)
          (absorbAdversary C A Z κ z) s').map Prod.fst := fun k₀ =>
    ProbOracleComp.runWith_map_fst_simulation_of_invariant
      (voprfIdealHandler F gen outBits κ C) (voprfIdealFnHandler F outBits κ C d)
      (vIdealFnKernel F C d k₀) (VIdealInv F κ C d)
      (fun q st hinv a st' hy => ideal_vhandle_keep F gen outBits κ C d q st hinv hy)
      (fun q st hinv => ideal_vhandle_step F gen outBits κ C d k₀ q st hinv)
      (absorbAdversary C A Z κ z) ({ secParam := κ }, f₀)
      ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ h => by cases h⟩
  by_cases h0 : (0 : Fin 2) ∈ C
  · have hker : ∀ k : (ZMod (F.order d))ˣ,
        vIdealFnKernel F C d k ({ secParam := κ }, f₀) = PMF.pure (voprfInitIdealFnState F d k) :=
      fun k => by
        simp [vIdealFnKernel, h0, f₀, toVIdealFnCore, voprfInitIdealFnState,
          RandomOracle.ofList_nil]
    have hpt : ∀ k : (ZMod (F.order d))ˣ,
        (ProbOracleComp.runWith (voprfIdealFnHandler F outBits κ C d)
          (absorbAdversary C A Z κ z) (voprfInitIdealFnState F d k)).map Prod.fst =
        (ProbOracleComp.runWith (voprfIdealHandler F gen outBits κ C)
          (absorbAdversary C A Z κ z) ({ secParam := κ }, f₀)).map Prod.fst := fun k => by
      have := hsim k
      rw [hker k, PMF.pure_bind] at this
      exact this.symm
    simp_rw [hpt]
    exact (PMF.bind_const _ _).symm
  · have hker : vIdealFnKernel F C d 1 ({ secParam := κ }, f₀) =
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun k => voprfInitIdealFnState F d k := by
      simp [vIdealFnKernel, h0, f₀, toVIdealFnCore, voprfInitIdealFnState, RandomOracle.ofList_nil]
    simpa only [hker, PMF.bind_map, Function.comp_def] using hsim 1

end Cslib.Crypto.Protocols.UC.VOPRF
