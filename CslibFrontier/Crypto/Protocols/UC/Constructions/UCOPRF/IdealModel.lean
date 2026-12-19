/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Model
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sim
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Function-Table Ideal Execution Model for Hashed-DH (`2HashDH`) UC OPRF

This module lifts the ideal execution `(foprf, compSim oprfSim A)` onto a clean function-table
`StateT _ PMF` handler `idealFnHandler` parameterized by a fixed sampled group description
`d : F.Desc` and uniform simulated server key `k : ZMod (F.order d)` for every static corruption
set `C : Finset (Fin 2)`. Together with `eval_exec_oprfReal_eq_realFn` (`Model.lean`), both real
and ideal executions share the exact outer sampling `(gen κ).eval.bind fun d => uniform.bind fun k
=>` and absorbed program `absorbAdversary C A Z κ z`, paired with their respective handlers and
initial states (`({ desc := d, key := k.val }, fun _ => none)` on the real side vs. `{}` on the
ideal side).

`eval_exec_oprfIdeal_eq_idealFn` is an original state-representation lemma for the local typed
pull and programmable-RO model (not a result taken from the literature).

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.IdealBlinded`, `Cslib.Crypto.Protocols.UC.OPRF.IdealFnState`,
  `Cslib.Crypto.Protocols.UC.OPRF.stepTableFn`, `Cslib.Crypto.Protocols.UC.OPRF.stepH1Fn`,
  `Cslib.Crypto.Protocols.UC.OPRF.stepH1OtherFn`, `Cslib.Crypto.Protocols.UC.OPRF.idealFnSync`,
  `Cslib.Crypto.Protocols.UC.OPRF.idealFnSampleH2`, `Cslib.Crypto.Protocols.UC.OPRF.idealFnROStep`,
  `Cslib.Crypto.Protocols.UC.OPRF.idealFnNetStep`, `Cslib.Crypto.Protocols.UC.OPRF.idealFnHandler`,
  `Cslib.Crypto.Protocols.UC.OPRF.decodeUnit`, `Cslib.Crypto.Protocols.UC.OPRF.decodeUnitDlog`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.eval_exec_oprfIdeal_eq_idealFn`: universal function-table
  presentation of the ideal execution for every `C : Finset (Fin 2)` (with shared support and
  scalar-decoding helpers `Cslib.Crypto.Protocols.UC.OPRF.stepH1Fn_support`,
  `Cslib.Crypto.Protocols.UC.OPRF.decodeUnit_ofUnit`, and
  `Cslib.Crypto.Protocols.UC.OPRF.decodeUnitDlog_encode`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020] (ePrint 2000/067, Feb 11, 2020
  revision): Sections 4.3.1–4.3.2 (dummy adversary and black-box simulation), cited as background
  for the ideal-model execution presented here in the local typed pull model.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Ideal function-table state and handler -/

/-- Simulated blinding scalar and message in `IdealFnState F d`. -/
structure IdealBlinded (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  /-- Simulated blinding unit `r_sim : (ZMod (F.order d))ˣ`. -/
  blind : (ZMod (F.order d))ˣ
  /-- Simulated wire message `r_sim • g`. -/
  blindedMsg : List Bool

/-- Function-table state of `(foprf, oprfSim)` for fixed group `d` and key `k`. -/
structure IdealFnState (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  /-- Server-authorized tickets in `foprf`. -/
  allowed : ℕ := 0
  /-- Consumed tickets in `foprf`. -/
  used : ℕ := 0
  /-- Pending honest-client input in `foprf`. -/
  pending : Option (List Bool) := none
  /-- Ready honest-client digest in `foprf`. -/
  ready : Option ℕ := none
  /-- Lazy `foprf` random-function table. -/
  table : Option (List Bool) × List Bool → Option ℕ := fun _ => none
  /-- Trapdoor `H₁(d, x)` unit table. -/
  h1 : List Bool → Option (ZMod (F.order d))ˣ := fun _ => none
  /-- Lazy `H₁(d', x)` cache for `d' ≠ d`. -/
  h1Other : OPRFROQuery F → Option (List Bool) := fun _ => none
  /-- Local `H₂(x, u)` digest cache. -/
  h2 : List Bool × List Bool → Option ℕ := fun _ => none
  /-- Simulated pending blinded message `(r_sim, r_sim • g)`. -/
  simBlinded : Option (IdealBlinded F d) := none
  /-- Simulated honest server outgoing response. -/
  simResp : Option (List Bool) := none
  /-- Number of blinded requests answered by the simulated honest server. -/
  serverUsed : ℕ := 0

open Classical in
/-- Evaluate one `foprf` table entry lazily. -/
@[expose] noncomputable def stepTableFn (outBits : ℕ → ℕ) (κ : ℕ)
    (key : Option (List Bool) × List Bool) (tab : Option (List Bool) × List Bool → Option ℕ) :
    PMF (ℕ × (Option (List Bool) × List Bool → Option ℕ)) :=
  RandomOracle.answer (fun _ => (dyadicSample outBits κ).eval) key tab

open Classical in
/-- Evaluate one `H₁(d, x)` unit trapdoor lazily. -/
@[expose] noncomputable def stepH1Fn (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (x : List Bool) (h1 : List Bool → Option (ZMod (F.order d))ˣ) :
    PMF ((ZMod (F.order d))ˣ × (List Bool → Option (ZMod (F.order d))ˣ)) :=
  RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d))ˣ) x h1

/-- Any `(t, h1')` in the support of `stepH1Fn F d x h1` caches `t` at `x`. -/
theorem stepH1Fn_support (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (x : List Bool) (h1 : List Bool → Option (ZMod (F.order d))ˣ)
    {t : (ZMod (F.order d))ˣ} {h1' : List Bool → Option (ZMod (F.order d))ˣ}
    (hm : (t, h1') ∈ (stepH1Fn F d x h1).support) :
    h1' x = some t := by
  classical
  cases hx : h1 x with
  | some t₀ =>
    rw [stepH1Fn, RandomOracle.answer_of_some _ h1 x t₀ hx] at hm
    supp_cases hm
    exact hx
  | none =>
    rw [stepH1Fn, RandomOracle.answer_of_none _ h1 x hx] at hm
    supp_cases hm
    simp

open Classical in
/-- Evaluate one `H₁(d', x)` query (`d' ≠ d`) lazily. -/
@[expose] noncomputable def stepH1OtherFn (F : DecodablePrimeOrderGroupFamily) (d' : F.Desc)
    (x : List Bool) (h1o : OPRFROQuery F → Option (List Bool)) :
    PMF (List Bool × (OPRFROQuery F → Option (List Bool))) :=
  RandomOracle.answer (fun _ => (sampleUnitElem F d').eval.map Prod.snd) (.hashGroup d' x) h1o

/-- Synchronize `simBlinded` with `s.pending` for an honest client (`1 ∉ C`). -/
@[expose] noncomputable def idealFnSync (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (s : IdealFnState F d) : PMF (IdealFnState F d) :=
  if (1 : Fin 2) ∈ C then PMF.pure s
  else if s.pending.isSome then
    match s.simBlinded with
    | some _ => PMF.pure s
    | none => (sampleUnitElem F d).eval.map fun (r, w) =>
        { s with simBlinded := some { blind := r, blindedMsg := w } }
  else PMF.pure { s with simBlinded := none }

open Classical in
/-- Sample a fresh `outBits κ`-bit digest and store it in `s.h2` at `(x, u)`. -/
@[expose] noncomputable def idealFnSampleH2 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (x u : List Bool) (s : IdealFnState F d) :
    PMF (OPRFROValue × IdealFnState F d) :=
  (dyadicSample outBits κ).eval.map fun y =>
    (.digest y, { s with h2 := Function.update s.h2 (x, u) (some y) })

open Classical in
/-- Function-table step of `simHandleRO` against `foprf`. -/
@[expose] noncomputable def idealFnROStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (roQ : OPRFROQuery F) (s : IdealFnState F d) : PMF (OPRFROValue × IdealFnState F d) :=
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then
      (stepH1Fn F d x s.h1).map fun (t, h1') =>
        (.groupElem (F.encode d (t • F.generator d)), { s with h1 := h1' })
    else
      (stepH1OtherFn F d' x s.h1Other).map fun (w, ho') => (.groupElem w, { s with h1Other := ho' })
  | .hashOut x u => match s.h2 (x, u) with
    | some y => PMF.pure (.digest y, s)
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        if F.isElem (d, u) then
          (stepH1Fn F d x s.h1).bind fun (t, h1') =>
            (stepTableFn outBits κ (some (unblindWord F d (.ofUnit t) u), x) s.table).map
              fun (y, tab') => (.digest y, { s with
                h1 := h1', table := tab', h2 := Function.update s.h2 (x, u) (some y) })
        else idealFnSampleH2 F outBits κ d x u s
      else if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C then
        (stepH1Fn F d x s.h1).bind fun (t, h1') =>
          let s₁ := { s with h1 := h1' }
          if u == F.encode d ((k * t) • F.generator d) then
            if s.used < s.allowed then
              (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
                (.digest y, { s₁ with
                  used := s.used + 1, table := tab', h2 := Function.update s.h2 (x, u) (some y) })
            else idealFnSampleH2 F outBits κ d x u s₁
          else idealFnSampleH2 F outBits κ d x u s₁
      else idealFnSampleH2 F outBits κ d x u s

/-- Function-table step of `simHandleNet` against `foprf`. -/
@[expose] noncomputable def idealFnNetStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (netQ : OPRFNetQ) (s : IdealFnState F d) : PMF (OPRFNetR F.Desc × IdealFnState F d) :=
  match netQ with
  | .readParams => PMF.pure (.params d, s)
  | .readBlinded => PMF.pure (.msg (s.simBlinded.map (·.blindedMsg)), s)
  | .readResponse => PMF.pure (.msg s.simResp, s)
  | .deliverToServer a =>
    if allowDeliverToServer F C d s.serverUsed s.allowed s.simResp
        (s.simBlinded.map (·.blindedMsg)) a then
      PMF.pure (.ack, { s with
        simResp := some (F.smul (d, k.val, a)), serverUsed := s.serverUsed + 1 })
    else PMF.pure (.ack, s)
  | .deliverToClient b => match s.simBlinded with
    | none => PMF.pure (.ack, s)
    | some sb =>
      if allowDeliverToClient F C d s.simResp b then
        let resp' := if (0 : Fin 2) ∈ C then s.simResp else none
        match s.pending with
        | none => PMF.pure (.ack, { s with simResp := resp', simBlinded := none })
        | some inp =>
          if (0 : Fin 2) ∈ C then
            (stepTableFn outBits κ (some (unblindWord F d (.ofUnit sb.blind) b), inp) s.table).map
              fun (y, tab') => (.ack, { s with
                pending := none, ready := some y, table := tab',
                simResp := resp', simBlinded := none })
          else if s.used < s.allowed then
            (stepTableFn outBits κ (none, inp) s.table).map fun (y, tab') =>
              (.ack, { s with
                pending := none, used := s.used + 1, ready := some y, table := tab',
                simResp := resp', simBlinded := none })
          else PMF.pure (.ack, { s with simResp := resp', simBlinded := none })
      else PMF.pure (.ack, s)

/-- Function-table execution handler of `(foprf, oprfSim)` for every `C`, fixed `d`, and fixed `k`.
-/
@[expose] noncomputable def idealFnHandler (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (IdealFnState F d) PMF (OPRFExecSpec F q)
  | .inl (i, x), s =>
    if i ∈ C then PMF.pure (none, s)
    else if i = 0 then match x with
      | .params => PMF.pure (some (.params d), s)
      | .allow => PMF.pure (none, { s with allowed := s.allowed + 1 })
      | .serverEval inp =>
        (stepTableFn outBits κ (none, inp) s.table).map fun (y, tab') =>
          (some (.value y), { s with table := tab' })
      | .eval _ | .poll => PMF.pure (none, s)
    else match x with
      | .params => PMF.pure (some (.params d), s)
      | .eval inp => match s.pending with
        | none => PMF.pure (none, { s with pending := some inp, ready := none })
        | some _ => PMF.pure (none, s)
      | .poll => PMF.pure (s.ready.map .value, s)
      | .serverEval _ | .allow => PMF.pure (none, s)
  | .inr (.inl _), s => PMF.pure (.inl none, s)
  | .inr (.inr (.inl netQ)), s =>
    (idealFnSync F C d s).bind fun s₁ =>
      (idealFnNetStep F outBits κ C d k netQ s₁).map fun (r, s₂) => (.inr (.inl r), s₂)
  | .inr (.inr (.inr (.inl (i, roQ)))), s =>
    if i ∈ C then
      (idealFnSync F C d s).bind fun s₁ =>
        (idealFnROStep F outBits κ C d k roQ s₁).map fun (v, s₂) =>
          (.inr (.inr (.inl (some v))), s₂)
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr roQ))), s =>
    (idealFnSync F C d s).bind fun s₁ =>
      (idealFnROStep F outBits κ C d k roQ s₁).map fun (v, s₂) => (.inr (.inr (.inr v)), s₂)

/-! ### Bridging `execMachine (foprf ...) (oprfSim ...)` to `idealFnHandler` -/

private noncomputable def oprfIdealHandler (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (OPRFSimState F × OPRFState F.Desc) PMF (OPRFExecSpec F q) :=
  fun q st =>
    Machine.closeEval
      (((execMachine (foprf gen outBits).toProtocol (oprfSim F outBits) κ C).handle q).run st)

private noncomputable def foprfNetHandler (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : OPRFIdealNetQ) → StateT (OPRFState F.Desc) PMF (OPRFIdealNetR F) :=
  fun q f =>
    Machine.closeEval
      (((corruptRouter C ((foprf gen outBits).toProtocol κ C)).handle (.inr q)).run f)

/-- Decode a unit scalar from `UnitScalar.fwd` in `(ZMod (F.order d))ˣ`, falling back to `1`
when `sc.fwd` is not a unit. -/
noncomputable def decodeUnit (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sc : UnitScalar) : (ZMod (F.order d))ˣ :=
  open Classical in
  if h : IsUnit (sc.fwd : ZMod (F.order d)) then h.unit else 1

/-- `decodeUnit` is a left inverse to `UnitScalar.ofUnit`. -/
theorem decodeUnit_ofUnit (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (r : (ZMod (F.order d))ˣ) : decodeUnit F d (.ofUnit r) = r := by
  classical
  have hcast : ((UnitScalar.ofUnit r).fwd : ZMod (F.order d)) = (r : ZMod (F.order d)) := by
    dsimp only [UnitScalar.ofUnit]
    exact ZMod.natCast_zmod_val r.val
  have hu : IsUnit ((UnitScalar.ofUnit r).fwd : ZMod (F.order d)) := hcast ▸ r.isUnit
  simp only [decodeUnit, hu, ↓reduceDIte]
  exact Units.val_injective hcast

/-- Decode a word `w` into the unique unit scalar `t` with `w = F.encode d (t • F.generator d)`,
if one exists. -/
@[expose] noncomputable def decodeUnitDlog (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (w : List Bool) : Option (ZMod (F.order d))ˣ :=
  (F.decode d w).bind
    (open Classical in
      Function.extend (fun t : (ZMod (F.order d))ˣ => t • F.generator d) some (fun _ => none))

/-- `decodeUnitDlog` recovers `t` from the canonical encoding of `t • F.generator d`. -/
theorem decodeUnitDlog_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (t : (ZMod (F.order d))ˣ) :
    decodeUnitDlog F d (F.encode d (t • F.generator d)) = some t := by
  classical
  have hinj : Function.Injective (fun t : (ZMod (F.order d))ˣ => t • F.generator d) :=
    fun _ _ h => Units.val_injective (F.smul_generator_injective d h)
  simp [decodeUnitDlog, F.decode_encode, hinj.extend_apply]

private theorem foprfNetHandler_inr (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : OPRFBackQ) (f : OPRFState F.Desc) :
    foprfNetHandler F gen outBits κ C (.inr q) f =
      (foprfOnBackdoor outBits q f).eval.map fun r => (.inr r.1, r.2) := by
  uc_norm [foprfNetHandler, corruptRouter_handle_inr_inr]
  uc_norm [foprf, IdealFunctionality.toProtocol, StateT.run]

private theorem foprfNetHandler_inl_of_mem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (x : OPRFInput) (f : OPRFState F.Desc) :
    foprfNetHandler F gen outBits κ C (.inl (i, x)) f =
      (foprfOnInput outBits i x f).eval.map fun r => (.inl r.1, r.2) := by
  uc_norm [foprfNetHandler, corruptRouter_handle_inr_inl_of_mem C _ hi]
  uc_norm [foprf, IdealFunctionality.toProtocol, StateT.run]

private theorem oprfIdealHandler_inl_of_mem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (x : OPRFInput) (st : OPRFSimState F × OPRFState F.Desc) :
    oprfIdealHandler F gen outBits κ C (.inl (i, x)) st = PMF.pure (none, st) := by
  uc_norm [oprfIdealHandler, execMachine_handle_inl_of_mem _ _ _ _ hi]

private theorem oprfIdealHandler_inl_of_notMem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (x : OPRFInput) (sim : OPRFSimState F) (f : OPRFState F.Desc) :
    oprfIdealHandler F gen outBits κ C (.inl (i, x)) (sim, f) =
      (foprfOnInput outBits i x f).eval.map fun r => (r.1, (sim, r.2)) := by
  unfold oprfIdealHandler
  erw [execMachine_handle_inl_of_notMem _ _ _ _ hi]
  uc_norm [foprf, IdealFunctionality.toProtocol, StateT.run]

private theorem oprfIdealHandler_inr (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (sim : OPRFSimState F) (f : OPRFState F.Desc) :
    oprfIdealHandler F gen outBits κ C (.inr q) (sim, f) =
      (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
        (oprfSimHandle F outBits C q sim) f).map (Equiv.prodAssoc _ _ _) := by
  unfold oprfIdealHandler
  erw [execMachine_handle_inr]
  uc_norm
  exact congrArg (PMF.map (Equiv.prodAssoc _ _ _))
    (closeEval_runFrom_liftNet (corruptRouter C ((foprf gen outBits).toProtocol κ C))
      (oprfSimHandle F outBits C q sim) f)

private theorem runWith_simWithCore {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (fallback : α)
    (k : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (α × OPRFSimCore F))
    (sim : OPRFSimState F) (f : OPRFState F.Desc) :
    ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
        (simWithCore F C fallback k sim) f =
      ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
        (do
          let c₀ ← simInitCore F f.toStatus sim
          let c₁ ← simSyncBlinded F C f.toStatus c₀
          let (r, c₂) ← k f.toStatus c₁
          return (r, { sim with core := some c₂ })) f := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · rw [simWithCore_of_mem_client F h1, ProbOracleComp.runWith_bind]
    dsimp only [foprfNetHandler]
    erw [runWith_simQueryStatus_foprf F gen outBits κ C f]
    rw [PMF.pure_bind]
    simp [simSyncBlinded, h1]
  · rw [simWithCore_of_not_mem_client F h1, ProbOracleComp.runWith_bind]
    dsimp only [foprfNetHandler]
    erw [runWith_simQueryStatus_foprf F gen outBits κ C f]
    rw [PMF.pure_bind]
    refine congrArg (fun p => ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C) p f) ?_
    refine congrArg (simInitCore F f.toStatus sim >>= ·) (funext fun c₀ => ?_)
    by_cases hp : f.toStatus.pending <;> cases hsb : c₀.simBlinded <;>
      simp only [simSyncBlinded, h1, hp, hsb, ↓reduceIte, Bool.false_eq_true, bind_assoc,
        pure_bind]

private def CoreInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (c : OPRFSimCore F) : Prop :=
  c.desc = d ∧
  (∀ x sc, c.h1Trapdoor.lookup x = some sc → ∃ t : (ZMod (F.order d))ˣ, sc = .ofUnit t) ∧
  (∀ sc msg, c.simBlinded = some (sc, msg) → ∃ r : (ZMod (F.order d))ˣ, sc = .ofUnit r)

private def FStateInv (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2))
    (d : F.Desc) (f : OPRFState F.Desc) : Prop :=
  f.secParam = κ ∧ f.param = d ∧
  f.serverCorrupt = decide ((0 : Fin 2) ∈ C) ∧ f.clientCorrupt = decide ((1 : Fin 2) ∈ C)

private def IdealInv (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2))
    (d : F.Desc) (st : OPRFSimState F × OPRFState F.Desc) : Prop :=
  st.1.secParam = κ ∧ FStateInv F κ C d st.2 ∧ ∀ c, st.1.core = some c → CoreInv F d c

private noncomputable def toIdealFnCore (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (c : OPRFSimCore F) (f : OPRFState F.Desc) : IdealFnState F d where
  allowed := f.allowed
  used := f.used
  pending := f.pending
  ready := f.ready
  table := RandomOracle.ofList f.table
  h1 x := (RandomOracle.ofList c.h1Trapdoor x).map (decodeUnit F d)
  h1Other := RandomOracle.ofList c.h1Other
  h2 := RandomOracle.ofList c.h2Cache
  simBlinded := c.simBlinded.map fun p => { blind := decodeUnit F d p.1, blindedMsg := p.2 }
  simResp := c.simResp
  serverUsed := c.serverUsed

private noncomputable def toIdealFnNone (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (f : OPRFState F.Desc) : IdealFnState F d where
  allowed := f.allowed
  used := f.used
  pending := f.pending
  ready := f.ready
  table := RandomOracle.ofList f.table

private noncomputable def idealKernel (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : OPRFSimState F × OPRFState F.Desc) :
    PMF (ZMod (F.order d) × IdealFnState F d) :=
  match st.1.core with
  | none => (PMF.uniformOfFintype (ZMod (F.order d))).map fun k => (k, toIdealFnNone F d st.2)
  | some c => PMF.pure ((c.key : ZMod (F.order d)), toIdealFnCore F d c st.2)

private noncomputable def idealFnKeyHandler (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (ZMod (F.order d) × IdealFnState F d) PMF (OPRFExecSpec F q) :=
  fun q (k, s) => (idealFnHandler F outBits κ C d k q s).map fun r => (r.1, (k, r.2))

private theorem smul_mod_order (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (n : ℕ)
    (a : List Bool) (ha : F.isElem (d, a) = true) :
    F.smul (d, n % F.order d, a) = F.smul (d, n, a) := by
  obtain ⟨g, -, rfl⟩ := F.exists_decode_eq_some_of_isElem ha
  rw [F.smul_encode, F.smul_encode, ZMod.natCast_mod]

open Classical in
private theorem evalTable_map_ofList {Param : Type} (outBits : ℕ → ℕ) (κ : ℕ)
    (key : Option (List Bool) × List Bool) (f : OPRFState Param) (hsec : f.secParam = κ) :
    (evalTable outBits key f).eval.map (fun r => (r.1, RandomOracle.ofList r.2.table)) =
      stepTableFn outBits κ key (RandomOracle.ofList f.table) := by
  uc_norm [evalTable, evalRandomOracleOn, eval_evalRandomOracle, hsec, stepTableFn,
    ← RandomOracle.memoize_map_ofList _ key f.table]

private theorem foprfOnInput_fstate_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (i : Fin 2) (x : OPRFInput) (f : OPRFState F.Desc) (hf : FStateInv F κ C d f)
    {out : Option (OPRFOutput F.Desc)} {f' : OPRFState F.Desc}
    (h : (out, f') ∈ (foprfOnInput outBits i x f).eval.support) : FStateInv F κ C d f' :=
  OPRF.foprfOnInput_inv outBits (FStateInv F κ C d)
    (fun _ hs => hs) (fun _ hs _ => hs) (fun _ _ _ hs => hs)
    (fun _ _ _ _ hs _ hm => by rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩; exact hs)
    i x f hf h

private theorem foprfOnBackdoor_fstate_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (q : OPRFBackQ) (f : OPRFState F.Desc) (hf : FStateInv F κ C d f)
    {out : OPRFBackR F.Desc} {f' : OPRFState F.Desc}
    (h : (out, f') ∈ (foprfOnBackdoor outBits q f).eval.support) : FStateInv F κ C d f' :=
  OPRF.foprfOnBackdoor_inv outBits (FStateInv F κ C d)
    (fun _ hs _ => hs) (fun _ _ _ hs => hs)
    (fun _ _ _ _ hs _ hm => by rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩; exact hs)
    q f hf h

private theorem runWith_simSyncBlinded (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (c : OPRFSimCore F) (f : OPRFState F.Desc) (hcd : c.desc = d) :
    (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simSyncBlinded F C f.toStatus c) f).map (fun r => toIdealFnCore F d r.1 r.2) =
      idealFnSync F C d (toIdealFnCore F d c f) := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · uc_norm [simSyncBlinded, idealFnSync, h1, ↓reduceIte, runWith_norm]
  · by_cases hp : f.pending.isSome = true
    · cases hb : c.simBlinded with
      | some _ =>
        uc_norm [simSyncBlinded, idealFnSync, h1, OPRFState.toStatus, toIdealFnCore, hp, hb,
          ↓reduceIte, runWith_norm, Option.map_some]
      | none =>
        subst hcd
        uc_norm [simSyncBlinded, idealFnSync, h1, OPRFState.toStatus, toIdealFnCore, hp, hb,
          ↓reduceIte, runWith_norm, sampleUnitElem, ProbComp.eval_uniform, Option.map_none,
          Option.map_some, decodeUnit_ofUnit]
    · uc_norm [simSyncBlinded, idealFnSync, h1, OPRFState.toStatus, toIdealFnCore, hp,
        Bool.false_eq_true, ↓reduceIte, runWith_norm, Option.map_none]

private theorem simSyncBlinded_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (c : OPRFSimCore F) (f : OPRFState F.Desc) (hc : CoreInv F d c)
    {c₁ : OPRFSimCore F} {f₁ : OPRFState F.Desc}
    (h : (c₁, f₁) ∈ (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simSyncBlinded F C f.toStatus c) f).support) :
    CoreInv F d c₁ ∧ c₁.key = c.key ∧ f₁ = f := by
  unfold simSyncBlinded at h
  by_cases h1 : (1 : Fin 2) ∈ C
  · supp_cases h [h1, runWith_norm]
    exact ⟨hc, rfl, rfl⟩
  · simp only [h1, ↓reduceIte] at h
    split_ifs at h
    · cases hb : c.simBlinded with
      | some _ =>
        supp_cases h [hb, runWith_norm]
        exact ⟨hc, rfl, rfl⟩
      | none =>
        supp_cases h [hb, runWith_norm] with ⟨⟨r, w⟩, -, rfl, rfl⟩
        rcases hc with ⟨hcd, hh1, -⟩
        refine ⟨⟨hcd, hh1, fun sc msg heq => ?_⟩, rfl, rfl⟩
        cases heq
        subst hcd
        exact ⟨r, rfl⟩
    · supp_cases h [runWith_norm]
      exact ⟨⟨hc.1, hc.2.1, fun _ _ heq => by cases heq⟩, rfl, rfl⟩

private theorem simEnsureH1_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x : List Bool) (c : OPRFSimCore F) (f : OPRFState F.Desc) (hc : CoreInv F d c)
    {sc : UnitScalar} {c₁ : OPRFSimCore F} {f₁ : OPRFState F.Desc}
    (h : ((sc, c₁), f₁) ∈ (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simEnsureH1 F x c) f).support) :
    (∃ t : (ZMod (F.order d))ˣ, sc = .ofUnit t) ∧ CoreInv F d c₁ ∧ c₁.key = c.key ∧ f₁ = f := by
  rcases hc with ⟨hcd, hh1, hsb⟩
  unfold simEnsureH1 at h
  cases hl : c.h1Trapdoor.lookup x with
  | some sc₀ =>
    supp_cases h [hl, runWith_norm]
    exact ⟨hh1 x sc hl, ⟨hcd, hh1, hsb⟩, rfl, rfl⟩
  | none =>
    supp_cases h [hl, runWith_norm] with ⟨⟨t, _⟩, -, ⟨rfl, rfl⟩, rfl⟩
    subst hcd
    refine ⟨⟨t, rfl⟩, ⟨rfl, fun x' sc' hlu => ?_, hsb⟩, rfl, rfl⟩
    rw [List.lookup_cons] at hlu
    by_cases hx : (x' == x) = true
    · rw [hx] at hlu
      cases hlu
      exact ⟨t, rfl⟩
    · simp only [Bool.not_eq_true] at hx
      rw [hx] at hlu
      exact hh1 x' sc' hlu

open Classical in
private theorem runWith_simEnsureH1 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x : List Bool) (c : OPRFSimCore F) (f : OPRFState F.Desc) (hcd : c.desc = d) :
    (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C) (simEnsureH1 F x c) f).map
        (fun r => (decodeUnit F d r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      (stepH1Fn F d x (toIdealFnCore F d c f).h1).map fun (t, h1') =>
        (t, { toIdealFnCore F d c f with h1 := h1' }) := by
  subst hcd
  unfold simEnsureH1 stepH1Fn
  cases hlk : c.h1Trapdoor.lookup x with
  | some sc =>
    simp only [RandomOracle.answer, toIdealFnCore, RandomOracle.ofList, hlk, Option.map_some,
      ProbOracleComp.runWith_pure, PMF.pure_map]
  | none =>
    rw [RandomOracle.answer_of_none _ _ x (by simp [toIdealFnCore, RandomOracle.ofList, hlk])]
    simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, sampleUnitElem,
      ProbComp.eval_uniform, pmf_norm]
    congr 1
    funext t
    simp only [decodeUnit_ofUnit, toIdealFnCore, RandomOracle.ofList_cons]
    congr 1
    refine Prod.ext rfl ?_
    simp only [IdealFnState.mk.injEq, true_and, and_true]
    funext x'
    by_cases hx : x' = x
    · subst hx
      simp [Function.update, decodeUnit_ofUnit]
    · simp [Function.update_of_ne hx]

open Classical in
private theorem runWith_simSampleH2 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x u : List Bool) (c : OPRFSimCore F) (f : OPRFState F.Desc) :
    (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simSampleH2 F outBits κ x u c) f).map (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnSampleH2 F outBits κ d x u (toIdealFnCore F d c f) := by
  unfold simSampleH2 idealFnSampleH2
  simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, pmf_norm]
  congr 1
  funext y
  simp [toIdealFnCore, RandomOracle.ofList_cons]

open Classical in
private theorem runWith_simHandleRO_c0 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x u : List Bool) (c : OPRFSimCore F) (f : OPRFState F.Desc)
    (hsec : f.secParam = κ) (hc : CoreInv F d c)
    (hsc : f.serverCorrupt = decide ((0 : Fin 2) ∈ C))
    (hlk : c.h2Cache.lookup (x, u) = none) (h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) :
    (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C (.hashOut x u) c) f).map
        (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnROStep F outBits κ C d (c.key : ZMod (F.order d)) (.hashOut x u)
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  simp only [idealFnROStep, toIdealFnCore, RandomOracle.ofList, hlk, h01, not_false_eq_true,
    and_self, ↓reduceIte]
  by_cases he : F.isElem (c.desc, u) = true
  · rw [simHandleRO_hashOut_corruptServer F outBits κ h01 hlk he]
    simp only [he, ↓reduceIte, ProbOracleComp.runWith_bind]
    have hsc' : f.serverCorrupt = true := by rw [hsc]; exact decide_eq_true h01.1
    have hstep := runWith_simEnsureH1 F gen outBits κ C c.desc x c f rfl
    trans ((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
        (simEnsureH1 F x c) f).map
          (fun r => (decodeUnit F c.desc r.1.1, toIdealFnCore F c.desc r.1.2 r.2))).bind
        fun ⟨t, s₁⟩ =>
          (stepTableFn outBits κ (some (unblindWord F c.desc (.ofUnit t) u), x) s₁.table).map
            fun (y, tab') => (.digest y, { s₁ with
              table := tab', h2 := Function.update s₁.h2 (x, u) (some y) })
    · rw [PMF.map_bind, PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨sc, c₁⟩, f₁⟩ hmem => ?_
      obtain ⟨⟨t, rfl⟩, -, -, hf1⟩ := simEnsureH1_keep F gen outBits κ C c.desc x c f hc hmem
      subst hf1
      uc_norm [Function.comp_apply, decodeUnit_ofUnit, runWith_norm, foprfNetHandler_inr,
        foprfOnBackdoor, hsc', ↓reduceIte]
      have htab := evalTable_map_ofList outBits κ
        (some (unblindWord F c.desc (.ofUnit t) u), x) f₁ hsec
      dsimp only [toIdealFnCore]
      rw [← htab, PMF.map_comp, ← PMF.bind_pure_comp]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ hm => ?_
      rcases evalTable_mem_support outBits _ f₁ hm with ⟨_, rfl⟩
      simp only [Function.comp_apply, RandomOracle.ofList_cons]
      rfl
    · rw [hstep, PMF.bind_map]
      rfl
  · have hnf : F.isElem (c.desc, u) = false := Bool.eq_false_iff.mpr he
    rw [simHandleRO_hashOut_corruptServer_notElem F outBits κ h01 hlk hnf]
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    simpa only [simSampleH2, toIdealFnCore, RandomOracle.ofList] using
      runWith_simSampleH2 F gen outBits κ C c.desc x u c f

open Classical in
private theorem runWith_simHandleRO_c1_hit (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x u : List Bool) (c : OPRFSimCore F) (f : OPRFState F.Desc)
    (cont : OPRFIdealNetR F → SimProg F (OPRFROValue × OPRFSimCore F))
    (hcont : ∀ y, cont (.inl (some (.value y))) =
      pure (.digest y, { c with h2Cache := ((x, u), y) :: c.h2Cache }))
    (hsec : f.secParam = κ) (h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C)
    (hsc' : f.serverCorrupt = false) (hcc' : f.clientCorrupt = true)
    (hlt : f.used < f.allowed) :
    (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (queryNet (NetQ := OPRFIdealNetQ) (NetR := OPRFIdealNetR F) (.inl (1, .eval x)) >>= cont)
      f).map (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      (stepTableFn outBits κ (none, x) (RandomOracle.ofList f.table)).map fun (y, tab') =>
        (.digest y, { toIdealFnCore F d c f with
          used := f.used + 1, table := tab',
          h2 := Function.update (RandomOracle.ofList c.h2Cache) (x, u) (some y) }) := by
  uc_norm [runWith_norm, foprfNetHandler_inl_of_mem F gen outBits κ C h10.2, foprfOnInput,
    Fin.one_eq_zero_iff, Nat.reduceEqDiff, hcc', hsc', Bool.not_false, true_and, hlt, ↓reduceIte,
    hcont]
  have htab := evalTable_map_ofList outBits κ (none, x)
    { f with serverCorrupt := false, clientCorrupt := true, used := f.used + 1 } hsec
  rw [← htab, PMF.map_comp]
  refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨_, _⟩ hm => ?_
  rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩
  simp only [Function.comp_apply, toIdealFnCore, RandomOracle.ofList_cons]

open Classical in
private theorem runWith_simHandleRO_c1 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x u : List Bool) (c : OPRFSimCore F) (f : OPRFState F.Desc)
    (hsec : f.secParam = κ) (hc : CoreInv F d c)
    (hsc : f.serverCorrupt = decide ((0 : Fin 2) ∈ C))
    (hcc : f.clientCorrupt = decide ((1 : Fin 2) ∈ C))
    (hlk : c.h2Cache.lookup (x, u) = none) (h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C) :
    (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C (.hashOut x u) c) f).map
        (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnROStep F outBits κ C d (c.key : ZMod (F.order d)) (.hashOut x u)
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  rw [simHandleRO_hashOut_corruptClient F outBits κ h10 hlk]
  simp only [idealFnROStep, toIdealFnCore, RandomOracle.ofList, hlk, h10, false_and,
    not_false_eq_true, and_self, ↓reduceIte, ProbOracleComp.runWith_bind]
  have hsc' : f.serverCorrupt = false := by rw [hsc]; exact decide_eq_false h10.1
  have hcc' : f.clientCorrupt = true := by rw [hcc]; exact decide_eq_true h10.2
  have hstep := runWith_simEnsureH1 F gen outBits κ C c.desc x c f rfl
  trans ((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simEnsureH1 F x c) f).map
        (fun r => (decodeUnit F c.desc r.1.1, toIdealFnCore F c.desc r.1.2 r.2))).bind
      fun ⟨t, s₁⟩ =>
        if u == F.encode c.desc (((c.key : ZMod (F.order c.desc)) * t) • F.generator c.desc) then
          if s₁.used < s₁.allowed then
            (stepTableFn outBits κ (none, x) s₁.table).map fun (y, tab') =>
              (.digest y, { s₁ with
                used := s₁.used + 1, table := tab',
                h2 := Function.update s₁.h2 (x, u) (some y) })
          else idealFnSampleH2 F outBits κ c.desc x u s₁
        else idealFnSampleH2 F outBits κ c.desc x u s₁
  · rw [PMF.map_bind, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨sc, c₁⟩, f₁⟩ hmem => ?_
    obtain ⟨⟨t, rfl⟩, -, hkey1, hf1⟩ := simEnsureH1_keep F gen outBits κ C c.desc x c f hc hmem
    subst hf1
    have htarg : F.smul (c.desc, c.key, blindWord F c.desc (.ofUnit t)
        (F.encode c.desc (F.generator c.desc))) =
        F.encode c.desc (((c.key : ZMod (F.order c.desc)) * t) • F.generator c.desc) := by
      rw [blindWord_ofUnit_encode, F.smul_encode, Units.smul_def, smul_smul]
    simp only [Function.comp_apply, decodeUnit_ofUnit, hkey1, htarg]
    by_cases hu : (u == F.encode c.desc
        (((c.key : ZMod (F.order c.desc)) * t) • F.generator c.desc)) = true
    · simp only [hu, ↓reduceIte]
      by_cases hlt : f₁.used < f₁.allowed
      · simpa only [toIdealFnCore, hkey1, hlt, ↓reduceIte, RandomOracle.ofList] using
          runWith_simHandleRO_c1_hit F gen outBits κ C c.desc x u c₁ f₁ _
            (fun y => by simp [hkey1]) hsec h10 hsc' hcc' hlt
      · uc_norm [runWith_norm, foprfNetHandler_inl_of_mem F gen outBits κ C h10.2, foprfOnInput,
          Fin.one_eq_zero_iff, Nat.reduceEqDiff, hcc', hsc', Bool.not_false, true_and,
          toIdealFnCore, hlt, ↓reduceIte, idealFnSampleH2, RandomOracle.ofList_cons, hkey1]
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      simpa only [simSampleH2, hkey1, toIdealFnCore, RandomOracle.ofList] using
        runWith_simSampleH2 F gen outBits κ C c.desc x u c₁ f₁
  · rw [hstep, PMF.bind_map]
    rfl

open Classical in
private theorem runWith_simHandleRO_hashGroup (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (d' : F.Desc) (x : List Bool) (c : OPRFSimCore F) (f : OPRFState F.Desc) (hc : CoreInv F d c) :
    (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C (.hashGroup d' x) c) f).map
        (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnROStep F outBits κ C d (c.key : ZMod (F.order d)) (.hashGroup d' x)
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  rw [simHandleRO_hashGroup]
  dsimp only [idealFnROStep]
  by_cases hdd : F.encDesc d' == F.encDesc c.desc
  · simp only [hdd, ↓reduceIte, ProbOracleComp.runWith_bind]
    have hstep := runWith_simEnsureH1 F gen outBits κ C c.desc x c f rfl
    trans ((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
        (simEnsureH1 F x c) f).map
          (fun r => (decodeUnit F c.desc r.1.1, toIdealFnCore F c.desc r.1.2 r.2))).map
        fun (t, s₁) => (.groupElem (F.encode c.desc (t • F.generator c.desc)), s₁)
    · rw [PMF.map_bind, PMF.map_comp, ← PMF.bind_pure_comp]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨sc, c₁⟩, f₁⟩ hmem => ?_
      obtain ⟨⟨t, rfl⟩, -, -, -⟩ := simEnsureH1_keep F gen outBits κ C c.desc x c f hc hmem
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Function.comp_apply,
        blindWord_ofUnit_encode, decodeUnit_ofUnit]
    · rw [hstep, PMF.map_comp]
      rfl
  · simp only [hdd, Bool.false_eq_true, ↓reduceIte, stepH1OtherFn]
    cases hlk : c.h1Other.lookup (.hashGroup d' x) with
    | some w =>
      rw [@RandomOracle.answer_of_some (OPRFROQuery F) _ _ _ _ (.hashGroup d' x) w hlk,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_map]
    | none =>
      rw [@RandomOracle.answer_of_none (OPRFROQuery F) _ _ _ _ (.hashGroup d' x) hlk]
      simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, pmf_norm]
      congr 1
      funext ⟨_, w⟩
      simp [toIdealFnCore, RandomOracle.ofList_cons]

open Classical in
private theorem runWith_simHandleRO (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : OPRFROQuery F) (c : OPRFSimCore F) (f : OPRFState F.Desc)
    (hsec : f.secParam = κ) (hc : CoreInv F d c)
    (hsc : f.serverCorrupt = decide ((0 : Fin 2) ∈ C))
    (hcc : f.clientCorrupt = decide ((1 : Fin 2) ∈ C)) :
    (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C roQ c) f).map
        (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnROStep F outBits κ C d (c.key : ZMod (F.order d)) roQ (toIdealFnCore F d c f) := by
  cases roQ with
  | hashGroup d' x =>
    exact runWith_simHandleRO_hashGroup F gen outBits κ C d d' x c f hc
  | hashOut x u =>
    cases hlk : c.h2Cache.lookup (x, u) with
    | some y =>
      rw [simHandleRO_hashOut_of_some F outBits κ C hlk]
      simp only [idealFnROStep, toIdealFnCore, RandomOracle.ofList, hlk,
        ProbOracleComp.runWith_pure, PMF.pure_map]
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · exact runWith_simHandleRO_c0 F gen outBits κ C d x u c f hsec hc hsc hlk h01
      · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · exact runWith_simHandleRO_c1 F gen outBits κ C d x u c f hsec hc hsc hcc hlk h10
        · rw [simHandleRO_hashOut_fresh F outBits κ h01 h10 hlk]
          simp only [idealFnROStep, toIdealFnCore, RandomOracle.ofList, hlk, h01, h10, ↓reduceIte]
          simpa only [simSampleH2, toIdealFnCore, RandomOracle.ofList] using
            runWith_simSampleH2 F gen outBits κ C d x u c f

private theorem runWith_simHandleNet_deliver (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (b : List Bool) (c : OPRFSimCore F) (f : OPRFState F.Desc)
    (hsec : f.secParam = κ) (hc : CoreInv F d c)
    (hsc : f.serverCorrupt = decide ((0 : Fin 2) ∈ C)) :
    (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simHandleNet F C f.toStatus (.deliverToClient b) c) f).map
        (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnNetStep F outBits κ C d (c.key : ZMod (F.order d)) (.deliverToClient b)
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  cases hb : c.simBlinded with
  | none => simp [simHandleNet, idealFnNetStep, toIdealFnCore, hb]
  | some p =>
    rcases p with ⟨sc, msg⟩
    obtain ⟨r, rfl⟩ := hc.2.2 sc msg hb
    by_cases hcond : allowDeliverToClient F C c.desc c.simResp b = true
    · simp only [simHandleNet, idealFnNetStep, hb, hcond, ↓reduceIte, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, foprfNetHandler_inr, foprfOnBackdoor, toIdealFnCore,
        Option.map_some, decodeUnit_ofUnit]
      cases hp : f.pending with
      | none => simp [hp, ProbOracleComp.runWith_pure]
      | some inp =>
        by_cases h0 : (0 : Fin 2) ∈ C
        · have hsc' : f.serverCorrupt = true := by rw [hsc]; exact decide_eq_true h0
          uc_norm [h0, hsc', ↓reduceIte, Option.getD_some, runWith_norm]
          have htab := evalTable_map_ofList outBits κ
            (some (unblindWord F c.desc (.ofUnit r) b), inp)
            { f with serverCorrupt := true, pending := none } hsec
          rw [← htab, PMF.map_comp]
          refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨_, _⟩ hm => ?_
          rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩
          rfl
        · have hsc' : f.serverCorrupt = false := by rw [hsc]; exact decide_eq_false h0
          simp only [h0, hsc', Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : f.used < f.allowed
          · uc_norm [hlt, ↓reduceIte, runWith_norm]
            have htab := evalTable_map_ofList outBits κ (none, inp)
              { f with serverCorrupt := false, pending := none, used := f.used + 1 } hsec
            rw [← htab, PMF.map_comp]
            refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨_, _⟩ hm => ?_
            rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩
            rfl
          · simp [hp, hlt, ProbOracleComp.runWith_pure]
    · simp only [simHandleNet, idealFnNetStep, toIdealFnCore, hb, hcond, Bool.false_eq_true,
        ↓reduceIte, Option.map_some, decodeUnit_ofUnit, ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem runWith_simHandleNet (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (netQ : OPRFNetQ) (c : OPRFSimCore F) (f : OPRFState F.Desc)
    (hsec : f.secParam = κ) (hc : CoreInv F d c)
    (hsc : f.serverCorrupt = decide ((0 : Fin 2) ∈ C)) :
    (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simHandleNet F C f.toStatus netQ c) f).map
        (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnNetStep F outBits κ C d (c.key : ZMod (F.order d)) netQ (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  cases netQ with
  | readParams | readResponse =>
    simp [simHandleNet, idealFnNetStep, toIdealFnCore]
  | readBlinded =>
    simp [simHandleNet, idealFnNetStep, toIdealFnCore, Option.map_map, Function.comp_def]
  | deliverToServer a =>
    have hmap : Option.map (fun b : IdealBlinded F c.desc => b.blindedMsg)
        (Option.map (fun p =>
          ({ blind := decodeUnit F c.desc p.1, blindedMsg := p.2 } : IdealBlinded F c.desc))
          c.simBlinded) = Option.map Prod.snd c.simBlinded := by
      cases c.simBlinded <;> rfl
    simp only [simHandleNet, idealFnNetStep, toIdealFnCore, OPRFState.toStatus, hmap]
    by_cases hcond : allowDeliverToServer F C c.desc c.serverUsed f.allowed c.simResp
        (Option.map Prod.snd c.simBlinded) a = true
    · have ha : F.isElem (c.desc, a) = true := by
        simp only [allowDeliverToServer, Bool.and_eq_true] at hcond
        exact hcond.2
      simp only [hcond, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map, ZMod.val_natCast,
        smul_mod_order F c.desc c.key a ha]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
  | deliverToClient b =>
    exact runWith_simHandleNet_deliver F gen outBits κ C c.desc b c f hsec hc hsc

private theorem simSampleH2_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x u : List Bool) (c : OPRFSimCore F) (f : OPRFState F.Desc)
    (hc : CoreInv F d c) (hf : FStateInv F κ C d f)
    {v : OPRFROValue} {c' : OPRFSimCore F} {f' : OPRFState F.Desc}
    (h : ((v, c'), f') ∈ (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simSampleH2 F outBits κ x u c) f).support) :
    CoreInv F d c' ∧ c'.key = c.key ∧ FStateInv F κ C d f' := by
  supp_cases h [simSampleH2, runWith_norm]
  exact ⟨hc, rfl, hf⟩

private theorem simHandleRO_hashOut_corruptServer_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x u : List Bool) (c : OPRFSimCore F) (f : OPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hc : CoreInv F d c)
    (hlk : c.h2Cache.lookup (x, u) = none) (h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C)
    {v : OPRFROValue} {c' : OPRFSimCore F} {f' : OPRFState F.Desc}
    (h : ((v, c'), f') ∈ (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C (.hashOut x u) c) f).support) :
    CoreInv F d c' ∧ c'.key = c.key ∧ FStateInv F κ C d f' := by
  by_cases he : F.isElem (c.desc, u) = true
  · supp_cases h [simHandleRO_hashOut_corruptServer F outBits κ h01 hlk he, runWith_norm,
        foprfNetHandler_inr]
      with ⟨⟨⟨_, c₁⟩, f₁⟩, hm₁, ⟨r, f₂⟩, ⟨⟨r₀, f₂'⟩, hbk', rfl, rfl⟩, hm₃⟩
    obtain ⟨-, hc₁, hk₁, hf1⟩ := simEnsureH1_keep F gen outBits κ C d x c f hc hm₁
    subst hf1
    have hf₂ := foprfOnBackdoor_fstate_inv F outBits κ C d _ f₁ hf hbk'
    cases r₀ with
    | status _ =>
      simpa only [simSampleH2, hk₁] using
        simSampleH2_keep F gen outBits κ C d x u c₁ f₂' hc₁ hf₂ hm₃
    | evalResult opt =>
      cases opt with
      | none =>
        simpa only [simSampleH2, hk₁] using
          simSampleH2_keep F gen outBits κ C d x u c₁ f₂' hc₁ hf₂ hm₃
      | some _ =>
        supp_cases hm₃ [runWith_norm]
        exact ⟨hc₁, hk₁, hf₂⟩
  · have hnf : F.isElem (c.desc, u) = false := Bool.eq_false_iff.mpr he
    rw [simHandleRO_hashOut_corruptServer_notElem F outBits κ h01 hlk hnf] at h
    simpa only [simSampleH2] using simSampleH2_keep F gen outBits κ C d x u c f hc hf h

private theorem simHandleRO_hashOut_corruptClient_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x u : List Bool) (c : OPRFSimCore F) (f : OPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hc : CoreInv F d c)
    (hlk : c.h2Cache.lookup (x, u) = none) (h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C)
    {v : OPRFROValue} {c' : OPRFSimCore F} {f' : OPRFState F.Desc}
    (h : ((v, c'), f') ∈ (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C (.hashOut x u) c) f).support) :
    CoreInv F d c' ∧ c'.key = c.key ∧ FStateInv F κ C d f' := by
  supp_cases h [simHandleRO_hashOut_corruptClient F outBits κ h10 hlk, runWith_norm]
    with ⟨⟨⟨_, c₁⟩, f₁⟩, hm₁, hm₂⟩
  obtain ⟨-, hc₁, hk₁, hf1⟩ := simEnsureH1_keep F gen outBits κ C d x c f hc hm₁
  subst hf1
  dsimp only at hm₂
  split_ifs at hm₂
  · supp_cases hm₂ [runWith_norm, foprfNetHandler_inl_of_mem F gen outBits κ C h10.2]
      with ⟨⟨r, f₂⟩, ⟨⟨r₀, f₂'⟩, hin', rfl, rfl⟩, hm₃⟩
    have hf₂ := foprfOnInput_fstate_inv F outBits κ C d 1 (.eval x) f₁ hf hin'
    cases r₀ with
    | none =>
      simpa only [simSampleH2, hk₁] using
        simSampleH2_keep F gen outBits κ C d x u c₁ f₂' hc₁ hf₂ hm₃
    | some o =>
      cases o with
      | params _ =>
        simpa only [simSampleH2, hk₁] using
          simSampleH2_keep F gen outBits κ C d x u c₁ f₂' hc₁ hf₂ hm₃
      | value _ =>
        supp_cases hm₃ [runWith_norm]
        exact ⟨hc₁, hk₁, hf₂⟩
  · simpa only [simSampleH2, hk₁] using simSampleH2_keep F gen outBits κ C d x u c₁ f₁ hc₁ hf hm₂

private theorem simHandleRO_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : OPRFROQuery F) (c : OPRFSimCore F) (f : OPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hc : CoreInv F d c)
    {v : OPRFROValue} {c' : OPRFSimCore F} {f' : OPRFState F.Desc}
    (h : ((v, c'), f') ∈ (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C roQ c) f).support) :
    CoreInv F d c' ∧ c'.key = c.key ∧ FStateInv F κ C d f' := by
  cases roQ with
  | hashOut x u =>
    cases hlk : c.h2Cache.lookup (x, u) with
    | some _ =>
      supp_cases h [simHandleRO_hashOut_of_some F outBits κ C hlk, runWith_norm]
      exact ⟨hc, rfl, hf⟩
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · exact simHandleRO_hashOut_corruptServer_keep F gen outBits κ C d x u c f hf hc hlk h01 h
      · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · exact simHandleRO_hashOut_corruptClient_keep F gen outBits κ C d x u c f hf hc hlk h10 h
        · rw [simHandleRO_hashOut_fresh F outBits κ h01 h10 hlk] at h
          simpa only [simSampleH2] using simSampleH2_keep F gen outBits κ C d x u c f hc hf h
  | hashGroup d' x =>
    rw [simHandleRO_hashGroup] at h
    split_ifs at h
    · supp_cases h [runWith_norm] with ⟨⟨⟨_, c₁⟩, f₁⟩, hm, ⟨-, rfl⟩, rfl⟩
      obtain ⟨-, hc₁, hk₁, hf1⟩ := simEnsureH1_keep F gen outBits κ C d x c f hc hm
      subst hf1
      exact ⟨hc₁, hk₁, hf⟩
    · dsimp only at h
      cases hlk : c.h1Other.lookup (.hashGroup d' x) <;>
        · supp_cases h [hlk, runWith_norm]
          exact ⟨hc, rfl, hf⟩

private theorem simHandleNet_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (netQ : OPRFNetQ) (c : OPRFSimCore F) (f : OPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hc : CoreInv F d c)
    {r : OPRFNetR F.Desc} {c' : OPRFSimCore F} {f' : OPRFState F.Desc}
    (h : ((r, c'), f') ∈ (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simHandleNet F C f.toStatus netQ c) f).support) :
    CoreInv F d c' ∧ c'.key = c.key ∧ FStateInv F κ C d f' := by
  unfold simHandleNet at h
  cases netQ with
  | readParams | readBlinded | readResponse =>
    supp_cases h [runWith_norm]
    exact ⟨hc, rfl, hf⟩
  | deliverToServer _ =>
    dsimp only at h
    split_ifs at h <;>
      · supp_cases h [runWith_norm]
        exact ⟨hc, rfl, hf⟩
  | deliverToClient b =>
    dsimp only at h
    cases hb : c.simBlinded with
    | none =>
      supp_cases h [hb, runWith_norm]
      exact ⟨hc, rfl, hf⟩
    | some _ =>
      rw [hb] at h
      dsimp only at h
      by_cases hcond : allowDeliverToClient F C c.desc c.simResp b = true
      · supp_cases h [hcond, runWith_norm, foprfNetHandler_inr]
          with ⟨⟨_, f₃⟩, ⟨⟨_, f₃'⟩, hbk', -, rfl⟩, ⟨-, rfl⟩, rfl⟩
        exact ⟨⟨hc.1, hc.2.1, fun _ _ heq => by cases heq⟩, rfl,
          foprfOnBackdoor_fstate_inv F outBits κ C d _ f hf hbk'⟩
      · supp_cases h [hcond, Bool.false_eq_true, runWith_norm]
        exact ⟨hc, rfl, hf⟩

private theorem ideal_step_core_inner {R : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (kSim : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (R × OPRFSimCore F))
    (kFn : ZMod (F.order d) → IdealFnState F d → PMF (R × IdealFnState F d))
    (hkStep : ∀ (c : OPRFSimCore F) (f : OPRFState F.Desc), CoreInv F d c →
      FStateInv F κ C d f →
      (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C) (kSim f.toStatus c) f).map
        (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
        kFn (c.key : ZMod (F.order d)) (toIdealFnCore F d c f))
    (hkKey : ∀ (c : OPRFSimCore F) (f : OPRFState F.Desc), CoreInv F d c →
      FStateInv F κ C d f →
      ∀ r ∈ (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
          (kSim f.toStatus c) f).support,
        r.1.2.key = c.key)
    (sim : OPRFSimState F) (f : OPRFState F.Desc) (hfInv : FStateInv F κ C d f)
    (c : OPRFSimCore F) (hc : CoreInv F d c) :
    ((idealFnSync F C d (toIdealFnCore F d c f)).bind fun s₁ =>
        (kFn (c.key : ZMod (F.order d)) s₁).map fun r =>
          (r.1, ((c.key : ZMod (F.order d)), r.2))) =
      ((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
        (do let c₁ ← simSyncBlinded F C f.toStatus c
            let (r, c₂) ← kSim f.toStatus c₁
            return (r, { sim with core := some c₂ })) f).bind fun y =>
        (idealKernel F d (y.1.2, y.2)).map fun s₁ => (y.1.1, s₁)) := by
  rw [← runWith_simSyncBlinded F gen outBits κ C d c f hc.1, PMF.bind_map]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨c₁, f₁⟩ hm₁ => ?_
  obtain ⟨hc₁, hk₁, hf1⟩ := simSyncBlinded_keep F gen outBits κ C d c f hc hm₁
  subst hf1
  dsimp only [Function.comp_apply]
  rw [← hk₁, ← hkStep c₁ f₁ hc₁ hfInv, PMF.map_comp, ← PMF.bind_pure_comp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨r, c₂⟩, f₂⟩ hm₂ => ?_
  have hk₂ := hkKey c₁ f₁ hc₁ hfInv _ hm₂
  dsimp only at hk₂
  simp only [idealKernel, PMF.pure_map, Function.comp_apply, hk₂]

private theorem ideal_step_withCore {R : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (fallback : R)
    (kSim : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (R × OPRFSimCore F))
    (kFn : ZMod (F.order d) → IdealFnState F d → PMF (R × IdealFnState F d))
    (hkStep : ∀ (c : OPRFSimCore F) (f : OPRFState F.Desc), CoreInv F d c →
      FStateInv F κ C d f →
      (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C) (kSim f.toStatus c) f).map
        (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
        kFn (c.key : ZMod (F.order d)) (toIdealFnCore F d c f))
    (hkKey : ∀ (c : OPRFSimCore F) (f : OPRFState F.Desc), CoreInv F d c →
      FStateInv F κ C d f →
      ∀ r ∈ (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
          (kSim f.toStatus c) f).support,
        r.1.2.key = c.key)
    (sim : OPRFSimState F) (f : OPRFState F.Desc) (hst : IdealInv F κ C d (sim, f)) :
    (idealKernel F d (sim, f)).bind (fun (k, s) =>
      ((idealFnSync F C d s).bind fun s₁ => (kFn k s₁).map fun r => (r.1, (k, r.2)))) =
    ((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simWithCore F C fallback kSim sim) f).map (Equiv.prodAssoc _ _ _)).bind fun y =>
        (idealKernel F d y.2).map fun s₁ => (y.1, s₁) := by
  rcases sim with ⟨sec, core⟩
  obtain ⟨-, hfInv, hcore⟩ := hst
  rcases hfInv with ⟨hsec, hpar, hsc, hcc⟩
  subst hpar
  have hfInv' : FStateInv F κ C f.param f := ⟨hsec, rfl, hsc, hcc⟩
  rw [runWith_simWithCore, PMF.bind_map]
  cases hc : core with
  | some c =>
    simp only [idealKernel, simInitCore, PMF.pure_bind]
    exact ideal_step_core_inner F gen outBits κ C f.param kSim kFn hkStep hkKey
      ⟨sec, core⟩ f hfInv' c (hcore c hc)
  | none =>
    subst hc
    simp only [idealKernel, simInitCore, bind_assoc, ProbOracleComp.runWith_sample_bind,
      ProbComp.eval_uniform, pmf_norm]
    congr 1
    funext k
    have hci : CoreInv F f.param { desc := f.toStatus.param, key := k.val } := by
      refine ⟨rfl, ?_, ?_⟩ <;> (intro _ _ h; cases h)
    have h0 : toIdealFnCore F f.param { desc := f.toStatus.param, key := k.val } f =
        toIdealFnNone F f.param f := rfl
    have hkval : (({ desc := f.toStatus.param, key := k.val } : OPRFSimCore F).key :
        ZMod (F.order f.param)) = k := ZMod.natCast_zmod_val k
    have hmain := ideal_step_core_inner F gen outBits κ C f.param kSim kFn hkStep hkKey
      ⟨sec, none⟩ f hfInv' { desc := f.toStatus.param, key := k.val } hci
    simp only [h0, hkval, idealKernel, pure_bind, Equiv.prodAssoc_apply] at hmain ⊢
    convert hmain; rfl

private theorem idealFnHandler_inl_comm (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) {i : Fin 2} (hi : i ∉ C) (x : OPRFInput)
    (f : OPRFState F.Desc) (hsec : f.secParam = κ) (hpar : f.param = d)
    (hcc : f.clientCorrupt = decide ((1 : Fin 2) ∈ C))
    (k : ZMod (F.order d)) (c? : Option (OPRFSimCore F)) :
    (idealFnHandler F outBits κ C d k (.inl (i, x))
      (match c? with | none => toIdealFnNone F d f | some c => toIdealFnCore F d c f)).map
        (fun r => (r.1, (k, r.2))) =
      (foprfOnInput outBits i x f).eval.map fun r =>
        (r.1, (k, match c? with
          | none => toIdealFnNone F d r.2
          | some c => toIdealFnCore F d c r.2)) := by
  by_cases h0 : i = 0
  · subst h0
    cases x with
    | params | allow | eval _ | poll =>
      cases c? <;> simp [idealFnHandler, foprfOnInput, hi, hpar, toIdealFnNone, toIdealFnCore]
    | serverEval inp =>
      simp only [idealFnHandler, foprfOnInput, hi, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      have htab := evalTable_map_ofList outBits κ (none, inp) f hsec
      cases c? <;> (
        dsimp only [toIdealFnNone, toIdealFnCore]
        rw [← htab, PMF.map_comp, PMF.map_comp, ← PMF.bind_pure_comp]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ hm => ?_
        rcases evalTable_mem_support outBits _ f hm with ⟨_, rfl⟩
        rfl)
  · have h1 : i = 1 := by omega
    subst h1
    have hcc' : f.clientCorrupt = false := by rw [hcc]; exact decide_eq_false hi
    cases x with
    | params | serverEval _ | allow | poll =>
      cases c? <;>
        simp [idealFnHandler, foprfOnInput, h0, hi, hpar, toIdealFnNone, toIdealFnCore]
    | eval inp =>
      cases hp : f.pending <;> cases c? <;>
        simp [idealFnHandler, foprfOnInput, h0, hi, hcc', hp, toIdealFnNone, toIdealFnCore]

private theorem ideal_step_inl (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (i : Fin 2) (x : OPRFInput)
    (sim : OPRFSimState F) (f : OPRFState F.Desc) (hst : IdealInv F κ C d (sim, f)) :
    (idealKernel F d (sim, f)).bind (fun st =>
      idealFnKeyHandler F outBits κ C d (.inl (i, x)) st) =
    (oprfIdealHandler F gen outBits κ C (.inl (i, x)) (sim, f)).bind fun y =>
      (idealKernel F d y.2).map fun s₁ => (y.1, s₁) := by
  obtain ⟨-, ⟨hsec, hpar, -, hcc⟩, -⟩ := hst
  by_cases hi : i ∈ C
  · uc_norm [oprfIdealHandler_inl_of_mem F gen outBits κ C hi, idealFnKeyHandler, idealFnHandler,
      hi, ↓reduceIte]
  · rw [oprfIdealHandler_inl_of_notMem F gen outBits κ C hi, PMF.bind_map]
    cases hc : sim.core with
    | none =>
      simp only [idealKernel, hc, PMF.bind_map, idealFnKeyHandler, Function.comp_def, PMF.map_comp]
      trans (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
        (foprfOnInput outBits i x f).eval.map fun r => (r.1, (k, toIdealFnNone F d r.2))
      · congr 1
        funext k
        exact idealFnHandler_inl_comm F outBits κ C d hi x f hsec hpar hcc k none
      · simp only [← PMF.bind_pure_comp, Function.comp_def]
        exact PMF.bind_comm _ _ _
    | some c =>
      simp only [idealKernel, hc, PMF.pure_bind, idealFnKeyHandler, Function.comp_def,
        PMF.pure_map]
      rw [← PMF.bind_pure_comp]
      exact idealFnHandler_inl_comm F outBits κ C d hi x f hsec hpar hcc
        (c.key : ZMod (F.order d)) (some c)

private theorem ideal_keep_core {R : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (fallback : R) (kSim : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (R × OPRFSimCore F))
    (hk : ∀ c f₁, CoreInv F d c → FStateInv F κ C d f₁ →
      ∀ r ∈ (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
          (kSim f₁.toStatus c) f₁).support,
        CoreInv F d r.1.2 ∧ FStateInv F κ C d r.2)
    (sim : OPRFSimState F) (f : OPRFState F.Desc) (hst : IdealInv F κ C d (sim, f))
    (w : R × (OPRFSimState F × OPRFState F.Desc))
    (hw : w ∈ ((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simWithCore F C fallback kSim sim) f).map (Equiv.prodAssoc _ _ _)).support) :
    IdealInv F κ C d w.2 := by
  obtain ⟨hsecS, hfInv, hcore⟩ := hst
  supp_cases hw [runWith_simWithCore, runWith_norm]
    with ⟨⟨⟨_, sim'⟩, f'⟩, ⟨⟨c₀, f₀⟩, hc₀, ⟨c₁, f₁⟩, hc₁, ⟨⟨_, c₂⟩, f₂⟩, hc₂, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  have ⟨hci₀, hf₀⟩ : CoreInv F d c₀ ∧ f₀ = f := by
    cases hsc0 : sim.core with
    | some c =>
      supp_cases hc₀ [simInitCore, hsc0, runWith_norm]
      exact ⟨hcore c₀ hsc0, rfl⟩
    | none =>
      supp_cases hc₀ [simInitCore, hsc0, runWith_norm]
      refine ⟨⟨hfInv.2.1, ?_, ?_⟩, rfl⟩ <;> (intro _ _ h; cases h)
  subst hf₀
  obtain ⟨hci₁, -, hf1⟩ := simSyncBlinded_keep F gen outBits κ C d c₀ f₀ hci₀ hc₁
  subst hf1
  obtain ⟨hci₂, hf₂⟩ := hk c₁ f₁ hci₁ hfInv _ hc₂
  exact ⟨hsecS, hf₂, fun _ h => by cases h; exact hci₂⟩

private theorem ideal_keep_ro {R : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : OPRFROQuery F) (fb : R) (wrap : OPRFROValue → R)
    (sim : OPRFSimState F) (f : OPRFState F.Desc) (hst : IdealInv F κ C d (sim, f))
    (y : R × (OPRFSimState F × OPRFState F.Desc))
    (hy : y ∈ ((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simWithCore F C fb (fun _ c => do
        let (v, c') ← simHandleRO F outBits sim.secParam C roQ c
        return (wrap v, c')) sim) f).map (Equiv.prodAssoc _ _ _)).support) :
    IdealInv F κ C d y.2 := by
  refine ideal_keep_core F gen outBits κ C d fb _ (fun c f₁ hc₁ hf₁ r hr => ?_) sim f hst y hy
  supp_cases hr [runWith_norm] with ⟨⟨⟨_, c₂⟩, f₂⟩, hm, rfl⟩
  rw [hst.1] at hm
  obtain ⟨hc₂, -, hf₂⟩ := simHandleRO_keep F gen outBits κ C d roQ c f₁ hf₁ hc₁ hm
  exact ⟨hc₂, hf₂⟩

private theorem ideal_keep (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (st : OPRFSimState F × OPRFState F.Desc) (hst : IdealInv F κ C d st)
    (y : OPRFExecSpec F q × (OPRFSimState F × OPRFState F.Desc))
    (hy : y ∈ (oprfIdealHandler F gen outBits κ C q st).support) :
    IdealInv F κ C d y.2 := by
  rcases st with ⟨sim, f⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · by_cases hi : i ∈ C
    · supp_cases hy [oprfIdealHandler_inl_of_mem F gen outBits κ C hi]
      exact hst
    · supp_cases hy [oprfIdealHandler_inl_of_notMem F gen outBits κ C hi]
        with ⟨⟨_, f'⟩, hf', rfl⟩
      exact ⟨hst.1, foprfOnInput_fstate_inv F outBits κ C d i x f hst.2.1 hf', hst.2.2⟩
  · supp_cases hy [oprfIdealHandler_inr, oprfSimHandle, runWith_norm]
    exact hst
  · rw [oprfIdealHandler_inr] at hy
    dsimp only [oprfSimHandle] at hy
    refine ideal_keep_core F gen outBits κ C d _ _ (fun c f₁ hc₁ hf₁ r hr => ?_) sim f hst y hy
    supp_cases hr [runWith_norm] with ⟨⟨⟨_, c₂⟩, f₂⟩, hm, rfl⟩
    obtain ⟨hc₂, -, hf₂⟩ := simHandleNet_keep F gen outBits κ C d netQ c f₁ hf₁ hc₁ hm
    exact ⟨hc₂, hf₂⟩
  · rw [oprfIdealHandler_inr] at hy
    dsimp only [oprfSimHandle] at hy
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte] at hy
      exact ideal_keep_ro F gen outBits κ C d roQ (.inr (.inr (.inl none)))
        (fun v => .inr (.inr (.inl (some v)))) sim f hst y hy
    · supp_cases hy [hi, runWith_norm]
      exact hst
  · rw [oprfIdealHandler_inr] at hy
    dsimp only [oprfSimHandle] at hy
    exact ideal_keep_ro F gen outBits κ C d roQ (.inr (.inr (.inr (.digest 0))))
      (fun v => .inr (.inr (.inr v))) sim f hst y hy

private theorem ideal_step_ro (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (roQ : OPRFROQuery F)
    (fallback : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))
    (wrap : OPRFROValue → RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))
    (sim : OPRFSimState F) (f : OPRFState F.Desc) (hst : IdealInv F κ C d (sim, f)) :
    (idealKernel F d (sim, f)).bind (fun (k, s) =>
      ((idealFnSync F C d s).bind fun s₁ =>
        (idealFnROStep F outBits κ C d k roQ s₁).map fun r => (wrap r.1, (k, r.2)))) =
    ((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ C)
      (simWithCore F C fallback (fun _ c => do
        let (v, c') ← simHandleRO F outBits sim.secParam C roQ c
        return (wrap v, c')) sim) f).map (Equiv.prodAssoc _ _ _)).bind fun y =>
        (idealKernel F d y.2).map fun s₁ => (y.1, s₁) := by
  have hsecS : sim.secParam = κ := hst.1
  have hres := ideal_step_withCore F gen outBits κ C d fallback
    (fun _ c => do let (v, c') ← simHandleRO F outBits sim.secParam C roQ c; return (wrap v, c'))
    (fun k s => (idealFnROStep F outBits κ C d k roQ s).map fun r => (wrap r.1, r.2))
    (fun c f₁ hc₁ hf₁ => by
      uc_norm [runWith_norm, hsecS,
        ← runWith_simHandleRO F gen outBits κ C d roQ c f₁ hf₁.1 hc₁ hf₁.2.2.1 hf₁.2.2.2])
    (fun c f₁ hc₁ hf₁ r hr => by
      supp_cases hr [runWith_norm] with ⟨⟨⟨_, c₂⟩, f₂⟩, hm, rfl⟩
      rw [hsecS] at hm
      exact (simHandleRO_keep F gen outBits κ C d roQ c f₁ hf₁ hc₁ hm).2.1)
    sim f hst
  simpa only [PMF.map_comp, Function.comp_def] using hres

private theorem ideal_step (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (st : OPRFSimState F × OPRFState F.Desc) (hst : IdealInv F κ C d st) :
    (idealKernel F d st).bind (fun ks => idealFnKeyHandler F outBits κ C d q ks) =
      (oprfIdealHandler F gen outBits κ C q st).bind fun y =>
        (idealKernel F d y.2).map fun s₁ => (y.1, s₁) := by
  rcases st with ⟨sim, f⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact ideal_step_inl F gen outBits κ C d i x sim f hst
  · uc_norm [oprfIdealHandler_inr, oprfSimHandle, runWith_norm, idealFnKeyHandler, idealFnHandler]
  · rw [oprfIdealHandler_inr]
    dsimp only [oprfSimHandle]
    have hres := ideal_step_withCore F gen outBits κ C d
      ((.inr (.inl .ack) : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)))
      (fun st c => do let (r, c') ← simHandleNet F C st netQ c; return (.inr (.inl r), c'))
      (fun k s => (idealFnNetStep F outBits κ C d k netQ s).map fun r =>
        ((.inr (.inl r.1) : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)), r.2))
      (fun c f₁ hc₁ hf₁ => by
        uc_norm [runWith_norm,
          ← runWith_simHandleNet F gen outBits κ C d netQ c f₁ hf₁.1 hc₁ hf₁.2.2.1])
      (fun c f₁ hc₁ hf₁ r hr => by
        supp_cases hr [runWith_norm] with ⟨⟨⟨_, c₂⟩, f₂⟩, hm, rfl⟩
        exact (simHandleNet_keep F gen outBits κ C d netQ c f₁ hf₁ hc₁ hm).2.1)
      sim f hst
    simpa only [idealFnKeyHandler, idealFnHandler, PMF.map_bind, PMF.map_comp] using hres
  · rw [oprfIdealHandler_inr]
    dsimp only [oprfSimHandle]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      simpa only [idealFnKeyHandler, idealFnHandler, hi, ↓reduceIte, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
        using ideal_step_ro F gen outBits κ C d roQ (.inr (.inr (.inl none)))
          (fun v => .inr (.inr (.inl (some v)))) sim f hst
    · uc_norm [hi, ↓reduceIte, runWith_norm, idealFnKeyHandler, idealFnHandler]
  · rw [oprfIdealHandler_inr]
    dsimp only [oprfSimHandle]
    simpa only [idealFnKeyHandler, idealFnHandler, PMF.map_bind, PMF.map_comp,
      Function.comp_def] using
      ideal_step_ro F gen outBits κ C d roQ (.inr (.inr (.inr (.digest 0))))
        (fun v => .inr (.inr (.inr v))) sim f hst

/-- **Universal function-table ideal execution equation:** for every corruption set `C`, adversary
`A`, environment `Z`, and `(κ, z)`, the ideal `(foprf, compSim oprfSim A)` execution equals
sampling `d ← gen κ` and uniform `k : ZMod (F.order d)` and running `idealFnHandler`. -/
theorem eval_exec_oprfIdeal_eq_idealFn (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) C Z κ z).eval =
      (gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
          (ProbOracleComp.runWith (idealFnHandler F outBits κ C d k)
            (absorbAdversary C A Z κ z) {}).map Prod.fst := by
  rw [exec_compSim, exec, SSP.eval_run_eq_runWith]
  change ((pure ({ secParam := κ } : OPRFSimState F) >>= fun sim =>
      (gen κ >>= fun p => pure ({
        secParam := κ, param := p
        serverCorrupt := decide ((0 : Fin 2) ∈ C), clientCorrupt := decide ((1 : Fin 2) ∈ C)
      } : OPRFState F.Desc)) >>= fun f => pure (sim, f)).eval).bind
    (fun s : OPRFSimState F × OPRFState F.Desc =>
      (ProbOracleComp.runWith (oprfIdealHandler F gen outBits κ C)
        (absorbAdversary C A Z κ z) s).map Prod.fst) = _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  congr 1
  funext d
  let s₀ : OPRFSimState F × OPRFState F.Desc := ({ secParam := κ }, {
    secParam := κ, param := d
    serverCorrupt := decide ((0 : Fin 2) ∈ C), clientCorrupt := decide ((1 : Fin 2) ∈ C)
  })
  have hker := ProbOracleComp.runWith_map_fst_simulation_of_invariant
    (oprfIdealHandler F gen outBits κ C) (idealFnKeyHandler F outBits κ C d)
    (idealKernel F d) (IdealInv F κ C d)
    (fun q s hs _ _ hy => ideal_keep F gen outBits κ C d q s hs _ hy)
    (fun q s hs => (ideal_step F gen outBits κ C d q s hs).symm)
    (absorbAdversary C A Z κ z) s₀ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ h => by cases h⟩
  change _ = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
    (ProbOracleComp.runWith (idealFnHandler F outBits κ C d k)
      (absorbAdversary C A Z κ z) {}).map Prod.fst
  rw [hker]
  dsimp only [s₀, idealKernel]
  rw [PMF.bind_map]
  simp only [toIdealFnNone, RandomOracle.ofList_nil]
  congr 1
  funext k
  exact (ProbOracleComp.runWith_map_fst_of_represent (idealFnHandler F outBits κ C d k)
    (idealFnKeyHandler F outBits κ C d) (fun s => (k, s)) (fun _ _ => rfl)
    (absorbAdversary C A Z κ z) {}).symm

end Cslib.Crypto.Protocols.UC.OPRF
