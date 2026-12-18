/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Unified
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Real-Side Unified Coupling: Ghost State and Random-Oracle Step Commutation

Supporting module for `CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.RealUnified`,
containing the `isReal = true` `used`-dropping projection (`voprfUnifiedNoUsed`), the real-side
ghost state and coupling invariant (`VRealGhost`, `VRealUInv`, `vRealUKernel`), multi-step
unfoldings of `voprfRealFnHandler`, and random-oracle invariant preservation and step commutation
lemmas (`vRealU_keep_ro_*`, `vRealU_step_ro_*`, `vRealU_step_internal_*`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.voprfUnifiedNoUsedRO`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfUnifiedNoUsed`: unflagged `isReal = true` unified handler
  with `used` dropped.
* `Cslib.Crypto.Protocols.UC.VOPRF.VRealGhost`, `Cslib.Crypto.Protocols.UC.VOPRF.VRealUInv`,
  `Cslib.Crypto.Protocols.UC.VOPRF.vRealToUnified`,
  `Cslib.Crypto.Protocols.UC.VOPRF.vRealUKernel`,
  `Cslib.Crypto.Protocols.UC.VOPRF.vRealGhostHandler`: real-side ghost state, coupling invariant,
  and kernel into `VOPRFUnifiedState`.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.voprfUnifiedUnflagged_true_drop_used`: `used`-dropping output
  equivalence on the `isReal = true` unified branch.
* `Cslib.Crypto.Protocols.UC.VOPRF.vRealU_keep_ro_hashGroup`,
  `Cslib.Crypto.Protocols.UC.VOPRF.vRealU_keep_ro_hashChal`,
  `Cslib.Crypto.Protocols.UC.VOPRF.vRealU_keep_ro_hashOut`: random-oracle invariant preservation.
* `Cslib.Crypto.Protocols.UC.VOPRF.vRealU_step_internal_hashChal`,
  `Cslib.Crypto.Protocols.UC.VOPRF.vRealU_step_ro_hashChal`,
  `Cslib.Crypto.Protocols.UC.VOPRF.vRealU_step_ro_hashGroup`,
  `Cslib.Crypto.Protocols.UC.VOPRF.vRealU_step_ro_hashOut`,
  `Cslib.Crypto.Protocols.UC.VOPRF.vRealU_step_internal_hashOut`: random-oracle step commutation.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Dropping `used` and bad flags on the `isReal = true` unified branch -/

open Classical in
/-- Unflagged `isReal = true` random-oracle transition with `used` dropped. -/
@[expose] noncomputable def voprfUnifiedNoUsedRO (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (roQ : VOPRFROQuery F) (s : VOPRFUnifiedState F d) :
    PMF (VOPRFROValue × VOPRFUnifiedState F d) :=
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then
      (stepH1Fn F d x s.h1).map fun (t, h1') =>
        (.groupElem (F.encode d (t • F.generator d)), { s with h1 := h1' })
    else
      (stepVROOtherFn F outBits κ (.hashGroup d' x) s.roOther).map fun (v, ro') =>
        (v, { s with roOther := ro' })
  | .hashChal d' tr =>
    if F.encDesc d' == F.encDesc d then
      (stepVHChalFn F d tr s.hChal).map fun (cz, hc') =>
        (.chal cz.val, { s with hChal := hc' })
    else
      (stepVROOtherFn F outBits κ (.hashChal d' tr) s.roOther).map fun (v, ro') =>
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
        else
          (dyadicSample outBits κ).eval.map fun y =>
            (.digest y, { s with h2 := Function.update s.h2 (x, u) (some y) })
      else if (0 : Fin 2) ∉ C then
        (stepH1Fn F d x s.h1).bind fun (t, h1') =>
          if u == F.encode d ((k * (t : ZMod (F.order d))) • F.generator d) then
            (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
              (.digest y, { s with
                h1 := h1', table := tab', h2 := Function.update s.h2 (x, u) (some y) })
          else
            (dyadicSample outBits κ).eval.map fun y =>
              (.digest y, { s with h1 := h1', h2 := Function.update s.h2 (x, u) (some y) })
      else
        (dyadicSample outBits κ).eval.map fun y =>
          (.digest y, { s with h2 := Function.update s.h2 (x, u) (some y) })

open Classical in
/-- Unflagged `isReal = true` unified handler with `used` dropped and `deliverToServer`/
`deliverToClient` simplified directly onto `stepVHChalFn`. -/
@[expose] noncomputable def voprfUnifiedNoUsed (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      StateT (VOPRFUnifiedState F d) PMF (VOPRFExecSpec F q)
  | .inr (.inr (.inl (.deliverToServer a))), s =>
    match s.committedKey with
    | none => PMF.pure (.inr (.inl .ack), s)
    | some pk =>
      if allowVDeliverToServer F C d s.serverUsed s.allowed s.resp
          (s.pending.map fun p => F.encode d (p.2 • F.generator d)) a then
        let b := F.smul (d, k.val, a)
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
          (stepVHChalFn F d (dleqCommitTranscript F d pk a b r) s.hChal).map fun (cz, hc') =>
            (.inr (.inl .ack), { s with
              serverUsed := s.serverUsed + 1
              resp := some
                { evalElem := b, proof := { chal := cz.val, resp := dleqRespond F d r cz k } }
              hChal := hc' })
      else PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl (.deliverToClient resp))), s =>
    match s.committedKey, s.pending with
    | some pk, some (inp, rSim) =>
      if allowVDeliverToClient F C d s.resp resp then
        let tr := dleqVerifyTranscript F d pk (F.encode d (rSim • F.generator d))
          resp.evalElem resp.proof
        (stepVHChalFn F d tr s.hChal).bind fun (cz, hc') =>
          let s₁ := { s with hChal := hc' }
          if cz.val == resp.proof.chal then
            let tag := if (0 : Fin 2) ∈ C then
              some (unblindWord F d (.ofUnit rSim) resp.evalElem) else none
            (stepTableFn outBits κ (tag, inp) s₁.table).map fun (y, tab') =>
              (.inr (.inl .ack), { s₁ with
                pending := none
                resp := if (0 : Fin 2) ∈ C then s₁.resp else none
                ready := some y
                table := tab' })
          else PMF.pure (.inr (.inl .ack), s₁)
      else PMF.pure (.inr (.inl .ack), s)
    | _, _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr (.inl (i, roQ)))), s =>
    if i ∈ C then
      (voprfUnifiedNoUsedRO F outBits κ C d k roQ s).map fun (v, s') =>
        (.inr (.inr (.inl (some v))), s')
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr roQ))), s =>
    (voprfUnifiedNoUsedRO F outBits κ C d k roQ s).map fun (v, s') => (.inr (.inr (.inr v)), s')
  | q, s => voprfUnifiedUnflagged F outBits κ C d k true q s

private theorem voprfUnifiedROStep_true_drop_used (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (roQ : VOPRFROQuery F) (s : VOPRFUnifiedState F d) :
    ((voprfUnifiedROStep F outBits κ C d k true roQ s).map (Prod.map id Prod.fst)).map
        (Prod.map id fun s' : VOPRFUnifiedState F d => { s' with used := 0 }) =
      voprfUnifiedNoUsedRO F outBits κ C d k roQ { s with used := 0 } := by
  cases roQ with
  | hashGroup d' x =>
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true <;>
      simp [voprfUnifiedROStep, voprfUnifiedNoUsedRO, hdd, PMF.map_comp, Function.comp_def]
  | hashChal d' tr =>
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true
    · simp only [voprfUnifiedROStep, voprfUnifiedNoUsedRO, hdd, ↓reduceIte, PMF.map_comp]
      rw [← stepVHChalFlagged_map_fst F C d tr s.hChal, PMF.map_comp]; rfl
    · simp [voprfUnifiedROStep, voprfUnifiedNoUsedRO, hdd, PMF.map_comp, Function.comp_def]
  | hashOut x u =>
    simp only [voprfUnifiedROStep, voprfUnifiedNoUsedRO]
    cases s.h2 (x, u) with
    | some _ => simp [PMF.pure_map]
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · by_cases he : F.isElem (d, u) = true <;>
          simp [h01, he, PMF.map_bind, PMF.map_comp, Function.comp_def]
      · by_cases h0 : (0 : Fin 2) ∉ C
        · simp only [h0, false_and, not_false_eq_true, ↓reduceIte, PMF.map_bind, PMF.map_comp,
            Function.comp_def]
          congr 1; funext ⟨t, h1'⟩
          by_cases hu : (u == F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) = true
          · by_cases hc : (1 : Fin 2) ∈ C ∧ s.used < s.allowed <;>
              simp [hu, hc, PMF.map_comp, Function.comp_def]
          · simp [hu, PMF.map_comp, Function.comp_def]
        · simp [h01, h0, PMF.map_comp, Function.comp_def]

/-- On the `isReal = true` branch, dropping `used` and bad flags preserves output distributions. -/
theorem voprfUnifiedUnflagged_true_drop_used (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    {α : Type} (P : ProbOracleComp (VOPRFExecSpec F) α) :
    (ProbOracleComp.runWith (voprfUnifiedUnflagged F outBits κ C d k true) P
        (voprfInitUnifiedState F C d k)).map Prod.fst =
      (ProbOracleComp.runWith (voprfUnifiedNoUsed F outBits κ C d k) P
        (voprfInitUnifiedState F C d k)).map Prod.fst := by
  let zeroUsed : VOPRFUnifiedState F d → VOPRFUnifiedState F d := fun s => { s with used := 0 }
  have hinit : zeroUsed (voprfInitUnifiedState F C d k) = voprfInitUnifiedState F C d k := by
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp [zeroUsed, voprfInitUnifiedState, h0]
  conv_rhs => rw [← hinit]
  refine ProbOracleComp.runWith_map_fst_of_represent _ _ zeroUsed (fun q s => ?_) P
    (voprfInitUnifiedState F C d k)
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · by_cases hi : i ∈ C
    · simp [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, hi, zeroUsed]
    · by_cases h0 : i = 0
      · subst h0
        cases x <;>
          simp [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, hi, zeroUsed, pmf_norm]
      · cases x with
        | eval inp =>
          cases hp : s.pending <;>
            simp [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, hi, h0, hp,
              zeroUsed, pmf_norm]
        | params | poll | serverEval _ | allow =>
          simp [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, hi, h0, zeroUsed]
  · simp [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, zeroUsed]
  · cases netQ with
    | readParams | readBlinded | readResponse =>
      simp [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, zeroUsed]
    | registerKey pk =>
      simp only [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, zeroUsed]
      split_ifs <;> simp
    | deliverToServer a =>
      simp only [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, zeroUsed]
      cases hpk : s.committedKey with
      | none => simp [hpk]
      | some pk =>
        split_ifs
        · simp only [PMF.map_bind]
          congr 1; funext r
          cases hc : s.hChal (dleqCommitTranscript F d pk a (F.smul (d, k.val, a)) r) <;>
            simp [stepVHChalFn, RandomOracle.answer_of_none, RandomOracle.answer_of_some, hc,
              PMF.map_comp, Function.comp_def]
        · simp [hpk]
    | deliverToClient resp =>
      simp only [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, zeroUsed]
      cases hpk : s.committedKey with
      | none => simp [hpk]
      | some pk =>
        cases hp : s.pending with
        | none => simp [hpk, hp]
        | some p =>
          rcases p with ⟨inp, rSim⟩
          by_cases hallow : allowVDeliverToClient F C d s.resp resp = true
          · simp only [hallow, ↓reduceIte]
            rw [← stepVHChalFlagged_map_fst F C d _ s.hChal, PMF.bind_map, PMF.map_bind,
              PMF.map_bind]
            congr 1; funext ⟨⟨cz, hc'⟩, badH⟩
            simp only [Function.comp_apply]
            by_cases h0 : (0 : Fin 2) ∈ C
            · by_cases hu : (unblindWord F d (.ofUnit rSim) resp.evalElem == pk) = true
              · have hueq : unblindWord F d (.ofUnit rSim) resp.evalElem = pk := beq_iff_eq.mp hu
                by_cases hch : (cz.val == resp.proof.chal) = true <;>
                  simp [h0, hch, hueq, PMF.map_comp, Function.comp_def, PMF.pure_map]
              · by_cases hch : (cz.val == resp.proof.chal) = true <;>
                  simp [h0, hu, hch, PMF.map_comp, Function.comp_def, PMF.pure_map]
            · by_cases hch : (cz.val == resp.proof.chal) = true <;>
                simp [h0, hch, PMF.map_comp, Function.comp_def, PMF.pure_map]
          · simp [hallow, hpk, hp]
  · by_cases hi : i ∈ C
    · simp only [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, hi, ↓reduceIte,
        PMF.map_comp]
      have := congrArg (PMF.map fun p => ((.inr (.inr (.inl (some p.1))) :
        RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)), p.2))
        (voprfUnifiedROStep_true_drop_used F outBits κ C d k roQ s)
      simpa only [PMF.map_comp, Function.comp_def, Prod.map, id_eq] using this
    · simp [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, hi, zeroUsed]
  · simp only [voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedNoUsed, PMF.map_comp]
    have := congrArg (PMF.map fun p => ((.inr (.inr (.inr p.1)) :
      RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)), p.2))
      (voprfUnifiedROStep_true_drop_used F outBits κ C d k roQ s)
    simpa only [PMF.map_comp, Function.comp_def, Prod.map, id_eq] using this

/-! ### Ghost state, `VRealUInv`, kernel `vRealUKernel`, and `voprfRealFnHandler` unfoldings -/

/-- Real-side ghost state pairing the protocol/RO state with the list of direct-`H₂` inputs needing
pre-sampled `H₁` values and the direct `H₂` cache. -/
structure VRealGhost (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Current `(VOPRFProtoState, VOPRFROQuery → Option VOPRFROValue)` execution state. -/
  st : VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)
  /-- Inputs for which direct `H₂` queries require pre-sampled `H₁` trapdoors. -/
  h2Xs : List (List Bool) := []
  /-- Direct adversary/environment `H₂` cache. -/
  directH2 : List Bool × List Bool → Option ℕ := fun _ => none

/-- Predicate indicating whether a direct `H₂(x, u)` query needs `H₁(x)` pre-sampled. -/
@[expose] def vNeedsH1 (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc)
    (u : List Bool) : Prop :=
  (0 : Fin 2) ∉ C ∨ ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true)

open Classical in
/-- Ghost-state update triggered by a direct random-oracle query `(roQ, v)`. -/
@[expose] noncomputable def vRealGhostUpdate (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (roQ : VOPRFROQuery F) (v : VOPRFROValue)
    (st' : VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)) (g : VRealGhost F) :
    VRealGhost F :=
  match roQ, v with
  | .hashOut x u, .digest y =>
    { st := st'
      h2Xs := if vNeedsH1 F C d u then x :: g.h2Xs else g.h2Xs
      directH2 := Function.update g.directH2 (x, u) (some y) }
  | _, _ => { g with st := st' }

/-- Ghost-state transition for an execution query `q` and reply `r`. -/
@[expose] noncomputable def vRealGhostNext (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      VOPRFExecSpec F q → VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue) →
      VRealGhost F → VRealGhost F
  | .inr (.inr (.inr (.inl (i, roQ)))), .inr (.inr (.inl (some v))), st', g =>
    if i ∈ C then vRealGhostUpdate F C d roQ v st' g else { g with st := st' }
  | .inr (.inr (.inr (.inr roQ))), .inr (.inr (.inr v)), st', g =>
    vRealGhostUpdate F C d roQ v st' g
  | _, _, st', g => { g with st := st' }

/-- `vRealGhostNext` always updates the underlying `.st` component to `st'`. -/
theorem vRealGhostNext_st (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (r : VOPRFExecSpec F q) (st' : VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue))
    (g : VRealGhost F) : (vRealGhostNext F C d q r st' g).st = st' := by
  rcases q with _ | (_ | (_ | (⟨i, roQ⟩ | roQ)))
  · rfl
  · rfl
  · rfl
  · rcases r with _ | (_ | (opt | _)) <;> try rfl
    cases opt with
    | none => rfl
    | some v =>
      dsimp only [vRealGhostNext]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]; cases roQ <;> cases v <;> rfl
      · simp only [hi, ↓reduceIte]
  · rcases r with _ | (_ | (_ | v)) <;> try rfl
    cases roQ <;> cases v <;> rfl

/-- Ghost-augmented real execution handler wrapping `voprfRealFnHandler`. -/
@[expose] noncomputable def vRealGhostHandler (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      StateT (VRealGhost F) PMF (VOPRFExecSpec F q) :=
  fun q g => (voprfRealFnHandler F outBits κ C q g.st).map fun (r, st') =>
    (r, vRealGhostNext F C d q r st' g)

/-- Extract the discrete-log unit scalar cache for `H₁` on group `d` from a `voprfRO` table. -/
@[expose] noncomputable def vRealH1Of (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) (x : List Bool) : Option (ZMod (F.order d))ˣ :=
  (ro (.hashGroup d x)).bind fun
    | .groupElem w => decodeUnitDlog F d w
    | _ => none

/-- Extract the `ZMod (F.order d)` challenge cache for `H_chal` on group `d` from `voprfRO`. -/
@[expose] def vRealHChalOf (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) (tr : DLEQTranscript) :
    Option (ZMod (F.order d)) :=
  (ro (.hashChal d tr)).bind fun
    | .chal c => some (c : ZMod (F.order d))
    | _ => none

private theorem vRealH1Of_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) (x : List Bool) (t : (ZMod (F.order d))ˣ)
    (h : ro (.hashGroup d x) = some (.groupElem (F.encode d (t • F.generator d)))) :
    vRealH1Of F d ro x = some t := by
  simp [vRealH1Of, h, decodeUnitDlog_encode]

private theorem vRealH1Of_update_other (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) {q : VOPRFROQuery F}
    (hq : ∀ x, q ≠ .hashGroup d x) (v : Option VOPRFROValue) :
    vRealH1Of F d (open Classical in Function.update ro q v) = vRealH1Of F d ro := by
  classical
  funext x
  simp [vRealH1Of, Function.update_of_ne (Ne.symm (hq x))]

private theorem vRealH1Of_update_hashOut (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) (x u : List Bool) (v : Option VOPRFROValue) :
    vRealH1Of F d (open Classical in Function.update ro (.hashOut x u) v) = vRealH1Of F d ro :=
  vRealH1Of_update_other F d ro (fun _ h => by cases h) v

/-- Updating a `hashChal` entry leaves `vRealH1Of` unchanged. -/
theorem vRealH1Of_update_hashChal (F : DecodablePrimeOrderGroupFamily) (d d' : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) (tr : DLEQTranscript) (v : Option VOPRFROValue) :
    vRealH1Of F d (open Classical in Function.update ro (.hashChal d' tr) v) = vRealH1Of F d ro :=
  vRealH1Of_update_other F d ro (fun _ h => by cases h) v

private theorem vRealHChalOf_chal (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) (tr : DLEQTranscript) (cz : ZMod (F.order d))
    (h : ro (.hashChal d tr) = some (.chal cz.val)) :
    vRealHChalOf F d ro tr = some cz := by
  simp [vRealHChalOf, h]

private theorem vRealHChalOf_update_other (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : VOPRFROQuery F → Option VOPRFROValue) {q : VOPRFROQuery F}
    (hq : ∀ tr, q ≠ .hashChal d tr) (v : Option VOPRFROValue) :
    vRealHChalOf F d (open Classical in Function.update ro q v) = vRealHChalOf F d ro := by
  classical
  funext tr
  simp [vRealHChalOf, Function.update_of_ne (Ne.symm (hq tr))]

/-- Reachability invariant maintained by `vRealGhostHandler` for the real-to-unified coupling. -/
structure VRealUInv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (g : VRealGhost F) : Prop where
  /-- The protocol group description equals `d`. -/
  desc_eq : g.st.1.desc = d
  /-- When server `0` is honest, its stored secret key equals `k.val`. -/
  key_eq : (0 : Fin 2) ∉ C → g.st.1.key = k.val
  /-- When server `0` is honest, `pubKey` is committed to `k • g`. -/
  pubKey_honest : (0 : Fin 2) ∉ C → g.st.1.pubKey = some (F.encode d (k • F.generator d))
  /-- When server `0` is corrupted, any registered `pubKey` is a valid group element word. -/
  pubKey_corrupt : (0 : Fin 2) ∈ C → ∀ pk, g.st.1.pubKey = some pk → F.isElem (d, pk) = true
  /-- When server `0` is corrupted, `serverResp` remains `none`. -/
  serverCorrupt_resp : (0 : Fin 2) ∈ C → g.st.1.serverResp = none
  /-- When client `1` is corrupted, `clientPending` remains `none`. -/
  clientCorrupt_pending : (1 : Fin 2) ∈ C → g.st.1.clientPending = none
  /-- Every cached `hashGroup d x` output is an encoded unit multiple of the generator. -/
  h1_inv : ∀ x v, g.st.2 (.hashGroup d x) = some v →
    ∃ t : (ZMod (F.order d))ˣ, v = .groupElem (F.encode d (t • F.generator d))
  /-- Every cached `hashChal d tr` output is a canonical scalar `< F.order d`. -/
  hChal_inv : ∀ tr v, g.st.2 (.hashChal d tr) = some v →
    ∃ ch : ZMod (F.order d), v = .chal ch.val
  /-- Every direct `H₂` entry agrees with `g.st.2` and records inputs needing `H₁` in `h2Xs`. -/
  directH2_inv : ∀ x u y, g.directH2 (x, u) = some y →
    g.st.2 (.hashOut x u) = some (.digest y) ∧ (vNeedsH1 F C d u → x ∈ g.h2Xs)
  /-- Every cached `hashOut` entry comes either from `directH2` or an internal evaluation point. -/
  h2_inv : ∀ x u v, g.st.2 (.hashOut x u) = some v →
    ∃ y, v = .digest y ∧
      (g.directH2 (x, u) = some y ∨
        ((0 : Fin 2) ∉ C ∧ ∃ t : (ZMod (F.order d))ˣ, vRealH1Of F d g.st.2 x = some t ∧
          u = F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) ∨
        ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true ∧
          (vRealH1Of F d g.st.2 x).isSome = true))
  /-- Any pending honest-client session holds a unit blind `r` and consistent `blindedMsg`. -/
  pending_inv : ∀ sess, g.st.1.clientPending = some sess →
    ∃ r : (ZMod (F.order d))ˣ, sess.blind = .ofUnit r ∧
      ∃ t : (ZMod (F.order d))ˣ, vRealH1Of F d g.st.2 sess.input = some t ∧
        sess.blindedMsg = F.encode d ((r * t) • F.generator d)
  /-- When both parties are honest, any stored `serverResp` matches the pending blinded input. -/
  honest_resp : ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) → ∀ resp, g.st.1.serverResp = some resp →
    ∃ sess r t, g.st.1.clientPending = some sess ∧ sess.blind = .ofUnit r ∧
      vRealH1Of F d g.st.2 sess.input = some t ∧
      resp.evalElem = F.encode d ((k * ((r * t : (ZMod (F.order d))ˣ) : ZMod (F.order d))) •
        F.generator d)

open Classical in
/-- Projection from a real ghost state and pre-sampled `H₁` table into `VOPRFUnifiedState`. -/
@[expose] noncomputable def vRealToUnified (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (g : VRealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) : VOPRFUnifiedState F d where
  committedKey := g.st.1.pubKey
  allowed := g.st.1.allowed
  used := 0
  serverUsed := g.st.1.used
  pending := g.st.1.clientPending.map fun sess =>
    (sess.input, decodeUnit F d sess.blind * (h1' sess.input).getD 1)
  resp := g.st.1.serverResp
  ready := g.st.1.clientReady
  h1 := h1'
  h2 := g.directH2
  hChal := vRealHChalOf F d g.st.2
  roOther q := match q with
    | .hashGroup d' x =>
      if F.encDesc d' == F.encDesc d then none else g.st.2 (.hashGroup d' x)
    | .hashChal d' tr =>
      if F.encDesc d' == F.encDesc d then none else g.st.2 (.hashChal d' tr)
    | .hashOut _ _ => none
  table key := match key with
    | (some w, x) =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, w) = true then
        (h1' x).bind fun t =>
          (g.st.2 (.hashOut x (blindWord F d (.ofUnit t) w))).bind fun
            | .digest y => some y | _ => none
      else none
    | (none, x) =>
      if (0 : Fin 2) ∉ C then
        (h1' x).bind fun t =>
          (g.st.2 (.hashOut x (F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)))).bind
            fun | .digest y => some y | _ => none
      else none

/-- Probabilistic coupling kernel mapping `VRealGhost` to `VOPRFUnifiedState` by pre-sampling
`H₁` on `g.h2Xs`. -/
@[expose] noncomputable def vRealUKernel (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (g : VRealGhost F) : PMF (VOPRFUnifiedState F d) :=
  (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).map (vRealToUnified F C d k g)

/-! ### Unfoldings of `voprfRealFnHandler` on multi-step queries -/

/-- Unfolding of `voprfRealFnHandler` on an honest server `serverEval` query. -/
theorem voprfRealFnHandler_inl_serverEval (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hi : (0 : Fin 2) ∉ C)
    (inp : List Bool) (p : VOPRFProtoState F) (ro : VOPRFROQuery F → Option VOPRFROValue) :
    voprfRealFnHandler F outBits κ C (.inl (0, .serverEval inp)) (p, ro) =
      (stepVROFn F outBits κ (.hashGroup p.desc inp) ro).bind fun (v₁, ro₁) =>
        (stepVROFn F outBits κ
            (.hashOut inp (F.smul (p.desc, p.key, extractVGroupElem (some v₁)))) ro₁).map
          fun (v₂, ro₂) => (some (.value (extractVDigest (some v₂))), (p, ro₂)) := by
  simp only [voprfRealFnHandler, voprfHybridHandle, callVRO, fnVPartyRO, hi, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    Equiv.prodAssoc, Equiv.coe_fn_mk, pmf_norm, ← PMF.bind_pure_comp]

/-- Unfolding of `voprfRealFnHandler` on an honest client `eval` query with empty pending slot. -/
theorem voprfRealFnHandler_inl_eval_none (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hi : (1 : Fin 2) ∉ C)
    (inp : List Bool) {p : VOPRFProtoState F} (hp : p.clientPending = none)
    (ro : VOPRFROQuery F → Option VOPRFROValue) :
    voprfRealFnHandler F outBits κ C (.inl (1, .eval inp)) (p, ro) =
      (stepVROFn F outBits κ (.hashGroup p.desc inp) ro).bind fun (v, ro') =>
        (PMF.uniformOfFintype (ZMod (F.order p.desc))ˣ).map fun r =>
          (none, ({ p with
            clientPending := some {
              input := inp, blind := .ofUnit r,
              blindedMsg := blindWord F p.desc (.ofUnit r) (extractVGroupElem (some v)) },
            clientReady := none }, ro')) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [voprfRealFnHandler, voprfHybridHandle, callVRO, fnVPartyRO, hi, h10, hp, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbComp.eval_uniform, Equiv.prodAssoc, Equiv.coe_fn_mk,
    pmf_norm, ← PMF.bind_pure_comp]

/-- Extracting honest-server status and element validity from `allowVDeliverToServer = true`. -/
theorem allowVDeliverToServer_honest {F : DecodablePrimeOrderGroupFamily}
    {C : Finset (Fin 2)} {d : F.Desc} {u a : ℕ} {sr : Option VOPRFServerResp}
    {bl : Option (List Bool)} {w : List Bool}
    (h : allowVDeliverToServer F C d u a sr bl w = true) :
    (0 : Fin 2) ∉ C ∧ F.isElem (d, w) = true := by
  simp only [allowVDeliverToServer, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.2⟩

/-- Extracting client honesty, response authentication, and element validity from
`allowVDeliverToClient = true`. -/
theorem allowVDeliverToClient_parts {F : DecodablePrimeOrderGroupFamily}
    {C : Finset (Fin 2)} {d : F.Desc} {sr : Option VOPRFServerResp} {resp : VOPRFServerResp}
    (h : allowVDeliverToClient F C d sr resp = true) :
    (1 : Fin 2) ∉ C ∧ ((0 : Fin 2) ∉ C → sr = some resp) ∧
      F.isElem (d, resp.evalElem) = true := by
  simp only [allowVDeliverToClient, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, fun h0 => by simpa [h0, beq_iff_eq] using h.1.2, h.2⟩

/-- Unfolding of `voprfRealFnHandler` on an accepted `deliverToServer` network query. -/
theorem voprfRealFnHandler_net_deliverServer (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (a : List Bool)
    {p : VOPRFProtoState F} {pk : List Bool} (hpk : p.pubKey = some pk)
    (hallow : allowVDeliverToServer F C p.desc p.used p.allowed p.serverResp
      (p.clientPending.map (·.blindedMsg)) a = true)
    (ro : VOPRFROQuery F → Option VOPRFROValue) :
    voprfRealFnHandler F outBits κ C (.inr (.inr (.inl (.deliverToServer a)))) (p, ro) =
      let b := F.smul (p.desc, p.key, a)
      (PMF.uniformOfFintype (ZMod (F.order p.desc))).bind fun r =>
        (stepVROFn F outBits κ (.hashChal p.desc (dleqCommitTranscript F p.desc pk a b r)) ro).map
          fun (v, ro') =>
            let c := extractVChal (some v)
            let sResp := dleqRespond F p.desc r (c : ZMod (F.order p.desc))
              (p.key : ZMod (F.order p.desc))
            (.inr (.inl .ack), ({ p with
              serverResp := some { evalElem := b, proof := { chal := c, resp := sResp } }
              used := p.used + 1 }, ro')) := by
  have h0 : (0 : Fin 2) ∉ C := (allowVDeliverToServer_honest hallow).1
  simp only [voprfRealFnHandler, voprfHybridHandle, callVRO, fnVPartyRO, hpk, hallow, h0,
    ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbComp.eval_uniform, pmf_norm,
    ← PMF.bind_pure_comp]

/-- Unfolding of `voprfRealFnHandler` on an accepted `deliverToClient` network query. -/
theorem voprfRealFnHandler_net_deliverClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (resp : VOPRFServerResp)
    {p : VOPRFProtoState F} {pk : List Bool} {sess : ClientSession}
    (hpk : p.pubKey = some pk) (hp : p.clientPending = some sess)
    (hallow : allowVDeliverToClient F C p.desc p.serverResp resp = true)
    (ro : VOPRFROQuery F → Option VOPRFROValue) :
    voprfRealFnHandler F outBits κ C (.inr (.inr (.inl (.deliverToClient resp)))) (p, ro) =
      let tr := dleqVerifyTranscript F p.desc pk sess.blindedMsg resp.evalElem resp.proof
      (stepVROFn F outBits κ (.hashChal p.desc tr) ro).bind fun (vc, ro₁) =>
        if (some vc == some (.chal resp.proof.chal)) = true then
          (stepVROFn F outBits κ
              (.hashOut sess.input (unblindWord F p.desc sess.blind resp.evalElem)) ro₁).map
            fun (vy, ro₂) =>
              (.inr (.inl .ack), ({ p with
                serverResp := if (0 : Fin 2) ∈ C then p.serverResp else none
                clientPending := none
                clientReady := some (extractVDigest (some vy)) }, ro₂))
        else PMF.pure (.inr (.inl .ack), (p, ro₁)) := by
  have h1 : (1 : Fin 2) ∉ C := (allowVDeliverToClient_parts hallow).1
  simp only [voprfRealFnHandler, voprfHybridHandle, callVRO, fnVPartyRO, hpk, hp, hallow, h1,
    ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, pmf_norm]
  congr 1; funext ⟨vc, ro₁⟩
  by_cases hch : (some vc == some (.chal resp.proof.chal)) = true <;>
    simp [hch, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, fnVPartyRO, h1, pmf_norm, ← PMF.bind_pure_comp]

/-! ### Support and structural lemmas for `vRealToUnified` -/

/-- Support characterization of `stepVROFn` on `hashGroup d x`. -/
theorem stepVROFn_hashGroup_mem (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (ro : VOPRFROQuery F → Option VOPRFROValue)
    (hroInv : ∀ x v, ro (.hashGroup d x) = some v →
      ∃ t : (ZMod (F.order d))ˣ, v = .groupElem (F.encode d (t • F.generator d)))
    (x : List Bool) {v : VOPRFROValue} {ro' : VOPRFROQuery F → Option VOPRFROValue}
    (hmem : (v, ro') ∈ (stepVROFn F outBits κ (.hashGroup d x) ro).support) :
    ∃ t : (ZMod (F.order d))ˣ,
      v = .groupElem (F.encode d (t • F.generator d)) ∧ vRealH1Of F d ro' x = some t := by
  classical
  cases hro : ro (.hashGroup d x) with
  | some v₀ =>
    rw [stepVROFn, RandomOracle.answer_of_some _ ro (.hashGroup d x) v₀ hro] at hmem
    supp_cases hmem
    obtain ⟨t, ht⟩ := hroInv _ _ hro
    exact ⟨t, ht, vRealH1Of_encode F d _ x t (by simpa [ht] using hro)⟩
  | none =>
    rw [stepVROFn, RandomOracle.answer_of_none _ ro (.hashGroup d x) hro] at hmem
    supp_cases hmem [voprfROSample, sampleUnitElem] with ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl, rfl⟩
    exact ⟨t, rfl, vRealH1Of_encode F d _ x t (by simp)⟩

/-- Support characterization of `stepVROFn` on `hashChal d tr`. -/
theorem stepVROFn_hashChal_mem (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (ro : VOPRFROQuery F → Option VOPRFROValue)
    (hroInv : ∀ tr v, ro (.hashChal d tr) = some v → ∃ cz : ZMod (F.order d), v = .chal cz.val)
    (tr : DLEQTranscript) {v : VOPRFROValue} {ro' : VOPRFROQuery F → Option VOPRFROValue}
    (hmem : (v, ro') ∈ (stepVROFn F outBits κ (.hashChal d tr) ro).support) :
    ∃ cz : ZMod (F.order d), v = .chal cz.val ∧ vRealHChalOf F d ro' tr = some cz := by
  classical
  cases hro : ro (.hashChal d tr) with
  | some v₀ =>
    rw [stepVROFn, RandomOracle.answer_of_some _ ro (.hashChal d tr) v₀ hro] at hmem
    supp_cases hmem
    obtain ⟨cz, hcz⟩ := hroInv _ _ hro
    exact ⟨cz, hcz, vRealHChalOf_chal F d _ tr cz (by simpa [hcz] using hro)⟩
  | none =>
    rw [stepVROFn, RandomOracle.answer_of_none _ ro (.hashChal d tr) hro] at hmem
    supp_cases hmem [voprfROSample] with ⟨_, ⟨cz, rfl⟩, rfl, rfl⟩
    exact ⟨cz, rfl, vRealHChalOf_chal F d _ tr cz (by simp)⟩

private theorem vRealToUnified_update_h1 (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    {h1' : List Bool → Option (ZMod (F.order d))ˣ}
    (hm : h1' ∈ (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).support)
    {x : List Bool} (hx : h1' x = none) (t : (ZMod (F.order d))ˣ)
    (dec : DecidableEq (List Bool)) :
    { vRealToUnified F C d k g h1' with h1 := @Function.update _ _ dec h1' x (some t) } =
      vRealToUnified F C d k g (@Function.update _ _ dec h1' x (some t)) := by
  classical
  have ⟨hkeep, hdom⟩ :=
    @RandomOracle.mem_support_answerList _ _ instDecidableEqList _ g.h2Xs
      (vRealH1Of F d g.st.2) _ hm
  have hnoH2 : ∀ u, vNeedsH1 F C d u → g.st.2 (.hashOut x u) = none := by
    intro u hneed
    cases hro : g.st.2 (.hashOut x u) with
    | none => rfl
    | some v =>
      obtain ⟨y, rfl, hdir | ⟨-, t₀, ht₀, -⟩ | ⟨-, -, -, hs⟩⟩ := hinv.h2_inv x u v hro
      · have := hdom x ((hinv.directH2_inv x u y hdir).2 hneed); simp [hx] at this
      · have := hkeep x t₀ ht₀; simp [hx] at this
      · cases h0 : vRealH1Of F d g.st.2 x with
        | none => simp [h0] at hs
        | some t₀ => have := hkeep x t₀ h0; simp [hx] at this
  refine VOPRFUnifiedState.ext rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl ?_
  · cases hp : g.st.1.clientPending with
    | none => simp [vRealToUnified, hp]
    | some sess =>
      obtain ⟨r, -, t₀, ht₀, -⟩ := hinv.pending_inv sess hp
      have hne : sess.input ≠ x := fun h => by
        subst h; have := hkeep sess.input t₀ ht₀; simp [hx] at this
      simp [vRealToUnified, hp, Function.update, hne]
  · funext ⟨tag, x'⟩
    by_cases hxx : x' = x
    · subst hxx
      cases tag with
      | none =>
        by_cases h0 : (0 : Fin 2) ∉ C
        · simp [vRealToUnified, Function.update, h0, hx, hnoH2 _ (Or.inl h0)]
        · simp [vRealToUnified, h0]
      | some w =>
        by_cases hc : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, w) = true
        · have hw' := isElem_blindWord F d (.ofUnit t) hc.2.2
          simp [vRealToUnified, Function.update, hc, hx, hnoH2 _ (Or.inr ⟨hc.1, hc.2.1, hw'⟩)]
        · simp [vRealToUnified, hc]
    · cases tag <;> simp [vRealToUnified, Function.update, hxx]

private theorem stepH1Fn_vRealToUnified (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : VRealGhost F)
    (hinv : VRealUInv F C d k g) {h1' : List Bool → Option (ZMod (F.order d))ˣ}
    (hm : h1' ∈ (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).support)
    (x : List Bool) {β : Type}
    (cont : (ZMod (F.order d))ˣ → VOPRFUnifiedState F d → PMF β) :
    (stepH1Fn F d x (vRealToUnified F C d k g h1').h1).bind (fun (t, h1'') =>
        cont t { vRealToUnified F C d k g h1' with h1 := h1'' }) =
      (stepH1Fn F d x h1').bind fun (t, h1'') =>
        cont t (vRealToUnified F C d k g h1'') := by
  classical
  have hh1 : (vRealToUnified F C d k g h1').h1 = h1' := rfl
  rw [hh1]
  cases hx : h1' x with
  | some t =>
    simp only [stepH1Fn, RandomOracle.answer_of_some _ h1' x t hx, PMF.pure_bind]; rfl
  | none =>
    simp only [stepH1Fn, RandomOracle.answer_of_none _ h1' x hx, PMF.bind_map, Function.comp_def]
    congr 1; funext t
    rw [vRealToUnified_update_h1 F C d k g hinv hm hx t _]

open Classical in
private theorem vRealToUnified_table_update_hashOut_ne (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : VRealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) (x u : List Bool) (y : ℕ)
    (tag' : Option (List Bool)) (x' : List Bool)
    (hnone : (0 : Fin 2) ∉ C → tag' = none → ∀ t', h1' x' = some t' →
      (VOPRFROQuery.hashOut x' (F.encode d ((k * (t' : ZMod (F.order d))) • F.generator d)) :
        VOPRFROQuery F) ≠ .hashOut x u)
    (hsome : ∀ w, (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, w) = true →
      tag' = some w → ∀ t', h1' x' = some t' →
      (VOPRFROQuery.hashOut x' (blindWord F d (.ofUnit t') w) : VOPRFROQuery F) ≠
        .hashOut x u) :
    (vRealToUnified F C d k { g with st := (g.st.1,
        Function.update g.st.2 (.hashOut x u) (some (.digest y))) } h1').table (tag', x') =
      (vRealToUnified F C d k g h1').table (tag', x') := by
  cases tag' with
  | none =>
    by_cases h0 : (0 : Fin 2) ∉ C
    · simp only [vRealToUnified, h0]
      cases hx' : h1' x' with
      | none => rfl
      | some t' => simp [Function.update_of_ne (hnone h0 rfl t' hx')]
    · simp [vRealToUnified, h0]
  | some w =>
    by_cases hc : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, w) = true
    · simp only [vRealToUnified, hc]
      cases hx' : h1' x' with
      | none => rfl
      | some t' => simp [Function.update_of_ne (hsome w hc rfl t' hx')]
    · simp [vRealToUnified, hc]

private theorem vRealToUnified_update_ro_hashOut (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : VRealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) (x u : List Bool) (y : ℕ)
    (h1x : ∀ t, h1' x = some t →
      ((0 : Fin 2) ∉ C → u ≠ F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) ∧
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C → F.isElem (d, u) = false)) :
    vRealToUnified F C d k { g with st := (g.st.1, open Classical in
        Function.update g.st.2 (.hashOut x u) (some (.digest y))) } h1' =
      vRealToUnified F C d k g h1' := by
  classical
  refine VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
  · exact vRealHChalOf_update_other F d g.st.2 (fun _ h => by cases h) _
  · funext q; cases q <;> simp [vRealToUnified]
  · funext ⟨tag', x'⟩
    refine vRealToUnified_table_update_hashOut_ne F C d k g h1' x u y tag' x'
      (fun h0 _ t' hx' h => by cases h; exact (h1x t' hx').1 h0 rfl)
      (fun w hc _ t' hx' h => by
        cases h
        have h1 := isElem_blindWord F d (.ofUnit t') hc.2.2
        have h2 := (h1x t' hx').2 ⟨hc.1, hc.2.1⟩
        simp [h1] at h2)

private theorem vRealToUnified_update_ro_table (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : VRealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) (x u : List Bool) (t : (ZMod (F.order d))ˣ)
    (ht : h1' x = some t) (y : ℕ) (tag : Option (List Bool))
    (htag : ((0 : Fin 2) ∉ C ∧ tag = none ∧
        u = F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true ∧
        tag = some (unblindWord F d (.ofUnit t) u)))
    (dec : DecidableEq (Option (List Bool) × List Bool)) :
    { vRealToUnified F C d k g h1' with
        table := @Function.update _ _ dec (vRealToUnified F C d k g h1').table (tag, x) (some y) } =
      vRealToUnified F C d k { g with st := (g.st.1, open Classical in
        Function.update g.st.2 (.hashOut x u) (some (.digest y))) } h1' := by
  classical
  refine VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
  · exact (vRealHChalOf_update_other F d g.st.2 (fun _ h => by cases h) _).symm
  · funext q; cases q <;> simp [vRealToUnified]
  · funext ⟨tag', x'⟩
    by_cases hk : (tag', x') = (tag, x)
    · cases hk
      rcases htag with ⟨h0, rfl, rfl⟩ | ⟨h0, h1, hu, rfl⟩
      · simp [Function.update, vRealToUnified, h0, ht]
      · simp [Function.update, vRealToUnified, h0, h1, isElem_unblindWord F d (.ofUnit t) hu, ht,
          blindWord_unblindWord F d t hu]
    · simp only [Function.update, hk, ↓reduceDIte]
      refine (vRealToUnified_table_update_hashOut_ne F C d k g h1' x u y tag' x'
        (fun h0 htag' t' _ h => by
          cases h
          rcases htag with ⟨_, rfl, _⟩ | ⟨h0', -⟩
          · rw [htag'] at hk; exact hk rfl
          · exact h0 h0')
        (fun w hc hw t' hx' h => by
          cases h
          rcases htag with ⟨h0', -⟩ | ⟨_, _, hu, rfl⟩
          · exact h0' hc.1
          · have ht' : t' = t := Option.some.inj (hx'.symm.trans ht)
            subst ht'
            rw [hw] at hk
            exact hk (Prod.ext (congrArg some (unblindWord_blindWord F d t' hc.2.2).symm)
              rfl))).symm

/-! ### Invariant preservation helpers on `voprfRO` queries -/

/-- Invariant preservation of `VRealUInv` across `stepVROFn (.hashGroup d' x)`. -/
theorem vRealU_keep_ro_hashGroup (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (x : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    {v : VOPRFROValue} {ro' : VOPRFROQuery F → Option VOPRFROValue}
    (hm : (v, ro') ∈ (stepVROFn F outBits κ (.hashGroup d' x) g.st.2).support) :
    VRealUInv F C d k { g with st := (g.st.1, ro') } := by
  classical
  cases hro : g.st.2 (.hashGroup d' x) with
  | some v₀ =>
    rw [stepVROFn, RandomOracle.answer_of_some _ g.st.2 (.hashGroup d' x) v₀ hro] at hm
    supp_cases hm
    exact hinv
  | none =>
    rw [stepVROFn, RandomOracle.answer_of_none _ g.st.2 (.hashGroup d' x) hro] at hm
    simp only [voprfROSample, sampleUnitElem, ProbComp.eval_uniform, pmf_norm] at hm
    supp_cases hm with ⟨t, -, heq⟩
    cases heq
    have hkeep : ∀ x' t', vRealH1Of F d g.st.2 x' = some t' →
        vRealH1Of F d (Function.update g.st.2 (.hashGroup d' x)
          (some (.groupElem (F.encode d' (t • F.generator d'))))) x' = some t' := by
      intro x' t' ht'
      by_cases hq : (VOPRFROQuery.hashGroup d x' : VOPRFROQuery F) = .hashGroup d' x
      · cases hq
        simp [vRealH1Of, hro] at ht'
      · simp only [vRealH1Of, Function.update_of_ne hq]
        exact ht'
    refine { hinv with
      h1_inv := fun x' v' h => by
        dsimp only at h
        by_cases hq : (VOPRFROQuery.hashGroup d x' : VOPRFROQuery F) = .hashGroup d' x
        · cases hq
          simp only [Function.update_self, Option.some.injEq] at h
          exact ⟨t, h.symm⟩
        · rw [Function.update_of_ne hq] at h
          exact hinv.h1_inv x' v' h
      hChal_inv := fun tr v' h => by
        dsimp only at h
        rw [Function.update_of_ne (by simp)] at h
        exact hinv.hChal_inv tr v' h
      directH2_inv := fun x' u' y h => by
        dsimp only
        rw [Function.update_of_ne (by simp)]
        exact hinv.directH2_inv x' u' y h
      h2_inv := fun x' u' v' h => by
        dsimp only at h
        rw [Function.update_of_ne (by simp)] at h
        obtain ⟨y, rfl, h1 | ⟨h0, t', ht', hu⟩ | ⟨h0, h1', hu, hs⟩⟩ := hinv.h2_inv x' u' v' h
        · exact ⟨y, rfl, Or.inl h1⟩
        · exact ⟨y, rfl, Or.inr (Or.inl ⟨h0, t', hkeep _ _ ht', hu⟩)⟩
        · cases h0r : vRealH1Of F d g.st.2 x' with
          | none => simp [h0r] at hs
          | some t' =>
            exact ⟨y, rfl, Or.inr (Or.inr ⟨h0, h1', hu, (hkeep _ _ h0r).symm ▸ rfl⟩)⟩
      pending_inv := fun sess hp => by
        obtain ⟨r, hr, t', ht', hm'⟩ := hinv.pending_inv sess hp
        exact ⟨r, hr, t', hkeep _ _ ht', hm'⟩
      honest_resp := fun h01 resp hr => by
        obtain ⟨sess, r, t', hp, hr', ht', hb'⟩ := hinv.honest_resp h01 resp hr
        exact ⟨sess, r, t', hp, hr', hkeep _ _ ht', hb'⟩ }

/-- Invariant preservation of `VRealUInv` across `stepVROFn (.hashChal d' tr)`. -/
theorem vRealU_keep_ro_hashChal (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (tr : DLEQTranscript)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    {v : VOPRFROValue} {ro' : VOPRFROQuery F → Option VOPRFROValue}
    (hm : (v, ro') ∈ (stepVROFn F outBits κ (.hashChal d' tr) g.st.2).support) :
    VRealUInv F C d k { g with st := (g.st.1, ro') } := by
  classical
  cases hro : g.st.2 (.hashChal d' tr) with
  | some v₀ =>
    rw [stepVROFn, RandomOracle.answer_of_some _ g.st.2 (.hashChal d' tr) v₀ hro] at hm
    supp_cases hm
    exact hinv
  | none =>
    rw [stepVROFn, RandomOracle.answer_of_none _ g.st.2 (.hashChal d' tr) hro] at hm
    simp only [voprfROSample, ProbComp.eval_uniform, pmf_norm] at hm
    supp_cases hm with ⟨cz, -, heq⟩
    cases heq
    have h1eq := vRealH1Of_update_hashChal F d d' g.st.2 tr (some (.chal cz.val))
    refine { hinv with
      h1_inv := fun x' v' h => by
        dsimp only at h
        rw [Function.update_of_ne (by simp)] at h
        exact hinv.h1_inv x' v' h
      hChal_inv := fun tr' v' h => by
        dsimp only at h
        by_cases hq : (VOPRFROQuery.hashChal d tr' : VOPRFROQuery F) = .hashChal d' tr
        · cases hq
          simp only [Function.update_self, Option.some.injEq] at h
          exact ⟨cz, h.symm⟩
        · rw [Function.update_of_ne hq] at h
          exact hinv.hChal_inv tr' v' h
      directH2_inv := fun x' u' y h => by
        dsimp only
        rw [Function.update_of_ne (by simp)]
        exact hinv.directH2_inv x' u' y h
      h2_inv := fun x' u' v' h => by
        dsimp only at h ⊢
        rw [Function.update_of_ne (by simp)] at h
        rw [h1eq]
        exact hinv.h2_inv x' u' v' h
      pending_inv := fun sess hp => by
        dsimp only
        rw [h1eq]
        exact hinv.pending_inv sess hp
      honest_resp := fun h01 resp hr => by
        dsimp only
        rw [h1eq]
        exact hinv.honest_resp h01 resp hr }

open Classical in
private theorem vRealU_keep_ro_hashOut_direct (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) (y : ℕ) :
    VRealUInv F C d k (vRealGhostUpdate F C d (.hashOut x u) (.digest y)
      (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y))) g) := by
  have h1eq := vRealH1Of_update_hashOut F d g.st.2 x u (some (.digest y))
  simp only [vRealGhostUpdate]
  refine { hinv with
    h1_inv := fun x' v' h => by
      dsimp only at h
      rw [Function.update_of_ne (by simp)] at h
      exact hinv.h1_inv x' v' h
    hChal_inv := fun tr' v' h => by
      dsimp only at h
      rw [Function.update_of_ne (by simp)] at h
      exact hinv.hChal_inv tr' v' h
    directH2_inv := fun x' u' y' h => by
      dsimp only at h ⊢
      by_cases hp : (x', u') = (x, u)
      · cases hp
        simp only [Function.update_self, Option.some.injEq] at h
        subst h
        exact ⟨by simp, fun hn => by simp [hn]⟩
      · rw [Function.update_of_ne hp] at h
        have hne : (VOPRFROQuery.hashOut x' u' : VOPRFROQuery F) ≠ .hashOut x u := fun h' => by
          cases h'
          exact hp rfl
        rw [Function.update_of_ne hne]
        refine ⟨(hinv.directH2_inv _ _ _ h).1, fun hn => ?_⟩
        split_ifs
        · exact List.mem_cons_of_mem _ ((hinv.directH2_inv _ _ _ h).2 hn)
        · exact (hinv.directH2_inv _ _ _ h).2 hn
    h2_inv := fun x' u' v' h => by
      dsimp only at h ⊢
      rw [h1eq]
      by_cases hp : (x', u') = (x, u)
      · cases hp
        simp only [Function.update_self, Option.some.injEq] at h
        subst h
        exact ⟨y, rfl, Or.inl (by simp)⟩
      · have hne : (VOPRFROQuery.hashOut x' u' : VOPRFROQuery F) ≠ .hashOut x u := fun h' => by
          cases h'
          exact hp rfl
        rw [Function.update_of_ne hne] at h
        obtain ⟨y', rfl, hor⟩ := hinv.h2_inv x' u' v' h
        refine ⟨y', rfl, hor.imp_left fun h' => ?_⟩
        rwa [Function.update_of_ne hp]
    pending_inv := fun sess hp => by
      dsimp only
      rw [h1eq]
      exact hinv.pending_inv sess hp
    honest_resp := fun h01 resp hr => by
      dsimp only
      rw [h1eq]
      exact hinv.honest_resp h01 resp hr }

open Classical in
private theorem vRealU_keep_ro_hashOut_none_internal (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    (hro : g.st.2 (.hashOut x u) = none) (y : ℕ)
    (hInt : ((0 : Fin 2) ∉ C ∧ ∃ t : (ZMod (F.order d))ˣ, vRealH1Of F d g.st.2 x = some t ∧
        u = F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true ∧
        (vRealH1Of F d g.st.2 x).isSome = true)) :
    VRealUInv F C d k { g with st := (g.st.1,
      Function.update g.st.2 (.hashOut x u) (some (.digest y))) } := by
  have h1eq := vRealH1Of_update_hashOut F d g.st.2 x u (some (.digest y))
  refine { hinv with
    h1_inv := fun x' v' h => by
      dsimp only at h
      rw [Function.update_of_ne (by simp)] at h
      exact hinv.h1_inv x' v' h
    hChal_inv := fun tr' v' h => by
      dsimp only at h
      rw [Function.update_of_ne (by simp)] at h
      exact hinv.hChal_inv tr' v' h
    directH2_inv := fun x' u' y' h => by
      dsimp only at h ⊢
      have hne : (VOPRFROQuery.hashOut x' u' : VOPRFROQuery F) ≠ .hashOut x u := fun h' => by
        cases h'
        rw [(hinv.directH2_inv _ _ _ h).1] at hro
        cases hro
      rw [Function.update_of_ne hne]
      exact hinv.directH2_inv x' u' y' h
    h2_inv := fun x' u' v' h => by
      dsimp only at h ⊢
      rw [h1eq]
      by_cases hq : (VOPRFROQuery.hashOut x' u' : VOPRFROQuery F) = .hashOut x u
      · cases hq
        simp only [Function.update_self, Option.some.injEq] at h
        subst h
        exact ⟨y, rfl, Or.inr hInt⟩
      · rw [Function.update_of_ne hq] at h
        exact hinv.h2_inv x' u' v' h
    pending_inv := fun sess hp => by
      dsimp only
      rw [h1eq]
      exact hinv.pending_inv sess hp
    honest_resp := fun h01 resp hr => by
      dsimp only
      rw [h1eq]
      exact hinv.honest_resp h01 resp hr }

/-- Invariant preservation of `VRealUInv` across `stepVROFn (.hashOut x u)`. -/
theorem vRealU_keep_ro_hashOut (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (isDirect : Bool) (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    {v : VOPRFROValue} {ro' : VOPRFROQuery F → Option VOPRFROValue}
    (hm : (v, ro') ∈ (stepVROFn F outBits κ (.hashOut x u) g.st.2).support)
    (hInt : isDirect = false →
      ((0 : Fin 2) ∉ C ∧ ∃ t : (ZMod (F.order d))ˣ, vRealH1Of F d g.st.2 x = some t ∧
        u = F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true ∧
        (vRealH1Of F d g.st.2 x).isSome = true)) :
    VRealUInv F C d k
      (if isDirect then vRealGhostUpdate F C d (.hashOut x u) v (g.st.1, ro') g
       else { g with st := (g.st.1, ro') }) := by
  classical
  cases hro : g.st.2 (.hashOut x u) with
  | some v₀ =>
    rw [stepVROFn, RandomOracle.answer_of_some _ g.st.2 (.hashOut x u) v₀ hro] at hm
    supp_cases hm
    cases isDirect with
    | false => exact hinv
    | true =>
      obtain ⟨y, rfl, -⟩ := hinv.h2_inv x u v hro
      have hupd : Function.update g.st.2 (.hashOut x u) (some (.digest y)) = g.st.2 :=
        Function.update_eq_self_iff.mpr hro.symm
      simpa only [↓reduceIte, hupd] using
        vRealU_keep_ro_hashOut_direct F C d k x u g hinv y
  | none =>
    rw [stepVROFn, RandomOracle.answer_of_none _ g.st.2 (.hashOut x u) hro] at hm
    simp only [voprfROSample, pmf_norm] at hm
    supp_cases hm with ⟨y, -, heq⟩
    obtain ⟨hv, hro'⟩ := heq
    rw [hv, hro']
    cases isDirect with
    | true =>
      simpa only [↓reduceIte] using vRealU_keep_ro_hashOut_direct F C d k x u g hinv y
    | false =>
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        vRealU_keep_ro_hashOut_none_internal F C d k x u g hinv hro y (hInt rfl)

/-! ### Step commutation (`vRealU_step_*`) -/

/-- Step commutation for internal `H_chal` queries against `vRealUKernel`. -/
theorem vRealU_step_internal_hashChal (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (tr : DLEQTranscript)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind (fun e =>
        (stepVHChalFn F d tr e.hChal).map fun (cz, hc') => (cz, { e with hChal := hc' })) =
      (stepVROFn F outBits κ (.hashChal d tr) g.st.2).bind fun (v, ro') =>
        (vRealUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' =>
          (((extractVChal (some v) : ℕ) : ZMod (F.order d)), e') := by
  classical
  rw [vRealUKernel, PMF.bind_map]
  cases hro : g.st.2 (.hashChal d tr) with
  | some v =>
    obtain ⟨cz, rfl⟩ := hinv.hChal_inv tr v hro
    have hch : vRealHChalOf F d g.st.2 tr = some cz := vRealHChalOf_chal F d g.st.2 tr cz hro
    rw [stepVROFn, RandomOracle.answer_of_some _ g.st.2 (.hashChal d tr) _ hro]
    simp only [Function.comp_def, vRealToUnified, stepVHChalFn,
      RandomOracle.answer_of_some (fun _ => PMF.uniformOfFintype (ZMod (F.order d)))
        (vRealHChalOf F d g.st.2) tr cz hch,
      PMF.pure_map, PMF.pure_bind, vRealUKernel, extractVChal, ZMod.natCast_zmod_val, PMF.map_comp]
    exact (PMF.bind_pure_comp _ _).symm
  | none =>
    have hch : vRealHChalOf F d g.st.2 tr = none := by simp [vRealHChalOf, hro]
    have h1eq : ∀ cz : ZMod (F.order d),
        vRealH1Of F d (Function.update g.st.2 (.hashChal d tr) (some (.chal cz.val))) =
          vRealH1Of F d g.st.2 := fun _ => vRealH1Of_update_hashChal F d d g.st.2 tr _
    have hupd : ∀ cz : ZMod (F.order d),
        vRealHChalOf F d (Function.update g.st.2 (.hashChal d tr) (some (.chal cz.val))) =
          Function.update (vRealHChalOf F d g.st.2) tr (some cz) := fun cz => by
      funext tr'
      by_cases ht : tr' = tr
      · subst ht
        rw [Function.update_self]
        exact vRealHChalOf_chal F d _ tr' cz (Function.update_self _ _ _)
      · have hne : (VOPRFROQuery.hashChal d tr' : VOPRFROQuery F) ≠ .hashChal d tr := by
          intro h; cases h; exact ht rfl
        simp [vRealHChalOf, Function.update, hne, ht]
    rw [stepVROFn, RandomOracle.answer_of_none _ g.st.2 (.hashChal d tr) hro]
    simp only [Function.comp_def, vRealToUnified, stepVHChalFn,
      RandomOracle.answer_of_none (fun _ => PMF.uniformOfFintype (ZMod (F.order d)))
        (vRealHChalOf F d g.st.2) tr hch,
      voprfROSample, ProbComp.eval_uniform, vRealUKernel, h1eq, extractVChal,
      ZMod.natCast_zmod_val, pmf_norm]
    pmf_swap with cz h1'
    congr 1
    refine Prod.ext rfl (VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl (hupd cz).symm
      ?_ ?_)
    · funext q
      cases q with
      | hashGroup _ _ | hashOut _ _ => simp
      | hashChal d' tr' =>
        by_cases hdd : d' = d
        · subst hdd; simp
        · have hne : (VOPRFROQuery.hashChal d' tr' : VOPRFROQuery F) ≠ .hashChal d tr := by
            intro h; cases h; exact hdd rfl
          simp [Function.update_of_ne hne]
    · funext ⟨tag, _⟩; cases tag <;> simp

private theorem vRealU_step_ro_other (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (q₀ : VOPRFROQuery F)
    (g : VRealGhost F)
    (hstep : ∀ h1', voprfUnifiedNoUsedRO F outBits κ C d k q₀ (vRealToUnified F C d k g h1') =
      (stepVROOtherFn F outBits κ q₀ (vRealToUnified F C d k g h1').roOther).map
        fun (v, ro') => (v, { vRealToUnified F C d k g h1' with roOther := ro' }))
    (hotherEq : (vRealToUnified F C d k g (fun _ => none)).roOther q₀ = g.st.2 q₀)
    (h1eq : ∀ v, vRealH1Of F d (open Classical in Function.update g.st.2 q₀ (some v)) =
      vRealH1Of F d g.st.2)
    (hceq : ∀ v, vRealHChalOf F d (open Classical in Function.update g.st.2 q₀ (some v)) =
      vRealHChalOf F d g.st.2)
    (hroUpd : ∀ h1' v,
      (vRealToUnified F C d k
        { g with st := (g.st.1, open Classical in Function.update g.st.2 q₀ (some v)) }
        h1').roOther =
        open Classical in Function.update (vRealToUnified F C d k g h1').roOther q₀ (some v))
    (htabUpd : ∀ h1' v,
      (vRealToUnified F C d k
        { g with st := (g.st.1, open Classical in Function.update g.st.2 q₀ (some v)) } h1').table =
        (vRealToUnified F C d k g h1').table) :
    (vRealUKernel F C d k g).bind (fun e => voprfUnifiedNoUsedRO F outBits κ C d k q₀ e) =
      (stepVROFn F outBits κ q₀ g.st.2).bind fun (v, ro') =>
        (vRealUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' => (v, e') := by
  classical
  rw [vRealUKernel, PMF.bind_map]
  simp only [Function.comp_def, hstep, stepVROFn, stepVROOtherFn, pmf_norm]
  cases hro : g.st.2 q₀ with
  | some v =>
    have hro' : ∀ h1', RandomOracle.answer (fun q => (voprfROSample F outBits κ q).eval)
        q₀ (vRealToUnified F C d k g h1').roOther =
        PMF.pure (v, (vRealToUnified F C d k g h1').roOther) := fun h1' =>
      RandomOracle.answer_of_some _ _ q₀ v (hotherEq.trans hro)
    simp_rw [hro']
    rw [RandomOracle.answer_of_some _ g.st.2 q₀ v hro]
    simp [vRealUKernel, ← PMF.bind_pure_comp, Function.comp_def]
  | none =>
    have hro' : ∀ h1', RandomOracle.answer (fun q => (voprfROSample F outBits κ q).eval)
        q₀ (vRealToUnified F C d k g h1').roOther =
        (voprfROSample F outBits κ q₀).eval.map fun v =>
          (v, Function.update (vRealToUnified F C d k g h1').roOther q₀ (some v)) := fun h1' =>
      RandomOracle.answer_of_none _ _ q₀ (hotherEq.trans hro)
    simp_rw [hro']
    rw [RandomOracle.answer_of_none _ g.st.2 q₀ hro]
    simp only [vRealUKernel, h1eq, pmf_norm]
    pmf_swap with v h1'
    congr 1
    exact Prod.ext rfl (VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (hceq v).symm (hroUpd h1' v).symm (htabUpd h1' v).symm)

/-- Step commutation for direct `hashChal` random-oracle queries. -/
theorem vRealU_step_ro_hashChal (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (tr : DLEQTranscript)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind
        (fun e => voprfUnifiedNoUsedRO F outBits κ C d k (.hashChal d' tr) e) =
      (stepVROFn F outBits κ (.hashChal d' tr) g.st.2).bind fun (v, ro') =>
        (vRealUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' => (v, e') := by
  classical
  by_cases hdd : (F.encDesc d' == F.encDesc d) = true
  · have heq : d' = d := F.encDesc.injective (beq_iff_eq.mp hdd)
    subst heq
    have hch := congrArg (PMF.map fun (cz, e') => (VOPRFROValue.chal cz.val, e'))
      (vRealU_step_internal_hashChal F outBits κ C d' k tr g hinv)
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, voprfUnifiedNoUsedRO,
      beq_self_eq_true, ↓reduceIte] at hch ⊢
    refine hch.trans ?_
    peel_binds p
    obtain ⟨cz, hveq, -⟩ := stepVROFn_hashChal_mem F outBits κ d' g.st.2 hinv.hChal_inv tr p_mem
    simp [hveq, extractVChal]
  · have hne : d' ≠ d := fun h => hdd (by simp [h])
    refine vRealU_step_ro_other F outBits κ C d k (.hashChal d' tr) g
      (fun _ => by simp [voprfUnifiedNoUsedRO, hdd]) (by simp [vRealToUnified, hne])
      (fun _ => vRealH1Of_update_hashChal F d d' g.st.2 tr _)
      (fun _ => vRealHChalOf_update_other F d g.st.2 (fun _ h => by cases h; exact hne rfl) _)
      (fun _ _ => by
        funext q
        cases q with
        | hashGroup _ _ | hashOut _ _ => simp [vRealToUnified]
        | hashChal d'' tr'' =>
          by_cases hq : (VOPRFROQuery.hashChal d'' tr'' : VOPRFROQuery F) = .hashChal d' tr
          · cases hq; simp [vRealToUnified, hne]
          · simp [vRealToUnified, Function.update_of_ne hq])
      (fun _ _ => by funext ⟨tag, _⟩; cases tag <;> simp [vRealToUnified])

private theorem vRealU_step_ro_hashGroup_eq (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind
        (fun e => voprfUnifiedNoUsedRO F outBits κ C d k (.hashGroup d x) e) =
      (stepVROFn F outBits κ (.hashGroup d x) g.st.2).bind fun (v, ro') =>
        (vRealUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' => (v, e') := by
  classical
  rw [vRealUKernel, PMF.bind_map]
  simp only [voprfUnifiedNoUsedRO, beq_self_eq_true, ↓reduceIte, Function.comp_def, stepVROFn,
    voprfROSample, sampleUnitElem, pmf_norm]
  cases hro : g.st.2 (.hashGroup d x) with
  | some v =>
    obtain ⟨t, rfl⟩ := hinv.h1_inv x v hro
    have ht0 : vRealH1Of F d g.st.2 x = some t := vRealH1Of_encode F d g.st.2 x t hro
    rw [RandomOracle.answer_of_some _ g.st.2 (.hashGroup d x) _ hro]
    simp only [PMF.pure_bind, vRealUKernel, PMF.map_comp, Function.comp_def]
    peel_binds h1'
    have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t ht0
    simp [stepH1Fn, RandomOracle.answer_of_some _ h1' x t ht', vRealToUnified]
  | none =>
    have ht0 : vRealH1Of F d g.st.2 x = none := by simp [vRealH1Of, hro]
    have hupd : ∀ t : (ZMod (F.order d))ˣ,
        vRealH1Of F d (Function.update g.st.2 (.hashGroup d x)
          (some (.groupElem (F.encode d (t • F.generator d))))) =
        Function.update (vRealH1Of F d g.st.2) x (some t) := fun t => by
      funext x'
      by_cases hx : x' = x
      · subst hx
        rw [Function.update_self]
        exact vRealH1Of_encode F d _ x' t (Function.update_self _ _ _)
      · have hne : (VOPRFROQuery.hashGroup d x' : VOPRFROQuery F) ≠ .hashGroup d x := fun h => by
          cases h
          exact hx rfl
        simp [vRealH1Of, Function.update, hne, hx]
    have hsame : ∀ h1' v, vRealToUnified F C d k { g with st := (g.st.1,
        Function.update g.st.2 (.hashGroup d x) (some v)) } h1' =
        vRealToUnified F C d k g h1' := by
      intro h1' v
      refine VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
      · exact vRealHChalOf_update_other F d g.st.2 (fun _ => by simp) _
      · funext q
        cases q with
        | hashOut _ _ | hashChal _ _ => simp [vRealToUnified]
        | hashGroup d'' x'' =>
          by_cases h1 : d'' = d
          · subst h1
            simp [vRealToUnified]
          · simp [vRealToUnified, h1]
      · funext ⟨tag, _⟩
        cases tag <;> simp [vRealToUnified]
    trans ((preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).bind fun h1' =>
        stepH1Fn F d x h1').map fun (t, h1'') =>
          (.groupElem (F.encode d (t • F.generator d)), vRealToUnified F C d k g h1'')
    · rw [PMF.map_bind]
      peel_binds h1'
      rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
      have htr := stepH1Fn_vRealToUnified F C d k g hinv h1'_mem x fun t s =>
        PMF.pure (VOPRFROValue.groupElem (F.encode d (t • F.generator d)), s)
      refine (congrArg (PMF.bind (stepH1Fn F d x (vRealToUnified F C d k g h1').h1))
        (funext fun ⟨_, _⟩ => rfl)).trans (htr.trans ?_)
      exact congrArg (PMF.bind (stepH1Fn F d x h1')) (funext fun ⟨_, _⟩ => rfl)
    · dsimp only [preH1, stepH1Fn]
      rw [RandomOracle.answerList_bind_answer,
        RandomOracle.answer_of_none _ g.st.2 (.hashGroup d x) hro,
        RandomOracle.answer_of_none _ _ x ht0, PMF.map_bind, PMF.bind_map]
      simp only [vRealUKernel, preH1, ProbComp.eval_uniform, pmf_norm, hupd, hsame]

/-- Step commutation for direct `hashGroup` random-oracle queries. -/
theorem vRealU_step_ro_hashGroup (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (x : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind
        (fun e => voprfUnifiedNoUsedRO F outBits κ C d k (.hashGroup d' x) e) =
      (stepVROFn F outBits κ (.hashGroup d' x) g.st.2).bind fun (v, ro') =>
        (vRealUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' => (v, e') := by
  classical
  by_cases hdd : (F.encDesc d' == F.encDesc d) = true
  · have heq : d' = d := F.encDesc.injective (beq_iff_eq.mp hdd)
    subst heq
    exact vRealU_step_ro_hashGroup_eq F outBits κ C d' k x g hinv
  · have hne : d' ≠ d := fun h => hdd (by simp [h])
    refine vRealU_step_ro_other F outBits κ C d k (.hashGroup d' x) g
      (fun _ => by simp [voprfUnifiedNoUsedRO, hdd]) (by simp [vRealToUnified, hne])
      (fun _ => vRealH1Of_update_other F d g.st.2 (fun _ h => by cases h; exact hne rfl) _)
      (fun _ => vRealHChalOf_update_other F d g.st.2 (fun _ h => by cases h) _)
      (fun _ _ => by
        funext q
        cases q with
        | hashOut _ _ | hashChal _ _ => simp [vRealToUnified]
        | hashGroup d'' x'' =>
          by_cases hq : (VOPRFROQuery.hashGroup d'' x'' : VOPRFROQuery F) = .hashGroup d' x
          · cases hq; simp [vRealToUnified, hne]
          · simp [vRealToUnified, Function.update_of_ne hq])
      (fun _ _ => by funext ⟨tag, _⟩; cases tag <;> simp [vRealToUnified])

open Classical in
private theorem vRealU_step_ro_hashOut_none_body (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (x u : List Bool) (g : VRealGhost F) (hro : g.st.2 (.hashOut x u) = none)
    (hneed : vNeedsH1 F C d u) (h1'' : List Bool → Option (ZMod (F.order d))ˣ)
    (t : (ZMod (F.order d))ˣ) (ht : h1'' x = some t) :
    (if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        (stepTableFn outBits κ (some (unblindWord F d (.ofUnit t) u), x)
          (vRealToUnified F C d k g h1'').table).map fun (y, tab') =>
            (VOPRFROValue.digest y, { vRealToUnified F C d k g h1'' with
              table := tab', h2 := Function.update g.directH2 (x, u) (some y) })
      else if u == F.encode d ((k * (t : ZMod (F.order d))) • F.generator d) then
        (stepTableFn outBits κ (none, x) (vRealToUnified F C d k g h1'').table).map
          fun (y, tab') => (VOPRFROValue.digest y, { vRealToUnified F C d k g h1'' with
            table := tab', h2 := Function.update g.directH2 (x, u) (some y) })
      else
        (dyadicSample outBits κ).eval.map fun y =>
          (VOPRFROValue.digest y, { vRealToUnified F C d k g h1'' with
            h2 := Function.update g.directH2 (x, u) (some y) })) =
      (dyadicSample outBits κ).eval.map fun y => (.digest y, vRealToUnified F C d k {
        st := (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y))),
        h2Xs := x :: g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) } h1'') := by
  by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
  · have hu : F.isElem (d, u) = true := (hneed.resolve_left fun h => h h01.1).2.2
    have htn : (vRealToUnified F C d k g h1'').table
        (some (unblindWord F d (.ofUnit t) u), x) = none := by
      simp [vRealToUnified, h01.1, h01.2, isElem_unblindWord F d (.ofUnit t) hu, ht,
        blindWord_unblindWord F d t hu, hro]
    simp only [h01.1, h01.2, not_false_eq_true, and_self, ↓reduceIte, stepTableFn,
      RandomOracle.answer_of_none _ _ _ htn, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_)
    exact vRealToUnified_update_ro_table F C d k
      { g with h2Xs := x :: g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) }
      h1'' x u t ht y (some (unblindWord F d (.ofUnit t) u)) (Or.inr ⟨h01.1, h01.2, hu, rfl⟩)
      inferInstance
  · have h0 : (0 : Fin 2) ∉ C := hneed.resolve_right fun h => h01 ⟨h.1, h.2.1⟩
    by_cases hu : (u == F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) = true
    · have hu' := beq_iff_eq.mp hu
      have htn : (vRealToUnified F C d k g h1'').table (none, x) = none := by
        simp [vRealToUnified, h0, ht, ← hu', hro]
      simp only [h01, hu, ↓reduceIte, stepTableFn, RandomOracle.answer_of_none _ _ _ htn,
        PMF.map_comp, Function.comp_def]
      refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_)
      exact vRealToUnified_update_ro_table F C d k
        { g with h2Xs := x :: g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) }
        h1'' x u t ht y none (Or.inl ⟨h0, rfl, hu'⟩) inferInstance
    · simp only [h01, hu, Bool.false_eq_true, ↓reduceIte]
      refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_)
      exact (vRealToUnified_update_ro_hashOut F C d k
        { g with h2Xs := x :: g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) }
        h1'' x u y fun t' ht' => ⟨fun _ heq => hu (by
          have : t' = t := Option.some.inj (ht'.symm.trans ht)
          subst this; simp [heq]), fun h => absurd h.1 h0⟩).symm

open Classical in
private theorem vRealU_step_ro_hashOut_none_need (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (x u : List Bool) (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    (hd2 : g.directH2 (x, u) = none) (hro : g.st.2 (.hashOut x u) = none)
    (hneed : vNeedsH1 F C d u) :
    (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).bind
        (fun h1' => voprfUnifiedNoUsedRO F outBits κ C d k (.hashOut x u)
          (vRealToUnified F C d k g h1')) =
      (dyadicSample outBits κ).eval.bind fun y =>
        (vRealUKernel F C d k (vRealGhostUpdate F C d (.hashOut x u) (.digest y)
          (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y)))
          g)).map fun e' => (.digest y, e') := by
  have hro0 : ∀ y, vRealH1Of F d (Function.update g.st.2 (.hashOut x u) (some (.digest y))) =
      vRealH1Of F d g.st.2 := fun _ => vRealH1Of_update_hashOut F d g.st.2 x u _
  trans ((preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).bind fun h1' => stepH1Fn F d x h1').bind
      fun (_, h1'') => (dyadicSample outBits κ).eval.map fun y =>
        (.digest y, vRealToUnified F C d k {
          st := (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y))),
          h2Xs := x :: g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) } h1'')
  · rw [PMF.bind_bind]
    peel_binds h1'
    have hh2 : (vRealToUnified F C d k g h1').h2 (x, u) = none := hd2
    rcases hneed with h0 | ⟨h0, h1, hu⟩
    · have h01 : ¬ ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) := fun h => h0 h.1
      simp only [voprfUnifiedNoUsedRO, hh2, h0, false_and, not_false_eq_true, ↓reduceIte]
      refine (stepH1Fn_vRealToUnified F C d k g hinv h1'_mem x fun t s =>
        if u == F.encode d ((k * (t : ZMod (F.order d))) • F.generator d) then
          (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
            (VOPRFROValue.digest y,
              { s with table := tab', h2 := Function.update g.directH2 (x, u) (some y) })
        else
          (dyadicSample outBits κ).eval.map fun y =>
            (.digest y, { s with h2 := Function.update g.directH2 (x, u) (some y) })).trans ?_
      peel_binds p
      simpa only [h01, ↓reduceIte] using vRealU_step_ro_hashOut_none_body F outBits κ C d k x u g
        hro (Or.inl h0) p.2 p.1 (stepH1Fn_support F d x h1' p_mem)
    · simp only [voprfUnifiedNoUsedRO, hh2, h0, h1, hu, not_false_eq_true, and_self, ↓reduceIte]
      refine (stepH1Fn_vRealToUnified F C d k g hinv h1'_mem x fun t s =>
        (stepTableFn outBits κ (some (unblindWord F d (.ofUnit t) u), x) s.table).map
          fun (y, tab') =>
            (VOPRFROValue.digest y,
              { s with table := tab', h2 := Function.update g.directH2 (x, u) (some y) })).trans ?_
      peel_binds p
      simpa only [h0, h1, not_false_eq_true, and_self, ↓reduceIte] using
        vRealU_step_ro_hashOut_none_body F outBits κ C d k x u g hro (Or.inr ⟨h0, h1, hu⟩)
          p.2 p.1 (stepH1Fn_support F d x h1' p_mem)
  · dsimp only [preH1, stepH1Fn]
    rw [RandomOracle.answerList_bind_answer]
    simp only [pmf_norm, vRealGhostUpdate, vRealUKernel, hneed, ↓reduceIte,
      hro0, preH1, RandomOracle.answerList_cons]
    pmf_swap

open Classical in
private theorem vRealU_step_ro_hashOut_none (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) (hd2 : g.directH2 (x, u) = none)
    (hro : g.st.2 (.hashOut x u) = none) :
    (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).bind
        (fun h1' => voprfUnifiedNoUsedRO F outBits κ C d k (.hashOut x u)
          (vRealToUnified F C d k g h1')) =
      (dyadicSample outBits κ).eval.bind fun y =>
        (vRealUKernel F C d k (vRealGhostUpdate F C d (.hashOut x u) (.digest y)
          (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y)))
          g)).map fun e' => (.digest y, e') := by
  by_cases hneed : vNeedsH1 F C d u
  · exact vRealU_step_ro_hashOut_none_need F outBits κ C d k x u g hinv hd2 hro hneed
  · have hro0 : ∀ y, vRealH1Of F d (Function.update g.st.2 (.hashOut x u) (some (.digest y))) =
        vRealH1Of F d g.st.2 := fun _ => vRealH1Of_update_hashOut F d g.st.2 x u _
    have h0 : (0 : Fin 2) ∈ C := by by_contra h; exact hneed (Or.inl h)
    have hnot01e : ∀ _ : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C, F.isElem (d, u) = false := fun h01 =>
      Bool.eq_false_iff.mpr fun he => hneed (Or.inr ⟨h01.1, h01.2, he⟩)
    simp only [vRealGhostUpdate, vRealUKernel, hneed, hro0, ↓reduceIte, PMF.map_comp,
      Function.comp_def]
    have hstep : ∀ h1',
        voprfUnifiedNoUsedRO F outBits κ C d k (.hashOut x u) (vRealToUnified F C d k g h1') =
        (dyadicSample outBits κ).eval.bind fun y =>
          PMF.pure (.digest y, vRealToUnified F C d k {
            st := (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y))),
            h2Xs := g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) } h1') := by
      intro h1'
      have hh2 : (vRealToUnified F C d k g h1').h2 (x, u) = none := hd2
      simp only [voprfUnifiedNoUsedRO, hh2, h0, not_true_eq_false, ↓reduceIte]
      split_ifs with h01 he
      · simp [hnot01e ⟨h0, h01.2⟩] at he
      all_goals
        rw [← PMF.bind_pure_comp]
        congr 1
        funext y
        dsimp only [Function.comp_def]
        congr 1
        refine Prod.ext rfl ?_
        have hno := vRealToUnified_update_ro_hashOut F C d k g h1' x u y
          fun _ _ => ⟨fun h => absurd h0 h, hnot01e⟩
        exact VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (congrArg VOPRFUnifiedState.hChal hno).symm
          (congrArg VOPRFUnifiedState.roOther hno).symm
          (congrArg VOPRFUnifiedState.table hno).symm
    simp only [hstep]
    pmf_swap

/-- Step commutation for direct `hashOut` random-oracle queries. -/
theorem vRealU_step_ro_hashOut (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind
        (fun e => voprfUnifiedNoUsedRO F outBits κ C d k (.hashOut x u) e) =
      (stepVROFn F outBits κ (.hashOut x u) g.st.2).bind fun (v, ro') =>
        (vRealUKernel F C d k (vRealGhostUpdate F C d (.hashOut x u) v (g.st.1, ro') g)).map
          fun e' => (v, e') := by
  classical
  rw [vRealUKernel, PMF.bind_map]
  cases hd2 : g.directH2 (x, u) with
  | some y =>
    obtain ⟨hro, hmem⟩ := hinv.directH2_inv x u y hd2
    have hupd : Function.update g.directH2 (x, u) (some y) = g.directH2 :=
      Function.update_eq_self_iff.mpr hd2.symm
    have hres : preH1 F d (if vNeedsH1 F C d u then x :: g.h2Xs else g.h2Xs)
        (vRealH1Of F d g.st.2) = preH1 F d g.h2Xs (vRealH1Of F d g.st.2) := by
      split_ifs with hn
      · exact RandomOracle.answerList_cons_of_mem _ (hmem hn) _
      · rfl
    simp only [Function.comp_def, voprfUnifiedNoUsedRO, vRealToUnified, hd2, stepVROFn,
      RandomOracle.answer_of_some _ g.st.2 (.hashOut x u) _ hro, PMF.pure_bind,
      vRealGhostUpdate, vRealUKernel, hupd, hres, PMF.map_comp]
    exact (PMF.bind_pure_comp _ _).symm
  | none =>
    cases hro : g.st.2 (.hashOut x u) with
    | none =>
      simp only [Function.comp_def, stepVROFn,
        RandomOracle.answer_of_none _ g.st.2 (.hashOut x u) hro, voprfROSample, pmf_norm]
      exact vRealU_step_ro_hashOut_none F outBits κ C d k x u g hinv hd2 hro
    | some v =>
      obtain ⟨y, rfl, hdir | hrest⟩ := hinv.h2_inv x u v hro
      · rw [hd2] at hdir; cases hdir
      · have ⟨t₀, ht₀, hbranch⟩ : ∃ t₀, vRealH1Of F d g.st.2 x = some t₀ ∧
            ∀ h1', h1' x = some t₀ →
              voprfUnifiedNoUsedRO F outBits κ C d k (.hashOut x u)
                  (vRealToUnified F C d k g h1') =
                PMF.pure (.digest y, vRealToUnified F C d k
                  (vRealGhostUpdate F C d (.hashOut x u) (.digest y) g.st g) h1') := by
          rcases hrest with ⟨h0, t₀, ht₀, huEq⟩ | ⟨h0, h1, hu, hsome⟩
          · exact ⟨t₀, ht₀, fun h1' ht' => by
              simp [voprfUnifiedNoUsedRO, vRealToUnified, vRealGhostUpdate, hd2, h0, stepH1Fn,
                stepTableFn, RandomOracle.answer_of_some, ht', ← huEq, hro]⟩
          · cases h0' : vRealH1Of F d g.st.2 x with
            | none => simp [h0'] at hsome
            | some t₀ =>
              exact ⟨t₀, rfl, fun h1' ht' => by
                simp [voprfUnifiedNoUsedRO, vRealToUnified, vRealGhostUpdate, hd2, h0, h1, hu,
                  stepH1Fn, stepTableFn, RandomOracle.answer_of_some, ht',
                  isElem_unblindWord F d (.ofUnit t₀) hu, blindWord_unblindWord F d t₀ hu, hro]⟩
        have hres : preH1 F d (if vNeedsH1 F C d u then x :: g.h2Xs else g.h2Xs)
            (vRealH1Of F d g.st.2) = preH1 F d g.h2Xs (vRealH1Of F d g.st.2) := by
          split_ifs <;> [exact RandomOracle.answerList_cons_of_some _ g.h2Xs ht₀; rfl]
        simp only [Function.comp_def, stepVROFn,
          RandomOracle.answer_of_some _ g.st.2 (.hashOut x u) _ hro, PMF.pure_bind,
          vRealGhostUpdate, vRealUKernel, hres, PMF.map_comp]
        peel_binds h1'
        exact hbranch h1' ((RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t₀ ht₀)

/-- Step commutation for internal `H₂` queries against `stepTableFn` and `vRealUKernel`. -/
theorem vRealU_step_internal_hashOut (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    (x u : List Bool) (t : (ZMod (F.order d))ˣ) (ht0 : vRealH1Of F d g.st.2 x = some t)
    (tag : Option (List Bool))
    (htag : ((0 : Fin 2) ∉ C ∧ tag = none ∧
        u = F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true ∧
        tag = some (unblindWord F d (.ofUnit t) u))) :
    (vRealUKernel F C d k g).bind (fun e => (stepTableFn outBits κ (tag, x) e.table).map
        fun (y, tab') => (y, { e with table := tab' })) =
      (stepVROFn F outBits κ (.hashOut x u) g.st.2).bind fun (v, ro') =>
        (vRealUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' =>
          (extractVDigest (some v), e') := by
  classical
  rw [vRealUKernel, PMF.bind_map]
  cases hro : g.st.2 (.hashOut x u) with
  | some v =>
    obtain ⟨y, rfl, -⟩ := hinv.h2_inv x u v hro
    simp only [Function.comp_def, stepVROFn,
      RandomOracle.answer_of_some _ g.st.2 (.hashOut x u) _ hro, PMF.pure_bind,
      vRealUKernel, extractVDigest, PMF.map_comp]
    peel_binds h1'
    have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t ht0
    rcases htag with ⟨h0, rfl, rfl⟩ | ⟨h0, h1, hu, rfl⟩
    · simp [stepTableFn, RandomOracle.answer_of_some, vRealToUnified, h0, ht', hro]
    · simp [stepTableFn, RandomOracle.answer_of_some, vRealToUnified, h0, h1,
        isElem_unblindWord F d (.ofUnit t) hu, ht', blindWord_unblindWord F d t hu, hro]
  | none =>
    have hro0 : ∀ y, vRealH1Of F d (Function.update g.st.2 (.hashOut x u) (some (.digest y))) =
        vRealH1Of F d g.st.2 := fun _ => vRealH1Of_update_hashOut F d g.st.2 x u _
    simp only [Function.comp_def, stepVROFn,
      RandomOracle.answer_of_none _ g.st.2 (.hashOut x u) hro, voprfROSample, pmf_norm,
      vRealUKernel, extractVDigest, hro0]
    trans (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).bind fun h1' =>
        (dyadicSample outBits κ).eval.bind fun y =>
          PMF.pure (y, vRealToUnified F C d k { g with st := (g.st.1,
            Function.update g.st.2 (.hashOut x u) (some (.digest y))) } h1')
    · peel_binds h1'
      have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t ht0
      have htn : (vRealToUnified F C d k g h1').table (tag, x) = none := by
        rcases htag with ⟨h0, rfl, rfl⟩ | ⟨h0, h1, hu, rfl⟩
        · simp [vRealToUnified, h0, ht', hro]
        · simp [vRealToUnified, h0, h1, isElem_unblindWord F d (.ofUnit t) hu, ht',
            blindWord_unblindWord F d t hu, hro]
      simp only [stepTableFn, RandomOracle.answer_of_none _ _ _ htn, PMF.map_comp]
      peel_binds y
      exact congrArg PMF.pure
        (Prod.ext rfl (vRealToUnified_update_ro_table F C d k g h1' x u t ht' y tag htag _))
    · pmf_swap


end Cslib.Crypto.Protocols.UC.VOPRF

end
