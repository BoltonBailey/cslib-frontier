/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Unified
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.GhostKernel
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Real-Side Unified Flagged Coupling and Until-Bad Bound for Hashed-DH (`2HashDH`) UC OPRF

This module couples the function-table real execution `realFnHandler` (`Model.lean`) of `oprfReal`
to the `isReal = true` branch of `OracleComp.withBadFlag (unifiedStep F outBits κ C d k true)`
(`Unified.lean`) for every static corruption set `C : Finset (Fin 2)` (`eval_realFn_eq_unified`),
and derives:

* Immediate exact UC execution equality whenever the server is corrupted (`0 ∈ C`), in particular
  exact obliviousness / zero distinguishing advantage for corrupted server (`C = {0}`) and both-
  corrupted execution equality (`C = {0, 1}`) with no hardness
  assumptions (`eval_exec_oprf_of_serverCorrupt`).
* The universal until-bad advantage bound `advantage_oprf_le_bad`, bounding UC indistinguishability
  for arbitrary `C` by `Game.succProbability` of the unified `FlagBad` event via
  `unified_identicalUntilBad` and `ProbOracleComp.IdenticalUntilBad`.

These results are original local-model lemmas and couplings in the typed pull and programmable
random-oracle UC model, adapted to the [BonehShoup2023] Theorem 4.7 game-hopping interface
(`IdenticalUntilBad`); no cited theorem is claimed. Honest-server Gap-CDH and one-more Gap-DH
bad-event reductions (`C = ∅`, `C = {1}`) and strict machine PPT remain tracked in `#8377`, `#5293`,
and `#11047`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.eval_realFn_eq_unified`: for every `C`, `d`, and `k`,
  `realFnHandler` matches `withBadFlag (unifiedStep F outBits κ C d k true)` in output law.
* `Cslib.Crypto.Protocols.UC.OPRF.eval_exec_oprf_of_serverCorrupt`: exact real/ideal UC execution
  equality whenever `(0 : Fin 2) ∈ C`.
* `Cslib.Crypto.Protocols.UC.OPRF.advantage_oprf_le_bad`: universal bound on real-vs-ideal UC
  distinguishing advantage by the unified `FlagBad` success probability.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.7 (difference lemma, `IdenticalUntilBad`) and Section 11.6.3, pp. 454–456 (`OPRF1`):
  background for the `IdenticalUntilBad` interface and the `OPRF1` protocol coupled here (no
  cited theorem is claimed).
* [R. Canetti, *Universally Composable Security*][Canetti2020] (ePrint 2000/067, Feb 11, 2020
  revision): Sections 4.3.1–4.3.2 (dummy adversary and black-box simulation), background for the
  static-corruption UC execution equality (no cited theorem is claimed).
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Dropping `used` on the `isReal = true` unified branch

The real ghost state cannot compute the ideal `used` ticket counter before pre-resolving `H₁`;
`unifiedNoUsedRO` and `unifiedNoUsed` therefore drop `used` and the bad flag while
`unifiedUnflagged_true_drop_used` projects `unifiedUnflagged ... true` onto them. -/

open Classical in
private noncomputable def unifiedNoUsedRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (roQ : OPRFROQuery F) (s : UnifiedState F d) : PMF (OPRFROValue × UnifiedState F d) :=
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then
      (stepH1Fn F d x s.h1).map fun (t, h1') =>
        (.groupElem (F.encode d (t • F.generator d)), { s with h1 := h1' })
    else
      (stepH1OtherFn F d' x s.h1Other).map fun (w, ho') =>
        (.groupElem w, { s with h1Other := ho' })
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
          if u == F.encode d ((k * t) • F.generator d) then
            (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
              (.digest y, { s with
                h1 := h1', table := tab', h2 := Function.update s.h2 (x, u) (some y) })
          else
            (dyadicSample outBits κ).eval.map fun y =>
              (.digest y, { s with h1 := h1', h2 := Function.update s.h2 (x, u) (some y) })
      else
        (dyadicSample outBits κ).eval.map fun y =>
          (.digest y, { s with h2 := Function.update s.h2 (x, u) (some y) })

private noncomputable def unifiedNoUsed (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (UnifiedState F d) PMF (OPRFExecSpec F q)
  | .inr (.inr (.inr (.inl (i, roQ)))), s =>
    if i ∈ C then
      (unifiedNoUsedRO F outBits κ C d k roQ s).map fun (v, s') => (.inr (.inr (.inl (some v))), s')
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr roQ))), s =>
    (unifiedNoUsedRO F outBits κ C d k roQ s).map fun (v, s') => (.inr (.inr (.inr v)), s')
  | q, s => unifiedUnflagged F outBits κ C d k true q s

private theorem unifiedROStep_true_drop_used (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (roQ : OPRFROQuery F) (s : UnifiedState F d) :
    ((unifiedROStep F outBits κ C d k true roQ s).map (Prod.map id Prod.fst)).map
        (Prod.map id fun s' : UnifiedState F d => { s' with used := 0 }) =
      unifiedNoUsedRO F outBits κ C d k roQ { s with used := 0 } := by
  cases roQ with
  | hashGroup d' x =>
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true <;>
      simp [unifiedROStep, unifiedNoUsedRO, hdd, PMF.map_comp, Function.comp_def]
  | hashOut x u =>
    simp only [unifiedROStep, unifiedNoUsedRO]
    cases s.h2 (x, u) with
    | some _ => simp [PMF.pure_map]
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · by_cases he : F.isElem (d, u) = true <;>
          simp [h01, he, PMF.map_bind, PMF.map_comp, Function.comp_def]
      · by_cases h0 : (0 : Fin 2) ∉ C
        · simp only [h0, false_and, not_false_eq_true, ↓reduceIte, PMF.map_bind, PMF.map_comp,
            Function.comp_def]
          congr 1
          funext ⟨t, h1'⟩
          by_cases hu : (u == F.encode d ((k * t) • F.generator d)) = true
          · by_cases hc : (1 : Fin 2) ∈ C ∧ s.used < s.allowed <;>
              simp [hu, hc, PMF.map_comp, Function.comp_def]
          · simp [hu, PMF.map_comp, Function.comp_def]
        · simp [h01, h0, PMF.map_comp, Function.comp_def]

private theorem unifiedUnflagged_true_drop_used (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    {α : Type} (P : ProbOracleComp (OPRFExecSpec F) α) :
    (ProbOracleComp.runWith (unifiedUnflagged F outBits κ C d k true) P {}).map Prod.fst =
      (ProbOracleComp.runWith (unifiedNoUsed F outBits κ C d k) P {}).map Prod.fst := by
  let zeroUsed : UnifiedState F d → UnifiedState F d := fun s => { s with used := 0 }
  refine ProbOracleComp.runWith_map_fst_of_represent _ _ zeroUsed (fun q s => ?_) P {}
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · by_cases hi : i ∈ C
    · simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, hi, zeroUsed]
    · by_cases h0 : i = 0
      · subst h0
        cases x <;> simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, hi, zeroUsed, pmf_norm]
      · cases x with
        | eval inp =>
          cases hp : s.pending <;>
            simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, hi, h0, hp, zeroUsed, pmf_norm]
        | params | poll | serverEval _ | allow =>
          simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, hi, h0, zeroUsed]
  · simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, zeroUsed]
  · cases netQ with
    | readParams | readBlinded | readResponse =>
      simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, zeroUsed]
    | deliverToServer a =>
      simp only [unifiedUnflagged, unifiedStep, unifiedNoUsed, zeroUsed]
      split_ifs <;> simp
    | deliverToClient b =>
      cases hp : s.pending with
      | none => simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, hp, zeroUsed]
      | some p =>
        simp only [unifiedUnflagged, unifiedStep, unifiedNoUsed, hp, zeroUsed]
        split_ifs <;> simp [hp, PMF.map_comp, Function.comp_def]
  · by_cases hi : i ∈ C
    · simp only [unifiedUnflagged, unifiedStep, unifiedNoUsed, hi, ↓reduceIte, PMF.map_comp]
      have := congrArg (PMF.map fun p => ((.inr (.inr (.inl (some p.1))) :
        RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)), p.2))
        (unifiedROStep_true_drop_used F outBits κ C d k roQ s)
      simpa only [PMF.map_comp, Function.comp_def, Prod.map, id_eq] using this
    · simp [unifiedUnflagged, unifiedStep, unifiedNoUsed, hi, zeroUsed]
  · simp only [unifiedUnflagged, unifiedStep, unifiedNoUsed, PMF.map_comp]
    have := congrArg (PMF.map fun p => ((.inr (.inr (.inr p.1)) :
      RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)), p.2))
      (unifiedROStep_true_drop_used F outBits κ C d k roQ s)
    simpa only [PMF.map_comp, Function.comp_def, Prod.map, id_eq] using this

/-! ### Ghost state, `RealUInv`, kernel `realUKernel`, and `realFnHandler` unfoldings -/

private structure RealGhost (F : DecodablePrimeOrderGroupFamily) : Type where
  st : OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue)
  h2Xs : List (List Bool) := []
  directH2 : List Bool × List Bool → Option ℕ := fun _ => none

private def needsH1 (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc)
    (u : List Bool) : Prop :=
  (0 : Fin 2) ∉ C ∨ ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true)

open Classical in
private noncomputable def realGhostUpdate (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (roQ : OPRFROQuery F) (v : OPRFROValue)
    (st' : OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue)) (g : RealGhost F) :
    RealGhost F :=
  match roQ, v with
  | .hashOut x u, .digest y =>
    { st := st',
      h2Xs := if needsH1 F C d u then x :: g.h2Xs else g.h2Xs,
      directH2 := Function.update g.directH2 (x, u) (some y) }
  | _, _ => { g with st := st' }

private noncomputable def realGhostNext (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      OPRFExecSpec F q → OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue) →
      RealGhost F → RealGhost F
  | .inr (.inr (.inr (.inl (i, roQ)))), .inr (.inr (.inl (some v))), st', g =>
    if i ∈ C then realGhostUpdate F C d roQ v st' g else { g with st := st' }
  | .inr (.inr (.inr (.inr roQ))), .inr (.inr (.inr v)), st', g =>
    realGhostUpdate F C d roQ v st' g
  | _, _, st', g => { g with st := st' }

private theorem realGhostNext_st (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (r : OPRFExecSpec F q) (st' : OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue))
    (g : RealGhost F) :
    (realGhostNext F C d q r st' g).st = st' := by
  rcases q with _ | (_ | (_ | (⟨i, roQ⟩ | roQ)))
  · rfl
  · rfl
  · rfl
  · rcases r with _ | (_ | (opt | _)) <;> try rfl
    cases opt with
    | none => rfl
    | some v =>
      dsimp only [realGhostNext]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]; cases roQ <;> cases v <;> rfl
      · simp only [hi, ↓reduceIte]
  · rcases r with _ | (_ | (_ | v)) <;> try rfl
    cases roQ <;> cases v <;> rfl

private noncomputable def realGhostHandler (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (RealGhost F) PMF (OPRFExecSpec F q) :=
  fun q g => (realFnHandler F outBits κ C q g.st).map fun (r, st') =>
    (r, realGhostNext F C d q r st' g)

private noncomputable def realH1Of (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : OPRFROQuery F → Option OPRFROValue) (x : List Bool) : Option (ZMod (F.order d))ˣ :=
  (ro (.hashGroup d x)).bind fun
    | .groupElem w => decodeUnitDlog F d w
    | .digest _ => none

private theorem realH1Of_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : OPRFROQuery F → Option OPRFROValue) (x : List Bool) (t : (ZMod (F.order d))ˣ)
    (h : ro (.hashGroup d x) = some (.groupElem (F.encode d (t • F.generator d)))) :
    realH1Of F d ro x = some t := by
  simp [realH1Of, h, decodeUnitDlog_encode]

private theorem realH1Of_update_other (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : OPRFROQuery F → Option OPRFROValue) {q : OPRFROQuery F}
    (hq : ∀ x, q ≠ .hashGroup d x) (v : Option OPRFROValue) :
    realH1Of F d (open Classical in Function.update ro q v) = realH1Of F d ro := by
  classical
  funext x
  simp [realH1Of, Function.update_of_ne (Ne.symm (hq x))]

private theorem realH1Of_update_hashOut (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ro : OPRFROQuery F → Option OPRFROValue) (x u : List Bool) (v : Option OPRFROValue) :
    realH1Of F d (open Classical in Function.update ro (.hashOut x u) v) = realH1Of F d ro :=
  realH1Of_update_other F d ro (fun _ h => by cases h) v

private structure RealUInv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (g : RealGhost F) : Prop where
  desc_eq : g.st.1.desc = d
  key_eq : g.st.1.key = k.val
  serverCorrupt_resp : (0 : Fin 2) ∈ C → g.st.1.serverResp = none
  clientCorrupt_pending : (1 : Fin 2) ∈ C → g.st.1.clientPending = none
  h1_inv : ∀ x v, g.st.2 (.hashGroup d x) = some v →
    ∃ t : (ZMod (F.order d))ˣ, v = .groupElem (F.encode d (t • F.generator d))
  h1Other_inv : ∀ d' x v, d' ≠ d → g.st.2 (.hashGroup d' x) = some v → ∃ w, v = .groupElem w
  directH2_inv : ∀ x u y, g.directH2 (x, u) = some y →
    g.st.2 (.hashOut x u) = some (.digest y) ∧ (needsH1 F C d u → x ∈ g.h2Xs)
  h2_inv : ∀ x u v, g.st.2 (.hashOut x u) = some v →
    ∃ y, v = .digest y ∧
      (g.directH2 (x, u) = some y ∨
        ((0 : Fin 2) ∉ C ∧ ∃ t : (ZMod (F.order d))ˣ, realH1Of F d g.st.2 x = some t ∧
          u = F.encode d ((k * t) • F.generator d)) ∨
        ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true ∧
          (realH1Of F d g.st.2 x).isSome = true))
  pending_inv : ∀ sess, g.st.1.clientPending = some sess →
    ∃ r : (ZMod (F.order d))ˣ, sess.blind = .ofUnit r ∧
      ∃ t : (ZMod (F.order d))ˣ, realH1Of F d g.st.2 sess.input = some t ∧
        sess.blindedMsg = F.encode d ((r * t) • F.generator d)
  honest_resp : ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) → ∀ b, g.st.1.serverResp = some b →
    ∃ sess r t, g.st.1.clientPending = some sess ∧ sess.blind = .ofUnit r ∧
      realH1Of F d g.st.2 sess.input = some t ∧
      b = F.encode d ((k * ((r * t : (ZMod (F.order d))ˣ) : ZMod (F.order d))) • F.generator d)

open Classical in
private noncomputable def realToUnified (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) : UnifiedState F d where
  allowed := g.st.1.allowed
  used := 0
  serverUsed := g.st.1.used
  pending := g.st.1.clientPending.map fun sess =>
    (sess.input, decodeUnit F d sess.blind * (h1' sess.input).getD 1)
  resp := g.st.1.serverResp
  ready := g.st.1.clientReady
  h1 := h1'
  h1Other q := match q with
    | .hashGroup d' x =>
      if F.encDesc d' == F.encDesc d then none
      else (g.st.2 (.hashGroup d' x)).bind fun | .groupElem w => some w | _ => none
    | .hashOut _ _ => none
  h2 := g.directH2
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
          (g.st.2 (.hashOut x (F.encode d ((k * t) • F.generator d)))).bind fun
            | .digest y => some y | _ => none
      else none

private noncomputable def realUKernel (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F) : PMF (UnifiedState F d) :=
  (preH1 F d g.h2Xs (realH1Of F d g.st.2)).map (realToUnified F C d k g)

private theorem realFnHandler_inl_serverEval (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hi : (0 : Fin 2) ∉ C)
    (inp : List Bool) (p : OPRFProtoState F) (ro : OPRFROQuery F → Option OPRFROValue) :
    realFnHandler F outBits κ C (.inl (0, .serverEval inp)) (p, ro) =
      (stepROFn F outBits κ (.hashGroup p.desc inp) ro).bind fun (v₁, ro₁) =>
        (stepROFn F outBits κ
            (.hashOut inp (F.smul (p.desc, p.key, extractGroupElem (some v₁)))) ro₁).map
          fun (v₂, ro₂) => (some (.value (extractDigest (some v₂))), (p, ro₂)) := by
  simp only [realFnHandler, oprfHybridHandle, callRO, fnPartyRO, hi, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    Equiv.prodAssoc, Equiv.coe_fn_mk, pmf_norm, ← PMF.bind_pure_comp]

private theorem realFnHandler_inl_eval_none (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hi : (1 : Fin 2) ∉ C)
    (inp : List Bool) {p : OPRFProtoState F} (hp : p.clientPending = none)
    (ro : OPRFROQuery F → Option OPRFROValue) :
    realFnHandler F outBits κ C (.inl (1, .eval inp)) (p, ro) =
      (stepROFn F outBits κ (.hashGroup p.desc inp) ro).bind fun (v, ro') =>
        (PMF.uniformOfFintype (ZMod (F.order p.desc))ˣ).map fun r =>
          (none, ({ p with
            clientPending := some {
              input := inp, blind := .ofUnit r,
              blindedMsg := blindWord F p.desc (.ofUnit r) (extractGroupElem (some v)) },
            clientReady := none }, ro')) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [realFnHandler, oprfHybridHandle, callRO, fnPartyRO, hi, h10, hp, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbComp.eval_uniform, Equiv.prodAssoc, Equiv.coe_fn_mk, pmf_norm,
    ← PMF.bind_pure_comp]

private theorem allowDeliverToClient_parts {F : DecodablePrimeOrderGroupFamily}
    {C : Finset (Fin 2)} {d : F.Desc} {resp : Option (List Bool)} {b : List Bool}
    (h : allowDeliverToClient F C d resp b = true) :
    (1 : Fin 2) ∉ C ∧ ((0 : Fin 2) ∉ C → resp = some b) ∧ F.isElem (d, b) = true := by
  simp only [allowDeliverToClient, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, fun h0 => by simpa [h0, beq_iff_eq] using h.1.2, h.2⟩

private theorem realFnHandler_net_deliverClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (b : List Bool)
    {p : OPRFProtoState F} {sess : ClientSession} (hp : p.clientPending = some sess)
    (hallow : allowDeliverToClient F C p.desc p.serverResp b = true)
    (ro : OPRFROQuery F → Option OPRFROValue) :
    realFnHandler F outBits κ C (.inr (.inr (.inl (.deliverToClient b)))) (p, ro) =
      (stepROFn F outBits κ (.hashOut sess.input (unblindWord F p.desc sess.blind b)) ro).map
        fun (v, ro') =>
          (.inr (.inl .ack), ({ p with
            serverResp := if (0 : Fin 2) ∈ C then p.serverResp else none,
            clientPending := none,
            clientReady := some (extractDigest (some v)) }, ro')) := by
  have h1 : (1 : Fin 2) ∉ C := (allowDeliverToClient_parts hallow).1
  simp only [realFnHandler, oprfHybridHandle, callRO, fnPartyRO, hp, hallow, h1, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    pmf_norm, ← PMF.bind_pure_comp]

private theorem stepROFn_hashGroup_mem (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (ro : OPRFROQuery F → Option OPRFROValue)
    (hroInv : ∀ x v, ro (.hashGroup d x) = some v →
      ∃ t : (ZMod (F.order d))ˣ, v = .groupElem (F.encode d (t • F.generator d)))
    (x : List Bool) {v : OPRFROValue} {ro' : OPRFROQuery F → Option OPRFROValue}
    (hmem : (v, ro') ∈ (stepROFn F outBits κ (.hashGroup d x) ro).support) :
    ∃ t : (ZMod (F.order d))ˣ,
      v = .groupElem (F.encode d (t • F.generator d)) ∧ realH1Of F d ro' x = some t := by
  classical
  cases hro : ro (.hashGroup d x) with
  | some v₀ =>
    rw [stepROFn, RandomOracle.answer_of_some _ ro (.hashGroup d x) v₀ hro] at hmem
    supp_cases hmem
    obtain ⟨t, ht⟩ := hroInv _ _ hro
    exact ⟨t, ht, realH1Of_encode F d _ x t (by simpa [ht] using hro)⟩
  | none =>
    rw [stepROFn, RandomOracle.answer_of_none _ ro (.hashGroup d x) hro] at hmem
    supp_cases hmem [oprfROSample, sampleUnitElem] with ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl, rfl⟩
    exact ⟨t, rfl, realH1Of_encode F d _ x t (by simp)⟩

-- Explicit `dec` parameter bridges the classical and structural `DecidableEq` instances used in
-- `stepH1Fn` (`RandomOracle.answer`) vs. `realToUnified`.
private theorem realToUnified_update_h1 (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F) (hinv : RealUInv F C d k g)
    {h1' : List Bool → Option (ZMod (F.order d))ˣ}
    (hm : h1' ∈ (preH1 F d g.h2Xs (realH1Of F d g.st.2)).support)
    {x : List Bool} (hx : h1' x = none) (t : (ZMod (F.order d))ˣ)
    (dec : DecidableEq (List Bool)) :
    { realToUnified F C d k g h1' with h1 := @Function.update _ _ dec h1' x (some t) } =
      realToUnified F C d k g (@Function.update _ _ dec h1' x (some t)) := by
  classical
  have ⟨hkeep, hdom⟩ :=
    @RandomOracle.mem_support_answerList _ _ instDecidableEqList _ g.h2Xs (realH1Of F d g.st.2) _ hm
  have hnoH2 : ∀ u, needsH1 F C d u → g.st.2 (.hashOut x u) = none := by
    intro u hneed
    cases hro : g.st.2 (.hashOut x u) with
    | none => rfl
    | some v =>
      obtain ⟨y, rfl, hdir | ⟨-, t₀, ht₀, -⟩ | ⟨-, -, -, hs⟩⟩ := hinv.h2_inv x u v hro
      · have := hdom x ((hinv.directH2_inv x u y hdir).2 hneed)
        simp [hx] at this
      · have := hkeep x t₀ ht₀
        simp [hx] at this
      · cases h0 : realH1Of F d g.st.2 x with
        | none => simp [h0] at hs
        | some t₀ =>
          have := hkeep x t₀ h0
          simp [hx] at this
  refine UnifiedState.ext rfl rfl rfl ?_ rfl rfl rfl rfl rfl ?_
  · cases hp : g.st.1.clientPending with
    | none => simp [realToUnified, hp]
    | some sess =>
      obtain ⟨r, -, t₀, ht₀, -⟩ := hinv.pending_inv sess hp
      have hne : sess.input ≠ x := fun h => by
        subst h
        have := hkeep sess.input t₀ ht₀
        simp [hx] at this
      simp [realToUnified, hp, Function.update, hne]
  · funext ⟨tag, x'⟩
    by_cases hxx : x' = x
    · subst hxx
      cases tag with
      | none =>
        by_cases h0 : (0 : Fin 2) ∉ C
        · simp [realToUnified, Function.update, h0, hx, hnoH2 _ (Or.inl h0)]
        · simp [realToUnified, h0]
      | some w =>
        by_cases hc : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, w) = true
        · have hw' := isElem_blindWord F d (.ofUnit t) hc.2.2
          simp [realToUnified, Function.update, hc, hx, hnoH2 _ (Or.inr ⟨hc.1, hc.2.1, hw'⟩)]
        · simp [realToUnified, hc]
    · cases tag <;> simp [realToUnified, Function.update, hxx]

private theorem stepH1Fn_realToUnified (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (hinv : RealUInv F C d k g) {h1' : List Bool → Option (ZMod (F.order d))ˣ}
    (hm : h1' ∈ (preH1 F d g.h2Xs (realH1Of F d g.st.2)).support)
    (x : List Bool) {β : Type}
    (cont : (ZMod (F.order d))ˣ → UnifiedState F d → PMF β) :
    (stepH1Fn F d x (realToUnified F C d k g h1').h1).bind (fun (t, h1'') =>
        cont t { realToUnified F C d k g h1' with h1 := h1'' }) =
      (stepH1Fn F d x h1').bind fun (t, h1'') =>
        cont t (realToUnified F C d k g h1'') := by
  classical
  have hh1 : (realToUnified F C d k g h1').h1 = h1' := rfl
  rw [hh1]
  cases hx : h1' x with
  | some t =>
    simp only [stepH1Fn, RandomOracle.answer_of_some _ h1' x t hx, PMF.pure_bind]
    rfl
  | none =>
    simp only [stepH1Fn, RandomOracle.answer_of_none _ h1' x hx, PMF.bind_map, Function.comp_def]
    congr 1
    funext t
    rw [realToUnified_update_h1 F C d k g hinv hm hx t _]

open Classical in
private theorem realToUnified_table_update_hashOut_ne (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) (x u : List Bool) (y : ℕ)
    (tag' : Option (List Bool)) (x' : List Bool)
    (hnone : (0 : Fin 2) ∉ C → tag' = none → ∀ t', h1' x' = some t' →
      (OPRFROQuery.hashOut x' (F.encode d ((k * t') • F.generator d)) : OPRFROQuery F) ≠
        .hashOut x u)
    (hsome : ∀ w, (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, w) = true →
      tag' = some w → ∀ t', h1' x' = some t' →
      (OPRFROQuery.hashOut x' (blindWord F d (.ofUnit t') w) : OPRFROQuery F) ≠ .hashOut x u) :
    (realToUnified F C d k { g with st := (g.st.1,
        Function.update g.st.2 (.hashOut x u) (some (.digest y))) } h1').table (tag', x') =
      (realToUnified F C d k g h1').table (tag', x') := by
  cases tag' with
  | none =>
    by_cases h0 : (0 : Fin 2) ∉ C
    · simp only [realToUnified, h0]
      cases hx' : h1' x' with
      | none => rfl
      | some t' => simp [Function.update_of_ne (hnone h0 rfl t' hx')]
    · simp [realToUnified, h0]
  | some w =>
    by_cases hc : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, w) = true
    · simp only [realToUnified, hc]
      cases hx' : h1' x' with
      | none => rfl
      | some t' => simp [Function.update_of_ne (hsome w hc rfl t' hx')]
    · simp [realToUnified, hc]

private theorem realToUnified_update_ro_hashOut (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) (x u : List Bool) (y : ℕ)
    (h1x : ∀ t, h1' x = some t →
      ((0 : Fin 2) ∉ C → u ≠ F.encode d ((k * t) • F.generator d)) ∧
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C → F.isElem (d, u) = false)) :
    realToUnified F C d k { g with st := (g.st.1, open Classical in
        Function.update g.st.2 (.hashOut x u) (some (.digest y))) } h1' =
      realToUnified F C d k g h1' := by
  classical
  refine UnifiedState.ext rfl rfl rfl rfl rfl rfl rfl ?_ rfl ?_
  · funext q
    cases q <;> simp [realToUnified]
  · funext ⟨tag', x'⟩
    refine realToUnified_table_update_hashOut_ne F C d k g h1' x u y tag' x'
      (fun h0 _ t' hx' h => by cases h; exact (h1x t' hx').1 h0 rfl)
      (fun w hc _ t' hx' h => by
        cases h
        have h1 := isElem_blindWord F d (.ofUnit t') hc.2.2
        have h2 := (h1x t' hx').2 ⟨hc.1, hc.2.1⟩
        simp [h1] at h2)

-- Explicit `dec` parameter bridges classical vs. structural `DecidableEq` on `stepTableFn` keys.
private theorem realToUnified_update_ro_table (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (h1' : List Bool → Option (ZMod (F.order d))ˣ) (x u : List Bool) (t : (ZMod (F.order d))ˣ)
    (ht : h1' x = some t) (y : ℕ) (tag : Option (List Bool))
    (htag : ((0 : Fin 2) ∉ C ∧ tag = none ∧ u = F.encode d ((k * t) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true ∧
        tag = some (unblindWord F d (.ofUnit t) u)))
    (dec : DecidableEq (Option (List Bool) × List Bool)) :
    { realToUnified F C d k g h1' with
        table := @Function.update _ _ dec (realToUnified F C d k g h1').table (tag, x) (some y) } =
      realToUnified F C d k { g with st := (g.st.1, open Classical in
        Function.update g.st.2 (.hashOut x u) (some (.digest y))) } h1' := by
  classical
  refine UnifiedState.ext rfl rfl rfl rfl rfl rfl rfl ?_ rfl ?_
  · funext q
    cases q <;> simp [realToUnified]
  · funext ⟨tag', x'⟩
    by_cases hk : (tag', x') = (tag, x)
    · cases hk
      rcases htag with ⟨h0, rfl, rfl⟩ | ⟨h0, h1, hu, rfl⟩
      · simp [Function.update, realToUnified, h0, ht]
      · simp [Function.update, realToUnified, h0, h1, isElem_unblindWord F d (.ofUnit t) hu, ht,
          blindWord_unblindWord F d t hu]
    · simp only [Function.update, hk, ↓reduceDIte]
      refine (realToUnified_table_update_hashOut_ne F C d k g h1' x u y tag' x'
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

/-! ### Invariant preservation helpers on `oprfRO` queries -/

private theorem realU_keep_ro_hashGroup (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (x : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g)
    {v : OPRFROValue} {ro' : OPRFROQuery F → Option OPRFROValue}
    (hm : (v, ro') ∈ (stepROFn F outBits κ (.hashGroup d' x) g.st.2).support) :
    RealUInv F C d k { g with st := (g.st.1, ro') } := by
  classical
  cases hro : g.st.2 (.hashGroup d' x) with
  | some v₀ =>
    rw [stepROFn, RandomOracle.answer_of_some _ g.st.2 (.hashGroup d' x) v₀ hro] at hm
    supp_cases hm
    exact hinv
  | none =>
    rw [stepROFn, RandomOracle.answer_of_none _ g.st.2 (.hashGroup d' x) hro] at hm
    simp only [oprfROSample, sampleUnitElem, ProbComp.eval_uniform, pmf_norm] at hm
    supp_cases hm with ⟨t, -, heq⟩
    cases heq
    have hkeep : ∀ x' t', realH1Of F d g.st.2 x' = some t' →
        realH1Of F d (Function.update g.st.2 (.hashGroup d' x)
          (some (.groupElem (F.encode d' (t • F.generator d'))))) x' = some t' := by
      intro x' t' ht'
      by_cases hq : (OPRFROQuery.hashGroup d x' : OPRFROQuery F) = .hashGroup d' x
      · cases hq
        simp [realH1Of, hro] at ht'
      · simp only [realH1Of, Function.update_of_ne hq]
        exact ht'
    refine { hinv with
      h1_inv := fun x' v' h => by
        dsimp only at h
        by_cases hq : (OPRFROQuery.hashGroup d x' : OPRFROQuery F) = .hashGroup d' x
        · cases hq
          simp only [Function.update_self, Option.some.injEq] at h
          exact ⟨t, h.symm⟩
        · rw [Function.update_of_ne hq] at h
          exact hinv.h1_inv x' v' h,
      h1Other_inv := fun d'' x' v' hne h => by
        dsimp only at h
        by_cases hq : (OPRFROQuery.hashGroup d'' x' : OPRFROQuery F) = .hashGroup d' x
        · cases hq
          simp only [Function.update_self, Option.some.injEq] at h
          exact ⟨_, h.symm⟩
        · rw [Function.update_of_ne hq] at h
          exact hinv.h1Other_inv d'' x' v' hne h,
      directH2_inv := fun x' u' y h => by
        dsimp only
        rw [Function.update_of_ne (by intro h'; cases h')]
        exact hinv.directH2_inv x' u' y h,
      h2_inv := fun x' u' v' h => by
        dsimp only at h
        rw [Function.update_of_ne (by intro h'; cases h')] at h
        obtain ⟨y, rfl, h1 | ⟨h0, t', ht', hu⟩ | ⟨h0, h1', hu, hs⟩⟩ := hinv.h2_inv x' u' v' h
        · exact ⟨y, rfl, Or.inl h1⟩
        · exact ⟨y, rfl, Or.inr (Or.inl ⟨h0, t', hkeep _ _ ht', hu⟩)⟩
        · cases h0r : realH1Of F d g.st.2 x' with
          | none => simp [h0r] at hs
          | some t' => exact ⟨y, rfl, Or.inr (Or.inr ⟨h0, h1', hu, by rw [hkeep _ _ h0r]; rfl⟩)⟩,
      pending_inv := fun sess hp => by
        obtain ⟨r, hr, t', ht', hm'⟩ := hinv.pending_inv sess hp
        exact ⟨r, hr, t', hkeep _ _ ht', hm'⟩,
      honest_resp := fun h01 b hb => by
        obtain ⟨sess, r, t', hp, hr, ht', hb'⟩ := hinv.honest_resp h01 b hb
        exact ⟨sess, r, t', hp, hr, hkeep _ _ ht', hb'⟩ }

open Classical in
private theorem realU_keep_ro_hashOut_none_direct (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) (y : ℕ) :
    RealUInv F C d k (realGhostUpdate F C d (.hashOut x u) (.digest y)
      (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y))) g) := by
  have h1eq := realH1Of_update_hashOut F d g.st.2 x u (some (.digest y))
  simp only [realGhostUpdate]
  refine { hinv with
    h1_inv := fun x' v' h => by
      dsimp only at h
      rw [Function.update_of_ne (by intro h'; cases h')] at h
      exact hinv.h1_inv x' v' h,
    h1Other_inv := fun d'' x' v' hne h => by
      dsimp only at h
      rw [Function.update_of_ne (by intro h'; cases h')] at h
      exact hinv.h1Other_inv d'' x' v' hne h,
    directH2_inv := fun x' u' y' h => by
      dsimp only at h ⊢
      by_cases hp : (x', u') = (x, u)
      · cases hp
        simp only [Function.update_self, Option.some.injEq] at h
        subst h
        exact ⟨by simp, fun hn => by simp [hn]⟩
      · rw [Function.update_of_ne hp] at h
        have hne : (OPRFROQuery.hashOut x' u' : OPRFROQuery F) ≠ .hashOut x u := by
          intro h'
          cases h'
          exact hp rfl
        rw [Function.update_of_ne hne]
        refine ⟨(hinv.directH2_inv _ _ _ h).1, fun hn => ?_⟩
        split_ifs
        · exact List.mem_cons_of_mem _ ((hinv.directH2_inv _ _ _ h).2 hn)
        · exact (hinv.directH2_inv _ _ _ h).2 hn,
    h2_inv := fun x' u' v' h => by
      dsimp only at h ⊢
      rw [h1eq]
      by_cases hp : (x', u') = (x, u)
      · cases hp
        simp only [Function.update_self, Option.some.injEq] at h
        subst h
        exact ⟨y, rfl, Or.inl (by simp)⟩
      · have hne : (OPRFROQuery.hashOut x' u' : OPRFROQuery F) ≠ .hashOut x u := by
          intro h'
          cases h'
          exact hp rfl
        rw [Function.update_of_ne hne] at h
        obtain ⟨y', rfl, hor⟩ := hinv.h2_inv x' u' v' h
        refine ⟨y', rfl, hor.imp_left fun h' => ?_⟩
        rwa [Function.update_of_ne hp],
    pending_inv := fun sess hp => by
      dsimp only
      rw [h1eq]
      exact hinv.pending_inv sess hp,
    honest_resp := fun h01 b hb => by
      dsimp only
      rw [h1eq]
      exact hinv.honest_resp h01 b hb }

open Classical in
private theorem realU_keep_ro_hashOut_none_internal (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g)
    (hro : g.st.2 (.hashOut x u) = none) (y : ℕ)
    (hInt : ((0 : Fin 2) ∉ C ∧ ∃ t : (ZMod (F.order d))ˣ, realH1Of F d g.st.2 x = some t ∧
        u = F.encode d ((k * t) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true ∧
        (realH1Of F d g.st.2 x).isSome = true)) :
    RealUInv F C d k { g with st := (g.st.1,
      Function.update g.st.2 (.hashOut x u) (some (.digest y))) } := by
  have h1eq := realH1Of_update_hashOut F d g.st.2 x u (some (.digest y))
  refine { hinv with
    h1_inv := fun x' v' h => by
      dsimp only at h
      rw [Function.update_of_ne (by intro h'; cases h')] at h
      exact hinv.h1_inv x' v' h,
    h1Other_inv := fun d'' x' v' hne h => by
      dsimp only at h
      rw [Function.update_of_ne (by intro h'; cases h')] at h
      exact hinv.h1Other_inv d'' x' v' hne h,
    directH2_inv := fun x' u' y' h => by
      dsimp only at h ⊢
      have hne : (OPRFROQuery.hashOut x' u' : OPRFROQuery F) ≠ .hashOut x u := by
        intro h'
        cases h'
        rw [(hinv.directH2_inv _ _ _ h).1] at hro
        cases hro
      rw [Function.update_of_ne hne]
      exact hinv.directH2_inv x' u' y' h,
    h2_inv := fun x' u' v' h => by
      dsimp only at h ⊢
      rw [h1eq]
      by_cases hq : (OPRFROQuery.hashOut x' u' : OPRFROQuery F) = .hashOut x u
      · cases hq
        simp only [Function.update_self, Option.some.injEq] at h
        subst h
        exact ⟨y, rfl, Or.inr hInt⟩
      · rw [Function.update_of_ne hq] at h
        exact hinv.h2_inv x' u' v' h,
    pending_inv := fun sess hp => by
      dsimp only
      rw [h1eq]
      exact hinv.pending_inv sess hp,
    honest_resp := fun h01 b hb => by
      dsimp only
      rw [h1eq]
      exact hinv.honest_resp h01 b hb }

private theorem realU_keep_ro_hashOut (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (isDirect : Bool) (g : RealGhost F) (hinv : RealUInv F C d k g)
    {v : OPRFROValue} {ro' : OPRFROQuery F → Option OPRFROValue}
    (hm : (v, ro') ∈ (stepROFn F outBits κ (.hashOut x u) g.st.2).support)
    (hInt : isDirect = false →
      ((0 : Fin 2) ∉ C ∧ ∃ t : (ZMod (F.order d))ˣ, realH1Of F d g.st.2 x = some t ∧
        u = F.encode d ((k * t) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true ∧
        (realH1Of F d g.st.2 x).isSome = true)) :
    RealUInv F C d k
      (if isDirect then realGhostUpdate F C d (.hashOut x u) v (g.st.1, ro') g
       else { g with st := (g.st.1, ro') }) := by
  classical
  cases hro : g.st.2 (.hashOut x u) with
  | some v₀ =>
    rw [stepROFn, RandomOracle.answer_of_some _ g.st.2 (.hashOut x u) v₀ hro] at hm
    supp_cases hm
    cases isDirect with
    | false => exact hinv
    | true =>
      obtain ⟨y, rfl, -⟩ := hinv.h2_inv x u v hro
      have hupd : Function.update g.st.2 (.hashOut x u) (some (.digest y)) = g.st.2 :=
        Function.update_eq_self_iff.mpr hro.symm
      simpa only [↓reduceIte, hupd] using
        realU_keep_ro_hashOut_none_direct F C d k x u g hinv y
  | none =>
    rw [stepROFn, RandomOracle.answer_of_none _ g.st.2 (.hashOut x u) hro] at hm
    simp only [oprfROSample, pmf_norm] at hm
    supp_cases hm with ⟨y, -, heq⟩
    obtain ⟨hv, hro'⟩ := heq
    rw [hv, hro']
    cases isDirect with
    | true =>
      simpa only [↓reduceIte] using realU_keep_ro_hashOut_none_direct F C d k x u g hinv y
    | false =>
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        realU_keep_ro_hashOut_none_internal F C d k x u g hinv hro y (hInt rfl)

/-! ### Remaining step commutation (`realU_step_*`) -/

private theorem realU_step_ro_hashGroup_eq (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind (fun e => unifiedNoUsedRO F outBits κ C d k (.hashGroup d x) e) =
      (stepROFn F outBits κ (.hashGroup d x) g.st.2).bind fun (v, ro') =>
        (realUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' => (v, e') := by
  classical
  rw [realUKernel, PMF.bind_map]
  simp only [unifiedNoUsedRO, beq_self_eq_true, ↓reduceIte, Function.comp_def, stepROFn,
    oprfROSample, sampleUnitElem, pmf_norm]
  cases hro : g.st.2 (.hashGroup d x) with
  | some v =>
    obtain ⟨t, rfl⟩ := hinv.h1_inv x v hro
    have ht0 : realH1Of F d g.st.2 x = some t := realH1Of_encode F d g.st.2 x t hro
    rw [RandomOracle.answer_of_some _ g.st.2 (.hashGroup d x) _ hro]
    simp only [PMF.pure_bind, realUKernel, PMF.map_comp, Function.comp_def]
    peel_binds h1'
    have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t ht0
    simp [stepH1Fn, RandomOracle.answer_of_some _ h1' x t ht', realToUnified]
  | none =>
    have ht0 : realH1Of F d g.st.2 x = none := by simp [realH1Of, hro]
    have hupd : ∀ t : (ZMod (F.order d))ˣ,
        realH1Of F d (Function.update g.st.2 (.hashGroup d x)
          (some (.groupElem (F.encode d (t • F.generator d))))) =
        Function.update (realH1Of F d g.st.2) x (some t) := fun t => by
      funext x'
      by_cases hx : x' = x
      · subst hx
        rw [Function.update_self]
        exact realH1Of_encode F d _ x' t (Function.update_self _ _ _)
      · have hne : (OPRFROQuery.hashGroup d x' : OPRFROQuery F) ≠ .hashGroup d x := by
          intro h
          cases h
          exact hx rfl
        simp [realH1Of, Function.update, hne, hx]
    have hsame : ∀ h1' v, realToUnified F C d k { g with st := (g.st.1,
        Function.update g.st.2 (.hashGroup d x) (some v)) } h1' =
        realToUnified F C d k g h1' := by
      intro h1' v
      refine UnifiedState.ext rfl rfl rfl rfl rfl rfl rfl ?_ rfl ?_
      · funext q
        cases q with
        | hashOut _ _ => rfl
        | hashGroup d'' x'' =>
          by_cases h1 : d'' = d <;> simp [realToUnified, h1]
      · funext ⟨tag, _⟩
        cases tag <;> simp [realToUnified]
    trans ((preH1 F d g.h2Xs (realH1Of F d g.st.2)).bind fun h1' =>
        stepH1Fn F d x h1').map fun (t, h1'') =>
          (.groupElem (F.encode d (t • F.generator d)), realToUnified F C d k g h1'')
    · rw [PMF.map_bind]
      peel_binds h1'
      rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
      have htr := stepH1Fn_realToUnified F C d k g hinv h1'_mem x fun t s =>
        PMF.pure (OPRFROValue.groupElem (F.encode d (t • F.generator d)), s)
      refine (congrArg (PMF.bind (stepH1Fn F d x (realToUnified F C d k g h1').h1))
        (funext fun ⟨_, _⟩ => rfl)).trans (htr.trans ?_)
      exact congrArg (PMF.bind (stepH1Fn F d x h1')) (funext fun ⟨_, _⟩ => rfl)
    · dsimp only [preH1, stepH1Fn]
      rw [RandomOracle.answerList_bind_answer,
        RandomOracle.answer_of_none _ g.st.2 (.hashGroup d x) hro,
        RandomOracle.answer_of_none _ _ x ht0, PMF.map_bind, PMF.bind_map]
      simp only [realUKernel, preH1, ProbComp.eval_uniform, pmf_norm, hupd, hsame]

private theorem realU_step_ro_hashGroup (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (x : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind (fun e => unifiedNoUsedRO F outBits κ C d k (.hashGroup d' x) e) =
      (stepROFn F outBits κ (.hashGroup d' x) g.st.2).bind fun (v, ro') =>
        (realUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' => (v, e') := by
  classical
  by_cases hdd : (F.encDesc d' == F.encDesc d) = true
  · have heq : d' = d := F.encDesc.injective (beq_iff_eq.mp hdd)
    subst heq
    exact realU_step_ro_hashGroup_eq F outBits κ C d' k x g hinv
  · have hne : d' ≠ d := fun h => hdd (by simp [h])
    rw [realUKernel, PMF.bind_map]
    simp only [unifiedNoUsedRO, hdd, Bool.false_eq_true, ↓reduceIte, Function.comp_def, stepROFn,
      stepH1OtherFn, oprfROSample, sampleUnitElem, pmf_norm]
    cases hro : g.st.2 (.hashGroup d' x) with
    | some v =>
      obtain ⟨w, rfl⟩ := hinv.h1Other_inv d' x v hne hro
      rw [RandomOracle.answer_of_some _ g.st.2 (.hashGroup d' x) _ hro]
      simp [realToUnified, hne, hro, RandomOracle.answer_of_some, realUKernel,
        ← PMF.bind_pure_comp, Function.comp_def]
    | none =>
      have hro0 : ∀ (t : (ZMod (F.order d'))ˣ),
          realH1Of F d (Function.update g.st.2 (.hashGroup d' x)
            (some (.groupElem (F.encode d' (t • F.generator d'))))) = realH1Of F d g.st.2 :=
        fun _ => realH1Of_update_other F d g.st.2 (fun _ h => by cases h; exact hne rfl) _
      rw [RandomOracle.answer_of_none _ g.st.2 (.hashGroup d' x) hro]
      simp only [realToUnified, hdd, hro, Bool.false_eq_true, ↓reduceIte, Option.bind_none,
        RandomOracle.answer_of_none, realUKernel, hro0, ProbComp.eval_uniform, pmf_norm]
      pmf_swap with u h1'
      congr 1
      refine Prod.ext rfl (UnifiedState.ext rfl rfl rfl rfl rfl rfl rfl ?_ rfl ?_)
      · funext q
        cases q with
        | hashOut _ _ => simp
        | hashGroup d'' x'' =>
          by_cases hq : (OPRFROQuery.hashGroup d'' x'' : OPRFROQuery F) = .hashGroup d' x
          · cases hq
            simp [hdd]
          · simp [Function.update_of_ne hq]
      · funext ⟨tag, _⟩
        cases tag <;> simp

open Classical in
private theorem realU_step_ro_hashOut_none_body (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (x u : List Bool) (g : RealGhost F) (hro : g.st.2 (.hashOut x u) = none)
    (hneed : needsH1 F C d u) (h1'' : List Bool → Option (ZMod (F.order d))ˣ)
    (t : (ZMod (F.order d))ˣ) (ht : h1'' x = some t) :
    (if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        (stepTableFn outBits κ (some (unblindWord F d (.ofUnit t) u), x)
          (realToUnified F C d k g h1'').table).map fun (y, tab') =>
            (OPRFROValue.digest y, { realToUnified F C d k g h1'' with
              table := tab', h2 := Function.update g.directH2 (x, u) (some y) })
      else if u == F.encode d ((k * t) • F.generator d) then
        (stepTableFn outBits κ (none, x) (realToUnified F C d k g h1'').table).map
          fun (y, tab') => (OPRFROValue.digest y, { realToUnified F C d k g h1'' with
            table := tab', h2 := Function.update g.directH2 (x, u) (some y) })
      else
        (dyadicSample outBits κ).eval.map fun y =>
          (OPRFROValue.digest y, { realToUnified F C d k g h1'' with
            h2 := Function.update g.directH2 (x, u) (some y) })) =
      (dyadicSample outBits κ).eval.map fun y => (.digest y, realToUnified F C d k {
        st := (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y))),
        h2Xs := x :: g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) } h1'') := by
  by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
  · have hu : F.isElem (d, u) = true := hneed.resolve_left (fun h => h h01.1) |>.2.2
    have htn : (realToUnified F C d k g h1'').table (some (unblindWord F d (.ofUnit t) u), x) =
        none := by
      simp [realToUnified, h01.1, h01.2, isElem_unblindWord F d (.ofUnit t) hu, ht,
        blindWord_unblindWord F d t hu, hro]
    simp only [h01.1, h01.2, not_false_eq_true, and_self, ↓reduceIte, stepTableFn,
      RandomOracle.answer_of_none _ _ _ htn, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_)
    exact realToUnified_update_ro_table F C d k
      { g with h2Xs := x :: g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) }
      h1'' x u t ht y (some (unblindWord F d (.ofUnit t) u)) (Or.inr ⟨h01.1, h01.2, hu, rfl⟩)
      inferInstance
  · have h0 : (0 : Fin 2) ∉ C := hneed.resolve_right (fun h => h01 ⟨h.1, h.2.1⟩)
    by_cases hu : (u == F.encode d ((k * t) • F.generator d)) = true
    · have hu' := beq_iff_eq.mp hu
      have htn : (realToUnified F C d k g h1'').table (none, x) = none := by
        simp [realToUnified, h0, ht, ← hu', hro]
      simp only [h01, hu, ↓reduceIte, stepTableFn, RandomOracle.answer_of_none _ _ _ htn,
        PMF.map_comp, Function.comp_def]
      refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_)
      exact realToUnified_update_ro_table F C d k
        { g with h2Xs := x :: g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) }
        h1'' x u t ht y none (Or.inl ⟨h0, rfl, hu'⟩) inferInstance
    · simp only [h01, hu, Bool.false_eq_true, ↓reduceIte]
      refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_)
      exact (realToUnified_update_ro_hashOut F C d k
        { g with h2Xs := x :: g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) }
        h1'' x u y fun t' ht' => ⟨fun _ heq => hu (by
          have : t' = t := Option.some.inj (ht'.symm.trans ht)
          subst this
          simp [heq]), fun h => absurd h.1 h0⟩).symm

open Classical in
private theorem realU_step_ro_hashOut_none_need (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (x u : List Bool) (g : RealGhost F) (hinv : RealUInv F C d k g)
    (hd2 : g.directH2 (x, u) = none) (hro : g.st.2 (.hashOut x u) = none)
    (hneed : needsH1 F C d u) :
    (preH1 F d g.h2Xs (realH1Of F d g.st.2)).bind
        (fun h1' => unifiedNoUsedRO F outBits κ C d k (.hashOut x u)
          (realToUnified F C d k g h1')) =
      (dyadicSample outBits κ).eval.bind fun y =>
        (realUKernel F C d k (realGhostUpdate F C d (.hashOut x u) (.digest y)
          (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y)))
          g)).map fun e' => (.digest y, e') := by
  have hro0 : ∀ y, realH1Of F d (Function.update g.st.2 (.hashOut x u) (some (.digest y))) =
      realH1Of F d g.st.2 := fun y => realH1Of_update_other F d g.st.2 (fun _ h => by cases h) _
  trans ((preH1 F d g.h2Xs (realH1Of F d g.st.2)).bind fun h1' => stepH1Fn F d x h1').bind
      fun (_, h1'') => (dyadicSample outBits κ).eval.map fun y =>
        (.digest y, realToUnified F C d k {
          st := (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y))),
          h2Xs := x :: g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) } h1'')
  · rw [PMF.bind_bind]
    peel_binds h1'
    have hh2 : (realToUnified F C d k g h1').h2 (x, u) = none := hd2
    rcases hneed with h0 | ⟨h0, h1, hu⟩
    · have h01 : ¬ ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) := fun h => h0 h.1
      simp only [unifiedNoUsedRO, hh2, h0, false_and, not_false_eq_true, ↓reduceIte]
      refine (stepH1Fn_realToUnified F C d k g hinv h1'_mem x fun t s =>
        if u == F.encode d ((k * t) • F.generator d) then
          (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
            (OPRFROValue.digest y,
              { s with table := tab', h2 := Function.update g.directH2 (x, u) (some y) })
        else
          (dyadicSample outBits κ).eval.map fun y =>
            (.digest y, { s with h2 := Function.update g.directH2 (x, u) (some y) })).trans ?_
      peel_binds p
      simpa only [h01, ↓reduceIte] using realU_step_ro_hashOut_none_body F outBits κ C d k x u g hro
        (Or.inl h0) p.2 p.1 (stepH1Fn_support F d x h1' p_mem)
    · simp only [unifiedNoUsedRO, hh2, h0, h1, hu, not_false_eq_true, and_self, ↓reduceIte]
      refine (stepH1Fn_realToUnified F C d k g hinv h1'_mem x fun t s =>
        (stepTableFn outBits κ (some (unblindWord F d (.ofUnit t) u), x) s.table).map
          fun (y, tab') =>
            (OPRFROValue.digest y,
              { s with table := tab', h2 := Function.update g.directH2 (x, u) (some y) })).trans ?_
      peel_binds p
      simpa only [h0, h1, not_false_eq_true, and_self, ↓reduceIte] using
        realU_step_ro_hashOut_none_body F outBits κ C d k x u g hro (Or.inr ⟨h0, h1, hu⟩) p.2 p.1
          (stepH1Fn_support F d x h1' p_mem)
  · dsimp only [preH1, stepH1Fn]
    rw [RandomOracle.answerList_bind_answer]
    simp only [pmf_norm, realGhostUpdate, realUKernel, hneed, ↓reduceIte,
      hro0, preH1, RandomOracle.answerList_cons]
    pmf_swap

open Classical in
private theorem realU_step_ro_hashOut_none (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) (hd2 : g.directH2 (x, u) = none)
    (hro : g.st.2 (.hashOut x u) = none) :
    (preH1 F d g.h2Xs (realH1Of F d g.st.2)).bind
        (fun h1' => unifiedNoUsedRO F outBits κ C d k (.hashOut x u)
          (realToUnified F C d k g h1')) =
      (dyadicSample outBits κ).eval.bind fun y =>
        (realUKernel F C d k (realGhostUpdate F C d (.hashOut x u) (.digest y)
          (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y)))
          g)).map fun e' => (.digest y, e') := by
  by_cases hneed : needsH1 F C d u
  · exact realU_step_ro_hashOut_none_need F outBits κ C d k x u g hinv hd2 hro hneed
  · have hro0 : ∀ y, realH1Of F d (Function.update g.st.2 (.hashOut x u) (some (.digest y))) =
        realH1Of F d g.st.2 := fun y => realH1Of_update_other F d g.st.2 (fun _ h => by cases h) _
    have h0 : (0 : Fin 2) ∈ C := by
      by_contra h
      exact hneed (Or.inl h)
    have hnot01e : ∀ _ : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C, F.isElem (d, u) = false := fun h01 =>
      Bool.eq_false_iff.mpr fun he => hneed (Or.inr ⟨h01.1, h01.2, he⟩)
    simp only [realGhostUpdate, realUKernel, hneed, hro0, ↓reduceIte, PMF.map_comp,
      Function.comp_def]
    have hstep : ∀ h1',
        unifiedNoUsedRO F outBits κ C d k (.hashOut x u) (realToUnified F C d k g h1') =
        (dyadicSample outBits κ).eval.bind fun y =>
          PMF.pure (.digest y, realToUnified F C d k {
            st := (g.st.1, Function.update g.st.2 (.hashOut x u) (some (.digest y))),
            h2Xs := g.h2Xs, directH2 := Function.update g.directH2 (x, u) (some y) } h1') := by
      intro h1'
      have hh2 : (realToUnified F C d k g h1').h2 (x, u) = none := hd2
      simp only [unifiedNoUsedRO, hh2, h0, not_true_eq_false, ↓reduceIte]
      split_ifs with h01 he
      · simp [hnot01e ⟨h0, h01.2⟩] at he
      all_goals
        rw [← PMF.bind_pure_comp]
        congr 1
        funext y
        dsimp only [Function.comp_def]
        congr 1
        refine Prod.ext rfl ?_
        have hno := realToUnified_update_ro_hashOut F C d k g h1' x u y
          fun _ _ => ⟨fun h => absurd h0 h, hnot01e⟩
        exact UnifiedState.ext rfl rfl rfl rfl rfl rfl rfl
          (congrArg UnifiedState.h1Other hno).symm rfl (congrArg UnifiedState.table hno).symm
    simp only [hstep]
    pmf_swap

private theorem realU_step_ro_hashOut (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind (fun e => unifiedNoUsedRO F outBits κ C d k (.hashOut x u) e) =
      (stepROFn F outBits κ (.hashOut x u) g.st.2).bind fun (v, ro') =>
        (realUKernel F C d k (realGhostUpdate F C d (.hashOut x u) v (g.st.1, ro') g)).map
          fun e' => (v, e') := by
  classical
  rw [realUKernel, PMF.bind_map]
  cases hd2 : g.directH2 (x, u) with
  | some y =>
    obtain ⟨hro, hmem⟩ := hinv.directH2_inv x u y hd2
    have hupd : Function.update g.directH2 (x, u) (some y) = g.directH2 :=
      Function.update_eq_self_iff.mpr hd2.symm
    have hres : preH1 F d (if needsH1 F C d u then x :: g.h2Xs else g.h2Xs) (realH1Of F d g.st.2) =
        preH1 F d g.h2Xs (realH1Of F d g.st.2) := by
      split_ifs with hn
      · exact RandomOracle.answerList_cons_of_mem _ (hmem hn) _
      · rfl
    simp only [Function.comp_def, unifiedNoUsedRO, realToUnified, hd2, stepROFn,
      RandomOracle.answer_of_some _ g.st.2 (.hashOut x u) _ hro, PMF.pure_bind,
      realGhostUpdate, realUKernel, hupd, hres, PMF.map_comp]
    exact (PMF.bind_pure_comp _ _).symm
  | none =>
    cases hro : g.st.2 (.hashOut x u) with
    | none =>
      simp only [Function.comp_def, stepROFn,
        RandomOracle.answer_of_none _ g.st.2 (.hashOut x u) hro, oprfROSample, pmf_norm]
      exact realU_step_ro_hashOut_none F outBits κ C d k x u g hinv hd2 hro
    | some v =>
      obtain ⟨y, rfl, hdir | hrest⟩ := hinv.h2_inv x u v hro
      · rw [hd2] at hdir
        cases hdir
      · have ⟨t₀, ht₀, hbranch⟩ : ∃ t₀, realH1Of F d g.st.2 x = some t₀ ∧
            ∀ h1', h1' x = some t₀ →
              unifiedNoUsedRO F outBits κ C d k (.hashOut x u) (realToUnified F C d k g h1') =
                PMF.pure (.digest y, realToUnified F C d k
                  (realGhostUpdate F C d (.hashOut x u) (.digest y) g.st g) h1') := by
          rcases hrest with ⟨h0, t₀, ht₀, huEq⟩ | ⟨h0, h1, hu, hsome⟩
          · exact ⟨t₀, ht₀, fun h1' ht' => by
              simp [unifiedNoUsedRO, realToUnified, realGhostUpdate, hd2, h0, stepH1Fn,
                stepTableFn, RandomOracle.answer_of_some, ht', ← huEq, hro]⟩
          · cases h0' : realH1Of F d g.st.2 x with
            | none => simp [h0'] at hsome
            | some t₀ =>
              exact ⟨t₀, rfl, fun h1' ht' => by
                simp [unifiedNoUsedRO, realToUnified, realGhostUpdate, hd2, h0, h1, hu, stepH1Fn,
                  stepTableFn, RandomOracle.answer_of_some, ht',
                  isElem_unblindWord F d (.ofUnit t₀) hu, blindWord_unblindWord F d t₀ hu, hro]⟩
        have hres : preH1 F d (if needsH1 F C d u then x :: g.h2Xs else g.h2Xs)
            (realH1Of F d g.st.2) = preH1 F d g.h2Xs (realH1Of F d g.st.2) := by
          split_ifs <;> [exact RandomOracle.answerList_cons_of_some _ g.h2Xs ht₀; rfl]
        simp only [Function.comp_def, stepROFn,
          RandomOracle.answer_of_some _ g.st.2 (.hashOut x u) _ hro, PMF.pure_bind,
          realGhostUpdate, realUKernel, hres, PMF.map_comp]
        peel_binds h1'
        exact hbranch h1' ((RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t₀ ht₀)

private theorem realU_step_internal_hashOut (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (g : RealGhost F) (hinv : RealUInv F C d k g)
    (x u : List Bool) (t : (ZMod (F.order d))ˣ) (ht0 : realH1Of F d g.st.2 x = some t)
    (tag : Option (List Bool))
    (htag : ((0 : Fin 2) ∉ C ∧ tag = none ∧ u = F.encode d ((k * t) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, u) = true ∧
        tag = some (unblindWord F d (.ofUnit t) u))) :
    (realUKernel F C d k g).bind (fun e => (stepTableFn outBits κ (tag, x) e.table).map
        fun (y, tab') => (y, { e with table := tab' })) =
      (stepROFn F outBits κ (.hashOut x u) g.st.2).bind fun (v, ro') =>
        (realUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' =>
          ((match v with | .digest y => y | _ => 0), e') := by
  classical
  rw [realUKernel, PMF.bind_map]
  cases hro : g.st.2 (.hashOut x u) with
  | some v =>
    obtain ⟨y, rfl, -⟩ := hinv.h2_inv x u v hro
    simp only [Function.comp_def, stepROFn,
      RandomOracle.answer_of_some _ g.st.2 (.hashOut x u) _ hro, PMF.pure_bind,
      realUKernel, PMF.map_comp]
    peel_binds h1'
    have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t ht0
    rcases htag with ⟨h0, rfl, rfl⟩ | ⟨h0, h1, hu, rfl⟩
    · simp [stepTableFn, RandomOracle.answer_of_some, realToUnified, h0, ht', hro]
    · simp [stepTableFn, RandomOracle.answer_of_some, realToUnified, h0, h1,
        isElem_unblindWord F d (.ofUnit t) hu, ht', blindWord_unblindWord F d t hu, hro]
  | none =>
    have hro0 : ∀ y, realH1Of F d (Function.update g.st.2 (.hashOut x u) (some (.digest y))) =
        realH1Of F d g.st.2 := fun y => realH1Of_update_other F d g.st.2 (fun _ h => by cases h) _
    simp only [Function.comp_def, stepROFn,
      RandomOracle.answer_of_none _ g.st.2 (.hashOut x u) hro, oprfROSample, pmf_norm,
      realUKernel, hro0]
    trans (preH1 F d g.h2Xs (realH1Of F d g.st.2)).bind fun h1' =>
        (dyadicSample outBits κ).eval.bind fun y =>
          PMF.pure (y, realToUnified F C d k { g with st := (g.st.1,
            Function.update g.st.2 (.hashOut x u) (some (.digest y))) } h1')
    · peel_binds h1'
      have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t ht0
      have htn : (realToUnified F C d k g h1').table (tag, x) = none := by
        rcases htag with ⟨h0, rfl, rfl⟩ | ⟨h0, h1, hu, rfl⟩
        · simp [realToUnified, h0, ht', hro]
        · simp [realToUnified, h0, h1, isElem_unblindWord F d (.ofUnit t) hu, ht',
            blindWord_unblindWord F d t hu, hro]
      simp only [stepTableFn, RandomOracle.answer_of_none _ _ _ htn, PMF.map_comp]
      peel_binds y
      exact congrArg PMF.pure
        (Prod.ext rfl (realToUnified_update_ro_table F C d k g h1' x u t ht' y tag htag _))
    · pmf_swap

private theorem realU_step_inl_serverEval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (inp : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) (hi : (0 : Fin 2) ∉ C) :
    (realUKernel F C d k g).bind
        (fun e => unifiedNoUsed F outBits κ C d k (.inl (0, .serverEval inp)) e) =
      (realGhostHandler F outBits κ C d (.inl (0, .serverEval inp)) g).bind fun y =>
        (realUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, hi, ↓reduceIte, realGhostHandler,
    realFnHandler_inl_serverEval F outBits κ hi inp g.st.1 g.st.2, hinv.desc_eq, hinv.key_eq,
    realGhostNext, pmf_norm]
  have hh1 := realU_step_ro_hashGroup F outBits κ C d d k inp g hinv
  trans ((realUKernel F C d k g).bind fun e =>
      unifiedNoUsedRO F outBits κ C d k (.hashGroup d inp) e).bind
      fun (_, e₁) => (stepTableFn outBits κ (none, inp) e₁.table).map fun (y, tab') =>
        (some (OPRFOutput.value y), { e₁ with table := tab' })
  · simp only [realUKernel, unifiedNoUsedRO, beq_self_eq_true, ↓reduceIte, pmf_norm]
    congr 1
  · rw [hh1, PMF.bind_bind]
    peel_binds p
    obtain ⟨t, hpeq, ht0⟩ := stepROFn_hashGroup_mem F outBits κ d g.st.2 hinv.h1_inv inp p_mem
    have heval : F.smul (d, k.val, F.encode d (t • F.generator d)) =
        F.encode d ((k * t) • F.generator d) := by
      rw [F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def, smul_smul]
    dsimp only [extractGroupElem]
    rw [hpeq, heval]
    have hinv₁ := realU_keep_ro_hashGroup F outBits κ C d d k inp g hinv p_mem
    have hint := realU_step_internal_hashOut F outBits κ C d k _ hinv₁ inp _ t ht0 none
      (Or.inl ⟨hi, rfl, rfl⟩)
    have hdig : ∀ w : OPRFROValue,
        extractDigest (some w) = match w with | .digest y => y | _ => 0 := fun w => by
      cases w <;> rfl
    simpa only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, hdig] using
      congrArg (PMF.map fun p => (some (OPRFOutput.value p.1), p.2)) hint

private theorem realU_step_inl_eval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (inp : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) (hi : (1 : Fin 2) ∉ C) :
    (realUKernel F C d k g).bind
        (fun e => unifiedNoUsed F outBits κ C d k (.inl (1, .eval inp)) e) =
      (realGhostHandler F outBits κ C d (.inl (1, .eval inp)) g).bind fun y =>
        (realUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  have h0 : (1 : Fin 2) ≠ 0 := by decide
  simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, h0, realGhostHandler, hi, ↓reduceIte]
  cases hp : g.st.1.clientPending with
  | some _ =>
    simp [realUKernel, realToUnified, realFnHandler, oprfHybridHandle, realGhostNext,
      hi, h0, hp, ProbOracleComp.runWith_pure, PMF.pure_bind, ← PMF.bind_pure_comp,
      Function.comp_def]
  | none =>
    have hfn := realFnHandler_inl_eval_none F outBits κ hi inp hp g.st.2
    rw [hinv.desc_eq] at hfn
    rw [hfn]
    simp only [realGhostNext, pmf_norm]
    have hh1 := realU_step_ro_hashGroup F outBits κ C d d k inp g hinv
    trans ((realUKernel F C d k g).bind fun e =>
        unifiedNoUsedRO F outBits κ C d k (.hashGroup d inp) e).bind
        (fun (_, e₁) => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim =>
          ((none : Option (OPRFOutput F.Desc)),
            { e₁ with pending := some (inp, rSim), ready := none }))
    · simp only [realUKernel, unifiedNoUsedRO, realToUnified, hp, Option.map_none,
        beq_self_eq_true, ↓reduceIte, pmf_norm]
      congr 1
    · rw [hh1, PMF.bind_bind]
      peel_binds p
      obtain ⟨t, _, ht0⟩ := stepROFn_hashGroup_mem F outBits κ d g.st.2 hinv.h1_inv inp p_mem
      dsimp only [realUKernel]
      simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_comm]
      relabel_uniform ← (· * t) with r
      peel_binds h1'
      have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 inp t ht0
      simp [realToUnified, hp, ht', decodeUnit_ofUnit]

private theorem realU_step_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (i : Fin 2) (x : OPRFInput)
    (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind (fun e => unifiedNoUsed F outBits κ C d k (.inl (i, x)) e) =
      (realGhostHandler F outBits κ C d (.inl (i, x)) g).bind fun y =>
        (realUKernel F C d k y.2).map fun e' => (y.1, e') := by
  by_cases hi : i ∈ C
  · simp [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
      realGhostNext, hi, ← PMF.bind_pure_comp, Function.comp_def]
  · by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | allow | eval _ | poll =>
        simp [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
          oprfHybridHandle, realGhostNext, hi, hinv.desc_eq, realUKernel, realToUnified,
          ProbOracleComp.runWith_pure, pmf_norm, ← PMF.bind_pure_comp]
      | serverEval inp => exact realU_step_inl_serverEval F outBits κ C d k inp g hinv hi
    · have h1 : i = 1 := by omega
      subst h1
      cases x with
      | params | poll | serverEval _ | allow =>
        simp [unifiedNoUsed, unifiedUnflagged, unifiedStep, h0, realGhostHandler, realFnHandler,
          oprfHybridHandle, realGhostNext, hi, hinv.desc_eq, realUKernel, realToUnified,
          ProbOracleComp.runWith_pure, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
      | eval inp => exact realU_step_inl_eval F outBits κ C d k inp g hinv hi

private theorem deliverClient_honest_unblind (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (hinv : RealUInv F C d k g) {sess : ClientSession} (hp : g.st.1.clientPending = some sess)
    {r t : (ZMod (F.order d))ˣ} (hr : sess.blind = .ofUnit r)
    (ht : realH1Of F d g.st.2 sess.input = some t)
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {b : List Bool}
    (hresp : g.st.1.serverResp = some b) :
    unblindWord F d (.ofUnit r) b = F.encode d ((k * t) • F.generator d) := by
  obtain ⟨sess', r', t', hp', hr', ht0', hbEq⟩ := hinv.honest_resp ⟨h0, h1⟩ b hresp
  have hse : sess' = sess := Option.some.inj (hp'.symm.trans hp)
  subst hse
  have hr_eq : r' = r := by
    have := congrArg (decodeUnit F d) (hr'.symm.trans hr)
    simpa only [decodeUnit_ofUnit] using this
  have hte : t' = t := Option.some.inj (ht0'.symm.trans ht)
  rw [hr_eq, hte] at hbEq
  rw [hbEq, unblindWord_ofUnit_encode, Units.smul_def, smul_smul]
  congr 2
  rw [Units.val_mul, mul_left_comm _ k]
  congr 1
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private theorem realU_step_net_deliverClient (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (b : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind
        (fun e => unifiedNoUsed F outBits κ C d k (.inr (.inr (.inl (.deliverToClient b)))) e) =
      (realGhostHandler F outBits κ C d (.inr (.inr (.inl (.deliverToClient b)))) g).bind
        fun y => (realUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realGhostNext]
  cases hp : g.st.1.clientPending with
  | none =>
    simp [realUKernel, realToUnified, realFnHandler, oprfHybridHandle, hp,
      ProbOracleComp.runWith_pure, PMF.pure_bind, ← PMF.bind_pure_comp,
      Function.comp_def]
  | some sess =>
    obtain ⟨r, hr, t, ht0, -⟩ := hinv.pending_inv sess hp
    by_cases hallow : allowDeliverToClient F C d g.st.1.serverResp b = true
    · obtain ⟨h1, hresp_of, hfb⟩ := allowDeliverToClient_parts hallow
      have htag : ((0 : Fin 2) ∉ C ∧
            (if (0 : Fin 2) ∈ C then some (unblindWord F d (.ofUnit (r * t)) b) else none) = none ∧
            unblindWord F d (.ofUnit r) b = F.encode d ((k * t) • F.generator d)) ∨
          ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ F.isElem (d, unblindWord F d (.ofUnit r) b) = true ∧
            (if (0 : Fin 2) ∈ C then some (unblindWord F d (.ofUnit (r * t)) b) else none) =
              some (unblindWord F d (.ofUnit t) (unblindWord F d (.ofUnit r) b))) := by
        by_cases h0 : (0 : Fin 2) ∈ C
        · right
          exact ⟨h0, h1, isElem_unblindWord F d (.ofUnit r) hfb, by
            simp [h0, unblindWord_unblindWord F d r t hfb]⟩
        · left
          exact ⟨h0, by simp [h0],
            deliverClient_honest_unblind F C d k g hinv hp hr ht0 h0 h1 (hresp_of h0)⟩
      rw [realFnHandler_net_deliverClient F outBits κ C b hp (hinv.desc_eq ▸ hallow) g.st.2,
        hinv.desc_eq, hr]
      have hint := realU_step_internal_hashOut F outBits κ C d k g hinv sess.input
        (unblindWord F d (.ofUnit r) b) t ht0
        (if (0 : Fin 2) ∈ C then some (unblindWord F d (.ofUnit (r * t)) b) else none) htag
      have hwrap := congrArg (PMF.map fun (y, e') =>
        ((.inr (.inl .ack) : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)),
          { e' with
            pending := none, resp := if (0 : Fin 2) ∈ C then e'.resp else none,
            ready := some y })) hint
      have hdig (w : OPRFROValue) :
          extractDigest (some w) = match w with | .digest y => y | _ => 0 := by cases w <;> rfl
      simp only [PMF.map_bind, PMF.map_comp, realUKernel, PMF.bind_map, Function.comp_def,
        hdig] at hwrap ⊢
      refine Eq.trans ?_ hwrap
      peel_binds h1'
      have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 sess.input t ht0
      simp [realToUnified, hp, hr, decodeUnit_ofUnit, ht', hallow, PMF.map_comp, Function.comp_def]
    · simp only [realFnHandler, oprfHybridHandle, hp, Option.map_some, hinv.desc_eq, hallow,
        Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map, realUKernel,
        realToUnified, PMF.bind_map, PMF.pure_bind, PMF.map_comp, Prod.map, id_eq,
        Function.comp_def]
      exact PMF.bind_pure_comp _ _

private theorem realU_step_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : OPRFNetQ)
    (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind
        (fun e => unifiedNoUsed F outBits κ C d k (.inr (.inr (.inl netQ))) e) =
      (realGhostHandler F outBits κ C d (.inr (.inr (.inl netQ))) g).bind fun y =>
        (realUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  have hmsgEq : ∀ h1' ∈ (preH1 F d g.h2Xs (realH1Of F d g.st.2)).support,
      Option.map (fun p : List Bool × (ZMod (F.order d))ˣ => F.encode d (p.2 • F.generator d))
        (realToUnified F C d k g h1').pending = Option.map (·.blindedMsg) g.st.1.clientPending := by
    intro h1' hm
    cases hp : g.st.1.clientPending with
    | none => simp [realToUnified, hp]
    | some sess =>
      obtain ⟨r, hr, t, ht0, hmsg⟩ := hinv.pending_inv sess hp
      have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ hm).1 sess.input t ht0
      simp [realToUnified, hp, hr, decodeUnit_ofUnit, ht', hmsg]
  cases netQ with
  | deliverToClient b => exact realU_step_net_deliverClient F outBits κ C d k b g hinv
  | readParams | readResponse =>
    simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
      oprfHybridHandle, hinv.desc_eq, realGhostNext, ProbOracleComp.runWith_pure,
      realUKernel, realToUnified, PMF.bind_map, PMF.pure_bind, PMF.map_comp, PMF.pure_map,
      Prod.map, id_eq, Function.comp_def]
    rw [← PMF.bind_pure_comp]
    rfl
  | readBlinded =>
    simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
      oprfHybridHandle, realGhostNext, ProbOracleComp.runWith_pure,
      realUKernel, PMF.bind_map, PMF.pure_bind, PMF.map_comp, Function.comp_def]
    peel_binds h1'
    rw [hmsgEq h1' h1'_mem]
    simp only [realToUnified, PMF.pure_map, Prod.map, id_eq]
  | deliverToServer a =>
    simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
      oprfHybridHandle, hinv.desc_eq, hinv.key_eq, realGhostNext, realUKernel, PMF.bind_map,
      Function.comp_def]
    by_cases hallow : allowDeliverToServer F C d g.st.1.used g.st.1.allowed g.st.1.serverResp
        (g.st.1.clientPending.map (·.blindedMsg)) a = true <;>
      · simp only [hallow, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.pure_bind, PMF.map_comp, Function.comp_def]
        peel_binds h1'
        rw [hmsgEq h1' h1'_mem]
        simp only [realToUnified, hallow, Bool.false_eq_true, ↓reduceIte, PMF.pure_map,
          Prod.map, id_eq]

private theorem realU_step (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind (fun e => unifiedNoUsed F outBits κ C d k q e) =
      (realGhostHandler F outBits κ C d q g).bind fun y =>
        (realUKernel F C d k y.2).map fun e' => (y.1, e') := by
  have hroStep : ∀ (roQ : OPRFROQuery F)
      (wrap : OPRFROValue → RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)),
      (realUKernel F C d k g).bind (fun e =>
        (unifiedNoUsedRO F outBits κ C d k roQ e).map fun p => (wrap p.1, p.2)) =
      (stepROFn F outBits κ roQ g.st.2).bind fun (v, ro') =>
        (realUKernel F C d k (realGhostUpdate F C d roQ v (g.st.1, ro') g)).map
          fun e' => (wrap v, e') := fun roQ wrap => by
    have hro : (realUKernel F C d k g).bind (fun e => unifiedNoUsedRO F outBits κ C d k roQ e) =
        (stepROFn F outBits κ roQ g.st.2).bind fun (v, ro') =>
          (realUKernel F C d k (realGhostUpdate F C d roQ v (g.st.1, ro') g)).map
            fun e' => (v, e') := by
      cases roQ with
      | hashGroup d' x => exact realU_step_ro_hashGroup F outBits κ C d d' k x g hinv
      | hashOut x u => exact realU_step_ro_hashOut F outBits κ C d k x u g hinv
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using
      congrArg (PMF.map fun p => (wrap p.1, p.2)) hro
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact realU_step_inl F outBits κ C d k i x g hinv
  · simp [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
      realGhostNext, ← PMF.bind_pure_comp, Function.comp_def]
  · exact realU_step_net F outBits κ C d k netQ g hinv
  · by_cases hi : i ∈ C
    · simpa only [unifiedNoUsed, realGhostHandler, realFnHandler, hi, ↓reduceIte,
        realGhostNext, PMF.bind_map, PMF.map_comp, Function.comp_def] using
        hroStep roQ fun v => .inr (.inr (.inl (some v)))
    · simp [unifiedNoUsed, realGhostHandler, realFnHandler, realGhostNext, hi,
        ← PMF.bind_pure_comp, Function.comp_def]
  · simpa only [unifiedNoUsed, realGhostHandler, realFnHandler, realGhostNext, PMF.bind_map,
      PMF.map_comp, Function.comp_def] using hroStep roQ fun v => .inr (.inr (.inr v))

/-! ### Remaining invariant preservation (`realU_keep_*`) -/

private theorem realU_keep_inl_eval_none (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (h1 : (1 : Fin 2) ∉ C) (inp : List Bool) (g : RealGhost F) (hinv : RealUInv F C d k g)
    (hp : g.st.1.clientPending = none)
    {r : Option (OPRFOutput F.Desc)}
    {st' : OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue)}
    (hm : (r, st') ∈ (realFnHandler F outBits κ C (.inl (1, .eval inp)) g.st).support) :
    RealUInv F C d k { g with st := st' } := by
  have hfn := realFnHandler_inl_eval_none F outBits κ h1 inp hp g.st.2
  rw [hinv.desc_eq] at hfn
  rw [hfn] at hm
  supp_cases hm with ⟨⟨v₁, ro₁⟩, hro₁, r₀, -, -, rfl⟩
  have hinv₁ := realU_keep_ro_hashGroup F outBits κ C d d k inp g hinv hro₁
  obtain ⟨t, rfl, ht0⟩ := stepROFn_hashGroup_mem F outBits κ d g.st.2 hinv.h1_inv inp hro₁
  refine { hinv₁ with
    desc_eq := rfl,
    clientCorrupt_pending := fun h => absurd h h1,
    pending_inv := fun sess hps => by
      cases hps
      exact ⟨r₀, rfl, t, ht0, by
        dsimp only [extractGroupElem]
        simp only [blindWord_ofUnit_encode, Units.smul_def, smul_smul, Units.val_mul]⟩,
    honest_resp := fun h01 b hb => by
      obtain ⟨_, _, _, hp', -⟩ := hinv₁.honest_resp h01 b hb
      simp [hp] at hp' }

private theorem realU_keep_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (i : Fin 2) (x : OPRFInput)
    (g : RealGhost F) (hinv : RealUInv F C d k g)
    {r : Option (OPRFOutput F.Desc)}
    {st' : OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue)}
    (hm : (r, st') ∈ (realFnHandler F outBits κ C (.inl (i, x)) g.st).support) :
    RealUInv F C d k { g with st := st' } := by
  by_cases hi : i ∈ C
  · simp only [realFnHandler, hi, ↓reduceIte] at hm
    supp_cases hm
    exact hinv
  · by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | allow | eval _ | poll =>
        simp only [realFnHandler, oprfHybridHandle, hi, ↓reduceIte,
          ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm
        exact { hinv with
          serverCorrupt_resp := fun h => absurd h hi }
      | serverEval inp =>
        rw [realFnHandler_inl_serverEval F outBits κ hi inp g.st.1 g.st.2, hinv.desc_eq,
          hinv.key_eq] at hm
        supp_cases hm with ⟨⟨v₁, ro₁⟩, hro₁, ⟨v₂, ro₂⟩, hro₂, _, hst⟩
        rw [← hst]
        have hinv₁ := realU_keep_ro_hashGroup F outBits κ C d d k inp g hinv hro₁
        obtain ⟨t, rfl, ht0⟩ := stepROFn_hashGroup_mem F outBits κ d g.st.2 hinv.h1_inv inp hro₁
        exact realU_keep_ro_hashOut F outBits κ C d k inp _ false _ hinv₁ hro₂ fun _ =>
          Or.inl ⟨hi, t, ht0, by
            dsimp only [extractGroupElem]
            rw [F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def, smul_smul]⟩
    · have h1 : i = 1 := by omega
      subst h1
      cases x with
      | params | poll | serverEval _ | allow =>
        simp only [realFnHandler, oprfHybridHandle, hi, h0, ↓reduceIte,
          ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm
        exact hinv
      | eval inp =>
        cases hp : g.st.1.clientPending with
        | some _ =>
          simp only [realFnHandler, oprfHybridHandle, hi, h0, hp, ↓reduceIte,
            ProbOracleComp.runWith_pure, PMF.pure_map] at hm
          supp_cases hm
          exact hinv
        | none => exact realU_keep_inl_eval_none F outBits κ C d k hi inp g hinv hp hm

private theorem realU_keep_net_deliverClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (b : List Bool) (g : RealGhost F) (hinv : RealUInv F C d k g)
    {r : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)}
    {st' : OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue)}
    (hm : (r, st') ∈
      (realFnHandler F outBits κ C (.inr (.inr (.inl (.deliverToClient b)))) g.st).support) :
    RealUInv F C d k { g with st := st' } := by
  cases hp : g.st.1.clientPending with
  | none =>
    simp only [realFnHandler, oprfHybridHandle, hp, ProbOracleComp.runWith_pure,
      PMF.pure_map] at hm
    supp_cases hm
    exact hinv
  | some sess =>
    by_cases hallow : allowDeliverToClient F C d g.st.1.serverResp b = true
    · obtain ⟨h1, hresp_of, hfb⟩ := allowDeliverToClient_parts hallow
      rw [realFnHandler_net_deliverClient F outBits κ C b hp (hinv.desc_eq ▸ hallow) g.st.2,
        hinv.desc_eq] at hm
      obtain ⟨r₀, hr₀, t, ht0, -⟩ := hinv.pending_inv sess hp
      supp_cases hm with ⟨⟨v, ro'⟩, hro, _, hst⟩
      rw [← hst]
      have hinv' := realU_keep_ro_hashOut F outBits κ C d k sess.input
        (unblindWord F d sess.blind b) false g hinv hro fun _ => by
          by_cases h0 : (0 : Fin 2) ∈ C
          · exact Or.inr ⟨h0, h1, isElem_unblindWord F d sess.blind hfb, by simp [ht0]⟩
          · exact Or.inl ⟨h0, t, ht0,
              hr₀ ▸ deliverClient_honest_unblind F C d k g hinv hp hr₀ ht0 h0 h1 (hresp_of h0)⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hinv'
      exact { hinv' with
        desc_eq := rfl,
        serverCorrupt_resp := fun h0 => by
          simp only [h0, ↓reduceIte]
          exact hinv'.serverCorrupt_resp h0,
        clientCorrupt_pending := fun h => absurd h h1,
        pending_inv := fun _ h => (nomatch h),
        honest_resp := fun h01 _ h => by simp [h01.1] at h }
    · simp only [realFnHandler, oprfHybridHandle, hp, hinv.desc_eq, hallow, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
      supp_cases hm
      exact hinv

private theorem realU_keep_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : OPRFNetQ)
    (g : RealGhost F) (hinv : RealUInv F C d k g)
    {r : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)}
    {st' : OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue)}
    (hm : (r, st') ∈ (realFnHandler F outBits κ C (.inr (.inr (.inl netQ))) g.st).support) :
    RealUInv F C d k { g with st := st' } := by
  cases netQ with
  | deliverToClient b => exact realU_keep_net_deliverClient F outBits κ C d k b g hinv hm
  | readParams | readBlinded | readResponse =>
    simp only [realFnHandler, oprfHybridHandle, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
    supp_cases hm
    exact hinv
  | deliverToServer a =>
    by_cases hallow : allowDeliverToServer F C d g.st.1.used g.st.1.allowed g.st.1.serverResp
        (g.st.1.clientPending.map (·.blindedMsg)) a = true
    · have hallow' := hallow
      simp only [allowDeliverToServer, Bool.and_eq_true, decide_eq_true_eq] at hallow'
      have h0 : (0 : Fin 2) ∉ C := hallow'.1.1.1
      have hauth := hallow'.1.2
      simp only [realFnHandler, oprfHybridHandle, hinv.desc_eq, hallow, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_map] at hm
      supp_cases hm
      refine { hinv with
        desc_eq := rfl,
        serverCorrupt_resp := fun h => absurd h h0,
        honest_resp := fun h01 b hb => by
          cases hb
          simp only [h01.2, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hauth
          cases hp : g.st.1.clientPending with
          | none => simp [hp] at hauth
          | some sess =>
            rw [hp, Option.map_some, Option.some.injEq] at hauth
            obtain ⟨r, hr, t, ht0, hmsg⟩ := hinv.pending_inv sess hp
            exact ⟨sess, r, t, rfl, hr, ht0, by
              rw [← hauth.2, hmsg, hinv.key_eq, F.smul_encode, ZMod.natCast_zmod_val,
                Units.smul_def, smul_smul, Units.val_mul]⟩ }
    · simp only [realFnHandler, oprfHybridHandle, hinv.desc_eq, hallow, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
      supp_cases hm
      exact hinv

private theorem realU_keep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (g : RealGhost F) (hinv : RealUInv F C d k g)
    (y : OPRFExecSpec F q × RealGhost F)
    (hy : y ∈ (realGhostHandler F outBits κ C d q g).support) :
    RealUInv F C d k y.2 := by
  supp_cases hy [realGhostHandler] with ⟨⟨r, st'⟩, hm, rfl⟩
  have hroKeep : ∀ (roQ : OPRFROQuery F) {v : OPRFROValue}
      {ro' : OPRFROQuery F → Option OPRFROValue},
      (v, ro') ∈ (stepROFn F outBits κ roQ g.st.2).support →
      RealUInv F C d k (realGhostUpdate F C d roQ v (g.st.1, ro') g) := fun roQ {v ro'} hro => by
    cases roQ with
    | hashGroup d' x => exact realU_keep_ro_hashGroup F outBits κ C d d' k x g hinv hro
    | hashOut x u =>
      simpa only [↓reduceIte] using
        realU_keep_ro_hashOut F outBits κ C d k x u true g hinv hro fun h => by cases h
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact realU_keep_inl F outBits κ C d k i x g hinv hm
  · supp_cases hm [realFnHandler]
    exact hinv
  · exact realU_keep_net F outBits κ C d k netQ g hinv hm
  · by_cases hi : i ∈ C
    · simp only [realFnHandler, hi, ↓reduceIte] at hm
      supp_cases hm with ⟨⟨v, ro'⟩, hro, hr, hst⟩
      rw [← hr, ← hst]
      simp only [realGhostNext, hi, ↓reduceIte]
      exact hroKeep roQ hro
    · simp only [realFnHandler, hi, ↓reduceIte] at hm
      supp_cases hm
      exact hinv
  · simp only [realFnHandler] at hm
    supp_cases hm with ⟨⟨v, ro'⟩, hro, hr, hst⟩
    rw [← hr, ← hst]
    simp only [realGhostNext]
    exact hroKeep roQ hro

/-! ### Real-side unified coupling, exact `0 ∈ C` simulation, and universal until-bad bound -/

private theorem realU_init_kernel (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) :
    realUKernel F C d k { st := ({ desc := d, key := k.val }, fun _ => none) } = PMF.pure {} := by
  have hro0 : realH1Of F d (fun _ => none) = fun _ => none := rfl
  simp only [realUKernel, preH1, RandomOracle.answerList, hro0, PMF.pure_map]
  congr 1
  refine UnifiedState.ext rfl rfl rfl rfl rfl rfl rfl ?_ rfl ?_
  · funext q
    cases q <;> simp [realToUnified]
  · funext ⟨tag, _⟩
    cases tag <;> simp [realToUnified]

/-- **Universal flagged real execution:** for every `C`, `d`, and `k`, `realFnHandler` has the
exact same output law as `withBadFlag (unifiedStep F outBits κ C d k true)`. -/
theorem eval_realFn_eq_unified (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) {α : Type}
    (P : ProbOracleComp (OPRFExecSpec F) α) :
    (ProbOracleComp.runWith (realFnHandler F outBits κ C) P
        ({ desc := d, key := k.val }, fun _ => none)).map Prod.fst =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ C d k true))
        P ({}, false)).map Prod.fst := by
  let g₀ : RealGhost F := { st := ({ desc := d, key := k.val }, fun _ => none) }
  have hmain := ProbOracleComp.runWith_map_fst_eq_of_ghost_kernel
    (realFnHandler F outBits κ C) (realGhostHandler F outBits κ C d)
    (unifiedNoUsed F outBits κ C d k) (fun g : RealGhost F => g.st)
    (realUKernel F C d k) (RealUInv F C d k) ({ desc := d, key := k.val }, fun _ => none) g₀ {}
    rfl
    { desc_eq := rfl, key_eq := rfl, serverCorrupt_resp := fun _ => rfl,
      clientCorrupt_pending := fun _ => rfl, h1_inv := fun _ _ h => (nomatch h),
      h1Other_inv := fun _ _ _ _ h => (nomatch h), directH2_inv := fun _ _ _ h => (nomatch h),
      h2_inv := fun _ _ _ h => (nomatch h), pending_inv := fun _ h => (nomatch h),
      honest_resp := fun _ _ h => (nomatch h) }
    (fun q g => by
      simp only [realGhostHandler, PMF.map_comp]
      have hid : (fun p : OPRFExecSpec F q × (OPRFProtoState F ×
          (OPRFROQuery F → Option OPRFROValue)) =>
          (p.1, (realGhostNext F C d q p.1 p.2 g).st)) = id := by
        funext ⟨r, st'⟩
        exact Prod.ext rfl (realGhostNext_st F C d q r st' g)
      exact (congrArg (PMF.map · _) hid).trans (PMF.map_id _))
    (fun q g hg r g' hy => realU_keep F outBits κ C d k q g hg (r, g') hy)
    (fun q g hg => realU_step F outBits κ C d k q g hg)
    (realU_init_kernel F C d k)
    P
  have hflag := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_withBadFlag_map_fst
    (unifiedStep F outBits κ C d k true) (unifiedUnflagged F outBits κ C d k true)
    (fun _ _ => rfl) P {} false)
  rw [PMF.map_comp] at hflag
  rw [hmain, ← unifiedUnflagged_true_drop_used, ← hflag]
  rfl

/-- **Exact simulation whenever the server is corrupted (`0 ∈ C`):** for `C = {0}` (malicious
server, honest client — exact obliviousness) and `C = {0, 1}` (both corrupted), real and ideal
executions have the exact same output distribution with zero hardness assumptions. -/
theorem eval_exec_oprf_of_serverCorrupt (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (oprfReal F gen outBits) A C Z κ z).eval =
      (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) C Z κ z).eval := by
  rw [eval_exec_oprfReal_eq_realFn, eval_exec_oprfIdeal_eq_idealFn]
  congr 1
  funext d
  congr 1
  funext k
  rw [eval_realFn_eq_unified, eval_idealFn_eq_unified]
  have hst : unifiedStep F outBits κ C d k true = unifiedStep F outBits κ C d k false := by
    funext q s
    exact unifiedStep_eq_of_serverCorrupt F outBits κ h0 d k q s
  rw [hst]

/-- **Universal bad-event advantage bound:** for every static corruption set `C`, the
distinguishing advantage between `oprfReal` and `(foprf, oprfSim)` is bounded by the probability
that `FlagBad` fires in `withBadFlag (unifiedStep F outBits κ C d k false)`. -/
theorem advantage_oprf_le_bad (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (oprfReal F gen outBits) (foprf gen outBits).toProtocol A
      (compSim (oprfSim F outBits) A) C Z κ z ≤
      Game.succProbability ((gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
          (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ C d k false))
            (absorbAdversary C A Z κ z) ({}, false)).map fun (_, (_, bad)) => bad) := by
  rw [advantage, eval_exec_oprfReal_eq_realFn, eval_exec_oprfIdeal_eq_idealFn]
  set P := absorbAdversary C A Z κ z
  have hbad : ∀ {α σ : Type} (μ : PMF (α × (σ × Bool))),
      μ.toOuterMeasure {x | OracleComp.FlagBad x.2} =
        (μ.map fun (_, (_, bad)) => bad) true := fun μ => by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact congrArg _ (Set.ext fun _ => by simp [OracleComp.FlagBad])
  refine Game.advantage_bind_le_succProbability_bind _ _ _ _ fun d => ?_
  refine Game.bind_apply_le_add_bind_apply _ _ _ _ true fun k => ?_
  rw [eval_realFn_eq_unified, eval_idealFn_eq_unified]
  have hiub := unified_identicalUntilBad F outBits κ C d k
  have h1 := hiub.bind_apply_le P ({}, false) (PMF.pure ∘ Prod.fst) true
  have h2 := hiub.symm.bind_apply_le P ({}, false) (PMF.pure ∘ Prod.fst) true
  rw [hiub.bad_eq P ({}, false)] at h1
  simpa only [PMF.bind_pure_comp, hbad] using And.intro h1 h2

end Cslib.Crypto.Protocols.UC.OPRF

end
