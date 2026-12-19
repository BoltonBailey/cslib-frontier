/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.PassiveInvariant
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Tactic.UpdateSimp

/-!
# Ideal-Real State Kernel and Single-Step Simulation for Passive-OT Two-Party GMW

This module defines the deterministic state map `passiveIdealOfReal` from real
`gmwPassiveProtocol C_circ` states satisfying `GMWRealInv C_circ` to ideal `(gmwPassiveSim, fsfe)`
states and proves single-step kernel commutation `passive_step` across all party, routed-party,
outer-hybrid, and OT-backdoor activations. It is internal to `GMW2PC.Concrete` and is not
re-exported publicly.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMW2PC.passiveIdealOfReal`: state projection mapping a real
  `PassiveState` to `(GMWPassiveSimState, SFEState)`.

## Main results

* `Cslib.Crypto.Protocols.UC.GMW2PC.passiveIdealOfReal_init`: `passiveIdealOfReal` maps the initial
  real state to the initial ideal state.
* `Cslib.Crypto.Protocols.UC.GMW2PC.passive_step`: single-activation kernel commutation between
  `execMachine (fsfe ...) (gmwPassiveSim C_circ) κ C` and
  `corruptRouter C (gmwPassiveProtocol C_circ κ C)` under `GMWRealInv C_circ`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.GMW2PC

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.Protocols.MPC (circuitFunctionality)

/-- Selected output bit of an `OTState Bool` once both sender messages and receiver choice are
present (`false` beforehand). -/
private def otSelectedBit (st : OTState Bool) : Bool :=
  match st.senderMsgs, st.receiverChoice with
  | some msgs, some b => msgs.select b
  | _, _ => false

/-- Reconstructed pending OT bit pair for gate `j` when simulating `1 ∈ C`. -/
private def passiveGateOTPending {n gCount : ℕ} (s : PassiveState n gCount)
    (j : Fin gCount) : Option BitPair :=
  if j.val < s.1.ctrl.gateDone then
    s.1.gateOTOut j
  else if j.val = s.1.ctrl.gateDone && s.1.ctrl.curPrep then
    if (s.2 (slot j false)).senderMsgs.isSome then
      some ⟨otSelectedBit (s.2 (slot j false)), otSelectedBit (s.2 (slot j true))⟩
    else none
  else none

/-- State projection mapping a real `PassiveState` to `(GMWPassiveSimState, SFEState)`. -/
def passiveIdealOfReal {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (s : PassiveState n C_circ.size) :
    GMWPassiveSimState n k C_circ.size × SFEState 2 (BitString n) :=
  ({ hasMask := fun i => (s.1.ctrl.inMask i).isSome
     gateDone := s.1.ctrl.gateDone
     curPrep := s.1.ctrl.curPrep
     delivered := s.1.ctrl.delivered
     aborted := s.1.ctrl.aborted
     in0 := if 0 ∈ C then s.1.inputs 0 else none
     in1 := if 1 ∈ C then s.1.inputs 1 else none
     masks := if 0 ∈ C ∨ 1 ∈ C then s.1.ctrl.inMask else fun _ => none
     gateMasks := if 0 ∈ C then s.1.gateMasks else fun _ => none
     gateShare0 := if 0 ∈ C then s.1.gateShare0 else fun _ => none
     gateShare1 := if 1 ∈ C then s.1.gateShare1 else fun _ => none
     gateOTSent := if 0 ∈ C then s.1.gateOTSent else fun _ => none
     gateOTChoices := if 1 ∈ C then s.1.gateOTChoices else fun _ => none
     gateOTPending := if 1 ∈ C then passiveGateOTPending s else fun _ => none
     gateOTOut := if 1 ∈ C then s.1.gateOTOut else fun _ => none
     peerOut0 := if 0 ∈ C && s.1.ctrl.delivered 0 then
       some fun j => s.1.wireShare1 (C_circ.outputs (finProdFinEquiv (0, j))) else none
     peerOut1 := if 1 ∈ C && s.1.ctrl.delivered 1 then
       some fun j => s.1.wireShare0 (C_circ.outputs (finProdFinEquiv (1, j))) else none
     ot := fun j => (s.2 j).status },
   { inputs := s.1.inputs
     delivered := s.1.ctrl.delivered
     aborted := s.1.ctrl.aborted })

/-- `passiveIdealOfReal` maps the initial real state to the initial ideal state. -/
theorem passiveIdealOfReal_init {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2)) :
    passiveIdealOfReal C_circ C ({}, fun _ => {}) = ({}, {}) := by
  refine Prod.ext ?_ rfl
  by_cases h1 : 1 ∈ C
  · apply GMWPassiveSimState.ext <;> (try funext x) <;>
      simp [passiveIdealOfReal, passiveGateOTPending, OTState.status, h1]
  · apply GMWPassiveSimState.ext <;> (try funext x) <;>
      simp [passiveIdealOfReal, OTState.status, h1]

private noncomputable abbrev passiveIdeal {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2)) :=
  execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol (gmwPassiveSim C_circ) κ C

private noncomputable abbrev passiveReal {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2)) :=
  corruptRouter C (gmwPassiveProtocol C_circ κ C)

private abbrev passiveSpec (n k gCount : ℕ) :=
  protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
    (GMWPassiveNetQ n gCount) (GMWPassiveNetR n k gCount)

private theorem passiveIdealOfReal_wireShare0 {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {C : Finset (Fin 2)}
    (s : PassiveState n C_circ.size) (h0 : 0 ∈ C) :
    (passiveIdealOfReal C_circ C s).1.wireShare0 = s.1.wireShare0 := by
  simp only [gmw_simps, passiveIdealOfReal, h0, true_or, ↓reduceIte]

private theorem passiveIdealOfReal_wireShare1 {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {C : Finset (Fin 2)}
    (s : PassiveState n C_circ.size) (h1 : 1 ∈ C) :
    (passiveIdealOfReal C_circ C s).1.wireShare1 = s.1.wireShare1 := by
  simp only [gmw_simps, passiveIdealOfReal, h1, or_true, ↓reduceIte]

private theorem passiveIdealOfReal_extractView {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {C : Finset (Fin 2)}
    (s : PassiveState n C_circ.size) {i : Fin 2} (hi : i ∈ C) :
    (passiveIdealOfReal C_circ C s).1.extractView i = s.1.extractView C_circ i := by
  fin_cases i <;> simp_all [gmw_simps, passiveIdealOfReal]

/-- Compatibility of `passiveIdealOfReal` with party-port step `gmwPartyStep` under `GMWRealInv`.
-/
private theorem passiveIdealOfReal_party {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s)
    (i : Fin 2) (inp : SFEInput (BitString n)) :
    let sA := (passiveIdealOfReal C_circ C s).1
    let sF := (passiveIdealOfReal C_circ C s).2
    (gmwPartyStep C_circ i inp s.1).1 =
        (SFEState.input (circuitFunctionality 2 n k C_circ) i inp sF).1 ∧
      passiveIdealOfReal C_circ C ((gmwPartyStep C_circ i inp s.1).2, s.2) =
        (if i ∈ C then
            match inp with
            | .input val =>
              if i = 0 then (if sA.in0.isNone then { sA with in0 := some val } else sA)
              else (if sA.in1.isNone then { sA with in1 := some val } else sA)
            | .query => sA
          else sA,
          (SFEState.input (circuitFunctionality 2 n k C_circ) i inp sF).2) := by
  intro sA sF
  cases inp with
  | query =>
    refine ⟨(gmwRealInv_partyOutput_eq hs i).symm, ?_⟩
    split_ifs <;> rfl
  | input val =>
    by_cases hn : (s.1.inputs i).isNone = true
    · have hd := gmwRealInv_delivered_false hs (gmwRealInv_inputsShared_false_of_input_none hs
        (Option.isNone_iff_eq_none.mp hn))
      refine ⟨by simp [gmwPartyStep, SFEState.input, sF, passiveIdealOfReal, hn], ?_⟩
      fin_cases i <;> by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
        simp_all [gmwPartyStep, SFEState.input, sA, sF, passiveIdealOfReal] <;> rfl
    · refine ⟨by simp [gmwPartyStep, SFEState.input, sF, passiveIdealOfReal,
        Bool.eq_false_iff.mpr hn], ?_⟩
      fin_cases i <;> by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
        simp_all [gmwPartyStep, SFEState.input, sA, sF, passiveIdealOfReal]

private theorem passive_map_of_closeEval {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {κ : ℕ} {C : Finset (Fin 2)}
    {q : (Fin 2 × SFEInput (BitString n)) ⊕ GMWPassiveNetQ n C_circ.size}
    {s : PassiveState n C_circ.size}
    {μ : PMF (passiveSpec n k C_circ.size q × PassiveState n C_circ.size)}
    (h : (Machine.closeEval (((passiveReal C_circ κ C).handle q).run s) : PMF _) = μ) :
    (Machine.closeEval (((passiveReal C_circ κ C).handle q).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) =
      μ.map fun y => (y.1, passiveIdealOfReal C_circ C y.2) :=
  congrArg (PMF.map _) h

private theorem passive_map_of_closeEval_pure {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {κ : ℕ} {C : Finset (Fin 2)}
    {q : (Fin 2 × SFEInput (BitString n)) ⊕ GMWPassiveNetQ n C_circ.size}
    {s s' : PassiveState n C_circ.size} {r : passiveSpec n k C_circ.size q}
    (h : (Machine.closeEval (((passiveReal C_circ κ C).handle q).run s) : PMF _) =
      PMF.pure (r, s')) :
    (Machine.closeEval (((passiveReal C_circ κ C).handle q).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) =
      PMF.pure (r, passiveIdealOfReal C_circ C s') :=
  (passive_map_of_closeEval h).trans (PMF.pure_map _ _)

private theorem passive_ideal_inr {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (q : GMWPassiveNetQ n C_circ.size) (s : PassiveState n C_circ.size) :
    Machine.closeEval (((passiveIdeal C_circ κ C).handle (.inr q)).run
        (passiveIdealOfReal C_circ C s)) =
      (ProbOracleComp.runWith (idealNetOracle (fsfe (circuitFunctionality 2 n k C_circ)) C)
        (((gmwPassiveSim C_circ κ C).handle q).run (passiveIdealOfReal C_circ C s).1)
        (passiveIdealOfReal C_circ C s).2).map fun ((r, sS'), sF') => (r, (sS', sF')) :=
  closeEval_execMachine_ideal_inr (fsfe (circuitFunctionality 2 n k C_circ))
    (gmwPassiveSim C_circ) κ C q (passiveIdealOfReal C_circ C s).1
    (passiveIdealOfReal C_circ C s).2

private theorem passive_step_outer_pure {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (gq : GMWNetQ) (s : PassiveState n C_circ.size)
    (r : GMWNetR n k C_circ.size) (s1' : GMWState n C_circ.size)
    (hreal : ((gmwHybrid C_circ κ C).handle (.inr gq)).run s.1 = pure (r, s1'))
    (hsim : simHandleOuter C_circ C gq (passiveIdealOfReal C_circ C s).1 =
      pure (.inl r, (passiveIdealOfReal C_circ C (s1', s.2)).1))
    (hf : (passiveIdealOfReal C_circ C s).2 = (passiveIdealOfReal C_circ C (s1', s.2)).2) :
    Machine.closeEval (((passiveIdeal C_circ κ C).handle (.inr (.inr (.outer gq)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((passiveReal C_circ κ C).handle (.inr (.inr (.outer gq)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  refine (passive_ideal_inr C_circ κ C _ s).trans <| Eq.trans ?_
    (passive_map_of_closeEval_pure
      (gmwPassive_closeEval_outer_pure C_circ κ C gq s r s1' hreal)).symm
  dsimp only [gmwPassiveSim, StateT.run]
  rw [hsim, hf]
  refine (congrArg (PMF.map _) ?_).trans
    (PMF.pure_map _ ((Sum.inr (Sum.inl r), (passiveIdealOfReal C_circ C (s1', s.2)).1),
      (passiveIdealOfReal C_circ C (s1', s.2)).2))
  rw [map_pure]
  exact ProbOracleComp.runWith_pure _ _ _

private theorem passive_step_inl {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (BitString n))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((passiveIdeal C_circ κ C).handle (.inl (i, inp))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((passiveReal C_circ κ C).handle (.inl (i, inp))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  obtain ⟨h1, h2⟩ := passiveIdealOfReal_party C_circ C hs i inp
  refine (closeEval_execMachine_ideal_inl (fsfe (circuitFunctionality 2 n k C_circ))
    (gmwPassiveSim C_circ) κ C i inp (passiveIdealOfReal C_circ C s)).trans ?_
  refine Eq.trans ?_ (passive_map_of_closeEval (gmwPassive_closeEval_inl C_circ κ C i inp s)).symm
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, PMF.pure_map]
    rfl
  · simp only [hi, ↓reduceIte] at h2 ⊢
    simp only [fsfe, StateT.run, ProbComp.eval_pure, PMF.pure_map, h2]
    exact congrArg PMF.pure (Prod.ext h1.symm rfl)

private theorem passive_step_inr_inl {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (BitString n))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((passiveIdeal C_circ κ C).handle (.inr (.inl (i, inp)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((passiveReal C_circ κ C).handle (.inr (.inl (i, inp)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  obtain ⟨h1, h2⟩ := passiveIdealOfReal_party C_circ C hs i inp
  refine (passive_ideal_inr C_circ κ C _ s).trans <| Eq.trans ?_
    (passive_map_of_closeEval (gmwPassive_closeEval_inr_inl C_circ κ C i inp s)).symm
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte] at h2 ⊢
    simp only [gmwPassiveSim, fsfe, StateT.run, runWith_norm, idealNetOracle_inl, hi, ↓reduceIte,
      ProbComp.eval_pure, pmf_norm, h2]
    exact congrArg PMF.pure (Prod.ext (congrArg Sum.inl h1.symm) rfl)
  · simp only [gmwPassiveSim, fsfe, StateT.run, runWith_norm, idealNetOracle_inl, hi, ↓reduceIte,
      pmf_norm]
    rfl

private theorem passive_step_outer_shareInput {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((passiveIdeal C_circ κ C).handle (.inr (.inr (.outer (.shareInput i))))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((passiveReal C_circ κ C).handle
        (.inr (.inr (.outer (.shareInput i))))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  refine (passive_ideal_inr C_circ κ C _ s).trans ?_
  simp only [gmwPassiveSim, fsfe, StateT.run, simHandleOuter, runWith_norm,
    idealNetOracle_inr, SFEState.backdoor, SFEState.status, ProbComp.eval_pure, pmf_norm]
  have hcond : (((passiveIdealOfReal C_circ C s).2.inputs i).isSome &&
      !(passiveIdealOfReal C_circ C s).1.hasMask i && !(passiveIdealOfReal C_circ C s).1.aborted) =
      ((s.1.inputs i).isSome && (s.1.ctrl.inMask i).isNone && !s.1.ctrl.aborted) := by
    simp [passiveIdealOfReal, Option.not_isSome]
  rw [hcond]
  by_cases hc : ((s.1.inputs i).isSome && (s.1.ctrl.inMask i).isNone && !s.1.ctrl.aborted) = true
  · have hd := gmwRealInv_delivered_false hs (inputsShared_ne_true_of_inMask_none
      (Option.isNone_iff_eq_none.mp (by simp only [Bool.and_eq_true] at hc; exact hc.1.2)))
    have hhm (m : BitString n) :
        (fun j => (Function.update s.1.ctrl.inMask i (some m) j).isSome) =
          Function.update (fun j => (s.1.ctrl.inMask j).isSome) i true :=
      funext fun j => by by_cases hji : j = i <;> simp [Function.update, hji]
    refine Eq.trans ?_
      (passive_map_of_closeEval (gmwPassive_closeEval_outer_shareInput C_circ κ C i s hc)).symm
    rw [PMF.map_bind]
    simp only [hc, ↓reduceIte]
    by_cases h01 : 0 ∈ C ∨ 1 ∈ C <;> simp only [h01, ↓reduceIte, runWith_norm, pmf_norm]
    · refine congrArg _ (funext fun m => congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ rfl)))
      simp only [passiveIdealOfReal, hd, h01, hhm, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    · symm; drop_uniform with m
      refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ rfl))
      simp only [passiveIdealOfReal, hd, h01, hhm, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rfl
  · refine Eq.trans ?_ (passive_map_of_closeEval_pure
      (gmwPassive_closeEval_outer_pure C_circ κ C (.shareInput i) s .ack s.1
        (by simp [gmwHybrid, StateT.run, hc]))).symm
    simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
    rfl

private theorem passiveIdealOfReal_stepLocal {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) (hcp : s.1.ctrl.curPrep = false)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {c₀ c₁ c₀' c₁' : Bool}
    (h0 : 0 ∈ C → c₀' = c₀) (h1 : 1 ∈ C → c₁' = c₁) :
    let g : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    let sA := (passiveIdealOfReal C_circ C s).1
    let s1' : GMWState n C_circ.size := { s.1 with
      ctrl := { s.1.ctrl with gateDone := s.1.ctrl.gateDone + 1, curPrep := false }
      gateShare0 := Function.update s.1.gateShare0 g (some c₀)
      gateShare1 := Function.update s.1.gateShare1 g (some c₁) }
    { sA with
        gateDone := s.1.ctrl.gateDone + 1, curPrep := false
        gateShare0 := if 0 ∈ C then Function.update sA.gateShare0 g (some c₀') else sA.gateShare0
        gateShare1 :=
          if 1 ∈ C then Function.update sA.gateShare1 g (some c₁') else sA.gateShare1 } =
      (passiveIdealOfReal C_circ C (s1', s.2)).1 := by
  intro g sA s1'
  have hd := gmwRealInv_delivered_false_of_lt hs hlt
  have hp : passiveGateOTPending (s1', s.2) = passiveGateOTPending s := funext fun j => by
    dsimp only [passiveGateOTPending, s1']
    by_cases hj1 : j.val < s.1.ctrl.gateDone
    · simp [hj1, Nat.lt_succ_of_lt hj1]
    · by_cases hj2 : j.val < s.1.ctrl.gateDone + 1
      · have hj_eq : j.val = s.1.ctrl.gateDone := by omega
        have hltj : s.1.ctrl.gateDone < C_circ.size := hj_eq ▸ j.isLt
        have hfin : j = ⟨s.1.ctrl.gateDone, hltj⟩ := Fin.ext hj_eq
        simp [hfin, hcp, hs.gateOTOut_ge ⟨_, hltj⟩ le_rfl]
      · simp [hj1, hj2, hcp]
  dsimp only [passiveIdealOfReal, sA]
  by_cases h0' : 0 ∈ C <;> by_cases h1' : 1 ∈ C <;> simp [h0', h1', hd, hp, h0, h1, s1']

private theorem passive_step_outer_evalLocalGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((passiveIdeal C_circ κ C).handle (.inr (.inr (.outer .evalLocalGate)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((passiveReal C_circ κ C).handle
        (.inr (.inr (.outer .evalLocalGate)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  have hcan_eq : (passiveIdealOfReal C_circ C s).1.canStepGate = s.1.ctrl.canStepGate := rfl
  have hgd_eq : (passiveIdealOfReal C_circ C s).1.gateDone = s.1.ctrl.gateDone := rfl
  by_cases hcan : s.1.ctrl.canStepGate = true <;> by_cases hlt : s.1.ctrl.gateDone < C_circ.size
  · refine passive_step_outer_pure C_circ κ C .evalLocalGate s .ack
      (stepLocalGate C_circ s.1 hlt) (by simp [gmwHybrid, StateT.run, hcan, hlt]) ?_ ?_
    · have hcp : s.1.ctrl.curPrep = false := by grind
      simp only [simHandleOuter, simStepEvalLocalGate, hcan_eq, hgd_eq, hcan, hlt, ↓reduceIte,
        ↓reduceDIte, stepLocalGate]
      congr 2
      cases hln : C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩ with
      | mk op ws =>
        cases op with
        | const b =>
          exact passiveIdealOfReal_stepLocal C_circ C hs hcp hlt (fun _ => rfl) fun _ => rfl
        | not =>
          exact passiveIdealOfReal_stepLocal C_circ C hs hcp hlt
            (fun h => congrArg (! ·) (congrFun (passiveIdealOfReal_wireShare0 C_circ s h) (ws 0)))
            (fun h => congrFun (passiveIdealOfReal_wireShare1 C_circ s h) (ws 0))
        | and | or => rfl
    · cases hln : C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩ with
      | mk op _ => cases op <;> simp [stepLocalGate, hln, passiveIdealOfReal]
  all_goals
    exact passive_step_outer_pure C_circ κ C .evalLocalGate s .ack s.1
      (by simp [gmwHybrid, StateT.run, hcan, hlt])
      (by simp [simHandleOuter, simStepEvalLocalGate, hcan_eq, hgd_eq, hcan, hlt]) rfl

private theorem passive_step_outer_prepMul_eq {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s)
    (hcan : s.1.ctrl.canStepGate = true) (hlt : s.1.ctrl.gateDone < C_circ.size)
    (w₀ w₁ : Wire (2 * n) C_circ.size) (r sc : Bool) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    let a₀ := s.1.wireShare0 w₀; let b₀ := s.1.wireShare0 w₁
    let a₁ := s.1.wireShare1 w₀; let b₁ := s.1.wireShare1 w₁
    let sA := (passiveIdealOfReal C_circ C s).1
    let otA1 := Function.update sA.ot (slot g₀ false)
      { sA.ot (slot g₀ false) with senderReady := true, receiverReady := true }
    let otA2 := Function.update otA1 (slot g₀ true)
      { otA1 (slot g₀ true) with senderReady := true, receiverReady := true }
    (passiveIdealOfReal C_circ C (stepPrepMulGate s.1 g₀ w₀ w₁ r sc,
        prepMulOT s.2 g₀ a₀ b₀ a₁ b₁ r sc)).1 =
      { sA with
        curPrep := true
        gateMasks := if 0 ∈ C then Function.update sA.gateMasks g₀ (some ⟨r, sc⟩) else sA.gateMasks
        gateOTSent := if 0 ∈ C then
          Function.update sA.gateOTSent g₀ (some ⟨⟨r, xor r a₀⟩, ⟨sc, xor sc b₀⟩⟩)
          else sA.gateOTSent
        gateOTChoices := if 1 ∈ C then Function.update sA.gateOTChoices g₀ (some ⟨b₁, a₁⟩)
          else sA.gateOTChoices
        gateOTPending := if 1 ∈ C then
          Function.update sA.gateOTPending g₀ (some ⟨xor r (a₀ && b₁), xor sc (a₁ && b₀)⟩)
          else sA.gateOTPending
        ot := otA2 } := by
  intro g₀ a₀ b₀ a₁ b₁ sA otA1 otA2
  have hcp : s.1.ctrl.curPrep = false := by grind
  have hu := hs.ot_unused_ge g₀ (.inr ⟨rfl, hcp⟩)
  have hd := gmwRealInv_delivered_false_of_lt hs hlt
  have hft := slot_false_ne_true g₀ g₀
  have htf := hft.symm
  have hot : (fun j => (prepMulOT s.2 g₀ a₀ b₀ a₁ b₁ r sc j).status) = otA2 := funext fun j => by
    dsimp only [prepMulOT, otA2, otA1, sA, passiveIdealOfReal]
    by_cases hjf : j = slot g₀ false
    · subst hjf
      update_simp [hft, htf]
      simp [(hu false).1, (hu false).2, OTState.status]
    · by_cases hjt : j = slot g₀ true
      · subst hjt
        update_simp [htf]
        simp [(hu true).1, (hu true).2, OTState.status]
      · update_simp [hjf, hjt]
  have hpend : passiveGateOTPending (stepPrepMulGate s.1 g₀ w₀ w₁ r sc,
      prepMulOT s.2 g₀ a₀ b₀ a₁ b₁ r sc) =
      Function.update (passiveGateOTPending s) g₀ (some ⟨xor r (a₀ && b₁), xor sc (a₁ && b₀)⟩) := by
    funext j
    by_cases hj : j = g₀
    · subst hj
      dsimp only [passiveGateOTPending, stepPrepMulGate, prepMulOT]
      simp only [Nat.lt_irrefl, ↓reduceIte, Function.update, ↓reduceDIte, hft, htf,
        (hu false).1, (hu true).1, (hu false).2, (hu true).2, Option.isNone_none,
        Option.isSome_some, otSelectedBit, OTMessages.select, g₀]
      cases b₁ <;> cases a₁ <;> simp
    · rw [Function.update_of_ne hj]
      dsimp only [passiveGateOTPending, stepPrepMulGate]
      have hjne : j.val ≠ s.1.ctrl.gateDone := fun heq => hj (Fin.ext heq)
      simp [hcp, hjne]
  dsimp only [passiveIdealOfReal] at hot ⊢
  rw [hot, hpend]
  dsimp only [stepPrepMulGate, a₀, b₀, a₁, b₁, sA, passiveIdealOfReal]
  by_cases h0 : 0 ∈ C <;> by_cases h1 : 1 ∈ C <;>
    simp only [hd, Bool.and_false, h0, h1, ↓reduceIte, or_true, or_false]
  all_goals rfl

private theorem passive_step_outer_prepMul {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((passiveIdeal C_circ κ C).handle (.inr (.inr (.outer .prepMulGate)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((passiveReal C_circ κ C).handle
        (.inr (.inr (.outer .prepMulGate)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  have hcan_eq : (passiveIdealOfReal C_circ C s).1.canStepGate = s.1.ctrl.canStepGate := rfl
  have hgd_eq : (passiveIdealOfReal C_circ C s).1.gateDone = s.1.ctrl.gateDone := rfl
  by_cases hcan : s.1.ctrl.canStepGate = true <;> by_cases hlt : s.1.ctrl.gateDone < C_circ.size
  · rcases hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) with _ | ⟨op, w₀, w₁⟩
    · exact passive_step_outer_pure C_circ κ C .prepMulGate s .ack s.1
        (by simp [gmwHybrid, handlePrepMulGate, StateT.run, hcan, hlt, hbw])
        (by simp [simHandleOuter, simStepPrepMulGate, hcan_eq, hgd_eq, hcan, hlt, hbw]) rfl
    · refine (passive_ideal_inr C_circ κ C _ s).trans <| Eq.trans ?_
        (passive_map_of_closeEval
          (gmwPassive_closeEval_outer_prepMul C_circ κ C s hcan hlt hbw)).symm
      simp only [gmwPassiveSim, fsfe, StateT.run, simHandleOuter, simStepPrepMulGate, hcan_eq,
        hgd_eq, hcan, hlt, hbw, ↓reduceIte, ↓reduceDIte, PMF.map_bind, PMF.pure_map]
      have hweq := passive_step_outer_prepMul_eq C_circ C hs hcan hlt w₀ w₁
      by_cases h0 : 0 ∈ C
      · simp only [h0, ↓reduceIte, runWith_norm, pmf_norm]
        refine congrArg _ (funext fun r => congrArg _ (funext fun sc =>
          congrArg PMF.pure (Prod.ext rfl ?_)))
        have hw := hweq r sc
        simp only [passiveIdealOfReal, h0, true_or, decide_true, Bool.true_and, ↓reduceIte,
          gmw_simps] at hw ⊢
        refine Prod.ext ?_ rfl
        by_cases h1 : 1 ∈ C <;> simp only [h1, ↓reduceIte] at hw ⊢ <;> exact hw.symm
      · by_cases h1 : 1 ∈ C
        · simp only [h0, h1, ↓reduceIte, runWith_norm, pmf_norm]
          rw [ProbComp.eval_uniform]
          relabel_uniform (fun t₀ : Bool => xor t₀ (s.1.wireShare0 w₀ && s.1.wireShare1 w₁)) with r
          relabel_uniform (fun t₁ : Bool => xor t₁ (s.1.wireShare1 w₀ && s.1.wireShare0 w₁)) with sc
          refine congrArg PMF.pure (Prod.ext rfl ?_)
          have hw := hweq (xor r (s.1.wireShare0 w₀ && s.1.wireShare1 w₁))
            (xor sc (s.1.wireShare1 w₀ && s.1.wireShare0 w₁))
          simp only [passiveIdealOfReal, h0, h1, false_or, decide_false, decide_true,
            Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, gmw_simps,
            Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at hw ⊢
          exact Prod.ext hw.symm rfl
        · simp only [h0, h1, ↓reduceIte, runWith_norm, pmf_norm]
          symm
          drop_uniform with r
          drop_uniform with sc
          refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ rfl))
          simpa only [passiveIdealOfReal, h0, h1, or_self, decide_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte] using hweq r sc
  all_goals
    exact passive_step_outer_pure C_circ κ C .prepMulGate s .ack s.1
      (by dsimp only [gmwHybrid, handlePrepMulGate, StateT.run]; simp [hcan, hlt])
      (by dsimp only [simHandleOuter, simStepPrepMulGate]; simp [hcan_eq, hgd_eq, hcan, hlt]) rfl

private theorem passive_step_outer_finishMul_eq {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s)
    (hcp : s.1.ctrl.curPrep = true) (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    let sA := (passiveIdealOfReal C_circ C s).1
    let masks := (sA.gateMasks g₀).getD ⟨false, false⟩
    let pend := (sA.gateOTPending g₀).getD ⟨false, false⟩
    let rm := (s.1.gateMasks g₀).getD ⟨false, false⟩
    let t₀ := (OTMessages.mk rm.fstBit (rm.fstBit ^^ s.1.wireShare0 w₀)).select (s.1.wireShare1 w₁)
    let t₁ := (OTMessages.mk rm.sndBit (rm.sndBit ^^ s.1.wireShare0 w₁)).select (s.1.wireShare1 w₀)
    { sA with
        gateDone := s.1.ctrl.gateDone + 1, curPrep := false
        gateShare0 := if 0 ∈ C then Function.update sA.gateShare0 g₀ (some
          (mulShare0 op (sA.wireShare0 w₀) (sA.wireShare0 w₁) masks.fstBit masks.sndBit))
          else sA.gateShare0
        gateShare1 := if 1 ∈ C then Function.update sA.gateShare1 g₀ (some
          (mulShare1 op (sA.wireShare1 w₀) (sA.wireShare1 w₁) pend.fstBit pend.sndBit))
          else sA.gateShare1
        gateOTOut := if 1 ∈ C then Function.update sA.gateOTOut g₀ (some pend)
          else sA.gateOTOut } =
      (passiveIdealOfReal C_circ C (stepFinishMulGate s.1 g₀ op w₀ w₁ (some (.delivered t₀))
        (some (.delivered t₁)), s.2)).1 := by
  intro g₀ sA masks pend rm t₀ t₁
  have hd := gmwRealInv_delivered_false_of_lt hs hlt
  obtain ⟨hsf, hcf, hst, hct⟩ := hs.ot_curPrep hcp hlt hbw
  have hpend : passiveGateOTPending (stepFinishMulGate s.1 g₀ op w₀ w₁ (some (.delivered t₀))
      (some (.delivered t₁)), s.2) = passiveGateOTPending s := funext fun j => by
    dsimp only [passiveGateOTPending, stepFinishMulGate]
    by_cases hjeq : j = g₀
    · subst hjeq
      simp [g₀, hcp, hsf, hcf, hst, hct, otSelectedBit, t₀, t₁, rm]
    · have hjne : j.val ≠ s.1.ctrl.gateDone := fun heq => hjeq (Fin.ext heq)
      by_cases hjlt : j.val < s.1.ctrl.gateDone
      · simp [hjlt, Nat.lt_succ_of_lt hjlt, Function.update_of_ne hjeq]
      · simp [hjlt, hjne, show ¬ j.val < s.1.ctrl.gateDone + 1 by omega]
  have hpv : ∀ h1 : 1 ∈ C, pend = ⟨t₀, t₁⟩ := fun h1 => by
    simp [pend, sA, passiveIdealOfReal, h1, passiveGateOTPending, hcp, hsf, hcf, hst, hct,
      otSelectedBit, g₀, t₀, t₁, rm]
  dsimp only [passiveIdealOfReal, sA, stepFinishMulGate] at hpend hpv ⊢
  rw [hpend]
  by_cases h0 : 0 ∈ C <;> by_cases h1 : 1 ∈ C <;>
    simp [h0, h1, hd, hpv, gmw_simps, masks, sA, passiveIdealOfReal]

private theorem passive_step_outer_finishMul {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((passiveIdeal C_circ κ C).handle (.inr (.inr (.outer .finishMulGate)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((passiveReal C_circ κ C).handle
        (.inr (.inr (.outer .finishMulGate)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  have hcan_eq : (passiveIdealOfReal C_circ C s).1.canFinishMul = s.1.ctrl.canFinishMul := rfl
  have hgd_eq : (passiveIdealOfReal C_circ C s).1.gateDone = s.1.ctrl.gateDone := rfl
  by_cases hcan : s.1.ctrl.canFinishMul = true <;> by_cases hlt : s.1.ctrl.gateDone < C_circ.size
  · rcases hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) with _ | ⟨op, w₀, w₁⟩
    · exact passive_step_outer_pure C_circ κ C .finishMulGate s .ack s.1
        (by simp [gmwHybrid, handleFinishMulGate, StateT.run, hcan, hlt, hbw])
        (by simp [simHandleOuter, simStepFinishMulGate, hcan_eq, hgd_eq, hcan, hlt, hbw]) rfl
    · refine (passive_ideal_inr C_circ κ C _ s).trans <| Eq.trans ?_
        (passive_map_of_closeEval_pure
          (gmwPassive_closeEval_outer_finishMul C_circ κ C s hcan hlt hbw)).symm
      have hcp : s.1.ctrl.curPrep = true := by grind
      obtain ⟨hsf, hcf, hst, hct⟩ := hs.ot_curPrep hcp hlt hbw
      simp only [gmwPassiveSim, fsfe, StateT.run, simHandleOuter, simStepFinishMulGate, hcan_eq,
        hgd_eq, hcan, hlt, hbw, ↓reduceIte, ↓reduceDIte]
      have hot_eq : (passiveIdealOfReal C_circ C s).1.ot = fun j => (s.2 j).status := rfl
      rw [hot_eq, receiverOutput_of_some hsf hcf, receiverOutput_of_some hst hct]
      dsimp only [OTState.status]
      have hfeq := passive_step_outer_finishMul_eq C_circ C hs hcp hlt hbw
      let otF := s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ false)
      let otT := s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ true)
      rcases Bool.eq_false_or_eq_true otF.aborted with ha0 | ha0 <;>
        rcases Bool.eq_false_or_eq_true otT.aborted with ha1 | ha1 <;>
        rcases Bool.eq_false_or_eq_true otF.delivered with hd0 | hd0 <;>
        rcases Bool.eq_false_or_eq_true otT.delivered with hd1 | hd1 <;>
        simp only [otF, otT, ha0, ha1, hd0, hd1, Bool.or_false, Bool.or_true, Bool.and_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, runWith_norm, idealNetOracle_inr,
          StateT.run, SFEState.backdoor, ProbComp.eval_pure, pmf_norm] <;>
        first | rfl | exact congrArg PMF.pure (Prod.ext rfl (Prod.ext hfeq rfl))
  all_goals
    exact passive_step_outer_pure C_circ κ C .finishMulGate s .ack s.1
      (by dsimp only [gmwHybrid, handleFinishMulGate, StateT.run]; simp [hcan, hlt])
      (by dsimp only [simHandleOuter, simStepFinishMulGate]; simp [hcan_eq, hgd_eq, hcan, hlt]) rfl

/-- State-projection identity for `GMWNetQ.deliverOutput i`. -/
private theorem passiveIdealOfReal_deliver {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    {s : PassiveState n C_circ.size} {x : Fin 2 → BitString n} (hx : s.1.WireInv C_circ x)
    (hdone : s.1.ctrl.gateDone = C_circ.size) (i : Fin 2) :
    let y := circuitFunctionality 2 n k C_circ x i
    let s1 : GMWPassiveSimState n k C_circ.size :=
      { (passiveIdealOfReal C_circ C s).1 with
        delivered := Function.update s.1.ctrl.delivered i true }
    let out0 : BitString k := fun j =>
      s1.wireShare0 (C_circ.outputs (finProdFinEquiv (0, j))) ^^ y j
    let out1 : BitString k := fun j =>
      y j ^^ s1.wireShare1 (C_circ.outputs (finProdFinEquiv (1, j)))
    (if i ∈ C then
        (if i = 0 then { s1 with peerOut0 := some out0 } else { s1 with peerOut1 := some out1 })
      else s1) =
      (passiveIdealOfReal C_circ C ({ s.1 with ctrl := { s.1.ctrl with
        delivered := Function.update s.1.ctrl.delivered i true } }, s.2)).1 := by
  intro y s1 out0 out1
  have hrec := congrFun (gmwState_reconstructOutput_eq hx hdone i)
  by_cases hi : i ∈ C <;> obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp [passiveIdealOfReal, hi, s1, y, out0, out1, ← hrec, GMWState.reconstructOutput,
    gmw_simps, Function.update]
  all_goals rfl

private theorem passive_step_outer_deliverOutput {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s) :
    Machine.closeEval (((passiveIdeal C_circ κ C).handle
        (.inr (.inr (.outer (.deliverOutput i))))).run (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((passiveReal C_circ κ C).handle
        (.inr (.inr (.outer (.deliverOutput i))))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  have hc_eq : (passiveIdealOfReal C_circ C s).1.canDeliver = s.1.ctrl.canDeliver C_circ.size := rfl
  by_cases hc : s.1.ctrl.canDeliver C_circ.size = true
  · refine (passive_ideal_inr C_circ κ C _ s).trans <| Eq.trans ?_
      (passive_map_of_closeEval_pure
        (gmwPassive_closeEval_outer_pure C_circ κ C (.deliverOutput i) s .ack
          { s.1 with
            ctrl := { s.1.ctrl with delivered := Function.update s.1.ctrl.delivered i true } }
          (by simp [gmwHybrid, StateT.run, hc]))).symm
    obtain ⟨x, hx, hsub, hev⟩ := gmwRealInv_inputsShared_eval hs (by grind)
    have hnab : (!s.1.ctrl.aborted) = true := by grind
    have hmem := passiveIdealOfReal_deliver C_circ C hx (by grind) i
    have hev' : (⟨s.1.inputs, Function.update s.1.ctrl.delivered i true,
        s.1.ctrl.aborted⟩ : SFEState 2 (BitString n)).eval?
          (circuitFunctionality 2 n k C_circ) =
        some (circuitFunctionality 2 n k C_circ x) := hev
    simp only [gmwPassiveSim, fsfe, StateT.run, simHandleOuter, simStepDeliverOutput, hc_eq, hc,
      ↓reduceIte, runWith_norm, idealNetOracle_inr, SFEState.backdoor]
    simp only [passiveIdealOfReal, hnab, hsub, Bool.and_self, ↓reduceIte, ProbComp.eval_pure,
      pmf_norm] at hmem ⊢
    by_cases hi : i ∈ C <;>
      simp only [hi, ↓reduceIte, runWith_norm, idealNetOracle_inl, StateT.run, SFEState.input,
        SFEState.partyOutput, Function.update_self, hev', Option.map_some, ProbComp.eval_pure,
        pmf_norm] at hmem ⊢
    · by_cases hi0 : i = 0 <;>
        simp only [hi0, ↓reduceIte, runWith_norm, pmf_norm] at hmem ⊢ <;>
        exact congrArg PMF.pure (Prod.ext rfl (Prod.ext hmem rfl))
    · exact congrArg PMF.pure (Prod.ext rfl (Prod.ext hmem rfl))
  · exact passive_step_outer_pure C_circ κ C (.deliverOutput i) s .ack s.1
      (by simp [gmwHybrid, StateT.run, hc])
      (by simp [simHandleOuter, simStepDeliverOutput, hc_eq, Bool.eq_false_iff.mpr hc]) rfl

private theorem passive_step_sub {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin (2 * C_circ.size)) (sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor)
    {s : PassiveState n C_circ.size} :
    Machine.closeEval (((passiveIdeal C_circ κ C).handle (.inr (.inr (.sub j sq)))).run
        (passiveIdealOfReal C_circ C s)) =
      (Machine.closeEval (((passiveReal C_circ κ C).handle (.inr (.inr (.sub j sq)))).run s)).map
        (fun y => (y.1, passiveIdealOfReal C_circ C y.2)) := by
  refine (passive_ideal_inr C_circ κ C _ s).trans <| Eq.trans ?_
    (passive_map_of_closeEval (gmwPassive_closeEval_inr_inr_sub C_circ κ C j sq s)).symm
  rcases sq with ⟨i, x⟩ | bq
  · simp only [gmwPassiveSim, fsfe, StateT.run, runWith_norm, pmf_norm]
    rfl
  · simp only [gmwPassiveSim, fsfe, StateT.run, runWith_norm, pmf_norm]
    obtain ⟨hsm, hrc, hst⟩ := stepOTState_fields bq (s.2 j)
    have hsm_eq (g' : Fin C_circ.size) (b : Bool) :
        (Function.update s.2 j (stepOTState bq (s.2 j)) (slot g' b)).senderMsgs =
          (s.2 (slot g' b)).senderMsgs := by
      by_cases h : slot g' b = j <;> simp [Function.update, h, hsm]
    have hrc_eq (g' : Fin C_circ.size) (b : Bool) :
        (Function.update s.2 j (stepOTState bq (s.2 j)) (slot g' b)).receiverChoice =
          (s.2 (slot g' b)).receiverChoice := by
      by_cases h : slot g' b = j <;> simp [Function.update, h, hrc]
    refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ rfl))
    dsimp only [passiveIdealOfReal]
    congr 1
    · by_cases h1 : 1 ∈ C <;> simp only [h1, ↓reduceIte]
      funext g'
      simp only [passiveGateOTPending, otSelectedBit, hsm_eq g' false, hrc_eq g' false,
        hsm_eq g' true, hrc_eq g' true]
    · funext j'
      by_cases hj : j' = j <;> simp [Function.update, hj, hst]

/-- Exact single-activation kernel commutation between `execMachine (fsfe ...) (gmwPassiveSim ...)`
and `corruptRouter C (gmwPassiveProtocol C_circ κ C)` under `GMWRealInv`. -/
theorem passive_step {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SFEInput (BitString n)) ⊕ GMWPassiveNetQ n C_circ.size)
    (s : PassiveState n C_circ.size) (hs : GMWRealInv C_circ s) :
    (PMF.pure (passiveIdealOfReal C_circ C s)).bind (fun s₁ =>
        Machine.closeEval (((execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
          (gmwPassiveSim C_circ) κ C).handle q).run s₁)) =
      (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle q).run s)).bind
        fun y => (PMF.pure (passiveIdealOfReal C_circ C y.2)).map fun s₁ => (y.1, s₁) := by
  refine (PMF.pure_bind _ _).trans <| Eq.trans ?_
    (by
      simp only [PMF.pure_map]
      rfl)
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | ⟨gq | ⟨j, sq⟩⟩⟩
  · exact passive_step_inl C_circ κ C i inp hs
  · exact passive_step_inr_inl C_circ κ C i inp hs
  · cases gq with
    | shareInput i => exact passive_step_outer_shareInput C_circ κ C i hs
    | evalLocalGate => exact passive_step_outer_evalLocalGate C_circ κ C hs
    | prepMulGate => exact passive_step_outer_prepMul C_circ κ C hs
    | finishMulGate => exact passive_step_outer_finishMul C_circ κ C hs
    | deliverOutput i => exact passive_step_outer_deliverOutput C_circ κ C i hs
    | abort =>
      refine (passive_ideal_inr C_circ κ C _ s).trans <| Eq.trans ?_
        (passive_map_of_closeEval_pure (gmwPassive_closeEval_outer_pure C_circ κ C .abort s .ack
          { s.1 with ctrl := { s.1.ctrl with aborted := true } } rfl)).symm
      simp only [gmwPassiveSim, fsfe, StateT.run, simHandleOuter, runWith_norm,
        idealNetOracle_inr, ProbComp.eval_pure, pmf_norm]
      rfl
    | readView i =>
      by_cases hi : i ∈ C
      · exact passive_step_outer_pure C_circ κ C (.readView i) s
          (.view (some (s.1.extractView C_circ i))) s.1 (by simp [gmwHybrid, StateT.run, hi])
          (by simp [simHandleOuter, hi, passiveIdealOfReal_extractView C_circ s hi]) rfl
      · exact passive_step_outer_pure C_circ κ C (.readView i) s (.view none) s.1
          (by simp [gmwHybrid, StateT.run, hi]) (by simp [simHandleOuter, hi]) rfl
  · exact passive_step_sub C_circ κ C j sq

end Cslib.Crypto.Protocols.UC.GMW2PC
