/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.PassiveDefs
public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.WireInv
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Closed-Step Equations and State Invariant for Passive-OT Two-Party GMW

This module provides single-step `Machine.closeEval` equations for `gmwPassiveProtocol C_circ`
and establishes the real-execution invariant `GMWRealInv` together with its preservation lemma
`passive_keep`. It is internal to `GMW2PC.Concrete` and `GMW2PC.PassiveSimulation` and is not
re-exported publicly.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMW2PC.PassiveState`: product state of `gmwPassiveProtocol`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.stepOTState`, `Cslib.Crypto.Protocols.UC.GMW2PC.prepMulOT`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPartyStep`, `Cslib.Crypto.Protocols.UC.GMW2PC.otPartyStep`:
  deterministic transition helpers matching `fot Bool` and `gmwHybrid`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.GMWRealInv`: inductive real-world invariant relating `GMWState`
  control flags, wire shares, multiplication masks, and `fot Bool` session states.

## Main results

* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassive_closeEval_inl`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassive_closeEval_inr_inl`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassive_closeEval_inr_inr_sub`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassive_closeEval_inr_inr_outer`: single-activation
  `Machine.closeEval` equations for `corruptRouter C (gmwPassiveProtocol C_circ κ C)`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.sessionRouter_queryOT`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.sessionRouter_prepMulOT`: subroutine `fot` routing lemmas under
  `sessionRouter ∅`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.passive_keep`: `GMWRealInv` is preserved by every activation of
  `corruptRouter C (gmwPassiveProtocol C_circ κ C)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.GMW2PC

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.Protocols.MPC (circuitFunctionality)

/-- Product state of `gmwPassiveProtocol C_circ` (hybrid GMW state paired with `2 * gCount`
underlying `fot Bool` states). -/
abbrev PassiveState (n gCount : ℕ) : Type :=
  GMWState n gCount × (Fin (2 * gCount) → OTState Bool)

private noncomputable abbrev passiveSession (m κ : ℕ) :=
  sessionRouter ∅ fun (_ : Fin m) => (fot Bool).toProtocol κ ∅

private abbrev passiveSpec (n k gCount : ℕ) :=
  protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
    (GMWPassiveNetQ n gCount) (GMWPassiveNetR n k gCount)

/-- Distinct halves `slot g₁ false` and `slot g₂ true` never collide. -/
theorem slot_false_ne_true {gCount : ℕ} (g₁ g₂ : Fin gCount) :
    slot g₁ false ≠ slot g₂ true := by simp

/-- Full `OTState Bool` transition corresponding to `fot`'s `onBackdoor` handler. -/
def stepOTState (q : OTBackdoor) (st : OTState Bool) : OTState Bool :=
  match q with
  | .query => st
  | .deliver =>
    if st.senderMsgs.isSome && st.receiverChoice.isSome && !st.aborted then
      { st with delivered := true }
    else st
  | .abort => if !st.delivered then { st with aborted := true } else st

/-- `stepOTState` preserves `senderMsgs` and `receiverChoice`, and its `status` matches
`stepOTStatus`. -/
theorem stepOTState_fields (q : OTBackdoor) (st : OTState Bool) :
    (stepOTState q st).senderMsgs = st.senderMsgs ∧
      (stepOTState q st).receiverChoice = st.receiverChoice ∧
      (stepOTState q st).status = (stepOTStatus q st.status).2 := by
  cases q <;>
    dsimp only [stepOTState, stepOTStatus, OTState.status] <;>
    (try split_ifs) <;>
    simp_all

/-- Combined OT state update executed by `handlePrepMulGate` across both slots of gate `g₀`. -/
@[expose] def prepMulOT {gCount : ℕ} (ot : Fin (2 * gCount) → OTState Bool)
    (g₀ : Fin gCount) (a₀ b₀ a₁ b₁ r sc : Bool) : Fin (2 * gCount) → OTState Bool :=
  let s0 := Function.update ot (slot g₀ false)
    (if (ot (slot g₀ false)).senderMsgs.isNone then
      { ot (slot g₀ false) with senderMsgs := some ⟨r, xor r a₀⟩ }
    else ot (slot g₀ false))
  let s1 := Function.update s0 (slot g₀ true)
    (if (s0 (slot g₀ true)).senderMsgs.isNone then
      { s0 (slot g₀ true) with senderMsgs := some ⟨sc, xor sc b₀⟩ }
    else s0 (slot g₀ true))
  let s2 := Function.update s1 (slot g₀ false)
    (if (s1 (slot g₀ false)).receiverChoice.isNone then
      { s1 (slot g₀ false) with receiverChoice := some b₁ }
    else s1 (slot g₀ false))
  Function.update s2 (slot g₀ true)
    (if (s2 (slot g₀ true)).receiverChoice.isNone then
      { s2 (slot g₀ true) with receiverChoice := some a₁ }
    else s2 (slot g₀ true))

/-- Deterministic state and reply step of `gmwHybrid` on party input `(i, inp)`. -/
@[expose] def gmwPartyStep {n k : ℕ} (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (i : Fin 2) (inp : SFEInput (BitString n)) (g : GMWState n C_circ.size) :
    Option (SFEOutput (BitString k)) × GMWState n C_circ.size :=
  match inp with
  | .input val =>
    if (g.inputs i).isNone then (none, { g with inputs := Function.update g.inputs i (some val) })
    else (none, g)
  | .query => (g.partyOutput C_circ i, g)

/-- Deterministic single-step transition of an honest `fot Bool` session on party input `(i, inp)`.
-/
@[expose] def otPartyStep (i : Fin 2) (inp : OTInput Bool) (st : OTState Bool) :
    Option (OTOutput Bool) × OTState Bool :=
  if i = 0 then
    match inp with
    | .send msgs =>
      (none, if st.senderMsgs.isNone then { st with senderMsgs := some msgs } else st)
    | _ => (none, st)
  else
    match inp with
    | .choose b =>
      (none, if st.receiverChoice.isNone then { st with receiverChoice := some b } else st)
    | .query => (st.receiverOutput, st)
    | _ => (none, st)

/-- Closed step of `gmwPassiveProtocol C_circ` on an unrouted party input `.inl (i, inp)`. -/
private theorem gmwPassive_closeEval_party {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (BitString n))
    (g : GMWState n C_circ.size) (ot : Fin (2 * C_circ.size) → OTState Bool) :
    Machine.closeEval (((gmwPassiveProtocol C_circ κ C).handle (.inl (i, inp))).run (g, ot)) =
      PMF.pure ((gmwPartyStep C_circ i inp g).1, ((gmwPartyStep C_circ i inp g).2, ot)) := by
  refine (Machine.closeEval_comp_handle (multiHybridWrap (gmwHybrid C_circ κ C))
    (sessionRouter ∅ fun _ => (fot Bool).toProtocol κ ∅) (.inl (i, inp)) g ot).trans ?_
  cases inp <;>
    dsimp only [multiHybridWrap, pkgMultiHybridWrap, gmwHybrid, gmwPartyStep, StateT.run] <;>
    (try split_ifs) <;>
    uc_norm [liftMultiParty_pure]

/-- Closed step of `corruptRouter C (gmwPassiveProtocol C_circ κ C)` on party input `.inl`. -/
theorem gmwPassive_closeEval_inl {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (BitString n)) (s : PassiveState n C_circ.size) :
    (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inl (i, inp))).run s) :
        PMF (Option (SFEOutput (BitString k)) × PassiveState n C_circ.size)) =
      if i ∈ C then PMF.pure (none, s)
      else
        PMF.pure ((gmwPartyStep C_circ i inp s.1).1, ((gmwPartyStep C_circ i inp s.1).2, s.2)) := by
  split_ifs with hi
  · rw [corruptRouter_handle_inl_of_mem _ _ hi]
    exact Machine.closeEval_pure _
  · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
    exact gmwPassive_closeEval_party C_circ κ C i inp s.1 s.2

/-- Closed step of `corruptRouter C (gmwPassiveProtocol C_circ κ C)` on adversary-routed party
input `.inr (.inl (i, inp))`. -/
theorem gmwPassive_closeEval_inr_inl {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (BitString n)) (s : PassiveState n C_circ.size) :
    (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inl (i, inp)))).run s) :
        PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)) =
      if i ∈ C then
        PMF.pure (.inl (gmwPartyStep C_circ i inp s.1).1, ((gmwPartyStep C_circ i inp s.1).2, s.2))
      else PMF.pure (.inl none, s) := by
  split_ifs with hi
  · refine (closeEval_corruptRouter_inr_inl_mem C (gmwPassiveProtocol C_circ κ C) hi _ s).trans ?_
    exact (congrArg (PMF.map _) (gmwPassive_closeEval_party C_circ κ C i inp s.1 s.2)).trans
      (PMF.pure_map _ _)
  · exact closeEval_corruptRouter_inr_inl_notMem C _ hi _ _

/-- Closed network step of an honest (`C = ∅`) `fot Bool` session. -/
private theorem fot_empty_closeEval_inr (κ : ℕ) (sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor)
    (st : OTState Bool) :
    Machine.closeEval (((corruptRouter ∅ ((fot Bool).toProtocol κ ∅)).handle (.inr sq)).run st) =
      match sq with
      | .inl _ => PMF.pure (.inl none, st)
      | .inr bq => PMF.pure (.inr (stepOTStatus bq st.status).1, stepOTState bq st) := by
  rcases sq with ⟨i, x⟩ | bq
  · rw [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i)]
    exact Machine.closeEval_pure _
  · rw [corruptRouter_handle_inr_inr]
    uc_norm
    cases bq <;>
      dsimp only [IdealFunctionality.toProtocol, fot, StateT.run, stepOTStatus, stepOTState,
        OTState.status] <;>
      (try split_ifs) <;>
      uc_norm [ProbComp.eval_pure]

private theorem gmwPassive_closeEval_inr_inr_comp {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (mq : MultiNetQ (2 * C_circ.size) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor))
    (s : PassiveState n C_circ.size) :
    (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr mq))).run s) :
        PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)) =
      (Machine.closeEval ((passiveSession (2 * C_circ.size) κ).runFrom
        (((multiHybridWrap (gmwHybrid C_circ κ C)).handle (.inr mq)).run s.1) s.2)).map
        fun ((r, gmw), ot) => (.inr r, (gmw, ot)) := by
  refine (closeEval_corruptRouter_inr_inr C (gmwPassiveProtocol C_circ κ C) _ s).trans <|
    (congrArg (PMF.map _) (Machine.closeEval_comp_handle (multiHybridWrap (gmwHybrid C_circ κ C))
      (passiveSession (2 * C_circ.size) κ) (.inr mq) s.1 s.2)).trans ?_
  uc_norm

/-- Closed subroutine-network step of `corruptRouter C (gmwPassiveProtocol C_circ κ C)` on
`.inr (.inr (.sub j sq))`. -/
theorem gmwPassive_closeEval_inr_inr_sub {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin (2 * C_circ.size)) (sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor)
    (s : PassiveState n C_circ.size) :
    (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.sub j sq)))).run s) :
        PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)) =
      match sq with
      | .inl _ => PMF.pure (.inr (.inr (.inl none)), s)
      | .inr bq =>
        PMF.pure (.inr (.inr (.inr (stepOTStatus bq (s.2 j).status).1)),
          (s.1, Function.update s.2 j (stepOTState bq (s.2 j)))) := by
  refine (gmwPassive_closeEval_inr_inr_comp C_circ κ C (.sub j sq) s).trans <|
    (congrArg (PMF.map _) (congrArg (fun p => Machine.closeEval
      ((passiveSession _ κ).runFrom p s.2))
      (multiHybridWrap_handle_inr_sub (gmwHybrid C_circ κ C) j sq s.1))).trans ?_
  uc_norm
  refine (congrArg (PMF.bind · _) (congrArg Machine.closeEval
    (SSP.parFinDep_handle (fun _ => corruptRouter ∅ ((fot Bool).toProtocol κ ∅)) j
      (.inr sq) s.2))).trans ?_
  uc_norm
  refine (congrArg (PMF.bind · _) (fot_empty_closeEval_inr κ sq (s.2 j))).trans ?_
  rcases sq with ⟨i, x⟩ | bq
  · uc_norm
    exact congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (Function.update_eq_self j s.2)))
  · uc_norm

/-- Closed outer-network step of `corruptRouter C (gmwPassiveProtocol C_circ κ C)` on
`.inr (.inr (.outer gq))`. -/
theorem gmwPassive_closeEval_inr_inr_outer {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (gq : GMWNetQ) (s : PassiveState n C_circ.size) :
    (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer gq)))).run s) :
        PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)) =
      (Machine.closeEval ((sessionRouter ∅ fun (_ : Fin (2 * C_circ.size)) =>
          (fot Bool).toProtocol κ ∅).runFrom
          (liftMultiParty (((gmwHybrid C_circ κ C).handle (.inr gq)).run s.1)) s.2)).map
        fun ((r, gmw), ot) => (.inr (.inl r), (gmw, ot)) := by
  refine (gmwPassive_closeEval_inr_inr_comp C_circ κ C (.outer gq) s).trans <|
    (congrArg (PMF.map _) (congrArg (fun p => Machine.closeEval
      ((passiveSession _ κ).runFrom p s.2))
      (multiHybridWrap_handle_inr_outer (gmwHybrid C_circ κ C) gq s.1))).trans ?_
  uc_norm

/-- Routing a single `queryOT j i inp` step through `sessionRouter ∅ (fot Bool)` reduces to
the deterministic transition `otPartyStep i inp`. -/
theorem sessionRouter_queryOT {m : ℕ} (κ : ℕ) (j : Fin m) (i : Fin 2) (inp : OTInput Bool)
    (ot : Fin m → OTState Bool) {β : Type}
    (k : Option (OTOutput Bool) → ProbOracleComp (multiPartySpec m 2 (OTInput Bool)
      (OTOutput Bool)) β) :
    Machine.closeEval ((sessionRouter ∅ fun (_ : Fin m) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (queryOT j i inp >>= k)) ot) =
      Machine.closeEval ((sessionRouter ∅ fun (_ : Fin m) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (k (otPartyStep i inp (ot j)).1))
        (Function.update ot j (otPartyStep i inp (ot j)).2)) := by
  refine closeEval_runFrom_sessionRouter_liftMultiParty_query_pure
    (∅ : Finset (Fin 2)) (fun _ => (fot Bool).toProtocol κ ∅) ⟨j, i, inp⟩ ot _ _ k ?_
  rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty i)]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    cases inp <;>
      dsimp only [IdealFunctionality.toProtocol, fot, otPartyStep, StateT.run, corruptRouter] <;>
      simp only [Fin.reduceEq, ↓reduceIte] <;>
      (try split_ifs) <;>
      uc_norm [ProbComp.eval_pure]

/-- Pulling a private sample out of honest `sessionRouter ∅ (fot Bool)` closed evaluation. -/
private theorem closeEval_passiveSession_sample_bind {m : ℕ} (κ : ℕ) (ot : Fin m → OTState Bool)
    {α β : Type} (p : ProbComp α)
    (k : α → ProbOracleComp (multiPartySpec m 2 (OTInput Bool) (OTOutput Bool)) β) :
    Machine.closeEval ((passiveSession m κ).runFrom
        (liftMultiParty (ProbOracleComp.sample p >>= k)) ot) =
      p.eval.bind fun a =>
        Machine.closeEval ((passiveSession m κ).runFrom (liftMultiParty (k a)) ot) :=
  closeEval_runFrom_liftMultiParty_sample_bind (passiveSession m κ) p k ot

/-- Polling `queryOT j 1 .query` under honest `sessionRouter ∅ (fot Bool)` reads
`receiverOutput` without modifying the OT state vector. -/
private theorem sessionRouter_queryOT_query {m : ℕ} (κ : ℕ) (j : Fin m)
    (ot : Fin m → OTState Bool) {β : Type}
    (k : Option (OTOutput Bool) → ProbOracleComp (multiPartySpec m 2 (OTInput Bool)
      (OTOutput Bool)) β) :
    Machine.closeEval ((passiveSession m κ).runFrom
        (liftMultiParty (queryOT j 1 .query >>= k)) ot) =
      Machine.closeEval ((passiveSession m κ).runFrom
        (liftMultiParty (k (ot j).receiverOutput)) ot) :=
  (sessionRouter_queryOT κ j 1 .query ot k).trans <|
    congrArg (fun st => Machine.closeEval ((passiveSession m κ).runFrom _ st))
      (Function.update_eq_self j ot)

/-- Batched reduction of the four `queryOT` calls issued by `handlePrepMulGate` to `prepMulOT`. -/
theorem sessionRouter_prepMulOT {gCount : ℕ} (κ : ℕ)
    (g₀ : Fin gCount) (a₀ b₀ a₁ b₁ r sc : Bool) (ot : Fin (2 * gCount) → OTState Bool)
    {β : Type} (k : β) :
    Machine.closeEval ((sessionRouter ∅
        fun (_ : Fin (2 * gCount)) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (do
          let _ ← queryOT (slot g₀ false) 0 (.send ⟨r, xor r a₀⟩)
          let _ ← queryOT (slot g₀ true) 0 (.send ⟨sc, xor sc b₀⟩)
          let _ ← queryOT (slot g₀ false) 1 (.choose b₁)
          let _ ← queryOT (slot g₀ true) 1 (.choose a₁)
          pure k)) ot) =
      Machine.closeEval ((sessionRouter ∅
        fun (_ : Fin (2 * gCount)) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (pure k)) (prepMulOT ot g₀ a₀ b₀ a₁ b₁ r sc)) :=
  (sessionRouter_queryOT κ (slot g₀ false) 0 _ ot _).trans <|
    (sessionRouter_queryOT κ (slot g₀ true) 0 _ _ _).trans <|
      (sessionRouter_queryOT κ (slot g₀ false) 1 _ _ _).trans <|
        sessionRouter_queryOT κ (slot g₀ true) 1 _ _ _

private theorem closeEval_passiveSession_pure {m : ℕ} (κ : ℕ) (ot : Fin m → OTState Bool)
    {β : Type} (a : β) :
    Machine.closeEval ((passiveSession m κ).runFrom (liftMultiParty (pure a)) ot) =
      PMF.pure (a, ot) := by
  rw [liftMultiParty_pure]
  uc_norm

/-- Pure outer-network step of `corruptRouter C (gmwPassiveProtocol C_circ κ C)`. -/
theorem gmwPassive_closeEval_outer_pure {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (gq : GMWNetQ) (s : PassiveState n C_circ.size)
    (r : GMWNetR n k C_circ.size) (s1' : GMWState n C_circ.size)
    (hstep : ((gmwHybrid C_circ κ C).handle (.inr gq)).run s.1 = pure (r, s1')) :
    (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer gq)))).run s) :
        PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)) =
      PMF.pure (.inr (.inl r), (s1', s.2)) :=
  (gmwPassive_closeEval_inr_inr_outer C_circ κ C gq s).trans <|
    (congrArg (PMF.map _) ((congrArg (fun p => Machine.closeEval ((passiveSession _ κ).runFrom
        (liftMultiParty p) s.2)) hstep).trans
      (closeEval_passiveSession_pure κ s.2 (r, s1')))).trans (PMF.pure_map _ _)

/-- Closed outer step for active `shareInput i` when the guard holds. -/
theorem gmwPassive_closeEval_outer_shareInput {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (s : PassiveState n C_circ.size)
    (hc : ((s.1.inputs i).isSome && (s.1.ctrl.inMask i).isNone && !s.1.ctrl.aborted) = true) :
    (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer (.shareInput i))))).run s) :
        PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)) =
      ($ᵗ BitString n).eval.bind fun m => PMF.pure (.inr (.inl .ack),
        ({ s.1 with ctrl := { s.1.ctrl with
          inMask := Function.update s.1.ctrl.inMask i (some m) } }, s.2)) := by
  refine (gmwPassive_closeEval_inr_inr_outer C_circ κ C (.shareInput i) s).trans ?_
  simp only [gmwHybrid, StateT.run, hc, ↓reduceIte]
  rw [closeEval_passiveSession_sample_bind]
  exact (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun m =>
    (congrArg (PMF.map _) (closeEval_passiveSession_pure κ s.2 _)).trans (PMF.pure_map _ _)))

/-- Closed outer step for active `prepMulGate` on a binary gate. -/
theorem gmwPassive_closeEval_outer_prepMul {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (s : PassiveState n C_circ.size) (hcan : s.1.ctrl.canStepGate = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate} {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)) :
    (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer .prepMulGate)))).run s) :
        PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)) =
      ($ᵗ Bool).eval.bind fun r => ($ᵗ Bool).eval.bind fun sc =>
        PMF.pure (.inr (.inl .ack),
          (stepPrepMulGate s.1 ⟨s.1.ctrl.gateDone, hlt⟩ w₀ w₁ r sc,
            prepMulOT s.2 ⟨s.1.ctrl.gateDone, hlt⟩
              (s.1.wireShare0 w₀) (s.1.wireShare0 w₁)
              (s.1.wireShare1 w₀) (s.1.wireShare1 w₁) r sc)) := by
  refine (gmwPassive_closeEval_inr_inr_outer C_circ κ C .prepMulGate s).trans ?_
  simp only [gmwHybrid, handlePrepMulGate, StateT.run, hcan, ↓reduceIte, hlt, ↓reduceDIte, hbw]
  rw [closeEval_passiveSession_sample_bind]
  refine (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun r => ?_))
  rw [closeEval_passiveSession_sample_bind]
  exact (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun sc =>
    (congrArg (PMF.map _) ((sessionRouter_prepMulOT κ _ _ _ _ _ r sc s.2 _).trans
      (closeEval_passiveSession_pure κ _ _))).trans (PMF.pure_map _ _)))

/-- Closed outer step for active `finishMulGate` on a binary gate. -/
theorem gmwPassive_closeEval_outer_finishMul {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (s : PassiveState n C_circ.size) (hcan : s.1.ctrl.canFinishMul = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate} {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)) :
    (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer .finishMulGate)))).run s) :
        PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)) =
      PMF.pure (.inr (.inl .ack),
        (stepFinishMulGate s.1 ⟨s.1.ctrl.gateDone, hlt⟩ op w₀ w₁
          (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ false)).receiverOutput
          (s.2 (slot ⟨s.1.ctrl.gateDone, hlt⟩ true)).receiverOutput, s.2)) := by
  refine (gmwPassive_closeEval_inr_inr_outer C_circ κ C .finishMulGate s).trans ?_
  dsimp only [gmwHybrid, handleFinishMulGate, StateT.run]
  rw [ite_eq_left hcan, dite_eq_left hlt, hbw]
  refine (congrArg (PMF.map _) ?_).trans (PMF.pure_map _ ((GMWNetR.ack, _), s.2))
  rw [sessionRouter_queryOT_query, sessionRouter_queryOT_query, closeEval_passiveSession_pure]
  rfl

/-- Real-execution state invariant relating `GMWState` control flags, wire-sharing (`WireInv`),
and the `2 * C_circ.size` underlying `fot Bool` session states. -/
structure GMWRealInv {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)) : Prop where
  /-- A sampled input-sharing mask implies the corresponding party input was submitted. -/
  mask_imp_input : ∀ i : Fin 2, (s.1.ctrl.inMask i).isSome = true → (s.1.inputs i).isSome = true
  /-- Completed gate counter never exceeds `C_circ.size`. -/
  gateDone_le : s.1.ctrl.gateDone ≤ C_circ.size
  /-- Once both input-sharing masks exist, `s.1.WireInv C_circ x` holds for the inputs `x`. -/
  wireInv : s.1.ctrl.inputsShared = true → ∃ x : Fin 2 → BitString n, s.1.WireInv C_circ x
  /-- Advancing past gate `0` requires both inputs to be shared. -/
  pos_gateDone_inputsShared : 0 < s.1.ctrl.gateDone → s.1.ctrl.inputsShared = true
  /-- A prepared multiplication gate requires both inputs to be shared. -/
  curPrep_inputsShared : s.1.ctrl.curPrep = true → s.1.ctrl.inputsShared = true
  /-- Output delivery requires shared inputs and completion of all `C_circ.size` gates. -/
  delivered_ready : ∀ i : Fin 2,
    s.1.ctrl.delivered i = true → s.1.ctrl.inputsShared = true ∧ s.1.ctrl.gateDone = C_circ.size
  /-- When `curPrep = true`, the current gate `gateDone < C_circ.size` is a binary gate. -/
  curPrep_mul : s.1.ctrl.curPrep = true → ∃ hlt : s.1.ctrl.gateDone < C_circ.size,
    ∃ op w₀ w₁, binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)
  /-- Unprepared / future OT session pairs still have empty sender and receiver inputs. -/
  ot_unused_ge : ∀ g' : Fin C_circ.size,
    (s.1.ctrl.gateDone < g'.val ∨ (g'.val = s.1.ctrl.gateDone ∧ s.1.ctrl.curPrep = false)) →
    ∀ b : Bool, (s.2 (slot g' b)).senderMsgs = none ∧ (s.2 (slot g' b)).receiverChoice = none
  /-- While `curPrep = true`, both OT sessions of the current gate match `gateMasks` and wire
  shares. -/
  ot_curPrep : s.1.ctrl.curPrep = true → ∀ (hlt : s.1.ctrl.gateDone < C_circ.size) {op w₀ w₁},
    binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁) →
    let g : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    let masks := (s.1.gateMasks g).getD ⟨false, false⟩
    (s.2 (slot g false)).senderMsgs = some ⟨masks.fstBit, xor masks.fstBit (s.1.wireShare0 w₀)⟩ ∧
    (s.2 (slot g false)).receiverChoice = some (s.1.wireShare1 w₁) ∧
    (s.2 (slot g true)).senderMsgs = some ⟨masks.sndBit, xor masks.sndBit (s.1.wireShare0 w₁)⟩ ∧
    (s.2 (slot g true)).receiverChoice = some (s.1.wireShare1 w₀)
  /-- Recorded OT outputs are `none` at or above `gateDone`. -/
  gateOTOut_ge : ∀ g' : Fin C_circ.size, s.1.ctrl.gateDone ≤ g'.val → s.1.gateOTOut g' = none

/-- Under `GMWRealInv`, once `inputsShared = true`, `s.1` agrees with an all-submitted `SFEState`
whose ideal circuit evaluation equals `circuitFunctionality 2 n k C_circ x`. -/
theorem gmwRealInv_inputsShared_eval {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (h : GMWRealInv C_circ s) (his : s.1.ctrl.inputsShared = true) :
    let sF : SFEState 2 (BitString n) :=
      { inputs := s.1.inputs, delivered := s.1.ctrl.delivered, aborted := s.1.ctrl.aborted }
    ∃ x : Fin 2 → BitString n, s.1.WireInv C_circ x ∧
      sF.allSubmitted = true ∧
      sF.eval? (circuitFunctionality 2 n k C_circ) =
        some (circuitFunctionality 2 n k C_circ x) := by
  intro sF
  obtain ⟨x, hx⟩ := h.wireInv his
  have hsub : ∀ i : Fin 2, (sF.inputs i).isSome = true := fun i => by
    fin_cases i <;> simp [sF, hx.input0, hx.input1]
  refine ⟨x, hx, by simp [SFEState.allSubmitted, hsub], ?_⟩
  dsimp only [SFEState.eval?]
  split_ifs
  congr 2
  funext i
  fin_cases i <;> simp [sF, hx.input0, hx.input1]

/-- Under `GMWRealInv`, the projected `SFEState.partyOutput` agrees with `GMWState.partyOutput`
at every party `i`. -/
theorem gmwRealInv_partyOutput_eq {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (h : GMWRealInv C_circ s) (i : Fin 2) :
    ({ inputs := s.1.inputs, delivered := s.1.ctrl.delivered, aborted := s.1.ctrl.aborted } :
        SFEState 2 (BitString n)).partyOutput (circuitFunctionality 2 n k C_circ) i =
      s.1.partyOutput C_circ i := by
  by_cases hd : s.1.ctrl.delivered i = true
  · obtain ⟨his, hdone⟩ := h.delivered_ready i hd
    obtain ⟨x, hx, _, hev⟩ := gmwRealInv_inputsShared_eval h his
    rw [partyOutput_of_delivered C_circ s.1 hd]
    simp [SFEState.partyOutput, hd, hev, ← gmwState_reconstructOutput_eq hx hdone i]
  · have hdf : s.1.ctrl.delivered i = false := Bool.eq_false_iff.mpr hd
    rw [partyOutput_of_not_delivered C_circ s.1 hdf]
    simp [SFEState.partyOutput, hdf]

private theorem wireInv_of_fields {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {x : Fin 2 → BitString n}
    {s s' : GMWState n C_circ.size} (hx : s.WireInv C_circ x)
    (h0 : s'.inputs = s.inputs) (hm : s'.ctrl.inMask = s.ctrl.inMask)
    (hgd : s'.ctrl.gateDone = s.ctrl.gateDone)
    (hs0 : s'.gateShare0 = s.gateShare0) (hs1 : s'.gateShare1 = s.gateShare1) :
    s'.WireInv C_circ x :=
  ⟨h0 ▸ hx.input0, h0 ▸ hx.input1, hm ▸ hx.mask0, hm ▸ hx.mask1, hgd ▸ hx.gateDone_le,
    fun g hg => hs0 ▸ hs1 ▸ hx.gate_xor_eq g (hgd ▸ hg)⟩

/-- Shared `GMWRealInv` preservation when advancing `gateDone` by `1` and clearing `curPrep`. -/
private theorem gmwRealInv_advance_gate {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {s : PassiveState n C_circ.size}
    (hs : GMWRealInv C_circ s) (his : s.1.ctrl.inputsShared = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {s1' : GMWState n C_circ.size}
    (hmask : s1'.ctrl.inMask = s.1.ctrl.inMask) (hin : s1'.inputs = s.1.inputs)
    (hgd : s1'.ctrl.gateDone = s.1.ctrl.gateDone + 1) (hcp : s1'.ctrl.curPrep = false)
    (hdel : s1'.ctrl.delivered = s.1.ctrl.delivered)
    (hwi : ∃ x, s1'.WireInv C_circ x)
    (hout : ∀ g' : Fin C_circ.size, s1'.ctrl.gateDone ≤ g'.val → s1'.gateOTOut g' = none) :
    GMWRealInv C_circ (s1', s.2) :=
  ⟨fun i hm => hin ▸ hs.mask_imp_input i (hmask ▸ hm), hgd ▸ hlt, fun _ => hwi,
    fun _ => by simpa [GMWControl.inputsShared, hmask] using his,
    fun h => absurd (hcp ▸ h) Bool.false_ne_true,
    fun i hd => absurd (hs.delivered_ready i (hdel ▸ hd)).2 (by omega),
    fun h => absurd (hcp ▸ h) Bool.false_ne_true,
    fun g' hg' b => hs.ot_unused_ge g' (.inl (by
      rw [hgd] at hg'; rcases hg' with hgt | ⟨heq, _⟩ <;> omega)) b,
    fun h => absurd (hcp ▸ h) Bool.false_ne_true, hout⟩

private theorem gmwRealInv_stepLocalGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {s : PassiveState n C_circ.size}
    (hs : GMWRealInv C_circ s) (hcan : s.1.ctrl.canStepGate = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) :
    GMWRealInv C_circ (stepLocalGate C_circ s.1 hlt, s.2) := by
  have his : s.1.ctrl.inputsShared = true := by grind
  obtain ⟨x, hx⟩ := hs.wireInv his
  have hw' := wireInv_stepLocalGate C_circ hx hlt
  dsimp only [stepLocalGate] at hw' ⊢
  cases hln : C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩ with
  | mk op ws =>
    cases op with
    | const _ | not =>
      exact gmwRealInv_advance_gate hs his hlt rfl rfl rfl rfl rfl
        ⟨x, by simpa [hln] using hw'⟩ fun g' hg' => hs.gateOTOut_ge g' (Nat.le_of_succ_le hg')
    | and | or => exact hs

/-- Before all circuit gates finish (`gateDone < C_circ.size`), no party output is delivered. -/
theorem gmwRealInv_delivered_false_of_lt {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hlt : s.1.ctrl.gateDone < C_circ.size) (i : Fin 2) :
    s.1.ctrl.delivered i = false := by
  by_contra hc
  exact absurd (hs.delivered_ready i (by simpa using hc)).2 (by omega)

private theorem gmwRealInv_stepPrepMulGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {s : PassiveState n C_circ.size}
    (hs : GMWRealInv C_circ s) (hcan : s.1.ctrl.canStepGate = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁))
    (r sc : Bool) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    GMWRealInv C_circ (stepPrepMulGate s.1 g₀ w₀ w₁ r sc,
      prepMulOT s.2 g₀ (s.1.wireShare0 w₀) (s.1.wireShare0 w₁)
        (s.1.wireShare1 w₀) (s.1.wireShare1 w₁) r sc) := by
  intro g₀
  have his : s.1.ctrl.inputsShared = true := by grind
  have hcp : s.1.ctrl.curPrep = false := by grind
  have hu := hs.ot_unused_ge g₀ (.inr ⟨rfl, hcp⟩)
  refine ⟨hs.mask_imp_input, hs.gateDone_le,
    fun _ => let ⟨x, hx⟩ := hs.wireInv his; ⟨x, wireInv_of_fields hx rfl rfl rfl rfl rfl⟩,
    fun _ => his, fun _ => his, hs.delivered_ready,
    fun _ => ⟨hlt, op, w₀, w₁, hbw⟩, fun g' hg' b => ?_, fun _ hlt' op' w₀' w₁' hbw' => ?_,
    hs.gateOTOut_ge⟩
  · have hgt : s.1.ctrl.gateDone < g'.val := hg'.elim id fun ⟨_, h⟩ => by cases h
    have hneF : slot g' b ≠ slot g₀ false := by grind [Fin.ext_iff]
    have hneT : slot g' b ≠ slot g₀ true := by grind [Fin.ext_iff]
    dsimp only [prepMulOT]
    update_simp [hneT, hneF]
    exact hs.ot_unused_ge g' (.inl hgt) b
  · have hbw'' := hbw'.symm.trans hbw
    simp only [Option.some.injEq, Prod.mk.injEq] at hbw''
    rcases hbw'' with ⟨rfl, rfl, rfl⟩
    dsimp only [stepPrepMulGate, prepMulOT]
    rw [show (⟨s.1.ctrl.gateDone, hlt'⟩ : Fin C_circ.size) = g₀ from rfl]
    have hft := slot_false_ne_true g₀ g₀
    have htf := hft.symm
    update_simp [hft, htf]
    simp [(hu false).1, (hu true).1, (hu false).2, (hu true).2, gmw_simps]

private theorem gmwRealInv_set_aborted {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {s : PassiveState n C_circ.size}
    (hs : GMWRealInv C_circ s) :
    GMWRealInv C_circ ({ s.1 with ctrl := { s.1.ctrl with aborted := true } }, s.2) :=
  ⟨hs.mask_imp_input, hs.gateDone_le,
    fun his => (hs.wireInv his).elim fun x hx => ⟨x, wireInv_of_fields hx rfl rfl rfl rfl rfl⟩,
    hs.pos_gateDone_inputsShared, hs.curPrep_inputsShared, hs.delivered_ready, hs.curPrep_mul,
    hs.ot_unused_ge, hs.ot_curPrep, hs.gateOTOut_ge⟩

/-- Closed form of `OTState.receiverOutput` when both sender messages and receiver choice exist. -/
theorem receiverOutput_of_some {st : OTState Bool} {m : OTMessages Bool} {b : Bool}
    (hm : st.senderMsgs = some m) (hb : st.receiverChoice = some b) :
    st.receiverOutput =
      if st.aborted then some .aborted
      else if st.delivered then some (.delivered (m.select b)) else none := by
  simp [OTState.receiverOutput, hm, hb]

private theorem gmwRealInv_stepFinishMulGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {s : PassiveState n C_circ.size}
    (hs : GMWRealInv C_circ s) (hcan : s.1.ctrl.canFinishMul = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    GMWRealInv C_circ (stepFinishMulGate s.1 g₀ op w₀ w₁
      (s.2 (slot g₀ false)).receiverOutput (s.2 (slot g₀ true)).receiverOutput, s.2) := by
  intro g₀
  have his : s.1.ctrl.inputsShared = true := by grind
  obtain ⟨hsf, hcf, hst, hct⟩ := hs.ot_curPrep (by grind) hlt hbw
  rw [receiverOutput_of_some hsf hcf, receiverOutput_of_some hst hct]
  have hdel : GMWRealInv C_circ (stepFinishMulGate s.1 g₀ op w₀ w₁
      (some (.delivered (xor ((s.1.gateMasks g₀).getD ⟨false, false⟩).fstBit
        (s.1.wireShare0 w₀ && s.1.wireShare1 w₁))))
      (some (.delivered (xor ((s.1.gateMasks g₀).getD ⟨false, false⟩).sndBit
        (s.1.wireShare1 w₀ && s.1.wireShare0 w₁)))), s.2) := by
    obtain ⟨x, hx⟩ := hs.wireInv his
    exact gmwRealInv_advance_gate hs his hlt rfl rfl rfl rfl rfl
      ⟨x, wireInv_stepFinishMulGate C_circ hx hlt hbw⟩ fun g' hg' => by
        dsimp only [stepFinishMulGate] at hg' ⊢
        rw [Function.update_of_ne fun heq => Nat.lt_irrefl _ (heq ▸ hg')]
        exact hs.gateOTOut_ge g' (Nat.le_of_succ_le hg')
  have hsel (c x y : Bool) : (if c = true then xor x y else x) = xor x (y && c) := by
    cases c <;> simp
  cases (s.2 (slot g₀ false)).aborted <;> cases (s.2 (slot g₀ true)).aborted <;>
    cases (s.2 (slot g₀ false)).delivered <;> cases (s.2 (slot g₀ true)).delivered <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first
      | exact hs
      | exact gmwRealInv_set_aborted hs
      | simpa only [OTMessages.select, hsel,
          Bool.and_comm (s.1.wireShare0 w₁) (s.1.wireShare1 w₀)] using hdel

/-- Missing `inMask i` implies `inputsShared ≠ true`. -/
theorem inputsShared_ne_true_of_inMask_none {n : ℕ} {c : GMWControl n} {i : Fin 2}
    (h : c.inMask i = none) : c.inputsShared ≠ true := by
  fin_cases i <;> simp_all [GMWControl.inputsShared]

private theorem gmwRealInv_shareInput_some {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {s : PassiveState n C_circ.size}
    (hs : GMWRealInv C_circ s) (i : Fin 2)
    (hc : ((s.1.inputs i).isSome && (s.1.ctrl.inMask i).isNone && !s.1.ctrl.aborted) = true)
    (m : BitString n) :
    GMWRealInv C_circ
      ({ s.1 with ctrl := { s.1.ctrl with inMask := Function.update s.1.ctrl.inMask i (some m) } },
        s.2) := by
  simp only [Bool.and_eq_true] at hc
  have hnot := inputsShared_ne_true_of_inMask_none (Option.isNone_iff_eq_none.mp hc.1.2)
  have hg0 : s.1.ctrl.gateDone = 0 := by
    by_contra hnz; exact hnot (hs.pos_gateDone_inputsShared (Nat.pos_of_ne_zero hnz))
  have hcp0 : s.1.ctrl.curPrep = false := by
    by_contra hcp; exact hnot (hs.curPrep_inputsShared (by simpa using hcp))
  have hmem (j : Fin 2) (hm : (Function.update s.1.ctrl.inMask i (some m) j).isSome = true) :
      (s.1.inputs j).isSome = true := by
    by_cases hji : j = i
    · exact hji ▸ hc.1.1
    · exact hs.mask_imp_input j (by simpa [Function.update_of_ne hji] using hm)
  refine ⟨hmem, hs.gateDone_le, fun his => ?_, fun h => by dsimp only at h; omega,
    fun h => absurd h (by simp [hcp0]), fun j hd => ?_,
    fun h => absurd h (by simp [hcp0]), hs.ot_unused_ge, fun h => absurd h (by simp [hcp0]),
    hs.gateOTOut_ge⟩
  · simp only [GMWControl.inputsShared, Bool.and_eq_true] at his
    let x : Fin 2 → BitString n := fun p =>
      if p = 0 then (s.1.inputs 0).get (hmem 0 his.1) else (s.1.inputs 1).get (hmem 1 his.2)
    refine ⟨x, ⟨by simp [x], by simp [x], his.1, his.2, hs.gateDone_le,
      fun g hg => absurd (hg0 ▸ hg) (Nat.not_lt_zero _)⟩⟩
  · exact absurd (hs.delivered_ready j hd).1 hnot

private theorem gmwRealInv_update_ot {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {s : PassiveState n C_circ.size}
    (hs : GMWRealInv C_circ s) (j : Fin (2 * C_circ.size)) {st' : OTState Bool}
    (hsm : st'.senderMsgs = (s.2 j).senderMsgs)
    (hrc : st'.receiverChoice = (s.2 j).receiverChoice) :
    GMWRealInv C_circ (s.1, Function.update s.2 j st') := by
  have hsm_u (k) : (Function.update s.2 j st' k).senderMsgs = (s.2 k).senderMsgs := by
    by_cases hk : k = j <;> simp [Function.update, hk, hsm]
  have hrc_u (k) : (Function.update s.2 j st' k).receiverChoice = (s.2 k).receiverChoice := by
    by_cases hk : k = j <;> simp [Function.update, hk, hrc]
  exact ⟨hs.mask_imp_input, hs.gateDone_le, hs.wireInv, hs.pos_gateDone_inputsShared,
    hs.curPrep_inputsShared, hs.delivered_ready, hs.curPrep_mul,
    fun g' hg' b => by simpa only [hsm_u, hrc_u] using hs.ot_unused_ge g' hg' b,
    fun hcp hlt op w₀ w₁ hbw => by simpa only [hsm_u, hrc_u] using hs.ot_curPrep hcp hlt hbw,
    hs.gateOTOut_ge⟩

/-- Missing party input `inputs i = none` prevents `inputsShared = true`. -/
theorem gmwRealInv_inputsShared_false_of_input_none {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) {i : Fin 2} (hni : s.1.inputs i = none) :
    s.1.ctrl.inputsShared ≠ true := fun his => by
  have hm := hs.mask_imp_input i (by fin_cases i <;> grind)
  simp [hni] at hm

/-- When `inputsShared ≠ true`, no output has been delivered. -/
theorem gmwRealInv_delivered_false {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hnot : s.1.ctrl.inputsShared ≠ true) (j : Fin 2) :
    s.1.ctrl.delivered j = false := by
  by_contra hd
  exact hnot (hs.delivered_ready j (by simpa using hd)).1

private theorem gmwRealInv_party {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {s : PassiveState n C_circ.size}
    (hs : GMWRealInv C_circ s) (i : Fin 2) (inp : SFEInput (BitString n)) :
    GMWRealInv C_circ ((gmwPartyStep C_circ i inp s.1).2, s.2) := by
  cases inp with
  | query => exact hs
  | input val =>
    dsimp only [gmwPartyStep]
    split_ifs with hn
    · have hnot := gmwRealInv_inputsShared_false_of_input_none hs (Option.isNone_iff_eq_none.mp hn)
      refine ⟨fun j hm => ?_, hs.gateDone_le, fun his => absurd his hnot,
        hs.pos_gateDone_inputsShared, hs.curPrep_inputsShared, hs.delivered_ready, hs.curPrep_mul,
        hs.ot_unused_ge, fun hcp _ => absurd (hs.curPrep_inputsShared hcp) hnot, hs.gateOTOut_ge⟩
      by_cases hji : j = i
      · simp [hji]
      · simpa [Function.update_of_ne hji] using hs.mask_imp_input j hm
    · exact hs

private theorem passive_keep_outer_pure {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {κ : ℕ} {C : Finset (Fin 2)}
    {gq : GMWNetQ} {s : PassiveState n C_circ.size} (r : GMWNetR n k C_circ.size)
    {s1' : GMWState n C_circ.size}
    {y : passiveSpec n k C_circ.size (.inr (.inr (.outer gq))) × PassiveState n C_circ.size}
    (hstep : ((gmwHybrid C_circ κ C).handle (.inr gq)).run s.1 = pure (r, s1'))
    (hs' : GMWRealInv C_circ (s1', s.2))
    (hy : y ∈ (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
      (.inr (.inr (.outer gq)))).run s) :
        PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)).support) :
    GMWRealInv C_circ y.2 := by
  have hy' := (gmwPassive_closeEval_outer_pure C_circ κ C gq s r s1' hstep) ▸ hy
  supp_cases hy'
  exact hs'

private theorem passive_keep_outer {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (gq : GMWNetQ) (s : PassiveState n C_circ.size) (hs : GMWRealInv C_circ s)
    (y : passiveSpec n k C_circ.size (.inr (.inr (.outer gq))) × PassiveState n C_circ.size)
    (hy : y ∈ (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
      (.inr (.inr (.outer gq)))).run s) :
        PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)).support) :
    GMWRealInv C_circ y.2 := by
  have hnoop : ((gmwHybrid C_circ κ C).handle (.inr gq)).run s.1 = pure (.ack, s.1) →
      GMWRealInv C_circ y.2 := fun h => passive_keep_outer_pure (C := C) .ack h hs hy
  cases gq with
  | shareInput i =>
    by_cases hc :
        ((s.1.inputs i).isSome && (s.1.ctrl.inMask i).isNone && !s.1.ctrl.aborted) = true
    · have hy' := (gmwPassive_closeEval_outer_shareInput C_circ κ C i s hc) ▸ hy
      supp_cases hy' with ⟨m, rfl⟩
      exact gmwRealInv_shareInput_some hs i hc m
    · exact hnoop (by simp [gmwHybrid, StateT.run, hc])
  | evalLocalGate =>
    by_cases hcan : s.1.ctrl.canStepGate = true <;> by_cases hlt : s.1.ctrl.gateDone < C_circ.size
    · exact passive_keep_outer_pure (C := C) .ack (by simp [gmwHybrid, StateT.run, hcan, hlt])
        (gmwRealInv_stepLocalGate C_circ hs hcan hlt) hy
    all_goals exact hnoop (by simp [gmwHybrid, StateT.run, *])
  | prepMulGate =>
    by_cases hcan : s.1.ctrl.canStepGate = true <;> by_cases hlt : s.1.ctrl.gateDone < C_circ.size
    · rcases hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) with
          _ | ⟨op, w₀, w₁⟩
      · exact hnoop (by simp [gmwHybrid, handlePrepMulGate, StateT.run, hcan, hlt, hbw])
      · have hy' := (gmwPassive_closeEval_outer_prepMul C_circ κ C s hcan hlt hbw) ▸ hy
        supp_cases hy' with ⟨r, sc, rfl⟩
        exact gmwRealInv_stepPrepMulGate C_circ hs hcan hlt hbw r sc
    all_goals exact hnoop (by simp [gmwHybrid, handlePrepMulGate, StateT.run, *])
  | finishMulGate =>
    by_cases hcan : s.1.ctrl.canFinishMul = true <;>
      by_cases hlt : s.1.ctrl.gateDone < C_circ.size
    · rcases hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) with
          _ | ⟨op, w₀, w₁⟩
      · exact hnoop (by simp [gmwHybrid, handleFinishMulGate, StateT.run, hcan, hlt, hbw])
      · have hy' := (gmwPassive_closeEval_outer_finishMul C_circ κ C s hcan hlt hbw) ▸ hy
        supp_cases hy'
        exact gmwRealInv_stepFinishMulGate C_circ hs hcan hlt hbw
    all_goals exact hnoop (by simp [gmwHybrid, handleFinishMulGate, StateT.run, *])
  | deliverOutput i =>
    by_cases hc : s.1.ctrl.canDeliver C_circ.size = true
    · refine passive_keep_outer_pure (C := C) .ack
        (s1' := { s.1 with
          ctrl := { s.1.ctrl with delivered := Function.update s.1.ctrl.delivered i true } })
        (by simp [gmwHybrid, StateT.run, hc]) ?_ hy
      refine ⟨hs.mask_imp_input, hs.gateDone_le,
        fun his => (hs.wireInv his).elim fun x hx => ⟨x, wireInv_of_fields hx rfl rfl rfl rfl rfl⟩,
        hs.pos_gateDone_inputsShared, hs.curPrep_inputsShared, fun k hk => ?_, hs.curPrep_mul,
        hs.ot_unused_ge, hs.ot_curPrep, hs.gateOTOut_ge⟩
      by_cases hki : k = i
      · exact ⟨by grind, by grind⟩
      · exact hs.delivered_ready k (by simpa [Function.update_of_ne hki] using hk)
    · exact hnoop (by simp [gmwHybrid, StateT.run, hc])
  | abort => exact passive_keep_outer_pure (C := C) .ack rfl (gmwRealInv_set_aborted hs) hy
  | readView i =>
    by_cases hi : i ∈ C
    · exact passive_keep_outer_pure (C := C) (.view (some (s.1.extractView C_circ i)))
        (by simp [gmwHybrid, StateT.run, hi]) hs hy
    · exact passive_keep_outer_pure (C := C) (.view none)
        (by simp [gmwHybrid, StateT.run, hi]) hs hy

/-- Every activation of `corruptRouter C (gmwPassiveProtocol C_circ κ C)` preserves `GMWRealInv`.
-/
theorem passive_keep {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SFEInput (BitString n)) ⊕ GMWPassiveNetQ n C_circ.size)
    (s : PassiveState n C_circ.size) (hs : GMWRealInv C_circ s)
    (y : protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size) q ×
      PassiveState n C_circ.size)
    (hy : y ∈ (Machine.closeEval
      (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle q).run s) :
        PMF (protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
          (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size) q ×
            PassiveState n C_circ.size)).support) :
    GMWRealInv C_circ y.2 := by
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | ⟨gq | ⟨j, sq⟩⟩⟩
  · have hy := (gmwPassive_closeEval_inl C_circ κ C i inp s) ▸ hy
    split_ifs at hy <;> supp_cases hy
    exacts [hs, gmwRealInv_party hs i inp]
  · have hy := (gmwPassive_closeEval_inr_inl C_circ κ C i inp s) ▸ hy
    split_ifs at hy <;> supp_cases hy
    exacts [gmwRealInv_party hs i inp, hs]
  · exact passive_keep_outer C_circ κ C gq s hs y hy
  · have hy := (gmwPassive_closeEval_inr_inr_sub C_circ κ C j sq s) ▸ hy
    rcases sq with ⟨i, x⟩ | bq <;> supp_cases hy
    · exact hs
    · obtain ⟨hsm, hrc, _⟩ := stepOTState_fields bq (s.2 j)
      exact gmwRealInv_update_ot hs j hsm hrc

end Cslib.Crypto.Protocols.UC.GMW2PC
