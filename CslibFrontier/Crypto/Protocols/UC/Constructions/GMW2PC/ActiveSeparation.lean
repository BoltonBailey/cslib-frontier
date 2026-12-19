/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.CircuitEval
public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.Protocol
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Active-OT-Corruption Integrity Break for `gmwFotProtocol`

This module proves that composing `gmwHybrid andCircuit` with `fot Bool` under `UC.composeMulti`
(`gmwFotProtocol andCircuit`) fails to UC-realize
`fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)` at `C = {0}`, with exact distinguishing
advantage `1` against every simulator.

## Scope and model limitations

* **Adversarial surface:** inside `gmwFotProtocol`, only the `fot Bool` subroutine ports are
  actively adversarial (via `sessionRouter C`); the monolithic `gmwHybrid` machine keeps input
  sharing, local gates, and output reconstruction honest. Because a weaker adversary that deviates
  only on its `fot` inputs already achieves advantage `1`, the negative theorem
  `not_realizes_gmwFot_andCircuit` needs less adversarial power than an attack requiring full
  party deviation.
* **Degeneracy at `1 ∈ C`:** because `handleFinishMulGate` calls `queryOT _ 1 .query` on party
  `1`'s OT port and `sessionRouter {1}` returns `none` for corrupted party `1`, no `.and`/`.or`
  gate can ever complete when `1 ∈ C`.
* **View misreporting at `C = {0}`:** `handlePrepMulGate` records honest tables in `gateOTSent`
  even though `sessionRouter {0}` drops party `0`'s `queryOT _ 0 .send` calls.
* **Status of results:** all headline separation theorems in this module are **original**
  formalizations in this repository's pull-based UC model (no active-security impossibility
  theorem endpoint in [Goldreich2004] or [Canetti2020] is claimed).

## Concrete attack witness (`andCircuit`, `C = {0}`)

For the single-gate conjunction circuit `andCircuit` delivering `x 0 0 && x 1 0` to both parties:

1. Honest party `1` submits `x₁ = false`.
2. Corrupted party `0` (`C = {0}`) submits `x₀ = false`, runs input sharing and `prepMulGate`,
   reads its own share `c₀ = mulShare0 .and a₀ b₀ r sc` and `a₁ = m₀ 0` from its passive view, and
   uses `sessionRouter {0}` to send deviated OT tables `⟨!c₀, !(xor c₀ a₁)⟩` into
   `slot andGate0 false` and `⟨false, false⟩` into `slot andGate0 true`.
3. Regardless of party `1`'s wire share `b₁`, party `1` computes `c₁ = !c₀` and outputs
   `c₀ ⊕ c₁ = true` with probability `1`.
4. In `fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)`, write-once input locking
   (`SFEState.monotone_of_mem_support_runFrom`) locks party `1`'s input at `false`, so no
   simulator can ever make honest party `1` output `true` (probability `0`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMW2PC.andCircuit`: one-gate two-party Boolean conjunction circuit.
* `Cslib.Crypto.Protocols.UC.GMW2PC.ActiveNetQ`, `Cslib.Crypto.Protocols.UC.GMW2PC.ActiveNetR`:
  network ports of `gmwFotProtocol andCircuit` behind `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.maliciousAndEnv`: `@[expose]` distinguishing environment for
  `C = {0}` making `13` queries (`maliciousAndEnv_polyBounded` proves budget `Polynomial.C 13`).

## Main results

* `Cslib.Crypto.Protocols.UC.GMW2PC.advantage_gmwFot_andCircuit_eq_one`: distinguishing advantage
  equals `1` against every simulator `S`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.not_realizes_gmwFot_andCircuit`: `gmwFotProtocol andCircuit`
  does not UC-realize `fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)`.
-/

namespace Cslib.Crypto.Protocols.UC.GMW2PC

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.Protocols.MPC (circuitFunctionality)
open scoped NNReal

public section

/-! ### Single-gate two-party AND circuit -/

/-- One-gate two-party Boolean conjunction circuit: both parties supply one bit and both receive
their conjunction `x 0 0 && x 1 0`. -/
@[expose] def andCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate
    ⟨.and, fun j => if j = 0 then .input (finProdFinEquiv (0, 0))
      else .input (finProdFinEquiv (1, 0))⟩
  outputs := fun _ => .gate 0

/-- The single gate index `0 : Fin andCircuit.size` of `andCircuit`. -/
@[expose] def andGate0 : Fin andCircuit.size := ⟨0, Nat.zero_lt_one⟩

private theorem circuitFunctionality_andCircuit (x : Fin 2 → BitString 1) (i : Fin 2) :
    circuitFunctionality 2 1 1 andCircuit x i 0 = (x 0 0 && x 1 0) := by
  fin_cases i <;> rfl

/-! ### Active-OT-corruption distinguishing environment (`C = {0}`) -/

/-- Network query port of `gmwFotProtocol andCircuit` behind `dummyAdversary`. -/
abbrev ActiveNetQ : Type :=
  RoutedNetQ 2 (SFEInput (BitString 1))
    (MultiNetQ (2 * andCircuit.size) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor))

/-- Network reply port of `gmwFotProtocol andCircuit` behind `dummyAdversary`. -/
abbrev ActiveNetR : Type :=
  RoutedNetR (SFEOutput (BitString 1))
    (GMWNetR 1 1 andCircuit.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)

/-- Extract party `0`'s share `c₀` (computed honestly from `inputShare0`) and party `1`'s share
`a₁ = m₀ 0` of wire `0` from party `0`'s view reply, to craft `⟨!c₀, !(xor c₀ a₁)⟩`. -/
@[expose] def extractAttackPair (r : ActiveNetR) : Bool × Bool :=
  match r with
  | .inr (.inl (.view (some (.party0 v)))) =>
    let a₀ := inputShare0 v.input v.ownMask v.peerInShare (finProdFinEquiv (0, 0))
    let b₀ := inputShare0 v.input v.ownMask v.peerInShare (finProdFinEquiv (1, 0))
    let a₁ := (v.ownMask.map (· 0)).getD false
    let masks := (v.gateMasks andGate0).getD ⟨false, false⟩
    (mulShare0 .and a₀ b₀ masks.fstBit masks.sndBit, a₁)
  | _ => (false, false)

/-- Distinguishing environment for `gmwFotProtocol andCircuit` at `C = {0}`: honest party `1`
submits `false`, corrupted party `0` injects deviated OT tables into `slot andGate0 false` and
`slot andGate0 true`, and the environment accepts iff honest party `1` outputs `true`. -/
@[expose] def maliciousAndEnv :
    Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) ActiveNetQ ActiveNetR :=
  fun _ _ => do
    let _ ← queryParty 1 (.input fun _ => false)
    let _ ← (do
      let _ ← queryAdv (.inl (0, .input fun _ => false))
      let _ ← queryAdv (.inr (.outer (.shareInput 0)))
      let _ ← queryAdv (.inr (.outer (.shareInput 1)))
      let _ ← queryAdv (.inr (.outer .prepMulGate))
      let vr ← queryAdv (.inr (.outer (.readView 0)))
      let (c₀, a₁) := extractAttackPair vr
      let _ ← queryAdv (.inr (.sub (slot andGate0 false)
        (.inl (0, .send ⟨!c₀, !(xor c₀ a₁)⟩))))
      let _ ← queryAdv (.inr (.sub (slot andGate0 true)
        (.inl (0, .send ⟨false, false⟩))))
      let _ ← queryAdv (.inr (.sub (slot andGate0 false) (.inr .deliver)))
      let _ ← queryAdv (.inr (.sub (slot andGate0 true) (.inr .deliver)))
      let _ ← queryAdv (.inr (.outer .finishMulGate))
      let _ ← queryAdv (.inr (.outer (.deliverOutput 1)))
      return () : ProbOracleComp
        (execSpec 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) ActiveNetQ ActiveNetR)
        Unit)
    let out1 ← queryParty 1 .query
    return decide (out1 = some (.output fun _ => true))

/-- `maliciousAndEnv` makes at most `13` oracle calls (`Polynomial.C 13`). -/
theorem maliciousAndEnv_polyBounded :
    maliciousAndEnv.PolyBounded (Polynomial.C 13) := by
  intro κ _
  rw [Polynomial.eval_C]
  dsimp only [maliciousAndEnv]
  refine OracleComp.IsCostBounded.liftBind _ _ 12 fun _ =>
    OracleComp.IsCostBounded.bind (n := 11) (m := 1) ?_ fun _ =>
      OracleComp.IsCostBounded.liftBind _ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0
  repeat first
    | exact OracleComp.IsCostBounded.pure _ 0
    | refine OracleComp.IsCostBounded.liftBind _ _ _ fun _ => ?_

/-! ### Ideal-world probability `0` for every simulator `S` -/

private theorem fsfe_andCircuit_never_true {sfe : SFEState 2 (BitString 1)}
    (h1 : sfe.inputs 1 = some (fun _ => false)) :
    sfe.partyOutput (circuitFunctionality 2 1 1 andCircuit) 1 ≠ some (.output fun _ => true) := by
  intro heq
  dsimp only [SFEState.partyOutput, SFEState.eval?] at heq
  split_ifs at heq with hd hall hab
  · simp only [Option.map_some, Option.some.injEq, SFEOutput.output.injEq] at heq
    have h0 := congrFun heq 0
    rw [circuitFunctionality_andCircuit] at h0
    have hv : (sfe.inputs 1).get (hall 1) = fun _ => false :=
      Option.some.inj (by rw [Option.some_get, h1])
    simp [hv] at h0
  · simp at heq
  · cases heq

/-- In the ideal execution of `fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)` with `C = {0}`,
no simulator `S` can make `maliciousAndEnv` accept. -/
private theorem eval_exec_fsfe_maliciousAndEnv
    (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) ActiveNetQ ActiveNetR)
    (κ : ℕ) (z : List Bool) :
    (exec (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol S {0}
      maliciousAndEnv κ z).eval = PMF.pure false := by
  let F := fsfe (circuitFunctionality 2 1 1 andCircuit)
  let M := execMachine F.toProtocol S κ {0}
  have hnot1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  change Machine.closeEval (M.link (maliciousAndEnv κ z)) = PMF.pure false
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map,
    ← PMF.bind_pure_comp]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun ⟨sS₀, sF₀⟩ hs₀ => ?_).trans
    (PMF.bind_const _ _)
  have hsfe0 : sF₀ = {} := by
    supp_cases hs₀ [M, F, execMachine, Machine.comp, corruptRouter, IdealFunctionality.toProtocol,
      fsfe]
    rfl
  dsimp only [maliciousAndEnv]
  refine (congrArg (PMF.bind · (PMF.pure ∘ Prod.fst))
    (closeEval_execMachine_ideal_queryParty F S κ hnot1 (.input fun _ => false) _ sS₀ sF₀)).trans ?_
  have h1 : ((F.onInput 1 (.input fun _ => false)).run sF₀).eval =
      PMF.pure (none, { inputs := Function.update (fun _ => none) 1 (some fun _ => false) }) := by
    simp [F, fsfe, SFEState.input, StateT.run, hsfe0]
  rw [h1, PMF.pure_bind]
  refine (congrArg (PMF.bind · (PMF.pure ∘ Prod.fst))
    (Machine.closeEval_runFrom_bind M _ _ _)).trans ?_
  rw [PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, sS₁, sF₁⟩ hy => ?_).trans
    (PMF.bind_const _ _)
  have hlock : sF₁.inputs 1 = some (fun _ => false) :=
    (SFEState.monotone_of_mem_support_execMachine _ S κ {0} _ hy).inputs_lock 1 _
      (by simp only [Function.update_self])
  refine (congrArg (PMF.bind · (PMF.pure ∘ Prod.fst))
    (closeEval_execMachine_ideal_queryParty F S κ hnot1 .query _ sS₁ sF₁)).trans ?_
  have h2 : ((F.onInput 1 .query).run sF₁).eval =
      PMF.pure (sF₁.partyOutput (circuitFunctionality 2 1 1 andCircuit) 1, sF₁) := rfl
  refine (congrArg (PMF.bind · (PMF.pure ∘ Prod.fst)) (congrArg (PMF.bind · _) h2)).trans ?_
  uc_norm [fsfe_andCircuit_never_true hlock]

/-! ### Real-world probability `1` under `gmwFotProtocol andCircuit` at `C = {0}` -/

private theorem active_attack_algebra (a₀ m₀ b₀ b₁ r sc : Bool) :
    let c₀ := mulShare0 .and a₀ b₀ r sc
    let t₀ := (OTMessages.mk (!c₀) (!(xor c₀ m₀))).select b₁
    xor c₀ (mulShare1 .and m₀ b₁ t₀ false) = true := by
  cases a₀ <;> cases m₀ <;> cases b₀ <;> cases b₁ <;> cases r <;> cases sc <;> rfl

private noncomputable abbrev activeAndMachine (κ : ℕ) :=
  corruptRouter {0} (gmwFotProtocol andCircuit κ {0})

private noncomputable abbrev activeOTRouter (κ : ℕ) :=
  sessionRouter {0} fun (_ : Fin (2 * andCircuit.size)) => (fot Bool).toProtocol κ {0}

private abbrev activeAndOTState (κ : ℕ) := (activeOTRouter κ).State

private abbrev activeSpec :=
  execSpec 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) ActiveNetQ ActiveNetR

private def andStateIn (m₀ m₁ : BitString 1) : GMWState 1 andCircuit.size where
  ctrl := { inMask := Function.update (Function.update (fun _ => none) 0 (some m₀)) 1 (some m₁) }
  inputs := Function.update (Function.update (fun _ => none) 1 (some fun _ => false))
    0 (some fun _ => false)

private def andStatePrep (m₀ m₁ : BitString 1) (r sc : Bool) : GMWState 1 andCircuit.size :=
  stepPrepMulGate (andStateIn m₀ m₁) andGate0
    (.input (finProdFinEquiv (0, 0))) (.input (finProdFinEquiv (1, 0))) r sc

private def andOTPrep (κ : ℕ) (m₀ m₁ : BitString 1) : activeAndOTState κ :=
  Function.update
    (Function.update (fun (_ : Fin (2 * andCircuit.size)) => ({} : OTState Bool))
      (slot andGate0 false) { receiverChoice := some (m₁ 0) })
    (slot andGate0 true) { receiverChoice := some (m₀ 0) }

private theorem closeEval_active_session_pure (κ : ℕ) (sOT : activeAndOTState κ) {β : Type}
    (a : β) :
    Machine.closeEval ((activeOTRouter κ).runFrom (liftMultiParty (pure a)) sOT) =
      PMF.pure (a, sOT) := by
  rw [liftMultiParty_pure]
  uc_norm

private theorem closeEval_active_inr_inr_comp (κ : ℕ)
    (mq : MultiNetQ (2 * andCircuit.size) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor))
    (sG : GMWState 1 andCircuit.size) (sOT : activeAndOTState κ) :
    Machine.closeEval (((activeAndMachine κ).handle (.inr (.inr mq))).run (sG, sOT)) =
      (Machine.closeEval ((activeOTRouter κ).runFrom
        (((multiHybridWrap (gmwHybrid andCircuit κ {0})).handle (.inr mq)).run sG) sOT)).map
        fun ((r, gmw), ot) => (.inr r, (gmw, ot)) := by
  refine (closeEval_corruptRouter_inr_inr {0} (gmwFotProtocol andCircuit κ {0}) _
      (sG, sOT)).trans <|
    (congrArg (PMF.map _) (Machine.closeEval_comp_handle
      (multiHybridWrap (gmwHybrid andCircuit κ {0})) (activeOTRouter κ)
      (.inr mq) sG sOT)).trans ?_
  uc_norm

private theorem closeEval_active_outer (κ : ℕ) (gq : GMWNetQ)
    (sG : GMWState 1 andCircuit.size) (sOT : activeAndOTState κ) :
    Machine.closeEval (((activeAndMachine κ).handle (.inr (.inr (.outer gq)))).run (sG, sOT)) =
      (Machine.closeEval ((activeOTRouter κ).runFrom
        (liftMultiParty (((gmwHybrid andCircuit κ {0}).handle (.inr gq)).run sG)) sOT)).map
        fun x => (Sum.inr (Sum.inl x.1.1), (x.1.2, x.2)) := by
  refine (closeEval_active_inr_inr_comp κ (.outer gq) sG sOT).trans <|
    (congrArg (PMF.map _) (congrArg (fun p => Machine.closeEval
      ((activeOTRouter κ).runFrom p sOT))
      (multiHybridWrap_handle_inr_outer (gmwHybrid andCircuit κ {0}) gq sG))).trans ?_
  uc_norm

private theorem closeEval_active_outer_pure (κ : ℕ) (gq : GMWNetQ)
    (sG sG' : GMWState 1 andCircuit.size) (sOT : activeAndOTState κ)
    (r : GMWNetR 1 1 andCircuit.size)
    (hstep : ((gmwHybrid andCircuit κ {0}).handle (.inr gq)).run sG = pure (r, sG')) :
    Machine.closeEval (((activeAndMachine κ).handle (.inr (.inr (.outer gq)))).run (sG, sOT)) =
      PMF.pure (.inr (.inl r), (sG', sOT)) :=
  (closeEval_active_outer κ gq sG sOT).trans <|
    (congrArg (PMF.map _) ((congrArg (fun p => Machine.closeEval
      ((activeOTRouter κ).runFrom (liftMultiParty p) sOT)) hstep).trans
      (closeEval_active_session_pure κ sOT (r, sG')))).trans (PMF.pure_map _ _)

private theorem closeEval_active_sub (κ : ℕ) (sP : GMWState 1 andCircuit.size)
    (ot : activeAndOTState κ) (j : Fin (2 * andCircuit.size))
    (sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor) :
    Machine.closeEval (((activeAndMachine κ).handle (.inr (.inr (.sub j sq)))).run (sP, ot)) =
      (Machine.closeEval (((corruptRouter {0} ((fot Bool).toProtocol κ {0})).handle (.inr sq)).run
        (ot j))).map fun (r, st') => (.inr (.inr r), (sP, Function.update ot j st')) := by
  refine (closeEval_active_inr_inr_comp κ (.sub j sq) sP ot).trans <|
    (congrArg (PMF.map _) (congrArg (fun p => Machine.closeEval
      ((activeOTRouter κ).runFrom p ot))
      (multiHybridWrap_handle_inr_sub (gmwHybrid andCircuit κ {0}) j sq sP))).trans ?_
  uc_norm
  refine (congrArg (PMF.bind · _) (congrArg Machine.closeEval
    (SSP.parFinDep_handle (fun _ => corruptRouter {0} ((fot Bool).toProtocol κ {0})) j
      (.inr sq) ot))).trans ?_
  uc_norm

private theorem closeEval_active_sample_bind (κ : ℕ) {α β γ : Type} [Fintype α] [Nonempty α]
    (sOT : activeAndOTState κ) (f : β × activeAndOTState κ → γ)
    (k : α → ProbOracleComp
      (multiPartySpec (2 * andCircuit.size) 2 (OTInput Bool) (OTOutput Bool)) β) :
    (Machine.closeEval ((activeOTRouter κ).runFrom
        (liftMultiParty (ProbOracleComp.sample ($ᵗ α) >>= k)) sOT)).map f =
      (PMF.uniformOfFintype α).bind fun a =>
        (Machine.closeEval ((activeOTRouter κ).runFrom (liftMultiParty (k a)) sOT)).map f := by
  rw [closeEval_runFrom_liftMultiParty_sample_bind, ProbComp.eval_uniform, PMF.map_bind]

private theorem closeEval_active_party (κ : ℕ) (i : Fin 2) (inp : SFEInput (BitString 1))
    (sG sG' : GMWState 1 andCircuit.size) (sOT : activeAndOTState κ)
    (r : Option (SFEOutput (BitString 1)))
    (hstep : ((gmwHybrid andCircuit κ {0}).handle (.inl (i, inp))).run sG = pure (r, sG')) :
    Machine.closeEval (((gmwFotProtocol andCircuit κ {0}).handle (.inl (i, inp))).run (sG, sOT)) =
      PMF.pure (r, (sG', sOT)) :=
  (Machine.closeEval_comp_handle (multiHybridWrap (gmwHybrid andCircuit κ {0}))
    (activeOTRouter κ) (.inl (i, inp)) sG sOT).trans <|
    (congrArg (PMF.map _) ((congrArg (fun p => Machine.closeEval
      ((activeOTRouter κ).runFrom (liftMultiParty p) sOT)) hstep).trans
      (closeEval_active_session_pure κ sOT (r, sG')))).trans (PMF.pure_map _ _)

private theorem andStateIn_wireShares (m₀ m₁ : BitString 1) :
    (andStateIn m₀ m₁).wireShare0 (.input (finProdFinEquiv (0, 0))) = m₀ 0 ∧
    (andStateIn m₀ m₁).wireShare0 (.input (finProdFinEquiv (1, 0))) = m₁ 0 ∧
    (andStateIn m₀ m₁).wireShare1 (.input (finProdFinEquiv (0, 0))) = m₀ 0 ∧
    (andStateIn m₀ m₁).wireShare1 (.input (finProdFinEquiv (1, 0))) = m₁ 0 := by
  simp [andStateIn, -Nat.reduceMul]

private theorem sessionRouter_active0_noop (κ : ℕ) (j : Fin (2 * andCircuit.size)) (i : Fin 2)
    (inp : OTInput Bool) (ot : activeAndOTState κ) (o : Option (OTOutput Bool)) {β : Type}
    (k : Option (OTOutput Bool) → ProbOracleComp
      (multiPartySpec (2 * andCircuit.size) 2 (OTInput Bool) (OTOutput Bool)) β)
    (h : Machine.closeEval (((corruptRouter {0} ((fot Bool).toProtocol κ {0})).handle
      (.inl (i, inp))).run (ot j)) = PMF.pure (o, ot j)) :
    Machine.closeEval ((activeOTRouter κ).runFrom (liftMultiParty (queryOT j i inp >>= k)) ot) =
      Machine.closeEval ((activeOTRouter κ).runFrom (liftMultiParty (k o)) ot) :=
  (closeEval_runFrom_sessionRouter_liftMultiParty_query_pure {0}
    (fun _ => (fot Bool).toProtocol κ {0}) ⟨j, i, inp⟩ ot o (ot j) k h).trans <|
    congrArg (fun st => Machine.closeEval ((activeOTRouter κ).runFrom _ st))
      (Function.update_eq_self j ot)

private theorem sessionRouter_active0_choose (κ : ℕ) (j : Fin (2 * andCircuit.size))
    (choice : Bool) (ot : activeAndOTState κ) (hnone : ot j = ({} : OTState Bool))
    {β : Type} (k : Option (OTOutput Bool) → ProbOracleComp
      (multiPartySpec (2 * andCircuit.size) 2 (OTInput Bool) (OTOutput Bool)) β) :
    Machine.closeEval ((activeOTRouter κ).runFrom
        (liftMultiParty (queryOT j 1 (.choose choice) >>= k)) ot) =
      Machine.closeEval ((activeOTRouter κ).runFrom (liftMultiParty (k none))
        (Function.update ot j ({ receiverChoice := some choice } : OTState Bool))) :=
  closeEval_runFrom_sessionRouter_liftMultiParty_query_pure {0}
    (fun _ => (fot Bool).toProtocol κ {0}) ⟨j, 1, .choose choice⟩ ot none
    ({ receiverChoice := some choice } : OTState Bool) k <| by
      rw [corruptRouter_handle_inl_of_notMem _ _
        (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))), hnone]
      simp [IdealFunctionality.toProtocol, fot, StateT.run]; rfl

private theorem closeEval_active_prepMulGate_and (κ : ℕ) (m₀ m₁ : BitString 1) :
    Machine.closeEval (((activeAndMachine κ).handle (.inr (.inr (.outer .prepMulGate)))).run
        (andStateIn m₀ m₁, (fun _ => {} : activeAndOTState κ))) =
      (PMF.uniformOfFintype Bool).bind fun r => (PMF.uniformOfFintype Bool).bind fun sc =>
        PMF.pure (.inr (.inl .ack), (andStatePrep m₀ m₁ r sc, andOTPrep κ m₀ m₁)) := by
  refine (closeEval_active_outer κ .prepMulGate (andStateIn m₀ m₁) _).trans ?_
  dsimp only [gmwHybrid, handlePrepMulGate, StateT.run]
  have hlt : (andStateIn m₀ m₁).ctrl.gateDone < andCircuit.size := Nat.zero_lt_one
  rw [ite_eq_left (show (andStateIn m₀ m₁).ctrl.canStepGate = true from rfl), dite_eq_left hlt,
    show (⟨(andStateIn m₀ m₁).ctrl.gateDone, hlt⟩ : Fin andCircuit.size) = andGate0 from rfl,
    show binaryWires (andCircuit.program.lines andGate0) =
      some (.and, .input (finProdFinEquiv (0, 0)), .input (finProdFinEquiv (1, 0))) from rfl]
  refine (closeEval_active_sample_bind κ _ _ _).trans (congrArg (PMF.bind _) (funext fun r => ?_))
  refine (closeEval_active_sample_bind κ _ _ _).trans (congrArg (PMF.bind _) (funext fun sc => ?_))
  have hne : slot andGate0 true ≠ slot andGate0 false := by simp
  have hsend (j : Fin (2 * andCircuit.size)) (msg : OTMessages Bool) (ot : activeAndOTState κ) :
      Machine.closeEval (((corruptRouter {0} ((fot Bool).toProtocol κ {0})).handle
        (.inl (0, .send msg))).run (ot j)) = PMF.pure (none, ot j) := by
    rw [corruptRouter_handle_inl_of_mem _ _ (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)))]
    exact Machine.closeEval_pure _
  refine (congrArg (PMF.map _) ?_).trans
    (PMF.pure_map _ ((GMWNetR.ack, andStatePrep m₀ m₁ r sc), andOTPrep κ m₀ m₁))
  let ot0 : activeAndOTState κ := fun _ => {}
  refine (sessionRouter_active0_noop κ (slot andGate0 false) 0 _ ot0 none _
      (hsend (slot andGate0 false) _ ot0)).trans <|
    (sessionRouter_active0_noop κ (slot andGate0 true) 0 _ ot0 none _
      (hsend (slot andGate0 true) _ ot0)).trans <|
    (sessionRouter_active0_choose κ (slot andGate0 false) _ ot0 rfl _).trans <|
    (sessionRouter_active0_choose κ (slot andGate0 true) _ _
      (Function.update_of_ne hne _ ot0) _).trans <|
    (closeEval_active_session_pure κ _ _).trans ?_
  have hw := andStateIn_wireShares m₀ m₁
  refine congrArg PMF.pure (Prod.ext rfl (funext fun j => ?_))
  fin_cases j
  · change ({ receiverChoice := some ((andStateIn m₀ m₁).wireShare1 _) } : OTState Bool) =
      ({ receiverChoice := some (m₁ 0) } : OTState Bool)
    rw [hw.2.2.2]
  · change ({ receiverChoice := some ((andStateIn m₀ m₁).wireShare1 _) } : OTState Bool) =
      ({ receiverChoice := some (m₀ 0) } : OTState Bool)
    rw [hw.2.2.1]

private theorem closeEval_active_sub_send (κ : ℕ) (sP : GMWState 1 andCircuit.size)
    (ot : activeAndOTState κ) (j : Fin (2 * andCircuit.size))
    (msg : OTMessages Bool) (hnone : (ot j).senderMsgs = none) :
    Machine.closeEval (((activeAndMachine κ).handle
        (.inr (.inr (.sub j (.inl (0, .send msg)))))).run (sP, ot)) =
      PMF.pure (.inr (.inr (.inl none)),
        (sP, Function.update ot j { ot j with senderMsgs := some msg })) := by
  refine (closeEval_active_sub κ sP ot j _).trans ?_
  rw [corruptRouter_handle_inr_inl_of_mem _ _ (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)))]
  uc_norm
  uc_norm [IdealFunctionality.toProtocol, fot, StateT.run, hnone, Option.isNone_none, ↓reduceIte]

private theorem closeEval_active_sub_deliver (κ : ℕ) (sP : GMWState 1 andCircuit.size)
    (ot : activeAndOTState κ) (j : Fin (2 * andCircuit.size))
    (hs : (ot j).senderMsgs.isSome = true) (hr : (ot j).receiverChoice.isSome = true)
    (hab : (ot j).aborted = false) :
    Machine.closeEval (((activeAndMachine κ).handle (.inr (.inr (.sub j (.inr .deliver))))).run
        (sP, ot)) =
      PMF.pure (.inr (.inr (.inr .ack)),
        (sP, Function.update ot j { ot j with delivered := true })) := by
  refine (closeEval_active_sub κ sP ot j _).trans ?_
  rw [corruptRouter_handle_inr_inr]
  uc_norm
  uc_norm [IdealFunctionality.toProtocol, fot, StateT.run, hs, hr, hab, Bool.not_false,
    Bool.and_self, ↓reduceIte]

private theorem closeEval_active_finishMulGate_and (κ : ℕ) (m₀ m₁ : BitString 1) (r sc : Bool)
    (otD : activeAndOTState κ) (t₀ : Bool)
    (ho0 : (otD (slot andGate0 false)).receiverOutput = some (.delivered t₀))
    (ho1 : (otD (slot andGate0 true)).receiverOutput = some (.delivered false)) :
    let sP := andStatePrep m₀ m₁ r sc
    let sDone := stepFinishMulGate sP andGate0 .and
      (.input (finProdFinEquiv (0, 0))) (.input (finProdFinEquiv (1, 0)))
      (some (.delivered t₀)) (some (.delivered false))
    Machine.closeEval (((activeAndMachine κ).handle (.inr (.inr (.outer .finishMulGate)))).run
        (sP, otD)) = PMF.pure (.inr (.inl .ack), (sDone, otD)) := by
  intro sP sDone
  refine (closeEval_active_outer κ .finishMulGate sP otD).trans ?_
  dsimp only [gmwHybrid, handleFinishMulGate, StateT.run]
  have hlt : sP.ctrl.gateDone < andCircuit.size := Nat.zero_lt_one
  rw [ite_eq_left (show sP.ctrl.canFinishMul = true from rfl), dite_eq_left hlt,
    show binaryWires (andCircuit.program.lines ⟨sP.ctrl.gateDone, hlt⟩) =
      some (.and, .input (finProdFinEquiv (0, 0)), .input (finProdFinEquiv (1, 0))) from rfl]
  dsimp only
  have hq (j : Fin (2 * andCircuit.size)) (o : Option (OTOutput Bool))
      (ho : (otD j).receiverOutput = o) :
      Machine.closeEval (((corruptRouter {0} ((fot Bool).toProtocol κ {0})).handle
        (.inl (1, .query))).run (otD j)) = PMF.pure (o, otD j) := by
    rw [corruptRouter_handle_inl_of_notMem _ _ (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))]
    simp [IdealFunctionality.toProtocol, fot, StateT.run, ho, ProbOracleComp.sample_pure]; rfl
  refine (congrArg (PMF.map _) ?_).trans (PMF.pure_map _ ((GMWNetR.ack, sDone), otD))
  exact (sessionRouter_active0_noop κ _ 1 .query otD _ _ (hq _ _ ho0)).trans <|
    (sessionRouter_active0_noop κ _ 1 .query otD _ _ (hq _ _ ho1)).trans
      (closeEval_active_session_pure κ otD _)

private theorem closeEval_active_partyQuery1_and (κ : ℕ) (m₀ m₁ : BitString 1) (r sc : Bool)
    (sDone : GMWState 1 andCircuit.size) (otD : activeAndOTState κ) (t₀ : Bool)
    (ht0 : t₀ = (OTMessages.mk (!(mulShare0 .and (m₀ 0) (m₁ 0) r sc))
      (!(xor (mulShare0 .and (m₀ 0) (m₁ 0) r sc) (m₀ 0)))).select (m₁ 0))
    (hsDone : sDone = stepFinishMulGate (andStatePrep m₀ m₁ r sc) andGate0 .and
      (.input (finProdFinEquiv (0, 0))) (.input (finProdFinEquiv (1, 0)))
      (some (.delivered t₀)) (some (.delivered false))) :
    Machine.closeEval (((activeAndMachine κ).handle (.inl (1, .query))).run
        ({ sDone with ctrl := { sDone.ctrl with
            delivered := Function.update sDone.ctrl.delivered 1 true } }, otD)) =
      PMF.pure (some (.output fun _ => true),
        ({ sDone with ctrl := { sDone.ctrl with
            delivered := Function.update sDone.ctrl.delivered 1 true } }, otD)) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))]
  refine closeEval_active_party κ 1 .query _ _ otD _ ?_
  dsimp only [gmwHybrid, StateT.run]
  rw [partyOutput_of_delivered andCircuit _ (by simp)]
  refine congrArg (fun x => pure (some (SFEOutput.output x), _)) (funext fun idx => ?_)
  have hw := andStateIn_wireShares m₀ m₁
  have hout : andCircuit.outputs (finProdFinEquiv (1, idx)) = Wire.gate andGate0 := rfl
  simp only [GMWState.reconstructOutput, hout, wireShare0_gate, wireShare1_gate, hsDone,
    stepFinishMulGate, andStatePrep, Function.update_self, Option.getD_some,
    wireShare0_stepPrepMulGate, wireShare1_stepPrepMulGate, ht0, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
  exact active_attack_algebra (m₀ 0) (m₀ 0) (m₁ 0) (m₁ 0) r sc

private theorem bind_active_step {κ : ℕ} {q : (Fin 2 × SFEInput (BitString 1)) ⊕ ActiveNetQ}
    {s : (activeAndMachine κ).State} {μ : PMF (activeSpec q × (activeAndMachine κ).State)}
    {β : Type} {cont : activeSpec q → ProbOracleComp activeSpec β}
    {f : β × (activeAndMachine κ).State → PMF Bool}
    (hstep : Machine.closeEval (((activeAndMachine κ).handle q).run s) = μ) :
    (Machine.closeEval ((activeAndMachine κ).runFrom
        (ProbOracleComp.query q >>= cont) s)).bind f =
      μ.bind fun y => (Machine.closeEval ((activeAndMachine κ).runFrom (cont y.1) y.2)).bind f := by
  uc_norm [hstep]

private theorem bind_active_step_pure {κ : ℕ} {q : (Fin 2 × SFEInput (BitString 1)) ⊕ ActiveNetQ}
    {s s' : (activeAndMachine κ).State} {r : activeSpec q}
    {β : Type} {cont : activeSpec q → ProbOracleComp activeSpec β}
    {f : β × (activeAndMachine κ).State → PMF Bool}
    (hstep : Machine.closeEval (((activeAndMachine κ).handle q).run s) = PMF.pure (r, s')) :
    (Machine.closeEval ((activeAndMachine κ).runFrom
        (ProbOracleComp.query q >>= cont) s)).bind f =
      (Machine.closeEval ((activeAndMachine κ).runFrom (cont r) s')).bind f :=
  (bind_active_step hstep).trans (PMF.pure_bind _ _)

private theorem bind_active_step_sample_const {κ : ℕ} {α : Type}
    {q : (Fin 2 × SFEInput (BitString 1)) ⊕ ActiveNetQ} {s : (activeAndMachine κ).State}
    {p : PMF α} {r : α → activeSpec q} {s' : α → (activeAndMachine κ).State}
    {β : Type} {cont : activeSpec q → ProbOracleComp activeSpec β}
    {f : β × (activeAndMachine κ).State → PMF Bool} {c : PMF Bool}
    (hstep : Machine.closeEval (((activeAndMachine κ).handle q).run s) =
      p.bind fun a => PMF.pure (r a, s' a))
    (hcont : ∀ a,
      (Machine.closeEval ((activeAndMachine κ).runFrom (cont (r a)) (s' a))).bind f = c) :
    (Machine.closeEval ((activeAndMachine κ).runFrom
        (ProbOracleComp.query q >>= cont) s)).bind f = c :=
  (bind_active_step hstep).trans <| (PMF.bind_bind _ _ _).trans <|
    Tactic.UniformRelabel.bind_const_of_eq p _ c fun a => (PMF.pure_bind _ _).trans (hcont a)

private theorem activeAndMachine_init (κ : ℕ) :
    (activeAndMachine κ).init.eval =
      PMF.pure (({} : GMWState 1 andCircuit.size), (fun _ => {} : activeAndOTState κ)) := by
  dsimp only [activeAndMachine, corruptRouter, gmwFotProtocol, composeMulti, composeFamily,
    pkgComposeHetFamily, Machine.comp, pkgMultiHybridWrap, gmwHybrid, hetSessionRouter,
    SSP.parFinDep, IdealFunctionality.toProtocol, fot]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_pi_pure, PMF.pure_bind]

private theorem closeEval_active_shareInput_and (κ : ℕ) (s : GMWState 1 andCircuit.size)
    (ot : activeAndOTState κ) (i : Fin 2) (hi : (s.inputs i).isSome = true)
    (hm : (s.ctrl.inMask i).isNone = true) (ha : s.ctrl.aborted = false) :
    Machine.closeEval
      (((activeAndMachine κ).handle (.inr (.inr (.outer (.shareInput i))))).run (s, ot)) =
      (PMF.uniformOfFintype (BitString 1)).bind fun mask =>
        PMF.pure (.inr (.inl .ack), ({ s with ctrl := { s.ctrl with
          inMask := Function.update s.ctrl.inMask i (some mask) } }, ot)) := by
  refine (closeEval_active_outer κ (.shareInput i) s ot).trans ?_
  dsimp only [gmwHybrid, StateT.run]
  simp only [hi, hm, ha, Bool.not_false, Bool.and_self, ↓reduceIte]
  exact (closeEval_active_sample_bind κ ot _ _).trans <| congrArg (PMF.bind _) (funext fun mask =>
    (congrArg (PMF.map _) (closeEval_active_session_pure κ ot _)).trans (PMF.pure_map _ _))

private def andState1 : GMWState 1 andCircuit.size :=
  { inputs := Function.update (fun _ => none) 1 (some fun _ => false) }

private theorem closeEval_active_input1 (κ : ℕ) (ot : activeAndOTState κ) :
    Machine.closeEval (((activeAndMachine κ).handle
        (.inl (1, .input fun _ => false))).run ({}, ot)) = PMF.pure (none, (andState1, ot)) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))]
  exact closeEval_active_party κ 1 (.input fun _ => false) {} andState1 ot none rfl

private theorem closeEval_active_input0 (κ : ℕ) (ot : activeAndOTState κ) :
    Machine.closeEval (((activeAndMachine κ).handle
        (.inr (.inl (0, .input fun _ => false)))).run (andState1, ot)) =
      PMF.pure (.inl none, ({ andState1 with
        inputs := Function.update andState1.inputs 0 (some fun _ => false) }, ot)) :=
  (closeEval_corruptRouter_inr_inl_mem {0} (gmwFotProtocol andCircuit κ {0})
    (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))) _ (andState1, ot)).trans <|
    (congrArg (PMF.map _) (closeEval_active_party κ 0 (.input fun _ => false) andState1 _ ot none
      (by simp [gmwHybrid, StateT.run, andState1]))).trans (PMF.pure_map _ _)

/-- In the `UC.composeMulti` execution of `gmwFotProtocol andCircuit` at `C = {0}`,
`maliciousAndEnv` accepts with probability `1`. -/
private theorem eval_exec_gmwFot_maliciousAndEnv (κ : ℕ) (z : List Bool) :
    (exec (gmwFotProtocol andCircuit) (dummyAdversary 2 _ _) {0}
      maliciousAndEnv κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  let ot0 : activeAndOTState κ := fun _ => {}
  refine (Machine.eval_run_of_init_pure (activeAndMachine κ) (maliciousAndEnv κ z)
    (activeAndMachine_init κ)).trans ?_
  rw [← PMF.bind_pure_comp]
  dsimp only [maliciousAndEnv, queryParty, queryAdv]
  simp only [bind_assoc]
  refine (bind_active_step_pure (closeEval_active_input1 κ ot0)).trans <|
    (bind_active_step_pure (closeEval_active_input0 κ ot0)).trans <|
    bind_active_step_sample_const
      (closeEval_active_shareInput_and κ _ ot0 0 rfl rfl rfl) fun m₀ =>
    bind_active_step_sample_const
      (closeEval_active_shareInput_and κ _ ot0 1 rfl rfl rfl) fun m₁ =>
    (bind_active_step (closeEval_active_prepMulGate_and κ m₀ m₁)).trans <|
      (PMF.bind_bind _ _ _).trans <| Tactic.UniformRelabel.bind_const_of_eq _ _ _ fun r =>
      (PMF.bind_bind _ _ _).trans <| Tactic.UniformRelabel.bind_const_of_eq _ _ _ fun sc =>
      (PMF.pure_bind _ _).trans ?_
  let sP := andStatePrep m₀ m₁ r sc
  let ot2 := andOTPrep κ m₀ m₁
  let msgA : OTMessages Bool :=
    ⟨!(mulShare0 .and (m₀ 0) (m₁ 0) r sc), !(xor (mulShare0 .and (m₀ 0) (m₁ 0) r sc) (m₀ 0))⟩
  let otA := Function.update ot2 (slot andGate0 false)
    { ot2 (slot andGate0 false) with senderMsgs := some msgA }
  let otB := Function.update otA (slot andGate0 true)
    { otA (slot andGate0 true) with senderMsgs := some ⟨false, false⟩ }
  let otC := Function.update otB (slot andGate0 false)
    { otB (slot andGate0 false) with delivered := true }
  let otD := Function.update otC (slot andGate0 true)
    { otC (slot andGate0 true) with delivered := true }
  refine (bind_active_step_pure (closeEval_active_outer_pure κ (.readView 0) sP sP ot2
    (.view (some (sP.extractView andCircuit 0))) (by simp [gmwHybrid, StateT.run]))).trans ?_
  have hex : extractAttackPair (.inr (.inl (.view (some (sP.extractView andCircuit 0))))) =
      (mulShare0 .and (m₀ 0) (m₁ 0) r sc, m₀ 0) := by
    simp [sP, extractAttackPair, GMWState.extractView, andStatePrep, stepPrepMulGate, andStateIn]
  rw [hex]
  dsimp only
  have ho1 : (otD (slot andGate0 true)).receiverOutput = some (.delivered false) := by
    change some (OTOutput.delivered (if m₀ 0 then false else false)) = some (.delivered false)
    simp only [ite_self]
  refine (bind_active_step_pure (closeEval_active_sub_send κ sP ot2 (slot andGate0 false)
      msgA rfl)).trans <|
    (bind_active_step_pure (closeEval_active_sub_send κ sP otA (slot andGate0 true)
      ⟨false, false⟩ rfl)).trans <|
    (bind_active_step_pure (closeEval_active_sub_deliver κ sP otB (slot andGate0 false)
      rfl rfl rfl)).trans <|
    (bind_active_step_pure (closeEval_active_sub_deliver κ sP otC (slot andGate0 true)
      rfl rfl rfl)).trans <|
    (bind_active_step_pure (closeEval_active_finishMulGate_and κ m₀ m₁ r sc otD _
      rfl ho1)).trans <|
    (bind_active_step_pure (closeEval_active_outer_pure κ (.deliverOutput 1) _ _ otD .ack
      (by
        dsimp only [gmwHybrid, StateT.run]
        exact ite_eq_left (by rfl)))).trans <|
    (bind_active_step_pure (closeEval_active_partyQuery1_and κ m₀ m₁ r sc _ otD _
      rfl rfl)).trans ?_
  uc_norm [decide_true]

/-! ### Headline separation -/

/-- **Exact Distinguishing Advantage `1` at `C = {0}`:** Against every ideal simulator `S` for
`fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)`, `maliciousAndEnv` distinguishes
`gmwFotProtocol andCircuit` (at `C = {0}`) with exact advantage `1`. -/
theorem advantage_gmwFot_andCircuit_eq_one
    (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) ActiveNetQ ActiveNetR)
    (κ : ℕ) (z : List Bool) :
    advantage (gmwFotProtocol andCircuit)
      (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol
      (dummyAdversary 2 _ _) S {0} maliciousAndEnv κ z = 1 := by
  rw [advantage]
  change Game.advantage (exec (gmwFotProtocol andCircuit) (dummyAdversary 2 _ _) {0}
      maliciousAndEnv κ z).eval
    (exec (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol S {0}
      maliciousAndEnv κ z).eval = 1
  rw [eval_exec_gmwFot_maliciousAndEnv, eval_exec_fsfe_maliciousAndEnv]
  apply NNReal.eq
  rw [Game.coe_advantage]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, Bool.true_eq_false]
  norm_num

/-- **Failure of UC Realization under `UC.composeMulti`:** `gmwFotProtocol andCircuit` does not
UC-realize `fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)`. -/
theorem not_realizes_gmwFot_andCircuit :
    ¬ Realizes (gmwFotProtocol andCircuit)
      (fsfe (circuitFunctionality 2 1 1 andCircuit)) := by
  intro hreal
  obtain ⟨S, _, _, hν⟩ := hreal _ _ (dummyAdversary 2 _ _) 1 (dummyAdversary_polyBounded 2 _ _)
  obtain ⟨ν, hν_neg, hadv⟩ := hν (Polynomial.C 13)
  have h1 : ∀ κ, (1 : ℝ≥0) ≤ ν κ := fun κ => by
    have h := hadv {0} maliciousAndEnv maliciousAndEnv_polyBounded κ []
    rwa [advantage_gmwFot_andCircuit_eq_one] at h
  exact not_negligible_const one_ne_zero
    (negligible_of_eventually_le hν_neg (Filter.Eventually.of_forall h1))

end

end Cslib.Crypto.Protocols.UC.GMW2PC
