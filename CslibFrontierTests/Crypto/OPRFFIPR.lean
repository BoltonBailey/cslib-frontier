/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.OPRF.FIPR

set_option linter.privateModule false

/-!
# Concrete Executable and Non-Vacuity Witnesses for FIPR (2005) OPRF

Tests:
* Executable `decide` checks for computable unit bit-decomposition round-tripping
  (`bitsToZModUnits`/`zmodUnitsToBits` via `BitString.equivFin`) in `(ZMod 5)ˣ` and `(ZMod 11)ˣ`,
  and unit-exponent Naor–Reingold evaluation (`nrUnitEval`) on `ZMod 5` and `ZMod 11`.
* External `module` transparency checks (without `import all`) confirming clients can unfold
  `oprfAnswer`, `oprfFunctionality`, `fiprCoinsOf`, `fiprMaskedUnits`, `fiprSenderMsg`,
  `fiprReceived`, `encodedBitOTRoundAns`, `nrUnitFnRealGame`, `nrFnRealGame`, and
  `nrUnitWordRealGame`.
* Fixed-group non-vacuity witness on `G = ZMod 5`, `q = 5`, `g = 1`, `L = 2`, `B = 3` covering
  `perfectSemiHonestPrivate_fiprOPRFBatch`, `perfectSemiHonestPrivate_fiprOPRFGroupOT`,
  `semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver`, and
  `semiHonestAdvantage_fiprOPRFDDHOT_eq_mul_ddhAdvantage`, plus a non-cyclic witness on
  `G = ZMod 5 × ZMod 5`, `g = (1, 0)` where `g` does not generate `G` yet
  `semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver` still holds.
* `PrimeOrderGroupFamily` non-vacuity witness on `schnorrGroups` at `(23, 11, 2)`, `L = 2, B = 4`
  exercising `advantage_nrUnitFn_nrFn_le` (`2 / 11 < 1`), `advantage_fiprOPRFDDHOTProb_sender_le`
  (`(2 * 4) * (2 / 2 ^ 5) < 1` for corrupt sender `I = {0}`, i.e., receiver privacy),
  `advantage_fiprOPRFDDHOTProb_eq_zero_of_ne`, and
  `negligible_advantage_fiprOPRFDDHOTProb_of_ne_receiver`, paired with a corrupt-receiver
  (`I = {1}`, sender privacy) negative witness at `L = 1, B = 4` proving every `{1}`-simulator has
  unbounded distinguishing advantage `≥ 1 / 2` (`> (1 * 4) * (2 / 2 ^ 5) = 1 / 4`).
-/

namespace CslibFrontierTests.Crypto.OPRFFIPR

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Crypto.Protocols.OPRF.FIPR Cslib.Probability
open scoped NNReal

/-! ### Executable `decide` checks -/

private def sampleUnit5 (a : ℕ) (h : Nat.Coprime a 5) : (ZMod 5)ˣ :=
  ZMod.unitOfCoprime a h

private def sampleUnit11 (a : ℕ) (h : Nat.Coprime a 11) : (ZMod 11)ˣ :=
  ZMod.unitOfCoprime a h

example : ∀ u : (ZMod 5)ˣ, bitsToZModUnits 5 3 (zmodUnitsToBits 5 3 u) = u := by
  decide

example : ∀ u : (ZMod 11)ˣ, bitsToZModUnits 11 4 (zmodUnitsToBits 11 4 u) = u := by
  decide

example :
    let k : NRUnitKey 5 2 :=
      { base := (2 : ZMod 5)
        factors := Fin.cases (sampleUnit5 3 (by decide)) (fun _ => sampleUnit5 4 (by decide)) }
    nrUnitEval (1 : ZMod 5) k (fun _ => false) = (2 : ZMod 5) ∧
    nrUnitEval (1 : ZMod 5) k (fun i => i.val == 0) = (1 : ZMod 5) ∧
    nrUnitEval (1 : ZMod 5) k (fun _ => true) = (4 : ZMod 5) := by
  decide

example :
    let k : NRUnitKey 11 2 :=
      { base := (3 : ZMod 11)
        factors := Fin.cases (sampleUnit11 2 (by decide)) (fun _ => sampleUnit11 5 (by decide)) }
    nrUnitEval (1 : ZMod 11) k (fun _ => true) = (8 : ZMod 11) := by
  decide

/-! ### External `module` unfolding checks (without `import all`) -/

example {K X Y : Type} (F : K → X → Y) (x : (i : Fin 2) → (oprfSpec K X Y).Query () i) :
    oprfAnswer F x 0 = () ∧ oprfAnswer F x 1 = F (x 0) (x 1) ∧
    oprfFunctionality F x = pure (oprfAnswer F x) :=
  ⟨rfl, rfl, rfl⟩

example (r : Fin 2 → (ZMod 5)ˣ) (k : NRUnitKey 5 2) (x : BitString 2) :
    fiprCoinsOf r 0 = r ∧ fiprCoinsOf r 1 = () ∧
    fiprMaskedUnits k r x 0 = (if x 0 then r 0 * k.factors 0 else r 0) ∧
    fiprSenderMsg (1 : ZMod 5) k r =
      (k.base * (((∏ j : Fin 2, r j)⁻¹ : (ZMod 5)ˣ) : ZMod 5)) • (1 : ZMod 5) ∧
    (fiprReceived (G := ZMod 5) r (1 : ZMod 5) 1).2.1 rfl = (1 : ZMod 5) ∧
    encodedBitOTRoundAns (1 : ZMod 5) (zmodUnitsToBits 5 3) 1 (r 0) 0 =
      bitToGroup (1 : ZMod 5) (zmodUnitsToBits 5 3 (r 0) 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example (F : PrimeOrderGroupFamily) (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adv : OracleDistinguisher) (n : ℕ) :
    nrUnitFnRealGame F d L test =
      (PMF.uniformOfFintype (NRUnitKey (F.order d) L)).bind
        (fun k => test (nrUnitEval (F.generator d) k)) ∧
    nrFnRealGame F d L test =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun α₀ =>
        (PMF.uniformOfFintype (Fin L → ZMod (F.order d))).bind fun α =>
          test (F.naorReingoldEval d α₀ α)) ∧
    nrUnitWordRealGame F setup inLen adv n =
      (do
        let d' ← setup n
        let k ← PMF.uniformOfFintype (NRUnitKey (F.order d') (inLen n))
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun request =>
            PMF.pure (F.naorReingoldFunctionOracle d' (nrUnitEval (F.generator d') k) request.2))
          (adv n (F.encDesc d'))) :=
  ⟨rfl, rfl, rfl⟩

/-! ### Unconditional fixed-group non-vacuity witnesses on `ZMod 5` and `ZMod 5 × ZMod 5` -/

example :
    PerfectSemiHonestPrivate (fiprOPRFBatchProtocol (1 : ZMod 5) 5 2) (batchOTWorld 2 (ZMod 5)ˣ)
      (oprfFunctionality (nrUnitEval (1 : ZMod 5))) (fiprOPRFBatchSim (1 : ZMod 5) 5 2) ∧
    PerfectSemiHonestPrivate (fiprOPRFGroupOTProtocol (1 : ZMod 5) 5 2 3) (otWorld (ZMod 5))
      (oprfFunctionality (nrUnitEval (1 : ZMod 5))) (fiprOPRFGroupOTSim (1 : ZMod 5) 5 2 3) ∧
    (∀ (x : (i : Fin 2) → (oprfSpec (NRUnitKey 5 2) (BitString 2) (ZMod 5)).Query () i) D,
      semiHonestAdvantage (fiprOPRFDDHOTProtocol (1 : ZMod 5) 5 2 3) noOracleWorld
        (oprfFunctionality (nrUnitEval (1 : ZMod 5))) {0}
        (fiprOPRFDDHOTSim (1 : ZMod 5) 5 2 3 {0}) x D = 0) ∧
    (∀ (I : Finset (Fin 2))
      (x : (i : Fin 2) → (oprfSpec (NRUnitKey 5 2) (BitString 2) (ZMod 5)).Query () i) D,
      semiHonestAdvantage (fiprOPRFDDHOTProtocol (1 : ZMod 5) 5 2 3) noOracleWorld
        (oprfFunctionality (nrUnitEval (1 : ZMod 5))) I
        (fiprOPRFDDHOTSim (1 : ZMod 5) 5 2 3 I) x D =
      ((2 * 3 : ℕ) : ℝ≥0) * ddhAdvantage 5 (1 : ZMod 5)
        (fixedDDHOTHybridDistinguisher (1 : ZMod 5) 5
          (fiprOPRFGroupOTProtocol (1 : ZMod 5) 5 2 3) I x D)) :=
  ⟨perfectSemiHonestPrivate_fiprOPRFBatch (1 : ZMod 5) 5 2,
    perfectSemiHonestPrivate_fiprOPRFGroupOT (by decide) (by decide),
    fun x D => semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver (1 : ZMod 5) 5 2 3
      (by decide) (by decide) (by decide) x D,
    fun I x D => semiHonestAdvantage_fiprOPRFDDHOT_eq_mul_ddhAdvantage (1 : ZMod 5) 5 2 3
      (by decide) (by decide) (fun y => ⟨y, by simp⟩) I x D⟩

/-- Non-cyclic group witness (`G = ZMod 5 × ZMod 5`, `g = (1, 0)`): `g` does not generate `G`,
yet `semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver` still holds without `hgen`. -/
example :
    (¬ ∀ y : ZMod 5 × ZMod 5, ∃ k : ZMod 5, k • ((1 : ZMod 5), (0 : ZMod 5)) = y) ∧
    (∀ (x : (i : Fin 2) → (oprfSpec (NRUnitKey 5 2) (BitString 2) (ZMod 5 × ZMod 5)).Query () i) D,
      semiHonestAdvantage (fiprOPRFDDHOTProtocol ((1 : ZMod 5), (0 : ZMod 5)) 5 2 3) noOracleWorld
        (oprfFunctionality (nrUnitEval ((1 : ZMod 5), (0 : ZMod 5)))) {0}
        (fiprOPRFDDHOTSim ((1 : ZMod 5), (0 : ZMod 5)) 5 2 3 {0}) x D = 0) :=
  ⟨by decide,
    fun x D => semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver
      ((1 : ZMod 5), (0 : ZMod 5)) 5 2 3 (by decide) (by decide) (by decide) x D⟩

/-! ### Unconditional `PrimeOrderGroupFamily` witness on `schnorrGroups` at `(23, 11, 2)` -/

example (nSec : ℕ) :
    ∃ (F : PrimeOrderGroupFamily) (d₀ : F.Desc), F = schnorrGroups ∧ F.order d₀ = 11 ∧
      ((2 : ℝ≥0) / (11 : ℝ≥0) < 1) ∧
      (((2 * 4 : ℕ) : ℝ≥0) * (2 / 2 ^ 5) < 1) ∧
      (∀ test : (BitString 2 → F.Carrier d₀) → PMF Bool,
        Game.advantage (nrUnitFnRealGame F d₀ 2 test) (nrFnRealGame F d₀ 2 test) ≤
          (2 : ℝ≥0) / (11 : ℝ≥0)) ∧
      (∀ (x : (d : F.Desc) → (i : Fin 2) →
          (oprfSpec (NRUnitKey (F.order d) 2) (BitString 2) (F.Carrier d)).Query () i) D,
        setupSemiHonestAdvantage (PMF.pure d₀) (fun d => fiprOPRFDDHOTProbProtocol F nSec d 2 4)
            (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) {0}
            (fun d => fiprOPRFDDHOTProbSim F nSec d 2 4 {0}) x D ≤
          ((2 * 4 : ℕ) : ℝ≥0) * (2 / 2 ^ nSec)) ∧
      (∀ (x : (d : F.Desc) → (i : Fin 2) →
          (oprfSpec (NRUnitKey (F.order d) 2) (BitString 2) (F.Carrier d)).Query () i) D,
        setupSemiHonestAdvantage (PMF.pure d₀) (fun d => fiprOPRFDDHOTProbProtocol F nSec d 2 4)
            (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) ∅
            (fun d => fiprOPRFDDHOTProbSim F nSec d 2 4 ∅) x D = 0) ∧
      (∀ (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) →
          (oprfSpec (NRUnitKey (F.order d) 2) (BitString 2) (F.Carrier d)).Query () i)
        (D : (n : ℕ) → _),
        Negligible fun k =>
          setupSemiHonestAdvantage (PMF.pure d₀) (fun d => fiprOPRFDDHOTProbProtocol F k d 2 4)
            (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) {0}
            (fun d => fiprOPRFDDHOTProbSim F k d 2 4 {0}) (x k) (D k)) := by
  let d₀ : schnorrGroups.Desc :=
    ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩
  have hB : ∀ d ∈ (PMF.pure d₀).support, schnorrGroups.order d ≤ 2 ^ 4 := fun d hd => by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ (by decide : schnorrGroups.order d₀ ≤ 2 ^ 4)
  exact ⟨schnorrGroups, d₀, rfl, rfl, by norm_num, by norm_num,
    fun test => advantage_nrUnitFn_nrFn_le schnorrGroups d₀ 2 test,
    fun x D => advantage_fiprOPRFDDHOTProb_sender_le schnorrGroups (fun _ => PMF.pure d₀)
      nSec 2 4 hB x D,
    fun x D => advantage_fiprOPRFDDHOTProb_eq_zero_of_ne schnorrGroups (fun _ => PMF.pure d₀)
      nSec 2 4 hB (by decide) (by decide) x D,
    fun x D => negligible_advantage_fiprOPRFDDHOTProb_of_ne_receiver schnorrGroups
      (fun _ => PMF.pure d₀) (fun _ => 2) (fun _ => 4) (PolynomiallyBounded.const 2)
      (PolynomiallyBounded.const 4) (fun _ => hB) (by decide) x D⟩

/-! ### Corrupt-receiver (`I = {1}`) unbounded-distinguisher negative witness -/

attribute [local instance] PrimeOrderGroupFamily.addCommGroup PrimeOrderGroupFamily.module

private noncomputable def decryptDDHOTBoth (F : PrimeOrderGroupFamily) (d : F.Desc) (σ : Bool)
    (b : ZMod (F.order d)) (u : F.Carrier d)
    (reply : (F.Carrier d × F.Carrier d) × (F.Carrier d × F.Carrier d)) :
    F.Carrier d × F.Carrier d :=
  let a := Function.surjInv (F.smul_generator_surjective d) u
  if σ then (reply.1.2 - (a - b) • reply.1.1, reply.2.2 - b • reply.2.1)
  else (reply.1.2 - b • reply.1.1, reply.2.2 - (a - b) • reply.2.1)

private theorem decryptDDHOTBoth_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (m : F.Carrier d × F.Carrier d) (σ : Bool) (c₀ : DDHOTSenderCoins (F.order d))
    (b : ZMod (F.order d)) :
    let g := F.generator d
    let u := c₀.exponent • g
    decryptDDHOTBoth F d σ b u
      (ddhOTSenderReplyUnchecked g m c₀ (ddhOTReceiverMsg g σ b u)) = m := by
  dsimp only [decryptDDHOTBoth, ddhOTSenderReplyUnchecked]
  have ha : Function.surjInv (F.smul_generator_surjective d) (c₀.exponent • F.generator d) =
      c₀.exponent :=
    F.smul_generator_injective d (Function.surjInv_eq (F.smul_generator_surjective d) _)
  have hsub : c₀.exponent • F.generator d - b • F.generator d =
      (c₀.exponent - b) • F.generator d := (sub_smul c₀.exponent b _).symm
  rw [ha]
  cases σ <;> simp only [ddhOTReceiverMsg, ↓reduceIte, Bool.false_eq_true, hsub] <;>
    exact Prod.ext
      (ddhOTReceiverOutput_encryptBranch (F.generator d) m.1 _ _ _ _)
      (ddhOTReceiverOutput_encryptBranch (F.generator d) m.2 _ _ _ _)

private inductive OneWayOTSchedule {G : Type} : Schedule 2 (otSpec G) → Type 1
  | nil : OneWayOTSchedule []
  | msg (s r : Fin 2) (Msg : Type) {sc} :
      s = 0 → OneWayOTSchedule sc → OneWayOTSchedule (.message s r Msg :: sc)
  | oracle {sc} :
      OneWayOTSchedule sc →
        OneWayOTSchedule (.oracle () (Function.Embedding.refl (Fin 2)) :: sc)

private noncomputable def replayOneWayOT (F : PrimeOrderGroupFamily) (d : F.Desc) :
    {State Out : Fin 2 → Type} → {sc : Schedule 2 (otSpec (F.Carrier d))} →
    OneWayOTSchedule sc → Steps State Out sc →
    State 1 → State 1 →
    Schedule.SubCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool)) sc 1 →
    (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) sc).Received 1 → Out 1
  | _, _, _, .nil, .done output, _, st₁', _, _ => output 1 st₁'
  | _, _, _, .msg _ _ _ _ hnext, .message _ next, st₁, st₁', c_sub, (m_head, recv_tail) =>
    replayOneWayOT F d hnext next (st₁, m_head) (st₁', m_head) c_sub recv_tail
  | _, _, _, .oracle hnext, .oracle query next, st₁, st₁', (c_head, c_tail),
      (r_u, _, r_reply, recv_tail) =>
    let b : ZMod (F.order d) := (BitString.binaryValue (c_head 1 rfl) : ZMod (F.order d))
    let σ := query 1 st₁
    let m := decryptDDHOTBoth F d σ b (r_u rfl) (r_reply rfl)
    let ans₁ := Round.deliverOracle (spec := otSpec (F.Carrier d)) (op := ())
      (Function.Embedding.refl _) (otOutputs fun | ⟨0, _⟩ => m | ⟨1, _⟩ => σ) 1
    let ans₁' := Round.deliverOracle (spec := otSpec (F.Carrier d)) (op := ())
      (Function.Embedding.refl _) (otOutputs fun | ⟨0, _⟩ => m | ⟨1, _⟩ => query 1 st₁') 1
    replayOneWayOT F d hnext next (st₁, ans₁) (st₁', ans₁') c_tail recv_tail

private theorem kernelRun_replayOneWayOT (F : PrimeOrderGroupFamily) (nSec : ℕ) (d : F.Desc)
    {State Out : Fin 2 → Type} {sc : Schedule 2 (otSpec (F.Carrier d))}
    (hsc : OneWayOTSchedule sc) (steps : Steps State Out sc)
    (st st' : (i : Fin 2) → State i) (hst0 : st' 0 = st 0) :
    let i1 : ({1} : Finset (Fin 2)) := ⟨1, Finset.mem_singleton_self 1⟩
    (kernelRun (fun _ J q => (F.ddhOTProbProtocol nSec d).realJoint noOracleWorld J q)
      {1} steps st).map (fun res =>
        replayOneWayOT F d hsc steps (st 1) (st' 1) (res.1 i1).1 (res.1 i1).2) =
    (steps.evalWith (otWorld (F.Carrier d)) st').map
      (fun recv => steps.outputAt 1 (st' 1) (recv 1)) := by
  induction hsc generalizing State with
  | nil =>
    cases steps with
    | done output =>
      simp only [kernelRun, Steps.evalWith_done, Steps.outputAt, PMF.pure_map, replayOneWayOT]
  | msg s₀ r₀ Msg hs0 hnext ih =>
    cases hs0
    cases steps with
    | message send next =>
      simp only [kernelRun, Steps.evalWith_message, Steps.outputAt, PMF.map_comp, Function.comp_def,
        hst0]
      exact ih next (fun i => (st i, Round.deliverMessage (send (st 0)) i))
        (fun i => (st' i, Round.deliverMessage (send (st 0)) i)) (Prod.ext hst0 rfl)
  | oracle hnext ih =>
    cases steps with
    | oracle query next =>
      let q := fun s => query s (st ((Function.Embedding.refl (Fin 2)) s))
      let q' := fun s => query s (st' ((Function.Embedding.refl (Fin 2)) s))
      let deliv := Round.deliverOracle (spec := otSpec (F.Carrier d)) (op := ())
        (Function.Embedding.refl _)
      rw [kernelRun, Steps.evalWith_oracle]
      nth_rw 1 [PrimeOrderGroupFamily.ddhOTProbProtocol]
      nth_rw 1 [Protocol.realJoint]
      rw [evalWith_ddhOTProtocolWith]
      simp only [otWorld, otFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure,
        Bind.bind, Steps.outputAt, PMF.map_bind, PMF.bind_map, PMF.bind_bind,
        PMF.pure_bind, PMF.map_comp, Function.comp_def, Prod.map, Finset.restrict, id_eq]
      let rhs := (next.evalWith (otWorld (F.Carrier d))
        fun i => (st' i, deliv (otOutputs q') i)).map
        fun recv => next.outputAt 1 (st' 1, deliv (otOutputs q') 1) (recv 1)
      refine Eq.trans (b := (F.sampleDDHOTSenderBitCoins nSec d).eval.bind fun _ =>
        (F.sampleExpBits nSec d).eval.bind fun _ => rhs) ?_
        ((PMF.bind_const _ _).trans (PMF.bind_const _ _))
      refine congrArg (PMF.bind _) (funext fun c0 => congrArg (PMF.bind _) (funext fun c1 => ?_))
      rw [show (pure _ : PMF _) = PMF.pure _ from rfl, PMF.pure_bind]
      let vAll := ddhOTViewsWith (F.generator d) (DDHOTSenderBitCoins.toSenderCoins (F.order d))
        (fun bs => (BitString.binaryValue bs : ZMod (F.order d))) q c0 c1
      let rawDec : F.Carrier d × F.Carrier d := decryptDDHOTBoth F d (query 1 (st 1))
        (BitString.binaryValue (vAll 1).coins : ZMod (F.order d))
        ((vAll 1).received.1 rfl) ((vAll 1).received.2.2.1 rfl)
      have hm : rawDec = q 0 := by
        dsimp only [rawDec]
        rw [show vAll 1 = _ from (Fin.cases_succ (0 : Fin 1)).trans Fin.cases_zero]
        exact decryptDDHOTBoth_eq F d (q 0) (q 1)
          (DDHOTSenderBitCoins.toSenderCoins (F.order d) c0)
          (BitString.binaryValue c1 : ZMod (F.order d))
      have hot : (otOutputs fun | ⟨0, _⟩ => rawDec | ⟨1, _⟩ => query 1 (st 1)) = otOutputs q :=
        congrArg otOutputs (funext fun s => by fin_cases s <;> first | exact hm | rfl)
      have hot' : (otOutputs fun | ⟨0, _⟩ => rawDec | ⟨1, _⟩ => query 1 (st' 1)) = otOutputs q' :=
        congrArg otOutputs (funext fun s => by
          fin_cases s <;> first | exact hm.trans (congrArg (query 0) hst0.symm) | rfl)
      have hans0 : deliv (otOutputs q') 0 = deliv (otOutputs q) 0 :=
        funext fun s => funext fun hs => by fin_cases s <;> first | rfl | cases hs
      refine Eq.trans ?_ (ih next (fun i => (st i, deliv (otOutputs q) i))
        (fun i => (st' i, deliv (otOutputs q') i)) (Prod.ext hst0 hans0))
      exact congrArg (PMF.map · _) (funext fun x => congrArg₂
        (fun a b => replayOneWayOT F d hnext next (st 1, deliv a 1) (st' 1, deliv b 1)
          (x.1 ⟨1, Finset.mem_singleton_self 1⟩).1 (x.1 ⟨1, Finset.mem_singleton_self 1⟩).2)
        hot hot')

private abbrev FIPRDDHOTProbCoins14 (F : PrimeOrderGroupFamily) (d : F.Desc) : Fin 2 → Type :=
  Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
    (Schedule.ComposedCoins (fun _ _ => Unit)
      (Schedule.ComposedCoins (fun _ _ => Unit) (FIPRCoins (F.order d) 1)
        (fiprBatchOTSchedule (F.Carrier d) (F.order d) 1))
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (ZMod (F.order d))ˣ)
        (fiprBatchOTSchedule (F.Carrier d) (F.order d) 1)))
    (fiprOPRFGroupOTSchedule (F.Carrier d) (F.order d) 1 4)

private def fiprOneWayOT14 (G : Type) (q : ℕ) :
    OneWayOTSchedule (fiprOPRFGroupOTSchedule G q 1 4) :=
  .oracle (.oracle (.oracle (.oracle (.msg 0 1 G rfl .nil))))

private noncomputable def fiprCorruptReceiverDist (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ((i : ({1} : Finset (Fin 2))) →
      PartyView ((oprfSpec (NRUnitKey (F.order d) 1) (BitString 1) (F.Carrier d)).Query ())
        (FIPRDDHOTProbCoins14 F d)
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (fiprOPRFGroupOTSchedule (F.Carrier d) (F.order d) 1 4)) i) ×
      ((i : Fin 2) →
        (oprfSpec (NRUnitKey (F.order d) 1) (BitString 1) (F.Carrier d)).Answer () i) →
    ProbComp Bool := fun ⟨views, _⟩ =>
  let v1 := views ⟨1, Finset.mem_singleton_self 1⟩
  let yTrue : F.Carrier d := replayOneWayOT F d
    (fiprOneWayOT14 (F.Carrier d) (F.order d))
    (fiprOPRFGroupOTProtocol (F.generator d) (F.order d) 1 4).steps
    (v1.input, v1.coins.1) ((fun _ => true), v1.coins.1) v1.coins.2 v1.received
  pure (decide (yTrue = F.generator d))

private theorem eval_realJoint_fiprCorruptReceiverDist (F : PrimeOrderGroupFamily) (nSec : ℕ)
    (d : F.Desc) (hd : F.order d ≤ 2 ^ 4)
    (x : (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) 1) (BitString 1) (F.Carrier d)).Query () i) :
    ((fiprOPRFDDHOTProbProtocol F nSec d 1 4).realJoint noOracleWorld {1} x).bind
        (fun r => ProbComp.eval (fiprCorruptReceiverDist F d r)) =
      PMF.pure (decide (nrUnitEval (F.generator d) (x 0) (fun _ => true) = F.generator d)) := by
  let x' : (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) 1) (BitString 1) (F.Carrier d)).Query () i
    | ⟨0, _⟩ => x 0
    | ⟨1, _⟩ => fun _ => true
  let P := fiprOPRFGroupOTProtocol (F.generator d) (F.order d) 1 4
  have hmap : ((fiprOPRFDDHOTProbProtocol F nSec d 1 4).realJoint noOracleWorld {1} x).bind
        (fun r => ProbComp.eval (fiprCorruptReceiverDist F d r)) =
      (P.realJoint (otWorld (F.Carrier d)) ∅ x').map
        (fun r => decide ((r.2 1 : F.Carrier d) = F.generator d)) := by
    rw [fiprOPRFDDHOTProbProtocol, Protocol.realJoint_compose_eq_kernelRun, Protocol.realJoint,
      Protocol.evalWith_eq]
    simp only [fiprCorruptReceiverDist, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, Prod.map, Protocol.outputOfView, id_eq]
    refine congrArg (ProbComp.eval (OracleComp.pi P.sampleCoins)).bind (funext fun c₁ => ?_)
    let decG :
        (oprfSpec (NRUnitKey (F.order d) 1) (BitString 1) (F.Carrier d)).Answer () 1 → Bool :=
      fun y : F.Carrier d => decide (y = F.generator d)
    have hkr := congrArg (fun μ => μ.bind fun y => PMF.pure (decG y))
      (kernelRun_replayOneWayOT F nSec d (fiprOneWayOT14 (F.Carrier d) (F.order d)) P.steps
        (fun i => (x i, c₁ i)) (fun i => (x' i, c₁ i)) rfl)
    rw [PMF.bind_map, PMF.bind_map] at hkr
    exact hkr
  rw [hmap, ← perfectSemiHonestPrivate_fiprOPRFGroupOT (F.generator_ne_zero d) hd ∅ x',
    eval_idealJoint]
  have hout1 : oprfAnswer (nrUnitEval (F.generator d)) x' 1 =
      nrUnitEval (F.generator d) (x 0) (fun _ => true) := rfl
  simp only [oprfFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure, PMF.pure_bind,
    PMF.map, PMF.bind_bind, Function.comp_def, hout1, PMF.bind_const]

/-- Corrupt-receiver (`I = {1}`, sender privacy) negative witness on `schnorrGroups` at
`(23, 11, 2)`, `L = 1, B = 4`: for every `nSec` and every `{1}`-simulator `S` (including
`fiprOPRFDDHOTProbSim`), the unbounded distinguisher `fiprCorruptReceiverDist` achieves advantage
`≥ 1 / 2` (`> (1 * 4) * (2 / 2 ^ 5) = 1 / 4`), refuting unconditional statistical sender privacy. -/
example (nSec : ℕ) :
    let d₀ : schnorrGroups.Desc :=
      ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩
    (((1 * 4 : ℕ) : ℝ≥0) * (2 / 2 ^ 5) < (1 : ℝ≥0) / 2) ∧
    ∀ S : (d : schnorrGroups.Desc) →
        CoalitionSimulator
          (Schedule.compose (fun _ => ddhOTSchedule (schnorrGroups.Carrier d))
            (fiprOPRFGroupOTSchedule (schnorrGroups.Carrier d) (schnorrGroups.order d) 1 4))
          ((oprfSpec (NRUnitKey (schnorrGroups.order d) 1) (BitString 1)
            (schnorrGroups.Carrier d)).Query ())
          (FIPRDDHOTProbCoins14 schnorrGroups d)
          ((oprfSpec (NRUnitKey (schnorrGroups.order d) 1) (BitString 1)
            (schnorrGroups.Carrier d)).Answer ()) {1},
      ∃ x : (d : schnorrGroups.Desc) → (i : Fin 2) →
          (oprfSpec (NRUnitKey (schnorrGroups.order d) 1) (BitString 1)
            (schnorrGroups.Carrier d)).Query () i,
        (1 : ℝ≥0) / 2 ≤ setupSemiHonestAdvantage (PMF.pure d₀)
          (fun d => fiprOPRFDDHOTProbProtocol schnorrGroups nSec d 1 4)
          (fun _ => noOracleWorld)
          (fun d => oprfFunctionality (nrUnitEval (schnorrGroups.generator d))) {1} S x
          (fiprCorruptReceiverDist schnorrGroups) := by
  refine ⟨by norm_num, fun S => ?_⟩
  let d₀ : schnorrGroups.Desc :=
    ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩
  have hd₀ : schnorrGroups.order d₀ ≤ 2 ^ 4 := by decide
  let x₁ : (d : schnorrGroups.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (schnorrGroups.order d) 1) (BitString 1)
        (schnorrGroups.Carrier d)).Query () i
    | _, ⟨0, _⟩ => ⟨1, fun _ => 1⟩
    | _, ⟨1, _⟩ => fun _ => false
  let x₂ : (d : schnorrGroups.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (schnorrGroups.order d) 1) (BitString 1)
        (schnorrGroups.Carrier d)).Query () i
    | _, ⟨0, _⟩ => ⟨1, fun _ => -1⟩
    | _, ⟨1, _⟩ => fun _ => false
  have hne : nrUnitEval (schnorrGroups.generator d₀) (x₂ d₀ 0) (fun _ => true) ≠
      schnorrGroups.generator d₀ := fun h => by
    have hinj : nrUnitExp (x₂ d₀ 0) (fun _ => true) = (1 : ZMod (schnorrGroups.order d₀)) :=
      schnorrGroups.smul_generator_injective d₀ (h.trans (one_smul _ _).symm)
    change nrUnitExp (⟨1, fun _ => -1⟩ : NRUnitKey 11 1) (fun _ => true) = (1 : ZMod 11) at hinj
    exact (by decide : (-1 : ZMod 11) ≠ 1) (by simpa [nrUnitExp] using hinj)
  have heq : nrUnitEval (schnorrGroups.generator d₀) (x₁ d₀ 0) (fun _ => true) =
      schnorrGroups.generator d₀ := by
    have hexp : nrUnitExp (x₁ d₀ 0) (fun _ => true) = (1 : ZMod (schnorrGroups.order d₀)) := by
      change (1 : ZMod 11) * ∏ _ : Fin 1, (1 : ZMod 11) = 1
      simp
    simpa only [nrUnitEval, hexp] using
      one_smul (ZMod (schnorrGroups.order d₀)) (schnorrGroups.generator d₀)
  have hid : idealJoint (oprfFunctionality (nrUnitEval (schnorrGroups.generator d₀))) {1}
        (S d₀) (x₁ d₀) =
      idealJoint (oprfFunctionality (nrUnitEval (schnorrGroups.generator d₀))) {1}
        (S d₀) (x₂ d₀) := by
    have hout : oprfAnswer (nrUnitEval (schnorrGroups.generator d₀)) (x₁ d₀) =
        oprfAnswer (nrUnitEval (schnorrGroups.generator d₀)) (x₂ d₀) :=
      funext fun i => by fin_cases i <;> rfl
    have hin : ({1} : Finset (Fin 2)).restrict (x₁ d₀) =
        ({1} : Finset (Fin 2)).restrict (x₂ d₀) := by
      funext ⟨i, hi⟩
      obtain rfl := Finset.mem_singleton.mp hi
      rfl
    simp only [idealJoint, oprfFunctionality, Functionality.ofDeterministic, pure_bind, hout, hin]
  let adv := fun x => setupSemiHonestAdvantage (PMF.pure d₀)
    (fun d => fiprOPRFDDHOTProbProtocol schnorrGroups nSec d 1 4) (fun _ => noOracleWorld)
    (fun d => oprfFunctionality (nrUnitEval (schnorrGroups.generator d))) {1} S x
    (fiprCorruptReceiverDist schnorrGroups)
  have hsum : (1 : ℝ≥0) ≤ adv x₁ + adv x₂ := by
    simp only [adv, setupSemiHonestAdvantage, PMF.pure_bind,
      eval_realJoint_fiprCorruptReceiverDist schnorrGroups nSec d₀ hd₀, heq, hne,
      decide_true, decide_false, ← hid]
    have h1 : Game.advantage (PMF.pure true) (PMF.pure false) = 1 := by
      rw [Game.advantage_pure_false]
      simp [Game.succProbability]
    rw [← h1, Game.advantage_comm _ (PMF.pure true)]
    exact Game.advantage_triangle (PMF.pure true) _ (PMF.pure false)
  by_cases h1 : (1 : ℝ≥0) / 2 ≤ adv x₁
  · exact ⟨x₁, h1⟩
  · refine ⟨x₂, ?_⟩
    by_contra h2
    exact not_lt_of_ge hsum ((add_lt_add (not_le.mp h1) (not_le.mp h2)).trans_eq (add_halves 1))

end CslibFrontierTests.Crypto.OPRFFIPR
