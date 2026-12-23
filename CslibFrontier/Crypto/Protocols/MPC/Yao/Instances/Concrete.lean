/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao.Instances
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.BitString.List.ZipWith
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete OT-hybrid step helpers and simulator separation for Yao's protocol

This module packages `CslibFrontier/Crypto/Protocols/MPC/Yao/Instances.lean` and
`CslibFrontier/Crypto/Protocols/MPC/Yao/Security.lean` into finite-parameter concrete
indistinguishability statements (`Cslib.Crypto.Game.IndistinguishableWithin`) in the **ideal
`batchOTWorld` oblivious-transfer hybrid model (#6045)** under **static semi-honest corruption**:

* **Garbler (`I = {0}`):** Unconditional `0`-error concrete security at `0 < n` against
  arbitrary `{Within}` for any parameter distribution `setup : ℕ → PMF (Yao.Params G)` when `G` is
  correct and uses `projectiveEncode` (`indistinguishableWithin_oneSidedYao_garbler`,
  `indistinguishableWithin_yao_garbler`).
* **Evaluator reduction steps (`I = {1}`):** All four `…_of_reduction` lemmas are concrete
  OT-hybrid **step helpers** (Rule 2 reduction lifts), **not** plain-model Theorem 7 of
  [LindellPinkas2009], Theorem 14 of [BellareHoangRogaway2012], or Theorem 1 / §4.1 of
  [ZahurRosulekEvans2015]. Each guards the parameter-dependent circuit/power threshold (`8 * P n ≤
  2 ^ n` for `PointPermute.scheme`, `2 * q ≤ 2 ^ n` for `HalfGates.scheme`) inside its `Within`
  predicate (from which `0 < n` follows automatically for any valid circuit), and carries an
  abstract reduction-membership premise `hred`; computational instantiations of `WithinSrc` /
  `WithinTgt` must also account for encoded description-size bounds (#5285).
* **Single-simulator separation (`not_indistinguishableWithin_oneSidedYao_constZeroPRF_simWord`):**
  On the constant-false circuit `constZeroCircuit`, degenerate constant-empty-PRF garbling
  `PointPermute.scheme (fun _ _ => [])` is separated from the canonical simulator
  `PointPermute.simWord (fun _ _ => [])` with exact distinguishing advantage
  `1 - (2 ^ (n + 2))⁻¹` at every `n` via `rowCollisionEnv`. This refutes only the canonical
  simulator `PointPermute.simWord (fun _ _ => [])`, not all simulators (`constZeroCircuit` leaks
  nothing about the garbler's input, so an alternative constant simulator achieves `0` advantage).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.constZeroCircuit`,
  `Cslib.Crypto.Protocols.MPC.Yao.constZeroParams`,
  `Cslib.Crypto.Protocols.MPC.Yao.gateZeroRowsEqual`,
  `Cslib.Crypto.Protocols.MPC.Yao.allFalseInput`,
  `Cslib.Crypto.Protocols.MPC.Yao.rowCollisionEnv`: `2`-input, `1`-gate constant-false
  conventional circuit and deterministic gate-table row-collision environment separating
  `PointPermute.scheme (fun _ _ => [])` from `PointPermute.simWord (fun _ _ => [])`.

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.indistinguishableWithin_oneSidedYao_garbler`,
  `Cslib.Crypto.Protocols.MPC.Yao.indistinguishableWithin_yao_garbler`: unconditional `0`-error
  ideal-OT-hybrid garbler security at `0 < n` for arbitrary `setup : ℕ → PMF (Yao.Params G)`.
* `Protocols.MPC.Yao.indistinguishableWithin_oneSidedYao_hybrid_pointPermute_of_reduction`,
  `Protocols.MPC.Yao.indistinguishableWithin_yao_hybrid_pointPermute_of_reduction`:
  ideal-OT-hybrid PRF-label step helpers for `PointPermute.scheme family`.
* `Protocols.MPC.Yao.indistinguishableWithin_oneSidedYao_hybrid_halfGates_of_reduction`,
  `Protocols.MPC.Yao.indistinguishableWithin_yao_hybrid_halfGates_of_reduction`:
  ideal-OT-hybrid CCR step helpers for `HalfGates.scheme hash`.
* `Cslib.Crypto.Protocols.MPC.Yao.succProbability_realGame_rowCollisionEnv_eq_one`,
  `Cslib.Crypto.Protocols.MPC.Yao.succProbability_idealGame_rowCollisionEnv_eq`,
  `Cslib.Crypto.Protocols.MPC.Yao.not_indistinguishableWithin_oneSidedYao_constZeroPRF_simWord`:
  exact real `1`, simulated `(2 ^ (n + 2))⁻¹`, and sharp `1 - (2 ^ (n + 2))⁻¹` concrete
  separation against `PointPermute.simWord (fun _ _ => [])`.

## References

* [Y. Lindell, B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009], ePrint 2004/175, §4.1–§4.2, Protocol 2 & Theorem 7.
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012],
  §3.4 and §7.1 (Fig. 16, Theorem 14).
* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015], §2 and §4.1 (Theorem 1).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib.Crypto Garbling Protocols.MPC Probability
open scoped NNReal ENNReal

section GarblerZeroError

/-- Concrete `0`-error security of `Yao.oneSidedFamily G` in the ideal `batchOTWorld` OT-hybrid
model (#6045) against static semi-honest garbler corruption (`I = {0}`), at every `0 < n` over
arbitrary `{Within}` and parameter distribution `setup : ℕ → PMF (Yao.Params G)` whenever `G` is
correct and uses `projectiveEncode`. -/
theorem indistinguishableWithin_oneSidedYao_garbler {Fn : Type} {G : Scheme Fn}
    {Resource : Type*} (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (setup : ℕ → PMF (Yao.Params G))
    {Within : ℕ → Resource → Environment (oneSidedFamily G) setup {0} → Prop} :
    Game.IndistinguishableWithin
      (fun Z n => (oneSidedFamily G).realGame
        (fun _ c => batchOTWorld c.evaluatorLen (List Bool)) setup {0} Z n)
      (fun Z n => (oneSidedFamily G).idealGame
        (fun _ c => oneSidedFunctionality G c) setup {0} (oneSidedGarblerSim G) Z n)
      (fun n r Z => 0 < n ∧ Within n r Z) (fun _ _ => 0) := by
  rintro n r Z ⟨hn, _⟩
  have heq : (oneSidedFamily G).realGame
        (fun _ c => batchOTWorld c.evaluatorLen (List Bool)) setup {0} Z n =
      (oneSidedFamily G).idealGame
        (fun _ c => oneSidedFunctionality G c) setup {0} (oneSidedGarblerSim G) Z n := by
    simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame,
      idealJoint_oneSidedGarblerSim hproj hcorrect hn]
  dsimp only
  rw [heq, Game.advantage_self]

/-- Concrete `0`-error security of `Yao.family G` in the ideal `batchOTWorld` OT-hybrid model
(#6045) against static semi-honest garbler corruption (`I = {0}`), at every `0 < n` over
arbitrary `{Within}` and parameter distribution `setup : ℕ → PMF (Yao.Params G)` whenever `G` is
correct and uses `projectiveEncode`. -/
theorem indistinguishableWithin_yao_garbler {Fn : Type} {G : Scheme Fn}
    {Resource : Type*} (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (setup : ℕ → PMF (Yao.Params G))
    {Within : ℕ → Resource → Environment (Yao.family G) setup {0} → Prop} :
    Game.IndistinguishableWithin
      (fun Z n => (Yao.family G).realGame
        (fun _ c => batchOTWorld c.evaluatorLen (List Bool)) setup {0} Z n)
      (fun Z n => (Yao.family G).idealGame
        (fun _ c => Yao.functionality G c) setup {0} (garblerSim G) Z n)
      (fun n r Z => 0 < n ∧ Within n r Z) (fun _ _ => 0) := by
  rintro n r Z ⟨hn, _⟩
  have heq : (Yao.family G).realGame
        (fun _ c => batchOTWorld c.evaluatorLen (List Bool)) setup {0} Z n =
      (Yao.family G).idealGame
        (fun _ c => Yao.functionality G c) setup {0} (garblerSim G) Z n := by
    simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame,
      idealJoint_garblerSim hproj hcorrect hn]
  dsimp only
  rw [heq, Game.advantage_self]

end GarblerZeroError

section EvaluatorConcreteTransfers

private theorem oneSidedEvaluatorToPrvSim_choose_mem_support {Fn : Type} {G : Scheme Fn}
    {samp : ℕ → ProbComp (Yao.Params G)}
    {Z : Environment (oneSidedFamily G) (fun n => ProbComp.eval (samp n)) {1}} {n : ℕ}
    {query : Garbling.Query Fn} {state : ReductionState G}
    (hmem :
      (query, state) ∈ (ProbComp.eval ((oneSidedEvaluatorToPrvSim samp Z n).choose ())).support) :
    ∃ c ∈ (ProbComp.eval (samp n)).support, query.fn = c.fn := by
  simp only [oneSidedEvaluatorToPrvSim, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
  obtain ⟨c, hc, hrest⟩ := hmem
  simp only [hc, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hrest
  obtain ⟨ch, _, hpair⟩ := hrest
  exact ⟨c, hc, congrArg Garbling.Query.fn (Prod.mk.inj hpair).1⟩

private theorem evaluatorToPrvSim_choose_mem_support {Fn : Type} {G : Scheme Fn}
    {samp : ℕ → ProbComp (Yao.Params G)}
    {Z : Environment (Yao.family G) (fun n => ProbComp.eval (samp n)) {1}} {n : ℕ}
    {query : Garbling.Query Fn} {state : ReductionState G}
    (hmem : (query, state) ∈ (ProbComp.eval ((evaluatorToPrvSim samp Z n).choose ())).support) :
    ∃ c ∈ (ProbComp.eval (samp n)).support, query.fn = c.fn := by
  simp only [evaluatorToPrvSim, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
  obtain ⟨c, hc, hrest⟩ := hmem
  simp only [hc, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hrest
  obtain ⟨ch, _, hpair⟩ := hrest
  exact ⟨c, hc, congrArg Garbling.Query.fn (Prod.mk.inj hpair).1⟩

private theorem pos_of_eight_mul_le_two_pow {n p : ℕ} (hp : 3 ≤ p) (hpow : 8 * p ≤ 2 ^ n) :
    0 < n :=
  Nat.pos_of_ne_zero fun h0 => by
    subst h0
    simp at hpow
    omega

private theorem evaluator_hybrid_pointPermute_core
    {family : List Bool → List Bool → List Bool}
    {samp : ℕ → ProbComp (Yao.Params (PointPermute.scheme family))} {P : ℕ → ℕ}
    {SrcRes TgtRes : Type*}
    {WithinSrc : ℕ → SrcRes → (ℕ → List Bool → FunctionOracleComp Unit Bool) → Prop}
    {ε : ℕ → SrcRes → ℝ≥0}
    (red : ℕ → PrvSimAdversary ValidCircuit (ReductionState (PointPermute.scheme family)))
    (realG idealG : ℕ → Game)
    (hadv : ∀ n, 0 < n → Game.advantage (realG n) (idealG n) =
      Experiment.advantage
        (Garbling.prvSimExperiment (PointPermute.scheme family) Garbling.phiTopo n
          (PointPermute.simWord family n) (red n) false)
        (Garbling.prvSimExperiment (PointPermute.scheme family) Garbling.phiTopo n
          (PointPermute.simWord family n) (red n) true))
    (hsupp : ∀ {n query state}, (query, state) ∈ (ProbComp.eval ((red n).choose ())).support →
      ∃ c ∈ (ProbComp.eval (samp n)).support, query.fn = c.fn)
    (hprf : ∀ n r A, WithinSrc n r A →
      PRF.advantage (PRF.label (PRF.atLevel family (n + 1)))
        ((labelCodec n).adapt (A n [])) ≤ ε n r)
    (mapRes : ℕ → TgtRes → SrcRes) {n : ℕ} {r : TgtRes} (hpow_n : 8 * P n ≤ 2 ^ n)
    (hred_nr : WithinSrc n (mapRes n r) (PointPermute.prvSimReduction family red P))
    (hP : ∀ n, 8 * P n ≤ 2 ^ n →
      ∀ c ∈ (ProbComp.eval (samp n)).support, c.fn.val.n + c.fn.val.q ≤ P n) :
    Game.advantage (realG n) (idealG n) ≤ Probability.dyadicSize (P n) * ε n (mapRes n r) := by
  obtain ⟨c₀, hc₀⟩ := PMF.support_nonempty (ProbComp.eval (samp n))
  have hc₀_le := hP n hpow_n c₀ hc₀
  have hn₀ : 2 ≤ c₀.fn.val.n := c₀.fn.property.two_le_n
  have hq₀ : 1 ≤ c₀.fn.val.q := c₀.fn.property.one_le_q
  have hn : 0 < n := pos_of_eight_mul_le_two_pow (by omega) hpow_n
  have hbound : ∀ query state,
      (query, state) ∈ (ProbComp.eval ((red n).choose ())).support →
        query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ P n := by
    intro query state hmem _
    obtain ⟨c, hc, hfn⟩ := hsupp hmem
    simpa [hfn] using hP n hpow_n c hc
  rw [hadv n hn, PointPermute.prvSimAdvantage_simWord_eq family _ P n hbound hpow_n]
  exact mul_le_mul_of_nonneg_left (hprf n (mapRes n r) _ hred_nr) zero_le

/-- Step in the ideal `batchOTWorld` oblivious-transfer hybrid model (#6045) against static
semi-honest evaluator corruption (`I = {1}`), **not** plain-model Theorem 7 of [LindellPinkas2009]
or Theorem 14 of [BellareHoangRogaway2012].

Transfers a concrete PRF-label advantage bound `ε` on `PointPermute.prvSimReduction` (via
resource map `mapRes` and reduction-membership premise `hred`) to
`oneSidedFamily (PointPermute.scheme family)` with factor `dyadicSize (P n)`, guarded per `n` by
`8 * P n ≤ 2 ^ n` (which implies `5 ≤ n`, hence `0 < n`, for any valid circuit). Computational
instantiations of `WithinSrc` / `WithinTgt` must enforce description-size bounds (#5285). -/
theorem indistinguishableWithin_oneSidedYao_hybrid_pointPermute_of_reduction
    {family : List Bool → List Bool → List Bool}
    {samp : ℕ → ProbComp (Yao.Params (PointPermute.scheme family))} {P : ℕ → ℕ}
    {SrcRes TgtRes : Type*}
    {WithinSrc : ℕ → SrcRes → (ℕ → List Bool → FunctionOracleComp Unit Bool) → Prop}
    {WithinTgt :
      ℕ → TgtRes → Environment (oneSidedFamily (PointPermute.scheme family))
        (fun k => ProbComp.eval (samp k)) {1} → Prop}
    {ε : ℕ → SrcRes → ℝ≥0}
    (hprf : ∀ n r A, WithinSrc n r A →
      PRF.advantage (PRF.label (PRF.atLevel family (n + 1)))
        ((labelCodec n).adapt (A n [])) ≤ ε n r)
    (mapRes : ℕ → TgtRes → SrcRes)
    (hred : ∀ n r Z, 8 * P n ≤ 2 ^ n → WithinTgt n r Z →
      WithinSrc n (mapRes n r)
        (PointPermute.prvSimReduction family (oneSidedEvaluatorToPrvSim samp Z) P))
    (hP : ∀ n, 8 * P n ≤ 2 ^ n →
      ∀ c ∈ (ProbComp.eval (samp n)).support, c.fn.val.n + c.fn.val.q ≤ P n) :
    Game.IndistinguishableWithin
      (fun Z n => (oneSidedFamily (PointPermute.scheme family)).realGame
        (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
        (fun k => ProbComp.eval (samp k)) {1} Z n)
      (fun Z n => (oneSidedFamily (PointPermute.scheme family)).idealGame
        (fun _ c => oneSidedFunctionality (PointPermute.scheme family) c)
        (fun k => ProbComp.eval (samp k)) {1}
        (oneSidedEvaluatorSim _ Garbling.phiTopo (PointPermute.simWord family)) Z n)
      (fun n r Z => 8 * P n ≤ 2 ^ n ∧ WithinTgt n r Z)
      (fun n r => Probability.dyadicSize (P n) * ε n (mapRes n r)) := by
  rintro n r Z ⟨hpow_n, hw⟩
  exact evaluator_hybrid_pointPermute_core (oneSidedEvaluatorToPrvSim samp Z) _ _
    (fun k hk => Yao.advantage_oneSidedEvaluator_eq rfl
      (PointPermute.scheme_isValid family).correct hk samp Z _ _)
    oneSidedEvaluatorToPrvSim_choose_mem_support
    hprf mapRes hpow_n (hred n r Z hpow_n hw) hP

/-- Step in the ideal `batchOTWorld` oblivious-transfer hybrid model (#6045) against static
semi-honest evaluator corruption (`I = {1}`), **not** plain-model Theorem 7 of [LindellPinkas2009]
or Theorem 14 of [BellareHoangRogaway2012].

Two-output `Yao.family (PointPermute.scheme family)` companion to
`indistinguishableWithin_oneSidedYao_hybrid_pointPermute_of_reduction`. Computational
instantiations of `WithinSrc` / `WithinTgt` must enforce description-size bounds (#5285). -/
theorem indistinguishableWithin_yao_hybrid_pointPermute_of_reduction
    {family : List Bool → List Bool → List Bool}
    {samp : ℕ → ProbComp (Yao.Params (PointPermute.scheme family))} {P : ℕ → ℕ}
    {SrcRes TgtRes : Type*}
    {WithinSrc : ℕ → SrcRes → (ℕ → List Bool → FunctionOracleComp Unit Bool) → Prop}
    {WithinTgt :
      ℕ → TgtRes → Environment (Yao.family (PointPermute.scheme family))
        (fun k => ProbComp.eval (samp k)) {1} → Prop}
    {ε : ℕ → SrcRes → ℝ≥0}
    (hprf : ∀ n r A, WithinSrc n r A →
      PRF.advantage (PRF.label (PRF.atLevel family (n + 1)))
        ((labelCodec n).adapt (A n [])) ≤ ε n r)
    (mapRes : ℕ → TgtRes → SrcRes)
    (hred : ∀ n r Z, 8 * P n ≤ 2 ^ n → WithinTgt n r Z →
      WithinSrc n (mapRes n r)
        (PointPermute.prvSimReduction family (evaluatorToPrvSim samp Z) P))
    (hP : ∀ n, 8 * P n ≤ 2 ^ n →
      ∀ c ∈ (ProbComp.eval (samp n)).support, c.fn.val.n + c.fn.val.q ≤ P n) :
    Game.IndistinguishableWithin
      (fun Z n => (Yao.family (PointPermute.scheme family)).realGame
        (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
        (fun k => ProbComp.eval (samp k)) {1} Z n)
      (fun Z n => (Yao.family (PointPermute.scheme family)).idealGame
        (fun _ c => Yao.functionality (PointPermute.scheme family) c)
        (fun k => ProbComp.eval (samp k)) {1}
        (evaluatorSim _ Garbling.phiTopo (PointPermute.simWord family)) Z n)
      (fun n r Z => 8 * P n ≤ 2 ^ n ∧ WithinTgt n r Z)
      (fun n r => Probability.dyadicSize (P n) * ε n (mapRes n r)) := by
  rintro n r Z ⟨hpow_n, hw⟩
  exact evaluator_hybrid_pointPermute_core (evaluatorToPrvSim samp Z) _ _
    (fun k hk => Yao.advantage_evaluator_eq rfl
      (PointPermute.scheme_isValid family).correct hk samp Z _ _)
    evaluatorToPrvSim_choose_mem_support
    hprf mapRes hpow_n (hred n r Z hpow_n hw) hP

private theorem evaluator_hybrid_halfGates_core
    {hash : List Bool → List Bool → List Bool}
    {samp : ℕ → ProbComp (Yao.Params (HalfGates.scheme hash))}
    {SrcRes TgtRes : Type*}
    {WithinSrc : ℕ → SrcRes → (ℕ → List Bool → FunctionOracleComp Unit Bool) → Prop}
    {ε : ℕ → SrcRes → ℝ≥0}
    (red : ℕ → PrvSimAdversary XorAndCircuit (ReductionState (HalfGates.scheme hash)))
    (realG idealG : ℕ → Game)
    (hadv : ∀ n, 0 < n → Game.advantage (realG n) (idealG n) =
      Experiment.advantage
        (Garbling.prvSimExperiment (HalfGates.scheme hash)
          (SideInfo.circ (HalfGates.scheme hash)) n (HalfGates.simWord hash n) (red n) false)
        (Garbling.prvSimExperiment (HalfGates.scheme hash)
          (SideInfo.circ (HalfGates.scheme hash)) n (HalfGates.simWord hash n) (red n) true))
    (hsupp : ∀ {n query state}, (query, state) ∈ (ProbComp.eval ((red n).choose ())).support →
      ∃ c ∈ (ProbComp.eval (samp n)).support, query.fn = c.fn)
    (hccr : ∀ n r A, WithinSrc n r A →
      (∀ k, CCR.IsTweakUnique ((CCR.codec k).adapt (A k []))) →
      CCR.advantage (CCR.atLevel hash n) CCR.offset CCR.offset
        ((CCR.codec n).adapt (A n [])) ≤ ε n r)
    (mapRes : ℕ → TgtRes → SrcRes) {n : ℕ} {r : TgtRes}
    (hq_n : ∀ c ∈ (ProbComp.eval (samp n)).support, 2 * c.fn.circuit.q ≤ 2 ^ n)
    (hred_nr : WithinSrc n (mapRes n r) (HalfGates.prvSimReduction hash red)) :
    Game.advantage (realG n) (idealG n) ≤ ε n (mapRes n r) := by
  obtain ⟨c₀, hc₀⟩ := PMF.support_nonempty (ProbComp.eval (samp n))
  have hq₀ := hq_n c₀ hc₀
  have hq₀_pos : 1 ≤ c₀.fn.circuit.q := c₀.fn.isValid.one_le_q
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    rw [Nat.pow_zero] at hq₀
    omega
  have hbound : ∀ query state,
      (query, state) ∈ (ProbComp.eval ((red n).choose ())).support →
        query.input.length = query.fn.circuit.n → 2 * query.fn.circuit.q ≤ 2 ^ n := by
    intro query state hmem _
    obtain ⟨c, hc, hfn⟩ := hsupp hmem
    simpa [hfn] using hq_n c hc
  rw [hadv n hn, HalfGates.prvSimAdvantage_simWord_eq hash _ n hbound]
  exact hccr n (mapRes n r) _ hred_nr (HalfGates.isTweakUnique_prvSimReduction hash red)

/-- Step in the ideal `batchOTWorld` oblivious-transfer hybrid model (#6045) against static
semi-honest evaluator corruption (`I = {1}`), **not** plain-model Theorem 7 of [LindellPinkas2009]
or Theorem 1 / §4.1 of [ZahurRosulekEvans2015].

Transfers a concrete CCR advantage bound `ε` on `HalfGates.prvSimReduction` (via resource map
`mapRes` and reduction-membership premise `hred`) to `oneSidedFamily (HalfGates.scheme hash)`
with loss `1`, guarded per `n` by `2 * c.fn.circuit.q ≤ 2 ^ n` over `c ∈ (samp n).support` (which
implies `0 < n` for any valid circuit). Computational instantiations of `WithinSrc` / `WithinTgt`
must enforce description-size bounds (#5285). -/
theorem indistinguishableWithin_oneSidedYao_hybrid_halfGates_of_reduction
    {hash : List Bool → List Bool → List Bool}
    {samp : ℕ → ProbComp (Yao.Params (HalfGates.scheme hash))}
    {SrcRes TgtRes : Type*}
    {WithinSrc : ℕ → SrcRes → (ℕ → List Bool → FunctionOracleComp Unit Bool) → Prop}
    {WithinTgt :
      ℕ → TgtRes → Environment (oneSidedFamily (HalfGates.scheme hash))
        (fun k => ProbComp.eval (samp k)) {1} → Prop}
    {ε : ℕ → SrcRes → ℝ≥0}
    (hccr : ∀ n r A, WithinSrc n r A →
      (∀ k, CCR.IsTweakUnique ((CCR.codec k).adapt (A k []))) →
      CCR.advantage (CCR.atLevel hash n) CCR.offset CCR.offset
        ((CCR.codec n).adapt (A n [])) ≤ ε n r)
    (mapRes : ℕ → TgtRes → SrcRes)
    (hred : ∀ n r Z, (∀ c ∈ (ProbComp.eval (samp n)).support, 2 * c.fn.circuit.q ≤ 2 ^ n) →
      WithinTgt n r Z →
      WithinSrc n (mapRes n r)
        (HalfGates.prvSimReduction hash (oneSidedEvaluatorToPrvSim samp Z))) :
    Game.IndistinguishableWithin
      (fun Z n => (oneSidedFamily (HalfGates.scheme hash)).realGame
        (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
        (fun k => ProbComp.eval (samp k)) {1} Z n)
      (fun Z n => (oneSidedFamily (HalfGates.scheme hash)).idealGame
        (fun _ c => oneSidedFunctionality (HalfGates.scheme hash) c)
        (fun k => ProbComp.eval (samp k)) {1}
        (oneSidedEvaluatorSim (HalfGates.scheme hash) (SideInfo.circ (HalfGates.scheme hash))
          (HalfGates.simWord hash)) Z n)
      (fun n r Z =>
        (∀ c ∈ (ProbComp.eval (samp n)).support, 2 * c.fn.circuit.q ≤ 2 ^ n) ∧ WithinTgt n r Z)
      (fun n r => ε n (mapRes n r)) := by
  rintro n r Z ⟨hq_n, hw⟩
  exact evaluator_hybrid_halfGates_core (oneSidedEvaluatorToPrvSim samp Z) _ _
    (fun k hk => Yao.advantage_oneSidedEvaluator_eq rfl (HalfGates.scheme_correct hash) hk
      samp Z _ _)
    oneSidedEvaluatorToPrvSim_choose_mem_support hccr mapRes hq_n (hred n r Z hq_n hw)

/-- Step in the ideal `batchOTWorld` oblivious-transfer hybrid model (#6045) against static
semi-honest evaluator corruption (`I = {1}`), **not** plain-model Theorem 7 of [LindellPinkas2009]
or Theorem 1 / §4.1 of [ZahurRosulekEvans2015].

Two-output `Yao.family (HalfGates.scheme hash)` companion to
`indistinguishableWithin_oneSidedYao_hybrid_halfGates_of_reduction`. Computational instantiations
of `WithinSrc` / `WithinTgt` must enforce description-size bounds (#5285). -/
theorem indistinguishableWithin_yao_hybrid_halfGates_of_reduction
    {hash : List Bool → List Bool → List Bool}
    {samp : ℕ → ProbComp (Yao.Params (HalfGates.scheme hash))}
    {SrcRes TgtRes : Type*}
    {WithinSrc : ℕ → SrcRes → (ℕ → List Bool → FunctionOracleComp Unit Bool) → Prop}
    {WithinTgt :
      ℕ → TgtRes → Environment (Yao.family (HalfGates.scheme hash))
        (fun k => ProbComp.eval (samp k)) {1} → Prop}
    {ε : ℕ → SrcRes → ℝ≥0}
    (hccr : ∀ n r A, WithinSrc n r A →
      (∀ k, CCR.IsTweakUnique ((CCR.codec k).adapt (A k []))) →
      CCR.advantage (CCR.atLevel hash n) CCR.offset CCR.offset
        ((CCR.codec n).adapt (A n [])) ≤ ε n r)
    (mapRes : ℕ → TgtRes → SrcRes)
    (hred : ∀ n r Z, (∀ c ∈ (ProbComp.eval (samp n)).support, 2 * c.fn.circuit.q ≤ 2 ^ n) →
      WithinTgt n r Z →
      WithinSrc n (mapRes n r)
        (HalfGates.prvSimReduction hash (evaluatorToPrvSim samp Z))) :
    Game.IndistinguishableWithin
      (fun Z n => (Yao.family (HalfGates.scheme hash)).realGame
        (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
        (fun k => ProbComp.eval (samp k)) {1} Z n)
      (fun Z n => (Yao.family (HalfGates.scheme hash)).idealGame
        (fun _ c => Yao.functionality (HalfGates.scheme hash) c)
        (fun k => ProbComp.eval (samp k)) {1}
        (evaluatorSim (HalfGates.scheme hash) (SideInfo.circ (HalfGates.scheme hash))
          (HalfGates.simWord hash)) Z n)
      (fun n r Z =>
        (∀ c ∈ (ProbComp.eval (samp n)).support, 2 * c.fn.circuit.q ≤ 2 ^ n) ∧ WithinTgt n r Z)
      (fun n r => ε n (mapRes n r)) := by
  rintro n r Z ⟨hq_n, hw⟩
  exact evaluator_hybrid_halfGates_core (evaluatorToPrvSim samp Z) _ _
    (fun k hk => Yao.advantage_evaluator_eq rfl (HalfGates.scheme_correct hash) hk samp Z _ _)
    evaluatorToPrvSim_choose_mem_support hccr mapRes hq_n (hred n r Z hq_n hw)

end EvaluatorConcreteTransfers

section SharpnessAndBreaks

/-- Valid `2`-input, `1`-output, `1`-gate constant-false conventional circuit. -/
@[expose] def constZeroCircuit : ValidCircuit where
  val :=
    { n := 2
      m := 1
      q := 1
      A := fun _ => 1
      B := fun _ => 2
      G := fun _ _ _ => false }
  property := by decide

/-- Constant public parameters for `constZeroCircuit` (`garblerLen = 1`). -/
@[expose] def constZeroParams (family : List Bool → List Bool → List Bool) :
    Yao.Params (PointPermute.scheme family) where
  fn := constZeroCircuit
  garblerLen := 1
  garblerLen_le := by change 1 ≤ constZeroCircuit.val.n; decide

/-- Extract rows `0` and `1` of gate `0` from the evaluator's garbled circuit `fn` at parameter
`k`, and test equality `row 0 == row 1`. -/
@[expose] def gateZeroRowsEqual (k : ℕ) (fn : List Bool) : Bool :=
  let body := (PointPermute.fnDecoder.decode fn).snd.drop (2 * PointPermute.wireWidth 2 1)
  decide (BitString.listRow (k + 2) 0 body = BitString.listRow (k + 2) 1 body)

/-- All-false input tuple for `oneSidedFamily (PointPermute.scheme family)`. -/
@[expose] def allFalseInput {family : List Bool → List Bool → List Bool}
    (c : Yao.Params (PointPermute.scheme family)) : (i : Fin 2) → Input c i
  | ⟨0, _⟩ => fun _ => false
  | ⟨1, _⟩ => fun _ => false

/-- Explicit deterministic distinguishing environment separating
`PointPermute.scheme (fun _ _ => [])` from the canonical simulator
`PointPermute.simWord (fun _ _ => [])` on `constZeroCircuit`, by testing `gateZeroRowsEqual`. -/
@[expose] def rowCollisionEnv (family : List Bool → List Bool → List Bool)
    {setup : ℕ → PMF (Yao.Params (PointPermute.scheme family))} :
    Environment (oneSidedFamily (PointPermute.scheme family)) setup {1} where
  choose _ c _ := pure ⟨allFalseInput c, []⟩
  guess k _ _ views :=
    pure (gateZeroRowsEqual k ((views.fst ⟨1, Finset.mem_singleton_self 1⟩).received.fst rfl).fn)

@[simp]
private theorem labelWord_constNil (k : ℕ) (key t : List Bool) :
    PointPermute.labelWord (fun _ _ => []) k key t = List.replicate (k + 2) false := by
  simp only [PointPermute.labelWord, List.nil_append, List.take_replicate,
    min_self, List.getD_nil, ← List.replicate_succ']

private theorem length_constZeroWires :
    (BitString.lowBits (PointPermute.wireWidth 2 1) 1 ++
      BitString.lowBits (PointPermute.wireWidth 2 1) 2).length =
      2 * PointPermute.wireWidth 2 1 := by
  simp [BitString.length_lowBits, two_mul]

private theorem rowWord_constZeroCircuit_constNil (k : ℕ) (coins : List Bool)
    (g : Fin constZeroCircuit.val.q) (i : ℕ) :
    PointPermute.rowWord (fun _ _ => []) k constZeroCircuit.val coins g i =
      PointPermute.labelOf k 3 coins 2 (PointPermute.permOf coins 2) := by
  have hg : g = ⟨0, by change 0 < 1; decide⟩ := Fin.ext (by
    have hlt : g.val < 1 := g.isLt
    change g.val = 0
    omega)
  subst hg
  simp only [PointPermute.rowWord, constZeroCircuit, add_zero, Bool.false_xor]
  rw [labelWord_constNil, labelWord_constNil]
  have hrep : List.zipWith xor (List.replicate (k + 2) false) (List.replicate (k + 2) false) =
      List.replicate (k + 2) false := by
    simp
  have hlen : (PointPermute.labelOf k 3 coins 2 (PointPermute.permOf coins 2)).length = k + 2 := by
    simp only [PointPermute.labelOf, PointPermute.keyOf, List.length_append,
      BitString.length_listRow, List.length_singleton]
  rw [hrep, ← hlen, BitString.zipWith_xor_replicate_false_right]

private theorem gateZeroRowsEqual_real (k : ℕ) (coins : List Bool) :
    gateZeroRowsEqual k
        ((PointPermute.scheme (fun _ _ => [])).gb k constZeroCircuit coins).fn =
      true := by
  dsimp only [PointPermute.scheme, PointPermute.fnWord, gateZeroRowsEqual]
  rw [decide_eq_true_eq, PointPermute.fnDecoder.decode_enc]
  set r := PointPermute.labelOf k 3 coins 2 (PointPermute.permOf coins 2)
  have hrow0 : ∀ (g : Fin constZeroCircuit.val.q) (i : ℕ),
      PointPermute.rowWord (fun _ _ => []) k constZeroCircuit.val coins g i = r :=
    fun g i => rowWord_constZeroCircuit_constNil k coins g i
  dsimp only [constZeroCircuit] at hrow0 ⊢
  have hrlen : r.length = k + 2 := by
    simp only [r, PointPermute.labelOf, PointPermute.keyOf, List.length_append,
      BitString.length_listRow, List.length_singleton]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, hrow0, List.append_assoc]
  rw [← List.append_assoc (BitString.lowBits (PointPermute.wireWidth 2 1) 1),
    List.drop_left' length_constZeroWires]
  simp only [BitString.listRow, Nat.zero_mul, Nat.one_mul, List.drop_zero,
    List.drop_left' hrlen, List.append_assoc, List.take_left' hrlen]

/-- Real-game success probability of `rowCollisionEnv` against constant-empty PRF
`PointPermute.scheme (fun _ _ => [])` is `1` at every `k`. -/
theorem succProbability_realGame_rowCollisionEnv_eq_one (k : ℕ) :
    Game.succProbability
      ((oneSidedFamily (PointPermute.scheme (fun _ _ => []))).realGame
        (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
        (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1}
        (rowCollisionEnv (fun _ _ => [])) k) = 1 := by
  have htrue :
      (oneSidedFamily (PointPermute.scheme (fun _ _ => []))).realGame
        (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
        (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1}
        (rowCollisionEnv (fun _ _ => [])) k = PMF.pure true := by
    simp only [ProtocolFamily.realGame, Yao.realJoint_oneSided_evaluator, rowCollisionEnv,
      Yao.oneSidedEvaluatorView, Yao.garblerMessage, singletonView, constZeroParams, pmf_norm,
      PMF.support_pure, Set.mem_singleton_iff, ↓reduceDIte, gateZeroRowsEqual_real, PMF.bind_const]
  rw [htrue, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

private theorem labelBits_injective {k : ℕ} :
    Function.Injective (labelBits (k := k)) := by
  intro a b h
  simp only [labelBits_apply] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact Prod.ext (List.ofFn_injective h1) (by simpa using h2)

private theorem gateZeroRowsEqual_viewWord (k : ℕ)
    (V : Garbling.View (ConventionalCircuit.toCircuit constZeroCircuit).topology
      (BitString (k + 1))) :
    gateZeroRowsEqual k (PointPermute.viewWord k _ V).fn =
      decide (V.table (PointPermute.rowOf _ ⟨0, by
          rw [ConventionalCircuit.size_toCircuit]; decide⟩ 0) =
        V.table (PointPermute.rowOf _ ⟨0, by
          rw [ConventionalCircuit.size_toCircuit]; decide⟩ 1)) := by
  let τ := (ConventionalCircuit.toCircuit constZeroCircuit).topology
  have hsz : (ConventionalCircuit.toCircuit constZeroCircuit).size = 1 :=
    ConventionalCircuit.size_toCircuit constZeroCircuit
  let g0 : Fin (ConventionalCircuit.toCircuit constZeroCircuit).size := ⟨0, by rw [hsz]; decide⟩
  have har : τ.arity g0 = 2 := ConventionalCircuit.arity_topology_toCircuit constZeroCircuit g0
  dsimp only [gateZeroRowsEqual, PointPermute.viewWord, PointPermute.encodeFn,
    PointPermute.encodeBody]
  rw [PointPermute.fnDecoder.decode_enc]
  dsimp only
  have hw : PointPermute.wireWidth constZeroCircuit.val.n
      (ConventionalCircuit.toCircuit constZeroCircuit).size = PointPermute.wireWidth 2 1 := by
    rw [hsz]; rfl
  have hsingle : (List.ofFn fun g : Fin (ConventionalCircuit.toCircuit constZeroCircuit).size =>
      (List.ofFn fun a => BitString.lowBits (PointPermute.wireWidth 2 1)
          ((τ.wires g a).toNat + 1)).flatten ++
        (List.ofFn fun i : Fin (2 ^ τ.arity g) =>
          labelBits (V.table (PointPermute.rowOf τ g i))).flatten).flatten =
      (List.ofFn fun a => BitString.lowBits (PointPermute.wireWidth 2 1)
          ((τ.wires g0 a).toNat + 1)).flatten ++
        (List.ofFn fun i : Fin (2 ^ τ.arity g0) =>
          labelBits (V.table (PointPermute.rowOf τ g0 i))).flatten := by
    rw [List.ofFn_congr hsz]
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    rfl
  have hwlen : (List.ofFn fun a : Fin (τ.arity g0) =>
      BitString.lowBits (PointPermute.wireWidth 2 1) ((τ.wires g0 a).toNat + 1)).flatten.length =
      2 * PointPermute.wireWidth 2 1 := by
    simp [BitString.length_lowBits, har, two_mul]
  rw [hw, hsingle, List.drop_left' hwlen]
  have hr0 := BitString.listRow_flatten_ofFn
    (fun i : Fin (2 ^ τ.arity g0) =>
      labelBits (V.table (PointPermute.rowOf τ g0 i)))
    (fun _ => length_labelBits _) ⟨0, by rw [har]; decide⟩
  have hr1 := BitString.listRow_flatten_ofFn
    (fun i : Fin (2 ^ τ.arity g0) =>
      labelBits (V.table (PointPermute.rowOf τ g0 i)))
    (fun _ => length_labelBits _) ⟨1, by rw [har]; decide⟩
  change decide (BitString.listRow (k + 2) 0 _ = BitString.listRow (k + 2) 1 _) = _
  rw [hr0, hr1]
  simp only [decide_eq_decide]
  exact labelBits_injective.eq_iff

/-- Simulated-game success probability of `rowCollisionEnv` against `PointPermute.simWord` is
exactly `(2 ^ (k + 2))⁻¹` for every `k`. -/
theorem succProbability_idealGame_rowCollisionEnv_eq (k : ℕ) :
    Game.succProbability
      ((oneSidedFamily (PointPermute.scheme (fun _ _ => []))).idealGame
        (fun _ c => oneSidedFunctionality (PointPermute.scheme (fun _ _ => [])) c)
        (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1}
        (oneSidedEvaluatorSim _ Garbling.phiTopo (PointPermute.simWord (fun _ _ => [])))
        (rowCollisionEnv (fun _ _ => [])) k) = (2 ^ (k + 2) : ℝ≥0)⁻¹ := by
  have hsetup : (fun _ : ℕ => PMF.pure (constZeroParams (fun _ _ => []))) =
      fun _ : ℕ => ProbComp.eval (pure (constZeroParams (fun _ _ => [])) : ProbComp _) :=
    funext fun _ => (ProbComp.eval_pure _).symm
  rw [hsetup, Yao.idealGame_oneSidedEvaluator_eq _ _ Garbling.phiTopo
    (PointPermute.simWord (fun _ _ => [])) k]
  simp only [prvSimExperiment, oneSidedEvaluatorToPrvSim, rowCollisionEnv, allFalseInput,
    constZeroParams, length_circuitInput, Bool.false_eq_true, ↓reduceIte,
    oneSidedViewOfPrvView, oneSidedEvaluatorView, singletonView, Option.getD_some, pmf_norm,
    PMF.support_pure, Set.mem_singleton_iff, ↓reduceDIte,
    PointPermute.eval_simWord, simulate, ProbComp.eval_uniform, gateZeroRowsEqual_viewWord]
  set τ := (ConventionalCircuit.toCircuit constZeroCircuit).topology
  let g0 : Fin (ConventionalCircuit.toCircuit constZeroCircuit).size :=
    ⟨0, by rw [ConventionalCircuit.size_toCircuit]; decide⟩
  have har : τ.arity g0 = 2 := ConventionalCircuit.arity_topology_toCircuit constZeroCircuit g0
  let r₀ := PointPermute.rowOf τ g0 0
  let r₁ := PointPermute.rowOf τ g0 1
  have hrne : r₀ ≠ r₁ := fun h => by
    have hidx := congrArg (fun r : Garbling.Row τ => PointPermute.rowIndex r.2) h
    simp only [r₀, r₁, PointPermute.rowOf] at hidx
    rw [PointPermute.rowIndex_testBit_of_eq_two har (by decide),
      PointPermute.rowIndex_testBit_of_eq_two har (by decide)] at hidx
    omega
  have hprfZero : ∀ x t,
      PRF.label (PRF.atLevel (fun _ _ => []) (k + 1)) x t = (0 : BitString (k + 1) × Bool) :=
    fun _ _ => Prod.ext
      (funext fun _ => by simp only [PRF.label, PRF.atLevel, BitString.ofList, List.getD_nil]; rfl)
      (by simp only [PRF.label, PRF.atLevel]; rfl)
  simp only [simulateWith, hprfZero, Finset.sum_const_zero, add_zero]
  have hinner (A : Cslib.Circuits.Wire constZeroCircuit.val.n
      (ConventionalCircuit.toCircuit constZeroCircuit).size → BitString (k + 1) × Bool) :
      ((PMF.uniformOfFintype (Garbling.Row τ → BitString (k + 1) × Bool)).bind fun R =>
        PMF.pure (decide
          ((if r₀.2 = fun a => (A (τ.wires r₀.1 a)).2 then A (.gate r₀.1) else R r₀) =
            if r₁.2 = fun a => (A (τ.wires r₁.1 a)).2 then A (.gate r₁.1) else R r₁))) true =
        (2 ^ (k + 2) : ℝ≥0∞)⁻¹ := by
    have hcard : (Fintype.card (BitString (k + 1) × Bool) : ℝ≥0∞) = 2 ^ (k + 2) := by
      simp [BitString, Fintype.card_prod, pow_succ]
    rw [← hcard]
    by_cases h0 : r₀.2 = fun a => (A (τ.wires r₀.1 a)).2
    · have h1 : r₁.2 ≠ fun a => (A (τ.wires r₁.1 a)).2 := fun h =>
        hrne (Sigma.ext rfl (heq_of_eq (h0.trans h.symm)))
      simp only [h0, h1, ↓reduceIte]
      exact Probability.PMF.eval_uniformOfFintype_pi_eq_const r₁ (A (.gate r₀.1))
    · by_cases h1 : r₁.2 = fun a => (A (τ.wires r₁.1 a)).2
      · simp only [h0, h1, ↓reduceIte]
        simpa only [eq_comm] using
          Probability.PMF.eval_uniformOfFintype_pi_eq_const r₀ (A (.gate r₁.1))
      · simp only [h0, h1, ↓reduceIte]
        exact Probability.PMF.eval_uniformOfFintype_pi_eq_pair hrne
  rw [Game.succProbability, PMF.bind_apply, tsum_congr fun A => congrArg (_ * ·) (hinner A),
    ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  ennreal_to_nnreal

/-- Concrete separation of degenerate constant-empty PRF point-and-permute garbling
`PointPermute.scheme (fun _ _ => [])` from the **canonical simulator**
`PointPermute.simWord (fun _ _ => [])`: at every `n`, `rowCollisionEnv` achieves exact
advantage `1 - (2 ^ (n + 2))⁻¹`, refuting `Game.IndistinguishableWithin` against
`PointPermute.simWord (fun _ _ => [])` over arbitrary `{Within}` (assuming
`hw : Within n r (rowCollisionEnv (fun _ _ => []))`) whenever `ε n r < 1 - (2 ^ (n + 2))⁻¹`.

This is a single-simulator separation, not a universal `∀ S` break: `constZeroCircuit` computes
constant `false`, so an alternative constant simulator achieves `0` advantage. -/
theorem not_indistinguishableWithin_oneSidedYao_constZeroPRF_simWord {Resource : Type*}
    {Within : ℕ → Resource →
      Environment (oneSidedFamily (PointPermute.scheme (fun _ _ => [])))
        (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1} → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (rowCollisionEnv (fun _ _ => [])))
    (hlt : ε n r < 1 - (2 ^ (n + 2) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun Z k => (oneSidedFamily (PointPermute.scheme (fun _ _ => []))).realGame
          (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
          (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1} Z k)
        (fun Z k => (oneSidedFamily (PointPermute.scheme (fun _ _ => []))).idealGame
          (fun _ c => oneSidedFunctionality (PointPermute.scheme (fun _ _ => [])) c)
          (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1}
          (oneSidedEvaluatorSim _ Garbling.phiTopo (PointPermute.simWord (fun _ _ => []))) Z k)
        Within ε := by
  intro hind
  have hreal := succProbability_realGame_rowCollisionEnv_eq_one n
  have hideal := succProbability_idealGame_rowCollisionEnv_eq n
  have hadv : Game.advantage
      ((oneSidedFamily (PointPermute.scheme (fun _ _ => []))).realGame
        (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
        (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1}
        (rowCollisionEnv (fun _ _ => [])) n)
      ((oneSidedFamily (PointPermute.scheme (fun _ _ => []))).idealGame
        (fun _ c => oneSidedFunctionality (PointPermute.scheme (fun _ _ => [])) c)
        (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1}
        (oneSidedEvaluatorSim _ Garbling.phiTopo (PointPermute.simWord (fun _ _ => [])))
        (rowCollisionEnv (fun _ _ => [])) n) = 1 - (2 ^ (n + 2) : ℝ≥0)⁻¹ := by
    rw [Game.advantage_eq_tsub_of_le (by
      rw [hreal, hideal, inv_le_one₀ (by positivity)]
      exact_mod_cast Nat.one_le_two_pow (n := n + 2)), hreal, hideal]
  exact not_lt_of_ge (hadv.symm.trans_le (hind n r _ hw)) hlt

end SharpnessAndBreaks

end Cslib.Crypto.Protocols.MPC.Yao
