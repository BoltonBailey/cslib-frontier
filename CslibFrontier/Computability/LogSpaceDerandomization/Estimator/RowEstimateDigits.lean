/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CallData
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedTable
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.ScoreRank
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedPorts
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.PortDigits
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumFunctions

/-!
# Guarded row estimates

The output request checks the table budget and, for masked tasks, tests the terminal usage mask.
A rejected request gives zero without reading any operand. A narrow task multiplies its row
output by the incoming gate and the terminal multiplier, in the row output unit.

The incoming gate is the incoming cutoff of the rank of the auxiliary scores of a column, which
is computed from saturated counts of the rounded scores. The terminal multiplier reads the
terminal detectors of the row at the previous budget.

## Main definitions

* `RowCallData.terminalDetectorCall`: the terminal detector read by the multiplier of a row.
* `RowCallData.columnMultiplierDigits`: the digits of the terminal multiplier.
* `columnGateFromRankDigits`: the digits of the incoming cutoff of a rank.
* `RowTaskData.estimateRequest`: the guarded output request of a stored task.
* `rowEstimateDigit`: the digit of a row estimate from its operands.

## Main results

* `RowCallData.columnMultiplierDigits_value`: the multiplier digits represent the multiplier.
* `taskGateDigits_value`: the gate digits from saturated counts represent the incoming gate.
* `RowTaskData.estimateRequest_ofTask`: the stored request selects the branch of the estimator.
* `rowEstimateDigit_value`: the digits represent the row estimate.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams Finset NormalizedMoments

/-! ### The terminal multiplier -/

/-- Use the terminal of the row and its preceding table budget. -/
@[expose] def RowCallData.terminalDetectorCall {m : ℕ} (r : RowCallData m) (i : ℕ) :
    VecCallData where
  task := ⟨r.task.frame.terminal, r.task.stage, r.task.frame.st, r.task.stage, .detector i⟩
  clock := r.clock - 1
  environment := r.environment

/-- The stored terminal request represents the detector at the row's terminal. -/
theorem RowCallData.terminalDetectorCall_ofTask
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ}
    (τ : RowTask P HP) (clock port i : ℕ) (σ : Environment P 3) :
    (⟨.ofTask τ, clock, ofEnv σ, port⟩ : RowCallData HP.m).terminalDetectorCall i =
      ⟨.ofTask (terminalDetector τ.frame τ.stage i), clock - 1, ofEnv σ⟩ := by
  simp only [terminalDetectorCall, VecTaskData.ofTask, terminalDetector, RowTaskData.ofTask,
    RowFrameData.ofFrame]

/-- The active detector prefix of the column multiplier. -/
def RowTaskData.multiplierCount {m : ℕ} (τ : RowTaskData m) (rounds : ℕ) : Option ℕ :=
  if τ.prep then none else
    match τ.kind with
    | .pilotCorr i => some (i + 1)
    | .corr _ => some rounds
    | _ => none

/-- The stored task chooses the same detector prefix as its semantic task. -/
theorem RowTaskData.multiplierCount_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} (τ : RowTask P HP) :
    (ofTask τ).multiplierCount HP.k = if τ.prep then none else τ.detectors := by
  cases hk : τ.kind <;> cases hp : τ.prep <;>
    simp [multiplierCount, ofTask, hk, hp, RowTask.detectors]

/-- The arithmetic expression for the multiplier at the terminal cursor. -/
@[expose] def columnMultiplierExpr : Option ℕ → NumExpr (Option ℕ)
  | none => .const 1 1
  | some n => exprγ 0 (detectorMaxExpr n)

/-- The multiplier is plain, with the detector leaves below the count. -/
theorem plain_columnMultiplierExpr (n : Option ℕ) :
    (columnMultiplierExpr n).Plain fun o => ∃ k l, n = some k ∧ l < k ∧ o = some l := by
  cases n with
  | none => trivial
  | some n =>
    exact (plain_exprϕ_exprρ_exprγ_exprκ 0 (plain_detectorMaxExpr n)).2.2.1.mono
      fun o ⟨l, hl, ho⟩ => ⟨n, l, rfl, hl, ho⟩

/-- Read the detector digits at the terminal, or return the stream of one when no detector
calls are needed. -/
@[expose] def RowCallData.columnMultiplierDigits {m : ℕ} (r : RowCallData m)
    (rounds : ℕ) (read : VecCallData → ℕ → Dig) (t : ℕ) : Dig :=
  let expr := columnMultiplierExpr (r.task.multiplierCount rounds)
  expr.digits (fun i => i.elim (fun _ => zeroDig) fun i => read (r.terminalDetectorCall i)) t

/-- The multiplier reads only the terminal detector calls of the row. -/
theorem RowCallData.columnMultiplierDigits_congr {m : ℕ} (r : RowCallData m) (rounds : ℕ)
    {read read' : VecCallData → ℕ → Dig}
    (h : ∀ i, read (r.terminalDetectorCall i) = read' (r.terminalDetectorCall i)) :
    r.columnMultiplierDigits rounds read = r.columnMultiplierDigits rounds read' := by
  funext t
  simp only [columnMultiplierDigits, h]

/-- The terminal detector streams yield the task multiplier. Detector values are requested
only for the chosen active prefix, at the preceding budget. -/
theorem RowCallData.columnMultiplierDigits_value {P : ℕ} [Fact P.Prime]
    {E : ℕ → Estimates P concreteParams} (τ : RowTask P concreteParams)
    (M port : ℕ) (σ : Environment P 3) (y : ZMod P) (read : VecCallData → ℕ → Dig)
    (hE : (E (M - 1)).Shaped) :
    let r : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, port⟩
    (∀ n, r.task.multiplierCount concreteParams.k = some n → ∀ i < n,
      (streamVal fun t => (read (r.terminalDetectorCall i) t).val) =
        (E (M - 1)).vec (terminalDetector τ.frame τ.stage i) σ y) →
    (streamVal fun t => (r.columnMultiplierDigits concreteParams.k read t).val) =
      taskMult E M τ σ y := by
  intro r hread
  let f (i : Option ℕ) : ℕ → Dig :=
    i.elim (fun _ => zeroDig) fun i => read (r.terminalDetectorCall i)
  let a i := streamVal fun t => (f i t).val
  let n := r.task.multiplierCount concreteParams.k
  have hn : n = if τ.prep then none else τ.detectors := RowTaskData.multiplierCount_ofTask τ
  have ht : taskMult E M τ σ y =
      n.elim 1 (fun k => concreteParams.γ
        (maxVec (fun i => (E (M - 1)).vec (terminalDetector τ.frame τ.stage i)) k σ y)) := by
    rw [hn, taskMult]
    cases τ.prep <;> cases τ.detectors <;> rfl
  change (streamVal fun t => ((columnMultiplierExpr n).digits f t).val) = _
  rw [ht]
  cases h : n with
  | none =>
    have hv : (columnMultiplierExpr none).Valid a := ⟨le_rfl, by decide⟩
    rw [NumExpr.streamVal_digits _ hv]
    norm_num [columnMultiplierExpr, NumExpr.eval]
  | some k =>
    have hdet (i : ℕ) (hi : i < k) : a (some i) =
        (E (M - 1)).vec (terminalDetector τ.frame τ.stage i) σ y ∧ |a (some i)| ≤ 1 := by
      have he := hread k h i hi
      have hv := hE.vec (terminalDetector τ.frame τ.stage i) σ y
      change a (some i) = _ at he
      refine ⟨he, ?_⟩
      rw [he, abs_of_nonneg hv.1]
      exact hv.2
    obtain ⟨hm, hmVal⟩ := detectorMaxExpr_spec
      (fun i => (E (M - 1)).vec (terminalDetector τ.frame τ.stage i)) σ y k hdet
    obtain ⟨hv, hvVal⟩ := exprγ_spec 0 hm
    change (streamVal fun t =>
      ((exprγ 0 (detectorMaxExpr k)).digits f t).val) = _
    rw [NumExpr.streamVal_digits _ hv]
    change (exprγ 0 (detectorMaxExpr k)).eval a = _
    rw [hvVal, hmVal, pow_zero, one_mul, Option.elim_some]

/-! ### The incoming gate -/

/-- The gate applied to a rank in the unit interval. -/
@[expose] def columnGateExpr : NumExpr Unit := .coSwitch (1 / 128) (1 / 64) 0 (.leaf ())

/-- The gate is plain. -/
theorem plain_columnGateExpr : columnGateExpr.Plain fun _ => True :=
  NumExpr.plain_coSwitch _ _ _ trivial

private theorem columnGateExpr_spec {a : Unit → ℝ} (ha : |a ()| ≤ 1) :
    columnGateExpr.Valid a ∧ columnGateExpr.eval a = concreteParams.incomingCutoff (a ()) := by
  have hv : (NumExpr.leaf ()).Valid a := ha
  refine ⟨NumExpr.valid_coSwitch hv (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [columnGateExpr, NumExpr.eval_coSwitch (by norm_num), incomingCutoff,
    concreteParams.τ₀_eq, concreteParams.τ₁_eq]
  norm_num [NumExpr.eval]

/-- Apply the incoming cutoff to a normalized column rank stream. -/
@[expose] def columnGateFromRankDigits (rank : ℕ → Dig) (t : ℕ) : Dig :=
  columnGateExpr.digits (fun _ => rank) t

private theorem columnGateFromRankDigits_value (rank : ℕ → Dig) {z : ℝ} (hz : |z| ≤ 1)
    (hval : (streamVal fun t => (rank t).val) = z) :
    (streamVal fun t => (columnGateFromRankDigits rank t).val) =
      concreteParams.incomingCutoff z := by
  have hnorm : |streamVal fun t => (rank t).val| ≤ 1 := hval.symm ▸ hz
  obtain ⟨hvalid, hcut⟩ := columnGateExpr_spec (a := fun _ =>
    streamVal fun t => (rank t).val) hnorm
  unfold columnGateFromRankDigits
  rw [NumExpr.streamVal_digits _ hvalid, hcut, hval]

open Classical in
/-- The task's incoming gate uses saturated counts of rounded auxiliary scores before the gate
is applied. The score streams evaluate the clamped rows. -/
theorem taskGateDigits_value {P : ℕ} [Fact P.Prime] {B : HierarchyBase concreteParams}
    {E : ℕ → Estimates P concreteParams} (p : EstimatorParams) (M b : ℕ)
    (τ : RowTask P concreteParams) (σ : Environment P 3) (y : ZMod P)
    (hb : concreteParams.θ + 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ b) (hζ0 : 0 ≤ p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (E m).Shaped)
    (count : ℕ → ℕ → ℕ) (read : ZMod P → ℕ → Dig) :
    let score x := taskClamped p B E M b τ
      (fun v _ r => polynomialAuxCutoff4 concreteParams.θ v r) σ x y
    let sources : Finset (ZMod P) := {x | τ.frame.X (copyBase P concreteParams) σ x}
    (∀ t q, 0 < q → q ≤ 2 ^ t →
      count t q = min (concreteParams.incomingCap) #{x ∈ sources | scoreWord (read x) t = q}) →
    (∀ x ∈ sources, (streamVal fun t => (read x t).val) = score x) →
    (streamVal fun t =>
      (columnGateFromRankDigits (scoreBucketRankDigit count (concreteParams.incomingCap)) t).val) =
      taskGate p B E M τ σ y := by
  intro score sources hcount hread
  rw [taskGate, taskAuxClamped_eq p M b τ hb hζ0 hζ1 hE, columnGate]
  have hs x : score x ≤ 1 := polynomialAuxCutoff4_le_one _ _ _
  have hval := streamVal_scoreBucketRankDigit sources read concreteParams.incomingCap_pos count
    hcount
    (fun x hx => (hread x hx).trans_le (hs x))
  rw [Finset.kthLargest_congr hread] at hval
  refine columnGateFromRankDigits_value _ ?_ hval
  rw [abs_of_nonneg Finset.kthLargest_nonneg]
  exact Finset.kthLargest_le (by norm_num) fun x _ => hs x

/-! ### The guarded estimate -/

namespace RowTaskData

private def rank {m : ℕ} (τ : RowTaskData m) (rounds : ℕ) : ℕ :=
  1 + stageLag rounds * τ.stage + τ.kind.depth rounds + if τ.prep then 0 else 1

/-- Test whether the stored task fits the estimator's budget at its rank and frame. -/
private def isOpen {m : ℕ} (τ : RowTaskData m) (rounds A M : ℕ) : Bool :=
  decide (Open A M (τ.rank rounds) τ.frame.a τ.frame.u)

private def scoreKind {m : ℕ} : RowKind (Fin (m + 1)) → Bool
  | .score _ => true
  | _ => false

/-- Select the output at the requested place. The branches of a present request are the row
alone (false) and the narrow product (true). The empty request returns a zero digit. -/
def estimateRequest {m : ℕ} (τ : RowTaskData m) (P rounds A M : ℕ) (σ : EnvData 3)
    (y place : ℕ) : Option (Bool × ℕ) :=
  if τ.isOpen rounds A M &&
      (τ.prep || scoreKind τ.kind || τ.frame.terminalFits P m τ.frame.t [] σ y) then
    some (τ.kind.isCorrection, place)
  else none

open Classical in
/-- The stored budget and usage checks select the semantic row branch, including the gate of a
narrow preparation. -/
theorem estimateRequest_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (τ : RowTask P HP) (A M : ℕ) (σ : Environment P 3) (y : ZMod P)
    (t : ℕ) :
    (ofTask τ).estimateRequest P HP.k A M (ofEnv σ) y.val t =
      if Open A M τ.rank τ.frame.a τ.frame.u ∧
          ¬(τ.masked = true ∧ ¬τ.frame.Y (copyBase P HP) τ.frame.t σ y) then
        some (τ.detectors.isSome, t)
      else none := by
  have hfit : (RowFrameData.ofFrame τ.frame).terminalFits P HP.m τ.frame.t [] (ofEnv σ) y.val =
      true ↔ τ.frame.Y (copyBase P HP) τ.frame.t σ y := by
    rw [RowFrameData.terminalFits_ofFrame (HP := HP)]
    simp [RowFrame.TerminalFits, ChannelFits]
  have hguard : (τ.prep || scoreKind τ.kind ||
      (RowFrameData.ofFrame τ.frame).terminalFits P HP.m τ.frame.t [] (ofEnv σ) y.val) = true ↔
      ¬(τ.masked = true ∧ ¬τ.frame.Y (copyBase P HP) τ.frame.t σ y) := by
    rw [Bool.or_eq_true, hfit]
    cases hk : τ.kind <;> cases hp : τ.prep <;>
      simp [RowTask.masked, RowKind.masked, scoreKind, hk, hp]
  unfold estimateRequest
  change (if decide (Open A M τ.rank τ.frame.a τ.frame.u) &&
    (τ.prep || scoreKind τ.kind ||
      (RowFrameData.ofFrame τ.frame).terminalFits P HP.m τ.frame.t [] (ofEnv σ) y.val) then
        some (τ.kind.isCorrection, t) else none) = _
  simp only [Bool.and_eq_true, decide_eq_true_eq, hguard, RowTask.detectors_isSome]

end RowTaskData

/-- The operands of a narrow row's output. -/
inductive NarrowOutputInput
  | row
  | gate
  | multiplier
  deriving Fintype

/-- Multiply the row stream by the two column factors at the terminal. -/
private def narrowOutputExpr : NumExpr NarrowOutputInput :=
  .mul (.leaf .row) (.mul (.leaf .gate) (.leaf .multiplier))

/-- The row estimate stream in the row output unit. -/
def rowEstimateDigit (request : Option (Bool × ℕ))
    (read : NarrowOutputInput → ℕ → Dig) : Dig :=
  match request with
  | none => zeroDig
  | some (false, t) => read .row t
  | some (true, t) => narrowOutputExpr.digits read t

/-- A rejected request returns the zero digit without reading any operand. -/
theorem rowEstimateDigit_none (read : NarrowOutputInput → ℕ → Dig) :
    rowEstimateDigit none read = zeroDig := by
  rfl

open Classical in
/-- Given the selected branch's operand streams, the dispatched digits represent the row estimate.
Disabled rows require no correctness hypotheses on the operands. -/
theorem rowEstimateDigit_value {P : ℕ} [Fact P.Prime] {B : HierarchyBase concreteParams}
    {E : ℕ → Estimates P concreteParams} (p : EstimatorParams) (τ : RowTask P concreteParams)
    (M c : ℕ) (σ : Environment P 3) (x y : ZMod P) (read : NarrowOutputInput → ℕ → Dig) :
    let enabled := Open p.A M τ.rank τ.frame.a τ.frame.u ∧
      ¬(τ.masked = true ∧ ¬τ.frame.Y (copyBase P concreteParams) τ.frame.t σ y)
    (enabled → (2 : ℝ) ^ c * streamVal (fun t => (read .row t).val) =
      taskTable p B E M τ (taskFn p τ) σ x y) →
    (enabled → τ.detectors.isSome → |streamVal (fun t => (read .row t).val)| ≤ 1) →
    (enabled → τ.detectors.isSome →
      (streamVal fun t => (read .gate t).val) = taskGate p B E M τ σ y) →
    (enabled → τ.detectors.isSome →
      (streamVal fun t => (read .multiplier t).val) = taskMult E M τ σ y) →
    (2 : ℝ) ^ c * streamVal (fun t =>
      (rowEstimateDigit ((RowTaskData.ofTask τ).estimateRequest P concreteParams.k p.A M
        (ofEnv σ) y.val t) read).val) = rowEst p B E M τ σ x y := by
  intro enabled hrow hnorm hgate hmult
  simp only [RowTaskData.estimateRequest_ofTask]
  unfold rowEst
  by_cases hopen : Open p.A M τ.rank τ.frame.a τ.frame.u
  · rw [ite_eq_left hopen]
    by_cases hmask : τ.masked = true ∧ ¬τ.frame.Y (copyBase P concreteParams) τ.frame.t σ y
    · simp [hopen, hmask, preTable_eq, rowEstimateDigit, streamVal, zeroDig]
    have he : enabled := ⟨hopen, hmask⟩
    simp only [hopen, hmask, not_false_eq_true, and_self, ↓reduceIte, preTable_eq]
    by_cases hn : τ.detectors.isSome
    · simp only [hn, ↓reduceIte, rowEstimateDigit]
      have hg : taskGate p B E M τ σ y ∈ Set.Icc (0 : ℝ) 1 := incoming_mem _
      have hm := taskMult_mem E M τ σ y
      have hv : narrowOutputExpr.Valid (fun i => streamVal fun t => (read i t).val) := by
        change |streamVal (fun t => (read .row t).val)| ≤ 1 ∧
          |streamVal (fun t => (read .gate t).val)| ≤ 1 ∧
          |streamVal (fun t => (read .multiplier t).val)| ≤ 1
        rw [hgate he hn, hmult he hn, abs_of_nonneg hg.1, abs_of_nonneg hm.1]
        exact ⟨hnorm he hn, hg.2, hm.2⟩
      change (2 : ℝ) ^ c * (streamVal fun t =>
        (narrowOutputExpr.digits read t).val) = _
      rw [NumExpr.streamVal_digits _ hv]
      change (2 : ℝ) ^ c * ((streamVal fun t => (read .row t).val) *
        ((streamVal fun t => (read .gate t).val) *
          (streamVal fun t => (read .multiplier t).val))) = _
      rw [← mul_assoc, hrow he, hgate he hn, hmult he hn]
    · have hfalse := Bool.eq_false_iff.mpr hn
      simpa only [hfalse, Bool.false_eq_true, ↓reduceIte, rowEstimateDigit, mul_one] using hrow he
  · simp [hopen, rowEstimateDigit, streamVal, zeroDig]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
