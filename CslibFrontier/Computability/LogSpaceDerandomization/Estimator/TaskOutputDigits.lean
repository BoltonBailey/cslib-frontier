/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CallData
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputDigits
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.BinOutputDigits

/-!
# Task selection for the row output expression

The task kind selects a score, preparation, plain bin, copy bin, or correction
expression. All of these branches return a stream in the same port-value unit.
The auxiliary score used by the incoming gate retains its unit-interval scale.

## Main definitions

* `RowTaskData.outputExpr`: the row output expression of a stored task.

## Main results

* `RowTaskData.outputExpr_spec`: the expression computes the task's row function.
* `RetentionInputDigits.taskOutputDigits_value`: on the streams of a clamped row, its digits
  represent the row function of the task.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib Cslib.RowCompression Cslib.SignedDigitStream
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow

/-- Select the row expression using the stored task and fixed constants. -/
def RowTaskData.outputExpr {m : ℕ} (τ : RowTaskData m) (s c ζBits rounds : ℕ) :
    NumExpr RowOutputInput :=
  let score := NumExpr.mul (.const 1 (2 ^ c)) (unitRowExpr s .score)
  let prep := NumExpr.mul (.const 1 (2 ^ c)) (unitRowExpr s .preparation)
  let bin routing := rowDecoderExpr s ζBits
    (binEntryExpr s c rounds m (decide (τ.frame.a = 0)) routing)
  let corr := rowDecoderExpr s ζBits (correctionEntryExpr s c rounds)
  match τ.kind, τ.prep with
  | .score _, _ => score
  | _, true => prep
  | .bin, false => bin .unrouted
  | .copyBin j, false => bin (copyBinRouting τ.stage τ.frame.a (decide (j = 0)))
  | .pilotCorr _, false | .corr _, false => corr

/-- The concrete parameters run more than `2048` iterations. -/
private theorem concrete_k_gt : (2048 : ℝ) < concreteParams.k := by
  have h := concreteParams.div_θ_lt_k (by norm_num)
  rw [show concreteParams.L = 1 from concrete_L _ _,
    show concreteParams.θ = 1 / (128 * 16) from concrete_θ _ _] at h
  norm_num at h
  exact_mod_cast h

/-- A power of two room for the rounds bounds the entries. -/
private theorem entryCap_le_of_rounds {s : ℕ} (h : concreteParams.k + 2 ≤ 2 ^ s) :
    max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ s := by
  have hk := concrete_k_gt
  have h' : (concreteParams.k : ℝ) + 2 ≤ 2 ^ s := by exact_mod_cast h
  unfold entryCap
  exact max_le (by linarith) (by linarith)

/-- A power of two room for twice the atom cutoff is room for twice the entries. -/
private theorem entryCap_le_of_atomCap {c : ℕ}
    (h : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c) :
    2 * max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ c := by
  have hk := concrete_k_gt
  have hQ := concreteParams.le_Q concreteParams.toHierarchyParams.atomCap
  have hθ₂ := concreteParams.θ₂_lt
  have hk1 := le_max_left ((concreteParams.k : ℝ) + 1) concreteParams.θ₂
  unfold HierarchyParams.atomCap at hQ h
  unfold entryCap
  rw [max_eq_left (by linarith)]
  linarith

/-- The selected expression gives the task's row function on the final signals and rank.
The second-signal unit includes the exact dyadic sensitivity of the estimator. -/
theorem RowTaskData.outputExpr_spec {P : ℕ} (τ : RowTask P concreteParams)
    (p : EstimatorParams) (s c ζBits : ℕ) {a : RowOutputInput → ℝ}
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (ha : ∀ i, |a i| ≤ 1)
    (hrounds : concreteParams.k + 2 ≤ 2 ^ s)
    (hcQ : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c) :
    let expr := (ofTask τ).outputExpr s c ζBits concreteParams.k
    expr.Valid a ∧
      (2 : ℝ) ^ c * expr.eval a =
        taskFn p τ (2 ^ s * a .first) (2 ^ s * a .second) (2 ^ s * a .rank) := by
  let x := (2 : ℝ) ^ s * a .first
  let q := (2 : ℝ) ^ s * a .rank
  have hdecoded (entry : NumExpr RowOutputInput) (φ : ℝ → ℝ) h :=
    rowDecoderExpr_value s c ζBits hζ (entry := entry) φ h (ha .second) (ha .rank)
  have hunit (kind : UnitRowOutput) :
      let expr := NumExpr.mul (.const 1 (2 ^ c)) (unitRowExpr s kind)
      expr.Valid a ∧ (2 : ℝ) ^ c * expr.eval a = (unitRowExpr s kind).eval a := by
    obtain ⟨hv, -⟩ := unitRowExpr_spec s kind (ha .first) (ha .rank)
    refine ⟨⟨⟨one_le_pow₀ (by decide), by positivity⟩, hv⟩, ?_⟩
    simp only [NumExpr.eval, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ c ≠ 0), one_mul]
  have hscore : (unitRowExpr s .score).eval a = concreteParams.ϕ x * concreteParams.ρ q :=
    (unitRowExpr_spec s .score (ha .first) (ha .rank)).2
  have hprep : (unitRowExpr s .preparation).eval a =
      polynomialPrepCutoff4 concreteParams.θ x * concreteParams.ρ q :=
    (unitRowExpr_spec s .preparation (ha .first) (ha .rank)).2
  have hbin (symbol : Option (Fin (concreteParams.m + 1))) :=
    let routing := symbol.elim BinRouting.unrouted fun j =>
      copyBinRouting τ.stage τ.frame.a (decide (j = 0))
    let entry := binEntryExpr s c concreteParams.k concreteParams.m (decide (τ.frame.a = 0)) routing
    let route := symbol.elim (fun _ : ℝ => 1) (copyRoute concreteParams τ.stage)
    hdecoded entry (binFn concreteParams τ.frame.a route)
      (binEntryExpr_spec s c τ.stage τ.frame.a symbol (ha .first)
        (entryCap_le_of_rounds hrounds) (entryCap_le_of_atomCap hcQ))
  have hcorr := hdecoded (correctionEntryExpr s c concreteParams.k)
    concreteParams.toHierarchyParams.atomCutoff
    (correctionEntryExpr_spec s c (ha .first) hrounds hcQ)
  cases hk : τ.kind <;> cases hp : τ.prep <;>
    simp only [outputExpr, ofTask, RowFrameData.ofFrame, hk, hp, taskFn, RowTask.entryFn] <;>
    first
    | exact ⟨(hunit .score).1, (hunit .score).2.trans hscore⟩
    | exact ⟨(hunit .preparation).1, (hunit .preparation).2.trans hprep⟩
    | exact hbin none
    | exact hbin (some _)
    | exact hcorr

/-- The selected task's digit stream on the clamped row and its retained positions, a
normalised stream. Column gates and the table-budget guard are applied by the caller. Only the
default, the first signals of the listed positions and both signals of the queried position are
read. -/
theorem RetentionInputDigits.taskOutputDigits_value {ι : Type*} (x : RetentionInputDigits ι)
    {P : ℕ} (τ : RowTask P concreteParams) (p : EstimatorParams)
    (s c ζBits : ℕ) {mask : Finset ι} {z : ℝ} {w : ι → Fin 2 → ℝ}
    {pos : ℕ → Option ι} {K count : ℕ}
    (hlist : PosList mask z w count pos) (hK : 0 < K) (hz0 : 0 ≤ z)
    (hnorm : ∀ i < count, ∀ y, pos i = some y → streamVal (fun t => (x.entry y 0 t).val) ≤ 1)
    (hw : ∀ i < count, ∀ y, pos i = some y →
      (2 : ℝ) ^ s * streamVal (fun t => (x.entry y 0 t).val) = w y 0)
    (hzNorm : |streamVal (fun t => (x.oldDefault t).val)| ≤ 1)
    (hz : (2 : ℝ) ^ s * streamVal (fun t => (x.oldDefault t).val) = z)
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹)
    (hrounds : concreteParams.k + 2 ≤ 2 ^ s)
    (hcQ : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c)
    (y : ι) (hy : ∀ i, |streamVal (fun t => (x.entry y i t).val)| ≤ 1)
    (hy' : ∀ i, (2 : ℝ) ^ s * streamVal (fun t => (x.entry y i t).val) = w y i) :
    let expr := (RowTaskData.ofTask τ).outputExpr s c ζBits concreteParams.k
    |streamVal (fun t => (x.rowOutputDigits expr pos K count (some y) t).val)| ≤ 1 ∧
      (2 : ℝ) ^ c * streamVal (fun t => (x.rowOutputDigits expr pos K count (some y) t).val) =
        taskFn p τ (w y 0) (w y 1) (firstRank mask K z w) := by
  intro expr
  obtain ⟨hrNorm, hr⟩ :=
    x.finalRankDigits_spec hlist hK (by positivity) hz0 hnorm hw hzNorm hz
  let a i := streamVal fun t => (x.rowOutputOperand pos K count (some y) i t).val
  have ha (i : RowOutputInput) : |a i| ≤ 1 := by
    cases i
    · exact hy 0
    · exact hy 1
    · exact hrNorm
  obtain ⟨hvalid, hval⟩ := RowTaskData.outputExpr_spec τ p s c ζBits hζ ha hrounds hcQ
  unfold RetentionInputDigits.rowOutputDigits
  rw [NumExpr.streamVal_digits _ hvalid]
  refine ⟨NumExpr.abs_eval_le_one hvalid, ?_⟩
  rw [hval, show (2 : ℝ) ^ s * a .first = _ from hy' 0,
    show (2 : ℝ) ^ s * a .second = _ from hy' 1, show (2 : ℝ) ^ s * a .rank = _ from hr]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
