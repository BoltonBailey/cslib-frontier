/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Estimates
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorWalkTerms
import Mathlib.Data.Nat.Size

/-!
# Guarded vector estimate digits

The increments of the groups of a vector prefix have different scales. Each is delayed to the
common scale of the prefix, and the delayed groups are summed by `sumDigits`: a balanced tree of
averages, of depth `Nat.log2` of the number of groups, whose every node is normalized because the
common scale leaves room for the total. Restoring the scale of the prefix and of the lines and
clamping to `[0, 1]` gives the vector estimate.

The guarded request of a stored vector task selects the base reward, the clamped prefix, or zero.
The prefix of a detector has one line, and that of a reward has a line for each pair of a branch
and a copy symbol.

## Main definitions

* `vecPrefixScale`, `vecPrefixDelay`: the common scale of the groups, and the delay of a group.
* `VecCallData.prefixOperand`, `VecCallData.prefixDigits`: the digits of a group in the common
  scale, and of the prefix.
* `vectorClampDigit`, `VecCallData.estimateDigits`: the digits of a rescaled and clamped stream,
  and of the clamped prefix.
* `VecTaskData.estimateRequest`: the guarded request of a stored vector task.
* `VecKind.numberOfLines`, `VecKind.lineAt`: the lines of a vector, by numbers.
* `VecCallData.vectorEstimateDigit`: the digits of a vector call.

## Main results

* `VecTaskData.estimateRequest_ofTask`: the stored request selects the branch of the estimator.
* `vectorEstimateDigit_value`: the digits of a vector call represent the vector estimate.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression Cslib.SignedDigitStream
open Finset Cslib.LogSpaceDerandomization.FourthRootHierarchyParams NormalizedMoments
open scoped BigOperators

/-! ### The prefix -/

/-- The common scale of the groups of a prefix at budget `M`, for `lines` normalized lines. -/
@[expose] def vecPrefixScale (lines M : ℕ) : ℕ :=
  (groups M * (2 * lines * (M + 1))).size

/-- The delay that puts a group of slack `d` in the common scale of the prefix. -/
@[expose] def vecPrefixDelay (lines M d : ℕ) : ℕ :=
  vecPrefixScale lines M - vecGroupScale lines d

/-- The digits of the increment of the group `j` of the vector call `a`, in the common scale. -/
@[expose] def VecCallData.prefixOperand (a : VecCallData) (P m lines walk x j : ℕ)
    (read : ℕ → VecCallData → ℕ → Dig) : ℕ → Dig :=
  let d := dyadicSlack (groups a.clock) j
  delayDigits (vecPrefixDelay lines a.clock d) (a.groupDigits P m lines walk d x read)

/-- The digits of the prefix of the vector call `a` at slack one, in the common scale: the sum of
the operands of its groups, by a halving tree of depth `Nat.log2` of their number. -/
@[expose] def VecCallData.prefixDigits (a : VecCallData) (P m lines walk x : ℕ)
    (read : ℕ → VecCallData → ℕ → Dig) : ℕ → Dig :=
  let g := groups a.clock
  sumDigits g g.log2 (a.prefixOperand P m lines walk x · read)

private theorem scale_group_le (lines M j : ℕ) :
    vecGroupScale lines (dyadicSlack (groups M) j) ≤ vecPrefixScale lines M := by
  apply Nat.size_le_size
  calc
    2 * lines * dyadicSlack (groups M) j ≤ 2 * lines * (M + 1) :=
      Nat.mul_le_mul_left _ (dyadicSlack_groups_le M j)
    _ = 1 * (2 * lines * (M + 1)) := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by simp [groups])

open Classical in
private theorem prefixDigits_spec {P L : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M walk : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ)
    (read : ℕ → VecCallData → ℕ → Dig)
    (hread : ∀ (i : Fin L) b, b < M → ∀ env,
      (streamVal fun t => (read i ⟨.ofTask v, b, ofEnv env⟩ t).val) = Z i b env x)
    (hZ : ∀ i m env, m < M → |Z i m env x| ≤ 1) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    (2 : ℝ) ^ vecPrefixScale L M * streamVal
        (fun t => (a.prefixDigits P HP.m L walk x.val read t).val) =
      slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ
        (fun _ => 0) (fun i b => vecTable (Z i b)) 1 σ x 0 := by
  intro a
  let R : ℝ := 2 ^ vecPrefixScale L M
  have hR : 0 < R := by positivity
  let f j := a.prefixOperand P HP.m L walk x.val j read
  let atSlack δ := slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ
    (fun _ => 0) (fun i b => vecTable (Z i b)) δ σ x 0
  let increment j := atSlack (dyadicSlack (groups M) j) - atSlack (2 * dyadicSlack (groups M) j)
  have hf (j : ℕ) : R * streamVal (fun t => (f j t).val) = increment j := by
    let d := dyadicSlack (groups M) j
    let s := vecGroupScale L d
    let e := vecPrefixDelay L M d
    have hu : (2 : ℝ) ^ (e + s) = R := by
      change (2 : ℝ) ^ (vecPrefixDelay L M d + s) = R
      rw [vecPrefixDelay, Nat.sub_add_cancel (scale_group_le L M j)]
    change R * streamVal (fun t =>
      (delayDigits e (a.groupDigits P HP.m L walk d x.val read) t).val) = _
    rw [streamVal_delayDigits, ← hu, pow_add, mul_comm ((2 : ℝ) ^ e), mul_assoc,
      ← mul_assoc ((2 : ℝ) ^ e), mul_inv_cancel₀ (by positivity), one_mul]
    exact groupDigits_spec (HP := HP) v M walk d σ x Z read (fun i b env hb =>
      hread i b ((Nat.lt_add_of_pos_right (dyadicSlack_pos (groups M) j)).trans_le hb) env)
      fun i m env hm => hZ i m env ((Nat.lt_add_of_pos_right (dyadicSlack_pos _ j)).trans_le hm)
  have hs : R * (∑ j ∈ range (groups M), streamVal (fun t => (f j t).val)) =
      ∑ j ∈ range (groups M), increment j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => hf j
  have hn : (∑ j ∈ range (groups M), |streamVal (fun t => (f j t).val)|) ≤ 1 := by
    refine (mul_le_mul_iff_right₀ hR).mp ?_
    rw [mul_one, mul_sum]
    calc
      _ = ∑ j ∈ range (groups M), |increment j| := by
        refine sum_congr rfl fun j _ => ?_
        rw [← abs_of_pos hR, ← abs_mul, hf]
      _ ≤ ∑ j ∈ range (groups M), (2 * (L : ℝ) * (M + 1)) := by
        refine sum_le_sum fun j _ => ?_
        refine (abs_vectorPrefixIncrement_le (HP := HP) v M walk
          (dyadicSlack (groups M) j) σ x Z fun i m env hm =>
            hZ i m env ((Nat.lt_add_of_pos_right (dyadicSlack_pos _ j)).trans_le hm)).trans ?_
        push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast dyadicSlack_groups_le M j)
          (by positivity)
      _ ≤ R := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        dsimp only [R, vecPrefixScale]
        exact_mod_cast (Nat.lt_size_self (groups M * (2 * L * (M + 1)))).le
  have hx (j : ℕ) (hj : j < groups M) : |streamVal fun t => (f j t).val| ≤ 1 :=
    (single_le_sum (fun j _ => abs_nonneg _) (mem_range.mpr hj)).trans hn
  change R * streamVal (fun t => (sumDigits (groups M) (groups M).log2 f t).val) = atSlack 1
  rw [streamVal_sumDigits f Nat.lt_log2_self.le hx ((abs_sum_le_sum_abs _ _).trans hn), hs,
    sum_dyadic_slack_differences M atSlack]
  have hzero : atSlack (2 * dyadicSlack (groups M) 0) = 0 :=
    slackPrefix_eq_zero (v.frame.walk (copyBase P HP) 0) walk M univ _ _ (groups_slack M).le σ x 0
  rw [hzero, sub_zero]

open Classical in
private theorem slackPrefix_vecTable_mul {P L : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} (v : VecTask P)
    (M walk d : ℕ) (σ : Environment P 3) (x : ZMod P) (U : ℝ)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ) :
    slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ (fun _ => 0)
      (fun i b => vecTable (fun env z => U * Z i b env z)) d σ x 0 =
      U * slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ (fun _ => 0)
        (fun i b => vecTable (Z i b)) d σ x 0 := by
  simp only [slackPrefix, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  have he :
      (fun env z w => vecTable (fun τ u => U * Z i (b + 1) τ u) env z w -
        vecTable (fun τ u => U * Z i b τ u) env z w) =
      U • (fun env z w => vecTable (Z i (b + 1)) env z w - vecTable (Z i b) env z w) := by
    funext env z w
    by_cases hw : w = 0 <;> simp [vecTable, hw, mul_sub]
  rw [he, conditionalWalk_smul]

/-! ### The clamp -/

/-- The digits of the stream `input` scaled by `2 ^ shift` and clamped to `[0, 1]`. -/
@[expose] def vectorClampDigit (input : ℕ → Dig) (shift : ℕ) : ℕ → Dig :=
  (NumExpr.maximum (.const 0 1) (.leaf ()) : NumExpr Unit).digits fun _ =>
    shiftClipDigit shift input

/-- The clamped digits represent the scaled value clamped to `[0, 1]`. -/
private theorem vectorClampDigit_value (input : ℕ → Dig) (shift : ℕ) :
    (streamVal fun t => (vectorClampDigit input shift t).val) =
      max 0 (min 1 ((2 : ℝ) ^ shift * streamVal (fun t => (input t).val))) := by
  have hclip := streamVal_shiftClipDigit shift input
  have hvalid : (NumExpr.maximum (.const 0 1) (.leaf ()) : NumExpr Unit).Valid fun _ =>
      streamVal fun t => (shiftClipDigit shift input t).val := by
    refine ⟨⟨zero_le_one, one_pos⟩, ?_⟩
    rw [NumExpr.Valid, hclip]
    exact abs_shiftClipVal_le_one _ _
  rw [vectorClampDigit, NumExpr.streamVal_digits _ hvalid]
  simp only [NumExpr.eval, hclip, shiftClipVal, zpow_natCast, Nat.cast_zero, Nat.cast_one,
    div_one]
  rw [← max_assoc, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]

/-- The digits of the vector estimate of the vector call `a` from the digits `read` of its lines
in the unit `2 ^ lineScale`: the prefix, rescaled and clamped to `[0, 1]`. -/
@[expose] def VecCallData.estimateDigits (a : VecCallData) (P m lines walk lineScale x : ℕ)
    (read : ℕ → VecCallData → ℕ → Dig) : ℕ → Dig :=
  vectorClampDigit (a.prefixDigits P m lines walk x read) (lineScale + vecPrefixScale lines a.clock)

open Classical in
private theorem estimateDigits_value {P L : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M walk lineScale : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ) (read : ℕ → VecCallData → ℕ → Dig)
    (hread : ∀ (i : Fin L) b, b < M → ∀ env,
      (streamVal fun t => (read i ⟨.ofTask v, b, ofEnv env⟩ t).val) = Z i b env x)
    (hZ : ∀ i m env, m < M → |Z i m env x| ≤ 1) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    (streamVal fun t => (a.estimateDigits P HP.m L walk lineScale x.val read t).val) =
      vecEstimate v.frame (copyBase P HP) walk M univ
        (fun i b env z => (2 : ℝ) ^ lineScale * Z i b env z) σ x := by
  intro a
  have hy : (2 : ℝ) ^ (lineScale + vecPrefixScale L M) *
      streamVal (fun t => (a.prefixDigits P HP.m L walk x.val read t).val) =
      2 ^ lineScale * slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ
        (fun _ => 0) (fun i b => vecTable (Z i b)) 1 σ x 0 := by
    rw [pow_add, mul_assoc]
    exact congrArg (_ * ·) (prefixDigits_spec (HP := HP) v M walk σ x Z read hread hZ)
  rw [VecCallData.estimateDigits, vectorClampDigit_value, hy, vecEstimate,
    slackPrefix_vecTable_mul]

/-! ### The guarded estimate -/

namespace VecTaskData

/-- The branch of the digits of a stored vector task at budget `M`: the base reward (false), the
clamped prefix (true), or zero (none). -/
def estimateRequest (τ : VecTaskData) (rounds A M : ℕ) : Option Bool :=
  match τ.kind, τ.stage with
  | .reward, 0 => if M = 0 then none else some false
  | _, _ => if Open A M (τ.kind.rank rounds τ.stage) τ.stage τ.u then some true else none

/-- The stored request selects the branch of the estimator. -/
theorem estimateRequest_ofTask {P : ℕ} (v : VecTask P) (rounds A M : ℕ) :
    (ofTask v).estimateRequest rounds A M =
      match v.kind, v.stage with
      | .reward, 0 => if M = 0 then none else some false
      | _, _ => if Open A M (v.rank rounds) v.stage v.u then some true else none := by
  cases hk : v.kind <;> cases hs : v.stage <;>
    simp [estimateRequest, ofTask, VecTask.rank, hk, hs]

end VecTaskData

/-- The number of lines of a vector of kind `k`. -/
@[expose] def VecKind.numberOfLines (k : VecKind) (m : ℕ) : ℕ :=
  match k with
  | .detector _ => 1
  | .reward => 2 * (m + 1)

private def rewardLines (m : ℕ) : Fin (2 * (m + 1)) ≃ Bool × Fin (m + 1) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv (Equiv.refl _))

/-- The line of a number, decoded by division and remainder: the parent lines of a reward come
before its midpoint lines, each by increasing copy symbol. -/
@[expose] def VecKind.lineAt (k : VecKind) (m i : ℕ) : Bool × Fin (m + 1) :=
  match k with
  | .detector _ => (false, 0)
  | .reward => (decide (i / (m + 1) = 1), ⟨i % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)

private theorem lineAt_reward (m : ℕ) (i : Fin (2 * (m + 1))) :
    VecKind.reward.lineAt m i.val = rewardLines m i := by
  apply Prod.ext
  · change decide (i.val / (m + 1) = 1) = finTwoEquiv i.divNat
    rw [show i.val / (m + 1) = i.divNat.val from rfl]
    apply Bool.eq_iff_iff.mpr
    simp only [finTwoEquiv, Equiv.coe_fn_mk, decide_eq_true_eq]
    rw [beq_iff_eq, Fin.ext_iff]
    rfl
  · rfl

open Classical in
private theorem vecEstimate_numbered {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (walk M : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Bool × Fin (HP.m + 1) → ℕ → Environment P 3 → ZMod P → ℝ) :
    vecEstimate v.frame (copyBase P HP) walk M univ
      (fun i : Fin (v.kind.numberOfLines HP.m) => Z (v.kind.lineAt HP.m i.val)) σ x =
    vecEstimate v.frame (copyBase P HP) walk M (v.lineCount (HP := HP)) Z σ x := by
  simp only [vecEstimate, slackPrefix]
  congr 2
  let f (q : Bool × Fin (HP.m + 1)) := ∑ b ∈ range (lastBudget M 1 2 0),
    conditionalWalk (v.frame.X (copyBase P HP)) (v.frame.Y (copyBase P HP) 0)
      (v.frame.walk (copyBase P HP) 0) (fun _ _ => walk * (M - (b + 1)))
      (fun env z w => vecTable (Z q (b + 1)) env z w - vecTable (Z q b) env z w) σ x 0
  change (∑ i : Fin (v.kind.numberOfLines HP.m), f (v.kind.lineAt HP.m i.val)) =
    ∑ q ∈ v.lineCount, f q
  obtain ⟨role, u, ss, stage, kind⟩ := v
  cases kind
  · change (∑ _ : Fin 1, f (false, 0)) = ∑ q ∈ {(false, 0)}, f q
    rw [Fin.sum_univ_one, sum_singleton]
  · change (∑ i : Fin (2 * (HP.m + 1)), f (VecKind.reward.lineAt HP.m i.val)) = _
    simp only [lineAt_reward]
    exact (rewardLines HP.m).sum_comp f

/-- The digits of the vector call `a`, from the base digits `base` and the digits `read` of the
lines in the unit `2 ^ lineScale`: the base reward, the clamped prefix, or zero, as selected by the
guarded request. -/
@[expose] def VecCallData.vectorEstimateDigit (a : VecCallData)
    (P m rounds A walk lineScale x : ℕ) (base : ℕ → Dig)
    (read : ℕ → VecCallData → ℕ → Dig) : ℕ → Dig :=
  match a.task.estimateRequest rounds A a.clock with
  | none => fun _ => zeroDig
  | some false => base
  | some true => a.estimateDigits P m (a.task.kind.numberOfLines m) walk lineScale x read

open Classical in
/-- **The digits of a vector call represent the vector estimate**, if the base digits represent
the initial reward `e₀` and the lines are read at the budgets below `M`, in the unit
`2 ^ lineScale` that bounds them. The base digits are needed only by a stage-zero reward, and the
lines only by an open prefix. -/
theorem vectorEstimateDigit_value {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (p : EstimatorParams) (E : ℕ → Estimates P HP) (e₀ : ZMod P → ℝ)
    (v : VecTask P) (M lineScale : ℕ) (σ : Environment P 3) (x : ZMod P)
    (base : ℕ → Dig) (read : ℕ → VecCallData → ℕ → Dig) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    let V q b := v.line (E b).row (E b).vec (v.weights (E b).vec) q
    (a.task.estimateRequest HP.k p.A M = some false →
      (streamVal fun t => (base t).val) = e₀ x) →
    (a.task.estimateRequest HP.k p.A M = some true →
      ∀ (i : Fin (v.kind.numberOfLines HP.m)) b, b < M → ∀ env,
      (2 : ℝ) ^ lineScale * streamVal
        (fun t => (read i ⟨.ofTask v, b, ofEnv env⟩ t).val) =
        V (v.kind.lineAt HP.m i.val) b env x) →
    (a.task.estimateRequest HP.k p.A M = some true →
      ∀ (i : Fin (v.kind.numberOfLines HP.m)) b, b < M → ∀ env,
        |V (v.kind.lineAt HP.m i.val) b env x| ≤ (2 : ℝ) ^ lineScale) →
    (streamVal fun t =>
      (a.vectorEstimateDigit P HP.m HP.k p.A p.walk lineScale x.val base read t).val) =
      vecEst p e₀ E M v σ x := by
  intro a V hbase hread hnorm
  have hpref (h : a.task.estimateRequest HP.k p.A M = some true) :
      (streamVal fun t =>
        (a.estimateDigits P HP.m (v.kind.numberOfLines HP.m) p.walk lineScale x.val read t).val) =
        vecEstimate v.frame (copyBase P HP) p.walk M (v.lineCount (HP := HP)) V σ x := by
    let U : ℝ := 2 ^ lineScale
    have hu : 0 < U := by positivity
    let Z (i : Fin (v.kind.numberOfLines HP.m)) b env z :=
      V (v.kind.lineAt HP.m i.val) b env z / U
    have hz (i : Fin (v.kind.numberOfLines HP.m)) (b) (hb : b < M) (env) :
        (streamVal fun t => (read i ⟨.ofTask v, b, ofEnv env⟩ t).val) = Z i b env x :=
      (eq_div_iff hu.ne').2 ((mul_comm _ _).trans (hread h i b hb env))
    have hZ (i) (b) (env) (hb : b < M) : |Z i b env x| ≤ 1 := by
      change |V (v.kind.lineAt HP.m i.val) b env x / U| ≤ 1
      rw [abs_div, abs_of_pos hu]
      exact (div_le_one hu).2 (hnorm h i b hb env)
    have he (i) (b) (env) (z) :
        (2 : ℝ) ^ lineScale * Z i b env z = V (v.kind.lineAt HP.m i.val) b env z := by
      unfold Z
      rw [mul_comm, div_mul_cancel₀ _ hu.ne']
    rw [estimateDigits_value (HP := HP) v M p.walk lineScale σ x Z read hz
      fun i b env hb => hZ i b env hb]
    simp only [he]
    exact vecEstimate_numbered v p.walk M σ x V
  simp only [a, VecTaskData.estimateRequest_ofTask] at hbase hpref
  simp only [VecCallData.vectorEstimateDigit, a, VecTaskData.estimateRequest_ofTask]
  cases hk : v.kind <;> cases hs : v.stage <;>
    simp only [VecTaskData.ofTask, vecEst, hk, hs] at hbase hpref ⊢ <;>
    split_ifs at * <;>
    simp_all [streamVal, zeroDig, V]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
