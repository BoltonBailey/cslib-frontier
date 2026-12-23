/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CallData
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorStep
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumStream
import CslibFrontier.Foundations.Data.Fin.Prod
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The walk terms of a vector prefix

The increment of a vector prefix between the slacks `2 * d` and `d` is a sum of *walk terms*. A
walk term names a line, a difference of the slack group, a numbered word and a sign. All vector
lines have scale zero, so every line has the same differences. The term reads the line at the
newer (positive sign) or older (negative sign) budget of its difference, at the environment that
the word moves to, weighted by the dyadic coefficient of the walk. Only words that fit the source
and the terminal zero count.

The terms of a group are numbered by the numbers below an explicit bound, and their digit streams
are added to the digits of the increment, in the scale of the group.

## Main definitions

* `VecWalkTerm`: a difference, a numbered word and a sign.
* `VecWalkTerm.visit`, `VecWalkTerm.digit`: the call read by a walk term, and its digits.
* `VecPrefixSlot.decode`: the line and walk term of a number.
* `vecGroupCount`, `vecGroupScale`: the number of terms of a group and the scale of its sum.
* `VecCallData.groupOperand`, `VecCallData.groupDigits`: the digits of the term of a number, and
  of the increment of a group.

## Main results

* `abs_vectorPrefixIncrement_le`: the increment of a group of normalized lines is bounded.
* `groupDigits_spec`: the digits of a group represent its increment in the scale of the group.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression Cslib.SignedDigitStream
open Finset Cslib.LogSpaceDerandomization.FourthRootHierarchyParams NormalizedMoments
open scoped BigOperators

/-! ### Walk terms -/

/-- The difference, numbered word and sign of a walk term of a vector line in a slack group. -/
structure VecWalkTerm where
  /-- The index of the difference, counted from the most recent budget. -/
  difference : ℕ
  /-- The number of the word. -/
  word : ℕ
  /-- The newer budget of the difference (true) or the older one (false). -/
  positive : Bool

namespace VecWalkTerm

/-- The budget read by a walk term at budget `M` and slack `d`. -/
@[expose] def clock (q : VecWalkTerm) (M d : ℕ) : ℕ :=
  slackBudget M (fun _ : Unit => 0) d () q.difference + if q.positive then 1 else 0

/-- The number of steps of the walk of a walk term. -/
@[expose] def steps (q : VecWalkTerm) (walk M d : ℕ) : ℕ :=
  slackSteps walk M (fun _ : Unit => 0) d () q.difference

private theorem clock_add_slack_le (q : VecWalkTerm) {M d : ℕ}
    (h : q.difference < slackCount M (fun _ : Unit => 0) d ()) : q.clock M d + d ≤ M := by
  have hb := slackBudget_succ_add_slack_le h
  unfold clock
  split_ifs <;> omega

/-- The call read by a walk term of the vector call `a` at the cursor `x`: the vector at the budget
of the term and at the environment moved by the numbered word, if the difference is in the group,
the number names a word, and the word fits the cursor and the terminal zero. -/
@[expose] def visit (q : VecWalkTerm) (a : VecCallData) (P m walk d x : ℕ) :
    Option VecCallData :=
  if q.difference < slackCount a.clock (fun _ : Unit => 0) d () ∧
      q.word < letterCount 3 ^ q.steps walk a.clock d then
    a.walkCall P m (q.clock a.clock d) (wordOfNat 3 (q.steps walk a.clock d) q.word) x
  else none

/-- The value of a walk term: the signed value of the call it reads, with the dyadic coefficient
of its walk. -/
private noncomputable def value (q : VecWalkTerm) (a : VecCallData) (P m walk d x : ℕ)
    (read : VecCallData → ℝ) : ℝ :=
  (q.visit a P m walk d x).elim 0 fun b =>
    ((2 : ℝ) ^ (8 * q.steps walk a.clock d))⁻¹ * ((if q.positive then 1 else -1) * read b)

open Classical in
private theorem value_of_diff_lt {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (q : VecWalkTerm) (v : VecTask P) (M walk d : ℕ) (σ : Environment P 3) (x : ZMod P)
    (read : VecCallData → ℝ) (Z : ℕ → Environment P 3 → ℝ)
    (hread : ∀ b env, b + d ≤ M → read ⟨.ofTask v, b, ofEnv env⟩ = Z b env)
    (h : q.difference < slackCount M (fun _ : Unit => 0) d ()) :
    let n := slackSteps walk M (fun _ : Unit => 0) d () q.difference
    let word := numberedWord n q.word
    q.value ⟨.ofTask v, M, ofEnv σ⟩ P HP.m walk d x.val read =
      if (q.word < letterCount 3 ^ n ∧ v.frame.SourceFits (copyBase P HP) word σ x) ∧
          v.frame.TerminalFits (copyBase P HP) 0 word σ 0 then
        ((2 : ℝ) ^ (8 * n))⁻¹ *
          ((if q.positive then 1 else -1) * Z (q.clock M d) (v.frame.move 0 word σ))
      else 0 := by
  intro n word
  have hv : q.visit ⟨.ofTask v, M, ofEnv σ⟩ P HP.m walk d x.val =
      if q.word < letterCount 3 ^ n then
        (⟨.ofTask v, M, ofEnv σ⟩ : VecCallData).walkCall P HP.m (q.clock M d)
          (wordOfNat 3 n q.word) x.val
      else none := by
    simp only [visit, steps, h, true_and]
    rfl
  rw [value, hv, VecCallData.walkCall_ofTask]
  change (if q.word < letterCount 3 ^ n then
      (if v.frame.SourceFits (copyBase P HP) word σ x ∧
          v.frame.TerminalFits (copyBase P HP) 0 word σ 0 then
        some (⟨.ofTask v, q.clock M d, ofEnv (v.frame.move 0 word σ)⟩ : VecCallData) else none)
      else none).elim 0
    (fun b => ((2 : ℝ) ^ (8 * n))⁻¹ * ((if q.positive then 1 else -1) * read b)) = _
  by_cases hw : q.word < letterCount 3 ^ n
  · by_cases hf : v.frame.SourceFits (copyBase P HP) word σ x ∧
        v.frame.TerminalFits (copyBase P HP) 0 word σ 0
    · simp [hw, hf, hread (q.clock M d) _ (q.clock_add_slack_le h)]
    · simp [hw, hf]
  · simp [hw]

private theorem visit_of_not_diff_lt (q : VecWalkTerm) (a : VecCallData) (P m walk d x : ℕ)
    (h : ¬q.difference < slackCount a.clock (fun _ : Unit => 0) d ()) :
    q.visit a P m walk d x = none := by
  simp [visit, h]

open Classical in
/-- A walk term of normalized lines is normalized. -/
private theorem abs_value_le {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (q : VecWalkTerm) (v : VecTask P) (M walk d : ℕ) (σ : Environment P 3) (x : ZMod P)
    (read : VecCallData → ℝ) (Z : ℕ → Environment P 3 → ℝ)
    (hread : ∀ b env, b + d ≤ M → read ⟨.ofTask v, b, ofEnv env⟩ = Z b env)
    (hZ : ∀ b env, b + d ≤ M → |Z b env| ≤ 1) :
    |q.value ⟨.ofTask v, M, ofEnv σ⟩ P HP.m walk d x.val read| ≤ 1 := by
  by_cases h : q.difference < slackCount M (fun _ : Unit => 0) d ()
  · rw [q.value_of_diff_lt v M walk d σ x read Z hread h]
    by_cases hc : (q.word < letterCount 3 ^ slackSteps walk M (fun _ : Unit => 0) d ()
        q.difference ∧ v.frame.SourceFits (copyBase P HP) (numberedWord
          (slackSteps walk M (fun _ : Unit => 0) d () q.difference) q.word) σ x) ∧
        v.frame.TerminalFits (copyBase P HP) 0 (numberedWord
          (slackSteps walk M (fun _ : Unit => 0) d () q.difference) q.word) σ 0
    · have hs : |(if q.positive then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
      rw [ite_eq_left hc, abs_mul, abs_mul, hs, one_mul, abs_inv, abs_of_pos (by positivity)]
      exact (mul_le_mul (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
        (hZ _ _ (q.clock_add_slack_le h))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · simp [hc]
  · have hn := visit_of_not_diff_lt q ⟨.ofTask v, M, ofEnv σ⟩ P HP.m walk d x.val h
    simp [value, hn]

open Classical in
/-- **The walk terms of a group sum to the increment of the vector prefix** between the slacks
`2 * d` and `d`, if the lines read at the budgets of the group are those of `Z`. -/
private theorem sum_vecWalkTerm_value
    {P : ℕ}
    [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8} {I : Type*}
    (v : VecTask P) (M walk d : ℕ) (σ : Environment P 3) (x : ZMod P)
    (S : Finset I) (Z : I → ℕ → Environment P 3 → ZMod P → ℝ) (read : I → VecCallData → ℝ)
    (hread : ∀ i ∈ S, ∀ b env, b + d ≤ M →
      read i ⟨.ofTask v, b, ofEnv env⟩ = Z i b env x) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    let W := letterCount 3 ^ (4 * walk * d)
    let valueAt δ := slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 S
      (fun _ => 0) (fun i b => vecTable (Z i b)) δ σ x 0
    ∑ i ∈ S, ∑ r : Fin d, ∑ w : Fin W, ∑ positive : Bool,
      (⟨r, w, positive⟩ : VecWalkTerm).value a P HP.m walk d x.val (read i) =
        valueAt d - valueAt (2 * d) := by
  intro a W valueAt
  simp only [valueAt, slackPrefix, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_slack_eq M (h := fun _ : Unit => 0) d ()]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : r.val < slackCount M (fun _ : Unit => 0) d ()
  · rw [ite_eq_left hr]
    let m := slackBudget M (fun _ : Unit => 0) d () r.val
    let n := walk * (M - (m + 1))
    let F := v.frame
    let diff (env : Environment P 3) (z : ZMod P) := Z i (m + 1) env z - Z i m env z
    have hsparse (env : Environment P 3) : SparseSum (fun _ : Unit => some (0 : ZMod P))
        (fun _ => diff env x) (vecTable diff env x) := by
      intro y
      by_cases hy : y = 0 <;> simp [vecTable, hy, eq_comm]
    have hW : letterCount 3 ^ (2 * n) ≤ W :=
      Nat.pow_le_pow_right letterCount_pos (slackSteps_le (l := walk) hr)
    have hwalk := F.sparse_walk (copyBase P HP) 0 (n₀ := 2 * n) rfl hW hsparse σ 0
    dsimp only at hwalk
    change (∑ w : Fin W, ∑ positive : Bool,
      (⟨r, w, positive⟩ : VecWalkTerm).value a P HP.m walk d x.val (read i)) =
      conditionalWalk (F.X (copyBase P HP)) (F.Y (copyBase P HP) 0) (F.walk (copyBase P HP) 0)
        (fun _ _ => n) (fun env z y => vecTable (Z i (m + 1)) env z y -
          vecTable (Z i m) env z y) σ x 0
    have hdiff : (fun env z y => vecTable (Z i (m + 1)) env z y -
        vecTable (Z i m) env z y) = vecTable diff := by
      funext env z y
      by_cases hy : y = 0 <;> simp [vecTable, diff, hy]
    rw [hdiff, hwalk, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    refine sum_congr rfl fun w _ => ?_
    let word := numberedWord (2 * n) w.val
    let env := F.move 0 word σ
    have hv (positive : Bool) :
        (⟨r, w, positive⟩ : VecWalkTerm).value a P HP.m walk d x.val (read i) =
          if (w.val < letterCount 3 ^ (2 * n) ∧ F.SourceFits (copyBase P HP) word σ x) ∧
              F.TerminalFits (copyBase P HP) 0 word σ 0 then
            ((2 : ℝ) ^ (8 * (2 * n)))⁻¹ *
              ((if positive then 1 else -1) * Z i (m + if positive then 1 else 0) env x)
          else 0 :=
      (⟨r, w, positive⟩ : VecWalkTerm).value_of_diff_lt v M walk d σ x (read i)
        (fun b env => Z i b env x) (hread i hi) hr
    simp only [hv, Fintype.sum_bool]
    by_cases hw : w.val < letterCount 3 ^ (2 * n) ∧ F.SourceFits (copyBase P HP) word σ x
    · by_cases ht : F.TerminalFits (copyBase P HP) 0 word σ 0
      · simp only [hw, ht, and_self, ↓reduceIte, Option.filter_some, decide_true,
          Bool.false_eq_true, add_zero, one_mul, neg_one_mul, word, env, diff]
        ring
      · simp [hw, ht, word]
    · simp [hw, word]
  · have hn (w : Fin W) (positive : Bool) :
        (⟨r, w, positive⟩ : VecWalkTerm).visit a P HP.m walk d x.val = none :=
      visit_of_not_diff_lt _ a P HP.m walk d x.val hr
    simp [value, hn, hr]

/-- The digits of a walk term, from the digits `read` of the calls: the signed digits of the call
it reads, delayed by the dyadic coefficient of its walk, and zero if it reads no call. -/
@[expose] def digit (q : VecWalkTerm) (a : VecCallData) (P m walk d x : ℕ)
    (read : VecCallData → ℕ → Dig) : ℕ → Dig :=
  (q.visit a P m walk d x).elim (fun _ => zeroDig) fun b =>
    delayDigits (8 * q.steps walk a.clock d) fun t =>
      if q.positive then read b t else negDig (read b t)

/-- **The digits of a walk term** represent its value. -/
private theorem digit_value (q : VecWalkTerm) (a : VecCallData) (P m walk d x : ℕ)
    (read : VecCallData → ℕ → Dig) :
    (streamVal fun t => (q.digit a P m walk d x read t).val) =
      q.value a P m walk d x (fun b => streamVal fun t => (read b t).val) := by
  cases h : q.visit a P m walk d x with
  | none => simp [digit, value, h, streamVal, zeroDig]
  | some b =>
    simp only [digit, value, h, Option.elim_some, streamVal_delayDigits]
    cases q.positive <;> simp [streamVal_negDig]

end VecWalkTerm

/-! ### The terms of a group, by numbers -/

/-- A line and a walk term of the line. -/
structure VecPrefixSlot where
  /-- The index of the line. -/
  line : ℕ
  /-- The walk term. -/
  term : VecWalkTerm

namespace VecPrefixSlot

/-- The slot of a number, for `d` differences and `W` words: the line, the difference, the word
and the sign, with the negative sign first. -/
@[expose] def decode (d W i : ℕ) : VecPrefixSlot :=
  let width := d * (W * 2)
  let slot := i % width
  let wordAndSign := slot % (W * 2)
  ⟨i / width, slot / (W * 2), wordAndSign / 2, decide (wordAndSign % 2 = 1)⟩

private def pack {L d W : ℕ} :
    (Fin L × (Fin d × (Fin W × Fin 2))) ≃ Fin (L * (d * (W * 2))) :=
  (Equiv.prodCongr (Equiv.refl _) (
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans finProdFinEquiv

private theorem decode_pack {L d W : ℕ} (line : Fin L) (r : Fin d) (w : Fin W)
    (sign : Fin 2) :
    decode d W (pack (line, r, w, sign)).val = ⟨line, r, w, decide (sign.val = 1)⟩ := by
  simp only [decode, pack, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, finProdFinEquiv_val_div, finProdFinEquiv_val_mod]

/-- The slots of the numbers below `L * (d * (W * 2))` are each line, difference, word and sign
once. -/
private theorem sum_decode {A : Type*} [AddCommMonoid A] (L d W : ℕ) (f : VecPrefixSlot → A) :
    ∑ i ∈ range (L * (d * (W * 2))), f (decode d W i) =
      ∑ line : Fin L, ∑ r : Fin d, ∑ w : Fin W, ∑ sign : Bool, f ⟨line, r, w, sign⟩ := by
  rw [← Fin.sum_univ_eq_sum_range, ← pack.sum_comp]
  simp only [Fintype.sum_prod_type, decode_pack]
  refine sum_congr rfl fun line _ => sum_congr rfl fun r _ => sum_congr rfl fun w _ => ?_
  rw [Fin.sum_univ_two, Fintype.sum_bool]
  simp [add_comm]

end VecPrefixSlot

/-- The number of words of a difference of a group of slack `d`, including the unused ones. -/
@[expose] def vecGroupWordCount (walk d : ℕ) : ℕ :=
  letterCount 3 ^ (4 * walk * d)

/-- The number of walk terms of a group of slack `d`, for `lines` lines. -/
@[expose] def vecGroupCount (lines walk d : ℕ) : ℕ :=
  lines * (d * (vecGroupWordCount walk d * 2))

/-- The digits of the walk term of the number `i` of a group of the vector call `a`, from the
digits `read` of the lines. -/
@[expose] def VecCallData.groupOperand (a : VecCallData) (P m walk d x i : ℕ)
    (read : ℕ → VecCallData → ℕ → Dig) : ℕ → Dig :=
  let slot := VecPrefixSlot.decode d (vecGroupWordCount walk d) i
  slot.term.digit a P m walk d x (read slot.line)

open Classical in
private theorem sum_groupOperand_value {P L : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M walk d : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ)
    (read : ℕ → VecCallData → ℕ → Dig)
    (hread : ∀ (i : Fin L) b env, b + d ≤ M →
      (streamVal fun t => (read i ⟨.ofTask v, b, ofEnv env⟩ t).val) = Z i b env x) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    let atSlack δ := slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ
      (fun _ => 0) (fun i b => vecTable (Z i b)) δ σ x 0
    ∑ i ∈ range (vecGroupCount L walk d),
        streamVal (fun t => (a.groupOperand P HP.m walk d x.val i read t).val) =
      atSlack d - atSlack (2 * d) := by
  intro a atSlack
  let f (slot : VecPrefixSlot) :=
    streamVal fun t => (slot.term.digit a P HP.m walk d x.val (read slot.line) t).val
  change (∑ i ∈ range (L * (d * (vecGroupWordCount walk d * 2))),
    f (VecPrefixSlot.decode d (vecGroupWordCount walk d) i)) = _
  rw [VecPrefixSlot.sum_decode L d _ f]
  simp only [f, VecWalkTerm.digit_value]
  exact VecWalkTerm.sum_vecWalkTerm_value (HP := HP) v M walk d σ x univ Z
    (fun i b => streamVal fun t => (read i b t).val) (fun i _ => hread i)

open Classical in
/-- **The increment of a group of normalized lines** between the slacks `2 * d` and `d` is at most
`2 * L * d`: each line has at most `d` differences, of size at most two. -/
theorem abs_vectorPrefixIncrement_le {P L : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M walk d : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ)
    (hZ : ∀ i m env, m + d ≤ M → |Z i m env x| ≤ 1) :
    let G := v.frame.walk (copyBase P HP) 0
    let atSlack δ := slackPrefix G walk M 2 univ
      (fun _ => 0) (fun i b => vecTable (Z i b)) δ σ x 0
    |atSlack d - atSlack (2 * d)| ≤ (2 * L * d : ℕ) := by
  intro G atSlack
  let g (i : Fin L) m := conditionalWalk (v.frame.X (copyBase P HP))
    (v.frame.Y (copyBase P HP) 0) G (fun _ _ => walk * (M - (m + 1)))
    (fun env z y => vecTable (Z i (m + 1)) env z y - vecTable (Z i m) env z y) σ x 0
  have hg (i m) (hm : m + 1 + d ≤ M) : |g i m| ≤ 2 := by
    refine abs_conditionalWalk_le G _ (fun env => ?_) σ
    simp only [vecTable, ↓reduceIte]
    exact (abs_sub _ _).trans (by linarith [hZ i (m + 1) env (by omega), hZ i m env (by omega)])
  change |(∑ i : Fin L, ∑ m ∈ range (lastBudget M d 2 0), g i m) -
    ∑ i : Fin L, ∑ m ∈ range (lastBudget M (2 * d) 2 0), g i m| ≤ _
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin L, ∑ r : Fin d, (2 : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [sum_slack_eq M (h := fun _ : Unit => 0) d ()]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
      split_ifs with hr
      · exact hg _ _ (slackBudget_succ_add_slack_le hr)
      · norm_num
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

/-- The scale of the increment of a group of slack `d`, for `lines` normalized lines. -/
@[expose] def vecGroupScale (lines d : ℕ) : ℕ := (2 * lines * d).size

private theorem vecGroupScale_le_width (lines walk d : ℕ) :
    vecGroupScale lines d ≤ (vecGroupCount lines walk d).size := by
  apply Nat.size_le_size
  have hw : 1 ≤ vecGroupWordCount walk d := one_le_pow₀ letterCount_pos
  calc
    2 * lines * d = lines * (d * (1 * 2)) := by ring
    _ ≤ vecGroupCount lines walk d := by
      unfold vecGroupCount
      gcongr

/-- The digits of the increment of a group of slack `d` of the vector call `a`, in the scale
`2 ^ vecGroupScale lines d`: the scaled sum of the digits of its walk terms. -/
@[expose] def VecCallData.groupDigits (a : VecCallData) (P m lines walk d x : ℕ)
    (read : ℕ → VecCallData → ℕ → Dig) : ℕ → Dig :=
  let count := vecGroupCount lines walk d
  scaledSumDigits (count.size + 1 - vecGroupScale lines d) count count.size
    (a.groupOperand P m walk d x · read)

open Classical in
/-- **The digits of a group represent its increment** in the scale of the group, if the lines
read at the budgets of the group are the normalized lines `Z`. -/
theorem groupDigits_spec {P L : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M walk d : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ)
    (read : ℕ → VecCallData → ℕ → Dig)
    (hread : ∀ (i : Fin L) b env, b + d ≤ M →
      (streamVal fun t => (read i ⟨.ofTask v, b, ofEnv env⟩ t).val) = Z i b env x)
    (hZ : ∀ i m env, m + d ≤ M → |Z i m env x| ≤ 1) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    let atSlack δ := slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ
      (fun _ => 0) (fun i b => vecTable (Z i b)) δ σ x 0
    (2 : ℝ) ^ vecGroupScale L d * streamVal
        (fun t => (a.groupDigits P HP.m L walk d x.val read t).val) =
      atSlack d - atSlack (2 * d) := by
  intro a atSlack
  let f i := a.groupOperand P HP.m walk d x.val i read
  let count := vecGroupCount L walk d
  let s := vecGroupScale L d
  have hs : (∑ i ∈ range count, streamVal (fun t => (f i t).val)) =
      atSlack d - atSlack (2 * d) :=
    sum_groupOperand_value (HP := HP) v M walk d σ x Z read hread
  have hfactor : (2 : ℝ) ^ (count.size + 1 - s) / 2 ^ (count.size + 1) = ((2 : ℝ) ^ s)⁻¹ := by
    have he : count.size + 1 = (count.size + 1 - s) + s := by
      have hle : s ≤ count.size := vecGroupScale_le_width L walk d
      omega
    rw [he, pow_add, Nat.add_sub_cancel]
    field_simp
  have hn : |∑ i ∈ range count, streamVal (fun t => (f i t).val)| ≤ (2 : ℝ) ^ s := by
    rw [hs]
    refine (abs_vectorPrefixIncrement_le (HP := HP) v M walk d σ x Z hZ).trans ?_
    exact_mod_cast (Nat.lt_size_self (2 * L * d)).le
  have hcount : count ≤ 2 ^ (count.size + 1) :=
    (Nat.lt_size_self count).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  have hx (i : ℕ) (_ : i < count) : |streamVal fun t => (f i t).val| ≤ 1 := by
    let slot := VecPrefixSlot.decode d (vecGroupWordCount walk d) i
    change |streamVal fun t => (slot.term.digit a P HP.m walk d x.val (read slot.line) t).val| ≤ 1
    rw [VecWalkTerm.digit_value]
    by_cases hl : slot.line < L
    · exact slot.term.abs_value_le v M walk d σ x _ (fun b env => Z ⟨slot.line, hl⟩ b env x)
        (fun b env hb => hread ⟨slot.line, hl⟩ b env hb) (fun b env => hZ _ b env)
    · exact absurd (Nat.div_lt_of_lt_mul (by simpa [count, vecGroupCount, mul_comm] using
        ‹i < count›)) hl
  have hsum : |(2 : ℝ) ^ (count.size + 1 - s) / 2 ^ (count.size + 1) *
      ∑ i ∈ range count, streamVal (fun t => (f i t).val)| ≤ 1 := by
    rw [hfactor, abs_mul, abs_inv, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity),
      mul_one]
    exact hn
  change (2 : ℝ) ^ s * streamVal (fun t => (scaledSumDigits (count.size + 1 - s) count count.size
    f t).val) = _
  rw [streamVal_scaledSumDigits f hcount hx hsum, hfactor, hs, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
