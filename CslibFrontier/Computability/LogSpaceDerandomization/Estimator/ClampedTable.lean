/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Lines
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.ClampedRow
import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.SlackRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The tables of the estimator from clamped rows

The states of the compression of a row can be clamped after every group to a power of two whose
exponent is linear in the slack of the group. The tables of the estimator do not change.

## Main definitions

* `clampRange`: the range after a group.
* `clampedState`, `clampedTable`: the clamped compressed row of a source and its table.

## Main results

* `rowTable_eq_clampedTable`: the tables agree.
* `abs_taskRowIncrement_le_clampRange`: each task increment fits in the clamping range.
* `taskTable_eq_taskClamped_of_le`: the task tables agree with their clamped tables at every
  sufficiently large clamping exponent.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression
  NormalizedMoments Cslib.RotationMap
      Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime]

/-! ### Clamped tables -/

/-- The range of the states after the group `j` of the budget `M`. -/
@[expose] def clampRange (b M j : ℕ) : ℝ := 2 ^ (b + 3 * dyadicSlack (groups M) j)

/-- After the last group the clamp unit is independent of the table budget. -/
theorem clampRange_last (b M : ℕ) : clampRange b M (groups M - 1) = (2 : ℝ) ^ (b + 3) := by
  change (2 : ℝ) ^ (b + 3 * dyadicSlack (Nat.log 2 M + 1) (Nat.log 2 M)) = _
  rw [dyadicSlack_last, mul_one]

section Table

variable {J : ℕ} (F : RowFrame P J) (D : ZMod P) (l K : ℕ) (η ζ : ℝ) {I : Type} (S : Finset I)
  (ℓ : I → RowLine P J) (A : ℕ → Environment P J → ZMod P → ZMod P → ℝ)
  (H : ℝ → ℝ → ℝ → ℝ) (b : ℕ)

open Classical in
/-- The clamped compressed row of a source, after `j` groups. -/
@[expose] noncomputable def clampedState (M : ℕ) (σ : Environment P J) (x : ZMod P) (j : ℕ) :
    State (ZMod P) :=
  clampedIterate {z | F.Y D F.a σ z} (compatibleCapacity K (groups M)) (fun _ => K)
    (dyadicFloor η (groups M)) (clampRange b M) (rowIncrement F D l ζ S ℓ A M σ x) ⟨0, 0⟩ j

open Classical in
/-- The table of a row function, evaluated on the clamped rows. -/
@[expose] noncomputable def clampedTable (M : ℕ) (σ : Environment P J) (x y : ZMod P) : ℝ :=
  let a := clampedState F D l K η ζ S ℓ A b M σ x (groups M)
  H (a.row y 0) (a.row y 1) (firstRank {z | F.Y D F.a σ z} K a.defaultValue a.row)

variable {F D l K η ζ S ℓ A H b}

open Classical in
/-- The increments vanish outside the source mask or the terminal mask of the rank. -/
theorem rowIncrement_off {M : ℕ} {σ : Environment P J} {x y : ZMod P}
    (hoff : (¬F.X D σ x) ∨ (¬F.Y D F.a σ y)) (j : ℕ) :
    rowIncrement F D l ζ S ℓ A M σ x j y = 0 := by
  have husage : (¬F.X D σ x) ∨ (¬F.Y D F.t σ y) :=
    hoff.imp_right fun hy h => hy (retainedMask_mono F.usage_le h)
  have h (d : ℕ) (ν : Fin 2) : scheduledPrefix (F.walk D F.a) (F.walk D F.t) l M 2 S
      (fun i => lineOffset F.a (ℓ i).k) (fun i m => (ℓ i).table F.a m) ζ A d σ x y ν = 0 := by
    unfold scheduledPrefix
    split_ifs
    · exact slackPrefix_zero_off _ _ _ _ _ _ _ _ _ _ _ hoff
    · exact slackPrefix_zero_off _ _ _ _ _ _ _ _ _ _ _ husage
  funext ν
  unfold rowIncrement prefixIncrement
  split_ifs <;> simp [h]

/-- The prefix before the group `j` is the prefix at twice the slack of the group `j`. -/
theorem slackPrefix_prev {Ω V E I : Type*} [Fintype Ω] [Fintype E] {X Y : Ω → V → Prop}
    [∀ σ x, Decidable (X σ x)] [∀ σ y, Decidable (Y σ y)]
    (G : ∀ x y, RotationMap (RetainedPairSlice X Y x y) E) (l M : ℕ) (S : Finset I) (h : I → ℤ)
    (Z : I → ℕ → Ω → V → V → ℝ) {j : ℕ} (hj : j < groups M) (σ : Ω) (x y : V) :
    (if j = 0 then 0 else slackPrefix G l M 2 S h Z (dyadicSlack (groups M) (j - 1)) σ x y) =
      slackPrefix G l M 2 S h Z (2 * dyadicSlack (groups M) j) σ x y := by
  split_ifs with h0
  · subst h0
    exact (slackPrefix_eq_zero G l M S h Z (groups_slack M).le σ x y).symm
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel, dyadicSlack_succ hj]

open Classical in
/-- **The range of the increments.** -/
theorem abs_rowIncrement_le {R : ℕ} {C : ℝ}
    (hR : ∀ z, #{i ∈ S | lineOffset F.a (ℓ i).k = z} ≤ R) {σ : Environment P J} {x y : ZMod P}
    (hℓ : ∀ i ∈ S, ∀ m σ, |(ℓ i).table F.a (m + 1) σ x y - (ℓ i).table F.a m σ x y| ≤
      C * 2 ^ (lineOffset F.a (ℓ i).k).natAbs)
    (hA : ∀ m σ, |ζ * A (m + 1) σ x y - ζ * A m σ x y| ≤ C) {M j : ℕ} (hj : j < groups M)
    (ν : Fin 2) : |rowIncrement F D l ζ S ℓ A M σ x j y ν| ≤
      2 * (R + 1) * C * 2 ^ (3 * dyadicSlack (groups M) j) := by
  set d := dyadicSlack (groups M) j with hd
  have hd1 : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
  have hC : 0 ≤ C := (abs_nonneg _).trans (hA 0 σ)
  -- one signal
  have key {E : Type} [Fintype E] {X Y : Environment P J → ZMod P → Prop}
      [∀ σ x, Decidable (X σ x)] [∀ σ y, Decidable (Y σ y)] {I : Type}
      (G : ∀ x y, RotationMap (RetainedPairSlice X Y x y) E) (S : Finset I) (h : I → ℤ)
      (Z : I → ℕ → Environment P J → ZMod P → ZMod P → ℝ) {r : ℕ} (hr : r ≤ R + 1)
      (hcard : ∀ z, #{i ∈ S | h i = z} ≤ r)
      (hZ : ∀ i ∈ S, ∀ m σ, |Z i (m + 1) σ x y - Z i m σ x y| ≤ C * 2 ^ (h i).natAbs) :
      |slackPrefix G l M 2 S h Z d σ x y - if j = 0 then 0 else
        slackPrefix G l M 2 S h Z (dyadicSlack (groups M) (j - 1)) σ x y| ≤
      2 * (R + 1) * C * 2 ^ (3 * d) := by
    rw [slackPrefix_prev G l M S h Z hj σ x y]
    refine (abs_slackPrefix_sub_le G l M S h Z hC hcard hZ σ).trans ?_
    have hr' : (r : ℝ) ≤ R + 1 := by exact_mod_cast hr
    calc 2 * (d : ℝ) * r * (d * (C * 2 ^ d))
        ≤ 2 * 2 ^ d * (R + 1) * (2 ^ d * (C * 2 ^ d)) := by gcongr
      _ = _ := by rw [mul_comm 3 d, pow_mul]; ring
  unfold rowIncrement prefixIncrement scheduledPrefix
  by_cases hν : ν = 0
  · subst hν
    exact key (F.walk D F.a) S _ _ (Nat.le_succ R) hR hℓ
  · simp only [hν, ↓reduceIte]
    refine key (F.walk D F.t) {()} _ _ (Nat.le_add_left 1 R) (fun z => ?_)
      fun _ _ m σ => ?_
    · exact (card_filter_le _ _).trans (by simp)
    · simpa using hA m σ

open Classical in
/-- **The tables from clamped rows.** The row function saturates from `L` on in the entry, and in
the second signal on both sides. -/
theorem rowTable_eq_clampedTable {e g η₀ T R₀ Lip L : ℝ} (h : RowFunction H e g η₀ T R₀ Lip)
    (hK : 0 < K) (hTL : T ≤ L)
    (hsat : ∀ x v v' q, (L ≤ v ∧ L ≤ v') ∨ (v ≤ -L ∧ v' ≤ -L) → H x v q = H x v' q)
    {R : ℕ} {C : ℝ} (hb : L + 2 * (R + 1) * C ≤ 2 ^ b)
    (hR : ∀ z, #{i ∈ S | lineOffset F.a (ℓ i).k = z} ≤ R) {M : ℕ} {σ : Environment P J}
    {x : ZMod P} (hℓ : ∀ i ∈ S, ∀ m σ y, |(ℓ i).table F.a (m + 1) σ x y -
      (ℓ i).table F.a m σ x y| ≤ C * 2 ^ (lineOffset F.a (ℓ i).k).natAbs)
    (hA : ∀ m σ y, |ζ * A (m + 1) σ x y - ζ * A m σ x y| ≤ C) (y : ZMod P) :
    rowTable F D l K η ζ S ℓ A H M σ x y = clampedTable F D l K η ζ S ℓ A H b M σ x y := by
  have hL : 0 ≤ L := h.cap_pos.le.trans hTL
  have hC : 0 ≤ C := (abs_nonneg _).trans (hA 0 σ y)
  have hdef : (⟨0, fun _ _ => 0⟩ : State (ZMod P)) = ⟨0, 0⟩ := rfl
  unfold rowTable clampedTable clampedState rowState
  rw [hdef]
  refine (h.clamped_eq_all (δ := fun j => 2 * (R + 1) * C * 2 ^ (3 * dyadicSlack (groups M) j))
    hTL hsat (fun j _ => hK.trans_le (compatibleCapacity_bounds K _ j).1) (fun _ _ => hK)
    (fun j _ => by positivity) (fun j hj y _ ν => abs_rowIncrement_le hR
      (fun i hi m σ => hℓ i hi m σ y) (fun m σ => hA m σ y) hj ν) (fun j hj => ?_)
    (fun j _ y hy => rowIncrement_off
      (Or.inr fun h => hy (by simpa using h)) j) hK y).symm
  have h1 : (1 : ℝ) ≤ 2 ^ (3 * dyadicSlack (groups M) j) := one_le_pow₀ (by norm_num)
  rw [← mul_sum, clampRange, pow_add]
  have hsum := sum_slack_le (m := groups M) j
  calc L + 2 * (R + 1) * C * ∑ i ∈ Ico (j + 1) (groups M), (2 : ℝ) ^ (3 * dyadicSlack (groups M) i)
      ≤ L * 2 ^ (3 * dyadicSlack (groups M) j) +
        2 * (R + 1) * C * 2 ^ (3 * dyadicSlack (groups M) j) := by
        refine add_le_add (le_mul_of_one_le_right hL h1) (mul_le_mul_of_nonneg_left hsum
          (by positivity))
    _ = (L + 2 * (R + 1) * C) * 2 ^ (3 * dyadicSlack (groups M) j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)

end Table

/-! ### The tables of the tasks -/

section Task

variable {HP : FourthRootHierarchyParams 16 1 16 32 8}

/-- The preparation estimates of shaped estimates are in the line cap. -/
theorem prepEst_mem {E : ℕ → Estimates P HP} {m : ℕ} (hE : (E m).Shaped) (τ : RowTask P HP)
    (σ : Environment P 3) (x y : ZMod P) : prepEst E τ m σ x y ∈ Set.Icc 0 (lineCap HP) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (lineCap HP) := ⟨le_rfl, lineCap_nonneg⟩
  have hmem : (E m).row τ.preparation σ x y ∈ Set.Icc 0 (lineCap HP) :=
    ⟨((hE.row _).mem σ x y).1, ((hE.row _).mem σ x y).2.trans tableCap_le_lineCap⟩
  obtain ⟨F, l, κ, b⟩ := τ
  cases κ <;> cases b <;> first | exact h0 | exact hmem

variable (p : EstimatorParams) (B : HierarchyBase HP) (E : ℕ → Estimates P HP) (M : ℕ)

/-- The final clamped state shared by all row decoders of a task. -/
noncomputable abbrev taskClampedState (b : ℕ) (τ : RowTask P HP) (σ : Environment P 3)
    (x : ZMod P) : State (ZMod P) :=
  clampedState τ.frame (copyBase P HP) p.walk HP.K p.η p.ζ
    (lineSet p.roof p.pad τ) (lineOf B p.roof E τ) (prepEst E τ) b M σ x (groups M)

/-- The table of a row function on the clamped rows of a task. -/
@[expose] noncomputable def taskClamped (b : ℕ) (τ : RowTask P HP) (H : ℝ → ℝ → ℝ → ℝ) :
    Environment P 3 → ZMod P → ZMod P → ℝ :=
  clampedTable τ.frame (copyBase P HP) p.walk HP.K p.η p.ζ (lineSet p.roof p.pad τ)
    (lineOf B p.roof E τ) (prepEst E τ) H b M

variable {p B E M}

private theorem abs_line_table_sub_le (hE : ∀ m, (E m).Shaped) (τ : RowTask P HP)
    (ix : LineIx (Fin (HP.m + 1))) (m : ℕ) (σ : Environment P 3) (x y : ZMod P) :
    |(lineOf B p.roof E τ ix).table τ.frame.a (m + 1) σ x y -
      (lineOf B p.roof E τ ix).table τ.frame.a m σ x y| ≤
        lineCap HP * 2 ^ (lineOffset τ.frame.a (lineOf B p.roof E τ ix).k).natAbs := by
  obtain ⟨h₀, h₁⟩ := (line_est_mem (B := B) (n := p.roof) (τ := τ) (hE (m + 1)) ix σ x y).1
  obtain ⟨h₀', h₁'⟩ := (line_est_mem (B := B) (n := p.roof) (τ := τ) (hE m) ix σ x y).1
  have hd := abs_sub_le_of_nonneg_of_le h₀ h₁ h₀' h₁'
  have hs := lineScale_le_pow (P := P) τ.frame.a (lineOf B p.roof E τ ix).k
  have hs0 := lineScale_nonneg (P := P) τ.frame.a (lineOf B p.roof E τ ix).k
  unfold RowLine.table
  rw [← mul_sub, ← mul_sub, abs_mul, line_sign, one_mul, abs_mul, abs_of_nonneg hs0]
  calc _ ≤ 2 ^ (lineOffset τ.frame.a (lineOf B p.roof E τ ix).k).natAbs * lineCap HP :=
        mul_le_mul hs hd (abs_nonneg _) (by positivity)
    _ = _ := mul_comm _ _

private theorem abs_prep_table_sub_le (hζ0 : 0 ≤ p.ζ) (hζ : p.ζ ≤ 1) (hE : ∀ m, (E m).Shaped)
    (τ : RowTask P HP) (m : ℕ) (σ : Environment P 3) (x y : ZMod P) :
    |p.ζ * prepEst E τ (m + 1) σ x y - p.ζ * prepEst E τ m σ x y| ≤ lineCap HP := by
  obtain ⟨h₀, h₁⟩ := prepEst_mem (hE (m + 1)) τ σ x y
  obtain ⟨h₀', h₁'⟩ := prepEst_mem (hE m) τ σ x y
  have hd := abs_sub_le_of_nonneg_of_le h₀ h₁ h₀' h₁'
  rw [← mul_sub, abs_mul, abs_of_nonneg hζ0]
  calc p.ζ * _ ≤ 1 * lineCap HP := mul_le_mul hζ hd (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The clamping range bounds every increment of a task with shaped estimates. -/
theorem abs_taskRowIncrement_le_clampRange {b j : ℕ}
    (hb : 2 * (scaleCount HP + 1) * lineCap HP ≤ 2 ^ b) (hζ0 : 0 ≤ p.ζ) (hζ : p.ζ ≤ 1)
    (hE : ∀ m, (E m).Shaped) (τ : RowTask P HP) (σ : Environment P 3) (x y : ZMod P)
    (hj : j < groups M) (ν : Fin 2) :
    |rowIncrement τ.frame (copyBase P HP) p.walk p.ζ (lineSet p.roof p.pad τ)
      (lineOf B p.roof E τ) (prepEst E τ) M σ x j y ν| ≤ clampRange b M j := by
  refine (abs_rowIncrement_le (C := lineCap HP) (R := scaleCount HP)
    (fun z => card_offset_le E _ _ z) (fun ix _ m σ' => abs_line_table_sub_le hE τ ix m σ' x y)
    (fun m σ' => abs_prep_table_sub_le hζ0 hζ hE τ m σ' x y) hj ν).trans ?_
  rw [clampRange, pow_add]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

/-- **The tables of the tasks from clamped rows**, for a row function with the cap `T` that
saturates in the second signal beyond `L`. -/
theorem taskTable_eq_taskClamped {H : ℝ → ℝ → ℝ → ℝ} {e g η₀ T R₀ Lip L : ℝ}
    (h : RowFunction H e g η₀ T R₀ Lip) (hTL : T ≤ L)
    (hsat : ∀ x v v' q, (L ≤ v ∧ L ≤ v') ∨ (v ≤ -L ∧ v' ≤ -L) → H x v q = H x v' q) {b : ℕ}
    (hb : L + 2 * (scaleCount HP + 1) * lineCap HP ≤ 2 ^ b) (hζ0 : 0 ≤ p.ζ) (hζ : p.ζ ≤ 1)
    (hE : ∀ m, (E m).Shaped) (τ : RowTask P HP) (σ : Environment P 3) (x y : ZMod P) :
    taskTable p B E M τ H σ x y = taskClamped p B E M b τ H σ x y := by
  exact rowTable_eq_clampedTable h (FourthRootHierarchyParams.NormalizedRow.rank_pos HP) hTL hsat
    (R := scaleCount HP) (C := lineCap HP) hb
    (fun z => card_offset_le E _ _ z) (fun ix _ m σ y => abs_line_table_sub_le hE τ ix m σ x y)
    (fun m σ y => abs_prep_table_sub_le hζ0 hζ hE τ m σ x y) y

omit [Fact P.Prime] in
private theorem taskFn_second_saturates (τ : RowTask P HP) {L : ℝ}
    (hζ : 0 < p.ζ) (hL : p.ζ ≤ L) (x v v' q : ℝ)
    (h : (L ≤ v ∧ L ≤ v') ∨ (v ≤ -L ∧ v' ≤ -L)) :
    taskFn p τ x v q = taskFn p τ x v' q := by
  have hhigh (z : ℝ) (hz : L ≤ z) : clip (z / p.ζ) = 1 := by
    have hdiv : 1 ≤ z / p.ζ := (le_div_iff₀ hζ).2 (by simpa using hL.trans hz)
    rw [clip, min_eq_left hdiv]
    norm_num
  have hlow (z : ℝ) (hz : z ≤ -L) : clip (z / p.ζ) = 1 / 2 := by
    have hdiv := div_nonpos_of_nonpos_of_nonneg (by linarith : z ≤ 0) hζ.le
    rw [clip, min_eq_right (by linarith), max_eq_left (by linarith)]
  have he : clip (v / p.ζ) = clip (v' / p.ζ) := by
    rcases h with ⟨hv, hv'⟩ | ⟨hv, hv'⟩
    · rw [hhigh v hv, hhigh v' hv']
    · rw [hlow v hv, hlow v' hv']
  cases hk : τ.kind <;> cases hp : τ.prep <;> simp [taskFn, hk, hp, entryOutput, he]

open Classical in
/-- A source outside the retention mask has a row of default entries. The decoder sends each
default entry to zero, regardless of the baseline chosen by compression. -/
theorem rowEst_zero_off_source (hζ : 0 < p.ζ) (τ : RowTask P HP) (σ : Environment P 3)
    (x y : ZMod P) (hx : ¬τ.frame.X (copyBase P HP) σ x) :
    rowEst p B E M τ σ x y = 0 := by
  let state := rowState τ.frame (copyBase P HP) p.walk HP.K p.η p.ζ
    (lineSet p.roof p.pad τ) (lineOf B p.roof E τ) (prepEst E τ) M σ x
  have hstate : state.row y = defaultEntry state.defaultValue :=
    iterate_off (fun j _ => rowIncrement_off (Or.inl hx) j)
  obtain ⟨_, _, _, _, hH, -⟩ := exists_taskFn_rowFunction p hζ τ
  have htable : taskTable p B E M τ (taskFn p τ) σ x y = 0 := by
    change taskFn p τ (state.row y 0) (state.row y 1)
      (firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K
        state.defaultValue state.row) = 0
    rw [hstate]
    exact hH.default_eq_zero default_le_firstRank
  have hpre : preTable p B E M τ σ x y = 0 := by
    rw [preTable_eq, htable, ite_self]
  unfold rowEst
  split_ifs <;> simp [hpre]

/-- **The tables of the tasks from clamped rows**, at every clamping exponent `b` whose range
covers the increments and the saturation threshold of the decoders, for all table budgets and
positive denominator scales at most one. The condition on `b` depends only on the hierarchy
parameters. -/
theorem taskTable_eq_taskClamped_of_le {b : ℕ}
    (hb : max HP.toHierarchyParams.atomCap (max (entryCap HP) 16) +
      2 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b)
    (hζ : 0 < p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (E m).Shaped) (τ : RowTask P HP)
    (σ : Environment P 3) (x y : ZMod P) :
    taskTable p B E M τ (taskFn p τ) σ x y = taskClamped p B E M b τ (taskFn p τ) σ x y := by
  obtain ⟨e, T, R₀, K, hH, _, hT⟩ := exists_taskFn_rowFunction p hζ τ
  exact taskTable_eq_taskClamped hH hT
    (taskFn_second_saturates τ hζ (hζ1.trans ((by norm_num : (1 : ℝ) ≤ 16).trans
      ((le_max_right _ _).trans (le_max_right _ _))))) hb hζ.le hζ1 hE τ σ x y

end Task

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
