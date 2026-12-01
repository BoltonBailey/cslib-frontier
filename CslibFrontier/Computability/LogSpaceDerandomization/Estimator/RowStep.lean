/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.LineError
public import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.ScheduledMoment
import CslibFrontier.Probability.PairwiseIndependentHash.ComponentGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One step of the estimator

The row table of a task is computed from the tables of its children at smaller budgets: a sum of
lines, at several scales, and the preparation of the same task. Here the root distance of the table
to the true one is bounded by the errors of the children, whenever these can be paid by their
scales and budgets.

## Main definitions

* `RowFrame`: the endpoints, the rates and the suffixes of a row task.
* `RowLine`: a line of a row, with its true table and its estimates.
* `rowTable`: the table of a task.

## Main results

* `rowTable_rootDistPow_le`: the error of the table.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Sections 7.4–7.6, Lemmas 7.6–7.8 (preprint, not peer reviewed), for the slack schedule and the
  mean and noise of its prefixes. The source uses eighth powers; here fourth powers suffice, and one
  moment bound covers all row functions.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression
  NormalizedMoments Cslib.RotationMap
open scoped BigOperators

variable {P J : ℕ} [Fact P.Prime]

theorem walkContraction_nonneg (J : ℕ) : 0 ≤ walkContraction J := by
  have h : (1 : ℝ) ≤ 155648 * ((J : ℝ) + 1) * 4 ^ 4 := by
    have : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    nlinarith
  exact sub_nonneg.2 (div_le_one_of_le₀ h (by positivity))

theorem walkContraction_lt_one (J : ℕ) : walkContraction J < 1 := by
  have : (0 : ℝ) < 1 / (155648 * (J + 1) * 4 ^ 4) := by positivity
  unfold walkContraction
  linarith

/-- Some number of steps contracts by any factor. -/
theorem exists_contraction_pow_le (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, walkContraction J ^ (2 * l) ≤ ε := by
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hε
    (pow_lt_one₀ (walkContraction_nonneg J) (walkContraction_lt_one J) two_ne_zero)
  exact ⟨l, by rw [pow_mul]; exact hl.le⟩

/-- The endpoints of a row task: a source and a terminal role with their suffixes, the exponents of
the source, of the terminal mask of the rank, and of the usage mask. -/
structure RowFrame (P J : ℕ) where
  /-- The role of the source. -/
  source : Fin J
  /-- The role of the terminal. -/
  terminal : Fin J
  ne : source ≠ terminal
  /-- The exponent of the source. -/
  u : ℕ
  /-- The exponent of the terminal. -/
  a : ℕ
  /-- The exponent of the usage. -/
  t : ℕ
  usage_le : a ≤ t
  /-- The suffix of the source. -/
  ss : List (ZMod P)
  /-- The suffix of the terminal. -/
  st : List (ZMod P)

namespace RowFrame

variable (F : RowFrame P J) (D : ZMod P)

/-- The mask of the sources. -/
@[expose] def X : Environment P J → ZMod P → Prop := retainedMask F.source (side P F.u) D F.ss

/-- The mask of the terminals, at exponent `k`. -/
@[expose] def Y (k : ℕ) : Environment P J → ZMod P → Prop :=
  retainedMask F.terminal (side P k) D F.st

open Classical in
/-- The walks on the environments of a pair, at the terminal exponent `k`. -/
@[expose] noncomputable def walk (k : ℕ) (x y : ZMod P) :=
  graph F.source F.terminal F.ne (side P F.u) (side P k) (side_le P _) (side_le P _)
    (CopyPadding.identifier D F.ss) (CopyPadding.identifier D F.st) x y

theorem walk_le (k : ℕ) (x y : ZMod P) :
    (F.walk D k x y).spectralExpansion ≤ walkContraction J := by
  unfold walk graph
  rw [spectralExpansion_reindex, spectralExpansion_reindex]
  exact spectralExpansion_lazy_ofPerms_componentMove_le (by decide)

end RowFrame

/-- A line of a row: the exponent of its scale, its sign, its true table and its estimates. -/
structure RowLine (P J : ℕ) where
  /-- The exponent of the scale. -/
  k : ℕ
  /-- The sign. -/
  sign : ℝ
  /-- The true table. -/
  truth : Environment P J → ZMod P → ZMod P → ℝ
  /-- The estimates, by budget. -/
  est : ℕ → Environment P J → ZMod P → ZMod P → ℝ

/-- The table of a line in a row of exponent `a`. -/
@[expose] noncomputable def RowLine.table (ℓ : RowLine P J) (a m : ℕ) (σ : Environment P J)
    (x y : ZMod P) : ℝ :=
  ℓ.sign * (lineScale P a ℓ.k * ℓ.est m σ x y)

open Classical in
/-- The account of a line: its true contribution to the row. -/
@[expose] noncomputable def RowLine.account (ℓ : RowLine P J) (F : RowFrame P J) (D : ZMod P)
    (x y : ZMod P) : ℝ :=
  ℓ.sign * (lineScale P F.a ℓ.k * conditionalTableMean (F.X D) (F.Y D F.a) ℓ.truth x y)

section Table

variable (F : RowFrame P J) (D : ZMod P) (l K : ℕ) (η ζ : ℝ) {I : Type} (S : Finset I)
  (ℓ : I → RowLine P J) (A : ℕ → Environment P J → ZMod P → ZMod P → ℝ)
  (H : ℝ → ℝ → ℝ → ℝ)

/-- The number of slack groups. -/
@[expose] def groups (M : ℕ) : ℕ := Nat.log 2 M + 1

open Classical in
/-- The compressed row of a source. -/
@[expose] noncomputable def rowState (M : ℕ) (σ : Environment P J) (x : ZMod P) :
    State (ZMod P) :=
  iterate {z | F.Y D F.a σ z} (compatibleCapacity K (groups M)) (fun _ => K)
    (dyadicFloor η (groups M))
    (prefixIncrement (fun j => scheduledPrefix (F.walk D F.a) (F.walk D F.t) l M 2 S
      (fun i => lineOffset F.a (ℓ i).k) (fun i m => (ℓ i).table F.a m) ζ A
      (dyadicSlack (groups M) j)) σ x) ⟨0, fun _ _ => 0⟩ (groups M)

open Classical in
/-- The table of a row function, evaluated on the compressed rows. -/
@[expose] noncomputable def rowTable (M : ℕ) (σ : Environment P J) (x y : ZMod P) : ℝ :=
  H ((rowState F D l K η ζ S ℓ A M σ x).row y 0) ((rowState F D l K η ζ S ℓ A M σ x).row y 1)
    (firstRank {z | F.Y D F.a σ z} K (rowState F D l K η ζ S ℓ A M σ x).defaultValue
      (rowState F D l K η ζ S ℓ A M σ x).row)

open Classical in
/-- The table of a row function, evaluated on the true row of the matrix `G` with the second signal
`q` on the usage mask. -/
@[expose] noncomputable def trueRowTable (G q : Matrix (ZMod P) (ZMod P) ℝ)
    (σ : Environment P J) (x y : ZMod P) : ℝ :=
  H (G x y / rate F.a) (ζ * if F.Y D F.t σ y then q x y else 0)
    (firstRank {z | F.Y D F.a σ z} K 0
      (twoSignalTarget F.terminal (side P F.t) D F.st F.a G q ζ σ x))

end Table

open Classical in
/-- **The error of a row table.** The tables of the lines are bounded by `C₁`, the accounts add up
to the entries and every line is dominated by the entry, up to `K₀`. The errors of the lines and of
the preparation are paid by their scales and budgets, up to `δ`. The constant depends on neither
the rates, nor the budget, nor the sample space. -/
theorem rowTable_rootDistPow_le {e g η₀ T R₀ L ζ scale τ Mass : ℝ} {K : ℕ} (hK : 0 < K)
    (hs : 0 < scale) (hmargin : scale ≤ η₀) (hsmall : |ζ| ≤ scale / 2)
    (hcapscale : scale ≤ T / 10000) (hMass : 0 ≤ Mass) {η : ℝ} (hη : 0 < η) (hηs : η ≤ scale)
    (hη1 : η ≤ 1) (hητ : η ≤ 4096 * τ) (R : ℕ) {K₀ C₁ : ℝ} (hK₀ : 0 ≤ K₀) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℝ → ℝ → ℝ → ℝ}, RowFunction H e g η₀ T R₀ L →
      ∀ (P J : ℕ) [Fact P.Prime] (F : RowFrame P J) (D : ZMod P), D ≠ 0 → ∀ (Hz : Horizon P),
      F.a ≤ Hz.maxExponent →
      ∀ G : Matrix (ZMod P) (ZMod P) ℝ, (∀ x y, 0 ≤ G x y) → (∀ x, ∑ y, G x y ≤ Mass) →
      ∀ (N δ : ℝ), 0 < N → 0 ≤ δ → ∀ (l M : ℕ),
      walkContraction J ^ (2 * l) ≤ ((2 * 256 : ℝ)⁻¹) ^ 4 →
      ∀ {I : Type} (S : Finset I) (ℓ : I → RowLine P J)
        (A₀ : Environment P J → ZMod P → ZMod P → ℝ)
        (A : ℕ → Environment P J → ZMod P → ZMod P → ℝ) (E : I → ℕ → ℝ) (E' : ℕ → ℝ),
      (∀ z, #{i ∈ S | lineOffset F.a (ℓ i).k = z} ≤ R) →
      (∀ i ∈ S, |(ℓ i).sign| = 1) →
      (∀ i ∈ S, ∀ σ x y, (ℓ i).truth σ x y ∈ Set.Icc 0 C₁ ∧
        (¬F.Y D (max F.a (ℓ i).k) σ y → (ℓ i).truth σ x y = 0)) →
      (∀ i ∈ S, ∀ m σ x y, (ℓ i).est m σ x y ∈ Set.Icc 0 C₁ ∧
        (¬F.Y D (max F.a (ℓ i).k) σ y → (ℓ i).est m σ x y = 0)) →
      (∀ i ∈ S, ∀ σ x y, (ℓ i).est 0 σ x y = 0) →
      (∀ x y, ∑ i ∈ S, (ℓ i).account F D x y = G x y / rate F.a) →
      (∀ i ∈ S, ∀ x y, |(ℓ i).account F D x y| ≤ K₀ * (G x y / rate F.a)) →
      (∀ i ∈ S, ∀ m, Admits M (lineOffset F.a (ℓ i).k) m → 0 ≤ E i m ∧
        rootDistPow 4 N (rate F.u) (F.X D) (F.Y D (max F.a (ℓ i).k)) (ℓ i).truth ((ℓ i).est m) ≤
          E i m ^ 4) →
      (∀ i ∈ S, Pays M (lineOffset F.a (ℓ i).k) δ (E i)) →
      (∀ σ x y, A₀ σ x y ∈ Set.Icc 0 C₁) → (∀ m σ x y, A m σ x y ∈ Set.Icc 0 C₁) →
      (∀ σ x y, A 0 σ x y = 0) →
      (∀ m, Admits M 0 m → 0 ≤ E' m ∧
        rootDistPow 4 N (rate F.u) (F.X D) (F.Y D F.a) A₀ (A m) ≤ E' m ^ 4) →
      Pays M 0 δ E' →
      (∀ x y, conditionalTableMean (F.X D) (F.Y D F.t) A₀ x y ∈ Set.Icc 0 1) →
      (∀ x y, G x y / rate F.a ≤ τ → conditionalTableMean (F.X D) (F.Y D F.t) A₀ x y = 0) →
      rootDistPow 4 N (rate F.u) (F.X D) (F.Y D F.a)
        (trueRowTable F D K ζ H G (conditionalTableMean (F.X D) (F.Y D F.t) A₀))
        (rowTable F D l K η ζ S ℓ A H M) ≤ C * δ ^ 4 := by
  obtain ⟨C, hC, hmom⟩ := rowFunction_scheduled_moment (e := e) (g := g) (R₀ := R₀) (L := L)
    hK hs hmargin hsmall hcapscale hMass hη hηs hη1 hητ two_pos (2 * R)
  set Λ : ℝ := lineConst K₀ C₁ ^ (4⁻¹ : ℝ)
  set κ : ℝ := 2 * Λ + 256 * C₁ ^ ((3 : ℝ) / 4) + |ζ| * (256 * C₁ ^ ((3 : ℝ) / 4))
  have hΛ : 0 ≤ Λ := Real.rpow_nonneg (lineConst_nonneg hK₀) _
  have hΛ4 : Λ ^ 4 = lineConst K₀ C₁ := by
    have := Real.rpow_inv_natCast_pow (lineConst_nonneg (C := C₁) hK₀) (n := 4) (by decide)
    simpa using this
  have hκ : 0 ≤ κ := by positivity
  have hprepκ {c : ℝ} (hc : c ≤ 256) : |ζ| * (c * C₁ ^ ((3 : ℝ) / 4)) ≤ κ := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity))
      (abs_nonneg ζ)).trans ?_
    have : 0 ≤ 256 * C₁ ^ ((3 : ℝ) / 4) := by positivity
    dsimp only [κ]
    linarith
  refine ⟨C * κ ^ 4, by positivity, ?_⟩
  intro H hH P J _ F D hD Hz ha G hG hmass N δ hN hδ l M hl I S ℓ A₀ A E E' hR hsign htruth hest
    hest0 haccount hdom hE hpay hA₀ hA hA0 hE' hpay' hq hqzero
  have hu := rate_pos F.u
  have hNu : 0 ≤ N * rate F.u := by positivity
  have hG' (x y : ZMod P) : 0 ≤ G x y / rate F.a := div_nonneg (hG x y) (rate_pos F.a).le
  have hn : 0 < groups M := Nat.succ_pos _
  have hmain := hmom hH P J F.source F.terminal F.ne.symm (side P F.u) (side P F.t) D hD F.ss F.st
    Hz F.a ha (side_anti F.usage_le) G (conditionalTableMean (F.X D) (F.Y D F.t) A₀) hG hmass hq
    hqzero N (rate F.u) (κ * δ) hNu (by positivity) (groups M) hn
    (compatibleCapacity K (groups M)) (fun j _ => (compatibleCapacity_bounds K _ j).1)
    (fun j _ => (compatibleCapacity_bounds K _ j).2) (F.walk D F.a) (F.walk D F.t)
    (walkContraction J) 2 l
    M (walkContraction_nonneg J) (by norm_num) hl (F.walk_le D F.a) (F.walk_le D F.t) S
    (fun i => lineOffset F.a (ℓ i).k) (fun i m => (ℓ i).table F.a m)
    (fun i => (ℓ i).account F D) A ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine (le_of_eq ?_).trans (hmain.trans_eq (by ring))
    rw [rootDistPow_comm, rootDistPow]
    congr 1
  · exact fun z => (hR z).trans (by omega)
  · intro z
    have hsub : {i ∈ S | scaleCutoff 2 (lineOffset F.a (ℓ i).k) ≤ z} ⊆
        (Icc (-((z : ℤ) - 1)) ((z : ℤ) - 1)).biUnion
          fun w => {i ∈ S | lineOffset F.a (ℓ i).k = w} := by
      intro i hi
      obtain ⟨hiS, hiz⟩ := mem_filter.1 hi
      refine mem_biUnion.2 ⟨lineOffset F.a (ℓ i).k, mem_Icc.2 ?_, mem_filter.2 ⟨hiS, rfl⟩⟩
      simp only [scaleCutoff] at hiz
      omega
    refine (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum fun w _ => hR w).trans ?_))
    rw [sum_const, smul_eq_mul, Int.card_Icc]
    have : ((z : ℤ) - 1 + 1 - -((z : ℤ) - 1)).toNat ≤ 2 * z := by omega
    nlinarith
  · intro i hi σ x y
    simp [RowLine.table, hest0 i hi]
  · exact hA0
  · exact haccount
  · -- the means of the lines
    intro i hi j _
    set d := dyadicSlack (groups M) j
    have hpi := hE i hi (lastBudget M d 2 (lineOffset F.a (ℓ i).k)) (admits_lastBudget _ _ _)
    have hmean := rowNormPow_line_mean_le Hz F.ne (Ls := side P F.u) (k := (ℓ i).k) ha (D := D)
      F.ss F.st hN hu hK₀ hG' (fun σ x y => (htruth i hi σ x y).1)
      (fun σ x y => (hest i hi (lastBudget M d 2 (lineOffset F.a (ℓ i).k)) σ x y).1)
      (fun σ x y => (htruth i hi σ x y).2)
      (fun σ x y => (hest i hi (lastBudget M d 2 (lineOffset F.a (ℓ i).k)) σ x y).2)
      (fun x y => by
        have h := hdom i hi x y
        rw [RowLine.account, abs_mul, hsign i hi, one_mul] at h
        exact (le_abs_self _).trans h)
    have hpm := (hpay i hi).mean_le hδ d
    have hb := (binNormCost_pos 4 ((lineOffset F.a (ℓ i).k : ℤ) : ℝ)).le
    calc _ = rowNormPow 4 N (rate F.u) (F.X D) (F.Y D F.a) (fun _ x y => min 1
            (|lineScale P F.a (ℓ i).k * conditionalTableMean (F.X D) (F.Y D F.a)
                ((ℓ i).est (lastBudget M d 2 (lineOffset F.a (ℓ i).k))) x y -
              lineScale P F.a (ℓ i).k * conditionalTableMean (F.X D) (F.Y D F.a) (ℓ i).truth x y| /
              (1 + G x y / rate F.a))) := by
          refine congrArg _ ?_
          funext _ x y
          have hm : rowSliceMean (F.X D) (F.Y D F.a) ((ℓ i).table F.a
              (lastBudget M d 2 (lineOffset F.a (ℓ i).k))) x y = (ℓ i).sign * (lineScale P F.a
                (ℓ i).k * conditionalTableMean (F.X D) (F.Y D F.a)
                  ((ℓ i).est (lastBudget M d 2 (lineOffset F.a (ℓ i).k))) x y) := by
            simp only [rowSliceMean, RowLine.table, conditionalTableMean, ← mul_expect]
          change min 1 (|rowSliceMean (F.X D) (F.Y D F.a) ((ℓ i).table F.a
            (lastBudget M d 2 (lineOffset F.a (ℓ i).k))) x y - _| / _) = _
          rw [hm, RowLine.account]
          rw [← mul_sub, abs_mul, hsign i hi, one_mul]
      _ ≤ _ := hmean
      _ ≤ Λ ^ 4 * binNormCost 4 ((lineOffset F.a (ℓ i).k : ℤ) : ℝ) ^ 4 *
          E i (lastBudget M d 2 (lineOffset F.a (ℓ i).k)) ^ 4 := by
          rw [hΛ4]
          exact mul_le_mul_of_nonneg_left hpi.2
            (mul_nonneg (lineConst_nonneg hK₀) (by positivity))
      _ = (Λ * (binNormCost 4 ((lineOffset F.a (ℓ i).k : ℤ) : ℝ) *
          E i (lastBudget M d 2 (lineOffset F.a (ℓ i).k)))) ^ 4 := by ring
      _ ≤ (κ * δ * (3 / 2) ^ d * scaleMajorant (lineOffset F.a (ℓ i).k)) ^ 4 := by
          have hsm := scaleMajorant_nonneg (lineOffset F.a (ℓ i).k)
          have hp1 := hpi.1
          refine pow_le_pow_left₀ (by positivity) ?_ 4
          calc _ ≤ Λ * (2 * δ * (3 / 2) ^ d * scaleMajorant (lineOffset F.a (ℓ i).k)) :=
                mul_le_mul_of_nonneg_left hpm hΛ
            _ = 2 * Λ * (δ * (3 / 2) ^ d * scaleMajorant (lineOffset F.a (ℓ i).k)) := by ring
            _ ≤ κ * (δ * (3 / 2) ^ d * scaleMajorant (lineOffset F.a (ℓ i).k)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                dsimp only [κ]
                have : 0 ≤ 256 * C₁ ^ ((3 : ℝ) / 4) + |ζ| * (256 * C₁ ^ ((3 : ℝ) / 4)) := by
                  positivity
                linarith
            _ = _ := by ring
  · -- the mean of the preparation
    intro j _
    set d := dyadicSlack (groups M) j
    have hpi := hE' (lastBudget M d 2 0) (admits_lastBudget _ _ _)
    have hprep := rowNormPow_preparation_le (s := 4) (N := N) (u := rate F.u) (X := F.X D)
      (Y := F.Y D F.a) (Yt := F.Y D F.t) (by decide) hNu
      (fun σ y hy => retainedMask_mono F.usage_le hy) ζ (C := C₁) hA₀
      (hA (lastBudget M d 2 0))
    have hpm := hpay'.mean_le hδ d
    have hb0 : binNormCost 4 (((0 : ℤ)) : ℝ) = 1 := by simp [binNormCost]
    have hs0 : scaleMajorant 0 = 1 := by simp [scaleMajorant]
    rw [hb0, one_mul, hs0, mul_one] at hpm
    refine hprep.trans ?_
    have hc4 : ((4 : ℕ) : ℝ) * C₁ ^ ((((4 : ℕ) : ℝ) - 1) / ((4 : ℕ) : ℝ)) =
        4 * C₁ ^ ((3 : ℝ) / 4) := by norm_num
    rw [hc4]
    have hp1 := hpi.1
    calc _ ≤ (|ζ| * (4 * C₁ ^ ((3 : ℝ) / 4))) ^ 4 * E' (lastBudget M d 2 0) ^ 4 :=
          mul_le_mul_of_nonneg_left hpi.2 (by positivity)
      _ = (|ζ| * (4 * C₁ ^ ((3 : ℝ) / 4)) * E' (lastBudget M d 2 0)) ^ 4 := by ring
      _ ≤ _ := by
          refine pow_le_pow_left₀ (by positivity) ?_ 4
          calc _ ≤ |ζ| * (4 * C₁ ^ ((3 : ℝ) / 4)) * (2 * δ * (3 / 2) ^ d) :=
                mul_le_mul_of_nonneg_left hpm (by positivity)
            _ = |ζ| * (8 * C₁ ^ ((3 : ℝ) / 4)) * (δ * (3 / 2) ^ d) := by ring
            _ ≤ κ * (δ * (3 / 2) ^ d) := by
                exact mul_le_mul_of_nonneg_right (hprepκ (by norm_num)) (by positivity)
            _ = _ := by ring
  · -- the differences of the lines
    intro i hi m hm
    have h₁ := hE i hi m (.inr (by omega))
    have h₂ := hE i hi (m + 1) (.inr hm)
    have hsub := rowNormPow_line_sub_le Hz (s := F.source) (t := F.terminal) (Ls := side P F.u)
      (k := (ℓ i).k) ha (D := D) F.ss F.st hN hu h₁.1 h₂.1 (fun σ x y => (htruth i hi σ x y).1)
      (fun σ x y => (hest i hi m σ x y).1) (fun σ x y => (hest i hi (m + 1) σ x y).1)
      (fun σ x y => (hest i hi m σ x y).2) (fun σ x y => (hest i hi (m + 1) σ x y).2) h₁.2 h₂.2
    have hps := (hpay i hi).sub_le hδ hm
    calc _ = rowNormPow 4 N (rate F.u) (F.X D) (F.Y D F.a) (fun σ x y =>
            lineScale P F.a (ℓ i).k * (ℓ i).est (m + 1) σ x y -
              lineScale P F.a (ℓ i).k * (ℓ i).est m σ x y) := by
          simp only [rowNormPow, RowLine.table, ← mul_sub, abs_mul, hsign i hi, one_mul]
          rfl
      _ ≤ _ := hsub
      _ ≤ _ := by
          have hp1 := h₁.1
          have hp2 := h₂.1
          refine pow_le_pow_left₀ (by positivity) ?_ 4
          calc _ = 16 * (4 * C₁ ^ ((3 : ℝ) / 4)) *
                ((2 : ℝ) ^ (max ((lineOffset F.a (ℓ i).k : ℤ) : ℝ) 0) *
                  (E i m + E i (m + 1))) := by ring
            _ ≤ 16 * (4 * C₁ ^ ((3 : ℝ) / 4)) * (4 * δ * 2 ^ (M - (m + 1))) :=
                mul_le_mul_of_nonneg_left hps (by positivity)
            _ = 256 * C₁ ^ ((3 : ℝ) / 4) * (δ * 2 ^ (M - (m + 1))) := by ring
            _ ≤ κ * (δ * 2 ^ (M - (m + 1))) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                dsimp only [κ]
                have : 0 ≤ |ζ| * (256 * C₁ ^ ((3 : ℝ) / 4)) := by positivity
                linarith
            _ = _ := by ring
  · -- the differences of the preparation
    intro m hm
    have h₁ := hE' m (.inr (by omega))
    have h₂ := hE' (m + 1) (.inr hm)
    have hsub := rowNormPow_sub_le_of_rootDistPow hNu hC₁ h₁.1 h₂.1 hA₀ (hA m) (hA (m + 1)) h₁.2
      h₂.2
    have hps := hpay'.sub_le hδ hm
    rw [Int.cast_zero, max_self, Real.rpow_zero, one_mul] at hps
    have hlin : rowNormPow 4 N (rate F.u) (F.X D) (F.Y D F.t)
        (fun σ x y => ζ * A (m + 1) σ x y - ζ * A m σ x y) ≤
        |ζ| ^ 4 * rowNormPow 4 N (rate F.u) (F.X D) (F.Y D F.t)
          (fun σ x y => A (m + 1) σ x y - A m σ x y) :=
      rowNormPow_le_mul hNu fun σ x y _ _ => by rw [← mul_sub, abs_mul, mul_pow]
    have hmono : rowNormPow 4 N (rate F.u) (F.X D) (F.Y D F.t)
        (fun σ x y => A (m + 1) σ x y - A m σ x y) ≤
        rowNormPow 4 N (rate F.u) (F.X D) (F.Y D F.a)
          (fun σ x y => A (m + 1) σ x y - A m σ x y) :=
      rowNormPow_mono_terminal hNu (fun σ y hy => retainedMask_mono F.usage_le hy) _
    refine hlin.trans ((mul_le_mul_of_nonneg_left (hmono.trans hsub) (by positivity)).trans ?_)
    rw [← mul_pow]
    have hp1 := h₁.1
    have hp2 := h₂.1
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    calc _ = |ζ| * (4 * C₁ ^ ((3 : ℝ) / 4)) * (E' m + E' (m + 1)) := by ring
      _ ≤ |ζ| * (4 * C₁ ^ ((3 : ℝ) / 4)) * (4 * δ * 2 ^ (M - (m + 1))) :=
          mul_le_mul_of_nonneg_left hps (by positivity)
      _ = |ζ| * (16 * C₁ ^ ((3 : ℝ) / 4)) * (δ * 2 ^ (M - (m + 1))) := by ring
      _ ≤ κ * (δ * 2 ^ (M - (m + 1))) := by
          exact mul_le_mul_of_nonneg_right (hprepκ (by norm_num)) (by positivity)
      _ = _ := by ring

end Matrix.HierarchyParams.H4RankEnvironment
