/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.LineErrs
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The induction step for tables

If the invariant holds at all smaller budgets, it holds for the tables at the budget.

## Main results

* `exists_taskTable_error`: the error of a row function on the compressed rows of a task.
* `exists_row_step`: the induction step, for the loss of precision per rank large enough.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow NormalizedMoments
open scoped BigOperators

variable (HP : FourthRootHierarchyParams 16 1 16 32 8)

/-- The preparations are bounded by one, and vanish at light entries. -/
private theorem prepTrue_mem {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (B : HierarchyBase HP) (τ : RowTask P HP) (σ : Environment P 3) (x y : ZMod P) :
    prepTrue B τ σ x y ∈ Set.Icc 0 1 ∧
      (τ.matrix B x y / rate τ.frame.a ≤ HP.θ / 2 → prepTrue B τ σ x y = 0) := by
  have hprep : prepTruth τ.frame (copyBase P HP) HP.K (polynomialPrepCutoff4 HP.θ) HP.ρ
      (τ.matrix B) σ x y ∈ Set.Icc 0 1 ∧ (τ.matrix B x y / rate τ.frame.a ≤ HP.θ / 2 →
        prepTruth τ.frame (copyBase P HP) HP.K (polynomialPrepCutoff4 HP.θ) HP.ρ
          (τ.matrix B) σ x y = 0) := by
    refine ⟨⟨mul_nonneg (polynomialPrepCutoff4_nonneg _ _) (HP.ρ_nonneg _),
      (mul_le_of_le_one_left (HP.ρ_nonneg _) (polynomialPrepCutoff4_le_one _ _)).trans
        (HP.ρ_le_one _)⟩,
      fun h => ?_⟩
    rw [prepTruth, atomPrep, polynomialPrepCutoff4_eq_zero HP.θ_pos h, zero_mul]
  have hnarrow : narrowPrep τ.frame (copyBase P HP) HP.K HP.incomingCap (polynomialAuxCutoff4 HP.θ)
      HP.incomingCutoff (polynomialPrepCutoff4 HP.θ) HP.ρ (τ.matrix B) σ x y ∈ Set.Icc 0 1 ∧
      (τ.matrix B x y / rate τ.frame.a ≤ HP.θ / 2 → narrowPrep τ.frame (copyBase P HP) HP.K
        HP.incomingCap (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff (polynomialPrepCutoff4 HP.θ)
          HP.ρ (τ.matrix B) σ x y = 0) := by
    classical
    let gate := columnGate (τ.frame.X (copyBase P HP)) HP.incomingCutoff HP.incomingCap
      (auxTruth τ.frame (copyBase P HP) HP.K (polynomialAuxCutoff4 HP.θ) (τ.matrix B)) σ y
    let prep := prepTruth τ.frame (copyBase P HP) HP.K (polynomialPrepCutoff4 HP.θ) HP.ρ
      (τ.matrix B) σ x y
    change prep * gate ∈ Set.Icc 0 1 ∧
      (τ.matrix B x y / rate τ.frame.a ≤ HP.θ / 2 → prep * gate = 0)
    refine ⟨⟨mul_nonneg hprep.1.1 (incoming_mem _).1,
      (mul_le_of_le_one_left (incoming_mem _).1 hprep.1.2).trans (incoming_mem _).2⟩, fun h => ?_⟩
    exact (congrArg (· * gate) (hprep.2 h)).trans (zero_mul gate)
  obtain ⟨F, l, κ, b⟩ := τ
  cases κ <;> cases b <;> first
    | exact hprep
    | exact hnarrow
    | exact ⟨⟨le_rfl, zero_le_one⟩, fun _ => rfl⟩

private theorem prep_eq_zero {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (B : HierarchyBase HP) (E : ℕ → Estimates P HP) {τ : RowTask P HP}
    (hp : τ.kind.isScore = true ∨ τ.prep = true) (m : ℕ) :
    prepTrue B τ = 0 ∧ prepEst E τ m = 0 := by
  obtain ⟨F, l, κ, b⟩ := τ
  cases κ <;> cases b <;> simp_all [RowKind.isScore, prepTrue, prepEst]

private theorem prep_eq_preparation {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} (B : HierarchyBase HP)
    (E : ℕ → Estimates P HP) {τ : RowTask P HP}
    (hp : ¬(τ.kind.isScore = true ∨ τ.prep = true)) :
    prepTrue B τ = τ.preparation.truth B ∧ ∀ m, prepEst E τ m = (E m).row τ.preparation := by
  obtain ⟨F, l, κ, b⟩ := τ
  cases κ <;> cases b <;> simp_all [RowKind.isScore, prepTrue, prepEst]

open Classical in
/-- **The error of a row function** on the compressed rows of a task. -/
theorem exists_taskTable_error {e g η₀ T R₀ L ζ scale η : ℝ} (hs : 0 < scale)
    (hmargin : scale ≤ η₀) (hsmall : |ζ| ≤ scale / 2) (hcapscale : scale ≤ T / 10000)
    (hη : 0 < η) (hηs : η ≤ scale) (hη1 : η ≤ 1) (hηθ : η ≤ 4096 * (HP.θ / 2)) (pad : ℕ)
    (hd : 2 * entryCap HP ≤ 16 ^ pad) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {H : ℝ → ℝ → ℝ → ℝ}, RowFunction H e g η₀ T R₀ L →
      ∀ {P : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {e₀ : ZMod P → ℝ} {Hz : Horizon P}
        {p : EstimatorParams} {Cb : ℝ} {M : ℕ} {E : ℕ → Estimates P HP} {τ : RowTask P HP},
        StepHyp pad ζ η p B e₀ Hz Cb M E → τ.Ready p B Hz M →
        rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
          (τ.frame.Y (copyBase P HP) τ.frame.a)
          (trueRowTable τ.frame (copyBase P HP) HP.K p.ζ H (τ.matrix B) (secondTrue B τ))
          (taskTable p B E M τ H) ≤ C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 := by
  obtain ⟨c, hc, hpaid⟩ := exists_linePaid HP pad hd
  set c' : ℝ := max c (4 ^ pad)
  have hc' : 0 ≤ c' := le_max_of_le_left hc
  obtain ⟨C, hC, hstep⟩ := rowTable_rootDistPow_le (e := e) (g := g) (R₀ := R₀) (L := L)
    (K := HP.K) (rank_pos HP) hs hmargin hsmall hcapscale (Mass := HP.k)
    (Nat.cast_nonneg _) hη hηs hη1 hηθ (scaleCount HP) (K₀ := domConst HP) (C₁ := lineCap HP)
    (zero_le_one.trans (le_max_left _ _)) lineCap_nonneg
  refine ⟨C * c' ^ 4, by positivity, ?_⟩
  intro H hH P _ B e₀ Hz p Cb M E τ hyp hready
  obtain rfl := hyp.ζ_eq
  obtain rfl := hyp.η_eq
  have hpad := hyp.pad_eq
  have hg := hready.geo
  have hCb0 := hyp.nonneg
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hpay0 : 0 ≤ payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u := payUnit_nonneg hCb0
  obtain ⟨hm0, hm1, _⟩ := matrix_bounds (B := B) hg.fits hg.valid
  have hline := hpaid hyp hready
  have hcap1 : (1 : ℝ) ≤ lineCap HP := one_le_tableCap.trans tableCap_le_lineCap
  let er (ix : LineIx (Fin (HP.m + 1))) (m : ℕ) : ℝ :=
    if h : ix ∈ lineSet p.roof p.pad τ then (hline ix h).choose m else 0
  have her (ix) (h : ix ∈ lineSet p.roof p.pad τ) : er ix = (hline ix h).choose :=
    funext fun m => dite_eq_left h
  have hprep : ∃ e' : ℕ → ℝ, (∀ m, Admits M 0 m → 0 ≤ e' m ∧
      rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
        (τ.frame.Y (copyBase P HP) τ.frame.a) (prepTrue B τ) (prepEst E τ m) ≤ e' m ^ 4) ∧
      Pays M 0 (c' * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u) e' := by
    by_cases hp : τ.kind.isScore = true ∨ τ.prep = true
    · refine ⟨fun _ => 0, fun m _ => ⟨le_rfl, ?_⟩, fun m _ => ?_⟩
      · rw [(prep_eq_zero B E hp m).1, (prep_eq_zero B E hp m).2, rootDistPow_self (by decide)]
        positivity
      · rw [mul_zero]
        exact mul_nonneg (mul_nonneg hc' hpay0) (by positivity)
    · obtain ⟨htrue, hest⟩ := prep_eq_preparation B E hp
      have hb : τ.prep = false := by simpa using (not_or.1 hp).2
      have hpay := pays_child (A := p.A) (M := M) (a := τ.frame.a) (k := τ.frame.a)
        (u := τ.frame.u) (pad := p.pad) hCb0 (rank_preparation τ hb).le le_rfl
        (Nat.le_add_right τ.frame.a _)
      rw [show lineOffset τ.frame.a τ.frame.a = 0 by simp [lineOffset]] at hpay
      refine ⟨_, fun m hm => ?_, hpay.mono (mul_le_mul_of_nonneg_right
        (by rw [hpad]; exact le_max_right _ _) hpay0)⟩
      have hal := allowance_pos p.A m τ.preparation.rank τ.frame.a τ.frame.u
      rw [sub_self, Real.rpow_zero, one_mul, htrue, hest]
      exact ⟨by positivity, (hyp.trusted m (hm.lt hyp.pos)).row τ.preparation
        (ready_preparation hready hm.le)⟩
  obtain ⟨e', he', hpay'⟩ := hprep
  have hprepmem (σ x y) : prepTrue B τ σ x y ∈ Set.Icc 0 (lineCap HP) :=
    ⟨(prepTrue_mem B τ σ x y).1.1, (prepTrue_mem B τ σ x y).1.2.trans hcap1⟩
  have hestmem (m σ x y) : prepEst E τ m σ x y ∈ Set.Icc 0 (lineCap HP) := by
    by_cases hp : τ.kind.isScore = true ∨ τ.prep = true
    · rw [(prep_eq_zero B E hp m).2]
      exact ⟨le_rfl, lineCap_nonneg⟩
    · rw [(prep_eq_preparation B E hp).2 m]
      have hrow := ((hyp.shaped m).row τ.preparation).mem σ x y
      exact ⟨hrow.1, hrow.2.trans tableCap_le_lineCap⟩
  have hest0 (σ x y) : prepEst E τ 0 σ x y = 0 := by
    by_cases hp : τ.kind.isScore = true ∨ τ.prep = true
    · exact congrFun (congrFun (congrFun (prep_eq_zero B E hp 0).2 σ) x) y
    · rw [(prep_eq_preparation B E hp).2 0, hyp.row_zero]
      rfl
  have h := hstep hH P 3 τ.frame (copyBase P HP) hg.base_ne Hz (hg.a_le.trans hg.roof_le)
    (τ.matrix B) hm0 hm1 P (c' * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u) hP
    (mul_nonneg hc' hpay0) p.walk M hyp.walk
    (lineSet p.roof p.pad τ) (lineOf B p.roof E τ) (prepTrue B τ) (prepEst E τ) er e'
    (card_offset_le E _ _) (fun ix _ => line_sign E ix)
    (fun ix _ σ x y => line_truth_mem hg E ix σ x y)
    (fun ix _ m σ x y => line_est_mem (hyp.shaped m) ix σ x y)
    (fun ix _ σ x y => line_est_zero hyp.row_zero ix σ x y)
    (sum_account hg E (by rw [hpad]; exact hd))
    (fun ix hix x y => abs_account_le hg (by rw [hpad]; exact hd) E hix x y)
    (fun ix hix m hm => by
      rw [her ix hix]
      exact (hline ix hix).choose_spec.1 m hm)
    (fun ix hix => by
      rw [her ix hix]
      exact (hline ix hix).choose_spec.2.mono
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hpay0))
    hprepmem hestmem hest0 he' hpay'
    (fun x y => ⟨expect_nonneg fun σ _ => (prepTrue_mem B τ σ x y).1.1,
      expect_le (pair_nonempty τ.frame (copyBase P HP) _ x y)
        fun σ _ => (prepTrue_mem B τ σ x y).1.2⟩)
    (fun x y hxy => expect_eq_zero fun σ _ => (prepTrue_mem B τ σ x y).2 hxy)
  exact h.trans_eq (by ring)

/-- A padding for the bins of a stage. -/
private theorem exists_pad : ∃ pad : ℕ, 2 * entryCap HP ≤ 16 ^ pad := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * entryCap HP) (by norm_num : (1 : ℝ) < 16)
  exact ⟨n, hn.le⟩

open Classical in
/-- **The errors before the gate and of the auxiliary scores**, for all kinds, with one constant. -/
private theorem exists_all_errors : ∃ (pad ζBits ηBits : ℕ) (C : ℝ),
    let ζ : ℝ := (2 ^ ζBits)⁻¹
    let η : ℝ := (2 ^ ηBits)⁻¹
    0 < ζ ∧ 2 * entryCap HP ≤ 16 ^ pad ∧ 0 ≤ C ∧
    ∀ {P : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {e₀ : ZMod P → ℝ} {Hz : Horizon P}
      {p : EstimatorParams} {Cb : ℝ} {M : ℕ} {E : ℕ → Estimates P HP} {τ : RowTask P HP},
      StepHyp pad ζ η p B e₀ Hz Cb M E → τ.Ready p B Hz M →
      rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
        (τ.frame.Y (copyBase P HP) τ.frame.a)
        (trueRowTable τ.frame (copyBase P HP) HP.K p.ζ (taskFn p τ) (τ.matrix B) (secondTrue B τ))
        (taskTable p B E M τ (taskFn p τ)) ≤
          C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 ∧
      rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
        (τ.frame.Y (copyBase P HP) τ.frame.a)
        (trueRowTable τ.frame (copyBase P HP) HP.K p.ζ (fun x _ q => polynomialAuxCutoff4 HP.θ x q)
          (τ.matrix B) (secondTrue B τ))
        (taskTable p B E M τ fun x _ q => polynomialAuxCutoff4 HP.θ x q) ≤
          C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 := by
  obtain ⟨pad, hd⟩ := exists_pad HP
  have hθ := HP.θ_pos
  have hη := HP.η_pos
  have hcap0 : 0 < HP.toHierarchyParams.atomCap := cap_pos HP
  set scale : ℝ := min (min HP.η (HP.θ / 100))
    (min (HP.θ / 10000) (min (1 / 10000) (HP.toHierarchyParams.atomCap / 10000)))
  have hs : 0 < scale := by positivity
  have ⟨hs₁, hs₂, hs₃, hs₄, hs₅⟩ :
      scale ≤ HP.η ∧ scale ≤ HP.θ / 100 ∧ scale ≤ HP.θ / 10000 ∧
      scale ≤ 1 / 10000 ∧ scale ≤ HP.toHierarchyParams.atomCap / 10000 := by
    simp only [scale, min_le_iff, le_refl, true_or, or_true, and_self]
  have hs₆ : scale ≤ max (entryCap HP) 16 / 10000 := by
    linarith [le_max_right (entryCap HP) (16 : ℝ)]
  -- Choose the scales before the error constants so the evaluator can use their exact digits.
  obtain ⟨ζBits, hζBits⟩ := exists_pow_lt_of_lt_one (half_pos hs) (by norm_num : (2 : ℝ)⁻¹ < 1)
  set ζ : ℝ := (2 ^ ζBits)⁻¹
  have hζ : 0 < ζ := by positivity
  have hζs : |ζ| ≤ scale / 2 := by simpa only [abs_of_pos hζ, inv_pow, ζ] using hζBits.le
  obtain ⟨ηBits, hηBits⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < min scale (min 1 (4096 * (HP.θ / 2)))) (by norm_num : (2 : ℝ)⁻¹ < 1)
  set η : ℝ := (2 ^ ηBits)⁻¹
  have hη0 : 0 < η := by positivity
  have ⟨hηs, hη1, hηθ⟩ : η ≤ scale ∧ η ≤ 1 ∧ η ≤ 4096 * (HP.θ / 2) := by
    simpa only [inv_pow, le_min_iff] using hηBits.le
  obtain ⟨L₁, hL₁⟩ := exists_prep_rowFunction HP
  obtain ⟨L₂, hL₂⟩ := exists_score_rowFunction HP
  obtain ⟨L₃, hL₃⟩ := exists_rowFunction HP hζ
  obtain ⟨L₄, hL₄, hL₅⟩ := exists_bin_rowFunction HP hζ pad
  obtain ⟨L₆, hL₆⟩ := exists_aux_rowFunction HP
  have mkErr (e g R₀ L : ℝ) {η₀ T : ℝ} (hm : scale ≤ η₀) (hc : scale ≤ T / 10000) :=
    exists_taskTable_error HP (e := e) (g := g) (R₀ := R₀) (L := L)
      hs hm hζs hc hη0 hηs hη1 hηθ pad hd
  obtain ⟨C₁, hC₁, h₁⟩ := mkErr (HP.θ / 2) HP.η₂ 2 L₁ hs₁ hs₃
  obtain ⟨C₂, hC₂, h₂⟩ := mkErr HP.δ₀ HP.η₂ 2 L₂ hs₁ hs₃
  obtain ⟨C₃, hC₃, h₃⟩ := mkErr HP.θ HP.η₂
    (2 * HP.Q HP.toHierarchyParams.atomCap ^ (4⁻¹ : ℝ)) L₃ hs₁ hs₅
  obtain ⟨C₄, hC₄, h₄⟩ := mkErr (1 / 2) HP.η₂ (2 * (1 + max (entryCap HP) 16)) L₄ hs₁ hs₆
  obtain ⟨C₅, hC₅, h₅⟩ := mkErr (HP.θ / 8) (HP.θ / 50) 1 L₆ hs₂ hs₃
  refine ⟨pad, ζBits, ηBits, C₁ + C₂ + C₃ + C₄ + C₅, hζ, hd, by positivity, ?_⟩
  intro P _ B e₀ Hz p Cb M E τ hyp hready
  have hpζ : p.ζ = ζ := hyp.ζ_eq
  rw [← hpζ] at hL₃ hL₄ hL₅
  have hle {C x : ℝ} (hx : x ≤ C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4)
      (hC : C ≤ C₁ + C₂ + C₃ + C₄ + C₅) :=
    hx.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  refine ⟨?_, hle (h₅ hL₆ hyp hready) (by linarith)⟩
  rcases hb : τ.prep with _ | _
  · cases hk : τ.kind <;> simp only [taskFn, hk, hb, RowTask.entryFn]
    · exact hle (h₄ (hL₅ τ.frame.a) hyp hready) (by linarith)
    · exact hle (h₄ (hL₄ τ.stage τ.frame.a _ (hyp.pad_eq ▸ hready.pad (hk ▸ rfl))) hyp hready)
        (by linarith)
    · exact hle (h₃ hL₃ hyp hready) (by linarith)
    · exact hle (h₃ hL₃ hyp hready) (by linarith)
    · exact hle (h₂ hL₂ hyp hready) (by linarith)
  · cases hk : τ.kind with
    | score _ => simpa only [taskFn, hk, hb] using hle (h₂ hL₂ hyp hready) (by linarith)
    | _ => simpa only [taskFn, hk, hb] using hle (h₁ hL₁ hyp hready) (by linarith)

open Classical in
/-- The multiplier of a narrow task, from the detectors at a budget just below. -/
private theorem mult_error {Lγ : NNReal} (hγ : LipschitzWith Lγ fun t => HP.γ t ^ (4⁻¹ : ℝ))
    {pad : ℕ} {ζ η : ℝ} {P : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {e₀ : ZMod P → ℝ}
    {Hz : Horizon P} {p : EstimatorParams} {Cb : ℝ} {M : ℕ} {E : ℕ → Estimates P HP}
    {τ : RowTask P HP} (hyp : StepHyp pad ζ η p B e₀ Hz Cb M E) (hready : τ.Ready p B Hz M)
    (hn : τ.detectors.isSome = true) :
    rate τ.frame.a / rate τ.frame.u * vertexNormPow 4 P (rate τ.frame.a)
      (τ.frame.Y (copyBase P HP) τ.frame.a) (fun σ y =>
        trueMult B τ y ^ (4⁻¹ : ℝ) - taskMult E M τ σ y ^ (4⁻¹ : ℝ)) ≤
      (Lγ * (2 * HP.k) * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u) ^ 4 := by
  have hM := hyp.pos
  have hCb0 := hyp.nonneg
  have hLγ : (0 : ℝ) ≤ Lγ := Lγ.coe_nonneg
  have hpay0 : 0 ≤ payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u := payUnit_nonneg hCb0
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hg := hready.geo
  have ha := hg.narrow hn
  obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.1 hn
  rcases hb : τ.prep with _ | _
  · have htrue : trueMult B τ = fun y => HP.γ (B.detMax P τ.stage n y) := by
      funext y
      simp only [trueMult, hn', hb]
    have hest : taskMult E M τ = fun σ y => HP.γ (maxVec (fun i => (E (M - 1)).vec
        (terminalDetector τ.frame τ.stage i)) n σ y) := by
      funext σ y
      simp only [taskMult, hn', hb]
    let ev (i : ℕ) : ℝ := Cb * allowance p.A (M - 1)
      ((terminalDetector τ.frame τ.stage i).rank HP.k) τ.stage τ.stage
    have hev (i : ℕ) : 0 ≤ ev i := mul_nonneg hCb0 (allowance_pos _ _ _ _ _).le
    have hvec (i : ℕ) (hi : i < n) : vertexNormPow 4 P (rate τ.stage)
        (retainedMask τ.frame.terminal (side P τ.stage) (copyBase P HP) τ.frame.st)
        (fun σ y => B.detVec P τ.stage i y - (E (M - 1)).vec
          (terminalDetector τ.frame τ.stage i) σ y) ≤ ev i ^ 4 := by
      have hrk := rank_multiplier τ hn' hi hg.valid hb
      exact (hyp.trusted (M - 1) (by omega)).vec (terminalDetector τ.frame τ.stage i)
        (ready_detector (p := p) (B := B) (Hz := Hz) (l := τ.stage) (u := τ.frame.u) (M := M)
          (m := M - 1) hg.base_ne hg.roof_le hg.fits hg.stage_le_u hready.u_le (Nat.sub_le _ _)
          hrk.1)
    have hmax := vertexNormPow_max_le (B := B) (P := P) (N := P) (u := rate τ.stage)
      (X := retainedMask τ.frame.terminal (side P τ.stage) (copyBase P HP) τ.frame.st)
      (mul_nonneg hP.le (rate_pos τ.stage).le) hLγ (l := τ.stage) (n := n)
      (v := fun i => (E (M - 1)).vec (terminalDetector τ.frame τ.stage i))
      (w := fun σ y => HP.γ (B.detMax P τ.stage n y) ^ (4⁻¹ : ℝ) - HP.γ (maxVec (fun i =>
        (E (M - 1)).vec (terminalDetector τ.frame τ.stage i)) n σ y) ^ (4⁻¹ : ℝ))
      (fun σ y => by simpa only [Real.dist_eq] using hγ.dist_le_mul _ _)
      (fun i _ => hev i) hvec
    have hnk : n ≤ HP.k := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · omega
      · have := (rank_multiplier τ hn' (Nat.sub_lt h0 one_pos) hg.valid hb).1
        omega
    rw [htrue, hest, ha, rate_div_eq_pow]
    refine (mul_le_mul_of_nonneg_left hmax (by positivity)).trans ?_
    rw [← mul_pow]
    have hsum0 : 0 ≤ ∑ i ∈ range n, ev i := sum_nonneg fun i _ => hev i
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    have hone (i : ℕ) (hi : i ∈ range n) :
        (2 : ℝ) ^ ((τ.frame.u : ℝ) - τ.stage) * ev i ≤
          2 * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u := by
      have hrk := (rank_multiplier τ hn' (mem_range.1 hi) hg.valid hb).2
      have hal := allowance_le (A := p.A) (M := M) (a := τ.frame.a) (pad := 0) hrk hg.stage_le_u
        (by rw [ha]; omega : τ.stage ≤ τ.frame.a + 0) (M - 1) (by omega)
      rw [pow_zero, one_mul] at hal
      calc _ = Cb * ((2 : ℝ) ^ ((τ.frame.u : ℝ) - τ.stage) * allowance p.A (M - 1)
            ((terminalDetector τ.frame τ.stage i).rank HP.k) τ.stage τ.stage) := by
            dsimp only [ev]; ring
        _ ≤ Cb * (2 * (((2 : ℝ) ^ p.A)⁻¹ * allowance p.A M τ.rank τ.frame.a τ.frame.u)) :=
            mul_le_mul_of_nonneg_left hal hCb0
        _ = _ := by unfold payUnit; ring
    calc _ = Lγ * ∑ i ∈ range n, (2 : ℝ) ^ ((τ.frame.u : ℝ) - τ.stage) * ev i := by sum_ring
      _ ≤ Lγ * ∑ _i ∈ range n, 2 * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u :=
          mul_le_mul_of_nonneg_left (sum_le_sum hone) hLγ
      _ = Lγ * (2 * n) * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u := by
          sum_ring [card_range]
      _ ≤ _ := by
          have : (n : ℝ) ≤ HP.k := by exact_mod_cast hnk
          rw [← ha]
          gcongr
  · have htrue (y : ZMod P) : trueMult B τ y = 1 := by simp only [trueMult, hn', hb]
    have hest (σ) (y : ZMod P) : taskMult E M τ σ y = 1 := by simp only [taskMult, hn', hb]
    simp only [htrue, hest, sub_self, vertexNormPow, abs_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
      expect_const_zero, mul_zero]
    positivity

open Classical in
/-- **The induction step for tables.** -/
theorem exists_row_step : ∃ (pad ζBits ηBits : ℕ) (C : ℝ),
    let ζ : ℝ := (2 ^ ζBits)⁻¹
    let η : ℝ := (2 ^ ηBits)⁻¹
    0 < ζ ∧ 2 * entryCap HP ≤ 16 ^ pad ∧ 0 ≤ C ∧
    ∀ {P : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {e₀ : ZMod P → ℝ} {Hz : Horizon P}
      {p : EstimatorParams} {Cb : ℝ} {M : ℕ} {E : ℕ → Estimates P HP} {τ : RowTask P HP},
      StepHyp pad ζ η p B e₀ Hz Cb M E → HP.K * tableCap HP * 16 ≤ Cb ^ 4 →
      C ≤ ((2 : ℝ) ^ p.A) ^ 4 → τ.Ready p B Hz M →
      rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
        (τ.frame.Y (copyBase P HP) τ.frame.a) (τ.truth B) (rowEst p B E M τ) ≤
          (Cb * allowance p.A M τ.rank τ.frame.a τ.frame.u) ^ 4 := by
  obtain ⟨pad, ζBits, ηBits, C, hζ, hd, hC, herr⟩ := exists_all_errors HP
  obtain ⟨⟨Lγ, hγ⟩, -⟩ := HP.cutoff_roots HP.γ (by simp)
  obtain ⟨Li, hi⟩ := HP.incomingCutoff_root
  have hcap : (0 : ℝ) ≤ tableCap HP := zero_le_one.trans one_le_tableCap
  have hKc : (0 : ℝ) ≤ HP.incomingCap := Nat.cast_nonneg _
  set D : ℝ := 8 * (C + 16 * tableCap HP * HP.incomingCap * (256 * Li ^ 4 * C +
    (Lγ * (2 * HP.k)) ^ 4))
  have hD : C ≤ D := by
    have : 0 ≤ 16 * tableCap HP * HP.incomingCap * (256 * Li ^ 4 * C + (Lγ * (2 * HP.k)) ^ 4) := by
      positivity
    dsimp only [D]
    linarith
  refine ⟨pad, ζBits, ηBits, D, hζ, hd, hC.trans hD, ?_⟩
  intro P _ B e₀ Hz p Cb M E τ hyp hCb4 hA hready
  have hCb0 := hyp.nonneg
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hNu : (0 : ℝ) ≤ P * rate τ.frame.u := mul_nonneg hP.le (rate_pos _).le
  have hal := allowance_pos p.A M τ.rank τ.frame.a τ.frame.u
  have hpζ0 : 0 < p.ζ := hyp.ζ_eq ▸ hζ
  by_cases hopen : Open p.A M τ.rank τ.frame.a τ.frame.u
  swap
  · have hest : rowEst p B E M τ = 0 := funext fun _ => funext fun _ => funext fun _ =>
      (ite_eq_right hopen)
    rw [hest]
    exact row_closed_le hCb0 hCb4 hready hopen
  have hfinal {x : ℝ} (hx : x ≤ D * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4) :
      x ≤ (Cb * allowance p.A M τ.rank τ.frame.a τ.frame.u) ^ 4 := by
    refine hx.trans ?_
    have hA1 : D / ((2 : ℝ) ^ p.A) ^ 4 ≤ 1 := div_le_one_of_le₀ hA (by positivity)
    calc D * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 = D / ((2 : ℝ) ^ p.A) ^ 4 *
          (Cb * allowance p.A M τ.rank τ.frame.a τ.frame.u) ^ 4 := by
          unfold payUnit
          field_simp
      _ ≤ 1 * (Cb * allowance p.A M τ.rank τ.frame.a τ.frame.u) ^ 4 := by gcongr
      _ = _ := one_mul _
  obtain ⟨hpre, haux⟩ := herr hyp hready
  have hmask : rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
      (τ.frame.Y (copyBase P HP) τ.frame.a) (preTruth p B τ) (preTable p B E M τ) ≤
        C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 := by
    refine ((rowNormPow_le_mul (c := 1) hNu fun σ x y _ _ => ?_).trans_eq (one_mul _)).trans hpre
    rw [one_mul, preTruth_eq, preTable_eq]
    split_ifs
    · simp
    · exact le_rfl
  have hest (σ x y) : rowEst p B E M τ σ x y = preTable p B E M τ σ x y *
      if τ.detectors.isSome then taskGate p B E M τ σ y * taskMult E M τ σ y else 1 := by
    rw [rowEst, ite_eq_left hopen]
  by_cases hn : τ.detectors.isSome = true
  swap
  · have htr : τ.truth B = preTruth p B τ := funext fun σ => funext fun x => funext fun y => by
      simp only [truth_eq p B τ hpζ0.ne', hn, Bool.false_eq_true, ↓reduceIte, mul_one]
    have her : rowEst p B E M τ = preTable p B E M τ :=
      funext fun σ => funext fun x => funext fun y => by
        simp only [hest, hn, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [htr, her]
    exact hfinal (hmask.trans (mul_le_mul_of_nonneg_right hD (by positivity)))
  -- a narrow task
  obtain ⟨_, _, _, _, hH, -⟩ := exists_taskFn_rowFunction p hpζ0 τ
  have hpre0 (σ x y) : 0 ≤ preTruth p B τ σ x y := by
    rw [preTruth_eq]
    split_ifs
    exacts [le_rfl, hH.nonneg _ _ _]
  have hauxmem (x q : ℝ) : polynomialAuxCutoff4 HP.θ x q ∈ Set.Icc 0 1 :=
    ⟨polynomialAuxCutoff4_nonneg _ _ _, polynomialAuxCutoff4_le_one _ _ _⟩
  have haux' : rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
      (τ.frame.Y (copyBase P HP) τ.frame.a)
      (auxTruth τ.frame (copyBase P HP) HP.K (polynomialAuxCutoff4 HP.θ) (τ.matrix B))
      (taskTable p B E M τ fun x _ q => polynomialAuxCutoff4 HP.θ x q) ≤
        C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 := by
    have htr : auxTruth τ.frame (copyBase P HP) HP.K (polynomialAuxCutoff4 HP.θ) (τ.matrix B) =
        trueRowTable τ.frame (copyBase P HP) HP.K p.ζ
          (fun x _ q => polynomialAuxCutoff4 HP.θ x q) (τ.matrix B) (secondTrue B τ) :=
      funext fun σ => funext fun x => funext fun y => by
        have hr := firstRank_target τ.frame (copyBase P HP) HP.K (τ.matrix B) (secondTrue B τ)
          p.ζ σ x
        simp only [auxTruth, auxScore, trueRowTable, hr, rankOf]
    rw [htr]
    exact haux
  have hnar := rootDistPow_narrow_le (N := P) (u := rate τ.frame.u) (f := rate τ.frame.a)
    (X := τ.frame.X (copyBase P HP)) (Y := τ.frame.Y (copyBase P HP) τ.frame.a) hP
    (rate_pos τ.frame.u) (rate_pos τ.frame.a) (k := HP.incomingCap) HP.incomingCap_pos
    Li.coe_nonneg (τ := HP.incomingCutoff) incoming_mem
    (fun a b => by simpa only [Real.dist_eq] using hi.dist_le_mul a b)
    (A := preTruth p B τ) (A' := preTable p B E M τ) (C := tableCap HP)
    (I := auxTruth τ.frame (copyBase P HP) HP.K (polynomialAuxCutoff4 HP.θ) (τ.matrix B))
    (I' := taskTable p B E M τ fun x _ q => polynomialAuxCutoff4 HP.θ x q)
    (g := fun _ => trueMult B τ) (g' := taskMult E M τ) hpre0 (preTable_mem p hpζ0 B E M τ)
    (fun _ _ _ => hauxmem _ _) (fun _ _ _ => hauxmem _ _) (fun _ => trueMult_mem B τ)
    (taskMult_mem E M τ)
    (fun σ y _ => (le_of_eq (congrArg _ (filter_congr fun x _ => by
      simp only [truth_eq p B τ hpζ0.ne', hn, ↓reduceIte, trueGate]))).trans
        ((shape_truth B τ).col σ y hn))
    (fun σ y _ => (le_of_eq (congrArg _ (filter_congr fun x _ => by
      simp only [hest, hn, ↓reduceIte, taskGate]))).trans
        ((shape_rowEst p hpζ0 B E M τ).col σ y hn))
  have htr : τ.truth B = fun σ x y => preTruth p B τ σ x y *
      (columnGate (τ.frame.X (copyBase P HP)) HP.incomingCutoff HP.incomingCap
        (auxTruth τ.frame (copyBase P HP) HP.K (polynomialAuxCutoff4 HP.θ) (τ.matrix B)) σ y *
        trueMult B τ y) := funext fun σ => funext fun x => funext fun y => by
    simp only [truth_eq p B τ hpζ0.ne', hn, ↓reduceIte, trueGate]
  have her : rowEst p B E M τ = fun σ x y => preTable p B E M τ σ x y *
      (columnGate (τ.frame.X (copyBase P HP)) HP.incomingCutoff HP.incomingCap
        (taskTable p B E M τ fun x _ q => polynomialAuxCutoff4 HP.θ x q) σ y *
        taskMult E M τ σ y) := funext fun σ => funext fun x => funext fun y => by
    simp only [hest, hn, ↓reduceIte, taskGate]
  rw [htr, her]
  refine hfinal (hnar.trans ?_)
  have hmult := mult_error HP hγ hyp hready hn
  rw [mul_pow] at hmult
  calc _ ≤ 8 * (C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4 +
        16 * tableCap HP * HP.incomingCap *
        (256 * Li ^ 4 * (C * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4) +
          (Lγ * (2 * HP.k)) ^ 4 * payUnit p.A Cb M τ.rank τ.frame.a τ.frame.u ^ 4)) := by gcongr
    _ = _ := by ring

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
