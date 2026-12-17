/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredCommonState
import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredCoordinateInformation
import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredGoodCoordinates
import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredGoodNormalization
import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredLocalUnitary
import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredPriorTraceDeviation
import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredNoisyStates
import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredNormalizationWeights
import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredPreparedState
import CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson
-- The steering fixture computes the internal `checkedAlice` and `checkedBob` effects.
import all CslibFrontier.Computability.PCP.TwoProverGame.AveragedAnswerStates
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.QuantumPinsker

/-! # Anchoring the CHSH game -/

set_option linter.privateModule false

open Cslib.PCP.TwoProverGame
open scoped unitInterval Real ENNReal Cslib.Probability.PMF

private noncomputable def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

example : (chsh.anchored half).questions (none, none) = 1 / 4 := by
  rw [anchored_questions_apply]
  norm_num [half, ENNReal.ofReal_div_of_pos]
  rw [← ENNReal.inv_pow]
  norm_num

example : (chsh.anchored half).value = 15 / 16 := by
  rw [value_anchored, value_chsh]
  norm_num [half]

example : (chsh.anchored half).quantumValue = 1 - (1 - Real.cos (π / 8) ^ 2) / 4 := by
  rw [quantumValue_anchored, quantumValue_chsh]
  norm_num [half]
  ring

open Cslib.PCP.AnchoredDependency
open Cslib.Probability.PMF (conditionalSnd)

/-- With anchor rate one half, the two-anchor probability used in the transcript bound
is at least one eighth. This gives an unscaled comparison after a win in copy zero. -/
example (S : Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
    (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 2))
    (hW : ∃ r ∈ winsOnChecked chsh half ({0} : Finset (Fin 2)),
      r ∈ (transcriptLaw chsh half {0} S).support) :
    let C : Finset (Fin 2) := {0}
    let P := transcriptLaw chsh half C S
    let W := winsOnChecked chsh half C
    let Q := P.filter W hW
    let p := (P.toOuterMeasure W).toReal
    let m := Fintype.card {i : Fin 2 // i ∉ C}
    let ε₁ := Real.sqrt (m * Real.log (1 / p) / 2)
    let ε₂ := Real.sqrt (m * Real.log (Fintype.card (C → Bool × Bool) / p) / 2)
    (∑ j : {i : Fin 2 // i ∉ C},
      dist (questionsAndAnchoredRest chsh half C Q j) (questionsAndRest chsh half C Q j)) ≤
        9 * (2 * ε₁ + ε₂) := by
  dsimp only
  have h := (sum_dist_anchoredRest_given_wins chsh half {0} S hW).2
  have hw : (half : ℝ) ^ 2 / 2 = 1 / 8 := by norm_num [half]
  rw [hw] at h
  linarith

/-- With anchor rate one half, replacing the selected trial by an independent prior draw
after a win in copy zero, while keeping the winning remaining transcript, costs at most
`38 * ε₁ + 18 * ε₂` in summed distance. -/
example (S : Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
    (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 2))
    (hW : ∃ r ∈ winsOnChecked chsh half ({0} : Finset (Fin 2)),
      r ∈ (transcriptLaw chsh half {0} S).support) :
    let C : Finset (Fin 2) := {0}
    let P := transcriptLaw chsh half C S
    let W := winsOnChecked chsh half C
    let Q := P.filter W hW
    let p := (P.toOuterMeasure W).toReal
    let m := Fintype.card {i : Fin 2 // i ∉ C}
    let ε₁ := Real.sqrt (m * Real.log (1 / p) / 2)
    let ε₂ := Real.sqrt (m * Real.log (Fintype.card (C → Bool × Bool) / p) / 2)
    (∑ j : {i : Fin 2 // i ∉ C}, dist (Q.map fun r => (freeTrials C r j, restTranscript C j r))
      (priorTrialAndRest chsh half C Q j)) ≤ 38 * ε₁ + 18 * ε₂ := by
  dsimp only
  have h := sum_dist_trial_rest_independent_given_wins chsh half {0} S hW
  have hw : (half : ℝ) ^ 2 / 2 = 1 / 8 := by norm_num [half]
  rw [hw] at h
  linarith

/-- A checked-answer branch of the two-copy experiment has a nonzero vector whenever
the conditional law of the actual transcript gives those answers positive mass. -/
example (S : Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
    (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 2))
    (j : {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))})
    (t : RestQuestions (Option Bool) (Option Bool) {0} j)
    (ht : t ∈ (restQuestionsLaw chsh half {0} j).support)
    (hq : (none, none) ∈ ((law chsh.questions half).map Prod.snd).support)
    (hans : (fun _ => (true, true)) ∈
      (conditionalSnd (observedCheckedAnswers chsh half {0} S j) ((none, none), t)).support) :
    checkedVectorGivenRest chsh half {0} S j t (none, none)
      (fun _ => true) (fun _ => true) ≠ 0 := by
  have h := norm_checkedVectorGivenRest_sq_observed chsh half {0} S j t (none, none)
    (fun _ => true) (fun _ => true) ht hq
  have hmass := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hans) (PMF.apply_ne_top _ _)
  intro hz
  rw [hz, norm_zero, zero_pow (by decide)] at h
  linarith


/-- With final anchoring probability one half, the extra erasure behind a left
message weighs the anchor branch by one quarter. -/
example (S : Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
    (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 2))
    (j : {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))})
    (t : RestQuestions (Option Bool) (Option Bool) {0} j)
    (ht : t ∈ (restQuestionsLaw chsh half {0} j).support)
    (hm : Sum.inl (some true) ∈ ((law chsh.questions half).map Prod.fst).support)
    (hy : none ∈ (bobGivenMessage chsh.questions half (Sum.inl (some true))).support)
    (a b : ({0} : Finset (Fin 2)) → Bool) :
    (conditionalSnd (observedCheckedAnswersByBob chsh half {0} S j)
      ((Sum.inl (some true), none), t) (fun i => (a i, b i))).toReal =
      1 / 4 * ‖checkedVectorGivenRest chsh half {0} S j t (none, none) a b‖ ^ 2 +
        3 / 4 * ‖checkedVectorGivenRest chsh half {0} S j t (some true, none) a b‖ ^ 2 := by
  rw [← norm_checkedVectorGivenBob_sq chsh half {0} S j t _ _ a b ht hm hy,
    norm_checkedVectorGivenBob_sq_inl, coe_noise]
  norm_num [half]

open Cslib.Quantum (IsDensityMatrix POVM bell classicalQuantumMarginal classicalQuantumState
  mutualInformation norm_bell normalizeDensity partialTraceRight pureState)

private noncomputable def acceptingGame : Cslib.PCP.TwoProverGame Bool Bool Bool Bool :=
  ⟨chsh.questions, fun _ _ _ _ => True⟩

/-- Two-copy Bell-pair steering strategy: Alice always answers `false`, while Bob measures
his half of the Bell pair in the computational basis and flips the reported bit whenever his
unchecked coordinate `1` is not an anchor. On a supported checked-answer branch, Bob's
unchecked question therefore steers Alice's reduced state between `|0⟩⟨0|` and `|1⟩⟨1|`. -/
private noncomputable def anchoredSteering :
    Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
      (Fin 2 → Bool) (Fin 2 → Bool) Bool Bool where
  state := bell
  norm_state := norm_bell
  alice _ := POVM.const (fun _ => false)
  bob y := (POVM.basis : POVM Bool Bool).map (fun b _ => if (y 1).isSome then !b else b)

private theorem acceptingGame_winsOnChecked {n : ℕ} {C : Finset (Fin n)} :
    winsOnChecked acceptingGame half C = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  rintro ⟨⟨t, a⟩, u⟩
  change ∀ i : C,
    (acceptingGame.anchored half).accepts (t.questions i).1 (t.questions i).2 (a i).1 (a i).2
  intro i
  rw [anchored_accepts]
  cases (t.questions i).1 <;> cases (t.questions i).2 <;> trivial

private theorem anchoredSteering_checkedAlice_effect (x : Fin 2 → Option Bool) :
    (anchoredSteering.checkedAlice ({0} : Finset (Fin 2)) x).effect (fun _ => false) = 1 := by
  classical
  simp only [Cslib.PCP.QuantumStrategy.checkedAlice, POVM.map_effect, Finset.sum_filter,
    anchoredSteering, POVM.const]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp
  · intro a _ ha
    simp [ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem anchoredSteering_checkedBob_effect (y : Fin 2 → Option Bool) :
    (anchoredSteering.checkedBob ({0} : Finset (Fin 2)) y).effect (fun _ => false) =
      Matrix.single (y 1).isSome (y 1).isSome 1 := by
  classical
  simp only [Cslib.PCP.QuantumStrategy.checkedBob, POVM.map_effect, Finset.sum_filter,
    anchoredSteering, POVM.basis_effect]
  have hinner (c : Bool) :
      (∑ b : Fin 2 → Bool, if (fun i : ({0} : Finset (Fin 2)) => b i) = (fun _ => false) then
        if (fun _ : Fin 2 => if (y 1).isSome then !c else c) = b then
          Matrix.single c c (1 : ℂ) else 0 else 0) =
      if c = (y 1).isSome then Matrix.single c c 1 else 0 := by
    rw [Finset.sum_eq_single (fun _ => if (y 1).isSome then !c else c)]
    · cases (y 1).isSome <;> cases c <;> simp [funext_iff]
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  trans (∑ b : Fin 2 → Bool, ∑ c : Bool,
      if (fun i : ({0} : Finset (Fin 2)) => b i) = (fun _ => false) then
        if (fun _ : Fin 2 => if (y 1).isSome then !c else c) = b then
          Matrix.single c c (1 : ℂ) else 0 else 0)
  · refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_comm]
  simp only [hinner, Fintype.sum_bool]
  cases (y 1).isSome <;> simp

open scoped Kronecker MatrixOrder ComplexOrder

private theorem anchoredSteering_vector (p : PMF (Fin 2 → Option Bool))
    (y : Fin 2 → Option Bool) :
    anchoredSteering.averagedCheckedVector ({0} : Finset (Fin 2)) p (PMF.pure y)
      (fun _ => false) (fun _ => false) =
      (Real.sqrt 2)⁻¹ • EuclideanSpace.single ((y 1).isSome, (y 1).isSome) (1 : ℂ) := by
  classical
  let C : Finset (Fin 2) := {0}
  let L := POVM.mixture p (anchoredSteering.checkedAlice C)
  let R := POVM.mixture (PMF.pure y) (anchoredSteering.checkedBob C)
  let a : C → Bool := fun _ => false
  have hl : L.effect a = 1 := by
    simp only [L, POVM.mixture_effect, a, C, anchoredSteering_checkedAlice_effect,
      ← Finset.sum_smul, Cslib.Probability.PMF.sum_toReal, one_smul]
  have hr : R.effect a = Matrix.single (y 1).isSome (y 1).isSome 1 := by
    simp only [R, POVM.mixture_effect, PMF.pure_apply]
    rw [Finset.sum_eq_single y]
    · simp [a, C, anchoredSteering_checkedBob_effect]
    · intro y' _ hy'
      simp [hy']
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsl : L.sqrtEffect a = 1 := by
    rw [POVM.sqrtEffect, hl, CFC.sqrt_one]
  have hsr : R.sqrtEffect a = Matrix.single (y 1).isSome (y 1).isSome 1 := by
    apply (CFC.sqrt_eq_iff _ _ (R.posSemidef a).nonneg ?_).2
    · rw [hr, Matrix.single_mul_single_same, one_mul]
    · rw [← hr]
      exact (R.posSemidef a).nonneg
  rw [anchoredSteering.averagedCheckedVector_eq,
    show (POVM.mixture p (anchoredSteering.checkedAlice C)).sqrtEffect a = 1 from hsl,
    show (POVM.mixture (PMF.pure y) (anchoredSteering.checkedBob C)).sqrtEffect a =
      Matrix.single (y 1).isSome (y 1).isSome 1 from hsr]
  apply WithLp.ofLp_injective
  funext z
  rcases z with ⟨i, j⟩
  cases (y 1).isSome <;> cases i <;> cases j <;>
    simp [anchoredSteering, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.one_apply, Matrix.single_apply, Cslib.Quantum.bell_apply]

private theorem anchoredSteering_alice_block (p : PMF (Fin 2 → Option Bool))
    (y : Fin 2 → Option Bool) :
    normalizeDensity (partialTraceRight (pureState
      (anchoredSteering.averagedCheckedVector ({0} : Finset (Fin 2)) p (PMF.pure y)
        (fun _ => false) (fun _ => false)))) = Matrix.single (y 1).isSome (y 1).isSome 1 := by
  have hv (b : Bool) : partialTraceRight (pureState
      (EuclideanSpace.single (b, b) (1 : ℂ))) = Matrix.single b b 1 := by
    ext i j
    cases b <;> cases i <;> cases j <;>
      simp [Cslib.Quantum.pureState_apply, PiLp.single_apply]
  rw [anchoredSteering_vector, Cslib.Quantum.pureState_real_smul,
    ← algebraMap_smul ℂ _ (pureState _), Cslib.Quantum.partialTraceRight_smul, algebraMap_smul,
    Cslib.Quantum.normalizeDensity_smul, hv, Cslib.Quantum.normalizeDensity_apply,
    Matrix.trace_single_eq_same]
  · simp
  · positivity

private theorem anchoredSteering_branch_pos (p : PMF (Fin 2 → Option Bool))
    (y : Fin 2 → Option Bool) :
    0 < (p.bind fun x => (PMF.pure y).bind fun t =>
      anchoredSteering.checkedAnswers ({0} : Finset (Fin 2)) x t)
      (fun _ => false, fun _ => false) := by
  have hreal : 0 < ((p.bind fun x => (PMF.pure y).bind fun t =>
      anchoredSteering.checkedAnswers ({0} : Finset (Fin 2)) x t)
      (fun _ => false, fun _ => false)).toReal := by
    rw [← anchoredSteering.norm_averagedCheckedVector_sq, anchoredSteering_vector, norm_smul]
    exact sq_pos_of_pos (mul_pos (norm_pos_iff.mpr (inv_ne_zero (by positivity :
      Real.sqrt 2 ≠ 0))) (by simp))
  exact (ENNReal.toReal_pos_iff.mp hreal).1

private theorem withTop_mul_nonneg {a : ℝ} (ha : 0 ≤ a) {b : WithTop ℝ} (hb : 0 ≤ b) :
    (0 : WithTop ℝ) ≤ (a : WithTop ℝ) * b := by
  cases b with
  | top =>
    rcases ha.eq_or_lt with rfl | hpos
    · simp
    · rw [WithTop.mul_top (WithTop.coe_ne_zero.mpr hpos.ne')]
      exact le_top
  | coe r =>
    exact WithTop.coe_le_coe.mpr (mul_nonneg ha (WithTop.coe_le_coe.mp hb))

private theorem withTop_mul_pos {a : ℝ} (ha : 0 < a) {b : WithTop ℝ} (hb : 0 < b) :
    (0 : WithTop ℝ) < (a : WithTop ℝ) * b := by
  cases b with
  | top =>
    rw [WithTop.mul_top (WithTop.coe_ne_zero.mpr ha.ne')]
    exact WithTop.coe_lt_top 0
  | coe r =>
    exact WithTop.coe_lt_coe.mpr (mul_pos ha (WithTop.coe_lt_coe.mp hb))

open Cslib.Quantum (sumConditionalTraceNormSq)

private theorem sum_pos_of_mem {α β : Type*} [Fintype α] [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] {f : α → β} (hnn : ∀ a, 0 ≤ f a) {a₀ : α} (hpos : 0 < f a₀) :
    0 < ∑ a, f a :=
  lt_of_lt_of_le hpos (Finset.single_le_sum (fun a _ => hnn a) (Finset.mem_univ a₀))

private theorem exists_mem_support_ne {X M : Type*} {q : PMF X} {ρ : X → M} (ref : M)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ q.support) (hx₂ : x₂ ∈ q.support) (hne : ρ x₁ ≠ ρ x₂) :
    ∃ x ∈ q.support, ρ x ≠ ref := by
  by_cases h1 : ρ x₁ = ref
  · exact ⟨x₂, hx₂, fun h2 => hne (h1.trans h2.symm)⟩
  · exact ⟨x₁, hx₁, h1⟩

private theorem mutualInformation_pos_of_ne {X ι : Type*} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι] (q : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ q.support) (hx₂ : x₂ ∈ q.support) (hne : ρ x₁ ≠ ρ x₂) :
    (0 : WithTop ℝ) < mutualInformation (classicalQuantumState q ρ) := by
  rw [Cslib.Quantum.mutualInformation_classicalQuantumState q hρ]
  let avg := partialTraceRight (classicalQuantumState q ρ)
  have havg : IsDensityMatrix avg :=
    (Cslib.Quantum.isDensityMatrix_classicalQuantumState q hρ).partialTraceRight
  obtain ⟨x₀, hx₀, hne₀⟩ := exists_mem_support_ne avg hx₁ hx₂ hne
  have hq₀ : (0 : ℝ) < (q x₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hx₀) (PMF.apply_ne_top _ _)
  have htn : (0 : ℝ) < (ρ x₀ - avg).traceNorm :=
    lt_of_le_of_ne (Matrix.traceNorm_nonneg _)
      (Ne.symm (mt (Matrix.traceNorm_eq_zero_iff _).mp (sub_ne_zero.mpr hne₀)))
  have hrel : (0 : WithTop ℝ) < Cslib.Quantum.relativeEntropy (ρ x₀) avg :=
    lt_of_lt_of_le
      (WithTop.coe_lt_coe.mpr (by positivity : (0 : ℝ) < (ρ x₀ - avg).traceNorm ^ 2 / 2))
      (Cslib.Quantum.traceNorm_sub_sq_div_two_le_relativeEntropy (hρ x₀) havg)
  exact sum_pos_of_mem (fun x => withTop_mul_nonneg ENNReal.toReal_nonneg
    (Cslib.Quantum.relativeEntropy_nonneg (hρ x) havg)) (withTop_mul_pos hq₀ hrel)

private theorem sum_traceNorm_sub_sq_pos_of_ne {X ι : Type*} [Fintype X] [Fintype ι]
    [DecidableEq ι] (q : PMF X) (ρ : X → Matrix ι ι ℂ) (ref : Matrix ι ι ℂ) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ q.support) (hx₂ : x₂ ∈ q.support) (hne : ρ x₁ ≠ ρ x₂) :
    0 < ∑ x, (q x).toReal * (ρ x - ref).traceNorm ^ 2 := by
  obtain ⟨x₀, hx₀, hne₀⟩ := exists_mem_support_ne ref hx₁ hx₂ hne
  refine sum_pos_of_mem (a₀ := x₀) (fun x => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    (mul_pos ?_ (pow_pos ?_ 2))
  · exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hx₀) (PMF.apply_ne_top _ _)
  · exact lt_of_le_of_ne (Matrix.traceNorm_nonneg _)
      (Ne.symm (mt (Matrix.traceNorm_eq_zero_iff _).mp (sub_ne_zero.mpr hne₀)))

private theorem quantumMarginalGivenMap_of_injective {X Y ι : Type*} [Fintype X]
    [DecidableEq X] (q : PMF X) (ρ : X → Matrix ι ι ℂ) {f : X → Y}
    (hf : f.Injective) {x : X} (hx : x ∈ q.support) :
    Cslib.Quantum.quantumMarginalGivenMap q ρ f (f x) = ρ x := by
  classical
  have h := Cslib.Quantum.smul_quantumMarginalGivenMap q ρ f (f x)
  have hfib : Finset.univ.filter (fun z => f z = f x) = {x} := by
    ext
    simp [hf.eq_iff]
  have hmap : (q.map f) (f x) = q x := by
    rw [PMF.map_apply, tsum_eq_single x fun z hz => by simp [hf.eq_iff, Ne.symm hz]]
    simp
  rw [hfib, Finset.sum_singleton, hmap] at h
  exact smul_right_injective _
    (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hx) (PMF.apply_ne_top _ _)).ne' h

/-- Two supported values of a single revealed coordinate with different states at one
transcript stay supported and distinct after conditioning on that coordinate. -/
private theorem marginal_ne_of_ne {T X ι : Type*} [Fintype X] [DecidableEq X]
    (P : PMF (T × (Fin 1 → X))) {ρ : T × (Fin 1 → X) → Matrix ι ι ℂ} {t₀ : T}
    {x₁ x₂ : Fin 1 → X} (h₁ : (t₀, x₁) ∈ P.support) (h₂ : (t₀, x₂) ∈ P.support)
    (hne : ρ (t₀, x₁) ≠ ρ (t₀, x₂)) :
    0 < ((P.map Prod.fst) t₀).toReal ∧
      x₁ 0 ∈ ((conditionalSnd P t₀).map fun x => x 0).support ∧
      x₂ 0 ∈ ((conditionalSnd P t₀).map fun x => x 0).support ∧
      Cslib.Quantum.quantumMarginalGivenMap (conditionalSnd P t₀) (fun x => ρ (t₀, x))
          (fun x => x 0) (x₁ 0) ≠
        Cslib.Quantum.quantumMarginalGivenMap (conditionalSnd P t₀) (fun x => ρ (t₀, x))
          (fun x => x 0) (x₂ 0) := by
  have ht₀ : t₀ ∈ (P.map Prod.fst).support := (PMF.mem_support_map_iff _ _ _).mpr ⟨_, h₁, rfl⟩
  have hc {x : Fin 1 → X} (hx : (t₀, x) ∈ P.support) : x ∈ (conditionalSnd P t₀).support :=
    (Cslib.Probability.PMF.mem_support_conditionalSnd_iff P t₀ ht₀ x).mpr hx
  have hinj : Function.Injective fun x : Fin 1 → X => x 0 :=
    fun x y h => funext fun i => by rwa [Fin.fin_one_eq_zero i]
  refine ⟨ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ht₀) (PMF.apply_ne_top _ _),
    (PMF.mem_support_map_iff _ _ _).mpr ⟨x₁, hc h₁, rfl⟩,
    (PMF.mem_support_map_iff _ _ _).mpr ⟨x₂, hc h₂, rfl⟩, ?_⟩
  rwa [quantumMarginalGivenMap_of_injective _ _ hinj (hc h₁),
    quantumMarginalGivenMap_of_injective _ _ hinj (hc h₂)]

/-- Two supported revealed values with different states at one transcript give positive
transcript-averaged information about that revealed coordinate. -/
private theorem sum_mutualInformation_pos_of_ne {T X ι : Type*} [Fintype T] [Fintype X]
    [DecidableEq X] [Fintype ι] [DecidableEq ι] (P : PMF (T × (Fin 1 → X)))
    {ρ : T × (Fin 1 → X) → Matrix ι ι ℂ} (hρ : ∀ z, IsDensityMatrix (ρ z)) {t₀ : T}
    {x₁ x₂ : Fin 1 → X} (h₁ : (t₀, x₁) ∈ P.support) (h₂ : (t₀, x₂) ∈ P.support)
    (hne : ρ (t₀, x₁) ≠ ρ (t₀, x₂)) :
    (0 : WithTop ℝ) < ∑ t, (((P.map Prod.fst) t).toReal : WithTop ℝ) *
      mutualInformation (classicalQuantumMarginal (conditionalSnd P t)
        (fun x => ρ (t, x)) (fun x => x 0)) := by
  obtain ⟨hpt, hx₁, hx₂, hne'⟩ := marginal_ne_of_ne P h₁ h₂ hne
  have hσ (t : T) := Cslib.Quantum.isDensityMatrix_quantumMarginalGivenMap (conditionalSnd P t)
    (fun x => hρ (t, x)) (fun x => x 0)
  simp only [Cslib.Quantum.classicalQuantumMarginal_eq_state]
  refine sum_pos_of_mem (a₀ := t₀) (fun t => withTop_mul_nonneg ENNReal.toReal_nonneg ?_)
    (withTop_mul_pos hpt (mutualInformation_pos_of_ne _ (hσ t₀) hx₁ hx₂ hne'))
  rw [Cslib.Quantum.mutualInformation_classicalQuantumState _ (hσ t)]
  exact Finset.sum_nonneg fun b _ => withTop_mul_nonneg ENNReal.toReal_nonneg
    (Cslib.Quantum.relativeEntropy_nonneg (hσ t b)
      (Cslib.Quantum.isDensityMatrix_classicalQuantumState _ (hσ t)).partialTraceRight)

/-- The trace-norm counterpart of `sum_mutualInformation_pos_of_ne`. -/
private theorem sumConditionalTraceNormSq_pos_of_ne {T X ι : Type*} [Fintype T] [Fintype X]
    [DecidableEq X] [Fintype ι] [DecidableEq ι] (P : PMF (T × (Fin 1 → X)))
    {ρ : T × (Fin 1 → X) → Matrix ι ι ℂ} {t₀ : T} {x₁ x₂ : Fin 1 → X}
    (h₁ : (t₀, x₁) ∈ P.support) (h₂ : (t₀, x₂) ∈ P.support) (hne : ρ (t₀, x₁) ≠ ρ (t₀, x₂)) :
    0 < sumConditionalTraceNormSq P ρ := by
  obtain ⟨hpt, hx₁, hx₂, hne'⟩ := marginal_ne_of_ne P h₁ h₂ hne
  simp only [sumConditionalTraceNormSq, Cslib.Quantum.conditionalTraceNormSq]
  refine sum_pos_of_mem (a₀ := t₀) (fun t => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))) (mul_pos hpt ?_)
  simpa only [Fintype.sum_unique, Fin.default_eq_zero] using
    sum_traceNorm_sub_sq_pos_of_ne _ _ _ hx₁ hx₂ hne'

/-- Every supported anchor pair of the CHSH questions arises from a noisy message that also
supports a double anchor; both checked questions being anchors is then a supported prefix. -/
private theorem exists_info_mem_support {q : Option Bool × Option Bool}
    (hq : q ∈ (Cslib.Probability.PMF.anchorPair chsh.questions half half).support) :
    ∃ m₀, (m₀, q) ∈ (law chsh.questions half).support ∧
      (m₀, (none, none)) ∈ (law chsh.questions half).support ∧
      m₀ ∈ ((law chsh.questions half).map Prod.fst).support ∧
      (⟨fun _ => (none, none), fun _ => m₀⟩ : Cslib.PCP.ParallelRepetition.Revealed
        (Option Bool) (Option Bool) ({0} : Finset (Fin 2))) ∈
        (infoLaw acceptingGame half ({0} : Finset (Fin 2))).support := by
  rw [← map_snd_law] at hq
  obtain ⟨⟨m₀, q'⟩, hmq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
  have hm0 : m₀ ∈ ((law chsh.questions half).map Prod.fst).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨_, hmq, rfl⟩
  refine ⟨m₀, hmq, ?_, hm0, ?_⟩
  · rw [PMF.mem_support_iff]
    refine ne_of_gt (lt_of_lt_of_le ?_ (law_bothAnchors_le chsh.questions half m₀))
    have h1 : 0 < ((law chsh.questions half).map Prod.fst) m₀ :=
      pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hm0)
    have h2 : (0 : ENNReal) < ENNReal.ofReal (noise half : ℝ) := by
      rw [coe_noise]
      norm_num [half]
    have h3 : (0 : ENNReal) < ENNReal.ofReal (half : ℝ) := by norm_num [half]
    exact ENNReal.mul_pos (ENNReal.mul_pos h1.ne' h2.ne').ne' h3.ne'
  · have hq0 : (none, none) ∈ (acceptingGame.anchored half).questions.support := by
      rw [PMF.mem_support_iff, anchored_questions_apply]
      norm_num [half]
    simp only [infoLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    exact ⟨fun _ => (none, none), (Cslib.Probability.PMF.mem_support_pi_iff _ _).mpr fun _ => hq0,
      fun _ => m₀, (Cslib.Probability.PMF.mem_support_pi_iff _ _).mpr fun _ => hm0, rfl⟩

/-- Revealing a free Bob question `none` or `some false` after a double-anchored checked
coordinate leaves Alice in two different supported reduced states. -/
private theorem anchoredSteering_witness
    (e : Fin 1 ≃ {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))})
    (hW : ∃ z ∈ winsOnChecked acceptingGame half ({0} : Finset (Fin 2)),
      z ∈ (transcriptLaw acceptingGame half ({0} : Finset (Fin 2)) anchoredSteering).support)
    {ρ : _ → Matrix Bool Bool ℂ}
    (hblock : ∀ t a b y,
      ((t, a, b), y) ∈ (((transcriptLaw acceptingGame half ({0} : Finset (Fin 2))
        anchoredSteering).filter (winsOnChecked acceptingGame half ({0} : Finset (Fin 2))) hW).map
        (bobTranscriptProjection ({0} : Finset (Fin 2)) e)).support →
      ρ ((t, a, b), y) = normalizeDensity (partialTraceRight (pureState
        (anchoredSteering.averagedCheckedVector ({0} : Finset (Fin 2))
          (aliceQuestionsGivenInfo acceptingGame half ({0} : Finset (Fin 2)) t)
          (PMF.pure (completeBobQuestions ({0} : Finset (Fin 2)) e t y)) a b)))) :
    let P := ((transcriptLaw acceptingGame half ({0} : Finset (Fin 2))
      anchoredSteering).filter (winsOnChecked acceptingGame half ({0} : Finset (Fin 2))) hW).map
      (bobTranscriptProjection ({0} : Finset (Fin 2)) e)
    ∃ t₀ y₁ y₂, (t₀, y₁) ∈ P.support ∧ (t₀, y₂) ∈ P.support ∧ ρ (t₀, y₁) ≠ ρ (t₀, y₂) := by
  dsimp only
  classical
  let C : Finset (Fin 2) := {0}
  let T := transcriptLaw acceptingGame half C anchoredSteering
  let W := winsOnChecked acceptingGame half C
  let P := (T.filter W hW).map (bobTranscriptProjection C e)
  have hns : (none, some false) ∈
      (Cslib.Probability.PMF.anchorPair chsh.questions half half).support := by
    rw [← anchored_questions chsh half, PMF.mem_support_iff, anchored_questions_apply]
    have hchsh : (chsh.questions.map Prod.snd) false ≠ 0 := by
      rw [← PMF.mem_support_iff, PMF.mem_support_map_iff]
      exact ⟨(false, false), by norm_num [chsh], rfl⟩
    exact mul_ne_zero (mul_ne_zero (by norm_num [half]) (by norm_num [half])) hchsh
  obtain ⟨m₀, hm₀_some, hm₀_none, hm0, ht0⟩ := exists_info_mem_support hns
  let t₀ : Cslib.PCP.ParallelRepetition.Revealed (Option Bool) (Option Bool) C :=
    ⟨fun _ => (none, none), fun _ => m₀⟩
  let a₀ : C → Bool := fun _ => false
  let y₁ : Fin 1 → Option Bool := fun _ => none
  let y₂ : Fin 1 → Option Bool := fun _ => some false
  have hfilter_eq : T.filter W hW = T := by
    ext z
    simp only [show W = Set.univ from acceptingGame_winsOnChecked, PMF.filter_apply,
      Set.indicator_univ, PMF.tsum_coe, inv_one, mul_one]
  have hP_eq : P = T.map (bobTranscriptProjection C e) := by
    simp only [P, hfilter_eq]
  have hP_apply (y : Fin 1 → Option Bool) :
      P ((t₀, a₀, a₀), y) =
        (infoLaw acceptingGame half C t₀ *
          bobQuestionGivenInfo acceptingGame half C t₀ (e 0) (y 0)) *
        ((aliceQuestionsGivenInfo acceptingGame half C t₀).bind fun x =>
          (PMF.pure (completeBobQuestions C e t₀ y)).bind fun q =>
            anchoredSteering.checkedAnswers C x q) (a₀, a₀) := by
    have hmap :=
      map_transcriptLaw_eq_checkedAnswersWithLabel acceptingGame half C anchoredSteering e
    have hproj : P ((t₀, a₀, a₀), y) =
        (T.map (fun ((t, a), u) =>
          ((t, fun j => (u (e j)).2), (Prod.fst ∘ a, Prod.snd ∘ a)))) ((t₀, y), (a₀, a₀)) := by
      rw [hP_eq, PMF.map_apply, PMF.map_apply]
      refine tsum_congr ?_
      rintro ⟨⟨t, a⟩, u⟩
      have hiff : ((t₀, a₀, a₀), y) = bobTranscriptProjection C e ((t, a), u) ↔
          ((t₀, y), a₀, a₀) = ((t, fun j => (u (e j)).2), Prod.fst ∘ a, Prod.snd ∘ a) := by
        simp only [bobTranscriptProjection, questionTranscriptProjection, Prod.mk.injEq]
        exact ⟨fun ⟨⟨ht, ha⟩, hy⟩ => ⟨⟨ht, hy⟩, ha⟩, fun ⟨⟨ht, hy⟩, ha⟩ => ⟨⟨ht, ha⟩, hy⟩⟩
      by_cases h1 : ((t₀, a₀, a₀), y) = bobTranscriptProjection C e ((t, a), u)
      · simp only [h1, hiff.mp h1, ite_true]
      · simp only [h1, mt hiff.mpr h1, ite_false]
    rw [hproj, hmap, Cslib.PCP.QuantumStrategy.checkedAnswersWithLabel_apply,
      Cslib.Probability.PMF.bind_map_prodMk_apply, Cslib.Probability.PMF.pi_apply,
      Fintype.prod_unique, Fin.default_eq_zero]
  have hbob_pos (y : Option Bool)
      (hy : (m₀, (none, y)) ∈ (law chsh.questions half).support) :
      0 < bobQuestionGivenInfo acceptingGame half C t₀ (e 0) y := by
    rw [bobQuestionGivenInfo, show t₀.halves (e 0) = m₀ from rfl,
      show acceptingGame.questions = chsh.questions from rfl]
    rw [law_eq_bind_messages, PMF.mem_support_bind_iff] at hy
    obtain ⟨m', -, hy'⟩ := hy
    rw [PMF.mem_support_map_iff] at hy'
    obtain ⟨⟨x', y'⟩, hxy', heq⟩ := hy'
    rcases Prod.mk.inj heq with ⟨rfl, hqeq⟩
    rcases Prod.mk.inj hqeq with ⟨rfl, rfl⟩
    rw [PMF.mem_support_bind_iff] at hxy'
    obtain ⟨x'', -, hy''⟩ := hxy'
    rw [PMF.mem_support_map_iff] at hy''
    obtain ⟨y'', hy'', heq'⟩ := hy''
    rcases Prod.mk.inj heq' with ⟨-, rfl⟩
    exact pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hy'')
  have hsup (y : Fin 1 → Option Bool)
      (hy : (m₀, (none, y 0)) ∈ (law chsh.questions half).support) :
      ((t₀, a₀, a₀), y) ∈ P.support := by
    rw [PMF.mem_support_iff, hP_apply]
    exact mul_ne_zero (mul_ne_zero ((PMF.mem_support_iff _ _).mp ht0)
      (ne_of_gt (hbob_pos (y 0) hy)))
      (ne_of_gt (anchoredSteering_branch_pos _ _))
  have hsup1 : ((t₀, a₀, a₀), y₁) ∈ P.support := hsup y₁ hm₀_none
  have hsup2 : ((t₀, a₀, a₀), y₂) ∈ P.support := hsup y₂ hm₀_some
  have hcomplete (y : Fin 1 → Option Bool) : completeBobQuestions C e t₀ y 1 = y 0 := by
    rw [completeBobQuestions_apply_notMem C e t₀ y (by decide), Fin.fin_one_eq_zero (e.symm _)]
  refine ⟨_, y₁, y₂, hsup1, hsup2, ?_⟩
  rw [hblock t₀ a₀ a₀ y₁ hsup1, anchoredSteering_alice_block, hcomplete y₁,
    hblock t₀ a₀ a₀ y₂ hsup2, anchoredSteering_alice_block, hcomplete y₂]
  intro heq
  have := congrArg (fun M : Matrix Bool Bool ℂ => M false false) heq
  simp [y₁, y₂] at this

private theorem anchoredSteering_sum_pos
    (e : Fin 1 ≃ {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))})
    (hW : ∃ z ∈ winsOnChecked acceptingGame half ({0} : Finset (Fin 2)),
      z ∈ (transcriptLaw acceptingGame half ({0} : Finset (Fin 2)) anchoredSteering).support)
    {ρ : _ → Matrix Bool Bool ℂ}
    (hρ : ∀ z, IsDensityMatrix (ρ z))
    (hblock : ∀ t a b y,
      ((t, a, b), y) ∈ (((transcriptLaw acceptingGame half ({0} : Finset (Fin 2))
        anchoredSteering).filter (winsOnChecked acceptingGame half ({0} : Finset (Fin 2))) hW).map
        (bobTranscriptProjection ({0} : Finset (Fin 2)) e)).support →
      ρ ((t, a, b), y) = normalizeDensity (partialTraceRight (pureState
        (anchoredSteering.averagedCheckedVector ({0} : Finset (Fin 2))
          (aliceQuestionsGivenInfo acceptingGame half ({0} : Finset (Fin 2)) t)
          (PMF.pure (completeBobQuestions ({0} : Finset (Fin 2)) e t y)) a b)))) :
    let P := ((transcriptLaw acceptingGame half ({0} : Finset (Fin 2))
      anchoredSteering).filter (winsOnChecked acceptingGame half ({0} : Finset (Fin 2))) hW).map
      (bobTranscriptProjection ({0} : Finset (Fin 2)) e)
    (0 : WithTop ℝ) < ∑ t, (((P.map Prod.fst) t).toReal : WithTop ℝ) *
      mutualInformation (classicalQuantumMarginal (conditionalSnd P t)
        (fun y => ρ (t, y)) (fun y => y 0)) := by
  obtain ⟨t₀, y₁, y₂, h₁, h₂, hne⟩ := anchoredSteering_witness e hW hblock
  exact sum_mutualInformation_pos_of_ne _ hρ h₁ h₂ hne

/-- A two-copy Bell steering strategy with one checked and one unchecked coordinate keeps
the density-matrix and supported-branch characterization and attains strictly positive
coordinate information within the `log 4` budget. -/
example :
    let C : Finset (Fin 2) := {0}
    let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
    let T := transcriptLaw acceptingGame half C anchoredSteering
    let W := winsOnChecked acceptingGame half C
    ∃ hW : ∃ z ∈ W, z ∈ T.support,
      let P := (T.filter W hW).map (bobTranscriptProjection C e)
      ∃ ρ : _ → Matrix Bool Bool ℂ,
        (∀ z, IsDensityMatrix (ρ z)) ∧
        (∀ t a b y, ((t, a, b), y) ∈ P.support →
          ρ ((t, a, b), y) = normalizeDensity (partialTraceRight (pureState
            (anchoredSteering.averagedCheckedVector C
              (aliceQuestionsGivenInfo acceptingGame half C t)
              (PMF.pure (completeBobQuestions C e t y)) a b)))) ∧
        (0 : WithTop ℝ) < (∑ t, (((P.map Prod.fst) t).toReal : WithTop ℝ) *
          mutualInformation (classicalQuantumMarginal (conditionalSnd P t)
            (fun y => ρ (t, y)) (fun y => y 0))) ∧
        (∑ t, (((P.map Prod.fst) t).toReal : WithTop ℝ) *
          mutualInformation (classicalQuantumMarginal (conditionalSnd P t)
            (fun y => ρ (t, y)) (fun y => y 0))) ≤ (Real.log 4 : ℝ) := by
  dsimp only
  let C : Finset (Fin 2) := {0}
  let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
  let T := transcriptLaw acceptingGame half C anchoredSteering
  let W := winsOnChecked acceptingGame half C
  have hW : ∃ z ∈ W, z ∈ T.support := by
    rw [show W = Set.univ from acceptingGame_winsOnChecked]
    obtain ⟨z, hz⟩ := T.support_nonempty
    exact ⟨z, Set.mem_univ _, hz⟩
  obtain ⟨ρ, hρ, hblock, hbound⟩ := exists_anchored_coordinateInformation_le_after_wins
    acceptingGame half C anchoredSteering e hW
  have hcard : Fintype.card ((C → Bool) × (C → Bool)) = 4 := by decide
  have hmass : (transcriptLaw acceptingGame half C anchoredSteering).toOuterMeasure
      (winsOnChecked acceptingGame half C) = 1 := by
    rw [acceptingGame_winsOnChecked, PMF.toOuterMeasure_apply,
      Set.indicator_univ, PMF.tsum_coe]
  refine ⟨hW, ρ, hρ, hblock, anchoredSteering_sum_pos e hW hρ hblock, ?_⟩
  simpa only [Fintype.sum_unique, Fin.default_eq_zero, hcard, Nat.cast_ofNat, hmass,
    ENNReal.toReal_one, Real.log_one, sub_zero] using hbound

/-- The same steering strategy keeps the density-matrix and supported-branch
characterization for Alice's register and attains strictly positive squared trace
deviation within the `2 * log 4` budget. -/
example :
    let C : Finset (Fin 2) := {0}
    let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
    let T := transcriptLaw acceptingGame half C anchoredSteering
    let W := winsOnChecked acceptingGame half C
    ∃ hW : ∃ z ∈ W, z ∈ T.support,
      let P := (T.filter W hW).map (bobTranscriptProjection C e)
      ∃ ρ : _ → Matrix Bool Bool ℂ,
        (∀ z, IsDensityMatrix (ρ z)) ∧
        (∀ t a b y, ((t, a, b), y) ∈ P.support →
          ρ ((t, a, b), y) = normalizeDensity (partialTraceRight (pureState
            (anchoredSteering.averagedCheckedVector C
              (aliceQuestionsGivenInfo acceptingGame half C t)
              (PMF.pure (completeBobQuestions C e t y)) a b)))) ∧
        0 < sumConditionalTraceNormSq P ρ ∧
        sumConditionalTraceNormSq P ρ ≤ 2 * Real.log 4 := by
  dsimp only
  let C : Finset (Fin 2) := {0}
  let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
  let T := transcriptLaw acceptingGame half C anchoredSteering
  let W := winsOnChecked acceptingGame half C
  have hW : ∃ z ∈ W, z ∈ T.support := by
    rw [show W = Set.univ from acceptingGame_winsOnChecked]
    obtain ⟨z, hz⟩ := T.support_nonempty
    exact ⟨z, Set.mem_univ _, hz⟩
  obtain ⟨ρ, hρ, hblock, hbound⟩ := exists_alice_sum_conditionalTraceNormSq_le_after_wins
    acceptingGame half C anchoredSteering e hW
  have hcard : Fintype.card ((C → Bool) × (C → Bool)) = 4 := by decide
  have hmass : (transcriptLaw acceptingGame half C anchoredSteering).toOuterMeasure
      (winsOnChecked acceptingGame half C) = 1 := by
    rw [acceptingGame_winsOnChecked, PMF.toOuterMeasure_apply,
      Set.indicator_univ, PMF.tsum_coe]
  obtain ⟨t₀, y₁, y₂, h₁, h₂, hne⟩ := anchoredSteering_witness e hW hblock
  refine ⟨hW, ρ, hρ, hblock, sumConditionalTraceNormSq_pos_of_ne _ h₁ h₂ hne, ?_⟩
  simpa only [hcard, Nat.cast_ofNat, hmass, ENNReal.toReal_one, Real.log_one, sub_zero] using hbound

open Cslib.Quantum (partialTraceLeft)

/-- Two-qubit Bell state embedded in unequal local dimensions `Fin 2 × Fin 3`. -/
private noncomputable def bell23 : EuclideanSpace ℂ (Fin 2 × Fin 3) :=
  (Real.sqrt 2)⁻¹ • (EuclideanSpace.single (0, 0) 1 + EuclideanSpace.single (1, 1) 1)

private theorem norm_bell23 : ‖bell23‖ = 1 := by
  have hsq : ‖EuclideanSpace.single ((0 : Fin 2), (0 : Fin 3)) (1 : ℂ) +
      EuclideanSpace.single (1, 1) 1‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, PiLp.single_apply]
    norm_num
  rw [bell23, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    show ‖EuclideanSpace.single ((0 : Fin 2), (0 : Fin 3)) (1 : ℂ) +
      EuclideanSpace.single (1, 1) 1‖ = Real.sqrt 2 from by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]]
  exact inv_mul_cancel₀ (by positivity)

/-- Two-copy unequal-dimension (`Fin 2 × Fin 3`) steering strategy: Alice measures her qubit
and flips the reported bit whenever her unchecked coordinate `1` is not an anchor, while Bob
always answers `false`. Alice's free question therefore steers Bob's 3-dimensional reduced
state between `|0⟩⟨0|` and `|1⟩⟨1|`. -/
private noncomputable def anchoredBobSteering :
    Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
      (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 3) where
  state := bell23
  norm_state := norm_bell23
  alice x := (POVM.basis : POVM (Fin 2) (Fin 2)).map
    (fun i _ => if (x 1).isSome then i == 0 else i != 0)
  bob _ := POVM.const (fun _ => false)

private theorem anchoredBobSteering_checkedAlice_effect (x : Fin 2 → Option Bool) :
    (anchoredBobSteering.checkedAlice ({0} : Finset (Fin 2)) x).effect (fun _ => false) =
      Matrix.single (if (x 1).isSome then (1 : Fin 2) else 0)
        (if (x 1).isSome then (1 : Fin 2) else 0) 1 := by
  classical
  simp only [Cslib.PCP.QuantumStrategy.checkedAlice, POVM.map_effect, Finset.sum_filter,
    anchoredBobSteering, POVM.basis_effect]
  have hinner (c : Fin 2) :
      (∑ a : Fin 2 → Bool, if (fun i : ({0} : Finset (Fin 2)) => a i) = (fun _ => false) then
        if (fun _ : Fin 2 => if (x 1).isSome then c == 0 else c != 0) = a then
          Matrix.single c c (1 : ℂ) else 0 else 0) =
      if c = (if (x 1).isSome then 1 else 0) then Matrix.single c c 1 else 0 := by
    rw [Finset.sum_eq_single (fun _ => if (x 1).isSome then c == 0 else c != 0)]
    · cases (x 1).isSome <;> fin_cases c <;> simp [funext_iff]
    · intro a _ ha
      simp [Ne.symm ha]
    · intro h
      exact absurd (Finset.mem_univ _) h
  trans (∑ a : Fin 2 → Bool, ∑ c : Fin 2,
      if (fun i : ({0} : Finset (Fin 2)) => a i) = (fun _ => false) then
        if (fun _ : Fin 2 => if (x 1).isSome then c == 0 else c != 0) = a then
          Matrix.single c c (1 : ℂ) else 0 else 0)
  · refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_comm]
  simp only [hinner, Fin.sum_univ_two]
  cases (x 1).isSome <;> simp

private theorem anchoredBobSteering_checkedBob_effect (y : Fin 2 → Option Bool) :
    (anchoredBobSteering.checkedBob ({0} : Finset (Fin 2)) y).effect (fun _ => false) = 1 := by
  classical
  simp only [Cslib.PCP.QuantumStrategy.checkedBob, POVM.map_effect, Finset.sum_filter,
    anchoredBobSteering, POVM.const]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem anchoredBobSteering_vector (x : Fin 2 → Option Bool)
    (q : PMF (Fin 2 → Option Bool)) :
    anchoredBobSteering.averagedCheckedVector ({0} : Finset (Fin 2)) (PMF.pure x) q
      (fun _ => false) (fun _ => false) =
      (Real.sqrt 2)⁻¹ • EuclideanSpace.single
        (if (x 1).isSome then (1 : Fin 2) else 0, if (x 1).isSome then (1 : Fin 3) else 0)
        (1 : ℂ) := by
  classical
  let C : Finset (Fin 2) := {0}
  let L := POVM.mixture (PMF.pure x) (anchoredBobSteering.checkedAlice C)
  let R := POVM.mixture q (anchoredBobSteering.checkedBob C)
  let a : C → Bool := fun _ => false
  let i₀ : Fin 2 := if (x 1).isSome then 1 else 0
  have hl : L.effect a = Matrix.single i₀ i₀ 1 := by
    simp only [L, POVM.mixture_effect, PMF.pure_apply]
    rw [Finset.sum_eq_single x]
    · simp [a, C, i₀, anchoredBobSteering_checkedAlice_effect]
    · intro x' _ hx'
      simp [hx']
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hr : R.effect a = 1 := by
    simp only [R, POVM.mixture_effect, a, C, anchoredBobSteering_checkedBob_effect,
      ← Finset.sum_smul, Cslib.Probability.PMF.sum_toReal, one_smul]
  have hsl : L.sqrtEffect a = Matrix.single i₀ i₀ 1 := by
    apply (CFC.sqrt_eq_iff _ _ (L.posSemidef a).nonneg ?_).2
    · rw [hl, Matrix.single_mul_single_same, one_mul]
    · rw [← hl]
      exact (L.posSemidef a).nonneg
  have hsr : R.sqrtEffect a = 1 := by
    rw [POVM.sqrtEffect, hr, CFC.sqrt_one]
  rw [anchoredBobSteering.averagedCheckedVector_eq,
    show (POVM.mixture (PMF.pure x) (anchoredBobSteering.checkedAlice C)).sqrtEffect a =
      Matrix.single i₀ i₀ 1 from hsl,
    show (POVM.mixture q (anchoredBobSteering.checkedBob C)).sqrtEffect a = 1 from hsr]
  apply WithLp.ofLp_injective
  funext z
  rcases z with ⟨i, j⟩
  dsimp only [i₀]
  cases (x 1).isSome <;> fin_cases i <;> fin_cases j <;>
    simp [anchoredBobSteering, bell23, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.one_apply, Matrix.single_apply, PiLp.single_apply]

private theorem anchoredBobSteering_bob_block (x : Fin 2 → Option Bool)
    (q : PMF (Fin 2 → Option Bool)) :
    normalizeDensity (partialTraceLeft (pureState
      (anchoredBobSteering.averagedCheckedVector ({0} : Finset (Fin 2)) (PMF.pure x) q
        (fun _ => false) (fun _ => false)))) =
      Matrix.single (if (x 1).isSome then (1 : Fin 3) else 0)
        (if (x 1).isSome then (1 : Fin 3) else 0) 1 := by
  have hv (b : Bool) : partialTraceLeft (pureState
      (EuclideanSpace.single (if b then (1 : Fin 2) else 0,
        if b then (1 : Fin 3) else 0) (1 : ℂ))) =
      Matrix.single (if b then (1 : Fin 3) else 0) (if b then (1 : Fin 3) else 0) 1 := by
    ext i j
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [Cslib.Quantum.pureState_apply, PiLp.single_apply]
  rw [anchoredBobSteering_vector, Cslib.Quantum.pureState_real_smul,
    ← algebraMap_smul ℂ _ (pureState _), Cslib.Quantum.partialTraceLeft_smul, algebraMap_smul,
    Cslib.Quantum.normalizeDensity_smul, hv, Cslib.Quantum.normalizeDensity_apply,
    Matrix.trace_single_eq_same]
  · simp
  · positivity

private theorem anchoredBobSteering_branch_pos (x : Fin 2 → Option Bool)
    (q : PMF (Fin 2 → Option Bool)) :
    0 < ((PMF.pure x).bind fun x' => q.bind fun t =>
      anchoredBobSteering.checkedAnswers ({0} : Finset (Fin 2)) x' t)
      (fun _ => false, fun _ => false) := by
  have hreal : 0 < (((PMF.pure x).bind fun x' => q.bind fun t =>
      anchoredBobSteering.checkedAnswers ({0} : Finset (Fin 2)) x' t)
      (fun _ => false, fun _ => false)).toReal := by
    rw [← anchoredBobSteering.norm_averagedCheckedVector_sq, anchoredBobSteering_vector, norm_smul]
    exact sq_pos_of_pos (mul_pos (norm_pos_iff.mpr (inv_ne_zero (by positivity :
      Real.sqrt 2 ≠ 0))) (by simp))
  exact (ENNReal.toReal_pos_iff.mp hreal).1

/-- Revealing a free Alice question `none` or `some false` after a double-anchored checked
coordinate leaves Bob in two different supported reduced states. -/
private theorem anchoredBobSteering_witness
    (e : Fin 1 ≃ {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))})
    (hW : ∃ z ∈ winsOnChecked acceptingGame half ({0} : Finset (Fin 2)),
      z ∈ (transcriptLaw acceptingGame half ({0} : Finset (Fin 2)) anchoredBobSteering).support)
    {ρ : _ → Matrix (Fin 3) (Fin 3) ℂ}
    (hblock : ∀ t a b x,
      ((t, a, b), x) ∈ (((transcriptLaw acceptingGame half ({0} : Finset (Fin 2))
        anchoredBobSteering).filter (winsOnChecked acceptingGame half ({0} : Finset (Fin 2)))
        hW).map (aliceTranscriptProjection ({0} : Finset (Fin 2)) e)).support →
      ρ ((t, a, b), x) = normalizeDensity (partialTraceLeft (pureState
        (anchoredBobSteering.averagedCheckedVector ({0} : Finset (Fin 2))
          (PMF.pure (completeAliceQuestions ({0} : Finset (Fin 2)) e t x))
          (bobQuestionsGivenInfo acceptingGame half ({0} : Finset (Fin 2)) t) a b)))) :
    let P := ((transcriptLaw acceptingGame half ({0} : Finset (Fin 2))
      anchoredBobSteering).filter (winsOnChecked acceptingGame half ({0} : Finset (Fin 2))) hW).map
      (aliceTranscriptProjection ({0} : Finset (Fin 2)) e)
    ∃ t₀ x₁ x₂, (t₀, x₁) ∈ P.support ∧ (t₀, x₂) ∈ P.support ∧ ρ (t₀, x₁) ≠ ρ (t₀, x₂) := by
  dsimp only
  classical
  let C : Finset (Fin 2) := {0}
  let T := transcriptLaw acceptingGame half C anchoredBobSteering
  let W := winsOnChecked acceptingGame half C
  let P := (T.filter W hW).map (aliceTranscriptProjection C e)
  have hsn : (some false, none) ∈
      (Cslib.Probability.PMF.anchorPair chsh.questions half half).support := by
    rw [← anchored_questions chsh half, PMF.mem_support_iff, anchored_questions_apply]
    have hchsh : (chsh.questions.map Prod.fst) false ≠ 0 := by
      rw [← PMF.mem_support_iff, PMF.mem_support_map_iff]
      exact ⟨(false, false), by norm_num [chsh], rfl⟩
    exact mul_ne_zero (mul_ne_zero (by norm_num [half]) (by norm_num [half])) hchsh
  obtain ⟨m₀, hm₀_some, hm₀_none, hm0, ht0⟩ := exists_info_mem_support hsn
  let t₀ : Cslib.PCP.ParallelRepetition.Revealed (Option Bool) (Option Bool) C :=
    ⟨fun _ => (none, none), fun _ => m₀⟩
  let a₀ : C → Bool := fun _ => false
  let x₁ : Fin 1 → Option Bool := fun _ => none
  let x₂ : Fin 1 → Option Bool := fun _ => some false
  have hfilter_eq : T.filter W hW = T := by
    ext z
    simp only [show W = Set.univ from acceptingGame_winsOnChecked, PMF.filter_apply,
      Set.indicator_univ, PMF.tsum_coe, inv_one, mul_one]
  have hsup (x : Fin 1 → Option Bool)
      (hx : (m₀, (x 0, none)) ∈ (law chsh.questions half).support) :
      ((t₀, a₀, a₀), x) ∈ P.support := by
    rw [show P = T.map (aliceTranscriptProjection C e) by simp only [P, hfilter_eq],
      PMF.mem_support_map_iff]
    let u : {i : Fin 2 // i ∉ C} → Option Bool × Option Bool := fun _ => (x 0, none)
    refine ⟨((t₀, fun _ => (false, false)), u), ?_, ?_⟩
    · simp only [T, transcriptLaw, Cslib.Probability.PMF.sideJoint, sideKernel,
        PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
      refine ⟨t₀, ht0, (u, fun _ => (false, false)), ⟨u, ?_, fun _ => (false, false), ?_, rfl⟩, rfl⟩
      · rw [Cslib.Probability.PMF.mem_support_pi_iff]
        intro j
        change (x 0, none) ∈ (conditionalSnd (law chsh.questions half) m₀).support
        rw [Cslib.Probability.PMF.mem_support_conditionalSnd_iff _ _ hm0]
        exact hx
      · have hpos := ne_of_gt (anchoredBobSteering_branch_pos (Prod.fst ∘ t₀.combine u)
          (PMF.pure (Prod.snd ∘ t₀.combine u)))
        simp only [PMF.pure_bind, Cslib.PCP.QuantumStrategy.checkedAnswers,
          ← PMF.mem_support_iff, PMF.mem_support_map_iff] at hpos
        obtain ⟨ab, hab, hmap⟩ := hpos
        rw [checkedAnswerLaw, PMF.mem_support_map_iff]
        refine ⟨ab, hab, ?_⟩
        funext i
        exact Prod.ext (congrFun (congrArg Prod.fst hmap) i) (congrFun (congrArg Prod.snd hmap) i)
    · simp only [aliceTranscriptProjection, questionTranscriptProjection, Prod.mk.injEq]
      refine ⟨⟨trivial, rfl, rfl⟩, ?_⟩
      funext i
      fin_cases i
      rfl
  have hsup1 := hsup x₁ hm₀_none
  have hsup2 := hsup x₂ hm₀_some
  have hcomplete (x : Fin 1 → Option Bool) : completeAliceQuestions C e t₀ x 1 = x 0 := by
    rw [completeAliceQuestions_apply_notMem C e t₀ x (by decide), Fin.fin_one_eq_zero (e.symm _)]
  refine ⟨_, x₁, x₂, hsup1, hsup2, ?_⟩
  rw [hblock t₀ a₀ a₀ x₁ hsup1, anchoredBobSteering_bob_block, hcomplete x₁,
    hblock t₀ a₀ a₀ x₂ hsup2, anchoredBobSteering_bob_block, hcomplete x₂]
  intro heq
  have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) heq
  simp [x₁, x₂] at this

private theorem anchoredBobSteering_sum_pos
    (e : Fin 1 ≃ {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))})
    (hW : ∃ z ∈ winsOnChecked acceptingGame half ({0} : Finset (Fin 2)),
      z ∈ (transcriptLaw acceptingGame half ({0} : Finset (Fin 2)) anchoredBobSteering).support)
    {ρ : _ → Matrix (Fin 3) (Fin 3) ℂ}
    (hρ : ∀ z, IsDensityMatrix (ρ z))
    (hblock : ∀ t a b x,
      ((t, a, b), x) ∈ (((transcriptLaw acceptingGame half ({0} : Finset (Fin 2))
        anchoredBobSteering).filter (winsOnChecked acceptingGame half ({0} : Finset (Fin 2)))
        hW).map (aliceTranscriptProjection ({0} : Finset (Fin 2)) e)).support →
      ρ ((t, a, b), x) = normalizeDensity (partialTraceLeft (pureState
        (anchoredBobSteering.averagedCheckedVector ({0} : Finset (Fin 2))
          (PMF.pure (completeAliceQuestions ({0} : Finset (Fin 2)) e t x))
          (bobQuestionsGivenInfo acceptingGame half ({0} : Finset (Fin 2)) t) a b)))) :
    let P := ((transcriptLaw acceptingGame half ({0} : Finset (Fin 2))
      anchoredBobSteering).filter (winsOnChecked acceptingGame half ({0} : Finset (Fin 2))) hW).map
      (aliceTranscriptProjection ({0} : Finset (Fin 2)) e)
    (0 : WithTop ℝ) < ∑ t, (((P.map Prod.fst) t).toReal : WithTop ℝ) *
      mutualInformation (classicalQuantumMarginal (conditionalSnd P t)
        (fun x => ρ (t, x)) (fun x => x 0)) := by
  obtain ⟨t₀, x₁, x₂, h₁, h₂, hne⟩ := anchoredBobSteering_witness e hW hblock
  exact sum_mutualInformation_pos_of_ne _ hρ h₁ h₂ hne

/-- An unequal-dimension (`Fin 2 × Fin 3`) two-copy Bell steering strategy keeps the
density-matrix and `partialTraceLeft` supported-branch characterization for Bob's
three-dimensional register and attains strictly positive coordinate information within
the `log 4` budget. -/
example :
    let C : Finset (Fin 2) := {0}
    let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
    let T := transcriptLaw acceptingGame half C anchoredBobSteering
    let W := winsOnChecked acceptingGame half C
    ∃ hW : ∃ z ∈ W, z ∈ T.support,
      let P := (T.filter W hW).map (aliceTranscriptProjection C e)
      ∃ ρ : _ → Matrix (Fin 3) (Fin 3) ℂ,
        (∀ z, IsDensityMatrix (ρ z)) ∧
        (∀ t a b x, ((t, a, b), x) ∈ P.support →
          ρ ((t, a, b), x) = normalizeDensity (partialTraceLeft (pureState
            (anchoredBobSteering.averagedCheckedVector C
              (PMF.pure (completeAliceQuestions C e t x))
              (bobQuestionsGivenInfo acceptingGame half C t) a b)))) ∧
        (0 : WithTop ℝ) < (∑ t, (((P.map Prod.fst) t).toReal : WithTop ℝ) *
          mutualInformation (classicalQuantumMarginal (conditionalSnd P t)
            (fun x => ρ (t, x)) (fun x => x 0))) ∧
        (∑ t, (((P.map Prod.fst) t).toReal : WithTop ℝ) *
          mutualInformation (classicalQuantumMarginal (conditionalSnd P t)
            (fun x => ρ (t, x)) (fun x => x 0))) ≤ (Real.log 4 : ℝ) := by
  dsimp only
  let C : Finset (Fin 2) := {0}
  let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
  let T := transcriptLaw acceptingGame half C anchoredBobSteering
  let W := winsOnChecked acceptingGame half C
  have hW : ∃ z ∈ W, z ∈ T.support := by
    rw [show W = Set.univ from acceptingGame_winsOnChecked]
    obtain ⟨z, hz⟩ := T.support_nonempty
    exact ⟨z, Set.mem_univ _, hz⟩
  obtain ⟨ρ, hρ, hblock, hbound⟩ := exists_bob_anchored_coordinateInformation_le_after_wins
    acceptingGame half C anchoredBobSteering e hW
  have hcard : Fintype.card ((C → Bool) × (C → Bool)) = 4 := by decide
  have hmass : (transcriptLaw acceptingGame half C anchoredBobSteering).toOuterMeasure
      (winsOnChecked acceptingGame half C) = 1 := by
    rw [acceptingGame_winsOnChecked, PMF.toOuterMeasure_apply,
      Set.indicator_univ, PMF.tsum_coe]
  refine ⟨hW, ρ, hρ, hblock, anchoredBobSteering_sum_pos e hW hρ hblock, ?_⟩
  simpa only [Fintype.sum_unique, Fin.default_eq_zero, hcard, Nat.cast_ofNat, hmass,
    ENNReal.toReal_one, Real.log_one, sub_zero] using hbound

/-- An unequal-dimension (`Fin 2 × Fin 3`) two-copy Bell steering strategy keeps the
density-matrix and `partialTraceLeft` supported-branch characterization for Bob's
three-dimensional register and attains strictly positive squared trace deviation within
the `2 * log 4` budget. -/
example :
    let C : Finset (Fin 2) := {0}
    let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
    let T := transcriptLaw acceptingGame half C anchoredBobSteering
    let W := winsOnChecked acceptingGame half C
    ∃ hW : ∃ z ∈ W, z ∈ T.support,
      let P := (T.filter W hW).map (aliceTranscriptProjection C e)
      ∃ ρ : _ → Matrix (Fin 3) (Fin 3) ℂ,
        (∀ z, IsDensityMatrix (ρ z)) ∧
        (∀ t a b x, ((t, a, b), x) ∈ P.support →
          ρ ((t, a, b), x) = normalizeDensity (partialTraceLeft (pureState
            (anchoredBobSteering.averagedCheckedVector C
              (PMF.pure (completeAliceQuestions C e t x))
              (bobQuestionsGivenInfo acceptingGame half C t) a b)))) ∧
        0 < sumConditionalTraceNormSq P ρ ∧
        sumConditionalTraceNormSq P ρ ≤ 2 * Real.log 4 := by
  dsimp only
  let C : Finset (Fin 2) := {0}
  let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
  let T := transcriptLaw acceptingGame half C anchoredBobSteering
  let W := winsOnChecked acceptingGame half C
  have hW : ∃ z ∈ W, z ∈ T.support := by
    rw [show W = Set.univ from acceptingGame_winsOnChecked]
    obtain ⟨z, hz⟩ := T.support_nonempty
    exact ⟨z, Set.mem_univ _, hz⟩
  obtain ⟨ρ, hρ, hblock, hbound⟩ := exists_bob_sum_conditionalTraceNormSq_le_after_wins
    acceptingGame half C anchoredBobSteering e hW
  have hcard : Fintype.card ((C → Bool) × (C → Bool)) = 4 := by decide
  have hmass : (transcriptLaw acceptingGame half C anchoredBobSteering).toOuterMeasure
      (winsOnChecked acceptingGame half C) = 1 := by
    rw [acceptingGame_winsOnChecked, PMF.toOuterMeasure_apply,
      Set.indicator_univ, PMF.tsum_coe]
  obtain ⟨t₀, x₁, x₂, h₁, h₂, hne⟩ := anchoredBobSteering_witness e hW hblock
  refine ⟨hW, ρ, hρ, hblock, sumConditionalTraceNormSq_pos_of_ne _ h₁ h₂ hne, ?_⟩
  simpa only [hcard, Nat.cast_ofNat, hmass, ENNReal.toReal_one, Real.log_one, sub_zero] using hbound

/-- With Bob's noisy-message tag fixed to his question, the prior-question trace
and anchor comparisons retain the density-matrix and `partialTraceLeft` supported-branch
characterization for the three-dimensional states of the winning law. -/
example (S : Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
    (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 3)) :
    let C : Finset (Fin 2) := {0}
    let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
    let T := transcriptLaw acceptingGame half C S
    let W := winsOnChecked acceptingGame half C
    ∃ hW : ∃ z ∈ W, z ∈ T.support,
      let Q := T.filter W hW
      let P := Q.map (aliceTranscriptProjection C e)
      let w := (half : ℝ) ^ 2 / 2
      let K := w * (2 * Real.log 4) + 8 * ((1 + w) * Real.sqrt (Real.log 4 / 2))
      ∃ ρ : _ → Matrix (Fin 3) (Fin 3) ℂ,
        (∀ z, IsDensityMatrix (ρ z)) ∧
        (∀ t a b x, ((t, a, b), x) ∈ P.support →
          ρ ((t, a, b), x) = normalizeDensity (partialTraceLeft (pureState
            (S.averagedCheckedVector C
              (PMF.pure (completeAliceQuestions C e t x))
              (bobQuestionsGivenInfo acceptingGame half C t) a b)))) ∧
        sumConditionalTraceNormSq P ρ ≤ 2 * Real.log 4 ∧
        w * ((half : ℝ) / 4 *
          taggedPairConditionalTraceNormSq C acceptingGame half Q Prod.fst
            (Sum.inr ∘ Prod.snd) e ρ) ≤ K ∧
        w * ((half : ℝ) / 4) * ((half : ℝ) *
          taggedPairAnchorTraceNormSq C acceptingGame half Q Prod.fst
            (Sum.inr ∘ Prod.snd) none e ρ) ≤ (2 * (half : ℝ) + 2) * K := by
  dsimp only
  let C : Finset (Fin 2) := {0}
  let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
  let T := transcriptLaw acceptingGame half C S
  let W := winsOnChecked acceptingGame half C
  have hW : ∃ z ∈ W, z ∈ T.support := by
    rw [show W = Set.univ from acceptingGame_winsOnChecked]
    obtain ⟨z, hz⟩ := T.support_nonempty
    exact ⟨z, Set.mem_univ _, hz⟩
  let Q := T.filter W hW
  let P := Q.map (aliceTranscriptProjection C e)
  let w := (half : ℝ) ^ 2 / 2
  let K := w * (2 * Real.log 4) + 8 * ((1 + w) * Real.sqrt (Real.log 4 / 2))
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  obtain ⟨ρ, hρ, hblock, hwin⟩ := exists_bob_sum_conditionalTraceNormSq_le_after_wins
    acceptingGame half C S e hW
  have hcard : Fintype.card ((C → Bool) × (C → Bool)) = 4 := by decide
  have hmass : (transcriptLaw acceptingGame half C S).toOuterMeasure
      (winsOnChecked acceptingGame half C) = 1 := by
    rw [acceptingGame_winsOnChecked, PMF.toOuterMeasure_apply,
      Set.indicator_univ, PMF.tsum_coe]
  have hwin' : sumConditionalTraceNormSq P ρ ≤ 2 * Real.log 4 := by
    simpa only [hcard, Nat.cast_ofNat, hmass, ENNReal.toReal_one, Real.log_one, sub_zero] using hwin
  have hcard' : Fintype.card (C → Bool × Bool) = 4 := by decide
  have hprior := priorConditionalTraceNormSq_le C acceptingGame half S hW Prod.fst e hρ
  dsimp only at hprior
  simp only [C, hcard', Nat.cast_ofNat, hmass, ENNReal.toReal_one, div_one,
    Real.log_one, Nat.cast_one, one_mul, zero_div, Real.sqrt_zero,
    mul_zero, zero_add] at hprior
  have htag := rightTaggedPairConditionalTraceNormSq_le C acceptingGame half Q e ρ
  let d := taggedPairConditionalTraceNormSq C acceptingGame half Q Prod.fst
    (Sum.inr ∘ Prod.snd) e ρ
  have hd : w * ((half : ℝ) / 4 * d) ≤ K :=
    (mul_le_mul_of_nonneg_left htag hw).trans
      (hprior.trans (add_le_add_left (mul_le_mul_of_nonneg_left hwin' hw) _))
  refine ⟨hW, ρ, hρ, hblock, hwin', hd, ?_⟩
  have hanchor := rightTaggedPairAnchorTraceNormSq_le C acceptingGame half Q e ρ
  have hα : 0 ≤ (half : ℝ) := half.property.1
  calc
    _ ≤ (w * ((half : ℝ) / 4)) * ((2 * (half : ℝ) + 2) * d) :=
      mul_le_mul_of_nonneg_left hanchor (mul_nonneg hw (by positivity))
    _ = (2 * (half : ℝ) + 2) * (w * ((half : ℝ) / 4 * d)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

/-- Grouping Alice's unchecked question tuple by the constant (non-injective) observation
retains the density-matrix and pointwise `partialTraceLeft` characterization and gives a
unit checked-answer vector purifying Bob's grouped three-dimensional state. -/
example (S : Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
    (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 3)) :
    let C : Finset (Fin 2) := {0}
    let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
    let T := transcriptLaw acceptingGame half C S
    let W := winsOnChecked acceptingGame half C
    ∃ hW : ∃ z ∈ W, z ∈ T.support,
      let Q := T.filter W hW
      let P := Q.map (aliceTranscriptProjection C e)
      ∃ ρ : _ → Matrix (Fin 3) (Fin 3) ℂ,
        (∀ z, IsDensityMatrix (ρ z)) ∧
        (∀ t a b x, ((t, a, b), x) ∈ P.support →
          ρ ((t, a, b), x) = normalizeDensity (partialTraceLeft (pureState
            (S.averagedCheckedVector C
              (PMF.pure (completeAliceQuestions C e t x))
              (bobQuestionsGivenInfo acceptingGame half C t) a b)))) ∧
        ∀ label (_ : label ∈ (P.map Prod.fst).support) (u : Unit),
          u ∈ ((conditionalSnd P label).map (fun _ => ())).support →
          let (t, a, b) := label
          let p := Cslib.Probability.PMF.pi fun j : Fin 1 =>
            aliceGivenMessage acceptingGame.questions half (t.halves (e j))
          let q := (conditionalSnd (p.map fun x => ((), x)) u).map (completeAliceQuestions C e t)
          let v := S.normalizedCheckedVector C q (bobQuestionsGivenInfo acceptingGame half C t) a b
          ‖v‖ = 1 ∧
            Cslib.Quantum.quantumMarginalGivenMap (conditionalSnd P label)
              (fun x => ρ (label, x)) (fun _ => ()) u =
              partialTraceLeft (pureState v) := by
  dsimp only
  let C : Finset (Fin 2) := {0}
  let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
  let T := transcriptLaw acceptingGame half C S
  let W := winsOnChecked acceptingGame half C
  have hW : ∃ z ∈ W, z ∈ T.support := by
    rw [show W = Set.univ from acceptingGame_winsOnChecked]
    obtain ⟨z, hz⟩ := T.support_nonempty
    exact ⟨z, Set.mem_univ _, hz⟩
  let Q := T.filter W hW
  let P := Q.map (aliceTranscriptProjection C e)
  obtain ⟨ρ, hρ, hbranch, _⟩ := exists_bob_anchored_coordinateInformation_le_after_wins
    acceptingGame half C S e hW
  refine ⟨hW, ρ, hρ, hbranch, ?_⟩
  rintro ⟨t, a, b⟩ ht u hu
  have he := quantumMarginalGivenMap_aliceTranscriptProjection acceptingGame half C S e
    hW t a b (hbranch t a b) (fun _ => ()) u ht hu
  change Cslib.Quantum.quantumMarginalGivenMap (conditionalSnd P (t, a, b))
    (fun x => ρ ((t, a, b), x)) (fun _ => ()) u = _ at he
  rw [← S.partialTraceLeft_pureState_normalizedCheckedVector] at he
  refine ⟨?_, he⟩
  have htrace := (Cslib.Quantum.isDensityMatrix_quantumMarginalGivenMap
    (conditionalSnd P (t, a, b)) (fun x => hρ ((t, a, b), x)) (fun _ => ()) u).trace_eq_one
  rw [he, Cslib.Quantum.trace_partialTraceLeft, Cslib.Quantum.trace_pureState] at htrace
  have hn := congrArg Complex.re htrace
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by simpa only [Complex.ofReal_re, Complex.one_re, one_pow] using hn)

/-- On three copies with one checked coordinate (`C = {0}`, two free coordinates),
the noisy vector at a supported Alice question retains the density-matrix and pointwise
`partialTraceLeft` characterization and purifies Bob's three-dimensional state while
averaging over the remaining free coordinate. -/
example (S : Cslib.PCP.QuantumStrategy (Fin 3 → Option Bool) (Fin 3 → Option Bool)
    (Fin 3 → Bool) (Fin 3 → Bool) (Fin 2) (Fin 3)) :
    let C : Finset (Fin 3) := {0}
    let e : Fin 2 ≃ {i : Fin 3 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
    let T := transcriptLaw acceptingGame half C S
    let W := winsOnChecked acceptingGame half C
    ∃ hW : ∃ z ∈ W, z ∈ T.support,
      let P := (T.filter W hW).map (aliceTranscriptProjection C e)
      ∃ ρ : _ → Matrix (Fin 3) (Fin 3) ℂ,
        (∀ z, IsDensityMatrix (ρ z)) ∧
        (∀ t a b x, ((t, a, b), x) ∈ P.support →
          ρ ((t, a, b), x) = normalizeDensity (partialTraceLeft (pureState
            (S.averagedCheckedVector C
              (PMF.pure (completeAliceQuestions C e t x))
              (bobQuestionsGivenInfo acceptingGame half C t) a b)))) ∧
        ∀ label (_ : label ∈ (P.map Prod.fst).support) (u : Option Bool),
          u ∈ ((conditionalSnd P label).map (fun x => x 0)).support →
          let (t, a, b) := label
          let v : EuclideanSpace ℂ (Fin 3 × Fin 2) :=
            checkedVectorGivenAlice acceptingGame half C S (e 0) t u a b
          let ψ := ‖v‖⁻¹ • v
          ‖ψ‖ = 1 ∧
            Cslib.Quantum.quantumMarginalGivenMap (conditionalSnd P label)
              (fun x => ρ (label, x)) (fun x => x 0) u =
              partialTraceRight (pureState ψ) := by
  dsimp only
  let C : Finset (Fin 3) := {0}
  let e : Fin 2 ≃ {i : Fin 3 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
  let T := transcriptLaw acceptingGame half C S
  let W := winsOnChecked acceptingGame half C
  have hW : ∃ z ∈ W, z ∈ T.support := by
    rw [show W = Set.univ from acceptingGame_winsOnChecked]
    obtain ⟨z, hz⟩ := T.support_nonempty
    exact ⟨z, Set.mem_univ _, hz⟩
  obtain ⟨ρ, hρ, hbranch, _⟩ := exists_bob_anchored_coordinateInformation_le_after_wins
    acceptingGame half C S e hW
  refine ⟨hW, ρ, hρ, hbranch, ?_⟩
  rintro ⟨t, a, b⟩ ht u hu
  exact checkedVectorGivenAlice_purifies_winningMarginal acceptingGame half C S e
    hW t a b (hbranch t a b) 0 u ht hu

/-- The support penalty is one if either endpoint is missing, including when only the
anchor has zero winning mass. It is zero when both endpoints occur. -/
example :
    let P : PMF (Unit × (Fin 1 → Bool)) := PMF.pure ((), fun _ => false)
    winningAnchorMiss P false 0 () false = 0 ∧
      winningAnchorMiss P false 0 () true = 1 ∧ winningAnchorMiss P true 0 () false = 1 := by
  simp [winningAnchorMiss, WinningQuestionSupported, PMF.pure_map]

open Finset in
/-- A one-coordinate transcript supported on a left nonanchor message gives positive
missing mass when both questions are erased, in either tagged redraw. -/
example :
    let C : Finset (Fin 1) := ∅
    let e : Fin 1 ≃ {i : Fin 1 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
    let t : Cslib.PCP.ParallelRepetition.Revealed (Option Bool) (Option Bool) C :=
      ⟨fun _ => (none, none), fun _ => Sum.inl (some false)⟩
    let z := ((t, fun _ : C => (false, false)),
      fun _ : {i : Fin 1 // i ∉ C} => (some false, none))
    let Q := PMF.pure z
    let left :=
      taggedPairAnchorMissMass C acceptingGame half Q Prod.snd (Sum.inl ∘ Prod.fst) none e
    let right :=
      taggedPairAnchorMissMass C acceptingGame half Q Prod.fst (Sum.inr ∘ Prod.snd) none e
    0 < left ∧ 0 < right := by
  classical
  intro C e t z Q left right
  have hpos (read : Option Bool × Option Bool → Option Bool)
      (tag : Option Bool × Option Bool → Option Bool ⊕ Option Bool)
      (htag : tag (none, none) ≠ Sum.inl (some false)) :
      0 < taggedPairAnchorMissMass C acceptingGame half Q read tag none e := by
    let r := restTranscript C (e 0) z
    let label := restoreCheckedTranscript C (e 0) r (tag (none, none))
    let P := Q.map (questionTranscriptProjection C read e)
    have hm : ¬ WinningQuestionSupported P 0 label (read (none, none)) := by
      intro h
      change (_, _) ∈ (P.map fun v => (v.1, v.2 0)).support at h
      simp only [P, Q, PMF.pure_map, PMF.mem_support_pure_iff] at h
      have hmsg := congrArg (fun v => v.1.1.halves (e 0)) h
      exact htag (by simpa [label, restoreCheckedTranscript, questionTranscriptProjection, z, t]
        using hmsg)
    have hmiss (i : Fin 1) (t' : _) (u : Option Bool) : 0 ≤ winningAnchorMiss P none i t' u := by
      unfold winningAnchorMiss
      split <;> norm_num
    unfold taggedPairAnchorMissMass taggedPairScore taggedPairCoordinateScore taggedPairRestScore
      anchoredPairRestScore
    apply sum_pos' (fun i _ => sum_nonneg fun q _ => mul_nonneg ENNReal.toReal_nonneg
      (sum_nonneg fun r' _ => mul_nonneg ENNReal.toReal_nonneg (hmiss _ _ _)))
    refine ⟨0, mem_univ _, ?_⟩
    apply sum_pos' (fun q _ => mul_nonneg ENNReal.toReal_nonneg
      (sum_nonneg fun r' _ => mul_nonneg ENNReal.toReal_nonneg (hmiss _ _ _)))
    refine ⟨(none, none), mem_univ _, mul_pos ?_ ?_⟩
    · rw [anchored_questions_apply]
      norm_num [half, ENNReal.toReal_pow]
    · apply sum_pos' (fun r' _ => mul_nonneg ENNReal.toReal_nonneg (hmiss _ _ _))
      refine ⟨r, mem_univ _, ?_⟩
      change 0 < ((Q.map (restTranscript C (e 0))) r).toReal *
        winningAnchorMiss P none 0 label (read (none, none))
      simp [Q, r, PMF.pure_map, winningAnchorMiss, hm]
  exact ⟨hpos Prod.snd (Sum.inl ∘ Prod.fst) (by decide),
    hpos Prod.fst (Sum.inr ∘ Prod.snd) (by decide)⟩

/-- The fixed-right-tag estimate acts on Alice's original two-dimensional local system
and allows division by the alignment scale at anchor rate one half. -/
example (S : Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
    (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 3)) :
    let C : Finset (Fin 2) := {0}
    let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
    let T := transcriptLaw acceptingGame half C S
    let W := winsOnChecked acceptingGame half C
    ∃ hW : ∃ z ∈ W, z ∈ T.support,
      let Q := T.filter W hW
      let Label := Cslib.PCP.ParallelRepetition.Revealed (Option Bool) (Option Bool) C ×
        ((C → Bool) × (C → Bool))
      ∃ V : Fin 1 → Label → Option Bool → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ i t x, V i t x ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        taggedPairScore C acceptingGame half Q Prod.fst (fun _ => Sum.inr none) e
          (fun i label x =>
            let (t, a, b) := label
            let v u := checkedVectorGivenAlice acceptingGame half C S (e i) t u a b
            localUnitaryErrorSq (V i label x) (v none) (v x)) ≤
          anchoredAlignmentBound half 1 4 1 / ((half : ℝ) * anchoredAlignmentScale half) := by
  dsimp only
  let C : Finset (Fin 2) := {0}
  let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
  let T := transcriptLaw acceptingGame half C S
  let W := winsOnChecked acceptingGame half C
  have hW : ∃ z ∈ W, z ∈ T.support := by
    rw [show W = Set.univ from acceptingGame_winsOnChecked]
    obtain ⟨z, hz⟩ := T.support_nonempty
    exact ⟨z, Set.mem_univ _, hz⟩
  obtain ⟨V, hV, hbound⟩ :=
    exists_alice_anchorLocalUnitary_le C acceptingGame half S e hW
  refine ⟨hW, V, hV, ?_⟩
  have hp : 0 < (half : ℝ) * anchoredAlignmentScale half := by
    norm_num [anchoredAlignmentScale, half]
  rw [le_div_iff₀ hp, mul_comm]
  have hc : Fintype.card (({0} : Finset (Fin 2)) → Bool × Bool) = 4 := by decide
  have hmass : (transcriptLaw acceptingGame half C S).toOuterMeasure
      (winsOnChecked acceptingGame half C) = 1 := by
    rw [acceptingGame_winsOnChecked, PMF.toOuterMeasure_apply,
      Set.indicator_univ, PMF.tsum_coe]
  simpa only [C, hc, hmass, ENNReal.toReal_one] using hbound

private theorem acceptingGame_win_supported
    (S : Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
      (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 3)) :
    ∃ z ∈ winsOnChecked acceptingGame half ({0} : Finset (Fin 2)),
      z ∈ (transcriptLaw acceptingGame half ({0} : Finset (Fin 2)) S).support := by
  rw [acceptingGame_winsOnChecked]
  obtain ⟨z, hz⟩ := (transcriptLaw acceptingGame half ({0} : Finset (Fin 2)) S).support_nonempty
  exact ⟨z, Set.mem_univ _, hz⟩

private theorem acceptingGame_win_mass
    (S : Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
      (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 3)) :
    (transcriptLaw acceptingGame half ({0} : Finset (Fin 2)) S).toOuterMeasure
      (winsOnChecked acceptingGame half ({0} : Finset (Fin 2))) = 1 := by
  rw [acceptingGame_winsOnChecked, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]

private theorem zero_mem_of_uniform_failure_lt_one (good : Finset (Fin 1))
    (h : ((Cslib.Probability.PMF.uniformOfFintype (Fin 1)).toOuterMeasure
      {i | i ∉ good}).toReal < 1) :
    (0 : Fin 1) ∈ good := by
  by_contra hn
  have he : {i : Fin 1 | i ∉ good} = Set.univ := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [hi, hn]
  rw [he] at h
  have hm : ((Cslib.Probability.PMF.uniformOfFintype (Fin 1)).toOuterMeasure Set.univ) = 1 :=
    ((Cslib.Probability.PMF.uniformOfFintype (Fin 1)).toOuterMeasure_apply_eq_one_iff
      Set.univ).mpr (Set.subset_univ _)
  rw [hm, ENNReal.toReal_one] at h
  exact (lt_irrefl _ h)

/-- With a failure bound below one, the sole unchecked coordinate admits all three
unitary choices on the original, unequal-dimensional local systems. -/
example (S : Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
    (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 3)) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : (2 + (half : ℝ)) * anchoredAlignmentBound half 1 4 1 <
      (half : ℝ) * anchoredAlignmentScale half * τ ^ 2) :
    let C : Finset (Fin 2) := {0}
    let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
    let Q := (transcriptLaw acceptingGame half C S).filter
      (winsOnChecked acceptingGame half C) (acceptingGame_win_supported S)
    let Label := Cslib.PCP.ParallelRepetition.Revealed (Option Bool) (Option Bool) C ×
      ((C → Bool) × (C → Bool))
    let vA (i : Fin 1) (label : Label) (x : Option Bool) :=
      let (t, a, b) := label
      checkedVectorGivenAlice acceptingGame half C S (e i) t x a b
    let vB (i : Fin 1) (label : Label) (y : Option Bool) :=
      let (t, a, b) := label
      checkedVectorGivenBob acceptingGame half C S (e i) (omitMessage C (e i) t)
        (t.halves (e i)) y a b
    ∃ (VA : Fin 1 → Label → Option Bool → Matrix (Fin 2) (Fin 2) ℂ)
      (VB VAB : Fin 1 → Label → Option Bool → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ i t x, VA i t x ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ i t y, VB i t y ∈ Matrix.unitaryGroup (Fin 3) ℂ) ∧
      (∀ i t y, VAB i t y ∈ Matrix.unitaryGroup (Fin 3) ℂ) ∧
      taggedPairCoordinateScore C acceptingGame half Q Prod.fst (fun _ => Sum.inr none) e
        (fun j t x => localUnitaryError (VA j t x) (vA j t none) (vA j t x)) 0 ≤ τ ∧
      taggedPairCoordinateScore C acceptingGame half Q Prod.snd (fun _ => Sum.inl none) e
        (fun j t y => localUnitaryError (VB j t y) (vB j t none) (vB j t y)) 0 ≤ τ ∧
      taggedPairCoordinateScore C acceptingGame half Q Prod.snd (Sum.inl ∘ Prod.fst) e
        (fun j t y => localUnitaryError (VAB j t y) (vB j t y) (vB j t none)) 0 ≤ τ := by
  classical
  dsimp only
  let C : Finset (Fin 2) := {0}
  let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
  have hα : 0 < (half : ℝ) := by norm_num [half]
  obtain ⟨VA, VB, VAB, good, hVA, hVB, hVAB, hprob, hmean⟩ :=
    exists_good_alignment_coordinates C acceptingGame half S e
      (acceptingGame_win_supported S) hα hτ
  have hgood : (0 : Fin 1) ∈ good := by
    have hc : Fintype.card (({0} : Finset (Fin 2)) → Bool × Bool) = 4 := by decide
    have hdenom : 0 < (half : ℝ) * anchoredAlignmentScale half * τ ^ 2 := by
      unfold anchoredAlignmentScale
      positivity
    simp only [anchorAlignmentFailureBound, C, hc, acceptingGame_win_mass, ENNReal.toReal_one,
      Nat.cast_one, one_mul] at hprob
    exact zero_mem_of_uniform_failure_lt_one good (hprob.trans_lt ((div_lt_one hdenom).mpr hsmall))
  exact ⟨VA, VB, VAB, hVA, hVB, hVAB, hmean 0 hgood⟩

open Finset in
/-- The ordinary and noisy ratio estimates use the actual winning law of a two-copy
accepting game with one checked coordinate and unequal local dimensions. -/
example (S : Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
    (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 3)) :
    let C : Finset (Fin 2) := {0}
    let w := (half : ℝ) ^ 2 / 2
    let ε₁ := Real.sqrt ((1 : ℝ) * Real.log (1 / 1) / 2)
    let ε₂ := Real.sqrt ((1 : ℝ) * Real.log (4 / 1) / 2)
    let B := (2 * w + 1 / 2) * ε₁ + 2 * ((1 + w) * (2 * ε₁ + ε₂))
    w * (∑ j : {i : Fin 2 // i ∉ C}, restNormalizationRatioLoss acceptingGame half C S j) ≤ B ∧
      w * ((half : ℝ) * ∑ j : {i : Fin 2 // i ∉ C},
        leftNoisyNormalizationRatioLoss acceptingGame half C S j) ≤ ((half : ℝ) + 1) * B := by
  intro C w ε₁ ε₂ B
  have hcard : Fintype.card {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))} = 1 := by decide
  have hanswers : Fintype.card (({0} : Finset (Fin 2)) → Bool × Bool) = 4 := by decide
  constructor
  · have h := sum_restNormalizationRatioLoss_le acceptingGame half C S
      (acceptingGame_win_supported S)
    simpa only [C, B, w, ε₁, ε₂, hcard, hanswers, acceptingGame_win_mass,
      ENNReal.toReal_one, Nat.cast_one,
      Nat.cast_ofNat, one_mul] using h
  · have h := sum_leftNoisyNormalizationRatioLoss_le acceptingGame half C S
      (acceptingGame_win_supported S)
    simpa only [C, B, w, ε₁, ε₂, hcard, hanswers, acceptingGame_win_mass,
      ENNReal.toReal_one, Nat.cast_one,
      Nat.cast_ofNat, one_mul] using h

/-- The sole unchecked coordinate satisfies the alignment and conditional normalization
estimates together when their combined failure bound is below one. -/
example (S : Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
    (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 3)) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (hsmall : anchorAlignmentFailureBound half 1 4 1 τ +
      anchorNormalizationFailureBound half 1 4 1 η < 1) :
    let C : Finset (Fin 2) := {0}
    let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
    let Q := (transcriptLaw acceptingGame half C S).filter (winsOnChecked acceptingGame half C)
      (acceptingGame_win_supported S)
    let Label := Cslib.PCP.ParallelRepetition.Revealed (Option Bool) (Option Bool) C ×
      ((C → Bool) × (C → Bool))
    ∃ (VA : Fin 1 → Label → Option Bool → Matrix (Fin 2) (Fin 2) ℂ)
      (VB VAB : Fin 1 → Label → Option Bool → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ i t x, VA i t x ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ i t y, VB i t y ∈ Matrix.unitaryGroup (Fin 3) ℂ) ∧
      (∀ i t y, VAB i t y ∈ Matrix.unitaryGroup (Fin 3) ℂ) ∧
      AnchorAlignmentAt C acceptingGame half S Q e VA VB VAB 0 τ ∧
        AnchorNormalizationAt C acceptingGame half S (e 0) 1 η := by
  intro C e Q Label
  have hα : 0 < (half : ℝ) := by norm_num [half]
  obtain ⟨VA, VB, VAB, good, hVA, hVB, hVAB, hprob, hgood⟩ :=
    exists_good_alignment_normalization_coordinates C acceptingGame half S e
      (acceptingGame_win_supported S) hα hτ hη
  have hc : Fintype.card (({0} : Finset (Fin 2)) → Bool × Bool) = 4 := by decide
  simp only [C, hc, acceptingGame_win_mass, ENNReal.toReal_one] at hprob
  have h0 := zero_mem_of_uniform_failure_lt_one good (hprob.trans_lt hsmall)
  refine ⟨VA, VB, VAB, hVA, hVB, hVAB, (hgood 0 h0).1, ?_⟩
  simpa only [C, acceptingGame_win_mass, ENNReal.toReal_one] using (hgood 0 h0).2

/-- The common good coordinate supplies a supported two-anchor draw for the alignment scores. -/
example (S : Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
    (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 3))
    {τ η ξ : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hξ : 0 < ξ)
    (hsmall : anchorAlignmentFailureBound half 1 4 1 τ +
      anchorNormalizationFailureBound half 1 4 1 η + anchorRestFailureBound half 1 4 1 ξ < 1) :
    let C : Finset (Fin 2) := {0}
    let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
    let Label := Cslib.PCP.ParallelRepetition.Revealed (Option Bool) (Option Bool) C ×
      ((C → Bool) × (C → Bool))
    let K := restKernel acceptingGame half C S (e 0) (none, none)
    let W := winsOnRest acceptingGame half C (e 0)
    ∃ (VA : Fin 1 → Label → Option Bool → Matrix (Fin 2) (Fin 2) ℂ)
      (VB VAB : Fin 1 → Label → Option Bool → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ i t x, VA i t x ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ i t y, VB i t y ∈ Matrix.unitaryGroup (Fin 3) ℂ) ∧
      (∀ i t y, VAB i t y ∈ Matrix.unitaryGroup (Fin 3) ℂ) ∧
      AnchorNormalizationAt C acceptingGame half S (e 0) 1 η ∧
        ∃ hwin : ∃ r ∈ W, r ∈ K.support,
          AnchorAlignmentOnRestAt C acceptingGame half S (e 0) (VA 0) (VB 0) (VAB 0)
            (K.filter W hwin) (τ + 2 * ξ) := by
  intro C e Label K W
  have hα : 0 < (half : ℝ) := by norm_num [half]
  obtain ⟨VA, VB, VAB, good, hVA, hVB, hVAB, hprob, hgood⟩ :=
    exists_good_conditioned_alignment_coordinates C acceptingGame half S e
      (acceptingGame_win_supported S) hα hτ hη hξ
  have hc : Fintype.card (({0} : Finset (Fin 2)) → Bool × Bool) = 4 := by decide
  simp only [C, hc, acceptingGame_win_mass, ENNReal.toReal_one] at hprob
  have h0 := zero_mem_of_uniform_failure_lt_one good (hprob.trans_lt hsmall)
  refine ⟨VA, VB, VAB, hVA, hVB, hVAB, ?_, (hgood 0 h0).2⟩
  simpa only [C, acceptingGame_win_mass, ENNReal.toReal_one] using (hgood 0 h0).1

open Matrix in
open scoped Kronecker in
/-- At anchor rate one half the two weights of the noisy left mixture are one quarter
and three quarters. The prepared state comparison keeps both factors for unequal dimensions. -/
example (S : Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
    (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 3))
    (j : {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))})
    (t : RestQuestions (Option Bool) (Option Bool) ({0} : Finset (Fin 2)) j)
    (a b : (↥({0} : Finset (Fin 2))) → Bool) :
    let C : Finset (Fin 2) := {0}
    let φ x y := checkedVectorGivenRest acceptingGame half C S j t (x, y) a b
    let φN y := checkedVectorGivenBob acceptingGame half C S j t (.inl (some true)) y a b
    let γ := ‖φ none none‖
    ‖NormedSpace.normalize (φ none none) - NormedSpace.normalize (φ (some true) (some false))‖ ≤
      (‖φ none none - φ none (some false)‖ + ‖φ none none - φ (some true) none‖ +
        (Real.sqrt 4 + Real.sqrt (4 / 3)) * ‖φN (some false) - φN none‖) / γ +
      |‖φ (some true) (some false)‖ / γ - 1| := by
  intro C φ φN γ
  have hα : 0 < (half : ℝ) := by norm_num [half]
  have h := norm_sub_normalized_checked_common_le acceptingGame half C S j t
    (some true) (some false) a b 1 1 1 (one_mem _) (one_mem _) hα
  have h₀ : (noise half : ℝ)⁻¹ = 4 := by rw [coe_noise]; norm_num [half]
  have h₁ : (1 - (noise half : ℝ))⁻¹ = 4 / 3 := by rw [coe_noise]; norm_num [half]
  simpa only [one_kronecker_one, map_one, one_apply_eq_self, h₀, h₁] using h

/-- A single unchecked coordinate supplies a unit prepared state on support and the
mean preparation bound under the same winning two-anchor law. -/
example (S : Cslib.PCP.QuantumStrategy (Fin 2 → Option Bool) (Fin 2 → Option Bool)
    (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 3))
    {τ η ξ : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hξ : 0 < ξ)
    (hsmall : anchorAlignmentFailureBound half 1 4 1 τ +
      anchorNormalizationFailureBound half 1 4 1 η + anchorRestFailureBound half 1 4 1 ξ < 1) :
    let C : Finset (Fin 2) := {0}
    let e : Fin 1 ≃ {i : Fin 2 // i ∉ C} := (Fintype.equivFinOfCardEq (by decide)).symm
    let j := e 0
    let K := restKernel acceptingGame half C S j (none, none)
    let W := winsOnRest acceptingGame half C j
    let Rest := Cslib.PCP.ParallelRepetition.Shared (Option Bool) (Option Bool) Bool Bool C j
    ∃ (hwin : ∃ r ∈ W, r ∈ K.support) (r : Rest)
      (U : Rest → Option Bool → Matrix (Fin 2) (Fin 2) ℂ)
      (V : Rest → Option Bool → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ r' x, U r' x ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ r' y, V r' y ∈ Matrix.unitaryGroup (Fin 3) ℂ) ∧
      r ∈ (K.filter W hwin).support ∧
        ‖preparedCheckedVector acceptingGame half C S j r (U r (some true)) (V r (some false))‖ =
          1 ∧
        anchoredPairRestScore C acceptingGame half j (K.filter W hwin) (fun q r =>
          ‖preparedCheckedVector acceptingGame half C S j r (U r q.1) (V r q.2) -
            NormedSpace.normalize (checkedVectorGivenRest acceptingGame half C S j
              (restQuestions C j r) q (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers))‖) ≤
          anchorPreparationErrorBound half (τ + 2 * ξ) η := by
  intro C e j K W Rest
  have hα : 0 < (half : ℝ) := by norm_num [half]
  obtain ⟨U, V, good, hU, hV, hprob, hgood⟩ :=
    exists_good_prepared_state_coordinates acceptingGame half C S e (acceptingGame_win_supported S)
      hα hτ hη hξ
  have hc : Fintype.card (({0} : Finset (Fin 2)) → Bool × Bool) = 4 := by decide
  simp only [C, hc, acceptingGame_win_mass, ENNReal.toReal_one] at hprob
  have h0 := zero_mem_of_uniform_failure_lt_one good (hprob.trans_lt hsmall)
  obtain ⟨hwin, hmean⟩ := hgood 0 h0
  have hex := hwin
  obtain ⟨r, hrW, hrK⟩ := hex
  have hr : r ∈ (K.filter W hwin).support := by
    rw [PMF.support_filter]
    exact ⟨hrW, hrK⟩
  exact ⟨hwin, r, U 0, V 0, hU 0, hV 0, hr,
    norm_preparedCheckedVector acceptingGame half C S j hwin r hr
      (hU 0 r (some true)) (hV 0 r (some false)), hmean⟩
