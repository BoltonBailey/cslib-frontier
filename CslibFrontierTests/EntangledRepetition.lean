/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.TwoProverGame.CheckedAnswerInformation
import CslibFrontier.Computability.PCP.TwoProverGame.EntangledRepetition
import CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson
-- The steering fixture computes the internal `checkedAlice` and `checkedBob` effects.
import all CslibFrontier.Computability.PCP.TwoProverGame.AveragedAnswerStates
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing

/-! # Entangled repetition of CHSH -/

set_option linter.privateModule false

open Cslib.PCP.TwoProverGame
open scoped Real

example {n : ℕ} (hn : 0 < n) : (chsh.pow n).quantumValue ≤ Real.cos (π / 8) ^ 2 := by
  rw [← quantumValue_chsh]
  exact chsh.quantumValue_pow_le_of_pos hn

open Cslib.PCP (QuantumStrategy)
open Cslib.Probability.PMF (coin)
open scoped unitInterval

private noncomputable def echoStrategy :
    QuantumStrategy Bool Bool (Fin 2 → Bool) (Fin 2 → Bool) (Fin 1) (Fin 1) :=
  QuantumStrategy.ofDeterministic (fun x _ => x) (fun y _ => y)

/-- The branch with both checked answers true has weight `1 - η` when the coin
replaces Alice's true input by false and Bob's input is always true. -/
private theorem echo_weight (η : I) :
    ‖echoStrategy.averagedCheckedVector {0}
      ((coin η).bind fun erase => PMF.pure (!erase)) (PMF.pure true)
      (fun _ => true) (fun _ => true)‖ ^ 2 = 1 - (η : ℝ) := by
  classical
  have h (x : Bool) :
      ‖echoStrategy.averagedCheckedVector {0} (PMF.pure x) (PMF.pure true)
        (fun _ => true) (fun _ => true)‖ ^ 2 = if x then 1 else 0 := by
    rw [QuantumStrategy.norm_averagedCheckedVector_sq]
    simp only [PMF.pure_bind, echoStrategy, QuantumStrategy.checkedAnswers,
      QuantumStrategy.answers_ofDeterministic, PMF.pure_map, Prod.map_apply, PMF.pure_apply]
    cases x
    · have hn : (fun _ : ({0} : Finset (Fin 2)) => true) ≠ fun _ => false :=
        fun e => Bool.noConfusion (congrFun e ⟨0, by simp⟩)
      simp [Prod.mk.injEq, hn]
    · simp
  have hmix : (fun erase : Bool => PMF.pure (!erase)) =
      (fun erase => if erase then PMF.pure false else PMF.pure true) := by
    funext erase
    cases erase <;> rfl
  rw [hmix, QuantumStrategy.norm_averagedCheckedVector_sq_coin, h, h]
  simp

open Cslib.Quantum (normalizeDensity partialTraceRight pureState relativeEntropy)

/-- A noisy question with erase probability `η < 1` gives an entropy bound in
terms of the surviving branch weight `1 - η`. -/
example (η : I) (hη : (η : ℝ) < 1) :
    relativeEntropy
      (partialTraceRight (pureState (echoStrategy.normalizedCheckedVector {0}
        ((coin η).bind fun erase => PMF.pure (!erase)) (PMF.pure true)
        (fun _ => true) (fun _ => true))))
      (echoStrategy.averagedCheckedMarginalAlice {0}
        ((coin η).bind fun erase => PMF.pure (!erase))) ≤
      ((-Real.log (1 - (η : ℝ)) : ℝ) : WithTop ℝ) := by
  classical
  let p := (coin η).bind fun erase => PMF.pure (!erase)
  let q := PMF.pure true
  let a : ({0} : Finset (Fin 2)) → Bool := fun _ => true
  let b : ({0} : Finset (Fin 2)) → Bool := fun _ => true
  have hw : ((p.bind fun x => q.bind fun y => echoStrategy.checkedAnswers {0} x y) (a, b)).toReal =
      1 - (η : ℝ) := (echoStrategy.norm_averagedCheckedVector_sq {0} p q a b).symm.trans
        (echo_weight η)
  have h : (a, b) ∈ (p.bind fun x => q.bind fun y => echoStrategy.checkedAnswers {0} x y).support :=
    (PMF.mem_support_iff _ _).mpr (fun hz => by
      rw [hz, ENNReal.toReal_zero] at hw
      exact (sub_pos.mpr hη).ne' hw.symm)
  simpa only [hw] using
    echoStrategy.relativeEntropy_normalizedCheckedVector_partialTraceRight_le {0} p q a b h

/-- Keeping Bob's true label and the corresponding checked answers has event mass
`η` and costs at most `log 4 - log η` nats against the uniform answer reference. -/
example (η : I) (hη : 0 < (η : ℝ)) :
    let C : Finset (Fin 2) := {0}
    let w (y : Bool) : Set ((C → Bool) × (C → Bool)) :=
      if y then {(fun _ => true, fun _ => true)} else ∅
    relativeEntropy
      (normalizeDensity (echoStrategy.checkedAnswerRegister C (fun _ => PMF.pure true)
        (coin η) PMF.pure w))
      (echoStrategy.checkedAnswerProductReference C (fun _ => PMF.pure true) (coin η)) ≤
      ((Real.log 4 - Real.log (η : ℝ) : ℝ) : WithTop ℝ) := by
  classical
  dsimp only
  let C : Finset (Fin 2) := {0}
  let ans : (C → Bool) × (C → Bool) := (fun _ => true, fun _ => true)
  let w (y : Bool) : Set ((C → Bool) × (C → Bool)) := if y then {ans} else ∅
  let p (_ : Bool) := PMF.pure true
  have he : {z : Bool × ((C → Bool) × (C → Bool)) | z.2 ∈ w z.1} = {(true, ans)} := by
    ext ⟨y, z⟩
    cases y <;> simp [w]
  have hw : ((echoStrategy.checkedAnswersWithLabel C p (coin η) PMF.pure).toOuterMeasure
      {z | z.2 ∈ w z.1}).toReal = (η : ℝ) := by
    rw [he, PMF.toOuterMeasure_apply_singleton, echoStrategy.checkedAnswersWithLabel_apply]
    simp [ans, p, echoStrategy, QuantumStrategy.checkedAnswers,
      QuantumStrategy.answers_ofDeterministic, PMF.pure_map, Prod.map_apply, PMF.pure_apply,
      Cslib.Probability.PMF.coin_apply_toReal]
  have hc : Fintype.card ((C → Bool) × (C → Bool)) = 4 := by
    simp [Fintype.card_prod, C]
  have h := echoStrategy.relativeEntropy_normalize_checkedAnswerRegister_le C
    p (coin η) PMF.pure w (hw.symm ▸ hη)
  simpa only [hw, hc, Nat.cast_ofNat] using h

open Cslib.Probability.PMF (conditionalSnd)
open Cslib.Quantum (IsDensityMatrix POVM bell classicalQuantumMarginal mutualInformation norm_bell)

/-- Alice reports a constant and Bob measures a Bell pair in the computational basis. Bob's
input determines whether he flips the reported bit. At fixed checked answers, the two questions
therefore select different basis states in Alice's reduced register. -/
private noncomputable def steeringStrategy :
    QuantumStrategy Unit Bool (Fin 1 → Bool) (Fin 1 → Bool) Bool Bool where
  state := bell
  norm_state := norm_bell
  alice _ := POVM.const (fun _ => false)
  bob y := (POVM.basis : POVM Bool Bool).map (fun b _ => if y then !b else b)

private theorem steeringBob_effect (y b : Bool) :
    (steeringStrategy.bob y).effect (fun _ => b) =
      Matrix.single (if y then !b else b) (if y then !b else b) 1 := by
  classical
  simp only [steeringStrategy, POVM.map_effect, Finset.sum_filter, Fintype.sum_bool,
    POVM.basis_effect]
  cases y <;> cases b <;> simp [funext_iff]

open scoped Kronecker MatrixOrder ComplexOrder

private theorem restrict_effect (M : POVM (Fin 1 → Bool) Bool) (b : Bool) :
    (@POVM.map _ _ _ _ _ _ _
      (@Fintype.decidablePiFintype _ _ (fun _ => Classical.decEq Bool) _)
      M (fun a (i : ({0} : Finset (Fin 1))) => a i)).effect (fun _ => b) =
      M.effect (fun _ => b) := by
  classical
  rw [@POVM.map_effect _ _ _ _ _ _ _
    (@Fintype.decidablePiFintype _ _ (fun _ => Classical.decEq Bool) _)]
  have heq (a : Fin 1 → Bool) : (fun i : ({0} : Finset (Fin 1)) => a i) = (fun _ => b) ↔
      a = (fun _ => b) := by
    constructor
    · intro h
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact congrFun h ⟨0, by simp⟩
    · rintro rfl
      rfl
  simp only [heq, Finset.sum_filter]
  simp

private theorem steering_vector (y : Bool) :
    steeringStrategy.averagedCheckedVector ({0} : Finset (Fin 1)) (PMF.pure ()) (PMF.pure y)
      (fun _ => false) (fun _ => false) =
      (Real.sqrt 2)⁻¹ • EuclideanSpace.single (y, y) (1 : ℂ) := by
  classical
  let C : Finset (Fin 1) := {0}
  let L := POVM.mixture (PMF.pure ()) (steeringStrategy.checkedAlice C)
  let R := POVM.mixture (PMF.pure y) (steeringStrategy.checkedBob C)
  let a : C → Bool := fun _ => false
  have hl : L.effect a = 1 := by
    simp only [L, POVM.mixture_effect, PMF.pure_apply, Fintype.sum_unique, ite_true,
      ENNReal.toReal_one, one_smul]
    change (steeringStrategy.checkedAlice ({0} : Finset (Fin 1)) ()).effect (fun _ => false) = 1
    rw [QuantumStrategy.checkedAlice, restrict_effect]
    simp [steeringStrategy, POVM.const]
  have hchecked (b : Bool) : (steeringStrategy.checkedBob C b).effect a = Matrix.single b b 1 := by
    change (steeringStrategy.checkedBob ({0} : Finset (Fin 1)) b).effect (fun _ => false) = _
    rw [QuantumStrategy.checkedBob, restrict_effect]
    simp [steeringBob_effect]
  have hr : R.effect a = Matrix.single y y 1 := by
    simp only [R, POVM.mixture_effect, PMF.pure_apply, Fintype.sum_bool, hchecked]
    cases y <;> simp
  have hsl : L.sqrtEffect a = 1 := by
    rw [POVM.sqrtEffect, hl, CFC.sqrt_one]
  have hsr : R.sqrtEffect a = Matrix.single y y 1 := by
    apply (CFC.sqrt_eq_iff _ _ (R.posSemidef a).nonneg ?_).2
    · rw [hr, Matrix.single_mul_single_same, one_mul]
    · rw [← hr]
      exact (R.posSemidef a).nonneg
  rw [steeringStrategy.averagedCheckedVector_eq, show
    (POVM.mixture (PMF.pure ()) (steeringStrategy.checkedAlice C)).sqrtEffect a = 1 from hsl,
    show (POVM.mixture (PMF.pure y) (steeringStrategy.checkedBob C)).sqrtEffect a =
      Matrix.single y y 1 from hsr]
  apply WithLp.ofLp_injective
  funext z
  rcases z with ⟨i, j⟩
  cases y <;> cases i <;> cases j <;>
    simp [steeringStrategy, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.one_apply, Matrix.single_apply, Cslib.Quantum.bell_apply]

/-- The actual normalized Alice block of the fixed reported answer is the projector onto the
basis vector selected by Bob's question. -/
private theorem steering_alice_block (y : Bool) :
    normalizeDensity (partialTraceRight (pureState
      (steeringStrategy.averagedCheckedVector ({0} : Finset (Fin 1)) (PMF.pure ()) (PMF.pure y)
        (fun _ => false) (fun _ => false)))) = Matrix.single y y 1 := by
  let v : EuclideanSpace ℂ (Bool × Bool) := EuclideanSpace.single (y, y) 1
  have hv : partialTraceRight (pureState v) = Matrix.single y y 1 := by
    ext i j
    cases y <;> cases i <;> cases j <;>
      simp [v, Cslib.Quantum.pureState_apply, PiLp.single_apply]
  rw [steering_vector, Cslib.Quantum.pureState_real_smul,
    ← algebraMap_smul ℂ _ (pureState v), Cslib.Quantum.partialTraceRight_smul, algebraMap_smul,
    Cslib.Quantum.normalizeDensity_smul, hv, Cslib.Quantum.normalizeDensity_apply,
    Matrix.trace_single_eq_same]
  · simp
  · positivity

private theorem steering_branch_pos (y : Bool) :
    0 < (((PMF.pure ()).bind fun x => (PMF.pure y).bind fun t =>
      steeringStrategy.checkedAnswers ({0} : Finset (Fin 1)) x t)
      (fun _ => false, fun _ => false)).toReal := by
  rw [← steeringStrategy.norm_averagedCheckedVector_sq, steering_vector, norm_smul]
  exact sq_pos_of_pos (mul_pos (norm_pos_iff.mpr (inv_ne_zero (by positivity :
    Real.sqrt 2 ≠ 0))) (by simp))

/-- The one-bit test keeps the supported block characterization and density conditions on an
entangled two-qubit state. -/
example :
    let μ : PMF Bool := coin ⟨1 / 2, by norm_num, by norm_num⟩
    let C : Finset (Fin 1) := {0}
    let p (_ : Unit) := PMF.pure ()
    let r := PMF.pure ()
    let s (_ : Unit) (_ : Fin 1) := μ
    let q (_ : Unit) (y : Fin 1 → Bool) := PMF.pure (y 0)
    let W (_ : Unit) : Set ((C → Bool) × (C → Bool)) := Set.univ
    let P := steeringStrategy.checkedWinTranscriptLaw C (fun _ : Fin 1 => Bool) p r s q W (by
      simp only [W, Set.mem_univ, Set.ofPred_true]
      rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)]
      norm_num)
    let z (b : Bool) : (Unit × ((C → Bool) × (C → Bool))) × (Fin 1 → Bool) :=
      (((), fun _ => false, fun _ => false), fun _ => b)
    ∃ ρ : (Unit × ((C → Bool) × (C → Bool))) × (Fin 1 → Bool) → Matrix Bool Bool ℂ,
      (∀ z, IsDensityMatrix (ρ z)) ∧
      (∀ (a b : C → Bool) (y : Fin 1 → Bool),
        (((), a, b), y) ∈ P.support →
        ρ (((), a, b), y) = normalizeDensity (partialTraceRight (pureState
          (steeringStrategy.averagedCheckedVector C (p ()) (q () y) a b)))) ∧
      (∀ b, z b ∈ P.support) ∧ ρ (z false) ≠ ρ (z true) ∧
      (∑ t, (((P.map Prod.fst) t).toReal : WithTop ℝ) *
        mutualInformation (classicalQuantumMarginal (conditionalSnd P t)
          (fun y => ρ (t, y)) (fun y => y 0))) ≤ (Real.log 4 : WithTop ℝ) := by
  dsimp only
  classical
  let μ : PMF Bool := coin ⟨1 / 2, by norm_num, by norm_num⟩
  let C : Finset (Fin 1) := {0}
  let p (_ : Unit) := PMF.pure ()
  let r := PMF.pure ()
  let s (_ : Unit) (_ : Fin 1) := μ
  let q (_ : Unit) (y : Fin 1 → Bool) := PMF.pure (y 0)
  let W (_ : Unit) : Set ((C → Bool) × (C → Bool)) := Set.univ
  let prior := r.bind fun ω => (Cslib.Probability.PMF.pi (s ω)).map (ω, ·)
  have hwin : (0 : ℝ) < ((steeringStrategy.checkedAnswersWithLabel C (fun z => p z.1)
      prior (fun (ω, y) => q ω y)).toOuterMeasure
      (Set.ofPred fun ((ω, _), ab) => ab ∈ W ω)).toReal := by
    simp only [W, Set.mem_univ, Set.ofPred_true]
    rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)]
    norm_num
  let P := steeringStrategy.checkedWinTranscriptLaw C (fun _ : Fin 1 => Bool) p r s q W hwin
  let z (b : Bool) : (Unit × ((C → Bool) × (C → Bool))) × (Fin 1 → Bool) :=
    (((), fun _ => false, fun _ => false), fun _ => b)
  obtain ⟨ρ, hρ, hblock, h⟩ := steeringStrategy.exists_checkedWin_coordinateInformation_le C
    (fun _ : Fin 1 => Bool) p r s q W hwin
  have hsupport (b : Bool) : z b ∈ P.support := by
    apply (PMF.mem_support_iff _ _).2
    intro hzero
    have hmass := steeringStrategy.checkedWinTranscriptLaw_apply_toReal C
      (fun _ : Fin 1 => Bool) p r s q W hwin () (fun _ => false) (fun _ => false) (fun _ => b)
    change (P (z b)).toReal = _ at hmass
    rw [hzero, ENNReal.toReal_zero] at hmass
    simp only [W, Set.mem_univ, ite_true, Set.ofPred_true,
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _), ENNReal.toReal_one,
      div_one, steeringStrategy.checkedAnswersWithLabel_apply, ENNReal.toReal_mul,
      Cslib.Probability.PMF.bind_map_prodMk_apply, r, PMF.pure_apply_self, one_mul,
      Cslib.Probability.PMF.pi_apply, Fintype.prod_unique] at hmass
    have hprior : 0 < (μ b).toReal := by
      cases b <;> norm_num [μ, Cslib.Probability.PMF.coin_apply_toReal]
    exact (mul_pos hprior (steering_branch_pos b)).ne' hmass.symm
  have hbasis (b : Bool) : ρ (z b) = Matrix.single b b 1 :=
    (hblock () (fun _ => false) (fun _ => false) (fun _ => b) (hsupport b)).trans
      (steering_alice_block b)
  have hc : Fintype.card ((C → Bool) × (C → Bool)) = 4 := by simp [Fintype.card_prod, C]
  refine ⟨ρ, hρ, hblock (), hsupport, ?_, ?_⟩
  · rw [hbasis false, hbasis true]
    intro he
    have hentry := congrArg (fun M : Matrix Bool Bool ℂ => M false false) he
    simp at hentry
  have hb := h.trans (show _ ≤ (Real.log 4 : WithTop ℝ) by
    simp only [W, Set.mem_univ, Set.ofPred_true]
    rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _),
      hc, Nat.cast_ofNat, ENNReal.toReal_one, Real.log_one, sub_zero])
  simpa only [Fin.sum_univ_one] using hb

/-- Independent play gives the lower end of the interval for repeated CHSH. -/
example (n : ℕ) : (Real.cos (π / 8) ^ 2) ^ n ≤ (chsh.pow n).quantumValue := by
  rw [← quantumValue_chsh]
  exact chsh.pow_quantumValue_le_quantumValue_pow n

/-- Averaging Bob's randomized question agrees with averaging the unnormalized Alice
marginals in the same checked branch. -/
example (η : I) :
    let branch (q : PMF Bool) :=
      partialTraceRight (pureState (echoStrategy.averagedCheckedVector
        {0} (PMF.pure true) q (fun _ => true) (fun _ => true)))
    branch ((coin η).bind PMF.pure) =
      (η : ℝ) • branch (PMF.pure true) + (1 - (η : ℝ)) • branch (PMF.pure false) := by
  dsimp only
  simpa [Fintype.sum_bool, Cslib.Probability.PMF.coin_apply_toReal] using
    echoStrategy.partialTraceRight_averagedCheckedVector_bind {0} (PMF.pure true)
      (coin η) PMF.pure (fun _ => true) (fun _ => true)
