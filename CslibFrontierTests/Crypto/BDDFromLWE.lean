/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.LWE.NormalForm
import CslibFrontier.Crypto.Computational.Lattice.BDDFromLWE
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete and boundary tests for `BDDFromLWE`

External `module` client verifying non-vacuity, concrete evaluations, boundary guards, and
`IsPPTOn` instantiation for `CslibFrontier.Crypto.Computational.Lattice.BDDFromLWE`:

* Dual-basis inversion (`intTableDualBasis`) and `dualSecret_intLatticeBasis` on the skewed
  non-unimodular lattice `B = !![2, 3; 0, 3]` (`det B = 6`) at `q = 5` with negative coordinate
  `c₀ = ![-7, 11]`, plus injectivity and singular-matrix totality.
* Automatic logarithmic round count `dualLiftRounds` on `B = !![1, 3; 0, 1]` at `dSq = 1 / 4` and
  `q = 2` (`K = 2`), where both `K = 0` and `K = 1` fail direct rounding, plus falsification at the
  excluded `q = 1` boundary and degenerate `dSq ≤ 0` checks.
* Explicit smoothing-parameter satisfaction (`η_{1/1000}(intLattice !![2]) ≤ 8`), idealized `PMF`
  (`δ_samp = 0`) single-round bound, concrete fair-coin `ProbComp` sampler with `δ_samp < 1`
  yielding a strictly positive `regevModQOracle_succProb_ge` lower bound, secret rerandomization,
  and unconditional concrete-sampler and explicit-solver `bddFromLWE_isSolution_prob_ge` /
  `bddFromLWE_avgLWE_succProb_ge` recovery (via the `PrimeLWE.searchGame` bridge) with negative
  coordinates.
* Concrete input-reading `IsPPTOn` instantiation of `bddFromLWE`, `rerandomizeLWESolver`, and
  `wordSolverToListSolver`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BDDFromLWE

open Cslib Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open ProbabilityTheory Turing.MultiTapeTM ZLattice
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### 1. Dual basis inversion and `dualSecret` on a non-unimodular skewed basis -/

private example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; 0, 3]
    let c₀ : Fin 2 → ℤ := ![-7, 11]
    ∃ hB : B.det ≠ 0,
      intTableDualBasis (RowTable.ofMatrix B) =
        ⟨2, 2, [[1 / 2, 0], [-(1 / 2), 1 / 3]]⟩ ∧
      dualLatticeVec B c₀ = WithLp.toLp 2 ![-(7 / 2 : ℝ), 43 / 6] ∧
      dualSecret (intLattice B) (intLatticeBasis B hB) 5
        ⟨dualLatticeVec B c₀, dualLatticeVec_mem_dual hB c₀⟩ = ![3, 1] ∧
      dualLatticeVec B c₀ ≠ dualLatticeVec B ![-7, 12] := by
  intro B c₀
  have hB : B.det ≠ 0 := by decide
  have hinvQ : (B.map (Int.cast : ℤ → ℚ))⁻¹ = !![1 / 2, -(1 / 2); 0, 1 / 3] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hinvR : (matR B)⁻¹ = !![(1 / 2 : ℝ), -(1 / 2); 0, 1 / 3] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, matR, Matrix.mul_apply]
  refine ⟨hB, ?_, ?_, ?_, ?_⟩
  · rw [intTableDualBasis_ofMatrix hB, hinvQ]
    simp [RowTable.ofMatrix, List.ofFn_succ]
  · ext i
    fin_cases i <;> simp [dualLatticeVec, hinvR, c₀, Matrix.mulVec, dotProduct] <;> norm_num
  · rw [dualSecret_intLatticeBasis]
    funext j
    fin_cases j <;> decide
  · intro heq
    have hc := congrFun (dualLatticeVec_injective hB heq) 1
    simp [c₀] at hc

-- Totality of `intTableDualBasis` on a singular matrix and concrete `shiftLWESamples` check.
private example :
    let S := intTableDualBasis (RowTable.ofMatrix !![(1 : ℤ), 0; 0, 0])
    S.numRows = 2 ∧ S.numCols = 2 ∧ S.entry 1 1 = 0 ∧
      shiftLWESamples 5 [2, 3] [([1, 4], 2), ([3, 1], 0)] = [([1, 4], 1), ([3, 1], 4)] := by
  decide

/-! ### 2. Automatic round count `dualLiftRounds` and boundary guards -/

private example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 3; 0, 1]
    let e₀ : Fin 2 → ℝ := ![1 / 2, 0]
    intTableFrobSq (RowTable.ofMatrix B) = 11 ∧
      dualLiftRounds (RowTable.ofMatrix B) (1 / 4) = 2 ∧
      1 / 2 ≤ |((matR B)ᵀ *ᵥ e₀) 1| ∧
      1 / 2 ≤ |((matR B)ᵀ *ᵥ e₀) 1| / (2 : ℝ) ^ 1 ∧
      (∀ j : Fin 2, |((matR B)ᵀ *ᵥ e₀) j| / (2 : ℝ) ^ 2 < 1 / 2) ∧
      ¬ (|((matR B)ᵀ *ᵥ e₀) 1| / (1 : ℝ) ^ 2 < 1 / 2) ∧
      dualLiftRounds (RowTable.ofMatrix B) 0 = 1 ∧
      dualLiftRounds (RowTable.ofMatrix B) (-1) = 1 := by
  intro B e₀
  have hfrob : intTableFrobSq (RowTable.ofMatrix B) = 11 := by decide
  have hlog12 : Nat.log 2 12 = 3 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have hK : dualLiftRounds (RowTable.ofMatrix B) (1 / 4) = 2 := by
    rw [dualLiftRounds, hfrob]
    have hnum : (1 / 4 : ℚ).num = 1 := by norm_num
    have hden : (1 / 4 : ℚ).den = 4 := by norm_num
    rw [hnum, hden]
    change Nat.log 2 12 / 2 + 1 = 2
    rw [hlog12]
  have he : ‖WithLp.toLp 2 e₀‖ ^ 2 ≤ ((1 / 4 : ℚ) : ℝ) := by
    simp [EuclideanSpace.norm_sq_eq, e₀, Fin.sum_univ_two]
    norm_num
  refine ⟨hfrob, hK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [B, matR, e₀, Matrix.mulVec, dotProduct]
  · simp [B, matR, e₀, Matrix.mulVec, dotProduct]
    norm_num
  · intro j
    simpa only [hK, Nat.cast_ofNat] using dualLiftRounds_lt_half (q := 2) le_rfl B e₀ he j
  · simp [B, matR, e₀, Matrix.mulVec, dotProduct]
  · simp [dualLiftRounds]
  · simp [dualLiftRounds]

/-! ### 3. Smoothing parameter, idealized `PMF`, and concrete fair-coin `ProbComp` witness -/

private lemma smoothingParameter_twoZ_le :
    smoothingParameter (intLattice !![(2 : ℤ)]) (1 / 1000) ≤ 8 := by
  let B : Matrix (Fin 1) (Fin 1) ℤ := !![2]
  have hB : B.det ≠ 0 := by decide
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  refine smoothingParameter_le_of_dual_mass_le (intLattice B) (by norm_num) ?_
  refine gaussianMass_dual_sub_one_le_of_gap (intLattice B) 8 (by norm_num) (1 / 2)
    (by norm_num) (fun w hw => ?_) (1 / 1000) (by norm_num) ?_
  · obtain ⟨c, hc, -⟩ := existsUnique_dualLatticeVec_of_mem_dual hB w.property
    have hc0 : c 0 ≠ 0 := by
      intro h0
      apply hw
      apply Subtype.ext
      rw [hc]
      ext i
      fin_cases i
      simp [dualLatticeVec, h0, Matrix.mulVec, dotProduct]
    have hnorm : ‖(w : EuclideanSpace ℝ (Fin 1))‖ = |(c 0 : ℝ)| / 2 := by
      rw [hc, EuclideanSpace.norm_eq]
      simp [dualLatticeVec, B]
      ring
    have habs : (1 : ℝ) ≤ |(c 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
    linarith
  · rw [finrank_euclideanSpace_fin, pow_one]
    have harg : -3 * Real.pi * (8 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4 ≤ -((12 : ℕ) : ℝ) := by
      push_cast
      nlinarith [Real.pi_gt_three]
    have hexp := (Real.exp_le_exp.mpr harg).trans (Real.exp_le_half_pow 12 le_rfl)
    linarith [show (2 : ℝ) * (1 / 2 : ℝ) ^ (12 : ℕ) ≤ (1 / 1000 : ℝ) / (1 + 1 / 1000) by norm_num]

private lemma twoZ_smoothing_and_dist :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![2]
    Real.sqrt 2 * (2 : ℕ) * smoothingParameter (intLattice B) (1 / 1000) ≤ 24 ∧
      ‖WithLp.toLp 2 (fun i : Fin 1 => ((![-(29 / 20 : ℚ)] : Fin 1 → ℚ) i : ℝ)) -
        dualLatticeVec B ![-3]‖ = 1 / 20 ∧
      (1 / 20 : ℝ) ≤ (1 : ℝ) * (2 : ℕ) / (Real.sqrt 2 * 24) := by
  intro B
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · have hs := smoothingParameter_twoZ_le
    push_cast
    nlinarith [smoothingParameter_nonneg (intLattice B) (1 / 1000)]
  · rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, dualLatticeVec, B, Matrix.cons_val_zero,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    simp only [matR, Matrix.map_apply, Matrix.inv_def, Matrix.adjugate_fin_one, Matrix.det_fin_one]
    norm_num
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith

private lemma closeTo_uniform_zmod2 (χ : PMF (ZMod 2)) :
    CloseTo (PMF.uniformOfFintype (ZMod 2)) χ (ENNReal.ofReal (1 / 2)) := by
  refine closeTo_of_dist_le_ofReal ?_
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hne : (0 : ZMod 2) ≠ 1 := by decide
  have hsum := congrArg ENNReal.toReal χ.tsum_coe
  rw [tsum_fintype, huniv, Finset.sum_pair hne,
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at hsum
  have h0 : 0 ≤ (χ 0).toReal := ENNReal.toReal_nonneg
  have h1 : 0 ≤ (χ 1).toReal := ENNReal.toReal_nonneg
  have hu0 : (PMF.uniformOfFintype (ZMod 2) 0).toReal = 1 / 2 := by
    simp [PMF.uniformOfFintype_apply]
  have hu1 : (PMF.uniformOfFintype (ZMod 2) 1).toReal = 1 / 2 := by
    simp [PMF.uniformOfFintype_apply]
  have habs : |(1 / 2 : ℝ) - (χ 0).toReal| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsame : |(1 / 2 : ℝ) - (χ 1).toReal| = |(1 / 2 : ℝ) - (χ 0).toReal| := by
    rw [show (1 / 2 : ℝ) - (χ 1).toReal = -((1 / 2 : ℝ) - (χ 0).toReal) by linarith, abs_neg]
  rw [PMF.dist_eq, huniv, Finset.sum_pair hne, hu0, hu1, hsame]
  linarith

private noncomputable def unifBitSample : ProbComp (List ℕ × ℕ) := do
  let a ← ProbComp.sampleModNat 1 2
  let b ← ProbComp.sampleModNat 1 2
  return ([a], b)

private lemma eval_sampleModNat_one_two :
    ProbComp.eval (ProbComp.sampleModNat 1 2) =
      (PMF.uniformOfFintype (ZMod 2)).map ZMod.val := by
  rw [ProbComp.eval_sampleModNat]
  change (PMF.uniformOfFintype (ZMod 2)).map (fun x : ZMod 2 => x.val % 2) = _
  exact congrArg (PMF.map · _) (funext fun x => Nat.mod_eq_of_lt (ZMod.val_lt x))

private lemma closeTo_unifBitSample_lwe (s : Fin 1 → ZMod 2) (χ : PMF (ZMod 2)) :
    CloseTo (ProbComp.eval unifBitSample)
      ((discreteLWESample 2 s χ).map lweSampleToList) (ENNReal.ofReal (1 / 2)) := by
  have heq1 : PMF.uniformOfFintype (Fin 1 → ZMod 2) =
      (PMF.uniformOfFintype (ZMod 2)).map (fun x _ => x) :=
    (PMF.uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) (ZMod 2)).symm).symm
  have hev : ProbComp.eval unifBitSample =
      ((PMF.uniformOfFintype (Fin 1 → ZMod 2)).bind fun a =>
        (PMF.uniformOfFintype (ZMod 2)).map fun b => (a, b)).map lweSampleToList := by
    simp only [unifBitSample, ProbComp.eval_bind, ProbComp.eval_pure, eval_sampleModNat_one_two,
      heq1, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, lweSampleToList]
    rfl
  rw [hev]
  refine (CloseTo.bind_right (PMF.uniformOfFintype (Fin 1 → ZMod 2)) fun a _ => ?_).map
    lweSampleToList
  have hshift := congrArg (PMF.map fun z : ZMod 2 => (a, z))
    (PMF.uniformOfFintype_map_equiv (Equiv.addLeft (∑ i : Fin 1, a i * s i)))
  simp only [PMF.map_comp, Function.comp_def, Equiv.coe_addLeft] at hshift
  rw [← hshift]
  exact (closeTo_uniform_zmod2 χ).map fun y => (a, (∑ i : Fin 1, a i * s i) + y)

-- Concrete fair-coin `ProbComp` sampler witness with `δ_samp = 1 / 2 + 3 / 1000 < 1`, yielding
-- strictly positive bounds `494 / 1000` (`regevModQOracle_succProb_ge`) and `997 / 1000`
-- (`idealRegevModQ_succProb_ge`) at `B = !![2], q = 2, r = 24, α = 1, ε = 1 / 1000, c₀ = ![-3]`.
private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![2]
    let t₀ : Fin 1 → ℚ := ![-(29 / 20)]
    let c₀ : Fin 1 → ℤ := ![-3]
    let W : List (List ℕ × ℕ) → ProbComp (List ℤ) := fun _ => pure [-3]
    ∃ hB : B.det ≠ 0,
      (494 / 1000 : ℝ) ≤
        (PMF.toOuterMeasure (ProbComp.eval
          (regevModQOracle 1 (fun _ => unifBitSample) W (List.ofFn t₀)))
          {raw | ∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = (c₀ j : ZMod 2)}).toReal ∧
      (997 / 1000 : ℝ) ≤
        (((PMF.pi fun _ : Fin 1 =>
          regevSampleRounded (intLattice B) (intLatticeBasis B hB) 2 24 (1 / Real.sqrt 2)
            (by norm_num) (WithLp.toLp 2 fun i => (t₀ i : ℝ))).bind
          fun _ => PMF.pure ([-3] : List ℤ)).toOuterMeasure
          {raw | ∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = (c₀ j : ZMod 2)}).toReal := by
  intro B t₀ c₀ W
  have hB : B.det ≠ 0 := by decide
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  obtain ⟨hη, hnorm, hle⟩ := twoZ_smoothing_and_dist
  have hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      (1 : ℝ) * (2 : ℕ) / (Real.sqrt 2 * 24) := hnorm.trans_le hle
  have hideal := idealRegevModQ_succProb_ge (m := 1) (q := 2) (δ_lwe := 0) B hB
    (by norm_num) one_pos (by norm_num) hη (WithLp.toLp 2 fun i => (t₀ i : ℝ)) c₀ hdist
    (fun _ => PMF.pure [-3]) fun _ _ => by simp [PMF.toOuterMeasure_pure_apply, c₀]
  let tVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun i => (t₀ i : ℝ))
  let x₀ := (⟨dualLatticeVec B c₀, dualLatticeVec_mem_dual hB c₀⟩ :
    LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 1))) (intLattice B))
  have hregev := (closeTo_regevSampleRounded (intLattice B) (intLatticeBasis B hB) 2 24
    (1 / Real.sqrt 2) (by norm_num) (by positivity) x₀ (tVec - x₀) (1 / 1000) (by norm_num)
    (smoothingParameter_regev_le (by decide) (by norm_num) (by positivity) (norm_nonneg _)
      (by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 2 * 24)).mp hdist
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        linarith) hη)).map lweSampleToList
  rw [show (x₀ : EuclideanSpace ℝ (Fin 1)) + (tVec - x₀) = tVec by abel] at hregev
  have hsamp := ((closeTo_unifBitSample_lwe _ _).trans hregev.symm).mono
    (δ := ENNReal.ofReal (1 / 2 + 3 / 1000)) <| by
      rw [ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
  have hprob := regevModQOracle_succProb_ge (m := 1) (q := 2) (δ_lwe := 0) B hB
    (by norm_num) one_pos (by norm_num) (by norm_num) hη t₀ c₀ hdist (fun _ => unifBitSample)
    hsamp W fun _ _ => by simp [W, PMF.toOuterMeasure_pure_apply, c₀]
  refine ⟨hB, ?_, ?_⟩
  · norm_num at hprob ⊢
    linarith
  · norm_num at hideal ⊢
    linarith

/-! ### 4. Full `bddFromLWE` recovery and concrete input-reading `IsPPTOn` witness -/

private lemma dualLiftRounds_twoZ :
    dualLiftRounds (RowTable.ofMatrix !![(2 : ℤ)]) (1 / 160000) = 1 := by
  have hfrob : intTableFrobSq (RowTable.ofMatrix !![(2 : ℤ)]) = 4 := by decide
  have hnum : (1 / 160000 : ℚ).num = 1 := by norm_num
  have hden : (1 / 160000 : ℚ).den = 160000 := by norm_num
  rw [dualLiftRounds, hfrob, hnum, hden]
  norm_num

private lemma twoZ_smoothing_and_dist_small :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![2]
    Real.sqrt 2 * (2 : ℕ) * smoothingParameter (intLattice B) (1 / 1000) ≤ 24 ∧
      ‖WithLp.toLp 2 (fun i : Fin 1 => ((![-(599 / 400 : ℚ)] : Fin 1 → ℚ) i : ℝ)) -
        dualLatticeVec B ![-3]‖ = 1 / 400 ∧
      (1 / 400 : ℝ) ≤ (1 / 16 : ℝ) * (2 : ℕ) / (Real.sqrt 2 * 24) := by
  intro B
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · have hs := smoothingParameter_twoZ_le
    push_cast
    nlinarith [smoothingParameter_nonneg (intLattice B) (1 / 1000)]
  · rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, dualLatticeVec, B, Matrix.cons_val_zero,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, matR, Matrix.map_apply,
      Matrix.inv_def, Matrix.adjugate_fin_one, Matrix.det_fin_one]
    norm_num
    rw [show (160000 : ℝ) = 400 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith

private lemma card_fin2000_Ico {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2000) :
    (Finset.univ.filter fun k : Fin 2000 => a ≤ k.val ∧ k.val < b).card = b - a := by
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin 2000 => a ≤ k.val ∧ k.val < b)
      (Finset.univ.filter fun k : Fin 2000 => k.val < a) := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    omega
  have hunion : (Finset.univ.filter fun k : Fin 2000 => k.val < b) =
      (Finset.univ.filter fun k : Fin 2000 => a ≤ k.val ∧ k.val < b) ∪
        (Finset.univ.filter fun k : Fin 2000 => k.val < a) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have h := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Fin.card_filter_val_lt, Fin.card_filter_val_lt] at h
  omega

private lemma approxPMF4_fiber_card {c1 c2 c3 : ℕ} (h12 : c1 ≤ c2) (h23 : c2 ≤ c3)
    (h3 : c3 ≤ 2000) :
    (Finset.univ.filter fun k : Fin 2000 => (0 : Fin 4) =
        if k.val < c1 then 0 else if k.val < c2 then 1 else if k.val < c3 then 2 else 3).card = c1 ∧
      (Finset.univ.filter fun k : Fin 2000 => (1 : Fin 4) =
        if k.val < c1 then 0 else if k.val < c2 then 1 else if k.val < c3 then 2 else 3).card =
          c2 - c1 ∧
      (Finset.univ.filter fun k : Fin 2000 => (2 : Fin 4) =
        if k.val < c1 then 0 else if k.val < c2 then 1 else if k.val < c3 then 2 else 3).card =
          c3 - c2 ∧
      (Finset.univ.filter fun k : Fin 2000 => (3 : Fin 4) =
        if k.val < c1 then 0 else if k.val < c2 then 1 else if k.val < c3 then 2 else 3).card =
          2000 - c3 := by
  have hk0 : (Finset.univ.filter fun k : Fin 2000 => (0 : Fin 4) =
      if k.val < c1 then 0 else if k.val < c2 then 1 else if k.val < c3 then 2 else 3) =
      Finset.univ.filter fun k : Fin 2000 => k.val < c1 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;>
      first | exact iff_of_true rfl (by omega) | exact iff_of_false (by decide) (by omega)
  have hk1 : (Finset.univ.filter fun k : Fin 2000 => (1 : Fin 4) =
      if k.val < c1 then 0 else if k.val < c2 then 1 else if k.val < c3 then 2 else 3) =
      Finset.univ.filter fun k : Fin 2000 => c1 ≤ k.val ∧ k.val < c2 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;>
      first | exact iff_of_true rfl (by omega) | exact iff_of_false (by decide) (by omega)
  have hk2 : (Finset.univ.filter fun k : Fin 2000 => (2 : Fin 4) =
      if k.val < c1 then 0 else if k.val < c2 then 1 else if k.val < c3 then 2 else 3) =
      Finset.univ.filter fun k : Fin 2000 => c2 ≤ k.val ∧ k.val < c3 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;>
      first | exact iff_of_true rfl (by omega) | exact iff_of_false (by decide) (by omega)
  have hk3 : (Finset.univ.filter fun k : Fin 2000 => (3 : Fin 4) =
      if k.val < c1 then 0 else if k.val < c2 then 1 else if k.val < c3 then 2 else 3) =
      Finset.univ.filter fun k : Fin 2000 => c3 ≤ k.val ∧ k.val < 2000 := by
    ext k
    have hk := k.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;>
      first | exact iff_of_true rfl (by omega) | exact iff_of_false (by decide) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hk0, Fin.card_filter_val_lt, min_eq_right (h12.trans (h23.trans h3))]
  · rw [hk1, card_fin2000_Ico h12 (h23.trans h3)]
  · rw [hk2, card_fin2000_Ico h23 h3]
  · rw [hk3, card_fin2000_Ico h3 le_rfl]

private noncomputable def approxPMF4 (ν : PMF (Fin 4)) : ProbComp (Fin 4) := do
  let k ← ProbComp.unifFin 1999
  let c1 := Nat.floor (2000 * (ν 0).toReal)
  let c2 := Nat.floor (2000 * ((ν 0).toReal + (ν 1).toReal))
  let c3 := Nat.floor (2000 * ((ν 0).toReal + (ν 1).toReal + (ν 2).toReal))
  return if k.val < c1 then 0 else if k.val < c2 then 1 else if k.val < c3 then 2 else 3

private lemma approxPMF4_toReal_abs_sub_le (ν : PMF (Fin 4)) (i : Fin 4) :
    |(ProbComp.eval (approxPMF4 ν) i).toReal - (ν i).toReal| ≤ 1 / 2000 := by
  have hsum := congrArg ENNReal.toReal ν.tsum_coe
  rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
    Fin.sum_univ_four, ENNReal.toReal_one] at hsum
  have hp0 : ∀ j, 0 ≤ (ν j).toReal := fun _ => ENNReal.toReal_nonneg
  let s1 := (ν 0).toReal
  let s2 := s1 + (ν 1).toReal
  let s3 := s2 + (ν 2).toReal
  let c1 := Nat.floor (2000 * s1)
  let c2 := Nat.floor (2000 * s2)
  let c3 := Nat.floor (2000 * s3)
  have hc12 : c1 ≤ c2 := Nat.floor_mono (by linarith [hp0 1])
  have hc23 : c2 ≤ c3 := Nat.floor_mono (by linarith [hp0 2])
  have hc3 : c3 ≤ 2000 := Nat.floor_le_of_le (by
    norm_num
    linarith [hp0 3])
  have h1_lo : 2000 * s1 - 1 < c1 := by linarith [Nat.lt_floor_add_one (2000 * s1)]
  have h1_hi : (c1 : ℝ) ≤ 2000 * s1 := Nat.floor_le (by positivity)
  have h2_lo : 2000 * s2 - 1 < c2 := by linarith [Nat.lt_floor_add_one (2000 * s2)]
  have h2_hi : (c2 : ℝ) ≤ 2000 * s2 := Nat.floor_le (by positivity)
  have h3_lo : 2000 * s3 - 1 < c3 := by linarith [Nat.lt_floor_add_one (2000 * s3)]
  have h3_hi : (c3 : ℝ) ≤ 2000 * s3 := Nat.floor_le (by positivity)
  obtain ⟨hf0, hf1, hf2, hf3⟩ := approxPMF4_fiber_card hc12 hc23 hc3
  have heval : (ProbComp.eval (approxPMF4 ν) i).toReal =
      ((Finset.univ.filter fun k : Fin 2000 =>
        i = (if k.val < c1 then 0 else if k.val < c2 then 1
          else if k.val < c3 then 2 else 3)).card : ℝ) / 2000 := by
    rw [approxPMF4, ProbComp.eval_bind, ProbComp.eval_unifFin]
    simp only [ProbComp.eval_pure, PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply,
      Fintype.card_fin, tsum_fintype, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      div_eq_mul_inv]
    rfl
  rw [heval]
  by_cases h0 : i = 0
  · subst h0
    rw [hf0]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · by_cases h1 : i = 1
    · subst h1
      rw [hf1, Nat.cast_sub hc12]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · by_cases h2 : i = 2
      · subst h2
        rw [hf2, Nat.cast_sub hc23]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have h3' : i = 3 := Fin.ext (by omega)
        subst h3'
        rw [hf3, Nat.cast_sub hc3]
        exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma closeTo_approxPMF4 (ν : PMF (Fin 4)) :
    CloseTo (ProbComp.eval (approxPMF4 ν)) ν (ENNReal.ofReal (1 / 1000)) := by
  refine closeTo_of_dist_le_ofReal ?_
  rw [PMF.dist_eq, Fin.sum_univ_four]
  have h0 := approxPMF4_toReal_abs_sub_le ν 0
  have h1 := approxPMF4_toReal_abs_sub_le ν 1
  have h2 := approxPMF4_toReal_abs_sub_le ν 2
  have h3 := approxPMF4_toReal_abs_sub_le ν 3
  linarith

private noncomputable def fourEquiv : (Fin 1 → ZMod 2) × ZMod 2 ≃ Fin 4 :=
  (Fintype.equivFin ((Fin 1 → ZMod 2) × ZMod 2)).trans (finCongr (by decide))

private noncomputable def regevApproxSample (t : List ℚ) : ProbComp (List ℕ × ℕ) :=
  let hB : (!![(2 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ).det ≠ 0 := by decide
  let tVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun i => (t.getD i.val 0 : ℝ)
  let μ := regevSampleRounded (intLattice !![(2 : ℤ)]) (intLatticeBasis !![2] hB) 2 24
    ((1 / 16 : ℝ) / Real.sqrt 2) (by norm_num) tVec
  (fun k => lweSampleToList (fourEquiv.symm k)) <$> approxPMF4 (μ.map fourEquiv)

private lemma closeTo_regevApproxSample
    (hB : (!![(2 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ).det ≠ 0) (t' : Fin 1 → ℚ) :
    CloseTo (ProbComp.eval (regevApproxSample (List.ofFn t')))
      ((regevSampleRounded (intLattice !![(2 : ℤ)]) (intLatticeBasis !![2] hB) 2 24
        ((1 / 16 : ℝ) / Real.sqrt 2) (by norm_num)
        (WithLp.toLp 2 fun i => (t' i : ℝ))).map lweSampleToList)
      (ENNReal.ofReal (1 / 1000)) := by
  have ht : (WithLp.toLp 2 fun i : Fin 1 => ((List.ofFn t').getD i.val 0 : ℝ)) =
      WithLp.toLp 2 fun i : Fin 1 => (t' i : ℝ) := by
    ext i
    rw [Fin.eq_zero i]
    simp
  have hmap : ((regevSampleRounded (intLattice !![(2 : ℤ)]) (intLatticeBasis !![2] hB) 2 24
      ((1 / 16 : ℝ) / Real.sqrt 2) (by norm_num)
      (WithLp.toLp 2 fun i => (t' i : ℝ))).map fourEquiv).map
      (fun k => lweSampleToList (fourEquiv.symm k)) =
      (regevSampleRounded (intLattice !![(2 : ℤ)]) (intLatticeBasis !![2] hB) 2 24
        ((1 / 16 : ℝ) / Real.sqrt 2) (by norm_num)
        (WithLp.toLp 2 fun i => (t' i : ℝ))).map lweSampleToList := by
    rw [PMF.map_comp]
    simp [Function.comp_def]
  rw [regevApproxSample, ProbComp.eval_map, ht, ← hmap]
  exact (closeTo_approxPMF4 _).map (fun k => lweSampleToList (fourEquiv.symm k))

private lemma roundedGaussian_two_apply_one_le {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 16) :
    (roundedGaussian 2 β 1).toReal ≤ 1 / 96 := by
  let v : ℝ≥0 := (β ^ 2 / (2 * Real.pi)).toNNReal
  have hv : (v : ℝ) = β ^ 2 / (2 * Real.pi) := Real.coe_toNNReal _ (by positivity)
  have hsub : roundMod 2 ⁻¹' {(1 : ZMod 2)} ⊆ {x : ℝ | (1 / 4 : ℝ) ≤ |x - 0|} := by
    intro x hx
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le, sub_zero, abs_lt] at hlt
    have hfl : ⌊(2 : ℝ) * x + 2⁻¹⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
    have hzero : roundMod 2 x = 0 := by simp [roundMod, round_eq, hfl]
    exact (by decide : (0 : ZMod 2) ≠ 1) (hzero.symm.trans hx)
  have hmeas : roundedGaussian 2 β 1 ≤ ENNReal.ofReal ((v : ℝ) / (1 / 4 : ℝ) ^ 2) := by
    rw [roundedGaussian_apply]
    exact (MeasureTheory.measure_mono hsub).trans
      (gaussianReal_meas_ge_le 0 v (by norm_num : (0 : ℝ) < 1 / 4))
  have hreal := ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas
  rw [hv] at hreal
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq : β ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
  refine hreal.trans ?_
  rw [div_div, div_le_iff₀ (by positivity)]
  nlinarith

private lemma prob_good_matrix_noise_ge (χ : PMF (ZMod 2)) :
    1 - ((1 / 32 : ℝ) + 5 * (χ 1).toReal) ≤
      ((((PMF.uniformOfFintype (Matrix (Fin 5) (Fin 1) (ZMod 2))).bind fun A =>
        (PMF.pi fun _ : Fin 5 => χ).map fun e => (A, e)).toOuterMeasure
          {p | (∃ i : Fin 5, p.1 i 0 ≠ 0) ∧ (∀ i : Fin 5, p.2 i = 0)})).toReal := by
  let μ := (PMF.uniformOfFintype (Matrix (Fin 5) (Fin 1) (ZMod 2))).bind fun A =>
    (PMF.pi fun _ : Fin 5 => χ).map fun e => (A, e)
  let E : Set (Matrix (Fin 5) (Fin 1) (ZMod 2) × (Fin 5 → ZMod 2)) :=
    {p | (∃ i : Fin 5, p.1 i 0 ≠ 0) ∧ (∀ i : Fin 5, p.2 i = 0)}
  have hcompl := PMF.toOuterMeasure_toReal_add_compl μ E
  have hbadA : (μ.toOuterMeasure {p | ∀ i : Fin 5, p.1 i 0 = 0}).toReal = 1 / 32 := by
    have hsub : {p : Matrix (Fin 5) (Fin 1) (ZMod 2) × (Fin 5 → ZMod 2) | ∀ i, p.1 i 0 = 0} =
        Prod.fst ⁻¹' {0} := by
      ext ⟨A, e⟩
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h => Matrix.ext fun i j => ?_, fun h i => by simp [h]⟩
      rw [Fin.eq_zero j]
      exact h i
    have hfst : μ.map Prod.fst = PMF.uniformOfFintype (Matrix (Fin 5) (Fin 1) (ZMod 2)) := by
      have hc : ∀ A : Matrix (Fin 5) (Fin 1) (ZMod 2),
          (PMF.pi fun _ : Fin 5 => χ).map (fun _ => A) = PMF.pure A := fun A => PMF.map_const _ _
      simp only [μ, PMF.map_bind, PMF.map_comp, Function.comp_def, hc, PMF.bind_pure]
    have hcard : Fintype.card (Matrix (Fin 5) (Fin 1) (ZMod 2)) = 32 := by decide
    rw [hsub, ← PMF.toOuterMeasure_map_apply, hfst, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, hcard]
    norm_num
  have hbadE : (μ.toOuterMeasure {p | ∃ i : Fin 5, p.2 i ≠ 0}).toReal ≤ 5 * (χ 1).toReal := by
    have hsub : {p : Matrix (Fin 5) (Fin 1) (ZMod 2) × (Fin 5 → ZMod 2) | ∃ i, p.2 i ≠ 0} =
        ⋃ i : Fin 5, {p | p.2 i ≠ 0} := by
      ext p
      simp
    have hsnd : μ.map Prod.snd = PMF.pi fun _ : Fin 5 => χ := by
      simp only [μ, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
      exact PMF.map_id _
    have hi (i : Fin 5) : (μ.toOuterMeasure {p | p.2 i ≠ 0}).toReal = (χ 1).toReal := by
      have heq : {p : Matrix (Fin 5) (Fin 1) (ZMod 2) × (Fin 5 → ZMod 2) | p.2 i ≠ 0} =
          (fun p => p.2 i) ⁻¹' {1} := by
        ext ⟨A, e⟩
        simp [(by decide : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1)]
      rw [heq, ← PMF.toOuterMeasure_map_apply,
        show (fun p : Matrix (Fin 5) (Fin 1) (ZMod 2) × (Fin 5 → ZMod 2) => p.2 i) =
          (fun e => e i) ∘ Prod.snd from rfl, ← PMF.map_comp, hsnd, PMF.pi_map_eval,
        PMF.toOuterMeasure_apply_singleton]
    have hle := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun _ _ => PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_iUnion_fintype_le μ.toOuterMeasure fun i : Fin 5 => {p | p.2 i ≠ 0})
    rw [ENNReal.toReal_sum (fun _ _ => PMF.toOuterMeasure_ne_top _ _)] at hle
    simp_rw [hi] at hle
    simpa [hsub] using hle
  have hcov : Eᶜ ⊆ {p | ∀ i : Fin 5, p.1 i 0 = 0} ∪ {p | ∃ i : Fin 5, p.2 i ≠ 0} := by
    rintro ⟨A, e⟩ h
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_forall, not_exists,
      not_not] at hnot
    exact h hnot
  have hle_union := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩)
    ((μ.toOuterMeasure.mono hcov).trans
      (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _))
  change (μ.toOuterMeasure Eᶜ).toReal ≤ _ at hle_union
  rw [ENNReal.toReal_add
    (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)] at hle_union
  linarith

private lemma decodeZModRows_encMatrix_5x2 (M : Matrix (Fin 5) (Fin 2) (ZMod 2)) :
    PrimeLWE.decodeZModRows 2 (PrimeLWE.encMatrix 5 2 2 M) =
      List.ofFn fun i => List.ofFn fun j => (M i j).val := by
  dsimp only [PrimeLWE.decodeZModRows, PrimeLWE.encMatrix, Function.Embedding.coeFn_mk]
  rw [Turing.MultiTapeTM.frames_encList, List.map_ofFn]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have hi' : i < 5 := by simpa using hi₂
  simp only [List.getElem_ofFn, Function.comp_def, Turing.MultiTapeTM.frames_encList,
    List.getElem_map]
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
  have hj' : j < 2 := by simpa using hj₂
  simp only [List.getElem_ofFn, List.getElem_map, PrimeLWE.encZMod,
    Function.Embedding.coeFn_mk, Turing.MultiTapeTM.decodeIntBin_encIntBin, ZMod.cast_eq_val]
  norm_cast
  exact Nat.mod_eq_of_lt (ZMod.val_lt (M ⟨i, hi'⟩ ⟨j, hj'⟩))

private def firstNonzeroWordSolver (word : List Bool) : ProbComp (List Bool) :=
  let b := match (PrimeLWE.decodeZModRows 2 word).find? (fun row => decide (row.getD 1 0 = 1)) with
    | some row => row.getD 0 0 % 2
    | none => 0
  pure (PrimeLWE.encodeNatVec [b])

private lemma firstNonzeroWordSolver_eq_of_good
    (s : Fin 1 → ZMod 2) (A : Matrix (Fin 5) (Fin 1) (ZMod 2)) (e : Fin 5 → ZMod 2)
    (hA : ∃ i : Fin 5, A i 0 ≠ 0) (he : ∀ i : Fin 5, e i = 0) :
    firstNonzeroWordSolver (PrimeLWE.encMatrix 5 2 2 (LWE.publicMatrix A s e)) =
      pure (PrimeLWE.encZModVec 1 2 s) := by
  obtain ⟨i₀, hi₀⟩ := hA
  have hi₀_val : (A i₀ 0).val = 1 := by
    have hlt := ZMod.val_lt (A i₀ 0)
    have hne : (A i₀ 0).val ≠ 0 := fun h => hi₀ ((ZMod.val_eq_zero _).mp h)
    omega
  dsimp only [firstNonzeroWordSolver]
  rw [decodeZModRows_encMatrix_5x2]
  have hsome : ∃ row,
      (List.ofFn fun i => List.ofFn fun j => (LWE.publicMatrix A s e i j).val).find?
        (fun row => decide (row.getD 1 0 = 1)) = some row := by
    cases h : (List.ofFn fun i => List.ofFn fun j => (LWE.publicMatrix A s e i j).val).find?
        (fun row => decide (row.getD 1 0 = 1)) with
    | some row => exact ⟨row, rfl⟩
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp h _ (List.mem_ofFn.mpr ⟨i₀, rfl⟩)
      simp [LWE.publicMatrix, hi₀_val] at hnone
  obtain ⟨row, hrow⟩ := hsome
  have hmem := List.mem_ofFn.mp (List.mem_of_find?_eq_some hrow)
  have hpred := List.find?_some hrow
  obtain ⟨i, rfl⟩ := hmem
  have hi1_val : (A i 0).val = 1 := by
    simpa [LWE.publicMatrix] using decide_eq_true_eq.mp hpred
  have hi1 : A i 0 = 1 := ZMod.val_injective 2 (hi1_val.trans (by decide))
  have hb : ((List.ofFn fun j => (LWE.publicMatrix A s e i j).val).getD 0 0 % 2) =
      (s 0).val := by
    simp [LWE.publicMatrix, Matrix.mulVec, dotProduct, he i, hi1,
      Nat.mod_eq_of_lt (ZMod.val_lt (s 0))]
  rw [hrow]
  dsimp only
  rw [hb]
  rfl

private lemma firstNonzeroWordSolver_succProb_ge :
    ∀ β ∈ Set.Icc ((1 / 16 : ℝ) / Real.sqrt 2) (1 / 16 : ℝ),
      (9 / 10 : ℝ) ≤ (Game.succProbability
        (PrimeLWE.searchGame 1 5 2 (roundedGaussian 2 β) firstNonzeroWordSolver) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro β hβ
  have hchi := roundedGaussian_two_apply_one_le (lt_of_lt_of_le (by positivity) hβ.1) hβ.2
  have hfixed (s : Fin 1 → ZMod 2) :
      1 - ((1 / 32 : ℝ) + 5 * (roundedGaussian 2 β 1).toReal) ≤
        (((PMF.uniformOfFintype (Matrix (Fin 5) (Fin 1) (ZMod 2))).bind fun A =>
          (PMF.pi fun _ : Fin 5 => roundedGaussian 2 β).bind fun e =>
            (ProbComp.eval (firstNonzeroWordSolver
              (PrimeLWE.encMatrix 5 2 2 (LWE.publicMatrix A s e)))).map fun w =>
                decide (w = PrimeLWE.encZModVec 1 2 s)) true).toReal := by
    refine (prob_good_matrix_noise_ge (roundedGaussian 2 β)).trans ?_
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun A => mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.bind_apply]
    refine tsum_le_tsum fun e => ?_
    by_cases hgood : (∃ i : Fin 5, A i 0 ≠ 0) ∧ ∀ i : Fin 5, e i = 0
    · have heq := firstNonzeroWordSolver_eq_of_good s A e hgood.1 hgood.2
      simp [hgood, heq]
    · simp [hgood]
  have hgame : (Game.succProbability
      (PrimeLWE.searchGame 1 5 2 (roundedGaussian 2 β) firstNonzeroWordSolver) : ℝ) =
      ∑ s : Fin 1 → ZMod 2, (1 / 2 : ℝ) *
        (((PMF.uniformOfFintype (Matrix (Fin 5) (Fin 1) (ZMod 2))).bind fun A =>
          (PMF.pi fun _ : Fin 5 => roundedGaussian 2 β).bind fun e =>
            (ProbComp.eval (firstNonzeroWordSolver
              (PrimeLWE.encMatrix 5 2 2 (LWE.publicMatrix A s e)))).map fun w =>
                decide (w = PrimeLWE.encZModVec 1 2 s)) true).toReal := by
    rw [Game.coe_succProbability]
    unfold PrimeLWE.searchGame
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
      (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one,
      show ((2 : ℕ) : ℝ)⁻¹ = 1 / 2 by norm_num]
    rfl
  rw [hgame]
  have hsum : ∑ s : Fin 1 → ZMod 2, (1 / 2 : ℝ) *
      (1 - ((1 / 32 : ℝ) + 5 * (roundedGaussian 2 β 1).toReal)) ≤
      ∑ s : Fin 1 → ZMod 2, (1 / 2 : ℝ) *
        (((PMF.uniformOfFintype (Matrix (Fin 5) (Fin 1) (ZMod 2))).bind fun A =>
          (PMF.pi fun _ : Fin 5 => roundedGaussian 2 β).bind fun e =>
            (ProbComp.eval (firstNonzeroWordSolver
              (PrimeLWE.encMatrix 5 2 2 (LWE.publicMatrix A s e)))).map fun w =>
                decide (w = PrimeLWE.encZModVec 1 2 s)) true).toReal :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hfixed s) (by norm_num)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    pow_one, nsmul_eq_mul] at hsum
  linarith

private def firstNonzeroListSolver (samples : List (List ℕ × ℕ)) : ProbComp (List ℤ) :=
  pure <| match samples.find? (fun p => decide (p.1.getD 0 0 % 2 = 1)) with
    | some p => [(p.2 : ℤ)]
    | none => [0]

private lemma firstNonzeroListSolver_succProb_ge :
    ∀ (s : Fin 1 → ZMod 2) (β : ℝ), β ∈ Set.Icc ((1 / 16 : ℝ) / Real.sqrt 2) (1 / 16 : ℝ) →
      (9 / 10 : ℝ) ≤ (((PMF.pi fun _ : Fin 5 =>
        discreteLWESample 2 s (roundedGaussian 2 β)).bind fun X =>
        ProbComp.eval (firstNonzeroListSolver
          (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s j}).toReal := by
  intro s β hβ
  have hchi := roundedGaussian_two_apply_one_le (lt_of_lt_of_le (by positivity) hβ.1) hβ.2
  have hpi : (PMF.pi fun _ : Fin 5 => discreteLWESample 2 s (roundedGaussian 2 β)) =
      ((PMF.uniformOfFintype (Matrix (Fin 5) (Fin 1) (ZMod 2))).bind fun A =>
        (PMF.pi fun _ : Fin 5 => roundedGaussian 2 β).map fun e => (A, e)).map
          fun p i => (p.1 i, (p.1 *ᵥ s) i + p.2 i) := by
    simp only [discreteLWESample, PMF.pi_bind, PMF.pi_uniformOfFintype, PMF.map_bind,
      PMF.map_comp, Function.comp_def]
    refine congrArg _ (funext fun A => ?_)
    exact PMF.pi_map (fun _ : Fin 5 => roundedGaussian 2 β) fun i e => (A i, (A *ᵥ s) i + e)
  rw [hpi, PMF.bind_map, PMF.bind_bind]
  refine ((prob_good_matrix_noise_ge (roundedGaussian 2 β)).trans ?_).trans' (by linarith)
  refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) ?_
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun A => mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
  rw [PMF.toOuterMeasure_map_apply, PMF.bind_map, PMF.toOuterMeasure_apply,
    PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun e => ?_
  by_cases hgood : (∃ i : Fin 5, A i 0 ≠ 0) ∧ ∀ i : Fin 5, e i = 0
  · obtain ⟨i₀, hi₀⟩ := hgood.1
    have hi₀_val : (A i₀ 0).val = 1 := by
      have hlt := ZMod.val_lt (A i₀ 0)
      have hne : (A i₀ 0).val ≠ 0 := fun h => hi₀ ((ZMod.val_eq_zero _).mp h)
      omega
    have hsome : ∃ p, (List.ofFn fun i : Fin 5 =>
        lweSampleToList (A i, (A *ᵥ s) i + e i)).find?
          (fun p => decide (p.1.getD 0 0 % 2 = 1)) = some p := by
      cases h : (List.ofFn fun i : Fin 5 =>
          lweSampleToList (A i, (A *ᵥ s) i + e i)).find?
            (fun p => decide (p.1.getD 0 0 % 2 = 1)) with
      | some p => exact ⟨p, rfl⟩
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp h _ (List.mem_ofFn.mpr ⟨i₀, rfl⟩)
        simp [lweSampleToList, hi₀_val] at hnone
    obtain ⟨p, hp⟩ := hsome
    have hmem := List.mem_ofFn.mp (List.mem_of_find?_eq_some hp)
    have hpred := List.find?_some hp
    obtain ⟨i, rfl⟩ := hmem
    have hi1_val : (A i 0).val = 1 := by
      simpa [lweSampleToList, Nat.mod_eq_of_lt (ZMod.val_lt _)] using decide_eq_true_eq.mp hpred
    have hi1 : A i 0 = 1 := ZMod.val_injective 2 (hi1_val.trans (by decide))
    have hres : firstNonzeroListSolver (List.ofFn fun k =>
        lweSampleToList (A k, (A *ᵥ s) k + e k)) = pure [((s 0).val : ℤ)] := by
      dsimp only [firstNonzeroListSolver]
      rw [hp]
      simp [lweSampleToList, Matrix.mulVec, dotProduct, hgood.2 i, hi1]
    rw [Function.comp_apply, Function.comp_apply, hres, ProbComp.eval_pure,
      PMF.toOuterMeasure_pure_apply]
    simp [hgood, Fin.forall_fin_one]
  · simp [hgood]

-- Unconditional `bddFromLWE_avgLWE_succProb_ge` evaluation at
-- `n = 1, B = !![2], q = 2, m = 5, K = 1, c₀ = ![-3], α = 1 / 16` via `regevApproxSample`,
-- `firstNonzeroWordSolver`, and the `PrimeLWE.searchGame` bridge.
private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![2]
    let t₀ : Fin 1 → ℚ := ![-(599 / 400)]
    (4 / 5 : ℝ) ≤
      ((ProbComp.eval (bddFromLWE 2 5 regevApproxSample
        (rerandomizeLWESolver 1 2 8 (wordSolverToListSolver 2 firstNonzeroWordSolver))
        ⟨0, RowTable.ofMatrix B, List.ofFn t₀, 1 / 160000⟩)).toOuterMeasure {[-3]}).toReal := by
  intro B t₀
  have hB : B.det ≠ 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hη, hnorm, hle⟩ := twoZ_smoothing_and_dist_small
  let c₀ : Fin 1 → ℤ := ![-3]
  let e₀ : Fin 1 → ℝ := fun i => (t₀ i : ℝ) - dualLatticeVec B c₀ i
  have hK := dualLiftRounds_twoZ
  have hsq : ‖WithLp.toLp 2 e₀‖ ^ 2 ≤ ((1 / 160000 : ℚ) : ℝ) := by
    rw [show ‖WithLp.toLp 2 e₀‖ = 1 / 400 from hnorm]
    norm_num
  have hprob := bddFromLWE_avgLWE_succProb_ge (q := 2) (m := 5) (width := 8) (κ := 0) le_rfl B hB
    t₀ c₀ e₀ (1 / 160000) (r := 24) (α := 1 / 16) (ε := 1 / 1000) (δ_samp := 1 / 1000)
    (δ_lwe := 1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hη
    (hnorm.trans_le hle) hsq (fun i => by simp [e₀]) regevApproxSample
    (fun t' _ => closeTo_regevApproxSample hB t') (wordSolverToListSolver 2 firstNonzeroWordSolver)
    fun β hβ => (by linarith [firstNonzeroWordSolver_succProb_ge β hβ] : 1 - (1 / 10 : ℝ) ≤ _).trans
      (succProb_wordSolverToListSolver_ge_primeSearchGame (roundedGaussian 2 β)
        firstNonzeroWordSolver)
  have hlist : List.ofFn c₀ = [-3] := by decide
  rw [hlist, hK] at hprob
  norm_num at hprob ⊢
  linarith

-- Unconditional `bddFromLWE_isSolution_prob_ge` witness for `BDD.IsSolution` event monotonicity
-- using `regevApproxSample` and `firstNonzeroListSolver`.
private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![2]
    let t₀ : Fin 1 → ℚ := ![-(599 / 400)]
    let Ldual :=
      LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 1))) (intLattice B)
    let x₀ := dualLatticeVec B ![-3]
    (4 / 5 : ℝ) ≤
      (PMF.toOuterMeasure (ProbComp.eval
        (bddFromLWE 2 5 regevApproxSample firstNonzeroListSolver
          ⟨0, RowTable.ofMatrix B, List.ofFn t₀, 1 / 160000⟩))
        {raw | dualLatticeVec B (fun j => raw.getD j.val 0) = x₀ ∧
          BDD.IsSolution Ldual ((1 / 16 : ℝ) * (2 : ℕ) / (Real.sqrt 2 * 24))
            (WithLp.toLp 2 fun i => (t₀ i : ℝ))
            (dualLatticeVec B (fun j => raw.getD j.val 0))}).toReal := by
  intro B t₀ Ldual x₀
  have hB : B.det ≠ 0 := by decide
  obtain ⟨hη, hnorm, hle⟩ := twoZ_smoothing_and_dist_small
  have hK := dualLiftRounds_twoZ
  have hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - x₀‖ ^ 2 ≤ ((1 / 160000 : ℚ) : ℝ) := by
    rw [hnorm]
    norm_num
  have hprob := bddFromLWE_isSolution_prob_ge (q := 2) (m := 5) (κ := 0) le_rfl B hB t₀ (1 / 160000)
    (x₀ := x₀) (r := 24) (α := 1 / 16) (ε := 1 / 1000) (δ_samp := 1 / 1000) (δ_lwe := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hη
    ⟨dualLatticeVec_mem_dual hB ![-3], hnorm.trans_le hle⟩ hsq
    regevApproxSample (fun t' _ => closeTo_regevApproxSample hB t') firstNonzeroListSolver
    fun s β hβ => by linarith [firstNonzeroListSolver_succProb_ge s β hβ]
  rw [hK] at hprob
  norm_num at hprob ⊢
  linarith

-- Concrete input-reading `IsPPTOn` instantiation for `bddFromLWE` composed with
-- `rerandomizeLWESolver` and `wordSolverToListSolver`.
private noncomputable def toySample (t : List ℚ) : ProbComp (List ℕ × ℕ) := do
  let b ← ProbComp.sampleModNat 2 5
  return ([t.length], b)

private def toyWordSolver (w : List Bool) : ProbComp (List Bool) :=
  pure (w.take 4)

private example :
    IsPPTOn BDDInput.enc (encList encIntBin)
      (fun inp => bddFromLWE 5 3 toySample
        (rerandomizeLWESolver 1 5 4 (wordSolverToListSolver 5 toyWordSolver)) inp) := by
  have hsamp : IsPPTOn (encProd BDDInput.enc (encList encRat)) encLWESample
      (fun p => toySample p.2) :=
    (isPPTOn_sampleModNat (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 5)).bind_with
      (by realize_ppt : ComputableInPolyTime
        (fun p : (BDDInput × List ℚ) × ℕ => ([p.1.2.length], p.2))
        (encProd (encProd BDDInput.enc (encList encRat)) encNat) encLWESample).isPPTOn
  have hword : IsPPTOn (encProd BDDInput.enc encBits) encBits (fun p => toyWordSolver p.2) :=
    (by realize_ppt : ComputableInPolyTime
      (fun p : BDDInput × List Bool => p.2.take 4)
      (encProd BDDInput.enc encBits) encBits).isPPTOn
  have hlist := isPPTOn_wordSolverToListSolver (W := fun _ => toyWordSolver)
    (ComputableInPolyTime.const 5) hword
  have hrerand := isPPTOn_rerandomizeLWESolver
    (W := fun _ => wordSolverToListSolver 5 toyWordSolver)
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 5) (ComputableInPolyTime.const 4)
    hlist
  exact isPPTOn_bddFromLWE (samp := fun _ => toySample)
    (W := fun _ => rerandomizeLWESolver 1 5 4 (wordSolverToListSolver 5 toyWordSolver))
    (ComputableInPolyTime.const 5) (ComputableInPolyTime.const 3)
    (ComputableInPolyTime.id' (encIn := BDDInput.enc)) hsamp hrerand

end CslibFrontierTests.Crypto.BDDFromLWE
