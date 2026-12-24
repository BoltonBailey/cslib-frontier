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
import CslibFrontier.Crypto.Computational.Lattice.RegevReduction
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum.Prime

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
* Unconditional `n = 9` concrete-solver (`bruteForceLWE`) non-vacuity witness for
  `CslibFrontier.Crypto.Computational.Lattice.RegevReduction` on `(-2) • I₉` (`det = -512`,
  `q = 65537`), achieving `IsHybridQPTOn`, `SIVP` success `> 9 / 10`, `GapSVP` YES `≥ 3 / 4`, and
  `GapSVP` NO `> 9 / 10`.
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

/-! ### 6. Unconditional `n = 9` non-vacuity witness for `RegevReduction` -/

section RegevReductionWitness

open Cslib.Quantum MeasureTheory Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.ForMathlib.ProbabilityTheory (roundedGaussian_tail_le)
open scoped Real

private def allNatVecs : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, q => (List.range q).flatMap fun x => (allNatVecs k q).map (x :: ·)

private def dotNat : ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, s => dotNat k a s + a.getD k 0 * s.getD k 0

private def lweMatches (n q rad : ℕ) (samples : List (List ℕ × ℕ)) (s : List ℕ) : Bool :=
  samples.all fun p => decide ((p.2 + rad + q - dotNat n p.1 s % q) % q ≤ 2 * rad)

/-- Fixed-dimension, fixed-modulus exhaustive rounded search-LWE solver (strict PPT for every fixed
`n, q, rad : ℕ`, since `allNatVecs n q` is a constant list while `samples` is scanned linearly). -/
private def bruteForceLWE (n q rad : ℕ) (samples : List (List ℕ × ℕ)) : List ℤ :=
  (((allNatVecs n q).filter (lweMatches n q rad samples)).getD 0 []).map fun x : ℕ => (x : ℤ)

private theorem computableInPolyTime_dotNat (n : ℕ) {α : Type} {enc : α ↪ List Bool}
    {a s : α → List ℕ} (ha : ComputableInPolyTime a enc (encList encNat))
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime (fun x => dotNat n (a x) (s x)) enc encNat := by
  induction n with
  | zero => exact const 0
  | succ k ih =>
    exact binary_add' ih
      (binary_mul.comp ((listGetDWithInput ha (const k) 0).prod (listGetDWithInput hs (const k) 0)))

private theorem isPPTOn_bruteForceLWE (n q rad : ℕ) :
    IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin)
      (fun p => pure (bruteForceLWE n q rad p.2)) := by
  let eVec := encList encNat
  let eSamp := encProd eVec encNat
  have hs : ComputableInPolyTime Prod.fst (encProd eVec eSamp) eVec := fst _ _
  have ha := (fst eVec encNat).comp (snd eVec eSamp)
  have hb := (snd eVec encNat).comp (snd eVec eSamp)
  have hdot := computableInPolyTime_dotNat n ha hs
  have htest : ComputableInPolyTime
      (fun x : List ℕ × (List ℕ × ℕ) =>
        decide ((x.2.2 + rad + q - dotNat n x.2.1 x.1 % q) % q ≤ 2 * rad))
      (encProd eVec eSamp) encBool :=
    binary_le' (binary_mod' (binary_sub' (binary_add' (binary_add' hb (const rad)) (const q))
      (binary_mod' hdot (const q))) (const q)) (const (2 * rad))
  have hmatch : ComputableInPolyTime
      (fun p : List (List ℕ × ℕ) × List ℕ => lweMatches n q rad p.1 p.2)
      (encProd encLWESamples eVec) encBool :=
    allWith htest (snd _ _) (fst _ _)
  have hhd := listGetDWithInput (filterWithInput (const (allNatVecs n q)) hmatch) (const 0) []
  have hsolve : ComputableInPolyTime (bruteForceLWE n q rad) encLWESamples (encList encIntBin) :=
    mapWith (intBin_natCast.comp (snd encUnary encNat)) (const 0) hhd
  exact (hsolve.comp (snd encUnary encLWESamples)).isPPTOn

private theorem ofFn_val_mem_allNatVecs {q : ℕ} [NeZero q] :
    ∀ {n : ℕ} (s : Fin n → ZMod q), (List.ofFn fun j => (s j).val) ∈ allNatVecs n q
  | 0, _ => by simp [allNatVecs]
  | k + 1, s => by
    rw [List.ofFn_succ, allNatVecs, List.mem_flatMap]
    exact ⟨(s 0).val, List.mem_range.mpr (ZMod.val_lt _),
      List.mem_map.mpr ⟨_, ofFn_val_mem_allNatVecs (fun j => s j.succ), rfl⟩⟩

private theorem dotNat_cast_zmod {q : ℕ} (n : ℕ) (a s : List ℕ) :
    (dotNat n a s : ZMod q) = ∑ j : Fin n, (a.getD j.val 0 : ZMod q) * (s.getD j.val 0 : ZMod q) :=
  by
  induction n with
  | zero => simp [dotNat]
  | succ k ih => simp [dotNat, Fin.sum_univ_castSucc, ih]

private theorem bruteForceLWE_eq_of_good {n q rad m : ℕ} [NeZero q] (hrad : 4 * rad < q)
    (s : Fin n → ZMod q) (X : Fin m → (Fin n → ZMod q) × ZMod q)
    (he : ∀ i, ((X i).2 - (∑ j, (X i).1 j * s j) + (rad : ZMod q)).val ≤ 2 * rad)
    (hsep : ∀ s' : Fin n → ZMod q, s' ≠ s →
      ¬ ∀ i, ((∑ j, (X i).1 j * (s' j - s j)) + ((2 * rad : ℕ) : ZMod q)).val ≤ 4 * rad) :
    ∀ j : Fin n,
      ((bruteForceLWE n q rad (List.ofFn fun i => lweSampleToList (X i))).getD j.val 0 : ZMod q) =
        s j := by
  let samps := List.ofFn fun i => lweSampleToList (X i)
  have hres (i : Fin m) (t : List ℕ) :
      ((X i).2.val + rad + q - dotNat n (List.ofFn fun j => ((X i).1 j).val) t % q) % q =
        ((X i).2 - (∑ j : Fin n, (X i).1 j * (t.getD j.val 0 : ZMod q)) + (rad : ZMod q)).val := by
    have hmod := Nat.mod_lt (dotNat n (List.ofFn fun j => ((X i).1 j).val) t) (NeZero.pos q)
    rw [← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add,
      ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero, ZMod.natCast_mod, dotNat_cast_zmod]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt, ↓reduceDIte,
      Option.getD_some, ZMod.natCast_zmod_val]
    exact congrArg ZMod.val (by ring)
  have hm (t : List ℕ) : lweMatches n q rad samps t = true ↔
      ∀ i, ((X i).2 - (∑ j, (X i).1 j * (t.getD j.val 0 : ZMod q)) + (rad : ZMod q)).val ≤
        2 * rad := by simp [lweMatches, samps, lweSampleToList, hres]
  set L := (allNatVecs n q).filter (lweMatches n q rad samps)
  have hmem : (List.ofFn fun j => (s j).val) ∈ L := List.mem_filter.mpr
    ⟨ofFn_val_mem_allNatVecs s,
      (hm _).mpr fun i => by simpa [List.getD_eq_getElem?_getD] using he i⟩
  set t₀ := L.getD 0 []
  have hhd : t₀ ∈ L := by
    cases hL : L with
    | nil => exact (List.ne_nil_of_mem hmem hL).elim
    | cons _ _ => simp [t₀, hL]
  have hs₀ : (fun j : Fin n => (t₀.getD j.val 0 : ZMod q)) = s := by
    by_contra hne
    refine hsep _ hne fun i => ?_
    have hu := he i
    have hv := (hm t₀).mp (List.mem_filter.mp hhd).2 i
    set u := ((X i).2 - (∑ j, (X i).1 j * s j) + (rad : ZMod q)).val
    set v := ((X i).2 - (∑ j, (X i).1 j * (t₀.getD j.val 0 : ZMod q)) + (rad : ZMod q)).val
    have hc : (∑ j, (X i).1 j * ((t₀.getD j.val 0 : ZMod q) - s j)) + ((2 * rad : ℕ) : ZMod q) =
        ((u + 2 * rad - v : ℕ) : ZMod q) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hc, ZMod.val_natCast_of_lt (by omega)]
    omega
  intro j
  refine (show ((t₀.map fun x : ℕ => (x : ℤ)).getD j.val 0 : ZMod q) = (t₀.getD j.val 0 : ZMod q) by
    by_cases hj : j.val < t₀.length <;> simp [List.getD_eq_getElem?_getD, hj]).trans
    (congrFun hs₀ j)

private theorem bruteForceLWE_wrongSecret_le {n q m : ℕ} [Fact q.Prime]
    (s s' : Fin n → ZMod q) (hne : s' ≠ s) (χ : PMF (ZMod q)) (rad : ℕ) :
    (PMF.pi fun _ : Fin m => discreteLWESample q s χ).toOuterMeasure
        {X | ∀ i, ((∑ j, (X i).1 j * (s' j - s j)) + ((2 * rad : ℕ) : ZMod q)).val ≤ 4 * rad} ≤
      ENNReal.ofReal ((((4 * rad + 1 : ℕ) : ℝ) / (q : ℝ)) ^ m) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  let A : Finset (ZMod q) :=
    Finset.univ.filter fun z => (z + ((2 * rad : ℕ) : ZMod q)).val ≤ 4 * rad
  have hcard : A.card ≤ 4 * rad + 1 :=
    (Finset.card_le_card_of_injOn (fun z : ZMod q => (z + ((2 * rad : ℕ) : ZMod q)).val)
      (t := Finset.range (4 * rad + 1))
      (fun z hz => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hz).2))
      fun _ _ _ _ h => add_right_cancel (ZMod.val_injective q h)).trans_eq (Finset.card_range _)
  have hmap : (discreteLWESample q s χ).map (fun p => ∑ j, p.1 j * (s' j - s j)) =
      PMF.uniformOfFintype (ZMod q) := by
    simp only [discreteLWESample, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine (congrArg _ (funext fun a => PMF.map_const χ _)).trans ?_
    exact (PMF.bind_pure_comp _ _).trans
      (uniformOfFintype_map_linearComb (d := fun j => s' j - s j) (sub_ne_zero.mpr hj₀))
  let E : Set ((Fin n → ZMod q) × ZMod q) :=
    (fun p => ∑ j, p.1 j * (s' j - s j)) ⁻¹' (A : Set (ZMod q))
  have hone : (discreteLWESample q s χ).toOuterMeasure E ≤
      ENNReal.ofReal (((4 * rad + 1 : ℕ) : ℝ) / (q : ℝ)) := by
    rw [← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_apply_finset,
      ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (NeZero.pos q)), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, div_eq_mul_inv]
    simpa only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ZMod.card] using
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (zero_le : (0 : ℝ≥0∞) ≤ (q : ℝ≥0∞)⁻¹)
  have hset : {X : Fin m → (Fin n → ZMod q) × ZMod q |
      ∀ i, ((∑ j, (X i).1 j * (s' j - s j)) + ((2 * rad : ℕ) : ZMod q)).val ≤ 4 * rad} =
      {X | ∀ i, X i ∈ E} := Set.ext fun X => by simp [E, A]
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_pi_forall, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]
  exact pow_le_pow_left hone m

private theorem bruteForceLWE_avg_succProb_ge {n q rad m : ℕ} [Fact q.Prime] (hrad : 4 * rad < q)
    (β : ℝ) :
    1 - (2 * (m : ℝ) * Real.exp (-π * (rad : ℝ) ^ 2 / (β * (q : ℝ)) ^ 2) +
        (q : ℝ) ^ n * (((4 * rad + 1 : ℕ) : ℝ) / (q : ℝ)) ^ m) ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s =>
        (PMF.pi fun _ : Fin m => discreteLWESample q s (roundedGaussian q β)).bind fun X =>
          (ProbComp.eval (pure (bruteForceLWE n q rad (List.ofFn fun i => lweSampleToList (X i))))
            ).map fun raw => decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j))
        true).toReal := by
  set err : ℝ := 2 * (m : ℝ) * Real.exp (-π * (rad : ℝ) ^ 2 / (β * (q : ℝ)) ^ 2) +
    (q : ℝ) ^ n * (((4 * rad + 1 : ℕ) : ℝ) / (q : ℝ)) ^ m
  refine (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).mp ?_
  rw [PMF.bind_apply]
  refine (show ENNReal.ofReal (1 - err) = ∑' s : Fin n → ZMod q,
      PMF.uniformOfFintype (Fin n → ZMod q) s * ENNReal.ofReal (1 - err) by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]).trans_le
    (tsum_le_tsum fun s => mul_le_mul_of_nonneg_left ?_ zero_le)
  let μ₁ := discreteLWESample q s (roundedGaussian q β)
  let μ := PMF.pi fun _ : Fin m => μ₁
  let Good : Set (Fin m → (Fin n → ZMod q) × ZMod q) :=
    {X | ∀ j : Fin n, ((bruteForceLWE n q rad
      (List.ofFn fun i => lweSampleToList (X i))).getD j.val 0 : ZMod q) = s j}
  let badE : Set ((Fin n → ZMod q) × ZMod q) :=
    (fun p => p.2 - ∑ j, p.1 j * s j) ⁻¹' {e | 2 * rad < (e + (rad : ZMod q)).val}
  have hm : μ₁.map (fun p => p.2 - ∑ j, p.1 j * s j) = roundedGaussian q β := by
    simp only [μ₁, discreteLWESample, PMF.map_bind, PMF.map_comp, Function.comp_def,
      add_sub_cancel_left, PMF.bind_const]
    exact PMF.map_id _
  have hE1 : μ₁.toOuterMeasure badE ≤
      ENNReal.ofReal (2 * Real.exp (-π * (rad : ℝ) ^ 2 / (β * (q : ℝ)) ^ 2)) := by
    rw [← PMF.toOuterMeasure_map_apply, hm,
      ← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (roundedGaussian_tail_le q rad β)
  have hE : μ.toOuterMeasure {X | ∃ i, X i ∈ badE} ≤
      ENNReal.ofReal (2 * (m : ℝ) * Real.exp (-π * (rad : ℝ) ^ 2 / (β * (q : ℝ)) ^ 2)) :=
    (Cslib.Probability.PMF.toOuterMeasure_pi_exists_le _ _).trans
      ((Finset.sum_le_sum fun _ _ => hE1).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        exact congrArg ENNReal.ofReal (by ring)))
  have hS : μ.toOuterMeasure (⋃ s' ∈ Finset.univ.erase s,
      {X | ∀ i, ((∑ j, (X i).1 j * (s' j - s j)) + ((2 * rad : ℕ) : ZMod q)).val ≤ 4 * rad}) ≤
      ENNReal.ofReal ((q : ℝ) ^ n * (((4 * rad + 1 : ℕ) : ℝ) / (q : ℝ)) ^ m) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun s' hs' =>
      bruteForceLWE_wrongSecret_le s s' (Finset.ne_of_mem_erase hs') _ rad).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_erase_le.trans_eq (by simp)) (by positivity))
  have hbad : (μ.toOuterMeasure Goodᶜ).toReal ≤ err :=
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      (((measure_mono fun X hX => by
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists] at hnot
        exact hX (bruteForceLWE_eq_of_good hrad s X (fun i => not_lt.mp (hnot.1 i))
          fun s' hne => hnot.2 s' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩))).trans
        ((measure_union_le _ _).trans (add_le_add hE hS))).trans_eq
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm)
  have heq : ((μ.bind fun X => (ProbComp.eval (pure (bruteForceLWE n q rad
      (List.ofFn fun i => lweSampleToList (X i))))).map fun raw =>
      decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j)) true) = μ.toOuterMeasure Good := by
    simp only [ProbComp.eval_pure, PMF.pure_map, PMF.bind_apply, PMF.pure_apply,
      PMF.toOuterMeasure_apply, Set.indicator_apply, Set.mem_ofPred_eq, Good,
      eq_comm (a := true), decide_eq_true_eq]
    exact tsum_congr fun X => by split_ifs <;> simp
  exact heq ▸ (ENNReal.ofReal_le_ofReal (by
    linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ Good])).trans_eq
    (ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))

private theorem minimum_negTwo_smul_one :
    ZLattice.minimum (intLattice ((-2 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ))) = 2 := by
  set B : Matrix (Fin 9) (Fin 9) ℤ := (-2 : ℤ) • 1
  have hc_mem : intCol B 0 ∈ intLattice B := Submodule.subset_span ⟨0, rfl⟩
  have hc_norm : ‖intCol B 0‖ = 2 := by
    have hcol : ∀ i : Fin 9, B i 0 = if i = 0 then -2 else 0 := fun i => by
      simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hsq : ‖intCol B 0‖ ^ 2 = 2 ^ 2 := by
      simp [intCol, EuclideanSpace.norm_sq_eq, hcol]
    nlinarith [norm_nonneg (intCol B 0)]
  have hc_ne : intCol B 0 ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hc_norm
    norm_num at hc_norm
  have hL_ne : intLattice B ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨_, hc_mem, hc_ne⟩
  refine le_antisymm (hc_norm ▸ minimum_le_norm hc_mem hc_ne) ((le_minimum_iff hL_ne).mpr ?_)
  intro v hv hv0
  obtain ⟨k, rfl⟩ := (mem_intLattice_iff B v).mp hv
  obtain ⟨i, hi⟩ : ∃ i : Fin 9, k i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv0
    ext j
    simp [show k = 0 from funext hall]
  have hki : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
    exact_mod_cast (by nlinarith [Int.one_le_abs hi, sq_abs (k i)] : (1 : ℤ) ≤ k i ^ 2)
  have hsum : (1 : ℝ) ≤ ∑ j : Fin 9, (k j : ℝ) ^ 2 :=
    hki.trans (Finset.single_le_sum (f := fun j : Fin 9 => (k j : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hnsq : ‖toVecℤ (B *ᵥ k)‖ ^ 2 = 4 * ∑ j : Fin 9, (k j : ℝ) ^ 2 := by
    rw [← norm_sq_toVecℤ (B *ᵥ k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [B, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
      Int.cast_neg, Int.cast_ofNat]
    ring
  nlinarith [norm_nonneg (toVecℤ (B *ᵥ k))]

private theorem witness9_err_bounds :
    let δ_lwe : ℝ := 2 * (1 / 2 : ℝ) ^ 80
    let δ_eff : ℝ := δ_lwe + ((9 : ℕ) : ℝ) * ((65537 : ℕ) : ℝ) / (2 : ℝ) ^ 110
    (∀ β ∈ Set.Icc ((1 / 8192 : ℝ) / √2) (1 / 8192),
      2 * ((28 : ℕ) : ℝ) * Real.exp (-π * ((45 : ℕ) : ℝ) ^ 2 / (β * ((65537 : ℕ) : ℝ)) ^ 2) +
        ((65537 : ℕ) : ℝ) ^ 9 * (((4 * 45 + 1 : ℕ) : ℝ) / ((65537 : ℕ) : ℝ)) ^ 28 ≤ δ_lwe) ∧
    regevLLLDGSError 9 28 90 30 (2 ^ 32) ((1 / 2 : ℝ) ^ 90) δ_eff ≤ 1 / 65536 := by
  intro δ_lwe δ_eff
  constructor
  · intro β hβ
    have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ.1
    have hbq : β * 65537 ≤ 65 / 8 := by linarith [hβ.2]
    have hbq_sq : (β * 65537) ^ 2 ≤ (65 / 8 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbq 2
    have hexp : Real.exp (-π * ((45 : ℕ) : ℝ) ^ 2 / (β * ((65537 : ℕ) : ℝ)) ^ 2) ≤
        (1 / 2 : ℝ) ^ 92 :=
      Real.exp_le_half_pow 92 ((div_le_iff₀ (by positivity)).mpr (by
        push_cast
        nlinarith [Real.pi_gt_three]))
    have hwrong : ((65537 : ℕ) : ℝ) ^ 9 * (((4 * 45 + 1 : ℕ) : ℝ) / ((65537 : ℕ) : ℝ)) ^ 28 ≤
        (1 / 2 : ℝ) ^ 80 := by
      have h2 : (65537 : ℝ) ^ 9 * (181 / 65537 : ℝ) ^ 28 =
          (181 : ℝ) ^ 28 / (65537 : ℝ) ^ 19 := by
        rw [div_pow]
        ring
      push_cast
      rw [h2, one_div_pow,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc (181 : ℝ) ^ 28 * (2 : ℝ) ^ 80
          ≤ ((2 : ℝ) ^ 8) ^ 28 * (2 : ℝ) ^ 80 := by
            gcongr
            norm_num
        _ = ((2 : ℝ) ^ 16) ^ 19 := by norm_num
        _ ≤ (65537 : ℝ) ^ 19 := by
            gcongr
            norm_num
    have htail : 2 * ((28 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 92 ≤ (1 / 2 : ℝ) ^ 80 := by norm_num
    dsimp only [δ_lwe]
    linarith [mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 2 * ((28 : ℕ) : ℝ))]
  · have hclog : Nat.clog 2 31 = 5 := by decide
    have hinner : √2 * √(((2 * 9 - 1 : ℕ) : ℝ) *
        (δ_eff + ((28 : ℕ) : ℝ) * (3 * (1 / 2 : ℝ) ^ 90 + (1 / 2 : ℝ) ^ 90))) ≤
        (1 / 2 : ℝ) ^ 36 := by
      rw [← Real.sqrt_mul zero_le_two, Real.sqrt_le_left (by positivity)]
      dsimp only [δ_eff, δ_lwe]
      norm_num
    have he36 : Real.exp (-4 * ((9 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ 36 :=
      Real.exp_le_half_pow 36 (by norm_num)
    unfold regevLLLDGSError
    dsimp only
    rw [show 30 + 1 = 31 from rfl, hclog]
    norm_num at hinner he36 ⊢
    linarith

private def witness9Params : RegevDGSParams :=
  ⟨fun _ => 65537, fun _ => 28, fun _ => 1 / 8192 ^ 2, fun _ => 90, fun _ => 30, fun _ => 2 ^ 32⟩

private theorem witness9Params_polyTime : witness9Params.PolyTime :=
  ⟨const 65537, const 28, const (1 / 8192 ^ 2), const 90, const 30, const (2 ^ 32)⟩

private theorem witness9_lwe_ok :
    √(((1 / 8192 ^ 2 : ℚ) : ℝ)) = 1 / 8192 ∧
    √((9 : ℕ) : ℝ) = 3 ∧
    2 * √((9 : ℕ) : ℝ) ≤ √(witness9Params.alphaSq 0 : ℝ) * (witness9Params.q 0 : ℝ) ∧
    (witness9Params.alphaSq 0 : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ 90) / π ∧
    ∀ β ∈ Set.Icc (√(witness9Params.alphaSq 0 : ℝ) / √2) √(witness9Params.alphaSq 0 : ℝ),
      1 - 2 * (1 / 2 : ℝ) ^ 80 ≤
        (((PMF.uniformOfFintype (Fin 9 → ZMod 65537)).bind fun s' =>
          (PMF.pi fun _ : Fin 28 =>
            discreteLWESample 65537 s' (roundedGaussian 65537 β)).bind fun X =>
            (ProbComp.eval (pure (bruteForceLWE 9 65537 45
              (List.ofFn fun i => lweSampleToList (X i))))).map fun raw =>
              decide (∀ j : Fin 9, (raw.getD j.val 0 : ZMod 65537) = s' j)) true).toReal := by
  have : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  have hα : √(((1 / 8192 ^ 2 : ℚ) : ℝ)) = 1 / 8192 := by
    rw [show (((1 / 8192 ^ 2 : ℚ) : ℝ)) = (1 / 8192 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h9 : √((9 : ℕ) : ℝ) = 3 := by
    rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog : (1 : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ 90) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
  refine ⟨hα, h9, ?_, ?_, fun β hβ => ?_⟩
  · change 2 * √((9 : ℕ) : ℝ) ≤ √(((1 / 8192 ^ 2 : ℚ) : ℝ)) * ((65537 : ℕ) : ℝ)
    rw [h9, hα]
    norm_num
  · change (((1 / 8192 ^ 2 : ℚ) : ℝ)) < _
    exact (lt_div_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_lt_four])
  · have hβ' : β ∈ Set.Icc ((1 / 8192 : ℝ) / √2) (1 / 8192) := by
      simpa only [witness9Params, hα] using hβ
    linarith [witness9_err_bounds.1 β hβ',
      bruteForceLWE_avg_succProb_ge (n := 9) (q := 65537) (rad := 45) (m := 28) (by norm_num) β]

private noncomputable def witness9Solver : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ) :=
  fun _ => rerandomizeLWESolver 9 65537 110 (fun xs => pure (bruteForceLWE 9 65537 45 xs))

private theorem isPPTOn_witness9Solver :
    IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin)
      (fun p => witness9Solver p.1 p.2) :=
  isPPTOn_rerandomizeLWESolver (W := fun _ xs => pure (bruteForceLWE 9 65537 45 xs))
    (const 9) witness9Params_polyTime.q (const 110) (isPPTOn_bruteForceLWE 9 65537 45)

/-- Unconditional `n = 9` `SIVP` non-vacuity witness on `B = (-2) • I₉` (`det B = -512`) at prime
`q = 65537`, `α = 1 / 8192`, `m = 28`, with concrete strict-PPT `bruteForceLWE 9 65537 45` wrapped
in `rerandomizeLWESolver`: certifies `IsHybridQPTOn` and `SIVP` success `> 9 / 10`. -/
private example :
    let B : Matrix (Fin 9) (Fin 9) ℤ := (-2 : ℤ) • 1
    let hB : B.det ≠ 0 := by
      rw [show B = (-2 : ℤ) • 1 from rfl, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
      norm_num
    let scaleSq : ℕ := ⌈4 * ((9 : ℕ) : ℚ) / (1 / 8192 ^ 2 : ℚ)⌉₊
    IsHybridQPTOn GIVPInput.enc IntTable.enc
        (regevSIVPFromLWE witness9Params witness9Params_polyTime isPPTOn_witness9Solver
          (2 ^ 90) 2) ∧
    (9 / 10 : ℝ) < ((regevSIVPFromLWE witness9Params witness9Params_polyTime isPPTOn_witness9Solver
        (2 ^ 90) 2 ⟨0, RowTable.ofMatrix B⟩).toOuterMeasure
      {T | ∃ U : Matrix (Fin 9) (Fin 9) ℤ, T = RowTable.ofMatrix U ∧
        SIVP.IsSolution
          (√2 * √((9 : ℕ) : ℝ) * √(scaleSq : ℝ) *
            √(Real.log (2 * ((9 : ℕ) : ℝ) * (1 + 1 / (1 / 2 : ℝ) ^ 90)) / π))
          (intLattice B) (intColCast B U hB)}).toReal := by
  intro B hB scaleSq
  have : NeZero (witness9Params.q 0) := ⟨by decide⟩
  obtain ⟨-, -, hαq, hα_lt, hW_succ⟩ := witness9_lwe_ok
  refine ⟨isHybridQPTOn_regevSIVPFromLWE witness9Params witness9Params_polyTime
      isPPTOn_witness9Solver (invEps := fun _ => 2 ^ 90) (blockCount := fun _ => 2)
      (const (2 ^ 90)) (const 2), ?_⟩
  have hs := regevSIVPFromLWE_isSolution_prob_ge_avgLWE witness9Params witness9Params_polyTime
    (const 9) (const 110) (W := fun _ xs => pure (bruteForceLWE 9 65537 45 xs))
    (isPPTOn_bruteForceLWE 9 65537 45) (2 ^ 90) 2 0 B hB hαq
    (ε := (1 / 2 : ℝ) ^ 90) (by norm_num) hα_lt hW_succ
  have hsc_sq : √(scaleSq : ℝ) = 49152 := by
    have hsc_eq : scaleSq = 49152 ^ 2 := by
      dsimp only [scaleSq]
      norm_num
    rw [hsc_eq, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_sq (by norm_num)]
  have hdgs := witness9_err_bounds.2
  refine lt_of_lt_of_le ?_ hs
  change (9 / 10 : ℝ) < 1 - (((9 : ℕ) : ℝ) * ((1 + (1 / 2 : ℝ) ^ 90) / √(scaleSq : ℝ)) ^ 2 +
    ((2 * 9 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 9 + ((2 * 9 : ℕ) : ℝ) *
      regevLLLDGSError 9 28 90 30 (2 ^ 32) ((1 / 2 : ℝ) ^ 90)
        (2 * (1 / 2 : ℝ) ^ 80 + ((9 : ℕ) : ℝ) * ((65537 : ℕ) : ℝ) / (2 : ℝ) ^ 110))
  rw [hsc_sq]
  norm_num at hdgs ⊢
  linarith

/-- Unconditional `n = 9` `GapSVP` non-vacuity witness on `B = (-2) • I₉` (`det B = -512`, `λ₁ = 2`)
at prime `q = 65537`, `α = 1 / 8192`, `m = 28`, `γ = 4000000`: certifies `IsHybridQPTOn`, YES
soundness `≥ 3 / 4`, and NO completeness `> 9 / 10`. -/
private example :
    let B : Matrix (Fin 9) (Fin 9) ℤ := (-2 : ℤ) • 1
    IsHybridQPTOn GapSVPInput.enc encBool
        (regevGapSVPFromLWE witness9Params witness9Params_polyTime isPPTOn_witness9Solver 4) ∧
    (3 / 4 : ℝ) ≤ (regevGapSVPFromLWE witness9Params witness9Params_polyTime isPPTOn_witness9Solver
        4 ⟨0, RowTable.ofMatrix B, 4⟩ true).toReal ∧
    (9 / 10 : ℝ) < (regevGapSVPFromLWE witness9Params witness9Params_polyTime isPPTOn_witness9Solver
        4 ⟨0, RowTable.ofMatrix B, 1 / 4000000 ^ 2⟩ false).toReal := by
  intro B
  have : NeZero (witness9Params.q 0) := ⟨by decide⟩
  have hB : B.det ≠ 0 := by
    rw [show B = (-2 : ℤ) • 1 from rfl, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  obtain ⟨hα_sqrt, hsq9, hαq, hα_lt, hW_succ⟩ := witness9_lwe_ok
  refine ⟨isHybridQPTOn_regevGapSVPFromLWE witness9Params witness9Params_polyTime
      isPPTOn_witness9Solver (k := fun _ => 4) (const 4), ?_, ?_⟩
  · have hyes : GapSVP.IsYes (intLattice B) √((4 : ℚ) : ℝ) := by
      unfold GapSVP.IsYes
      rw [minimum_negTwo_smul_one, show ((4 : ℚ) : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hy := regevGapSVPFromLWE_yes_prob_ge witness9Params witness9Params_polyTime
      isPPTOn_witness9Solver 4 0 (by decide) B hB (by norm_num : (0 : ℚ) < 4) hyes
    linarith [show (3 / 4 : ℝ) ≤ 1 - (2 / 3 : ℝ) ^ (4 : ℕ) by norm_num]
  · have hd_no : √(((1 / 4000000 ^ 2 : ℚ) : ℝ)) = 1 / 4000000 := by
      rw [show (((1 / 4000000 ^ 2 : ℚ) : ℝ)) = (1 / 4000000 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hno : GapSVP.IsNo 4000000 (intLattice B) √(((1 / 4000000 ^ 2 : ℚ) : ℝ)) := by
      unfold GapSVP.IsNo
      rw [minimum_negTwo_smul_one, hd_no]
      norm_num
    have hsq90 : √((90 : ℕ) : ℝ) ≤ 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hγ_sm : 16 * √((9 : ℕ) : ℝ) * √((90 : ℕ) : ℝ) ≤
        √(witness9Params.alphaSq 0 : ℝ) * 4000000 := by
      change 16 * √((9 : ℕ) : ℝ) * √((90 : ℕ) : ℝ) ≤ √(((1 / 8192 ^ 2 : ℚ) : ℝ)) * 4000000
      rw [hsq9, hα_sqrt]
      exact (mul_le_mul_of_nonneg_left hsq90 (by norm_num)).trans (by norm_num)
    have hn_prob := regevGapSVPFromLWE_no_prob_ge_avgLWE witness9Params witness9Params_polyTime
      (const 9) (const 110) (W := fun _ xs => pure (bruteForceLWE 9 65537 45 xs))
      (isPPTOn_bruteForceLWE 9 65537 45) 4 0 (smoothBits := 90) (by decide)
      (by decide) B hB (by norm_num : (0 : ℚ) < 1 / 4000000 ^ 2) hαq hα_lt (γ := 4000000)
      hγ_sm hno hW_succ
    have hdgs := witness9_err_bounds.2
    refine lt_of_lt_of_le ?_ hn_prob
    dsimp only [witness9Params]
    norm_num at hdgs ⊢
    linarith

end RegevReductionWitness

end CslibFrontierTests.Crypto.BDDFromLWE
