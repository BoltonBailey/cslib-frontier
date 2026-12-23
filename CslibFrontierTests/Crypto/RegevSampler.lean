/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D
import CslibFrontier.Crypto.Computational.Lattice.RegevSampler
import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import CslibFrontier.Probability.PMF.Pointwise
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Non-vacuous `module` client tests for `CslibFrontier.Crypto.Computational.Lattice.RegevSampler`:

* exact `roundShiftedGrid` evaluation on negative/fractional shifts, half-integer tie-breaking
  (`1 / 2` and `-1 / 2`), and the `q = 0` boundary;
* concrete 1-D periodic tail bound, floor discretization, and irrational-width
  `sampleRoundedGaussian` (`q = 5`, `alphaSq = 1 / 2`, `α' = 1 / √2`, `κ = 3`, error `≤ 1 / 8`);
* unconditional end-to-end `sampleRegevRounded` on `L₁ = intLattice !![2]` (`r = 40`, `q = 5`,
  `α = 1 / 2`, `κ = 4`) with `dgs` instantiated directly via `sampleZ` (zero assumed `dgs`, zero
  assumed `smoothingParameter`), proving concrete `CloseTo` bounds strictly `< 1` against both
  `ZLattice.regevSampleRounded` (`≤ 5 / 16`) and `ProbabilityTheory.discreteLWESample` (`≤ 1 / 2`);
* skewed 2-D lattice instantiation (`B₂ = !![1, 2; 0, 1]`, negative/fractional target);
* concrete unconditional `IsPPTOn` certificates (including the `q = 0` boundary).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Cslib.ForMathlib.ProbabilityTheory (gaussianReal_iUnion_unitIco_le)
open Cslib.ForMathlib.ZLattice (closeTo_discreteGaussianInt_floor_gaussianReal
  gaussianMass_dual_intLatticeReal_sub_one_le_half)
open MeasureTheory Module ProbabilityTheory ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal RealInnerProductSpace _root_.Matrix

namespace CslibFrontierTests.Crypto.RegevSampler

/-! ### 1. Exact `roundShiftedGrid` evaluation (tie-breaking, negative/fractional, `q = 0`) -/

example : roundShiftedGrid 5 2 (1 / 2) 0 = 1 := by
  rw [roundShiftedGrid, round_eq]
  norm_num

example : roundShiftedGrid 5 2 (-1 / 2) 0 = 0 := by
  rw [roundShiftedGrid, round_eq]
  norm_num

example : roundShiftedGrid 5 2 (-3 / 2) 0 = 4 := by
  rw [roundShiftedGrid, round_eq]
  norm_num

example : roundShiftedGrid 5 2 (-7 / 4) 3 = 4 := by
  rw [roundShiftedGrid, round_eq]
  norm_num

example : roundShiftedGrid 0 2 (1 / 2) 3 = 1 := by
  rw [roundShiftedGrid, round_eq]
  norm_num

/-! ### 2. 1-D discretization and irrational-width `sampleRoundedGaussian` -/

example :
    gaussianReal 0 (((8 : ℝ) ^ 2 / (2 * Real.pi)).toNNReal)
        (⋃ j : ℤ, Set.Ico ((1 / 3 : ℝ) + (j : ℝ) * 4) ((1 / 3 : ℝ) + (j : ℝ) * 4 + 1)) ≤
      ENNReal.ofReal (5 / 8) :=
  (gaussianReal_iUnion_unitIco_le (s := 8) (b := 1 / 3) (Δ := 4)
    (by norm_num) (by norm_num)).trans_eq (by congr 1; norm_num)

example :
    CloseTo (discreteGaussianInt 8 (by norm_num) 0)
      (((gaussianReal 0 (((8 : ℝ) ^ 2 / (2 * Real.pi)).toNNReal)).map Int.floor).toPMF)
      (ENNReal.ofReal (1 / 8)) :=
  closeTo_discreteGaussianInt_floor_gaussianReal 8 (by norm_num)

example :
    let inp := RoundedGaussianInput.ofPrecision 3 5 (1 / 2) 0
    CloseTo
      (ProbComp.eval (sampleRoundedGaussian inp.q inp.alphaSq
        inp.gridBits inp.tail inp.prec inp.maxTrials))
      ((roundedGaussian 5 (Real.sqrt ((1 / 2 : ℚ) : ℝ))).map ZMod.val)
      (ENNReal.ofReal (1 / 8)) :=
  (closeTo_eval_sampleRoundedGaussian_ofPrecision 3 5 (1 / 2) (by norm_num)).mono
    (ENNReal.ofReal_le_ofReal (by norm_num))

example :
    CloseTo
      (ProbComp.eval (sampleShiftedRoundedGaussian
        (RoundedGaussianInput.ofPrecision 3 5 (1 / 2) (-7 / 3))))
      ((((gaussianReal 0 ((((1 / 2 : ℚ) : ℝ) / (2 * Real.pi)).toNNReal)).map
        fun e : ℝ => roundMod 5 ((((-7 / 3 : ℚ) : ℝ)) / (5 : ℝ) + e)).toPMF).map ZMod.val)
      (ENNReal.ofReal (1 / 8)) :=
  (closeTo_eval_sampleShiftedRoundedGaussian_ofPrecision 3 5 (1 / 2) (-7 / 3) (by norm_num)).mono
    (ENNReal.ofReal_le_ofReal (by norm_num))

/-! ### 3. Unconditional end-to-end `sampleRegevRounded` on `L₁ = intLattice !![2]` -/

private def B₁ : Matrix (Fin 1) (Fin 1) ℤ := !![2]
private def T₁ : IntTable := ⟨1, 1, [[2]]⟩
private abbrev L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin 1)) := intLattice B₁

private theorem B₁_det_ne_zero : B₁.det ≠ 0 := by decide

private instance : IsZLattice ℝ L₁ := isZLattice_intLattice B₁_det_ne_zero

private noncomputable def L₁Equiv : (Fin 1 → ℤ) ≃ₗ[ℤ] L₁ :=
  LinearEquiv.ofBijective
    ({ toFun := fun c => ⟨WithLp.toLp 2 fun i => ((B₁ *ᵥ c) i : ℝ),
        (mem_intLattice_iff B₁ _).mpr ⟨c, rfl⟩⟩
       map_add' := fun c₁ c₂ => Subtype.ext <| by
        ext i
        change (((B₁ *ᵥ (c₁ + c₂)) i : ℤ) : ℝ) = ((B₁ *ᵥ c₁) i : ℝ) + ((B₁ *ᵥ c₂) i : ℝ)
        rw [Matrix.mulVec_add, Pi.add_apply, Int.cast_add]
       map_smul' := fun r c => Subtype.ext <| by
        ext i
        change (((B₁ *ᵥ (r • c)) i : ℤ) : ℝ) =
          (r • (WithLp.toLp 2 fun i => ((B₁ *ᵥ c) i : ℝ))) i
        rw [Matrix.mulVec_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, zsmul_eq_mul,
          Int.cast_mul] } : (Fin 1 → ℤ) →ₗ[ℤ] L₁)
    ⟨fun c₁ c₂ h => funext fun i => by
        fin_cases i
        have h0 : ((B₁ *ᵥ c₁) 0 : ℝ) = ((B₁ *ᵥ c₂) 0 : ℝ) :=
          congrArg (fun v : L₁ => (v : EuclideanSpace ℝ (Fin 1)) 0) h
        simp only [B₁, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_fin_one, Int.cast_mul, Int.cast_ofNat] at h0
        exact Int.cast_injective (by linarith only [h0] : (c₁ 0 : ℝ) = (c₂ 0 : ℝ)),
      fun v => by
        obtain ⟨c, hc⟩ := (mem_intLattice_iff B₁ v.val).mp v.property
        exact ⟨c, Subtype.ext hc.symm⟩⟩

private theorem L₁Equiv_coe (c : Fin 1 → ℤ) :
    (L₁Equiv c : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 fun _ => (2 * c 0 : ℝ) := by
  ext i
  fin_cases i
  change ((B₁ *ᵥ c) 0 : ℝ) = 2 * (c 0 : ℝ)
  simp [B₁, Matrix.mulVec, dotProduct]

private noncomputable def b₁ : Module.Basis (Fin 1) ℤ L₁ :=
  Module.Basis.ofEquivFun L₁Equiv.symm

private theorem hb₁ (j : Fin 1) :
    (b₁ j : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 fun i => (B₁ i j : ℝ) := by
  have h1 : b₁ j = L₁Equiv (Pi.single j 1) := by
    apply L₁Equiv.symm.injective
    simp [b₁]
  ext i
  rw [h1, L₁Equiv_coe]
  fin_cases j
  fin_cases i
  simp [B₁]

private theorem norm_sq_L₁Equiv (z : ℤ) :
    ‖(L₁Equiv (fun _ => z) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = (2 * (z : ℝ)) ^ 2 := by
  rw [L₁Equiv_coe, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, mul_pow, sq_abs]

private theorem discreteGaussian_L₁_coords_eq :
    (discreteGaussian L₁ 40 (by norm_num) 0).map (fun v => List.ofFn fun j => b₁.repr v j) =
      (discreteGaussianInt 20 (by norm_num) 0).map fun z => [z] := by
  let eℤ : ℤ ≃ L₁ :=
    { toFun := fun z => L₁Equiv (fun _ => z)
      invFun := fun v => L₁Equiv.symm v 0
      left_inv := fun z => congrFun (L₁Equiv.symm_apply_apply fun _ : Fin 1 => z) 0
      right_inv := fun v => by
        dsimp only
        have hfun : (fun _ : Fin 1 => L₁Equiv.symm v 0) = L₁Equiv.symm v :=
          funext fun i => by fin_cases i; rfl
        rw [hfun, L₁Equiv.apply_symm_apply] }
  have hwt (z : ℤ) :
      gaussianWeight 40 ((eℤ z : EuclideanSpace ℝ (Fin 1)) - 0) =
        gaussianWeight 20 ((intLatticeRealEquiv z : ℝ) - 0) := by
    change gaussianWeight 40 ((L₁Equiv (fun _ => z) : EuclideanSpace ℝ (Fin 1)) - 0) = _
    simp only [sub_zero, gaussianWeight, norm_sq_L₁Equiv, coe_intLatticeRealEquiv,
      Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  have hmass : ZLattice.gaussianMass L₁ 40 0 = ZLattice.gaussianMass intLatticeReal 20 0 := by
    rw [ZLattice.gaussianMass, ZLattice.gaussianMass, ← eℤ.tsum_eq,
      ← intLatticeRealEquiv.toEquiv.tsum_eq]
    exact tsum_congr hwt
  have hmap : (discreteGaussian L₁ 40 (by norm_num) 0).map eℤ.symm =
      discreteGaussianInt 20 (by norm_num) 0 := by
    ext z
    rw [Cslib.Probability.PMF.map_apply_eq_of_unique _ (eℤ.symm_apply_apply z)
        (fun _ _ h => eℤ.symm.injective (h.trans (eℤ.symm_apply_apply z).symm)),
      ZLattice.discreteGaussian_apply, discreteGaussianInt_apply, hmass, sub_zero, sub_zero,
      show gaussianWeight 40 (eℤ z : EuclideanSpace ℝ (Fin 1)) =
          gaussianWeight 20 (z : ℝ) by simpa [coe_intLatticeRealEquiv] using hwt z]
  rw [← hmap, PMF.map_comp]
  congr 1

private def dgs₁Input : SampleZInput :=
  { sSq := 400, center := 0, tail := 2, prec := 10, maxTrials := 480 }

private noncomputable def dgs₁ : ProbComp (List ℤ) :=
  (fun z => [z]) <$> sampleZ dgs₁Input

private theorem closeTo_eval_dgs₁ :
    CloseTo (ProbComp.eval dgs₁)
      ((discreteGaussian L₁ 40 (by norm_num) 0).map fun v => List.ofFn fun j => b₁.repr v j)
      (ENNReal.ofReal (1 / 4)) := by
  have hsqrt : Real.sqrt ((dgs₁Input.sSq : ℚ) : ℝ) = 20 := by
    simp only [dgs₁Input, Rat.cast_ofNat]
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsz := closeTo_eval_sampleZ_discreteGaussian dgs₁Input (by decide : (0 : ℚ) < 400)
    (by rw [hsqrt]; norm_num) (by decide : 1 ≤ 2) (ε := 1 / 2) (by norm_num) (by norm_num)
    (by rw [hsqrt]; exact gaussianMass_dual_intLatticeReal_sub_one_le_half (by norm_num))
    (by decide : 8 * (2 * 2 + 6) ≤ 2 ^ 10)
  have hdg : discreteGaussianInt (Real.sqrt ((dgs₁Input.sSq : ℚ) : ℝ))
      (by rw [hsqrt]; norm_num) (dgs₁Input.center : ℝ) =
      discreteGaussianInt 20 (by norm_num) 0 := by
    have hc : (dgs₁Input.center : ℝ) = 0 := by simp [dgs₁Input]
    congr 1
  rw [hdg] at hsz
  have herr : (1 - 1 / (16 * (2 * (2 : ℝ) + 6))) ^ 480 + (8 * (2 : ℝ) + 24) / (2 : ℝ) ^ 10 +
      (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) * (2 * Real.exp (-Real.pi * (2 : ℝ) ^ 2)) ≤ 1 / 4 := by
    have ht1 : (1 - 1 / (16 * (2 * (2 : ℝ) + 6))) ^ 480 ≤ 1 / 8 :=
      ((Real.one_sub_pow_le_exp (p := 1 / (16 * (2 * (2 : ℝ) + 6))) (R := 480) (by norm_num)
        (c := (3 : ℝ)) (by norm_num)).trans (Real.exp_le_half_pow 3 le_rfl)).trans_eq
        (by norm_num)
    have ht2 : (8 * (2 : ℝ) + 24) / (2 : ℝ) ^ 10 ≤ 1 / 16 := by norm_num
    have ht3 : (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) * (2 * Real.exp (-Real.pi * (2 : ℝ) ^ 2)) ≤
        1 / 16 := by
      have hexp : Real.exp (-Real.pi * (2 : ℝ) ^ 2) ≤ (1 / 2 : ℝ) ^ 12 :=
        Real.exp_le_half_pow 12 (by push_cast; linarith only [Real.pi_gt_three])
      linarith only [hexp]
    exact (add_le_add (add_le_add ht1 ht2) ht3).trans (by norm_num)
  rw [dgs₁, ProbComp.eval_map, discreteGaussian_L₁_coords_eq]
  exact (hsz.map fun z => [z]).mono (ENNReal.ofReal_le_ofReal (by
    dsimp only [dgs₁Input]
    simpa only [Nat.cast_ofNat] using herr))

/-- Unconditional concrete `sampleRegevRounded` bound on `L₁ = 2ℤ` with negative fractional target
`[-7 / 10]` and total `CloseTo` error `≤ 5 / 16 < 1`. -/
example :
    CloseTo
      (ProbComp.eval (sampleRegevRounded dgs₁
        (RegevSamplerInput.ofPrecision T₁ 5 (1 / 8) 4 [-7 / 10])))
      ((regevSampleRounded L₁ b₁ 5 40 (Real.sqrt ((1 / 8 : ℚ) : ℝ)) (by norm_num)
          (WithLp.toLp 2 fun i : Fin 1 => ((([-7 / 10] : List ℚ).getD i.val 0 : ℚ) : ℝ))).map
        fun p => (List.ofFn fun j => (p.1 j).val, p.2.val))
      (ENNReal.ofReal (5 / 16)) := by
  have h := closeTo_eval_sampleRegevRounded_ofPrecision L₁ b₁ B₁ hb₁ dgs₁ T₁ 5 (1 / 8) 4 [-7 / 10]
    rfl rfl (fun i j => by fin_cases i; fin_cases j; rfl) 40 (by norm_num) (1 / 4) (by norm_num)
    closeTo_eval_dgs₁ (by norm_num)
  exact h.mono (ENNReal.ofReal_le_ofReal (by norm_num))

private theorem matR_B₁_inv_transpose : (matR B₁)⁻¹ᵀ = !![(1 / 2 : ℝ)] := by
  have hmul : matR B₁ * !![(1 / 2 : ℝ)] = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [B₁, matR, Matrix.mul_apply]
  rw [Matrix.inv_eq_right_inv hmul]
  ext i j
  fin_cases i
  fin_cases j
  simp

private theorem smoothingParameter_L₁_le_four :
    smoothingParameter L₁ (1 / 16) ≤ 4 := by
  have hgap : ∀ w : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 1))) L₁,
      w ≠ 0 → (1 / 2 : ℝ) ≤ ‖(w : EuclideanSpace ℝ (Fin 1))‖ := by
    intro w hw
    obtain ⟨c, hc⟩ := (mem_dual_intLattice_iff B₁_det_ne_zero w.val).mp w.property
    rw [matR_B₁_inv_transpose] at hc
    have hw0 : (w : EuclideanSpace ℝ (Fin 1)) 0 = (c 0 : ℝ) / 2 := by
      have := congrFun hc 0
      simpa [Matrix.mulVec, dotProduct, div_eq_inv_mul] using this
    have hc0 : c 0 ≠ 0 := by
      intro h0
      apply hw
      apply Subtype.ext
      ext i
      fin_cases i
      simp [hw0, h0]
    have habs : (1 : ℝ) ≤ |(c 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
    have hnorm : ‖(w : EuclideanSpace ℝ (Fin 1))‖ = |(w : EuclideanSpace ℝ (Fin 1)) 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hnorm, hw0, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [habs]
  refine smoothingParameter_le_of_dual_mass_le L₁ (by norm_num)
    (gaussianMass_dual_sub_one_le_of_gap L₁ 4 (by norm_num) (1 / 2) (by norm_num) hgap
      (1 / 16) (by norm_num) ?_)
  rw [finrank_euclideanSpace_fin, pow_one]
  have hexp : Real.exp (-3 * Real.pi * (4 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4) ≤ (1 / 2 : ℝ) ^ 9 :=
    Real.exp_le_half_pow 9 (by push_cast; linarith only [Real.pi_gt_three])
  linarith only [hexp]

private noncomputable def x₀₁ :
    LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 1))) L₁ :=
  ⟨WithLp.toLp 2 fun _ => (1 / 2 : ℝ),
    (mem_dual_intLattice_iff B₁_det_ne_zero _).mpr ⟨fun _ => 1, by
      rw [matR_B₁_inv_transpose]
      ext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct]⟩⟩

/-- Unconditional end-to-end `discreteLWESample` witness (zero assumed `dgs`, zero assumed
`smoothingParameter`, irrational noise `α' = (1 / 2) / √2`, nonzero dual secret `x₀₁`, nonzero
perturbation `e = ![1 / 200]`) with total `CloseTo` error `≤ 1 / 2 < 1`. -/
example :
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => (1 / 200 : ℝ)
    CloseTo
      (ProbComp.eval (sampleRegevRounded dgs₁
        (RegevSamplerInput.ofPrecision T₁ 5 ((1 / 2 : ℚ) ^ 2 / 2) 4 [101 / 200])))
      ((discreteLWESample 5 (dualSecret L₁ b₁ 5 x₀₁)
          (roundedGaussian 5 (Real.sqrt ((40 * ‖e‖ / 5) ^ 2 + ((1 / 2 : ℚ) : ℝ) ^ 2 / 2)))).map
        fun p => (List.ofFn fun j => (p.1 j).val, p.2.val))
      (ENNReal.ofReal (1 / 2)) := by
  intro e
  have htarget : WithLp.toLp 2 (fun i : Fin 1 => ((([101 / 200] : List ℚ).getD i.val 0 : ℚ) : ℝ)) =
      (x₀₁ : EuclideanSpace ℝ (Fin 1)) + e := by
    ext i
    fin_cases i
    simp [x₀₁, e]
    norm_num
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hη : Real.sqrt 2 * (5 : ℝ) * smoothingParameter L₁ (1 / 16) ≤ 40 := by
    have hnn : 0 ≤ smoothingParameter L₁ (1 / 16) :=
      (smoothingParameter_pos L₁ (by norm_num)).le
    nlinarith only [hsqrt2, smoothingParameter_L₁_le_four, hnn]
  have he : ‖e‖ = 1 / 200 := by
    rw [EuclideanSpace.norm_eq]
    simp [e]
  have hre : 40 * ‖e‖ ≤ (5 : ℝ) * (((1 / 2 : ℚ) : ℝ) / Real.sqrt 2) := by
    rw [he, ← mul_div_assoc (5 : ℝ), le_div_iff₀ (by positivity)]
    push_cast
    nlinarith only [hsqrt2]
  have h := closeTo_eval_sampleRegevRounded_discreteLWESample_div_sqrt_two L₁ b₁ B₁ hb₁ dgs₁ T₁ 5
    (1 / 2) 4 [101 / 200] rfl rfl (fun i j => by fin_cases i; fin_cases j; rfl) 40 (by norm_num)
    (1 / 4) (by norm_num) closeTo_eval_dgs₁ (by norm_num) x₀₁ e htarget (1 / 16) (by norm_num)
    hη hre
  exact h.mono (ENNReal.ofReal_le_ofReal (by norm_num))

/-! ### 4. Skewed 2-D lattice witness (`B₂ = !![1, 2; 0, 1]`) -/

private def B₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, 1]
private def T₂ : IntTable := ⟨2, 2, [[1, 2], [0, 1]]⟩
private abbrev L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := intLattice B₂

private noncomputable def L₂Equiv : (Fin 2 → ℤ) ≃ₗ[ℤ] L₂ :=
  LinearEquiv.ofBijective
    ({ toFun := fun c => ⟨WithLp.toLp 2 fun i => ((B₂ *ᵥ c) i : ℝ),
        (mem_intLattice_iff B₂ _).mpr ⟨c, rfl⟩⟩
       map_add' := fun c₁ c₂ => Subtype.ext <| by
        ext i
        change (((B₂ *ᵥ (c₁ + c₂)) i : ℤ) : ℝ) = ((B₂ *ᵥ c₁) i : ℝ) + ((B₂ *ᵥ c₂) i : ℝ)
        rw [Matrix.mulVec_add, Pi.add_apply, Int.cast_add]
       map_smul' := fun r c => Subtype.ext <| by
        ext i
        change (((B₂ *ᵥ (r • c)) i : ℤ) : ℝ) =
          (r • (WithLp.toLp 2 fun i => ((B₂ *ᵥ c) i : ℝ))) i
        rw [Matrix.mulVec_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, zsmul_eq_mul,
          Int.cast_mul] } : (Fin 2 → ℤ) →ₗ[ℤ] L₂)
    ⟨fun c₁ c₂ h => funext fun i => by
        have h0 : ((B₂ *ᵥ c₁) 0 : ℝ) = ((B₂ *ᵥ c₂) 0 : ℝ) :=
          congrArg (fun v : L₂ => (v : EuclideanSpace ℝ (Fin 2)) 0) h
        have h1 : ((B₂ *ᵥ c₁) 1 : ℝ) = ((B₂ *ᵥ c₂) 1 : ℝ) :=
          congrArg (fun v : L₂ => (v : EuclideanSpace ℝ (Fin 2)) 1) h
        simp only [B₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          one_mul, zero_mul, zero_add, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at h0 h1
        have hc1 : c₁ 1 = c₂ 1 := Int.cast_injective h1
        have hc0 : c₁ 0 = c₂ 0 := Int.cast_injective
          (by rw [hc1] at h0; linarith only [h0] : (c₁ 0 : ℝ) = (c₂ 0 : ℝ))
        fin_cases i
        · exact hc0
        · exact hc1,
      fun v => by
        obtain ⟨c, hc⟩ := (mem_intLattice_iff B₂ v.val).mp v.property
        exact ⟨c, Subtype.ext hc.symm⟩⟩

private theorem L₂Equiv_coe (c : Fin 2 → ℤ) :
    (L₂Equiv c : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 fun i => ((B₂ *ᵥ c) i : ℝ) := rfl

private noncomputable def b₂ : Module.Basis (Fin 2) ℤ L₂ :=
  Module.Basis.ofEquivFun L₂Equiv.symm

private theorem hb₂ (j : Fin 2) :
    (b₂ j : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 fun i => (B₂ i j : ℝ) := by
  have h1 : b₂ j = L₂Equiv (Pi.single j 1) := by
    apply L₂Equiv.symm.injective
    simp [b₂]
  ext i
  rw [h1, L₂Equiv_coe]
  fin_cases j <;> fin_cases i <;> simp [B₂, Matrix.mulVec, dotProduct]

example (dgs : ProbComp (List ℤ)) (δ_dgs : ℝ) (hδ : 0 ≤ δ_dgs)
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian L₂ 10 (by norm_num) 0).map fun v => List.ofFn fun j => b₂.repr v j)
      (ENNReal.ofReal δ_dgs)) :
    CloseTo
      (ProbComp.eval (sampleRegevRounded dgs
        (RegevSamplerInput.ofPrecision T₂ 7 (1 / 2) 3 [-3 / 5, 7 / 10])))
      ((regevSampleRounded L₂ b₂ 7 10 (Real.sqrt ((1 / 2 : ℚ) : ℝ)) (by norm_num)
          (WithLp.toLp 2 fun i : Fin 2 =>
            ((([-3 / 5, 7 / 10] : List ℚ).getD i.val 0 : ℚ) : ℝ))).map
        fun p => (List.ofFn fun j => (p.1 j).val, p.2.val))
      (ENNReal.ofReal (δ_dgs + 1 / 8)) :=
  (closeTo_eval_sampleRegevRounded_ofPrecision L₂ b₂ B₂ hb₂ dgs T₂ 7 (1 / 2) 3 [-3 / 5, 7 / 10]
    rfl rfl (fun i j => by fin_cases i <;> fin_cases j <;> rfl) 10 (by norm_num) δ_dgs hδ hdgs
    (by norm_num)).mono (ENNReal.ofReal_le_ofReal (by norm_num))

/-! ### 5. Concrete strict-PPT certificates (including `q = 0` boundary) -/

example :
    IsPPTOn (encProd (encProd encUnary encNat) encRat) encNat
      (fun p => sampleRoundedGaussian p.1.2 p.2
        (RoundedGaussianInput.ofPrecision p.1.1 p.1.2 p.2 0).gridBits
        (RoundedGaussianInput.ofPrecision p.1.1 p.1.2 p.2 0).tail
        (RoundedGaussianInput.ofPrecision p.1.1 p.1.2 p.2 0).prec
        (RoundedGaussianInput.ofPrecision p.1.1 p.1.2 p.2 0).maxTrials) := by
  have hκ := (fst encUnary encNat).comp (fst _ encRat)
  have hq := (snd encUnary encNat).comp (fst _ encRat)
  have ha := snd (encProd encUnary encNat) encRat
  have hinp := computableInPolyTime_roundedGaussianInput_ofPrecision hκ hq ha (const (0 : ℚ))
  exact isPPTOn_sampleRoundedGaussian hq ha
    (RoundedGaussianInput.enc_gridBits_polyTime hinp)
    (RoundedGaussianInput.enc_tail_polyTime hinp)
    (RoundedGaussianInput.enc_prec_polyTime hinp)
    (RoundedGaussianInput.enc_maxTrials_polyTime hinp)

example :
    IsPPTOn (encProd (encProd (encProd encUnary encNat) encRat) encRat) encNat
      (fun p => sampleShiftedRoundedGaussian
        (RoundedGaussianInput.ofPrecision p.1.1.1 p.1.1.2 p.1.2 p.2)) :=
  isPPTOn_sampleShiftedRoundedGaussian.preprocess
    (computableInPolyTime_roundedGaussianInput_ofPrecision
      ((fst encUnary encNat).comp ((fst _ encRat).comp (fst _ encRat)))
      ((snd encUnary encNat).comp ((fst _ encRat).comp (fst _ encRat)))
      ((snd _ encRat).comp (fst _ encRat))
      (snd _ encRat))

example :
    IsPPTOn
      (encProd
        (encProd SampleZInput.enc (encProd (encProd IntTable.enc encNat) (encProd encRat encUnary)))
        (encList encRat))
      (encProd (encList encNat) encNat)
      (fun p => sampleRegevRounded ((fun z => [z]) <$> sampleZ p.1.1)
        (RegevSamplerInput.ofPrecision p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2 p.2)) := by
  let encParams := encProd (encProd IntTable.enc encNat) (encProd encRat encUnary)
  let encCtx := encProd SampleZInput.enc encParams
  have hsingleton : ComputableInPolyTime (fun z : ℤ => [z]) encIntBin (encList encIntBin) :=
    (cons encIntBin).comp (id'.prod (const ([] : List ℤ)))
  have hdgs : IsPPTOn encCtx (encList encIntBin) (fun c => (fun z => [z]) <$> sampleZ c.1) :=
    (isPPTOn_sampleZ.preprocess (fst SampleZInput.enc encParams)).map hsingleton
  have hctx := fst encCtx (encList encRat)
  have hpar := (snd SampleZInput.enc encParams).comp hctx
  exact (isPPTOn_sampleRegevRounded_input hdgs).preprocess
    (hctx.prod (computableInPolyTime_regevSamplerInput_ofPrecision
      ((fst IntTable.enc encNat).comp ((fst _ _).comp hpar))
      ((snd IntTable.enc encNat).comp ((fst _ _).comp hpar))
      ((fst encRat encUnary).comp ((snd _ _).comp hpar))
      ((snd encRat encUnary).comp ((snd _ _).comp hpar))
      (snd encCtx (encList encRat))))

example :
    IsPPTOn (encProd SampleZInput.enc (encList encRat)) (encProd (encList encNat) encNat)
      (fun p => sampleRegevRounded ((fun z => [z]) <$> sampleZ p.1)
        ⟨T₁, 0, 1 / 2, 1, 1, 8, 16, p.2⟩) :=
  isPPTOn_sampleRegevRounded
    (const T₁) (const 0) (const (1 / 2 : ℚ)) (const 1) (const 1) (const 8) (const 16)
    (isPPTOn_sampleZ.map
      ((cons encIntBin).comp (id'.prod (const ([] : List ℤ)))))

end CslibFrontierTests.Crypto.RegevSampler
