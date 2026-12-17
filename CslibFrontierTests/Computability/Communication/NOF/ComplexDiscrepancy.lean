/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.NOF.ComplexDiscrepancy
import CslibFrontier.Computability.Communication.NOF.WeaklyUnboundedGIP

set_option linter.privateModule false

/-!
# Witness and non-vacuity tests for complex NOF discrepancy and `PP_k^{NOF}(GIP_{k,m})`

Concrete instantiations verifying non-vacuity and exact closed-form evaluations for
`NOF.complexDiscrepancyUnif`, `NOF.complexCylinderNorm`, `NOF.discrepancy_gip_le_cos_pow`, and
`NOF.PublicCoin.ppComplexityFun` on `NOF.gip`.
-/

open Cslib Cslib.Communication Cslib.Communication.NOF Finset Probability BitString
open scoped BigOperators ENNReal

/-- Two- and three-party `AND` sign tensors (`β = π`): exact discrepancy and `μ_NOF^ℂ`. -/
example :
    complexDiscrepancyUnif (phaseProductTensor 2 1 ![Real.pi]) = Real.sqrt 2 / 2 ∧
      complexCylinderNorm (phaseProductTensor 2 1 ![Real.pi]) = ENNReal.ofReal (Real.sqrt 2) ∧
      complexDiscrepancyUnif (phaseProductTensor 3 1 ![Real.pi]) = Real.cos (Real.pi / 8) ∧
      complexCylinderNorm (phaseProductTensor 3 1 ![Real.pi]) =
        ENNReal.ofReal (1 / Real.cos (Real.pi / 8)) := by
  have hβ : ∀ t : Fin 1,
      0 ≤ (![Real.pi] : Fin 1 → ℝ) t ∧ (![Real.pi] : Fin 1 → ℝ) t ≤ 2 * Real.pi := fun t => by
    fin_cases t; simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one]
    exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  rw [complexDiscrepancyUnif_phaseProductTensor (k := 2) le_rfl 1 _ hβ,
    complexCylinderNorm_phaseProductTensor (k := 2) le_rfl 1 _ hβ,
    complexDiscrepancyUnif_phaseProductTensor (k := 3) (by omega) 1 _ hβ,
    complexCylinderNorm_phaseProductTensor (k := 3) (by omega) 1 _ hβ]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, foldedAngle_pi, sub_self, zero_div,
    Real.cos_zero, show (2 : ℝ) ^ 2 = 4 by norm_num, show (2 : ℝ) ^ 3 = 8 by norm_num,
    Real.cos_pi_div_four]
  refine ⟨trivial, ?_, trivial, trivial⟩
  congr 1
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Three-party mixed phase-product tensor with `β₀ = π / 2 ≤ π` and `β₁ = 3π / 2 > π`
(both folding to `π / 2`): `disc_unif^ℂ = cos(π / 16)²` and
`μ_NOF^ℂ = (cos(π / 16) / cos(π / 8))²`. -/
example :
    complexDiscrepancyUnif (phaseProductTensor 3 2 ![Real.pi / 2, 3 * Real.pi / 2]) =
        Real.cos (Real.pi / 16) ^ 2 ∧
      complexCylinderNorm (phaseProductTensor 3 2 ![Real.pi / 2, 3 * Real.pi / 2]) =
        ENNReal.ofReal ((Real.cos (Real.pi / 16) / Real.cos (Real.pi / 8)) ^ 2) := by
  let β : Fin 2 → ℝ := ![Real.pi / 2, 3 * Real.pi / 2]
  have hβ : ∀ t : Fin 2, 0 ≤ β t ∧ β t ≤ 2 * Real.pi := fun t => by
    fin_cases t <;> simp only [β, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hf0 : foldedAngle (Real.pi / 2) = Real.pi / 2 := min_eq_left (by linarith [Real.pi_pos])
  have hf1 : foldedAngle (3 * Real.pi / 2) = Real.pi / 2 := by
    unfold foldedAngle; rw [min_eq_right (by linarith [Real.pi_pos])]; ring
  rw [complexDiscrepancyUnif_phaseProductTensor (k := 3) (by omega) 2 β hβ,
    complexCylinderNorm_phaseProductTensor (k := 3) (by omega) 2 β hβ]
  simp only [Fin.prod_univ_two, β, Matrix.cons_val_zero, Matrix.cons_val_one, hf0, hf1,
    show (2 : ℝ) ^ 3 = 8 by norm_num, show Real.pi / 2 / 8 = Real.pi / 16 by ring,
    show (Real.pi - Real.pi / 2) / 8 = Real.pi / 16 by ring, sq, and_self]

/-- Four-party constant tensor (`β = 0`): `disc_unif^ℂ = 1` and `μ_NOF^ℂ = 1`. -/
example :
    complexDiscrepancyUnif (phaseProductTensor 4 1 ![0]) = 1 ∧
      complexCylinderNorm (phaseProductTensor 4 1 ![0]) = 1 := by
  have hβ : ∀ t : Fin 1, 0 ≤ (![0] : Fin 1 → ℝ) t ∧ (![0] : Fin 1 → ℝ) t ≤ 2 * Real.pi :=
    fun t => by
      fin_cases t
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one]
      exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  rw [complexDiscrepancyUnif_phaseProductTensor (k := 4) (by omega) 1 _ hβ,
    complexCylinderNorm_phaseProductTensor (k := 4) (by omega) 1 _ hβ,
    Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, foldedAngle_zero, zero_div, Real.cos_zero, sub_zero,
    div_self (cos_pi_div_two_pow_pos (k := 4) (by omega)).ne', ENNReal.ofReal_one, and_self]

/-- Three-party `GIP_{3, 10}` uniform Boolean discrepancy is at most `cos(π / 8) ^ 10`. -/
example :
    discrepancy (PMF.uniformOfFintype (Fin 3 → BitString 10)) gip ≤
      Real.cos (Real.pi / 8) ^ 10 := by
  simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using discrepancy_gip_le_cos_pow (k := 3) (by omega) 10

/-- Non-vacuous two-sided sandwich on `PP_3^{NOF}(GIP_{3, 100})` together with an explicit
constructive depth-`3` simultaneous public-coin protocol witness. -/
example :
    ENNReal.ofReal ((100 : ℝ) * Real.logb 2 (1 / Real.cos (Real.pi / 8))) ≤
        PublicCoin.ppComplexityFun (gip : (Fin 3 → BitString 100) → Bool) ∧
      PublicCoin.ppComplexityFun (gip : (Fin 3 → BitString 100) → Bool) ≤
        ENNReal.ofReal (5 + (100 : ℝ) * Real.logb 2 (1 / Real.cos (Real.pi / 8))) ∧
      ∃ μ : PublicCoin (fun _ : Fin 3 => BitString 100) Bool,
        μ.IsSimultaneous ∧
        μ.depth ≤ 3 ∧
        μ.Solves (1 / 2 - (1 / 8) * Real.cos (Real.pi / 8) ^ 100)
          (fun x b => gip x = b) Set.univ := by
  have hs := PublicCoin.ppComplexityFun_gip_sandwich (k := 3) (by omega) 100
  have hsim := PublicCoin.simultaneousGipProtocol_isSimultaneous 3 100
  have hdep := PublicCoin.simultaneousGipProtocol_depth_le 3 100
  have hsol := PublicCoin.simultaneousGipProtocol_solves (k := 3) (by omega) 100
  norm_num at hs hsol ⊢
  exact ⟨hs.1, hs.2, PublicCoin.simultaneousGipProtocol 3 100, hsim, hdep, hsol⟩

/-- Boundary witness for `ViewProtocol.IsSimultaneous` and `exists_simultaneous_gip_protocol`:
a `0`-round `output` protocol is simultaneous, whereas an adaptive `2`-step protocol whose depth
differs across branches is not. -/
example :
    ViewProtocol.IsSimultaneous
        (ViewProtocol.output false : ViewProtocol (fun _ : Fin 2 => Bool) Bool) ∧
      ¬ ViewProtocol.IsSimultaneous
        (ViewProtocol.speak 0 id
          (ViewProtocol.speak 1 id (ViewProtocol.output false) (ViewProtocol.output true))
          (ViewProtocol.output false) : ViewProtocol (fun _ : Fin 2 => Bool) Bool) ∧
      (∃ μ : PublicCoin (fun _ : Fin 3 => BitString 100) Bool,
        μ.IsSimultaneous ∧
        μ.depth ≤ 3 ∧
        μ.Solves (1 / 2 - (1 / 8) * Real.cos (Real.pi / 8) ^ 100)
          (fun x b => gip x = b) Set.univ) := by
  refine ⟨ViewProtocol.isSimultaneous_output false, ?_, ?_⟩
  · rintro ⟨_ | _ | m, who, bit, out, h⟩ <;>
      exact Bool.noConfusion (congrArg
        (fun | .speak _ _ (.speak _ _ _ _) (.output _) => true | _ => false) h)
  · simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using
      PublicCoin.exists_simultaneous_gip_protocol (k := 3) (by omega) 100

/-- Negative boundary witness: a non-constant `1`-party tensor has no cylinder-intersection
decomposition, so `complexCylinderNorm` returns `⊤` (rather than `0`). -/
example :
    complexCylinderNorm (fun x : Fin 1 → Bool => if x 0 then (1 : ℂ) else 0) = ⊤ := by
  refine complexCylinderNorm_eq_top_of_not_decomp fun B ⟨R, c, g, _, _, hT⟩ => ?_
  have hview : ∀ i : Fin 1,
      view i (fun _ : Fin 1 => true) = view i (fun _ : Fin 1 => false) := fun i =>
    funext fun ⟨j, hj⟩ => absurd (Subsingleton.elim j i) hj
  have h1 := hT (fun _ => true)
  have h0 := hT (fun _ => false)
  simp only [hview] at h1
  exact one_ne_zero (by simpa using h1.trans h0.symm : (1 : ℂ) = 0)

/-- Negative boundary witness: a non-constant `1`-party Boolean function has no positive-advantage
NOF protocol, so `PublicCoin.ppComplexityFun` returns `⊤` (rather than `0`). -/
example : PublicCoin.ppComplexityFun (fun x : Fin 1 → Bool => x 0) = ⊤ := by
  refine ViewProtocol.PublicCoin.ppComplexity_eq_top_of_not_solvable fun c γ μ hγ _ hc hsolves => ?_
  have hdisc : discrepancy (PMF.uniformOfFintype (Fin 1 → Bool)) (fun x => x 0) ≤ 0 := by
    refine (discrepancy_le_complexDiscrepancy _ _).trans ?_
    change complexDiscrepancyUnif (fun x : Fin 1 → Bool => (signVal (x 0) : ℂ)) ≤ 0
    refine complexDiscrepancyUnif_le fun g _ => ?_
    have hview : ∀ x : Fin 1 → Bool, view 0 x = view 0 (fun _ => false) := fun x =>
      funext fun ⟨j, hj⟩ => absurd (Subsingleton.elim j 0) hj
    have hexp :
        (𝔼 x : Fin 1 → Bool, (signVal (x 0) : ℂ) * ∏ i, g i (view i x)) = 0 := by
      simp_rw [Fin.prod_univ_one, hview]
      rw [← Finset.expect_mul,
        Fintype.expect_equiv (Equiv.funUnique (Fin 1) Bool)
          (fun x => (signVal (x 0) : ℂ)) (fun b => (signVal b : ℂ)) (fun _ => rfl)]
      simp [Finset.expect, signVal_false, signVal_true]
    rw [hexp, norm_zero]
  have hle := hsolves.two_mul_le_two_pow_mul_discrepancy hc (PMF.uniformOfFintype (Fin 1 → Bool))
  have h0 : (2 : ℝ) ^ c * discrepancy (PMF.uniformOfFintype (Fin 1 → Bool)) (fun x => x 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hdisc
  linarith

/-- Empty product domain: a depth-`0` protocol with `γ = 1 / 2` cleanly achieves `0`. -/
example :
    PublicCoin.ppComplexityFun (X := fun i : Fin 2 => if i = 0 then Empty else Bool)
      (fun x => Empty.elim (x 0)) = 0 := by
  let X : Fin 2 → Type := fun i => if i = 0 then Empty else Bool
  let p : Protocol X Bool := ViewProtocol.output false
  have hsol : PublicCoin.Solves (PMF.pure p) (1 / 2 - 1 / 2)
      (fun x b => Empty.elim (x 0) = b) Set.univ :=
    ViewProtocol.PublicCoin.solves_pure (fun x _ => Empty.elim (x 0)) (by norm_num)
  refine le_antisymm ?_ bot_le
  refine (ViewProtocol.PublicCoin.ppComplexity_le (c := 0) (γ := 1 / 2) (μ := PMF.pure p)
    (by norm_num) le_rfl (by simp [p]) hsol).trans ?_
  norm_num

/-- Consistent deterministic lower bound and trivial upper bound for `GIP_{3, 100}`. -/
example :
    Protocol.ecomplexityFun (gip : (Fin 3 → BitString 100) → Bool) ≤ 101 ∧
      ∀ c : ℕ, Protocol.ecomplexityFun (gip : (Fin 3 → BitString 100) → Bool) ≤ c →
        (100 : ℝ) * Real.logb 2 (1 / Real.cos (Real.pi / 8)) ≤ c := by
  refine ⟨Protocol.ecomplexityFun_le_succ (X := fun _ : Fin 3 => BitString 100) (i := 0) (j := 1)
    (by decide) (fun v => v ⟨0, by decide⟩) id (fun _ => rfl) gip, fun c hc => ?_⟩
  simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using
    Protocol.mul_logb_sec_le_of_ecomplexityFun_gip_le (k := 3) (by omega) hc
