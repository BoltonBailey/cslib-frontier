/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Finset.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.NoiseAdjustment
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Probability.Gaussian.StripInvariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fine-exploration probes and Hessian-recovery steps toward Theorem 6.3

Formalizes deterministic steps toward Section 6.2 (Algorithm 6.2 and Theorem 6.3, pp. 24–26) of
the fourth paper in `anthropics/formal-math` (*Public-key encryption from GapSVP, classically*,
commit `6bb031d7`, adapted from `QL.P04.Fine.Fine`), building on
`CslibFrontier.Foundations.Probability.Gaussian.StripInvariance` and tracked in #16720.

The Lemma 6.1 node-to-second-derivative estimate is not proved here: it enters through the
hypothesis interface
`Cslib.ForMathlib.ProbabilityTheory.FineExploration.HasNodeSecondDerivBound`, and the quadratic
form `E` representing the Hessian difference is supplied by the caller. The probe-separation and
level-descent results below are therefore conditional steps toward Theorem 6.3, not the theorem
itself.

1. **Matrix unit pairs and polarization recovery:**
   - `Cslib.ForMathlib.ProbabilityTheory.FineExploration.unitMat`: matrix units `u_p` and pairs
     `u_p + u_q`, whose flattenings are the coordinate pairs `Matrix.unitSum p q` of
     `CslibFrontier.Foundations.LinearAlgebra.Matrix.NoiseAdjustment`.
   - The probe norm bound, polarization recovery, and the entrywise quadratic-form bound reuse
     `Matrix.dotProduct_unitSum_self_le`, `Matrix.abs_entry_le_of_quad_unitSum`, and
     `Matrix.abs_quad_le_of_abs_entry`.
2. **The fine-exploration probe set `𝒫`:**
  - `Cslib.ForMathlib.ProbabilityTheory.FineExploration.probeSet`:
    `{0} ∪ {± (i / (2 J)) • unitMat p q | 1 ≤ i ≤ J}`.
  - `Cslib.ForMathlib.ProbabilityTheory.FineExploration.card_probeSet_le`
    (`≤ 2 J (|ι| |κ|)² + 1`) and
    `Cslib.ForMathlib.ProbabilityTheory.FineExploration.trace_transpose_mul_le_half_of_mem_probeSet`
    (`‖x‖_F² ≤ 1 / 2`).
3. **Conditional Hessian-recovery steps (Eqs. (6.2)–(6.3)):**
   - `Cslib.ForMathlib.ProbabilityTheory.FineExploration.HasNodeSecondDerivBound`: hypothesis
     interface for the order-`J` one-sided numerical differentiation of the radial symmetrization
     `(a(c u) + a(-c u)) / 2` (standing in for Lemma 6.1).
   - `Cslib.ForMathlib.ProbabilityTheory.FineExploration.abs_half_second_deriv_le_of_flat`
     (Eq. (6.3) given the interface) and
     `Cslib.ForMathlib.ProbabilityTheory.FineExploration.abs_half_second_deriv_sub_le_of_probeSet`
     (Hessian closeness from probe-set closeness).
   - `Cslib.ForMathlib.ProbabilityTheory.FineExploration.exists_probeSet_gap_of_definite_and_flat`:
     a step toward Theorem 6.3(a), combining Eq. (6.2) (via `StripInvariance`) with the two results
     above.
4. **Section 6.2 numerical inequalities (Eq. (6.1)):**
   - `Cslib.ForMathlib.ProbabilityTheory.FineExploration.four_mul_exp_two_mul_le`,
     `Cslib.ForMathlib.ProbabilityTheory.FineExploration.fineThreshold`
     (`θ_ℓ = (1/2) M^(-11(k-ℓ))`),
     `Cslib.ForMathlib.ProbabilityTheory.FineExploration.fine_yes_margin_lt`, and the pure `ℕ`
     inequalities `Cslib.ForMathlib.ProbabilityTheory.FineExploration.perLevel_estimates_le` and
     `Cslib.ForMathlib.ProbabilityTheory.FineExploration.total_estimates_le` matching the paper's
     estimate counts.
5. **Level descent (a step toward Theorem 6.3(b)):**
   - `Cslib.ForMathlib.ProbabilityTheory.FineExploration.descentRun` and
     `Cslib.ForMathlib.ProbabilityTheory.FineExploration.descentRun_terminates`: generic
     termination of a level-indexed `Option`-valued transition under an advantage invariant.

## Main definitions

* `Cslib.ForMathlib.ProbabilityTheory.FineExploration.unitMat`: matrix unit or pair of matrix units
  in `Matrix ι κ ℝ`.
* `Cslib.ForMathlib.ProbabilityTheory.FineExploration.probeSet`: the finite probe set `𝒫` of
  Section 6.2.
* `Cslib.ForMathlib.ProbabilityTheory.FineExploration.HasNodeSecondDerivBound`: order-`J`
  node-to-second-derivative bound interface.
* `Cslib.ForMathlib.ProbabilityTheory.FineExploration.fineThreshold`: the geometric threshold
  ladder `θ_ℓ = (1 / 2) * M ^ (-(11 * (k - ℓ)))` of equation (6.1).
* `Cslib.ForMathlib.ProbabilityTheory.FineExploration.descentRun`: bounded level-by-level execution
  of a descent transition `step : ℕ → State → Option State`.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.FineExploration.card_probeSet_le`,
  `Cslib.ForMathlib.ProbabilityTheory.FineExploration.trace_transpose_mul_le_half_of_mem_probeSet`:
  size and norm bounds for `probeSet`.
* `Cslib.ForMathlib.ProbabilityTheory.FineExploration.abs_half_second_deriv_le_of_flat`,
  `Cslib.ForMathlib.ProbabilityTheory.FineExploration.abs_half_second_deriv_sub_le_of_probeSet`,
  `Cslib.ForMathlib.ProbabilityTheory.FineExploration.exists_probeSet_gap_of_definite_and_flat`:
  conditional steps toward equations (6.2)–(6.3) and Theorem 6.3(a).
* `Cslib.ForMathlib.ProbabilityTheory.FineExploration.four_mul_exp_two_mul_le`,
  `Cslib.ForMathlib.ProbabilityTheory.FineExploration.fineThreshold_step`,
  `Cslib.ForMathlib.ProbabilityTheory.FineExploration.fineEps_mul_pow_eleven_le`,
  `Cslib.ForMathlib.ProbabilityTheory.FineExploration.fine_yes_margin_lt`,
  `Cslib.ForMathlib.ProbabilityTheory.FineExploration.perLevel_estimates_le`,
  `Cslib.ForMathlib.ProbabilityTheory.FineExploration.total_estimates_le`: Section 6.2 numerical
  inequalities.
* `Cslib.ForMathlib.ProbabilityTheory.FineExploration.descentRun_terminates`: level-descent
  termination.
-/

public section

noncomputable section

open Matrix Real Finset ProbabilityTheory
open scoped MatrixOrder

namespace Cslib.ForMathlib.ProbabilityTheory.FineExploration

/-! ### Matrix unit pairs and polarization recovery -/

section MatrixUnits

variable {ι κ : Type*}

/-- Matrix unit `e_p` when `p = q`, or sum `e_p + e_q` of two distinct matrix units when `p ≠ q`
(Paper 4, Section 6.2, p. 24). -/
@[expose] def unitMat [DecidableEq ι] [DecidableEq κ] (p q : ι × κ) : Matrix ι κ ℝ :=
  if p = q then Matrix.single p.1 p.2 1 else Matrix.single p.1 p.2 1 + Matrix.single q.1 q.2 1

private theorem uncurry_single [DecidableEq ι] [DecidableEq κ] (p : ι × κ) :
    Function.uncurry (Matrix.single p.1 p.2 (1 : ℝ)) = Pi.single p (1 : ℝ) := by
  ext ⟨r, c⟩
  change Matrix.single p.1 p.2 (1 : ℝ) r c = Pi.single (M := fun _ => ℝ) p 1 (r, c)
  by_cases h : (r, c) = p
  · subst h
    simp only [Matrix.single_apply, and_self, ↓reduceIte, Pi.single_eq_same]
  · have h' : ¬(p.1 = r ∧ p.2 = c) := fun ⟨h1, h2⟩ => h (Prod.ext h1.symm h2.symm)
    simp only [Matrix.single_apply, h', ↓reduceIte, Pi.single_eq_of_ne h]

private theorem uncurry_unitMat_of_ne [DecidableEq ι] [DecidableEq κ] {p q : ι × κ} (h : p ≠ q) :
    Function.uncurry (unitMat p q) = Pi.single p (1 : ℝ) + Pi.single q (1 : ℝ) := by
  ext ⟨r, c⟩
  change (if p = q then Matrix.single p.1 p.2 (1 : ℝ)
    else Matrix.single p.1 p.2 1 + Matrix.single q.1 q.2 1) r c = _
  simp only [h, ↓reduceIte, Matrix.add_apply, Pi.add_apply, ← uncurry_single p, ← uncurry_single q]
  rfl

private theorem uncurry_unitMat [DecidableEq ι] [DecidableEq κ] (p q : ι × κ) :
    Function.uncurry (unitMat p q) = Matrix.unitSum p q := by
  by_cases h : p = q
  · subst h
    simp only [unitMat, Matrix.unitSum, ↓reduceIte, uncurry_single]
  · rw [uncurry_unitMat_of_ne h]
    simp only [Matrix.unitSum, h, ↓reduceIte]

private theorem trace_transpose_mul_self_eq_dotProduct [Fintype ι] [Fintype κ]
    (x : Matrix ι κ ℝ) : (xᵀ * x).trace = Function.uncurry x ⬝ᵥ Function.uncurry x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm

end MatrixUnits

/-! ### The fine-exploration probe set `𝒫` -/

section ProbeSet

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The fine-exploration probe set `𝒫` of Paper 4, Section 6.2 (p. 24): `0` together with
`± (i / (2 J)) • unitMat p q` for `1 ≤ i ≤ J` and all `p, q`. -/
@[expose] def probeSet (J : ℕ) : Finset (Matrix ι κ ℝ) :=
  insert 0
    (((Finset.Icc 1 J ×ˢ (Finset.univ : Finset ((ι × κ) × (ι × κ)))).image fun ⟨i, p, q⟩ =>
        ((i : ℝ) / (2 * J)) • unitMat p q) ∪
      ((Finset.Icc 1 J ×ˢ (Finset.univ : Finset ((ι × κ) × (ι × κ)))).image fun ⟨i, p, q⟩ =>
        -(((i : ℝ) / (2 * J)) • unitMat p q)))

/-- `0` belongs to `probeSet J`. -/
theorem zero_mem_probeSet (J : ℕ) : (0 : Matrix ι κ ℝ) ∈ probeSet (ι := ι) (κ := κ) J :=
  Finset.mem_insert_self 0 _

/-- Positive scaled matrix-unit probes `(i / (2 * J)) • unitMat p q` belong to `probeSet J` for
`1 ≤ i ≤ J`. -/
theorem pos_smul_unitMat_mem_probeSet {J i : ℕ} (hi : i ∈ Finset.Icc 1 J) (p q : ι × κ) :
    ((i : ℝ) / (2 * J)) • unitMat p q ∈ probeSet (ι := ι) (κ := κ) J :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨(i, (p, q)), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩))

/-- Negated scaled matrix-unit probes `-((i / (2 * J)) • unitMat p q)` belong to `probeSet J`
for `1 ≤ i ≤ J`. -/
theorem neg_smul_unitMat_mem_probeSet {J i : ℕ} (hi : i ∈ Finset.Icc 1 J) (p q : ι × κ) :
    -(((i : ℝ) / (2 * J)) • unitMat p q) ∈ probeSet (ι := ι) (κ := κ) J :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(i, (p, q)), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩))

/-- Size bound for `probeSet` (Paper 4, Section 6.2, pp. 24–25; upstream: `length_points`):
`#𝒫 ≤ 2 * J * (|ι| * |κ|)² + 1`. -/
theorem card_probeSet_le (J : ℕ) :
    (probeSet (ι := ι) (κ := κ) J).card ≤ 2 * J * (Fintype.card ι * Fintype.card κ) ^ 2 + 1 := by
  unfold probeSet
  have hprod : (Finset.Icc 1 J ×ˢ (Finset.univ : Finset ((ι × κ) × (ι × κ)))).card =
      J * (Fintype.card ι * Fintype.card κ) ^ 2 := by
    rw [Finset.card_product, Nat.card_Icc, Finset.card_univ]
    simp only [Fintype.card_prod, Nat.add_sub_cancel, sq]
  refine (Finset.card_insert_le _ _).trans ?_
  refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) 1).trans ?_
  rw [hprod, mul_assoc 2 J, two_mul]

private theorem abs_div_two_mul_le_half {J i : ℕ} (hi : i ∈ Finset.Icc 1 J) :
    |(i : ℝ) / (2 * J)| ≤ 1 / 2 := by
  have hJ : 0 < (J : ℝ) :=
    Nat.cast_pos.mpr ((Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2)
  have hiJ : (i : ℝ) ≤ J := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2
  rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) two_pos]
  linarith

/-- Every element of `probeSet` has Frobenius norm squared at most `1 / 2` (Paper 4, Section 6.2,
p. 24; upstream: `norm_points_le`). -/
theorem trace_transpose_mul_le_half_of_mem_probeSet {J : ℕ} {x : Matrix ι κ ℝ}
    (hx : x ∈ probeSet (ι := ι) (κ := κ) J) : (xᵀ * x).trace ≤ 1 / 2 := by
  have hscaled {i : ℕ} (hi : i ∈ Finset.Icc 1 J) (p q : ι × κ) :
      ((((i : ℝ) / (2 * J)) • unitMat p q)ᵀ * (((i : ℝ) / (2 * J)) • unitMat p q)).trace ≤
        1 / 2 := by
    have hratio : (i : ℝ) / (2 * J) ≤ 1 / 2 := (le_abs_self _).trans (abs_div_two_mul_le_half hi)
    have hsq : ((i : ℝ) / (2 * J)) ^ 2 ≤ 1 / 4 := by
      calc ((i : ℝ) / (2 * J)) ^ 2 ≤ (1 / 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hratio 2
        _ = 1 / 4 := by norm_num
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
      Matrix.trace_smul, smul_eq_mul]
    have hu_nn : 0 ≤ ((unitMat p q)ᵀ * unitMat p q).trace := by
      rw [trace_transpose_mul_self_eq_dotProduct]
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hu_le : ((unitMat p q)ᵀ * unitMat p q).trace ≤ 2 := by
      rw [trace_transpose_mul_self_eq_dotProduct, uncurry_unitMat]
      exact Matrix.dotProduct_unitSum_self_le p q
    nlinarith
  rcases Finset.mem_insert.mp hx with rfl | hmem
  · simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.trace_zero]
    exact one_half_pos.le
  · rcases Finset.mem_union.mp hmem with hpos | hneg
    · obtain ⟨⟨i, ⟨p, q⟩⟩, ht, rfl⟩ := Finset.mem_image.mp hpos
      exact hscaled (Finset.mem_product.mp ht).1 p q
    · obtain ⟨⟨i, ⟨p, q⟩⟩, ht, rfl⟩ := Finset.mem_image.mp hneg
      rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      exact hscaled (Finset.mem_product.mp ht).1 p q

end ProbeSet

/-! ### Conditional Hessian-recovery steps toward equations (6.2)–(6.3) and Theorem 6.3(a) -/

section HessianRecovery

variable {ι κ : Type*}

/-- Hypothesis interface for the order-`J` node-to-second-derivative bound along a direction `u`,
standing in for Paper 4, Lemma 6.1 (not proved here) applied to
`ψ_{a, u}(ξ) = (a(√ξ u) + a(-√ξ u)) / 2`, where `√(δ_i) = i / (2 J)`. -/
@[expose] def HasNodeSecondDerivBound (a : Matrix ι κ ℝ → ℝ) (J : ℕ) (η : ℝ)
    (u : Matrix ι κ ℝ) : Prop :=
  ∀ b : ℝ, 0 ≤ b →
    (∀ i ∈ Finset.Icc 1 J,
      |1 / 2 * (a (((i : ℝ) / (2 * J)) • u) + a (-(((i : ℝ) / (2 * J)) • u))) - a 0| ≤ b) →
    |1 / 2 * iteratedDeriv 2 (fun t : ℝ => a (t • u)) 0| ≤ 14 * (J : ℝ) ^ 2 * b + η

/-- Conditional step toward equation (6.3) of Paper 4 (p. 25; upstream: `hess_flat`): given the
order-`J` node bound `HasNodeSecondDerivBound a J η v`, a function `ε`-flat along `v` on
`|t| ≤ 1 / 2` satisfies `|(1 / 2) ∂_v² a(0)| ≤ 14 * J² * ε + η`. -/
theorem abs_half_second_deriv_le_of_flat {a : Matrix ι κ ℝ → ℝ} {J : ℕ} {η ε : ℝ}
    {v : Matrix ι κ ℝ} (hnode : HasNodeSecondDerivBound a J η v)
    (hflat : ∀ t : ℝ, |t| ≤ 1 / 2 → |a (t • v) - a 0| ≤ ε) :
    |1 / 2 * iteratedDeriv 2 (fun t : ℝ => a (t • v)) 0| ≤ 14 * (J : ℝ) ^ 2 * ε + η := by
  have hε0 : 0 ≤ ε := by
    have h0 := hflat 0 (by norm_num)
    simpa only [zero_smul, sub_self, abs_zero] using h0
  refine hnode ε hε0 fun i hi => ?_
  have hle : |(i : ℝ) / (2 * J)| ≤ 1 / 2 := abs_div_two_mul_le_half hi
  have hpos := hflat ((i : ℝ) / (2 * J)) hle
  have hneg := hflat (-((i : ℝ) / (2 * J))) (by rwa [abs_neg])
  rw [neg_smul] at hneg
  have hrew : 1 / 2 * (a (((i : ℝ) / (2 * J)) • v) + a (-(((i : ℝ) / (2 * J)) • v))) - a 0 =
      ((a (((i : ℝ) / (2 * J)) • v) - a 0) + (a (-(((i : ℝ) / (2 * J)) • v)) - a 0)) / 2 := by
    ring
  rw [hrew, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith [abs_add_le (a (((i : ℝ) / (2 * J)) • v) - a 0)
    (a (-(((i : ℝ) / (2 * J)) • v)) - a 0)]

variable [Fintype ι] [Fintype κ]

private theorem quad_symmPart (E : Matrix (ι × κ) (ι × κ) ℝ) (w : ι × κ → ℝ) :
    w ⬝ᵥ ((1 / 2 : ℝ) • (E + Eᵀ)) *ᵥ w = w ⬝ᵥ E *ᵥ w := by
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    Matrix.mulVec_transpose, smul_eq_mul]
  rw [dotProduct_comm w (w ᵥ* E), ← Matrix.dotProduct_mulVec]
  ring

/-- Hessian closeness from probe-set closeness (Paper 4, Section 6.2, p. 25;
upstream: `hess_close`): if `aG` and `aU` differ by at most `δ` on `probeSet J`, the halved second
derivative of `aG - aU` at `0` is the quadratic form of a matrix `E`, and `aG - aU` satisfies
`HasNodeSecondDerivBound` on all matrix-unit pairs `unitMat p q`, then along every `v`,
`|(1 / 2) ∂_v² (aG - aU)(0)| ≤ (|ι| * |κ|) * (3 / 2 * (28 * J² * δ + η)) * tr(vᵀ v)`. -/
theorem abs_half_second_deriv_sub_le_of_probeSet [DecidableEq ι] [DecidableEq κ]
    {aG aU : Matrix ι κ ℝ → ℝ} {E : Matrix (ι × κ) (ι × κ) ℝ}
    (hquad : ∀ u : Matrix ι κ ℝ,
      1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • u)) 0 =
        Function.uncurry u ⬝ᵥ E *ᵥ Function.uncurry u)
    {J : ℕ} {η δ : ℝ}
    (hnode : ∀ p q : ι × κ, HasNodeSecondDerivBound (aG - aU) J η (unitMat p q))
    (hclose : ∀ x ∈ probeSet (ι := ι) (κ := κ) J, |aG x - aU x| ≤ δ)
    (v : Matrix ι κ ℝ) :
    |1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • v)) 0| ≤
      (Fintype.card ι * Fintype.card κ : ℝ) * (3 / 2 * (28 * (J : ℝ) ^ 2 * δ + η)) *
        (vᵀ * v).trace := by
  have hquad' (u : Matrix ι κ ℝ) :
      1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • u)) 0 =
        Function.uncurry u ⬝ᵥ ((1 / 2 : ℝ) • (E + Eᵀ)) *ᵥ Function.uncurry u :=
    (hquad u).trans (quad_symmPart E _).symm
  have h0 : |aG 0 - aU 0| ≤ δ := hclose 0 (zero_mem_probeSet J)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h0
  have hat_unit : ∀ p q : ι × κ,
      |Matrix.unitSum p q ⬝ᵥ ((1 / 2 : ℝ) • (E + Eᵀ)) *ᵥ Matrix.unitSum p q| ≤
        28 * (J : ℝ) ^ 2 * δ + η := fun p q => by
    rw [← uncurry_unitMat, ← hquad' (unitMat p q)]
    refine (hnode p q (2 * δ) (by positivity) fun i hi => ?_).trans_eq (by ring)
    have hp := hclose _ (pos_smul_unitMat_mem_probeSet hi p q)
    have hn := hclose _ (neg_smul_unitMat_mem_probeSet hi p q)
    simp only [Pi.sub_apply]
    have hrew : 1 / 2 * ((aG (((i : ℝ) / (2 * J)) • unitMat p q) -
          aU (((i : ℝ) / (2 * J)) • unitMat p q)) +
          (aG (-(((i : ℝ) / (2 * J)) • unitMat p q)) -
          aU (-(((i : ℝ) / (2 * J)) • unitMat p q)))) - (aG 0 - aU 0) =
        ((aG (((i : ℝ) / (2 * J)) • unitMat p q) - aU (((i : ℝ) / (2 * J)) • unitMat p q)) +
          (aG (-(((i : ℝ) / (2 * J)) • unitMat p q)) -
          aU (-(((i : ℝ) / (2 * J)) • unitMat p q)))) / 2 - (aG 0 - aU 0) := by
      ring
    rw [hrew]
    have htri := abs_sub
      (((aG (((i : ℝ) / (2 * J)) • unitMat p q) - aU (((i : ℝ) / (2 * J)) • unitMat p q)) +
        (aG (-(((i : ℝ) / (2 * J)) • unitMat p q)) -
        aU (-(((i : ℝ) / (2 * J)) • unitMat p q)))) / 2) (aG 0 - aU 0)
    have havg := abs_add_le
      (aG (((i : ℝ) / (2 * J)) • unitMat p q) - aU (((i : ℝ) / (2 * J)) • unitMat p q))
      (aG (-(((i : ℝ) / (2 * J)) • unitMat p q)) - aU (-(((i : ℝ) / (2 * J)) • unitMat p q)))
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at htri
    linarith
  rw [hquad' v, trace_transpose_mul_self_eq_dotProduct, ← Nat.cast_mul, ← Fintype.card_prod]
  exact abs_quad_le_of_abs_entry
    (abs_entry_le_of_quad_unitSum ((isSymm_add_transpose_self E).smul _) hat_unit) _

/-- Step toward Theorem 6.3(a) (Paper 4, Section 6.2, p. 25; upstream: `State.not_close`):
assuming the Lemma 6.1 interface `HasNodeSecondDerivBound` for `aG` along `v` and for
`aG - aU` along all matrix-unit pairs, and a caller-supplied quadratic form `E` representing the
halved Hessian of `aG - aU`, Eq. (6.2) (`aU` definite), Eq. (6.3) (`aG` flat along `v` on
`|t| ≤ 1 / 2`), and probe-set Hessian recovery yield a probe `x ∈ probeSet J` where
`|aG x - aU x| > δ`. -/
theorem exists_probeSet_gap_of_definite_and_flat [DecidableEq ι] [DecidableEq κ]
    {B : Matrix κ κ ℝ → ℝ} {Θ : Matrix κ κ ℝ} {C_B κ_val τ ε δ ηG ηDiff : ℝ}
    (hκ : 0 ≤ κ_val)
    (hB : ∀ Δ : Matrix κ κ ℝ, Δ.PosSemidef → |B Δ - B 0 - (Θ * Δ).trace| ≤ C_B * Δ.trace ^ 2)
    (hΘ : τ • (1 : Matrix κ κ ℝ) ≤ Θ ∨ Θ ≤ -(τ • (1 : Matrix κ κ ℝ)))
    {aG aU : Matrix ι κ ℝ → ℝ} (haU : ∀ x, aU x = B (κ_val • (xᵀ * x)))
    {E : Matrix (ι × κ) (ι × κ) ℝ}
    (hquad : ∀ u : Matrix ι κ ℝ,
      1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • u)) 0 =
        Function.uncurry u ⬝ᵥ E *ᵥ Function.uncurry u)
    {J : ℕ} {v : Matrix ι κ ℝ} (hv : (vᵀ * v).trace = 1)
    (hG2 : ContDiffAt ℝ 2 (fun t : ℝ => aG (t • v)) 0)
    (hU2 : ContDiff ℝ 2 (fun t : ℝ => aU (t • v)))
    (hflat : ∀ t : ℝ, |t| ≤ 1 / 2 → |aG (t • v) - aG 0| ≤ ε)
    (hnodeG : HasNodeSecondDerivBound aG J ηG v)
    (hnodeDiff : ∀ p q : ι × κ, HasNodeSecondDerivBound (aG - aU) J ηDiff (unitMat p q))
    (hmargin : (14 * (J : ℝ) ^ 2 * ε + ηG) +
        (Fintype.card ι * Fintype.card κ : ℝ) * (3 / 2 * (28 * (J : ℝ) ^ 2 * δ + ηDiff)) <
        κ_val * τ) :
    ∃ x ∈ probeSet (ι := ι) (κ := κ) J, δ < |aG x - aU x| := by
  by_contra hno
  push Not at hno
  have hlarge : κ_val * τ ≤ |1 / 2 * iteratedDeriv 2 (fun t : ℝ => aU (t • v)) 0| := by
    rw [half_second_deriv_eq_trace_of_firstOrderExpansion hκ hB haU hU2, abs_mul,
      abs_of_nonneg hκ]
    have htr := Matrix.abs_trace_mul_transpose_mul_ge hΘ v
    rw [hv, mul_one] at htr
    exact mul_le_mul_of_nonneg_left htr hκ
  have hsmall := abs_half_second_deriv_le_of_flat hnodeG hflat
  have hnear := abs_half_second_deriv_sub_le_of_probeSet hquad hnodeDiff hno v
  rw [hv, mul_one] at hnear
  have hsub : 1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • v)) 0 =
      1 / 2 * iteratedDeriv 2 (fun t : ℝ => aG (t • v)) 0 -
        1 / 2 * iteratedDeriv 2 (fun t : ℝ => aU (t • v)) 0 := by
    have h := iteratedDeriv_fun_sub (x := (0 : ℝ)) (n := 2) hG2 hU2.contDiffAt
    change 1 / 2 * iteratedDeriv 2 (fun t : ℝ => aG (t • v) - aU (t • v)) 0 = _
    rw [h]
    ring
  rw [hsub] at hnear
  have htri := abs_sub_abs_le_abs_sub
    (1 / 2 * iteratedDeriv 2 (fun t : ℝ => aU (t • v)) 0)
    (1 / 2 * iteratedDeriv 2 (fun t : ℝ => aG (t • v)) 0)
  rw [abs_sub_comm] at hnear
  linarith

end HessianRecovery

/-! ### Section 6.2 numerical inequalities (Eq. (6.1)) -/

section ParameterBudget

/-- Lemma 6.1 node-error budget (Paper 4, Section 6.2, p. 25; upstream: `nodes_error_le`): for
`0 ≤ ε`, `c ≤ 4`, `e^(-2J) ≤ ε²`, and `16 e² J ε ≤ 1`, we have `4 e² J e^(-2J) c ≤ ε`. -/
theorem four_mul_exp_two_mul_le {J : ℕ} {c ε : ℝ} (hε : 0 ≤ ε) (hc : c ≤ 4)
    (hdecay : exp (-2 * (J : ℝ)) ≤ ε ^ 2) (hsmall : 16 * exp 2 * J * ε ≤ 1) :
    4 * exp 2 * (J : ℝ) * exp (-2 * (J : ℝ)) * c ≤ ε := by
  have hJ : 0 ≤ 16 * exp 2 * (J : ℝ) := by positivity
  calc 4 * exp 2 * (J : ℝ) * exp (-2 * (J : ℝ)) * c
      ≤ 4 * exp 2 * (J : ℝ) * exp (-2 * (J : ℝ)) * 4 :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 16 * exp 2 * J * exp (-2 * (J : ℝ)) := by ring
    _ ≤ 16 * exp 2 * J * ε ^ 2 := mul_le_mul_of_nonneg_left hdecay hJ
    _ = (16 * exp 2 * J * ε) * ε := by ring
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hsmall hε
    _ = ε := one_mul ε

/-- The geometric threshold ladder `θ_ℓ = (1 / 2) * M ^ (-(11 * (k - ℓ)))` of Paper 4,
equation (6.1) (p. 24); uses `Nat.sub`, so values for `ℓ > k` clamp to `1 / 2`. -/
@[expose] def fineThreshold (M : ℝ) (k ℓ : ℕ) : ℝ :=
  1 / 2 * M ^ (-(11 * ((k - ℓ : ℕ) : ℤ)))

/-- At the top level `ℓ = k`, `fineThreshold M k k = 1 / 2`. -/
theorem fineThreshold_top (M : ℝ) (k : ℕ) : fineThreshold M k k = 1 / 2 := by
  simp only [fineThreshold, Nat.sub_self, Nat.cast_zero, mul_zero, neg_zero, zpow_zero, mul_one]

/-- `fineThreshold M k ℓ` is positive whenever `0 < M`. -/
theorem fineThreshold_pos {M : ℝ} (hM : 0 < M) (k ℓ : ℕ) : 0 < fineThreshold M k ℓ := by
  unfold fineThreshold
  positivity

/-- Adjacent threshold ratio (Paper 4, Section 6.2, p. 25): `M^11 * θ_{ℓ - 1} = θ_ℓ` for
`1 ≤ ℓ ≤ k`. -/
theorem fineThreshold_step {M : ℝ} (hM : M ≠ 0) {k ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) :
    M ^ 11 * fineThreshold M k (ℓ - 1) = fineThreshold M k ℓ := by
  unfold fineThreshold
  have hexp : (-(11 * ((k - (ℓ - 1) : ℕ) : ℤ))) = -(11 * ((k - ℓ : ℕ) : ℤ)) - 11 := by omega
  rw [hexp, zpow_sub₀ hM, zpow_ofNat]
  field_simp [pow_ne_zero 11 hM]

/-- Paper 4, Section 6.2 (p. 24; upstream: `Fine.eps_mul_le`): `ε * M^11 ≤ 2 * θ_ℓ` for
`ε = M^(-22 k)`, `1 ≤ k`, `1 ≤ M`, and any `ℓ : ℕ`. -/
theorem fineEps_mul_pow_eleven_le {M : ℝ} (hM : 1 ≤ M) {k ℓ : ℕ} (hk : 1 ≤ k) :
    M ^ (-(22 * k : ℤ)) * M ^ 11 ≤ 2 * fineThreshold M k ℓ := by
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le hM).ne'
  rw [fineThreshold, show 2 * (1 / 2 * M ^ (-(11 * ((k - ℓ : ℕ) : ℤ)))) =
    M ^ (-(11 * ((k - ℓ : ℕ) : ℤ))) by ring, ← zpow_natCast M 11, ← zpow_add₀ hM0]
  exact zpow_le_zpow_right₀ hM (by omega)

/-- Paper 4, Section 6.2 YES-instance margin (p. 25; upstream: `State.not_close`):
`M³ ε + θ_ℓ / M⁶ < (3 / 4) (θ_ℓ / M⁵)` for `ε = M^(-22 k)`, `2 < M`, `1 ≤ k`, and any `ℓ : ℕ`. -/
theorem fine_yes_margin_lt {M : ℝ} (hM : 2 < M) {k ℓ : ℕ} (hk : 1 ≤ k) :
    M ^ 3 * M ^ (-(22 * k : ℤ)) + fineThreshold M k ℓ / M ^ 6 <
      3 / 4 * (fineThreshold M k ℓ / M ^ 5) := by
  have hMpos : 0 < M := by linarith
  have hθpos : 0 < fineThreshold M k ℓ := fineThreshold_pos hMpos k ℓ
  have heps : M ^ (-(22 * k : ℤ)) * M ^ 11 ≤ 2 * fineThreshold M k ℓ :=
    fineEps_mul_pow_eleven_le (by linarith) hk
  have hterm1 : M ^ 3 * M ^ (-(22 * k : ℤ)) ≤ 2 * fineThreshold M k ℓ / M ^ 8 := by
    rw [le_div_iff₀ (pow_pos hMpos 8)]
    calc M ^ 3 * M ^ (-(22 * k : ℤ)) * M ^ 8
        = M ^ (-(22 * k : ℤ)) * M ^ 11 := by ring
      _ ≤ 2 * fineThreshold M k ℓ := heps
  have hcomb : 2 / M ^ 8 + 1 / M ^ 6 < 3 / 4 / M ^ 5 := by
    have hnum : (2 + M ^ 2) * 4 < 3 * M ^ 3 := by
      nlinarith [mul_pos (sub_pos.mpr hM) (show (0 : ℝ) < 3 * M ^ 2 + 2 * M + 4 by positivity)]
    have hden : 0 < 4 * M ^ 8 := by positivity
    rw [show 2 / M ^ 8 + 1 / M ^ 6 = ((2 + M ^ 2) * 4) / (4 * M ^ 8) by field_simp,
      show 3 / 4 / M ^ 5 = (3 * M ^ 3) / (4 * M ^ 8) by field_simp]
    exact div_lt_div_of_pos_right hnum hden
  calc M ^ 3 * M ^ (-(22 * k : ℤ)) + fineThreshold M k ℓ / M ^ 6
      ≤ 2 * fineThreshold M k ℓ / M ^ 8 + fineThreshold M k ℓ / M ^ 6 :=
        add_le_add hterm1 le_rfl
    _ = fineThreshold M k ℓ * (2 / M ^ 8 + 1 / M ^ 6) := by ring
    _ < fineThreshold M k ℓ * (3 / 4 / M ^ 5) := mul_lt_mul_of_pos_left hcomb hθpos
    _ = 3 / 4 * (fineThreshold M k ℓ / M ^ 5) := by ring

/-- Pure `ℕ` inequality matching the per-level estimate count of Paper 4, Theorem 6.3 (p. 25;
upstream: `Par.count_body`; no algorithm count is defined here): for `1 ≤ ℓ`, `3 ≤ n`, and `J ≤ n`,
`(2 M^(11(k - ℓ) + 9) + 1)(n² + 6) + ((2 J n⁴ + 1) · 2 + 2) ≤ 2 n² (2 M^(11(k - 1) + 9)) + 5 n⁵`. -/
theorem perLevel_estimates_le {M n k ℓ J : ℕ} (h1 : 1 ≤ ℓ) (hn : 3 ≤ n) (hJ : J ≤ n) :
    (2 * M ^ (11 * (k - ℓ) + 9) + 1) * (n ^ 2 + 6) + ((2 * J * (n * n) ^ 2 + 1) * 2 + 2) ≤
      2 * n ^ 2 * (2 * M ^ (11 * (k - 1) + 9)) + 5 * n ^ 5 := by
  have hpow : M ^ (11 * (k - ℓ) + 9) ≤ M ^ (11 * (k - 1) + 9) := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · rw [zero_pow (by omega), zero_pow (by omega)]
    · exact Nat.pow_le_pow_right hM (by omega)
  have hn2 : 9 ≤ n ^ 2 := by nlinarith
  have hn5 : 27 * n ^ 2 ≤ n ^ 5 := by
    have hn3 : 27 ≤ n ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    calc 27 * n ^ 2 ≤ n ^ 3 * n ^ 2 := Nat.mul_le_mul_right _ hn3
      _ = n ^ 5 := by ring
  have hJn : J * (n * n) ^ 2 ≤ n ^ 5 := by
    calc J * (n * n) ^ 2 ≤ n * (n * n) ^ 2 := Nat.mul_le_mul_right _ hJ
      _ = n ^ 5 := by ring
  have hX18 : M ^ (11 * (k - ℓ) + 9) * 18 ≤ n ^ 2 * (2 * M ^ (11 * (k - 1) + 9)) := by
    calc M ^ (11 * (k - ℓ) + 9) * 18 ≤ M ^ (11 * (k - 1) + 9) * 18 :=
          Nat.mul_le_mul_right _ hpow
      _ = 9 * (2 * M ^ (11 * (k - 1) + 9)) := by ring
      _ ≤ n ^ 2 * (2 * M ^ (11 * (k - 1) + 9)) := Nat.mul_le_mul_right _ hn2
  have hXn : M ^ (11 * (k - ℓ) + 9) * n ^ 2 ≤ M ^ (11 * (k - 1) + 9) * n ^ 2 :=
    Nat.mul_le_mul_right _ hpow
  generalize M ^ (11 * (k - ℓ) + 9) = X at *
  generalize M ^ (11 * (k - 1) + 9) = Y at *
  nlinarith

/-- Pure `ℕ` inequality matching the total estimate count of Paper 4, Theorem 6.3 (p. 25;
upstream: `Par.Fine.count_le`; no algorithm count is defined here):
`2 k (2 n² (2 M^(11(k - 1) + 9)) + 5 n⁵) ≤ M^(22 k)` whenever `2 ≤ M` and `n ≤ M`. -/
theorem total_estimates_le {M n k : ℕ} (hM : 2 ≤ M) (hn : n ≤ M) :
    2 * k * (2 * n ^ 2 * (2 * M ^ (11 * (k - 1) + 9)) + 5 * n ^ 5) ≤ M ^ (22 * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [mul_zero, zero_mul, zero_le]
  have h1 : 2 * n ^ 2 * (2 * M ^ (11 * (k - 1) + 9)) ≤ 4 * M ^ (11 * k) := by
    have hn2 : n ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hn 2
    have hexp : 2 + (11 * (k - 1) + 9) = 11 * k := by omega
    calc 2 * n ^ 2 * (2 * M ^ (11 * (k - 1) + 9))
        = 4 * (n ^ 2 * M ^ (11 * (k - 1) + 9)) := by ring
      _ ≤ 4 * (M ^ 2 * M ^ (11 * (k - 1) + 9)) := by gcongr
      _ = 4 * M ^ (11 * k) := by rw [← pow_add, hexp]
  have h2 : 5 * n ^ 5 ≤ 5 * M ^ (11 * k) := by
    have hn5 : n ^ 5 ≤ M ^ 5 := Nat.pow_le_pow_left hn 5
    have h5k : M ^ 5 ≤ M ^ (11 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h18 : 18 * k ≤ M ^ (11 * k) := by
    have hkM : k ≤ M ^ k := (Nat.lt_pow_self (by omega)).le
    have h10 : 18 ≤ M ^ (10 * k) :=
      (show 18 ≤ 2 ^ 10 by norm_num).trans
        ((Nat.pow_le_pow_left hM 10).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    calc 18 * k ≤ M ^ (10 * k) * M ^ k := Nat.mul_le_mul h10 hkM
      _ = M ^ (11 * k) := by rw [← pow_add, show 10 * k + k = 11 * k by omega]
  calc 2 * k * (2 * n ^ 2 * (2 * M ^ (11 * (k - 1) + 9)) + 5 * n ^ 5)
      ≤ 2 * k * (4 * M ^ (11 * k) + 5 * M ^ (11 * k)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)
    _ = 18 * k * M ^ (11 * k) := by ring
    _ ≤ M ^ (11 * k) * M ^ (11 * k) := Nat.mul_le_mul_right _ h18
    _ = M ^ (22 * k) := by rw [← pow_add, show 11 * k + 11 * k = 22 * k by omega]

end ParameterBudget

/-! ### Level descent -/

section LevelDescent

/-- Run a level-indexed descent transition `step : ℕ → State → Option State` for `m` steps starting
from level `ℓ` and state `s`, returning `none` if any intermediate step terminates. -/
@[expose] def descentRun {State : Type*} (step : ℕ → State → Option State) :
    ℕ → ℕ → State → Option State
  | _, 0, s => some s
  | ℓ, m + 1, s => (step ℓ s).bind (descentRun step (ℓ - 1) m)

/-- Generic level-descent termination for `descentRun` (a step toward Paper 4, Theorem 6.3(b),
p. 26): start from level `ℓ ≥ 1` with `θ ℓ ≤ adv s`. If every step from a level `j ≥ 2` that fires
preserves `θ (j - 1) ≤ adv`, and no step fires from level `1` while `θ 1 ≤ adv`, then within
`m < ℓ` steps `descentRun` reaches a state `t` with `step (ℓ - m) t = none`. -/
theorem descentRun_terminates {State : Type*} (adv : State → ℝ) (θ : ℕ → ℝ)
    (step : ℕ → State → Option State)
    (hstep : ∀ j s s', 2 ≤ j → θ j ≤ adv s → step j s = some s' → θ (j - 1) ≤ adv s')
    (hbase : ∀ s s', θ 1 ≤ adv s → step 1 s ≠ some s') :
    ∀ ℓ s, 1 ≤ ℓ → θ ℓ ≤ adv s →
      ∃ m < ℓ, ∃ t, descentRun step ℓ m s = some t ∧ step (ℓ - m) t = none := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro _ h0
    omega
  | succ ℓ ih =>
    intro s _ hadv
    cases h : step (ℓ + 1) s with
    | none =>
      exact ⟨0, Nat.succ_pos ℓ, s, rfl, by simpa only [Nat.sub_zero] using h⟩
    | some s' =>
      cases ℓ with
      | zero => exact absurd h (hbase s s' hadv)
      | succ ℓ' =>
        have hadv' : θ (ℓ' + 1) ≤ adv s' := hstep (ℓ' + 2) s s' (by omega) hadv h
        obtain ⟨m, hm, t, hreach, hstop⟩ := ih s' (Nat.succ_pos ℓ') hadv'
        refine ⟨m + 1, Nat.succ_lt_succ hm, t, ?_, ?_⟩
        · simpa only [descentRun, h, Option.bind_some, Nat.add_sub_cancel] using hreach
        · simpa only [show ℓ' + 2 - (m + 1) = ℓ' + 1 - m by omega] using hstop

end LevelDescent

/-! ### Concrete non-vacuity witnesses -/

-- Witness 1: `probeSet` on `Fin 2 × Fin 2` with `J = 2`.
private example :
    (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ probeSet (ι := Fin 2) (κ := Fin 2) 2 ∧
    (probeSet (ι := Fin 2) (κ := Fin 2) 2).card ≤ 65 ∧
    ((((1 : ℕ) : ℝ) / (2 * (2 : ℕ))) • unitMat ((0 : Fin 2), (0 : Fin 2)) (0, 1)) ∈
      probeSet (ι := Fin 2) (κ := Fin 2) 2 := by
  refine ⟨zero_mem_probeSet 2, ?_, pos_smul_unitMat_mem_probeSet (by decide) _ _⟩
  exact (card_probeSet_le (ι := Fin 2) (κ := Fin 2) 2).trans_eq (by decide)

-- Witness 2: Section 6.2 parameter budget at `M = 64, n = 64, k = 1, ℓ = 1`.
private example :
    fineThreshold 64 1 1 = 1 / 2 ∧
    (64 : ℝ) ^ 3 * (64 : ℝ) ^ (-(22 * 1 : ℤ)) + fineThreshold 64 1 1 / 64 ^ 6 <
      3 / 4 * (fineThreshold 64 1 1 / 64 ^ 5) ∧
    2 * 1 * (2 * 64 ^ 2 * (2 * 64 ^ (11 * (1 - 1) + 9)) + 5 * 64 ^ 5) ≤ 64 ^ (22 * 1) :=
  ⟨fineThreshold_top 64 1,
    fine_yes_margin_lt (by norm_num) le_rfl,
    total_estimates_le (by omega) le_rfl⟩

-- Witness 3: probe separation on `Matrix (Fin 1) (Fin 1) ℝ` with `aG = 0` and
-- `aU x = (xᵀ * x).trace`.
private example :
    ∃ x ∈ probeSet (ι := Fin 1) (κ := Fin 1) 1,
      (1 / 100 : ℝ) < |(0 : ℝ) - (xᵀ * x).trace| := by
  let aG : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun _ => 0
  let aU : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun x => (xᵀ * x).trace
  have hB0 : ∀ Δ : Matrix (Fin 1) (Fin 1) ℝ, Δ.PosSemidef →
      |Δ.trace - (0 : Matrix (Fin 1) (Fin 1) ℝ).trace -
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) * Δ).trace| ≤ 0 * Δ.trace ^ 2 := fun Δ _ => by simp
  have hfunU (u : Matrix (Fin 1) (Fin 1) ℝ) :
      (fun t : ℝ => aU (t • u)) = fun t => t ^ 2 * (uᵀ * u).trace := by
    funext t
    simp only [aU, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq,
      Matrix.trace_smul, smul_eq_mul]
  have hderivDiff (u : Matrix (Fin 1) (Fin 1) ℝ) :
      1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • u)) 0 = -(uᵀ * u).trace := by
    have h41 := half_second_deriv_eq_trace_of_firstOrderExpansion (B := Matrix.trace)
      (Θ := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (C := 0) (κ_val := 1) (a := aU) zero_le_one hB0
      (fun x => by simp only [aU, one_smul])
      ((contDiff_id.pow 2).mul contDiff_const |> (hfunU u ▸ ·))
    rw [show (fun t : ℝ => (aG - aU) (t • u)) = fun t => -aU (t • u) from
      funext fun t => by simp only [Pi.sub_apply, aG, zero_sub], iteratedDeriv_fun_neg, mul_neg]
    simpa only [one_mul, Matrix.one_mul] using congrArg Neg.neg h41
  let E : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := -(1 : Matrix _ _ _)
  have hquad (u : Matrix (Fin 1) (Fin 1) ℝ) :
      1 / 2 * iteratedDeriv 2 (fun t : ℝ => (aG - aU) (t • u)) 0 =
        Function.uncurry u ⬝ᵥ E *ᵥ Function.uncurry u := by
    rw [hderivDiff u, trace_transpose_mul_self_eq_dotProduct]
    simp [E, dotProduct, Matrix.mulVec, Matrix.one_apply]
  refine exists_probeSet_gap_of_definite_and_flat
    (B := Matrix.trace) (Θ := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (C_B := 0) (κ_val := 1) (τ := 1)
    (ε := 0) (δ := 1 / 100) (ηG := 0) (ηDiff := 0) (aG := aG) (aU := aU) (E := E) (J := 1)
    (v := (1 : Matrix (Fin 1) (Fin 1) ℝ)) zero_le_one hB0
    (Or.inl (by simp only [one_smul, le_rfl])) (fun x => by simp only [aU, one_smul])
    hquad (by simp) contDiffAt_const
    ((contDiff_id.pow 2).mul contDiff_const |> (hfunU 1 ▸ ·)) (fun _ _ => by simp [aG])
    (fun b hb _ => by
      rw [show (fun t : ℝ => aG (t • (1 : Matrix (Fin 1) (Fin 1) ℝ))) = 0 from rfl,
        iteratedDeriv_const_zero]
      simp only [mul_zero, abs_zero]
      positivity)
    (fun p q b _ hb => by
      have h1 := hb 1 (by decide)
      obtain rfl : p = (0, 0) := Subsingleton.elim _ _
      obtain rfl : q = (0, 0) := Subsingleton.elim _ _
      rw [hderivDiff]
      simp only [aG, aU, Pi.sub_apply, unitMat, ↓reduceIte, zero_sub, abs_neg, Matrix.trace,
        Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul, and_self, Nat.cast_one] at h1 ⊢
      norm_num at h1 ⊢
      linarith)
    (by
      simp only [Fintype.card_fin, Nat.cast_one]
      norm_num)

end Cslib.ForMathlib.ProbabilityTheory.FineExploration
