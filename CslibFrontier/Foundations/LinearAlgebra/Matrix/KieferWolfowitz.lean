/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.GramLeverage
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import CslibFrontier.Foundations.Analysis.Convex.JohnEllipsoid
import CslibFrontier.Foundations.Data.Finset.Holder
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IsotropicPosition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDefCalculus
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kiefer–Wolfowitz Equivalence Theorem and Polar John Ellipsoid Duality

This module builds on `CslibFrontier.Foundations.LinearAlgebra.Matrix.GramLeverage`,
`CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDefCalculus`, and
`CslibFrontier.Foundations.Analysis.Convex.JohnEllipsoid` to formalize Kiefer–Wolfowitz duality
over arbitrary finite coordinate types `ι`:

* Cauchy–Binet `log det` convexity (`Cslib.ForMathlib.Matrix.convexOn_log_det_gramMatrix_exp`);
* the 4-way Kiefer–Wolfowitz equivalence theorem (Kiefer and Wolfowitz, 1960, Theorem 1)
  (`Cslib.ForMathlib.Matrix.kieferWolfowitz_tfae`), derived from
  `Cslib.ForMathlib.Matrix.exists_johnProb_leverageScore_le`;
* exact Frank–Wolfe rank-one determinant-gain steps
  (`Cslib.ForMathlib.Matrix.kieferWolfowitz_frankWolfe_det_gain`), complementary slackness, optimal
  Gram-matrix uniqueness, and sharp Carathéodory support reduction `≤ d(d+1)/2`
  (`Cslib.ForMathlib.Matrix.exists_kieferWolfowitz_card_support_le`);
* weak, strong, and quantitative `(1 + ε)` approximate duality & `ℓ₁` complementary slackness, plus
  the polar minimum-volume enclosing Löwner–John ellipsoid with Carathéodory sparse contact support
  (`Cslib.ForMathlib.Matrix.exists_john_ellipsoid`, dual to
  `Cslib.ForMathlib.Matrix.exists_johnEllipsoid_symm`);
* weight-free `L²(w)` correlation and constructive Gordan dual certificates for strict sign
  representation (`Cslib.ForMathlib.Matrix.exists_unit_bounded_corr_of_strictSignRep`,
  `Cslib.ForMathlib.Matrix.gordanDualWeight_cert`).

## Main definitions

* `Cslib.ForMathlib.Matrix.designSimplex`: the probability simplex
  `{w : X → ℝ | (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1}`.
* `Cslib.ForMathlib.Matrix.gordanDualWeight`: constructive Gordan dual weight
  `w x * (1 - f x * (v x ⬝ᵥ projCoeff))` induced by a leverage-bounded measure.

## Main results

* `Cslib.ForMathlib.Matrix.convexOn_log_det_gramMatrix_exp`.
* `Cslib.ForMathlib.Matrix.kieferWolfowitz_frankWolfe_det_gain`,
  `Cslib.ForMathlib.Matrix.exists_kieferWolfowitz`,
  `Cslib.ForMathlib.Matrix.kieferWolfowitz_tfae`,
  `Cslib.ForMathlib.Matrix.kieferWolfowitz_compl_slackness`,
  `Cslib.ForMathlib.Matrix.kieferWolfowitz_cov_unique`,
  `Cslib.ForMathlib.Matrix.exists_kieferWolfowitz_card_support_le`.
* `Cslib.ForMathlib.Matrix.kieferWolfowitz_weak_duality`,
  `Cslib.ForMathlib.Matrix.kieferWolfowitz_strong_duality`,
  `Cslib.ForMathlib.Matrix.exists_john_ellipsoid`,
  `Cslib.ForMathlib.Matrix.kieferWolfowitz_approx_duality`,
  `Cslib.ForMathlib.Matrix.kieferWolfowitz_approx_compl_slackness`.
* `Cslib.ForMathlib.Matrix.exists_unit_bounded_corr_of_strictSignRep`,
  `Cslib.ForMathlib.Matrix.gordanDualWeight_cert`.
-/

open Finset Matrix
open scoped BigOperators

public section

namespace Cslib.ForMathlib.Matrix

/-- Probability simplex of finite experimental design weights on `X`. -/
@[expose] def designSimplex (X : Type*) [Fintype X] : Set (X → ℝ) :=
  {w | (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1}

theorem convex_designSimplex (X : Type*) [Fintype X] : Convex ℝ (designSimplex X) := by
  intro w₁ ⟨h1, s1⟩ w₂ ⟨h2, s2⟩ a b ha hb hab
  refine ⟨fun x => add_nonneg (mul_nonneg ha (h1 x)) (mul_nonneg hb (h2 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    s1, s2, mul_one, hab]

section GramMatrix

variable {X ι : Type*} [Fintype X]

/-- Weighted Hölder step showing `log (∑ c_s exp (a ℓ₁ + b ℓ₂)) ≤ a log S₁ + b log S₂`. -/
private theorem log_sum_exp_convex_step {S : Type*} [Fintype S] (c l₁ l₂ : S → ℝ)
    (hc : ∀ s, 0 ≤ c s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : 0 < ∑ s, c s * Real.exp (l₁ s)) (h2 : 0 < ∑ s, c s * Real.exp (l₂ s))
    (h12 : 0 < ∑ s, c s * Real.exp (a * l₁ s + b * l₂ s)) :
    Real.log (∑ s, c s * Real.exp (a * l₁ s + b * l₂ s)) ≤
      a * Real.log (∑ s, c s * Real.exp (l₁ s)) + b * Real.log (∑ s, c s * Real.exp (l₂ s)) := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb'
  · simp [show a = 1 by linarith]
  have hlog := Real.log_le_log h12 <|
    (Finset.sum_congr rfl fun s _ => by
      rw [Real.mul_rpow (hc s) (Real.exp_pos _).le, Real.mul_rpow (hc s) (Real.exp_pos _).le,
        ← Real.exp_mul, ← Real.exp_mul, mul_mul_mul_comm,
        ← Real.rpow_add_of_nonneg (hc s) ha hb, hab, Real.rpow_one, ← Real.exp_add,
        mul_comm a, mul_comm b]).le.trans
      (Finset.sum_rpow_mul_rpow_le univ (fun s _ => mul_nonneg (hc s) (Real.exp_pos _).le)
        (fun s _ => mul_nonneg (hc s) (Real.exp_pos _).le) ha' hb' hab)
  rwa [Real.log_mul (Real.rpow_pos_of_pos h1 a).ne' (Real.rpow_pos_of_pos h2 b).ne',
    Real.log_rpow h1, Real.log_rpow h2] at hlog

/-- Convexity of `u ↦ log det (gramMatrix v (fun x => exp (u x)))` via Cauchy–Binet
(`Matrix.det_mul_eq_sum_powersetCard_of_equiv`) and weighted AM–GM. -/
theorem convexOn_log_det_gramMatrix_exp [Fintype ι] [DecidableEq ι] (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) :
    ConvexOn ℝ Set.univ (fun u : X → ℝ =>
      Real.log (gramMatrix v (fun x => Real.exp (u x))).det) := by
  classical
  let eι := Fintype.equivFin ι
  let eX := Fintype.equivFin X
  let c : Set.powersetCard (Fin (Fintype.card X)) (Fintype.card ι) → ℝ := fun s =>
    (Matrix.of fun (i j : ι) =>
      v (eX.symm (Set.powersetCard.ofFinEmbEquiv.symm s (eι i))) j).det ^ 2
  let ℓ : Set.powersetCard (Fin (Fintype.card X)) (Fintype.card ι) → (X → ℝ) → ℝ := fun s u =>
    ∑ i : ι, u (eX.symm (Set.powersetCard.ofFinEmbEquiv.symm s (eι i)))
  have hcb : ∀ u : X → ℝ, (gramMatrix v (fun x => Real.exp (u x))).det =
      ∑ s, c s * Real.exp (ℓ s u) := fun u => by
    let A : Matrix ι (Fin (Fintype.card X)) ℝ :=
      of fun i k => Real.exp (u (eX.symm k) / 2) * v (eX.symm k) i
    have hAAt : gramMatrix v (fun x => Real.exp (u x)) = A * Aᵀ := by
      ext i j
      simp only [gramMatrix_apply, Matrix.mul_apply, transpose_apply, A, of_apply]
      exact (Fintype.sum_equiv eX.symm _ _ fun k => by
        rw [mul_mul_mul_comm, ← Real.exp_add, add_halves, mul_assoc]).symm
    rw [hAAt, det_mul_eq_sum_powersetCard_of_equiv eι A Aᵀ]
    refine Finset.sum_congr rfl fun s _ => ?_
    set f : ι → Fin (Fintype.card X) := Set.powersetCard.ofFinEmbEquiv.symm s ∘ eι
    rw [show (A.submatrix id f).det = (Aᵀ.submatrix f id).det from (det_transpose _).symm, ← sq,
      show Aᵀ.submatrix f id = diagonal (fun i => Real.exp (u (eX.symm (f i)) / 2)) *
        of (fun i j => v (eX.symm (f i)) j) from Matrix.ext fun i j => by simp [A, diagonal_mul],
      det_mul, det_diagonal, mul_pow, ← Finset.prod_pow, mul_comm, Real.exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by
      rw [sq, ← Real.exp_add, add_halves]
      rfl
  have hdet_pos : ∀ u : X → ℝ, 0 < ∑ s, c s * Real.exp (ℓ s u) := fun u =>
    hcb u ▸ (gramMatrix_posDef_of_spanning v (fun _ => Real.exp_pos _) hv).det_pos
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab => ?_⟩
  have hlin : ∀ s, ℓ s (a • u₁ + b • u₂) = a * ℓ s u₁ + b * ℓ s u₂ := fun s => by
    simp only [ℓ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have h12 := hdet_pos (a • u₁ + b • u₂)
  simp only [hcb, hlin, smul_eq_mul] at h12 ⊢
  exact log_sum_exp_convex_step c (fun s => ℓ s u₁) (fun s => ℓ s u₂)
    (fun _ => sq_nonneg _) ha hb hab (hdet_pos u₁) (hdet_pos u₂) h12

end GramMatrix

section KieferWolfowitz

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

private lemma inv_smul_posDef {G : Matrix ι ι ℝ} (hG : G.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • G)⁻¹ = c⁻¹ • G⁻¹ :=
  inv_eq_right_inv <| by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_smul,
      mul_nonsing_inv _ hG.det_pos.ne'.isUnit]

private lemma sum_mul_le_of_designSimplex {w : X → ℝ} (hw : w ∈ designSimplex X) {f : X → ℝ}
    {C : ℝ} (hf : ∀ x, f x ≤ C) : ∑ x, w x * f x ≤ C :=
  (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) (hw.1 x)).trans_eq
    (by rw [← Finset.sum_mul, hw.2, one_mul])

private lemma single_mem_designSimplex [DecidableEq X] (k : X) :
    Pi.single k (1 : ℝ) ∈ designSimplex X :=
  ⟨Pi.single_nonneg.mpr zero_le_one, by simp⟩

/-- **Exact Frank–Wolfe rank-one determinant update** (Kiefer–Wolfowitz / Atwood step):
for `d = |ι| ≥ 2` and `q = v k ⬝ᵥ G⁻¹ v k > d`, stepping with `α = (q - d) / (d * (q - 1))`
gives `(gramMatrix v w').det = G.det * (q / d) * ((d - 1) * q / (d * (q - 1))) ^ (d - 1) > G.det`.
-/
theorem kieferWolfowitz_frankWolfe_det_gain [DecidableEq X] (v : X → ι → ℝ) {w : X → ℝ}
    (hw : w ∈ designSimplex X) (hG : (gramMatrix v w).PosDef) (k : X)
    (hd : 2 ≤ Fintype.card ι)
    (hq : (Fintype.card ι : ℝ) < v k ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v k)) :
    let d : ℝ := Fintype.card ι
    let q : ℝ := v k ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v k)
    let α : ℝ := (q - d) / (d * (q - 1))
    let w' : X → ℝ := (1 - α) • w + α • Pi.single k 1
    w' ∈ designSimplex X ∧ (gramMatrix v w').PosDef ∧
      (gramMatrix v w').det =
        (gramMatrix v w).det * (q / d) * (((d - 1) * q) / (d * (q - 1))) ^ (Fintype.card ι - 1) ∧
      (gramMatrix v w).det < (gramMatrix v w').det := by
  intro d q α w'
  have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hdm1 : 0 < d - 1 := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hqpos : 0 < q := by linarith
  have hα0 : 0 < α := div_pos (by linarith) (by positivity)
  have h1mα_eq : 1 - α = (d - 1) * q / (d * (q - 1)) := by
    dsimp only [α]
    field_simp
    ring
  have h1mα : 0 < 1 - α := h1mα_eq ▸ by positivity
  have hcov : gramMatrix v w' = (1 - α) • gramMatrix v w + α • vecMulVec (v k) (v k) := by
    rw [gramMatrix_add, gramMatrix_smul, gramMatrix_smul, gramMatrix_single, smul_smul, mul_one]
  have hdet_eq : (gramMatrix v w').det =
      (gramMatrix v w).det * (q / d) * (((d - 1) * q) / (d * (q - 1))) ^ (Fintype.card ι - 1) := by
    rw [hcov, Cslib.ForMathlib.Matrix.det_add_smul_vecMulVec (hG.smul h1mα).det_pos.ne'.isUnit,
      det_smul, inv_smul_posDef hG h1mα, smul_mulVec, dotProduct_smul, smul_eq_mul, h1mα_eq]
    conv_lhs => rw [show Fintype.card ι = (Fintype.card ι - 1) + 1 by omega, pow_succ']
    have hfac : ((d - 1) * q / (d * (q - 1))) *
        (1 + α * (((d - 1) * q / (d * (q - 1)))⁻¹ * q)) = q / d := by
      dsimp only [α]
      field_simp
      ring
    linear_combination (gramMatrix v w).det * (((d - 1) * q) / (d * (q - 1))) ^ (Fintype.card ι - 1)
      * hfac
  have hgain : 1 < (q / d) * (((d - 1) * q) / (d * (q - 1))) ^ (Fintype.card ι - 1) :=
    (Real.log_pos_iff (by positivity)).mp <| by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_sub (by omega),
        Nat.cast_one]
      have h1 : -Real.log (q / d) < d / q - 1 := by
        rw [← Real.log_inv, inv_div]
        exact Real.log_lt_sub_one_of_pos (by positivity) fun h => by
          rw [div_eq_one_iff_eq hqpos.ne'] at h
          linarith
      have h2 : -Real.log (((d - 1) * q) / (d * (q - 1))) ≤ d * (q - 1) / ((d - 1) * q) - 1 := by
        rw [← Real.log_inv, inv_div]
        exact Real.log_le_sub_one_of_pos (by positivity)
      have hsum0 : (d / q - 1) + (d - 1) * (d * (q - 1) / ((d - 1) * q) - 1) = 0 := by
        field_simp
        ring
      change 0 < Real.log (q / d) + (d - 1) * Real.log (((d - 1) * q) / (d * (q - 1)))
      nlinarith
  refine ⟨convex_designSimplex X hw (single_mem_designSimplex k) h1mα.le hα0.le
      (sub_add_cancel 1 α),
    hcov ▸ (hG.smul h1mα).add_posSemidef (by
      simpa only [star_trivial] using (posSemidef_vecMulVec_self_star (v k)).smul hα0.le),
    hdet_eq, by
      rw [hdet_eq, mul_assoc]
      exact lt_mul_of_one_lt_right hG.det_pos hgain⟩

/-- Uniform dispersion bound `≤ c * |ι|` implies `(gramMatrix v w').det ≤ c ^ |ι| * G.det`. -/
private theorem det_le_of_quadForm_le (v : X → ι → ℝ) {w : X → ℝ}
    (hG : (gramMatrix v w).PosDef) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ c * Fintype.card ι)
    {w' : X → ℝ} (hw' : w' ∈ designSimplex X) :
    (gramMatrix v w').det ≤ c ^ Fintype.card ι * (gramMatrix v w).det := by
  rcases (gramMatrix_posSemidef v hw'.1).det_nonneg.eq_or_lt with h0 | hpos
  · exact h0.symm.trans_le (by positivity [hG.det_pos])
  · have hG' := (gramMatrix_posSemidef v hw'.1).posDef_iff_det_ne_zero.mpr hpos.ne'
    have hM := hG.smul hc
    have hlog := hM.log_det_sub_log_det_le_trace hG'
    rw [inv_smul_posDef hG hc, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      trace_mul_gramMatrix] at hlog
    have htr : c⁻¹ * ∑ x, w' x * (v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x)) ≤ Fintype.card ι :=
      (inv_mul_le_iff₀ hc).mpr (sum_mul_le_of_designSimplex hw' hbound)
    have hle := (Real.log_le_log_iff hG'.det_pos hM.det_pos).mp (by linarith)
    rwa [det_smul] at hle

/-- Existence of a D-optimal probability weight on `designSimplex X` for spanning vectors `v`,
lifted from `Cslib.ForMathlib.Matrix.exists_johnProb_leverageScore_le` (`JohnEllipsoid.lean`) to
`[Fintype ι]`. -/
theorem exists_kieferWolfowitz [Nonempty X] (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) :
    ∃ w ∈ designSimplex X, (gramMatrix v w).PosDef ∧
      ∀ w' ∈ designSimplex X, (gramMatrix v w').det ≤ (gramMatrix v w).det := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hm : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    exact ⟨fun _ => (Fintype.card X : ℝ)⁻¹,
      ⟨fun _ => inv_nonneg.mpr hm.le, by simp [hm.ne']⟩,
      gramMatrix_posDef_of_spanning v (fun _ => inv_pos.mpr hm) hv,
      fun _ _ => by simp only [Matrix.det_isEmpty, le_refl]⟩
  · let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let v' : X → Fin (Fintype.card ι) → ℝ := fun x => v x ∘ e.symm
    have hv' : ∀ u' : Fin (Fintype.card ι) → ℝ, (∀ x, v' x ⬝ᵥ u' = 0) → u' = 0 := fun u' hu' => by
      have hu := hv (u' ∘ e) fun x => (dotProduct_comp_equiv_symm (v x) u' e.symm).trans (hu' x)
      funext a
      simpa only [Function.comp_apply, e.apply_symm_apply, Pi.zero_apply] using
        congrFun hu (e.symm a)
    obtain ⟨w, hw0, hw1, hG', hlev', _⟩ :=
      exists_johnProb_leverageScore_le Fintype.card_pos v' hv'
    have hsub : gramMatrix v' w = (gramMatrix v w).submatrix e.symm e.symm := by
      ext a b
      simp only [gramMatrix_apply, submatrix_apply, v', Function.comp_apply]
    have hG : (gramMatrix v w).PosDef := by
      simpa only [hsub, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] using
        hG'.submatrix e.injective
    have hlev : ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ 1 * Fintype.card ι := fun x => by
      rw [one_mul, show v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) = leverageScore v' w x by
        rw [leverageScore, hsub, inv_submatrix_equiv, submatrix_mulVec_equiv,
          show v' x ∘ e.symm.symm = v x from funext fun i => by simp [v'],
          comp_equiv_dotProduct_comp_equiv]]
      exact hlev' x
    exact ⟨w, ⟨hw0, hw1⟩, hG, fun w' hw' => by
      simpa only [one_pow, one_mul] using det_le_of_quadForm_le v hG one_pos hlev hw'⟩

/-- Every positive definite simplex Gram matrix has some point with dispersion at least `|ι|`. -/
theorem exists_card_le_quadForm_inv (v : X → ι → ℝ) {w : X → ℝ}
    (hw : w ∈ designSimplex X) (hG : (gramMatrix v w).PosDef) :
    ∃ x : X, (Fintype.card ι : ℝ) ≤ v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) := by
  by_contra! h
  obtain ⟨x₀, hx₀_mem, hx₀⟩ := Finset.exists_pos_of_sum_pos (hw.2.symm ▸ zero_lt_one)
  have hlt : ∑ x, weightedLeverage v w x < ∑ x, w x * (Fintype.card ι : ℝ) :=
    Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (h x).le (hw.1 x))
      ⟨x₀, hx₀_mem, mul_lt_mul_of_pos_left (h x₀) hx₀⟩
  rw [sum_weightedLeverage_eq_card v hG.det_pos.ne'.isUnit, ← Finset.sum_mul, hw.2, one_mul] at hlt
  exact hlt.false

/-- Helper: D-optimality in `log det` implies the uniform dispersion bound `v x ⬝ᵥ G⁻¹ v x ≤ |ι|`.
-/
private theorem quadForm_le_card_of_log_det_max (v : X → ι → ℝ) {w : X → ℝ}
    (hw : w ∈ designSimplex X) (hG : (gramMatrix v w).PosDef)
    (hopt : ∀ w' ∈ designSimplex X, (gramMatrix v w').PosDef →
      Real.log (gramMatrix v w').det ≤ Real.log (gramMatrix v w).det) (x : X) :
    v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ Fintype.card ι := by
  classical
  by_contra! hq
  rcases Nat.lt_trichotomy (Fintype.card ι) 1 with h0 | h1 | h2
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp [dotProduct] at hq
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp h1
    let _ : Unique ι := ⟨⟨i₀⟩, hi₀⟩
    set G := gramMatrix v w
    have hG0 : 0 < G default default := by simpa only [Matrix.det_unique] using hG.det_pos
    have hinv0 : G⁻¹ default default = (G default default)⁻¹ := eq_inv_of_mul_eq_one_right <| by
      simpa only [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] using
        congrFun (congrFun (mul_nonsing_inv G hG.det_pos.ne'.isUnit) default) default
    have hvgt : G default default < (v x default) ^ 2 := by
      simp only [h1, Nat.cast_one, dotProduct, mulVec, Fintype.sum_unique, hinv0] at hq
      exact (one_lt_div hG0).mp (by rwa [show v x default * ((G default default)⁻¹ * v x default) =
        (v x default) ^ 2 / G default default by ring] at hq)
    have hdet' : (gramMatrix v (Pi.single x (1 : ℝ))).det = (v x default) ^ 2 := by
      simp [gramMatrix_single, Matrix.det_unique, vecMulVec_apply, sq]
    have hG'pd : (gramMatrix v (Pi.single x (1 : ℝ))).PosDef :=
      (gramMatrix_posSemidef v (single_mem_designSimplex x).1).posDef_iff_det_ne_zero.mpr
        (hdet'.symm ▸ (hG0.trans hvgt).ne')
    have hle := (Real.log_le_log_iff hG'pd.det_pos hG.det_pos).mp
      (hopt _ (single_mem_designSimplex x) hG'pd)
    rw [hdet', Matrix.det_unique] at hle
    exact hvgt.not_ge hle
  · obtain ⟨hw', hG'pd, _, hgt⟩ :=
      kieferWolfowitz_frankWolfe_det_gain v hw hG x (by omega) hq
    linarith [Real.log_lt_log hG.det_pos hgt, hopt _ hw' hG'pd]

/-- **Kiefer–Wolfowitz Equivalence Theorem** (Kiefer and Wolfowitz, 1960, Theorem 1):
for a spanning finite family `v : X → ι → ℝ` and a probability weight `w ∈ designSimplex X`
with positive definite Gram matrix `G = gramMatrix v w`, the following are equivalent:
1. **D-optimality (`det`):** `G.det` maximizes `(gramMatrix v w').det` over `w' ∈ designSimplex X`.
2. **D-optimality (`log det`):** `log G.det` maximizes `log (gramMatrix v w').det` over all
   `w' ∈ designSimplex X` with `(gramMatrix v w').PosDef`.
3. **Uniform dispersion bound:** `v x ⬝ᵥ G⁻¹ v x ≤ |ι|` for all `x : X`.
4. **G-optimality (minimax dispersion):** `max_x v x ⬝ᵥ G⁻¹ v x` minimizes
   `max_x v x ⬝ᵥ (gramMatrix v w')⁻¹ v x` over all `w' ∈ designSimplex X` with positive definite
   Gram matrix. -/
theorem kieferWolfowitz_tfae [Nonempty X] (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0)
    {w : X → ℝ} (hw : w ∈ designSimplex X) (hG : (gramMatrix v w).PosDef) :
    List.TFAE [
      ∀ w' ∈ designSimplex X, (gramMatrix v w').det ≤ (gramMatrix v w).det,
      ∀ w' ∈ designSimplex X, (gramMatrix v w').PosDef →
        Real.log (gramMatrix v w').det ≤ Real.log (gramMatrix v w).det,
      ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ Fintype.card ι,
      ∀ w' ∈ designSimplex X, (gramMatrix v w').PosDef →
        univ.sup' univ_nonempty (fun x => v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x)) ≤
          univ.sup' univ_nonempty (fun x => v x ⬝ᵥ ((gramMatrix v w')⁻¹ *ᵥ v x))
    ] := by
  tfae_have 1 → 2 := fun h w' hw' hG' => Real.log_le_log hG'.det_pos (h w' hw')
  tfae_have 2 → 3 := fun h x => quadForm_le_card_of_log_det_max v hw hG h x
  tfae_have 3 → 1 := fun h _ hw' => by
    simpa only [one_pow, one_mul] using
      det_le_of_quadForm_le v hG one_pos (fun x => by simpa only [one_mul] using h x) hw'
  tfae_have 3 → 4 := fun h w' hw' hG' => by
    obtain ⟨x', hx'⟩ := exists_card_le_quadForm_inv v hw' hG'
    exact (Finset.sup'_le _ _ fun x _ => h x).trans
      (hx'.trans (Finset.le_sup' (fun x => v x ⬝ᵥ ((gramMatrix v w')⁻¹ *ᵥ v x)) (mem_univ x')))
  tfae_have 4 → 3 := fun h x => by
    obtain ⟨wopt, hwopt, hGopt, hmax⟩ := exists_kieferWolfowitz v hv
    exact (Finset.le_sup' (f := fun y => v y ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v y)) (mem_univ x)).trans <|
      (h wopt hwopt hGopt).trans <| Finset.sup'_le _ _ fun y _ =>
        quadForm_le_card_of_log_det_max v hwopt hGopt
          (fun w' hw' hG' => Real.log_le_log hG'.det_pos (hmax w' hw')) y
  tfae_finish

/-- **Complementary slackness** for Kiefer–Wolfowitz optimal weights: every support point `x`
with `w x > 0` attains exact dispersion `v x ⬝ᵥ G⁻¹ v x = |ι|`. -/
theorem kieferWolfowitz_compl_slackness (v : X → ι → ℝ) {w : X → ℝ}
    (hw : w ∈ designSimplex X) (hG : (gramMatrix v w).PosDef)
    (hkw : ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ Fintype.card ι)
    {x : X} (hx : 0 < w x) :
    v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) = Fintype.card ι := by
  have hsum : ∑ y, w y * ((Fintype.card ι : ℝ) - v y ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v y)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul]
    rw [show ∑ y, w y * (v y ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v y)) = Fintype.card ι from
      sum_weightedLeverage_eq_card v hG.det_pos.ne'.isUnit, sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
    mul_nonneg (hw.1 y) (sub_nonneg.mpr (hkw y))).mp hsum x (mem_univ x)
  rcases mul_eq_zero.mp hterm with h0 | h1 <;> linarith

/-- **Uniqueness of the optimal Gram matrix**: any two D-optimal probability weights induce
the exact same weighted Gram matrix `gramMatrix v w₁ = gramMatrix v w₂`. -/
theorem kieferWolfowitz_cov_unique (v : X → ι → ℝ) {w₁ w₂ : X → ℝ}
    (hw₁ : w₁ ∈ designSimplex X) (hw₂ : w₂ ∈ designSimplex X)
    (hG₁ : (gramMatrix v w₁).PosDef) (hG₂ : (gramMatrix v w₂).PosDef)
    (hopt₁ : ∀ w' ∈ designSimplex X, (gramMatrix v w').det ≤ (gramMatrix v w₁).det)
    (hopt₂ : ∀ w' ∈ designSimplex X, (gramMatrix v w').det ≤ (gramMatrix v w₂).det) :
    gramMatrix v w₁ = gramMatrix v w₂ := by
  have hdet_eq : (gramMatrix v w₁).det = (gramMatrix v w₂).det :=
    le_antisymm (hopt₂ w₁ hw₁) (hopt₁ w₂ hw₂)
  set wm : X → ℝ := (2⁻¹ : ℝ) • w₁ + (2⁻¹ : ℝ) • w₂
  have hcovm : gramMatrix v wm =
      (2⁻¹ : ℝ) • gramMatrix v w₁ + (2⁻¹ : ℝ) • gramMatrix v w₂ := by
    rw [gramMatrix_add, gramMatrix_smul, gramMatrix_smul]
  have hGm : (gramMatrix v wm).PosDef :=
    hcovm ▸ hG₁.convex_combo hG₂ (by norm_num) (by norm_num) (by norm_num)
  have hle : Real.log (gramMatrix v wm).det ≤ Real.log (gramMatrix v w₁).det :=
    Real.log_le_log hGm.det_pos
      (hopt₁ wm (convex_designSimplex X hw₁ hw₂ (by norm_num) (by norm_num) (by norm_num)))
  have hge := hG₁.log_det_concave hG₂ (s := 2⁻¹) (t := 2⁻¹)
    (by norm_num) (by norm_num) (by norm_num)
  exact hG₁.log_det_strictConcave hG₂ (s := 2⁻¹) (t := 2⁻¹)
    (by norm_num) (by norm_num) (by norm_num) <| by
    rw [hcovm] at hle
    rw [hdet_eq] at hle hge ⊢
    linarith

omit [DecidableEq ι] in
/-- Rank-nullity symmetric-matrix kernel witness: whenever `#s > d * (d + 1) / 2`, there exists
`α : X → ℝ` supported on `s` with some positive coordinate and `gramMatrix v α = 0`. -/
private theorem exists_pos_kernel_vecMulVec (v : X → ι → ℝ) (s : Finset X)
    (hgt : Fintype.card ι * (Fintype.card ι + 1) / 2 < s.card) :
    ∃ α : X → ℝ, (∀ x ∉ s, α x = 0) ∧ (∃ x ∈ s, 0 < α x) ∧ gramMatrix v α = 0 := by
  classical
  let L : (s → ℝ) →ₗ[ℝ] (Sym2 ι → ℝ) :=
    { toFun := fun α => Sym2.lift
        ⟨fun i j => ∑ x : s, α x * (v x.val i * v x.val j),
         fun i j => Finset.sum_congr rfl fun _ _ => by ring⟩
      map_add' := fun α β => funext fun p => Sym2.ind (fun i j => by
        simp only [Sym2.lift_mk, Pi.add_apply, add_mul, Finset.sum_add_distrib]) p
      map_smul' := fun r α => funext fun p => Sym2.ind (fun i j => by
        simp only [Sym2.lift_mk, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
          RingHom.id_apply]) p }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hrle : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Sym2 ι → ℝ) :=
      Submodule.finrank_le _
    rw [Module.finrank_pi, Fintype.card_coe] at hrn
    rw [Module.finrank_pi, Sym2.card, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm] at hrle
    omega
  obtain ⟨⟨α₀, hα₀_mem⟩, hα₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.mp (show α₀ ≠ 0 from fun h => hα₀_ne (Subtype.ext h))
  let β : s → ℝ := (α₀ x₁) • α₀
  have hβ_ker : L β = 0 := by rw [map_smul, LinearMap.mem_ker.mp hα₀_mem, smul_zero]
  let α : X → ℝ := fun x => if hx : x ∈ s then β ⟨x, hx⟩ else 0
  refine ⟨α, fun x hx => by simp only [α, hx, ↓reduceDIte],
    ⟨x₁.val, x₁.property, by simpa only [α, x₁.property, ↓reduceDIte, β, Pi.smul_apply,
      smul_eq_mul] using mul_self_pos.mpr hx₁⟩, ?_⟩
  ext i j
  have hij := congrFun hβ_ker s(i, j)
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Sym2.lift_mk, Pi.zero_apply] at hij
  rw [Matrix.zero_apply, gramMatrix_apply, ← hij,
    ← Finset.sum_subset (subset_univ s) fun x _ hx => by simp [α, hx], ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun x _ => by simp [α, x.property, mul_assoc]

/-- Single Carathéodory support-reduction step preserving a Kiefer–Wolfowitz optimal Gram
matrix whenever `#{x | w x ≠ 0} > d * (d + 1) / 2`. -/
private theorem caratheodory_kw_step [Nonempty ι] (v : X → ι → ℝ) {w : X → ℝ}
    (hw : w ∈ designSimplex X) (hG : (gramMatrix v w).PosDef)
    (hkw : ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ Fintype.card ι)
    (hgt : Fintype.card ι * (Fintype.card ι + 1) / 2 <
      (open Classical in (univ.filter fun x => w x ≠ 0).card)) :
    ∃ w' ∈ designSimplex X, gramMatrix v w' = gramMatrix v w ∧
      (open Classical in (univ.filter fun x => w' x ≠ 0).card) <
        (open Classical in (univ.filter fun x => w x ≠ 0).card) := by
  classical
  set d := Fintype.card ι
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Fintype.card_pos
  set s := univ.filter fun x => w x ≠ 0
  obtain ⟨α, hα_zero, ⟨x₁, hx₁s, hx₁pos⟩, hmat0⟩ := exists_pos_kernel_vecMulVec v s hgt
  have hsumα : ∑ x, α x = 0 := by
    have htr0 : (∑ x, α x) * d = 0 := by
      rw [Finset.sum_mul, ← Finset.sum_congr rfl fun x _ => (by
        by_cases hx : x ∈ s
        · rw [kieferWolfowitz_compl_slackness v hw hG hkw
            (lt_of_le_of_ne (hw.1 x) (Finset.mem_filter.mp hx).2.symm)]
        · simp [hα_zero x hx] : α x * (v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x)) = α x * d),
        ← trace_mul_gramMatrix, hmat0, Matrix.mul_zero, Matrix.trace_zero]
    exact (mul_eq_zero.mp htr0).resolve_right hd_pos.ne'
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    (s.filter fun x => 0 < α x).exists_min_image (fun x => w x / α x)
      ⟨x₁, Finset.mem_filter.mpr ⟨hx₁s, hx₁pos⟩⟩
  obtain ⟨hx₀s, hαx₀⟩ := Finset.mem_filter.mp hx₀_mem
  set t : ℝ := w x₀ / α x₀
  have ht_pos : 0 < t :=
    div_pos (lt_of_le_of_ne (hw.1 x₀) (Finset.mem_filter.mp hx₀s).2.symm) hαx₀
  let w' : X → ℝ := w + (-t) • α
  refine ⟨w', ⟨fun x => ?_, by
      simp only [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw.2, hsumα, mul_zero, add_zero]⟩,
    by rw [gramMatrix_add, gramMatrix_smul, hmat0, smul_zero, add_zero], ?_⟩
  · simp only [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
    by_cases hax : 0 < α x
    · have hxs : x ∈ s := by_contra fun hns => hax.not_ge (hα_zero x hns).le
      linarith [(le_div_iff₀ hax).mp (hx₀_min x (Finset.mem_filter.mpr ⟨hxs, hax⟩))]
    · nlinarith [hw.1 x, not_lt.mp hax]
  · have hsub : (univ.filter fun x => w' x ≠ 0) ⊆ s.erase x₀ := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hx).2 (by
          simp [w', h, t, div_mul_cancel₀ _ hαx₀.ne']),
        by_contra fun hxs => (Finset.mem_filter.mp hx).2 (by
          simp [w', hα_zero x hxs,
            not_not.mp fun h => hxs (Finset.mem_filter.mpr ⟨mem_univ x, h⟩)])⟩
    have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hx₀s)
    have hspos : 0 < s.card := Finset.card_pos.mpr ⟨x₀, hx₀s⟩
    convert (show (univ.filter fun x => w' x ≠ 0).card < s.card by omega)

/-- **Carathéodory support reduction** preserving a Kiefer–Wolfowitz optimal Gram matrix:
for `d = |ι| ≥ 1`, any spanning `v` admits a D-optimal probability weight supported on at most
`d * (d + 1) / 2` points (sharp — one less than naive `d(d+1)/2 + 1` thanks to complementary
slackness on the affine hyperplane `{Y : Sym_d | tr (G⁻¹ Y) = d}`). -/
theorem exists_kieferWolfowitz_card_support_le [Nonempty ι] (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) :
    ∃ w ∈ designSimplex X, (gramMatrix v w).PosDef ∧
      (∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ Fintype.card ι) ∧
      (open Classical in (univ.filter fun x => w x ≠ 0).card) ≤
        Fintype.card ι * (Fintype.card ι + 1) / 2 := by
  classical
  have : Nonempty X := by_contra fun h => by
    rw [not_nonempty_iff] at h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0 := congrFun (hv (Pi.single i₀ (1 : ℝ)) fun x => isEmptyElim x) i₀
    simp at h0
  obtain ⟨w₀, hw₀, hG₀, hmax₀⟩ := exists_kieferWolfowitz v hv
  have hkw₀ : ∀ x, v x ⬝ᵥ ((gramMatrix v w₀)⁻¹ *ᵥ v x) ≤ Fintype.card ι :=
    ((kieferWolfowitz_tfae v hv hw₀ hG₀).out 1 3).mp hmax₀
  suffices hred : ∀ k : ℕ, ∀ w ∈ designSimplex X, gramMatrix v w = gramMatrix v w₀ →
      (univ.filter fun x => w x ≠ 0).card ≤ k →
      ∃ w' ∈ designSimplex X, gramMatrix v w' = gramMatrix v w₀ ∧
        (univ.filter fun x => w' x ≠ 0).card ≤ Fintype.card ι * (Fintype.card ι + 1) / 2 by
    obtain ⟨w', hw', hcov, hcard⟩ := hred _ w₀ hw₀ rfl le_rfl
    exact ⟨w', hw', hcov ▸ hG₀, fun x => hcov ▸ hkw₀ x, by convert hcard⟩
  intro k
  induction k with
  | zero => exact fun w hw hcov hc => ⟨w, hw, hcov, le_trans hc (Nat.zero_le _)⟩
  | succ k ih =>
    intro w hw hcov hc
    by_cases hle : (univ.filter fun x => w x ≠ 0).card ≤ Fintype.card ι * (Fintype.card ι + 1) / 2
    · exact ⟨w, hw, hcov, hle⟩
    · obtain ⟨w', hw', hcov', hlt⟩ :=
        caratheodory_kw_step v hw (hcov ▸ hG₀) (fun x => hcov ▸ hkw₀ x) (lt_of_not_ge hle)
      exact ih w' hw' (hcov'.trans hcov) (by omega)

/-- **Weak duality** between D-optimal experimental design and the minimum-volume enclosing
ellipsoid problem: for any `w ∈ designSimplex X` with `G = gramMatrix v w ≻ 0` and any `M ≻ 0`
with `∀ x, v x ⬝ᵥ M v x ≤ |ι|`, `log det G ≤ - log det M`. -/
theorem kieferWolfowitz_weak_duality (v : X → ι → ℝ) {w : X → ℝ} (hw : w ∈ designSimplex X)
    (hG : (gramMatrix v w).PosDef) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hfeas : ∀ x : X, v x ⬝ᵥ (M *ᵥ v x) ≤ Fintype.card ι) :
    Real.log (gramMatrix v w).det ≤ -Real.log M.det := by
  have h := hM.inv.log_det_sub_log_det_le_trace hG
  rw [nonsing_inv_nonsing_inv _ hM.det_pos.ne'.isUnit, trace_mul_gramMatrix,
    det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv, sub_neg_eq_add] at h
  linarith [sum_mul_le_of_designSimplex hw hfeas]

/-- **Strong duality** for Kiefer–Wolfowitz / John ellipsoid: for any spanning `v`, there exist
`w* ∈ designSimplex X` and `M* ≻ 0` attaining zero duality gap `log det G* = - log det M*`
with `M* = (G*)⁻¹` and `∀ x, v x ⬝ᵥ M* v x ≤ |ι|`. -/
theorem kieferWolfowitz_strong_duality [Nonempty X] (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) :
    ∃ (w : X → ℝ) (M : Matrix ι ι ℝ),
      w ∈ designSimplex X ∧ (gramMatrix v w).PosDef ∧ M.PosDef ∧
      M = (gramMatrix v w)⁻¹ ∧
      (∀ x : X, v x ⬝ᵥ (M *ᵥ v x) ≤ Fintype.card ι) ∧
      Real.log (gramMatrix v w).det = -Real.log M.det := by
  obtain ⟨w, hw, hG, hmax⟩ := exists_kieferWolfowitz v hv
  refine ⟨w, (gramMatrix v w)⁻¹, hw, hG, hG.inv, rfl,
    ((kieferWolfowitz_tfae v hv hw hG).out 1 3).mp hmax, ?_⟩
  rw [det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv, neg_neg]

/-- **Polar symmetric Löwner–John minimum-volume enclosing ellipsoid** (John, 1948), dual to the
inscribed maximum-volume ellipsoid `Cslib.ForMathlib.Matrix.exists_johnEllipsoid_symm`
(`JohnEllipsoid.lean`):
for a spanning finite family `v : X → ι → ℝ` in dimension `d = |ι| ≥ 1`, there exist a unique
positive definite shape matrix `E = d • gramMatrix v w` and Carathéodory-sparse contact weights
`w ∈ designSimplex X` (with `#{x | w x ≠ 0} ≤ d * (d + 1) / 2`) such that:
1. every `v x` lies in `Matrix.ellipsoid E 0`;
2. every `A ≻ 0` enclosing all `v x` satisfies `E.det ≤ A.det` (with equality iff `A = E`),
   and hence `MeasureTheory.volume (ellipsoid E 0) ≤ MeasureTheory.volume (ellipsoid A 0)`;
3. (John `√d` rounding of the polar norm) for every `u : ι → ℝ`,
   `d⁻¹ * (u ⬝ᵥ E *ᵥ u) = ∑ x, w x * (v x ⬝ᵥ u)²` and `∀ x, (v x ⬝ᵥ u)² ≤ u ⬝ᵥ E *ᵥ u`. -/
theorem exists_john_ellipsoid [Nonempty ι] (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) :
    ∃ (E : Matrix ι ι ℝ) (w : X → ℝ),
      E.PosDef ∧ w ∈ designSimplex X ∧ E = (Fintype.card ι : ℝ) • gramMatrix v w ∧
      (open Classical in (univ.filter fun x => w x ≠ 0).card) ≤
        Fintype.card ι * (Fintype.card ι + 1) / 2 ∧
      (∀ x : X, v x ∈ ellipsoid E 0) ∧
      (∀ A : Matrix ι ι ℝ, A.PosDef → (∀ x : X, v x ∈ ellipsoid A 0) →
        E.det ≤ A.det ∧ (E.det = A.det → A = E) ∧
        MeasureTheory.volume (ellipsoid E 0) ≤ MeasureTheory.volume (ellipsoid A 0)) ∧
      (∀ u : ι → ℝ, (Fintype.card ι : ℝ)⁻¹ * (u ⬝ᵥ (E *ᵥ u)) =
          ∑ x, w x * (v x ⬝ᵥ u) ^ 2 ∧
        ∀ x : X, (v x ⬝ᵥ u) ^ 2 ≤ u ⬝ᵥ (E *ᵥ u)) := by
  obtain ⟨w, hw, hG, hkw, hsupp⟩ := exists_kieferWolfowitz_card_support_le v hv
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  set E : Matrix ι ι ℝ := d • gramMatrix v w
  have hE : E.PosDef := hG.smul hd
  have hmem : ∀ x, v x ∈ ellipsoid E 0 := fun x => by
    rw [mem_ellipsoid, sub_zero, inv_smul_posDef hG hd, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact (inv_mul_le_iff₀ hd).mpr (by simpa only [mul_one] using hkw x)
  refine ⟨E, w, hE, hw, rfl, hsupp, hmem, fun A hA hAmem => ?_, fun u => ?_⟩
  · have htr : (A⁻¹ * E).trace ≤ d := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_gramMatrix]
      exact (mul_le_mul_of_nonneg_left
        (sum_mul_le_of_designSimplex hw fun x => by
          simpa only [mem_ellipsoid, sub_zero] using hAmem x)
        hd.le).trans_eq (mul_one d)
    have hlog := hA.log_det_sub_log_det_le_trace hE
    have hdet_le : E.det ≤ A.det := (Real.log_le_log_iff hE.det_pos hA.det_pos).mp (by linarith)
    refine ⟨hdet_le, fun heq => (hA.log_det_sub_log_det_eq_trace_iff hE).mp (by
      rw [heq, sub_self] at hlog ⊢
      linarith), ?_⟩
    rw [volume_ellipsoid hE, volume_ellipsoid hA]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hdet_le)) _
  · refine ⟨?_, fun x => ?_⟩
    · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_cancel_left₀ hd.ne',
        dotProduct_gramMatrix_mulVec]
    · rw [dotProduct_comm (v x) u, smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact (sq_dotProduct_le_leverageScore_mul hG u x).trans
        (mul_le_mul_of_nonneg_right (hkw x)
          (by simpa only [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg u))

/-- **Approximate Kiefer–Wolfowitz duality certificate**: if `∀ x, v x ⬝ᵥ G⁻¹ v x ≤ (1 + ε) |ι|`
for `ε ≥ 0`, then every `w' ∈ designSimplex X` satisfies
`(gramMatrix v w').det ≤ (1 + ε) ^ |ι| * G.det`. -/
theorem kieferWolfowitz_approx_duality (v : X → ι → ℝ) {w : X → ℝ}
    (hG : (gramMatrix v w).PosDef) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ (1 + ε) * Fintype.card ι)
    {w' : X → ℝ} (hw' : w' ∈ designSimplex X) :
    (gramMatrix v w').det ≤ (1 + ε) ^ Fintype.card ι * (gramMatrix v w).det :=
  det_le_of_quadForm_le v hG (by linarith) happrox hw'

/-- **Approximate complementary slackness** in `ℓ₁`: if `∀ x, v x ⬝ᵥ G⁻¹ v x ≤ (1 + ε) |ι|`
for `ε ≥ 0`, then `∑ x, |weightedLeverage v w x - |ι| * w x| ≤ 2 * |ι| * ε`. -/
theorem kieferWolfowitz_approx_compl_slackness (v : X → ι → ℝ) {w : X → ℝ}
    (hw : w ∈ designSimplex X) (hG : (gramMatrix v w).PosDef) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ (1 + ε) * Fintype.card ι) :
    ∑ x, |weightedLeverage v w x - (Fintype.card ι : ℝ) * w x| ≤ 2 * (Fintype.card ι : ℝ) * ε := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hzero : ∑ x, (weightedLeverage v w x - d * w x) = 0 := by
    rw [Finset.sum_sub_distrib, sum_weightedLeverage_eq_card v hG.det_pos.ne'.isUnit,
      ← Finset.mul_sum, hw.2, mul_one, sub_self]
  refine (Finset.sum_le_sum
    (g := fun x => 2 * (d * ε * w x) - (weightedLeverage v w x - d * w x))
    fun x _ => abs_le.mpr ⟨?_, ?_⟩).trans_eq ?_
  · linarith [show 0 ≤ d * ε * w x by positivity [hw.1 x]]
  · have htop : weightedLeverage v w x - d * w x ≤ d * ε * w x := by
      rw [weightedLeverage, leverageScore]
      nlinarith [happrox x, hw.1 x]
    linarith
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw.2, mul_one, hzero, sub_zero]
    ring

/-- **Weight-free `L²(w)` correlation lower bound for arbitrary-real-weight strict sign
representation** (attaching Kiefer–Wolfowitz leverage bounds to `THR` circuit lower bounds):
if `w ≥ 0`, `G = gramMatrix v w ≻ 0`, every dispersion satisfies `v x ⬝ᵥ G⁻¹ v x ≤ L` (`L > 0`),
`f : X → ℝ` is `±1`-valued (`f x ^ 2 = 1`), and `c : ι → ℝ` strictly sign-represents `f`
(`∀ x, 0 < f x * (v x ⬝ᵥ c)`), then normalizing `c` gives `c' : ι → ℝ` with unit `L²(w)` norm,
uniform bound `|v x ⬝ᵥ c'| ≤ √L`, and correlation `1 / √L ≤ ∑ x, w x * f x * (v x ⬝ᵥ c')`. -/
theorem exists_unit_bounded_corr_of_strictSignRep [Nonempty X] (v : X → ι → ℝ) {w : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hG : (gramMatrix v w).PosDef) {L : ℝ} (hL : 0 < L)
    (hlev : ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ L)
    {f : X → ℝ} (hf : ∀ x, f x ^ 2 = 1) {c : ι → ℝ} (hrep : ∀ x, 0 < f x * (v x ⬝ᵥ c)) :
    ∃ c' : ι → ℝ,
      (∑ x, w x * (v x ⬝ᵥ c') ^ 2 = 1) ∧
      (∀ x, |v x ⬝ᵥ c'| ≤ Real.sqrt L) ∧
      (Real.sqrt L)⁻¹ ≤ ∑ x, w x * f x * (v x ⬝ᵥ c') := by
  have hc_ne : c ≠ 0 := fun h => by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    simpa [h, dotProduct] using hrep x₀
  set nsq := c ⬝ᵥ (gramMatrix v w *ᵥ c)
  have hnsq_pos : 0 < nsq := by simpa only [star_trivial] using hG.dotProduct_mulVec_pos hc_ne
  set r := Real.sqrt nsq
  have hunit : (r⁻¹ • c) ⬝ᵥ (gramMatrix v w *ᵥ (r⁻¹ • c)) = 1 := by
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hnsq_pos.le, inv_mul_cancel₀ hnsq_pos.ne']
  have hnorm : ∑ x, w x * (v x ⬝ᵥ (r⁻¹ • c)) ^ 2 = 1 :=
    (dotProduct_gramMatrix_mulVec v w (r⁻¹ • c)).symm.trans hunit
  have hbound : ∀ x, |v x ⬝ᵥ (r⁻¹ • c)| ≤ Real.sqrt L := fun x => by
    have hcs := sq_dotProduct_le_leverageScore_mul hG (r⁻¹ • c) x
    rw [hunit, mul_one, dotProduct_comm] at hcs
    exact Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_le_sqrt (hcs.trans (hlev x))
  refine ⟨r⁻¹ • c, hnorm, hbound, ?_⟩
  rw [inv_le_iff_one_le_mul₀' (Real.sqrt_pos.mpr hL), Finset.mul_sum, ← hnorm]
  refine Finset.sum_le_sum fun x _ => ?_
  have hpos : 0 < f x * (v x ⬝ᵥ (r⁻¹ • c)) := by
    rw [dotProduct_smul, smul_eq_mul]
    nlinarith [inv_pos.mpr (Real.sqrt_pos.mpr hnsq_pos), hrep x]
  have habs : |v x ⬝ᵥ (r⁻¹ • c)| = f x * (v x ⬝ᵥ (r⁻¹ • c)) := by
    rw [← abs_of_pos hpos, abs_mul, ← Real.sqrt_sq_eq_abs (f x), hf x, Real.sqrt_one, one_mul]
  rw [← sq_abs, sq, mul_assoc (w x), ← habs, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (hbound x) (mul_nonneg (hw x) (abs_nonneg _))

/-- Constructive Gordan dual weight `ν x = w x * (1 - f x * (v x ⬝ᵥ G⁻¹ (∑ y, w y f y v y)))`
for a leverage-bounded probability weight `w`. -/
@[expose] noncomputable def gordanDualWeight (v : X → ι → ℝ) (w f : X → ℝ) (x : X) : ℝ :=
  let b : ι → ℝ := ∑ y, (w y * f y) • v y
  let a : ι → ℝ := (gramMatrix v w)⁻¹ *ᵥ b
  w x * (1 - f x * (v x ⬝ᵥ a))

/-- **Constructive Gordan dual certificate** from bounded leverage and small `L²(w)` projection:
if `w ∈ designSimplex X`, `G = gramMatrix v w ≻ 0`, `∀ x, v x ⬝ᵥ G⁻¹ v x ≤ L`, `f x ^ 2 = 1`,
and `L * (b ⬝ᵥ G⁻¹ b) < 1` (for `b = ∑ y, (w y * f y) • v y`), then `ν = gordanDualWeight v w f`
satisfies `ν ≥ 0`, `∑ ν > 0`, `∑ x, (ν x * f x) • v x = 0`, and consequently NO real weight
vector `c : ι → ℝ` strictly sign-represents `f`. -/
theorem gordanDualWeight_cert (v : X → ι → ℝ) {w : X → ℝ} (hw : w ∈ designSimplex X)
    (hG : (gramMatrix v w).PosDef) {L : ℝ}
    (hlev : ∀ x : X, v x ⬝ᵥ ((gramMatrix v w)⁻¹ *ᵥ v x) ≤ L)
    {f : X → ℝ} (hf : ∀ x, f x ^ 2 = 1)
    (hproj : L * ((∑ y, (w y * f y) • v y) ⬝ᵥ
      ((gramMatrix v w)⁻¹ *ᵥ ∑ y, (w y * f y) • v y)) < 1) :
    let ν := gordanDualWeight v w f
    (∀ x, 0 ≤ ν x) ∧ (0 < ∑ x, ν x) ∧ (∑ x, (ν x * f x) • v x = 0) ∧
      ¬ ∃ c : ι → ℝ, ∀ x, 0 < f x * (v x ⬝ᵥ c) := by
  set b : ι → ℝ := ∑ y, (w y * f y) • v y
  set a : ι → ℝ := (gramMatrix v w)⁻¹ *ᵥ b
  have hp_nn : 0 ≤ b ⬝ᵥ a := by
    simpa only [star_trivial, a] using hG.inv.posSemidef.dotProduct_mulVec_nonneg b
  have hGa : gramMatrix v w *ᵥ a = b := by
    rw [show a = (gramMatrix v w)⁻¹ *ᵥ b from rfl, mulVec_mulVec,
      mul_nonsing_inv _ hG.det_pos.ne'.isUnit, one_mulVec]
  have hpos_fac : ∀ x, 0 < 1 - f x * (v x ⬝ᵥ a) := fun x => by
    have hcs := sq_dotProduct_le_leverageScore_mul hG a x
    rw [hGa, dotProduct_comm a b, dotProduct_comm a (v x)] at hcs
    have hsq : (f x * (v x ⬝ᵥ a)) ^ 2 < 1 := by
      rw [mul_pow, hf x, one_mul]
      exact hcs.trans_lt ((mul_le_mul_of_nonneg_right (hlev x) hp_nn).trans_lt hproj)
    nlinarith [sq_nonneg (1 - f x * (v x ⬝ᵥ a))]
  have hν_nn : ∀ x, 0 ≤ gordanDualWeight v w f x := fun x => mul_nonneg (hw.1 x) (hpos_fac x).le
  have hν_sum : 0 < ∑ x, gordanDualWeight v w f x := by
    obtain ⟨x₀, hx₀_mem, hx₀⟩ := Finset.exists_pos_of_sum_pos (hw.2.symm ▸ zero_lt_one)
    exact Finset.sum_pos' (fun x _ => hν_nn x) ⟨x₀, hx₀_mem, mul_pos hx₀ (hpos_fac x₀)⟩
  have hν_orth : ∑ x, (gordanDualWeight v w f x * f x) • v x = 0 := by
    have hterm : ∀ x, (gordanDualWeight v w f x * f x) • v x =
        (w x * f x) • v x - (w x * (v x ⬝ᵥ a)) • v x := fun x => by
      dsimp only [gordanDualWeight]
      rw [← sub_smul]
      congr 1
      linear_combination -w x * (v x ⬝ᵥ a) * hf x
    simp_rw [hterm, Finset.sum_sub_distrib]
    rw [show ∑ x, (w x * (v x ⬝ᵥ a)) • v x = gramMatrix v w *ᵥ a by
      simp only [gramMatrix, sum_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul],
      hGa, sub_self]
  refine ⟨hν_nn, hν_sum, hν_orth, fun ⟨c, hc⟩ => ?_⟩
  have h0 : ∑ x, gordanDualWeight v w f x * (f x * (v x ⬝ᵥ c)) = 0 := by
    simpa only [zero_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, mul_assoc] using
      congrArg (· ⬝ᵥ c) hν_orth
  obtain ⟨x₀, hx₀_mem, hx₀⟩ := Finset.exists_pos_of_sum_pos hν_sum
  exact (Finset.sum_pos' (fun x _ => mul_nonneg (hν_nn x) (hc x).le)
    ⟨x₀, hx₀_mem, mul_pos hx₀ (hc x₀)⟩).ne' h0

end KieferWolfowitz

end Cslib.ForMathlib.Matrix
