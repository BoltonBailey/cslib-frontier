/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import CslibFrontier.Computability.Communication.NOF.GeneralizedInnerProduct
public import Mathlib.Analysis.Complex.Trigonometric
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex multiparty NOF discrepancy, cylinder-intersection norm, and phase-product tensors

Extends `CslibFrontier.Computability.Communication.NOF.Discrepancy` [BabaiNisanSzegedy1992;
Jukna2012] with complex multiparty NOF discrepancy (`NOF.complexDiscrepancy`,
`NOF.complexDiscrepancyUnif`) and the primal complex cylinder-intersection `ℓ¹` norm
(`NOF.complexCylinderNorm`). For `k ≥ 2`, `m : ℕ`, and `β : Fin m → ℝ` in `[0, 2π]` with
`β̃ t = min (β t) (2π - β t)` (`NOF.foldedAngle`), an elementary PSD Kronecker-kernel iteration
(diagonalized in the Walsh–Hadamard basis) from the `k = 1` base case and telescoping cylinder
shares (`NOF.telescopingShare`) prove the exact identities
`disc_unif^ℂ(T_β^(k)) = ∏ t, cos (β̃ t / 2 ^ k)` and
`μ_NOF^ℂ(T_β^(k)) = ∏ t, cos ((π - β̃ t) / 2 ^ k) / cos (π / 2 ^ k)`, sharpening the uniform
discrepancy bound on `NOF.gip` to `cos (π / 2 ^ k) ^ m`.

## Main definitions

* `Cslib.Communication.NOF.complexDiscrepancy`, `Cslib.Communication.NOF.complexDiscrepancyUnif`:
  complex NOF discrepancy under `ν` and under the uniform distribution.
* `Cslib.Communication.NOF.HasComplexCylinderDecomp`,
  `Cslib.Communication.NOF.complexCylinderNorm`: cylinder-intersection decompositions and `μ_NOF^ℂ`.
* `Cslib.Communication.NOF.foldedAngle`, `Cslib.Communication.NOF.phaseProductTensor`,
  `Cslib.Communication.NOF.telescopingShare`, `Cslib.Communication.NOF.paritySign`: phase-product
  tensors `T_β^(k)` and telescoping cylinder shares.

## Main results

* `Cslib.Communication.NOF.discrepancy_le_complexDiscrepancy`,
  `Cslib.Communication.NOF.norm_expect_conj_mul_le_complexCylinderNorm_mul`: Boolean comparison and
  primal–dual norm inequality.
* `Cslib.Communication.NOF.complexDiscrepancyUnif_phaseProductTensor`,
  `Cslib.Communication.NOF.complexCylinderNorm_phaseProductTensor`: exact discrepancy and `μ_NOF^ℂ`
  of `phaseProductTensor k m β`.
* `Cslib.Communication.NOF.discrepancy_gip_le_cos_pow`: `cos (π / 2 ^ k) ^ m` uniform discrepancy
  bound for `NOF.gip`.

## References

* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Communication.NOF

open Finset Function BitString Probability Complex
open Cslib.ForMathlib.Fintype (prod_expect)
open scoped BigOperators ENNReal

/-! ### Analytic helpers -/

section Helpers

private theorem four_le_two_pow {k : ℕ} (hk : 2 ≤ k) : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
  simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk

private theorem cos_div_two_pow_nonneg {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x)
    (hxpi : x ≤ Real.pi) : 0 ≤ Real.cos (x / (2 : ℝ) ^ k) :=
  Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [div_nonneg hx0 (by positivity : (0 : ℝ) ≤ 2 ^ k)],
     div_le_div₀ Real.pi_pos.le hxpi (by norm_num)
       (by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)⟩

private theorem half_one_add_cos_div_two_pow (k : ℕ) (x : ℝ) :
    (1 + Real.cos (x / (2 : ℝ) ^ k)) / 2 = Real.cos (x / (2 : ℝ) ^ (k + 1)) ^ 2 := by
  rw [show x / (2 : ℝ) ^ k = 2 * (x / (2 : ℝ) ^ (k + 1)) by rw [pow_succ']; ring,
    Real.cos_two_mul]
  ring

/-- Positivity of `cos (π / 2 ^ k)` for `k ≥ 2`. -/
theorem cos_pi_div_two_pow_pos {k : ℕ} (hk : 2 ≤ k) : 0 < Real.cos (Real.pi / (2 : ℝ) ^ k) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)],
     (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (four_le_two_pow hk)).trans_lt
       (by linarith [Real.pi_pos])⟩

private theorem exp_I_add_two_pi_int_bitVal (r : ℝ) (n : ℤ) (b : Bool) :
    Complex.exp (Complex.I * ((r + n * (2 * Real.pi) : ℝ) : ℂ) * bitVal ℂ b) =
      Complex.exp (Complex.I * (r : ℂ) * bitVal ℂ b) := by
  cases b
  · simp [bitVal_false]
  · simp only [bitVal_true, mul_one, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_intCast, Complex.ofReal_ofNat]
    rw [mul_add, Complex.exp_add,
      show Complex.I * ((n : ℂ) * (2 * (Real.pi : ℂ))) = (n : ℂ) * (2 * Real.pi * Complex.I) by
        ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]

end Helpers

/-! ### Complex NOF discrepancy and cylinder-intersection norm -/

section ComplexNorms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type*} [∀ i, Fintype (X i)]

/-- Complex multiparty NOF discrepancy of `T : (∀ i, X i) → ℂ` under a distribution `ν`:
`sup_{‖g_i‖_∞ ≤ 1} ‖∑ x, ν(x) * T x * ∏ i, g i (view i x)‖`. -/
@[expose] noncomputable def complexDiscrepancy (ν : PMF (∀ i, X i))
    (T : (∀ i, X i) → ℂ) : ℝ :=
  ⨆ g : {g : ∀ i, View X i → ℂ // ∀ i v, ‖g i v‖ ≤ 1},
    ‖∑ x, ((ν x).toReal : ℂ) * T x * ∏ i, g.val i (view i x)‖

/-- Uniform complex multiparty NOF discrepancy of `T : (∀ i, X i) → ℂ`. -/
@[expose] noncomputable def complexDiscrepancyUnif [∀ i, Nonempty (X i)]
    (T : (∀ i, X i) → ℂ) : ℝ :=
  complexDiscrepancy (PMF.uniformOfFintype (∀ i, X i)) T

theorem norm_sum_mul_prod_le_complexDiscrepancy (ν : PMF (∀ i, X i)) (T : (∀ i, X i) → ℂ)
    (g : ∀ i, View X i → ℂ) (hg : ∀ i v, ‖g i v‖ ≤ 1) :
    ‖∑ x, ((ν x).toReal : ℂ) * T x * ∏ i, g i (view i x)‖ ≤ complexDiscrepancy ν T :=
  le_ciSup (f := fun g : {g : ∀ i, View X i → ℂ // ∀ i v, ‖g i v‖ ≤ 1} =>
      ‖∑ x, ((ν x).toReal : ℂ) * T x * ∏ i, g.val i (view i x)‖)
    ⟨∑ x, (ν x).toReal * ‖T x‖, by
      rintro _ ⟨h, rfl⟩
      refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        norm_prod]
      exact mul_le_of_le_one_right (by positivity)
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h.property i _)⟩
    ⟨g, hg⟩

theorem complexDiscrepancy_le {ν : PMF (∀ i, X i)} {T : (∀ i, X i) → ℂ} {B : ℝ}
    (hB : ∀ g : ∀ i, View X i → ℂ, (∀ i v, ‖g i v‖ ≤ 1) →
      ‖∑ x, ((ν x).toReal : ℂ) * T x * ∏ i, g i (view i x)‖ ≤ B) :
    complexDiscrepancy ν T ≤ B := by
  have : Nonempty {g : ∀ i, View X i → ℂ // ∀ i v, ‖g i v‖ ≤ 1} :=
    ⟨⟨fun _ _ => 0, fun _ _ => by simp⟩⟩
  exact ciSup_le fun g => hB g.val g.property

theorem complexDiscrepancy_nonneg (ν : PMF (∀ i, X i)) (T : (∀ i, X i) → ℂ) :
    0 ≤ complexDiscrepancy ν T :=
  (norm_nonneg _).trans
    (norm_sum_mul_prod_le_complexDiscrepancy ν T (fun _ _ => 0) fun _ _ => by simp)

/-- Uniform sum rewrite for `complexDiscrepancyUnif`. -/
theorem sum_uniform_eq_expect [∀ i, Nonempty (X i)] (f : (∀ i, X i) → ℂ) :
    ∑ x : ∀ i, X i, ((PMF.uniformOfFintype (∀ i, X i) x).toReal : ℂ) * f x = 𝔼 x, f x := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]

theorem norm_expect_mul_prod_le_complexDiscrepancyUnif [∀ i, Nonempty (X i)]
    (T : (∀ i, X i) → ℂ) (g : ∀ i, View X i → ℂ) (hg : ∀ i v, ‖g i v‖ ≤ 1) :
    ‖𝔼 x, T x * ∏ i, g i (view i x)‖ ≤ complexDiscrepancyUnif T := by
  rw [complexDiscrepancyUnif, ← sum_uniform_eq_expect]
  exact (congrArg norm (sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)).trans_le
    (norm_sum_mul_prod_le_complexDiscrepancy (PMF.uniformOfFintype _) T g hg)

theorem complexDiscrepancyUnif_le [∀ i, Nonempty (X i)] {T : (∀ i, X i) → ℂ} {B : ℝ}
    (hB : ∀ g : ∀ i, View X i → ℂ, (∀ i v, ‖g i v‖ ≤ 1) →
      ‖𝔼 x, T x * ∏ i, g i (view i x)‖ ≤ B) :
    complexDiscrepancyUnif T ≤ B :=
  complexDiscrepancy_le fun g hg => by
    simpa only [mul_assoc, sum_uniform_eq_expect] using hB g hg

theorem complexDiscrepancyUnif_nonneg [∀ i, Nonempty (X i)] (T : (∀ i, X i) → ℂ) :
    0 ≤ complexDiscrepancyUnif T := complexDiscrepancy_nonneg _ T

/-- Boolean NOF discrepancy is bounded above by complex NOF discrepancy. -/
theorem discrepancy_le_complexDiscrepancy (ν : PMF (∀ i, X i)) (f : (∀ i, X i) → Bool) :
    discrepancy ν f ≤ complexDiscrepancy ν (fun x => (signVal (f x) : ℂ)) := by
  obtain ⟨φ, hφ⟩ := ViewProtocol.exists_abs_sum_eq_discrepancy view ν f
  rw [discrepancy, ← hφ, ← Real.norm_eq_abs, ← Complex.norm_real]
  refine (congrArg norm ?_).trans_le
    (norm_sum_mul_prod_le_complexDiscrepancy ν (fun x => (signVal (f x) : ℂ))
      (fun i v => if φ i v = true then 1 else 0) fun _ _ => by split_ifs <;> norm_num)
  simp only [Complex.ofReal_sum, sum_filter, apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_mul,
    Complex.ofReal_zero, prod_boole, mem_univ, forall_const, mul_ite, mul_one, mul_zero,
    ViewProtocol.mem_viewCylinder]

/-- Unit-modulus cylinder gauge transformations preserve `complexDiscrepancyUnif`. -/
theorem complexDiscrepancyUnif_mul_unitCylinder [∀ i, Nonempty (X i)] (T : (∀ i, X i) → ℂ)
    (u : ∀ i, View X i → ℂ) (hu : ∀ i v, ‖u i v‖ = 1) :
    complexDiscrepancyUnif (fun x => T x * ∏ i, u i (view i x)) = complexDiscrepancyUnif T := by
  have hle : ∀ (S : (∀ i, X i) → ℂ) (w : ∀ i, View X i → ℂ), (∀ i v, ‖w i v‖ = 1) →
      complexDiscrepancyUnif (fun x => S x * ∏ i, w i (view i x)) ≤ complexDiscrepancyUnif S :=
    fun S w hw => complexDiscrepancyUnif_le fun g hg => by
      simp_rw [mul_assoc, ← prod_mul_distrib]
      exact norm_expect_mul_prod_le_complexDiscrepancyUnif S (fun i v => w i v * g i v)
        fun i v => by simpa only [norm_mul, hw i v, one_mul] using hg i v
  refine le_antisymm (hle T u hu) ?_
  simpa only [mul_assoc, ← prod_mul_distrib, mul_comm (u _ _), Complex.star_def, Complex.conj_mul',
    hu, one_pow, Complex.ofReal_one, prod_const_one, mul_one] using
    hle (fun x => T x * ∏ i, u i (view i x)) (fun i v => star (u i v))
      fun i v => by simpa only [norm_star] using hu i v

/-- A finite complex cylinder-intersection decomposition of `T` with total `ℓ¹` weight `≤ B`. -/
@[expose] def HasComplexCylinderDecomp (B : ℝ) (T : (∀ i, X i) → ℂ) : Prop :=
  ∃ (R : ℕ) (c : Fin R → ℂ) (g : Fin R → ∀ i, View X i → ℂ),
    (∀ ℓ i v, ‖g ℓ i v‖ ≤ 1) ∧ (∑ ℓ, ‖c ℓ‖ ≤ B) ∧ (∀ x, T x = ∑ ℓ, c ℓ * ∏ i, g ℓ i (view i x))

/-- The primal complex cylinder-intersection norm `μ_NOF^ℂ(T)` in `ℝ≥0∞` (taking value `⊤` when no
finite cylinder-intersection decomposition exists, e.g. for non-constant `1`-party tensors). -/
@[expose] noncomputable def complexCylinderNorm (T : (∀ i, X i) → ℂ) : ℝ≥0∞ :=
  ⨅ (B : ℝ) (_ : HasComplexCylinderDecomp B T), ENNReal.ofReal B

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem hasComplexCylinderDecomp_nonneg {B : ℝ} {T : (∀ i, X i) → ℂ}
    (h : HasComplexCylinderDecomp B T) : 0 ≤ B := by
  rcases h with ⟨_, _, _, _, hB, _⟩
  exact (sum_nonneg fun _ _ => norm_nonneg _).trans hB

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem complexCylinderNorm_le {B : ℝ} {T : (∀ i, X i) → ℂ}
    (h : HasComplexCylinderDecomp B T) : complexCylinderNorm T ≤ ENNReal.ofReal B :=
  iInf₂_le B h

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem le_complexCylinderNorm {L : ℝ≥0∞} {T : (∀ i, X i) → ℂ}
    (hL : ∀ B, HasComplexCylinderDecomp B T → L ≤ ENNReal.ofReal B) : L ≤ complexCylinderNorm T :=
  le_iInf₂ hL

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem complexCylinderNorm_eq_top_of_not_decomp {T : (∀ i, X i) → ℂ}
    (h : ∀ B, ¬ HasComplexCylinderDecomp B T) : complexCylinderNorm T = ⊤ :=
  eq_top_iff.mpr (le_complexCylinderNorm fun B hB => (h B hB).elim)

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
/-- Every complex `k`-party tensor with `k ≥ 2` admits a finite cylinder-intersection
decomposition. -/
theorem exists_hasComplexCylinderDecomp_of_two_le [∀ i, Finite (X i)] (hk : 2 ≤ Fintype.card ι)
    (T : (∀ i, X i) → ℂ) : ∃ B, HasComplexCylinderDecomp B T := by
  classical
  let _ : ∀ i, Fintype (X i) := fun i => Fintype.ofFinite (X i)
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hk
  let e : Fin (Fintype.card (∀ i, X i)) ≃ (∀ i, X i) := (Fintype.equivFin (∀ i, X i)).symm
  refine ⟨∑ a, ‖T a‖, Fintype.card (∀ i, X i), fun ℓ => T (e ℓ),
    fun ℓ i v => if ∀ j : {j // j ≠ i}, v j = e ℓ j.val then 1 else 0,
    fun _ _ _ => by dsimp only; split_ifs <;> norm_num,
    le_of_eq (Equiv.sum_comp e fun a => ‖T a‖), fun x => ?_⟩
  rw [Equiv.sum_comp e fun a =>
    T a * ∏ i, if ∀ j : {j // j ≠ i}, view i x j = a j.val then 1 else 0]
  have hiff (a : ∀ i, X i) : (∀ i (j : {j // j ≠ i}), view i x j = a j.val) ↔ a = x :=
    ⟨fun h => funext fun j => by
        obtain ⟨i, hi⟩ := exists_ne j
        exact (h i ⟨j, hi.symm⟩).symm,
     fun h _ _ => h ▸ rfl⟩
  simp only [prod_boole, mem_univ, forall_const, hiff, mul_ite, mul_one, mul_zero, sum_ite_eq',
    ↓reduceIte]

theorem norm_expect_conj_mul_le_of_decomp [∀ i, Nonempty (X i)] {B : ℝ}
    {T : (∀ i, X i) → ℂ} (hT : HasComplexCylinderDecomp B T) (A : (∀ i, X i) → ℂ) :
    ‖𝔼 x, star (T x) * A x‖ ≤ B * complexDiscrepancyUnif A := by
  rcases hT with ⟨R, c, g, hg, hB, hTeq⟩
  rw [show 𝔼 x, star (T x) * A x =
      ∑ ℓ : Fin R, star (c ℓ) * 𝔼 x, A x * ∏ i, star (g ℓ i (view i x)) by
    sum_ring [Fintype.expect_eq_sum_div_card, hTeq, star_sum, star_mul', star_prod, div_eq_mul_inv]]
  refine (norm_sum_le _ _).trans
    ((sum_le_sum (g := fun ℓ => ‖c ℓ‖ * complexDiscrepancyUnif A) fun ℓ _ => ?_).trans ?_)
  · rw [norm_mul, norm_star]
    gcongr
    exact norm_expect_mul_prod_le_complexDiscrepancyUnif A (fun i v => star (g ℓ i v))
      fun i v => by simpa only [norm_star] using hg ℓ i v
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hB (complexDiscrepancyUnif_nonneg A)

/-- Duality lower bound: `‖𝔼 x, star (T x) * A x‖ ≤ μ_NOF^ℂ(T) * disc_unif^ℂ(A)` for `k ≥ 2`. -/
theorem norm_expect_conj_mul_le_complexCylinderNorm_mul [∀ i, Nonempty (X i)]
    (hk : 2 ≤ Fintype.card ι) (T A : (∀ i, X i) → ℂ) :
    ENNReal.ofReal ‖𝔼 x, star (T x) * A x‖ ≤
      complexCylinderNorm T * ENNReal.ofReal (complexDiscrepancyUnif A) := by
  rcases (complexDiscrepancyUnif_nonneg A).eq_or_lt with hA | hApos
  · obtain ⟨B, hB⟩ := exists_hasComplexCylinderDecomp_of_two_le hk T
    have h0 : ‖𝔼 x, star (T x) * A x‖ = 0 :=
      le_antisymm (by simpa only [← hA, mul_zero] using norm_expect_conj_mul_le_of_decomp hB A)
        (norm_nonneg _)
    simp only [h0, ← hA, ENNReal.ofReal_zero, mul_zero, le_rfl]
  · have hA_ne0 := (ENNReal.ofReal_pos.mpr hApos).ne'
    rw [← ENNReal.div_le_iff hA_ne0 ENNReal.ofReal_ne_top]
    refine le_complexCylinderNorm fun B hB =>
      (ENNReal.div_le_iff hA_ne0 ENNReal.ofReal_ne_top).mpr ?_
    rw [← ENNReal.ofReal_mul (hasComplexCylinderDecomp_nonneg hB)]
    exact ENNReal.ofReal_le_ofReal (norm_expect_conj_mul_le_of_decomp hB A)

end ComplexNorms

/-! ### Phase-product tensors and telescoping cylinder shares -/

section PhaseProductDefs

/-- The folded phase angle `β̃ = min β (2π - β)` in `[0, π]` for `β ∈ [0, 2π]`. -/
@[expose] noncomputable def foldedAngle (β : ℝ) : ℝ := min β (2 * Real.pi - β)

theorem foldedAngle_nonneg {β : ℝ} (h0 : 0 ≤ β) (h2 : β ≤ 2 * Real.pi) : 0 ≤ foldedAngle β :=
  le_min h0 (by linarith)

theorem foldedAngle_le_pi (β : ℝ) : foldedAngle β ≤ Real.pi := by
  unfold foldedAngle
  linarith [min_le_left β (2 * Real.pi - β), min_le_right β (2 * Real.pi - β)]

@[simp] theorem foldedAngle_pi : foldedAngle Real.pi = Real.pi := by
  simp [foldedAngle, two_mul]

@[simp] theorem foldedAngle_zero : foldedAngle 0 = 0 :=
  min_eq_left (by linarith [Real.pi_pos])

private noncomputable def signedAngle (β : ℝ) : ℝ := if β ≤ Real.pi then β else β - 2 * Real.pi

private noncomputable def phaseSign (β : ℝ) : ℝ := if β ≤ Real.pi then 1 else -1

private theorem phaseSign_mem (β : ℝ) : phaseSign β = 1 ∨ phaseSign β = -1 := by
  unfold phaseSign
  split_ifs <;> simp

private theorem phaseSign_mul_foldedAngle (β : ℝ) :
    phaseSign β * foldedAngle β = signedAngle β := by
  unfold phaseSign foldedAngle signedAngle
  split_ifs with h
  · rw [min_eq_left (by linarith), one_mul]
  · rw [min_eq_right (by linarith)]
    ring

private theorem abs_signedAngle_eq {β : ℝ} (h0 : 0 ≤ β) (h2 : β ≤ 2 * Real.pi) :
    |signedAngle β| = foldedAngle β := by
  unfold signedAngle foldedAngle
  split_ifs with h
  · rw [abs_of_nonneg h0, min_eq_left (by linarith)]
  · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]
    ring

/-- The mixed `k`-party phase-product tensor on `Fin k → BitString m`:
`T_β^(k)(x) = ∏ t : Fin m, exp (i * β t * ∏ j : Fin k, bitVal (x j t))`. -/
@[expose] noncomputable def phaseProductTensor (k m : ℕ) (β : Fin m → ℝ)
    (x : Fin k → BitString m) : ℂ :=
  ∏ t : Fin m, Complex.exp (Complex.I * (β t : ℂ) * ∏ j : Fin k, bitVal ℂ (x j t))

private theorem phaseProductTensor_eq_signed (k m : ℕ) (β : Fin m → ℝ) (x : Fin k → BitString m) :
    phaseProductTensor k m β x = phaseProductTensor k m (fun t => signedAngle (β t)) x :=
  prod_congr rfl fun t _ => by
    rw [← bitVal_prod]
    dsimp only [signedAngle]
    split_ifs
    · rfl
    · rw [show β t - 2 * Real.pi = β t + (-1 : ℤ) * (2 * Real.pi) by ring,
        exp_I_add_two_pi_int_bitVal]

/-- At `β ≡ π`, `phaseProductTensor k m (fun _ => π)` is the `±1` sign tensor of `NOF.gip`. -/
theorem phaseProductTensor_pi_eq_signVal_gip (k m : ℕ) (x : Fin k → BitString m) :
    phaseProductTensor k m (fun _ => Real.pi) x = (signVal (gip x) : ℂ) := by
  unfold phaseProductTensor gip
  rw [signVal_sum, Complex.ofReal_prod]
  refine prod_congr rfl fun t _ => ?_
  rw [← bitVal_prod]
  cases (∏ j : Fin k, x j t) <;>
    simp [bitVal_false, bitVal_true, signVal_false, signVal_true, mul_comm Complex.I,
      Complex.exp_pi_mul_I]

/-- Canonical real cylinder shares `α̃_i` on `{0, 1}^k`: assign each proper subset `S ⊊ Fin k` to
its minimal omitted player `i = min (univ \ S)`. -/
@[expose] noncomputable def telescopingShare (k : ℕ) (i : Fin k)
    (v : View (fun _ : Fin k => Bool) i) : ℝ :=
  (1 / (2 : ℝ) ^ k) *
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter
        (fun S => i ∉ S ∧ ∀ j : Fin k, j ∉ S → i ≤ j),
      (-1 : ℝ) ^ S.card * ∏ j : {j : Fin k // j ≠ i}, if j.val ∈ S then signVal (v j) else 1

/-- Parity sign `s(x) = (-1)^k * ∏ j, signVal (x j) ∈ {-1, +1}`. -/
@[expose] def paritySign (k : ℕ) (x : Fin k → Bool) : ℝ :=
  (-1 : ℝ) ^ k * ∏ j : Fin k, signVal (x j)

theorem paritySign_mem (k : ℕ) (x : Fin k → Bool) : paritySign k x = 1 ∨ paritySign k x = -1 := by
  refine sq_eq_one_iff.mp ?_
  unfold paritySign
  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul, ← Finset.prod_pow]
  exact prod_eq_one fun j _ => by rw [sq, signVal_mul_self]

/-- **Telescoping cylinder-share identity** on `{0, 1}^k`:
`∏ j, bitVal (x j) = ∑ i, telescopingShare k i (view i x) + paritySign k x / 2 ^ k`. -/
theorem prod_bitVal_eq_sum_telescopingShare_add (k : ℕ) (x : Fin k → Bool) :
    ∏ j : Fin k, bitVal ℝ (x j) =
      (∑ i : Fin k, telescopingShare k i (view i x)) + paritySign k x / (2 : ℝ) ^ k := by
  have hbit (j : Fin k) : bitVal ℝ (x j) = (1 / 2 : ℝ) * ((-1 : ℝ) * signVal (x j) + 1) := by
    linarith [signVal_eq_one_sub_two_mul_bitVal (x j)]
  calc ∏ j : Fin k, bitVal ℝ (x j)
      = (1 / (2 : ℝ) ^ k) * ∑ S : Finset (Fin k), (-1 : ℝ) ^ S.card * ∏ j ∈ S, signVal (x j) := by
          simp only [hbit, Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
            one_div_pow, Fintype.prod_add, one_pow, mul_one]
    _ = (∑ i : Fin k, telescopingShare k i (view i x)) + paritySign k x / (2 : ℝ) ^ k := by
          rw [← Finset.add_sum_erase _ _ (mem_univ Finset.univ), add_comm, card_univ,
            Fintype.card_fin]
          unfold telescopingShare paritySign
          rw [← Finset.mul_sum, mul_add, one_div_mul_eq_div, one_div_mul_eq_div,
            one_div_mul_eq_div]
          congr 2
          calc ∑ S ∈ Finset.univ.erase Finset.univ, (-1 : ℝ) ^ S.card * ∏ j ∈ S, signVal (x j)
              = ∑ i : Fin k, ∑ S ∈ Finset.univ.filter (fun S => i ∉ S ∧ ∀ j, j ∉ S → i ≤ j),
                  (-1 : ℝ) ^ S.card * ∏ j ∈ S, signVal (x j) := by
                rw [← Finset.sum_biUnion fun i₁ _ i₂ _ hne =>
                  Finset.disjoint_left.mpr fun S h₁ h₂ =>
                  hne (le_antisymm ((mem_filter.mp h₁).2.2 _ (mem_filter.mp h₂).2.1)
                    ((mem_filter.mp h₂).2.2 _ (mem_filter.mp h₁).2.1))]
                refine sum_congr (Finset.ext fun S => ?_) fun _ _ => rfl
                simp only [mem_erase, ne_eq, mem_univ, and_true, mem_biUnion, true_and, mem_filter]
                refine ⟨fun hSne => ?_, fun ⟨i, hiS, _⟩ hSu => hiS (hSu ▸ mem_univ i)⟩
                have hne : (Finset.univ \ S).Nonempty :=
                  Finset.sdiff_nonempty.mpr fun h => hSne (univ_subset_iff.mp h)
                exact ⟨(Finset.univ \ S).min' hne, (mem_sdiff.mp (min'_mem _ hne)).2,
                  fun j hjS => min'_le _ _ (mem_sdiff.mpr ⟨mem_univ j, hjS⟩)⟩
            _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun S hS => congrArg _ <| by
                symm
                dsimp only [view]
                rw [← Finset.prod_subtype (Finset.univ.erase i) (by simp)
                    (fun j => if j ∈ S then signVal (x j) else 1),
                  Finset.prod_ite_mem, inter_eq_right.mpr fun j hj =>
                    mem_erase.mpr ⟨fun (h : j = i) => (mem_filter.mp hS).2.1 (h ▸ hj), mem_univ j⟩]

/-- Exponential form of the telescoping cylinder-share identity:
`∏ i, exp (i * c * α̃_i(view i y))` equals
`exp (i * c * ∏ j, bitVal (y j)) * exp (-i * c * s(y) / 2^k)`. -/
theorem prod_exp_I_telescopingShare (k : ℕ) (c : ℝ) (y : Fin k → Bool) :
    ∏ i : Fin k, Complex.exp (Complex.I * ((c * telescopingShare k i (view i y) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (c : ℂ) * ∏ j : Fin k, bitVal ℂ (y j)) *
        Complex.exp (-Complex.I * (c : ℂ) * ((paritySign k y / (2 : ℝ) ^ k : ℝ) : ℂ)) := by
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have hsub : ∑ i : Fin k, telescopingShare k i (view i y) =
      (∏ j : Fin k, bitVal ℝ (y j)) - paritySign k y / (2 : ℝ) ^ k := by
    linarith [prod_bitVal_eq_sum_telescopingShare_add k y]
  rw [show ∑ i, Complex.I * ((c * telescopingShare k i (view i y) : ℝ) : ℂ) =
      Complex.I * (c : ℂ) * ((∑ i, telescopingShare k i (view i y) : ℝ) : ℂ) by
    sum_ring [Complex.ofReal_sum, Complex.ofReal_mul], hsub]
  simp only [Complex.ofReal_sub, Complex.ofReal_prod,
    show ∀ b : Bool, (bitVal ℝ b : ℂ) = bitVal ℂ b from map_bitVal Complex.ofRealHom]
  ring

end PhaseProductDefs

/-! ### Core PSD-kernel operator-norm iteration (0 external axioms) -/

section PSDKernelIteration

/-- PSD Kronecker kernel on `BitString m`: `K_c(x, y) = ∏ t, if x t = y t then 1 else c t`. -/
private def psdKernel (m : ℕ) (c : Fin m → ℝ) (x y : BitString m) : ℝ :=
  ∏ t : Fin m, if x t = y t then 1 else c t

private theorem expect_psdKernel_mul_le (m : ℕ) (c : Fin m → ℝ)
    (hc : ∀ t, 0 ≤ c t ∧ c t ≤ 1) (w : BitString m → ℝ) :
    𝔼 x : BitString m, 𝔼 y : BitString m, psdKernel m c x y * w x * w y ≤
      (∏ t : Fin m, (1 + c t) / 2) * 𝔼 x : BitString m, w x ^ 2 := by
  have h1 t a b : (if a = b then 1 else c t) =
      (1 - c t) / 2 * (signVal a * signVal b) + (1 + c t) / 2 :=
    by cases a <;> cases b <;> simp [signVal] <;> ring
  rw [show 𝔼 x, w x ^ 2 = ∑ S : Finset (Fin m), fourierCoeff w S ^ 2 by
      simpa only [sq] using expect_mul_eq_sum_fourierCoeff_mul w w, Finset.mul_sum]
  simp_rw [psdKernel, h1, Fintype.prod_add, sum_mul, Finset.expect_sum_comm]
  refine sum_le_sum fun S _ => (le_of_eq (by
    simp_rw [Finset.prod_mul_distrib, ← chi_eq_prod_signVal, fourierCoeff, sq,
      Fintype.expect_mul_expect, Finset.mul_expect]
    exact Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ => by ring :
      _ = ((∏ t ∈ S, (1 - c t) / 2) * ∏ t ∈ Sᶜ, (1 + c t) / 2) * fourierCoeff w S ^ 2)).trans ?_
  rw [← Finset.prod_mul_prod_compl S fun t => (1 + c t) / 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun t _ => by linarith [(hc t).2]) fun t _ => by linarith [(hc t).1])
    (prod_nonneg fun t _ => by linarith [(hc t).1])) (sq_nonneg _)

private def dyadicExp (k : ℕ) (i : Fin k) : ℕ :=
  if i.val = 0 then 2 ^ (k - 1) else 2 ^ (k - i.val)

private theorem dyadicExp_pos {k : ℕ} (i : Fin k) : 0 < dyadicExp k i := by
  unfold dyadicExp
  split_ifs <;> positivity

private theorem dyadicExp_castSucc {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    dyadicExp (k + 1) i.castSucc = 2 * dyadicExp k i := by
  unfold dyadicExp
  simp only [Fin.val_castSucc]
  split_ifs
  · rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
  · rw [show k + 1 - i.val = (k - i.val) + 1 by omega, pow_succ']

/-- Dyadic `k`-way Hölder inequality with exponents `dyadicExp k`, via iterated Cauchy–Schwarz. -/
private theorem expect_prod_le_dyadic_lp {α : Type*} [Fintype α] :
    ∀ {k : ℕ}, 1 ≤ k →
      ∀ (f : Fin k → α → ℝ), (∀ i a, 0 ≤ f i a) →
        𝔼 a : α, ∏ i : Fin k, f i a ≤
          ∏ i : Fin k, (𝔼 a : α, f i a ^ dyadicExp k i) ^ (1 / (dyadicExp k i : ℝ))
  | 0, hk, _, _ => by omega
  | 1, _, f, _ => by
    simp only [Fin.prod_univ_one, show dyadicExp 1 0 = 1 from rfl, Nat.cast_one, pow_one,
      div_one, Real.rpow_one, le_rfl]
  | k + 2, _, f, _ => by
    rw [Finset.expect_congr rfl fun a _ => Fin.prod_univ_castSucc (fun i : Fin (k + 2) => f i a),
      Fin.prod_univ_castSucc]
    refine (Real.expect_mul_le_sqrt_mul_sqrt univ
      (fun a => ∏ i : Fin (k + 1), f i.castSucc a) (fun a => f (Fin.last (k + 1)) a)).trans ?_
    simp_rw [← Finset.prod_pow]
    refine (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (expect_prod_le_dyadic_lp (by omega) (fun i a => f i.castSucc a ^ 2)
        fun _ _ => sq_nonneg _)) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [show dyadicExp (k + 2) (Fin.last (k + 1)) = 2 by simp [dyadicExp, Fin.last],
      Nat.cast_ofNat, ← Real.sqrt_eq_rpow,
      Real.sqrt_prod _ fun _ _ =>
        Real.rpow_nonneg (Finset.expect_nonneg fun _ _ => by positivity) _]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.expect_nonneg fun _ _ => by positivity),
      dyadicExp_castSucc (by omega) i]
    simp_rw [← pow_mul]
    congr 1
    push_cast
    ring

private def viewCastSuccEquiv {k : ℕ} {α : Type*} (i : Fin k) :
    View (fun _ : Fin (k + 1) => α) i.castSucc ≃ View (fun _ : Fin k => α) i × α where
  toFun v :=
    (fun j => v ⟨j.val.castSucc, fun h => j.property (Fin.castSucc_injective k h)⟩,
     v ⟨Fin.last k, Fin.ne_of_gt i.isLt⟩)
  invFun p j :=
    if h : j.val = Fin.last k then p.2
    else p.1 ⟨⟨j.val.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp j.val.isLt)
        (fun heq => h (Fin.ext heq))⟩,
      fun hr => j.property (Fin.ext (by simpa using congrArg Fin.val hr))⟩
  left_inv v := funext fun ⟨j, hj⟩ => by
    by_cases h : j = Fin.last k
    · subst h
      simp
    · simp only [h, ↓reduceDIte]
      exact congrArg v (Subtype.ext (Fin.ext rfl))
  right_inv p := by
    ext ⟨r, hr⟩
    · simp [Fin.castSucc_ne_last r]
    · simp

private def viewLastEquiv {k : ℕ} {α : Type*} :
    View (fun _ : Fin (k + 1) => α) (Fin.last k) ≃ (Fin k → α) where
  toFun v j := v ⟨j.castSucc, Fin.ne_of_lt j.isLt⟩
  invFun y j := y ⟨j.val.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp j.val.isLt)
    (fun h => j.property (Fin.ext h))⟩
  left_inv v := funext fun _ => congrArg v (Subtype.ext (Fin.ext rfl))
  right_inv _ := rfl

/-- Second-moment decoupling for complex expectations over finite product types. -/
private theorem expect_norm_expect_sq_le {α β : Type*} [Fintype α] [Fintype β]
    (F : α → β → ℂ) :
    𝔼 y : α, ‖𝔼 z : β, F y z‖ ^ 2 ≤
      𝔼 z : β, 𝔼 z' : β, ‖𝔼 y : α, F y z * star (F y z')‖ := by
  have hre (y : α) : ‖𝔼 z : β, F y z‖ ^ 2 = (𝔼 z : β, 𝔼 z' : β, F y z * star (F y z')).re := by
    rw [← Complex.ofReal_re (‖𝔼 z : β, F y z‖ ^ 2), ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, ← Complex.star_def,
      show star (𝔼 z : β, F y z) = 𝔼 z : β, star (F y z) by
        simp only [Fintype.expect_eq_sum_div_card, star_div₀, star_sum, star_natCast],
      Fintype.expect_mul_expect]
  simp_rw [hre]
  rw [← Complex.re_expect, Finset.expect_comm, Complex.re_expect]
  refine Finset.expect_le_expect fun _ _ => ?_
  rw [Finset.expect_comm, Complex.re_expect]
  exact Finset.expect_le_expect fun _ _ => Complex.re_le_norm _

private theorem prod_expect_norm_mul_star_rpow_le {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ι → ℕ) (a b : ∀ i, α i → ℂ) :
    ∏ i : ι, (𝔼 u : α i, ‖a i u * star (b i u)‖ ^ p i) ^ (1 / (p i : ℝ)) ≤
      (∏ i : ι, (𝔼 u : α i, ‖a i u‖ ^ (2 * p i)) ^ (1 / ((2 * p i : ℕ) : ℝ))) *
        (∏ i : ι, (𝔼 u : α i, ‖b i u‖ ^ (2 * p i)) ^ (1 / ((2 * p i : ℕ) : ℝ))) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg
    (Finset.expect_nonneg fun _ _ => by positivity) _) fun i _ => ?_
  simp_rw [norm_mul, norm_star, mul_pow]
  refine (Real.rpow_le_rpow (Finset.expect_nonneg fun _ _ => by positivity)
    (Real.expect_mul_le_sqrt_mul_sqrt _ (fun u => ‖a i u‖ ^ p i) (fun u => ‖b i u‖ ^ p i))
    (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  congr 1 <;>
  · simp_rw [← pow_mul, mul_comm (p i) 2]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.expect_nonneg fun _ _ => by positivity)]
    congr 1
    push_cast
    ring

private theorem prod_cos_abs_sub_bitVal_eq_psdKernel (k m : ℕ) (θ : Fin m → ℝ)
    (z z' : BitString m) :
    ∏ t : Fin m, Real.cos (|θ t * (bitVal ℝ (z t) - bitVal ℝ (z' t))| / (2 : ℝ) ^ k) =
      psdKernel m (fun t => Real.cos (|θ t| / (2 : ℝ) ^ k)) z z' :=
  prod_congr rfl fun t _ => by cases z t <;> cases z' t <;> simp

/-- Peeling the last coordinate of `phaseProductTensor (k + 1)` under conjugate pairing gives
`phaseProductTensor k` with difference phases `θ t * (bitVal (z t) - bitVal (z' t))`. -/
private theorem phaseProductTensor_snoc_mul_star {k m : ℕ} (θ : Fin m → ℝ)
    (y : Fin k → BitString m) (z z' : BitString m) :
    phaseProductTensor (k + 1) m θ (Fin.snoc y z) *
        star (phaseProductTensor (k + 1) m θ (Fin.snoc y z')) =
      phaseProductTensor k m (fun t => θ t * (bitVal ℝ (z t) - bitVal ℝ (z' t))) y := by
  unfold phaseProductTensor
  rw [star_prod, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_prod,
    show ∀ b : Bool, (starRingEnd ℂ) (bitVal ℂ b) = bitVal ℂ b from fun b => by cases b <;> simp,
    Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Complex.ofReal_mul,
    Complex.ofReal_sub,
    show ∀ b : Bool, (bitVal ℝ b : ℂ) = bitVal ℂ b from map_bitVal Complex.ofRealHom]
  ring

private theorem expect_rpow_viewCastSucc_sq {k m : ℕ} (hk : 1 ≤ k) (i : Fin k)
    (f : View (fun _ : Fin (k + 1) => BitString m) i.castSucc → ℂ) :
    (𝔼 z : BitString m,
        (((𝔼 u, ‖f ((viewCastSuccEquiv i).symm (u, z))‖ ^ (2 * dyadicExp k i)) ^
          (1 / ((2 * dyadicExp k i : ℕ) : ℝ))) ^ 2) ^ dyadicExp k i) ^
        (1 / (dyadicExp k i : ℝ)) =
      ((𝔼 v, ‖f v‖ ^ dyadicExp (k + 1) i.castSucc) ^
        (1 / (dyadicExp (k + 1) i.castSucc : ℝ))) ^ 2 := by
  set p : ℕ := dyadicExp k i
  have hp : ((2 * p : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero two_ne_zero (dyadicExp_pos i).ne')
  rw [Finset.expect_congr rfl fun z _ => (by
      rw [← pow_mul, ← Real.rpow_natCast,
        ← Real.rpow_mul (Finset.expect_nonneg fun _ _ => by positivity),
        one_div_mul_cancel hp, Real.rpow_one] : _ = 𝔼 u, _),
    Finset.expect_comm,
    ← Fintype.expect_prod_type fun q => ‖f ((viewCastSuccEquiv i).symm q)‖ ^ (2 * p),
    Fintype.expect_equiv (viewCastSuccEquiv i).symm _ (fun v => ‖f v‖ ^ (2 * p)) fun _ => rfl,
    dyadicExp_castSucc hk i, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (Finset.expect_nonneg fun _ _ => by positivity)]
  congr 1
  push_cast
  ring

private theorem expect_phaseProductTensor_snoc_eq (k m : ℕ) (θ : Fin m → ℝ)
    (g : ∀ i : Fin (k + 1), View (fun _ : Fin (k + 1) => BitString m) i → ℂ) :
    𝔼 x : Fin (k + 1) → BitString m,
        phaseProductTensor (k + 1) m θ x * ∏ i : Fin (k + 1), g i (view i x) =
      𝔼 y : Fin k → BitString m, g (Fin.last k) (viewLastEquiv.symm y) *
        𝔼 z : BitString m, phaseProductTensor (k + 1) m θ (Fin.snoc y z) *
          ∏ i : Fin k, g i.castSucc ((viewCastSuccEquiv i).symm (view i y, z)) := by
  rw [← Fintype.expect_fin_snoc]
  refine Finset.expect_congr rfl fun y _ => ?_
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun z _ => ?_
  have hL : view (Fin.last k) (Fin.snoc y z) = viewLastEquiv.symm y :=
    viewLastEquiv.injective <| funext fun _ => by simp [viewLastEquiv, view, Fin.snoc_castSucc]
  have hS (i : Fin k) :
      view i.castSucc (Fin.snoc y z) = (viewCastSuccEquiv i).symm (view i y, z) :=
    (viewCastSuccEquiv i).injective <| by
      ext ⟨r, hr⟩ <;> simp [viewCastSuccEquiv, view, Fin.snoc_castSucc, Fin.snoc_last]
  rw [Fin.prod_univ_castSucc, hL, prod_congr rfl fun i _ => by rw [hS i]]
  ring

private theorem expect_prod_exp_I_paritySign {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (r : Fin m → ℝ) :
    𝔼 x : Fin k → BitString m,
        ∏ t : Fin m, Complex.exp (Complex.I * (r t : ℂ) * (paritySign k (fun j => x j t) : ℂ)) =
      ((∏ t : Fin m, Real.cos (r t) : ℝ) : ℂ) := by
  rw [← Fintype.expect_equiv (Equiv.piComm fun (_ : Fin m) (_ : Fin k) => Bool) _ _ fun _ => rfl]
  simp_rw [Equiv.piComm_apply]
  rw [← prod_expect (fun (t : Fin m) (y : Fin k → Bool) =>
    Complex.exp (Complex.I * (r t : ℂ) * (paritySign k y : ℂ))), Complex.ofReal_prod]
  refine prod_congr rfl fun t _ => ?_
  let j₀ : Fin k := ⟨0, hk⟩
  rw [← Fintype.expect_expect_update _ j₀]
  refine (Finset.expect_congr rfl fun y _ => ?_).trans (Fintype.expect_const _)
  have hneg :
      paritySign k (Function.update y j₀ true) = -paritySign k (Function.update y j₀ false) := by
    simp only [paritySign, ← Finset.mul_prod_erase _ _ (mem_univ j₀), Function.update_self,
      signVal_true, signVal_false]
    rw [prod_congr (g := fun j => signVal (Function.update y j₀ false j)) rfl fun j hj => by
      simp [Function.update_of_ne (mem_erase.mp hj).1]]
    ring
  rw [Fintype.expect_bool, hneg, Complex.ofReal_cos, Complex.cos]
  rcases paritySign_mem k (Function.update y j₀ false) with h | h <;>
    simp [h, mul_comm Complex.I, add_comm]

/-- **Core PSD-kernel endpoint inequality**: for all `k ≥ 1`, `m : ℕ`, `θ : Fin m → ℝ` with
`|θ t| ≤ π`, and all complex cylinder functions `g`,
`‖𝔼 x, T_θ^(k)(x) * ∏ i, g i (view i x)‖ ≤ (∏ t, cos (|θ t| / 2 ^ k)) * ∏ i, ‖g i‖_{L_{q_k(i)}}`. -/
private theorem norm_expect_phaseProductTensor_le :
    ∀ {k : ℕ}, 1 ≤ k →
      ∀ (m : ℕ) (θ : Fin m → ℝ), (∀ t, |θ t| ≤ Real.pi) →
        ∀ (g : ∀ i : Fin k, View (fun _ : Fin k => BitString m) i → ℂ),
          ‖𝔼 x : Fin k → BitString m,
              phaseProductTensor k m θ x * ∏ i : Fin k, g i (view i x)‖ ≤
            (∏ t : Fin m, Real.cos (|θ t| / (2 : ℝ) ^ k)) *
              ∏ i : Fin k, (𝔼 v, ‖g i v‖ ^ dyadicExp k i) ^ (1 / (dyadicExp k i : ℝ))
  | 0, hk, _, _, _, _ => by omega
  | 1, _, m, θ, hθ, g => by
    have hv (v : View (fun _ : Fin 1 => BitString m) 0) :
        v = fun j => absurd (Fin.eq_zero j.val) j.prop :=
      funext fun j => absurd (Fin.eq_zero j.val) j.prop
    simp only [Fin.prod_univ_one, hv, Fintype.expect_const, show dyadicExp 1 0 = 1 from rfl,
      Nat.cast_one, pow_one, div_one, Real.rpow_one, ← Finset.expect_mul, norm_mul,
      phaseProductTensor]
    rw [Finset.expect_congr rfl fun x _ => ((prod_congr rfl fun t _ => (congrArg Complex.exp <| by
          cases h : x 0 t <;> simp [paritySign, h, ← mul_add, add_halves]).trans
            (Complex.exp_add _ _)).trans Finset.prod_mul_distrib :
        (∏ t, Complex.exp (Complex.I * (θ t : ℂ) * bitVal ℂ (x 0 t))) =
          (∏ t, Complex.exp (Complex.I * ((θ t / 2 : ℝ) : ℂ))) *
            ∏ t, Complex.exp
              (Complex.I * ((θ t / 2 : ℝ) : ℂ) * (paritySign 1 (fun j => x j t) : ℂ))),
      ← Finset.mul_expect, expect_prod_exp_I_paritySign le_rfl, norm_mul, norm_prod,
      prod_eq_one fun _ _ => Complex.norm_exp_I_mul_ofReal _, one_mul, Complex.norm_real,
      prod_congr rfl fun t _ => (by
        rw [← Real.cos_abs (θ t / 2), abs_div, abs_two] :
        Real.cos (θ t / 2) = Real.cos (|θ t| / 2))]
    exact le_of_eq (congrArg (· * _) (Real.norm_of_nonneg (prod_nonneg fun t _ => by
      simpa only [pow_one] using cos_div_two_pow_nonneg (k := 1) le_rfl (abs_nonneg _) (hθ t))))
  | k + 2, _, m, θ, hθ, g => by
    let hSide i u z := g i.castSucc ((viewCastSuccEquiv i).symm (u, z))
    let F y z := phaseProductTensor (k + 2) m θ (Fin.snoc y z) * ∏ i, hSide i (view i y) z
    let c t := Real.cos (|θ t| / (2 : ℝ) ^ (k + 1))
    have hc t : 0 ≤ c t ∧ c t ≤ 1 :=
      ⟨cos_div_two_pow_nonneg (Nat.succ_pos k) (abs_nonneg _) (hθ t), Real.cos_le_one _⟩
    let uSide (i : Fin (k + 1)) z :=
      (𝔼 u, ‖hSide i u z‖ ^ (2 * dyadicExp (k + 1) i)) ^
        (1 / ((2 * dyadicExp (k + 1) i : ℕ) : ℝ))
    let w z := ∏ i : Fin (k + 1), uSide i z
    refine le_of_sq_le_sq ?_ (mul_nonneg (prod_nonneg fun t _ =>
      cos_div_two_pow_nonneg (by omega) (abs_nonneg _) (hθ t)) (by positivity))
    calc _ ≤ (𝔼 y, ‖g (Fin.last (k + 1)) (viewLastEquiv.symm y)‖ ^ 2) *
              (𝔼 y, ‖𝔼 z, F y z‖ ^ 2) := by
          rw [expect_phaseProductTensor_snoc_eq (k + 1) m θ g]
          exact (pow_le_pow_left₀ (norm_nonneg _) ((RCLike.norm_expect_le (K := ℝ)).trans_eq
            (Finset.expect_congr rfl fun _ _ => norm_mul _ _)) 2).trans
            (Finset.expect_mul_sq_le_sq_mul_sq _ _ _)
      _ ≤ (𝔼 y, ‖g (Fin.last (k + 1)) (viewLastEquiv.symm y)‖ ^ 2) *
            ((∏ t, Real.cos (|θ t| / (2 : ℝ) ^ (k + 2))) ^ 2 *
            ∏ i, (𝔼 z, (uSide i z ^ 2) ^ dyadicExp (k + 1) i) ^
              (1 / (dyadicExp (k + 1) i : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (calc _ ≤ 𝔼 z, 𝔼 z', ‖𝔼 y, F y z * star (F y z')‖ := expect_norm_expect_sq_le F
              _ ≤ 𝔼 z, 𝔼 z', psdKernel m c z z' * w z * w z' :=
                  Finset.expect_le_expect fun z _ => Finset.expect_le_expect fun z' _ => by
                    let θ' t := θ t * (bitVal ℝ (z t) - bitVal ℝ (z' t))
                    rw [Finset.expect_congr rfl fun y _ => (by
                      dsimp only [F]
                      rw [star_mul', star_prod, ← phaseProductTensor_snoc_mul_star,
                        prod_mul_distrib]
                      ring : F y z * star (F y z') = phaseProductTensor (k + 1) m θ' y *
                        ∏ i, (hSide i (view i y) z * star (hSide i (view i y) z'))), mul_assoc]
                    have hih := norm_expect_phaseProductTensor_le (Nat.succ_pos k) m θ'
                      (fun t => by
                        cases h1 : z t <;> cases h2 : z' t <;>
                          simp [θ', h1, h2, Real.pi_pos.le, hθ t])
                      (fun i u => hSide i u z * star (hSide i u z'))
                    rw [prod_cos_abs_sub_bitVal_eq_psdKernel] at hih
                    exact hih.trans (mul_le_mul_of_nonneg_left
                      (prod_expect_norm_mul_star_rpow_le (dyadicExp (k + 1))
                        (fun i u => hSide i u z) (fun i u => hSide i u z'))
                      (prod_nonneg fun t _ => ite_nonneg zero_le_one (hc t).1))
              _ ≤ (∏ t, (1 + c t) / 2) * 𝔼 z, w z ^ 2 := expect_psdKernel_mul_le m c hc w
              _ ≤ _ := by
                  dsimp only [c, w]
                  rw [prod_congr rfl fun _ _ => half_one_add_cos_div_two_pow _ _, Finset.prod_pow,
                    Finset.expect_congr rfl fun _ _ => (Finset.prod_pow _ _ _).symm]
                  exact mul_le_mul_of_nonneg_left
                    (expect_prod_le_dyadic_lp (Nat.succ_pos k) _ fun _ _ => sq_nonneg _)
                    (sq_nonneg _))
            (Finset.expect_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by
          dsimp only [uSide, hSide]
          rw [prod_congr rfl fun i _ => expect_rpow_viewCastSucc_sq (Nat.succ_pos k) i _,
            Finset.prod_pow,
            Fintype.expect_equiv viewLastEquiv.symm _
              (fun v => ‖g (Fin.last (k + 1)) v‖ ^ 2) fun _ => rfl,
            Fin.prod_univ_castSucc (n := k + 1), mul_pow, mul_pow,
            show dyadicExp (k + 2) (Fin.last (k + 1)) = 2 by simp [dyadicExp, Fin.last],
            Nat.cast_ofNat, ← Real.sqrt_eq_rpow,
            Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)]
          ring

end PSDKernelIteration

/-! ### Exact uniform complex discrepancy and `μ_NOF^ℂ` of mixed phase-product tensors -/

section ExactPhaseProduct

/-- **Exact uniform complex NOF discrepancy of mixed phase-product tensors**:
for every `k ≥ 2`, `m : ℕ`, and `β : Fin m → ℝ` with `β t ∈ [0, 2π]`,
`disc_unif^ℂ(T_β^(k)) = ∏ t, cos (min (β t) (2π - β t) / 2 ^ k)`. -/
theorem complexDiscrepancyUnif_phaseProductTensor {k : ℕ} (hk : 2 ≤ k) (m : ℕ)
    (β : Fin m → ℝ) (hβ : ∀ t, 0 ≤ β t ∧ β t ≤ 2 * Real.pi) :
    complexDiscrepancyUnif (phaseProductTensor k m β) =
      ∏ t : Fin m, Real.cos (foldedAngle (β t) / (2 : ℝ) ^ k) := by
  let θ t := signedAngle (β t)
  have hθ_abs t : |θ t| = foldedAngle (β t) := abs_signedAngle_eq (hβ t).1 (hβ t).2
  have hcos_nn : 0 ≤ ∏ t : Fin m, Real.cos (foldedAngle (β t) / (2 : ℝ) ^ k) :=
    prod_nonneg fun t _ => cos_div_two_pow_nonneg (by omega)
      (foldedAngle_nonneg (hβ t).1 (hβ t).2) (foldedAngle_le_pi _)
  refine le_antisymm (complexDiscrepancyUnif_le fun g hg => ?_) ?_
  · rw [show phaseProductTensor k m β = phaseProductTensor k m θ from
      funext (phaseProductTensor_eq_signed k m β)]
    refine (norm_expect_phaseProductTensor_le (by omega : 1 ≤ k) m θ
      (fun t => (hθ_abs t).trans_le (foldedAngle_le_pi _)) g).trans (by
      simp_rw [hθ_abs]
      refine mul_le_of_le_one_right hcos_nn
        (Finset.prod_le_one₀
          (fun _ _ => Real.rpow_nonneg (Finset.expect_nonneg fun _ _ => by positivity) _)
          fun i _ => (Real.rpow_le_rpow (Finset.expect_nonneg fun _ _ => by positivity)
            ((Finset.expect_le_expect fun v _ => pow_le_one₀ (norm_nonneg _) (hg i v)).trans_eq
              (Fintype.expect_const _)) (by positivity)).trans_eq (Real.one_rpow _)))
  · let g (i : Fin k) (v : View (fun _ : Fin k => BitString m) i) : ℂ :=
      ∏ t : Fin m,
        Complex.exp (Complex.I * ((-(θ t) * telescopingShare k i (fun j => v j t) : ℝ) : ℂ))
    have hle := norm_expect_mul_prod_le_complexDiscrepancyUnif (phaseProductTensor k m β) g
      fun _ _ => (norm_prod _ _).le.trans_eq
        (prod_eq_one fun _ _ => Complex.norm_exp_I_mul_ofReal _)
    rw [show 𝔼 x, phaseProductTensor k m β x * ∏ i, g i (view i x) =
        ((∏ t : Fin m, Real.cos (foldedAngle (β t) / (2 : ℝ) ^ k) : ℝ) : ℂ) by
      rw [Finset.expect_congr rfl fun x _ => (by
        rw [phaseProductTensor_eq_signed]
        simp only [phaseProductTensor, g]
        rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
        refine prod_congr rfl fun t _ => ?_
        have hview (i : Fin k) : (fun j => view i x j t) = view i (fun j => x j t) := rfl
        simp_rw [hview]
        rw [prod_exp_I_telescopingShare, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring : _ = ∏ t, Complex.exp (Complex.I * ((θ t / (2 : ℝ) ^ k : ℝ) : ℂ) *
          (paritySign k (fun j => x j t) : ℂ))), expect_prod_exp_I_paritySign (by omega : 1 ≤ k)]
      exact congrArg _ (prod_congr rfl fun t _ => by
        rw [← Real.cos_abs (θ t / (2 : ℝ) ^ k), abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), hθ_abs t]),
      Complex.norm_real, Real.norm_of_nonneg hcos_nn] at hle
    exact hle

/-- **Sharp complex discrepancy bound for `NOF.gip`**: for every `k ≥ 2` and `m : ℕ`,
`disc_unif(GIP_{k,m}) ≤ cos (π / 2 ^ k) ^ m`. -/
theorem discrepancy_gip_le_cos_pow {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    discrepancy (PMF.uniformOfFintype (Fin k → BitString m)) gip ≤
      Real.cos (Real.pi / (2 : ℝ) ^ k) ^ m := by
  refine (discrepancy_le_complexDiscrepancy _ _).trans_eq ?_
  rw [show (fun x : Fin k → BitString m => (signVal (gip x) : ℂ)) =
      phaseProductTensor k m (fun _ => Real.pi) from
    funext fun x => (phaseProductTensor_pi_eq_signVal_gip k m x).symm]
  change complexDiscrepancyUnif _ = _
  simpa only [foldedAngle_pi, prod_const, card_univ, Fintype.card_fin] using
    complexDiscrepancyUnif_phaseProductTensor hk m (fun _ => Real.pi)
      fun _ => ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩

/-- Single-coordinate exponential convex-combination identity for `phaseProductTensor`. -/
private theorem phaseProduct_single_coord_decomp (k : ℕ) (hk : 2 ≤ k) {α σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (y : Fin k → Bool) :
    let M : ℝ := (2 : ℝ) ^ k
    let a : ℝ := Real.sin ((2 * Real.pi - α) / M) / Real.sin (2 * Real.pi / M)
    let b : ℝ := Real.sin (α / M) / Real.sin (2 * Real.pi / M)
    (a : ℂ) * ∏ i : Fin k,
          Complex.exp (Complex.I * ((σ * α * telescopingShare k i (view i y) : ℝ) : ℂ)) +
        (b : ℂ) * ∏ i : Fin k, Complex.exp
          (Complex.I * ((σ * (α - 2 * Real.pi) * telescopingShare k i (view i y) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((σ * α : ℝ) : ℂ) * ∏ j : Fin k, bitVal ℂ (y j)) := by
  intro M a b
  have hsin_ne : Real.sin (2 * Real.pi / M) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_le_div₀ (by linarith [Real.pi_pos]) le_rfl (by norm_num)
        (four_le_two_pow hk)).trans_lt (by linarith [Real.pi_pos]))).ne'
  rw [prod_exp_I_telescopingShare, prod_exp_I_telescopingShare,
    show Complex.exp (Complex.I * ((σ * (α - 2 * Real.pi) : ℝ) : ℂ) * ∏ j, bitVal ℂ (y j)) =
      Complex.exp (Complex.I * ((σ * α : ℝ) : ℂ) * ∏ j, bitVal ℂ (y j)) by
      rw [← bitVal_prod, show σ * (α - 2 * Real.pi) =
          σ * α + (if σ = 1 then (-1 : ℤ) else 1) * (2 * Real.pi) by
        rcases hσ with rfl | rfl <;> norm_num <;> ring, exp_I_add_two_pi_int_bitVal]]
  set ε : ℝ := σ * paritySign k y
  have hε : ε = 1 ∨ ε = -1 := by
    rcases hσ with rfl | rfl <;> rcases paritySign_mem k y with h | h <;> simp [ε, h]
  rw [show -Complex.I * ((σ * α : ℝ) : ℂ) * ((paritySign k y / M : ℝ) : ℂ) =
      ((-(ε * (α / M)) : ℝ) : ℂ) * Complex.I by
        simp only [ε]
        push_cast
        ring,
    show -Complex.I * ((σ * (α - 2 * Real.pi) : ℝ) : ℂ) * ((paritySign k y / M : ℝ) : ℂ) =
      ((ε * ((2 * Real.pi - α) / M) : ℝ) : ℂ) * Complex.I by
        simp only [ε]
        push_cast
        ring]
  simp only [a, b, Complex.ofReal_div]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_eq_iff (Complex.ofReal_ne_zero.mpr hsin_ne)]
  suffices htrig : (Real.sin ((2 * Real.pi - α) / M) : ℂ) *
        Complex.exp (((-(ε * (α / M)) : ℝ) : ℂ) * Complex.I) +
      (Real.sin (α / M) : ℂ) *
        Complex.exp (((ε * ((2 * Real.pi - α) / M) : ℝ) : ℂ) * Complex.I) =
      (Real.sin (2 * Real.pi / M) : ℂ) by
    linear_combination Complex.exp (Complex.I * ((σ * α : ℝ) : ℂ) * ∏ j, bitVal ℂ (y j)) * htrig
  rw [show 2 * Real.pi / M = α / M + (2 * Real.pi - α) / M by ring]
  apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.mul_im,
        zero_mul, sub_zero]
      rcases hε with h | h <;> rw [h] <;> simp [Real.sin_add] <;> ring

/-- Explicit `2 ^ m`-term cylinder-intersection decomposition achieving the exact `μ_NOF^ℂ` upper
bound for `phaseProductTensor k m β`. -/
private theorem hasComplexCylinderDecomp_phaseProductTensor {k : ℕ} (hk : 2 ≤ k) (m : ℕ)
    (β : Fin m → ℝ) (hβ : ∀ t, 0 ≤ β t ∧ β t ≤ 2 * Real.pi) :
    HasComplexCylinderDecomp
      (∏ t : Fin m,
        Real.cos ((Real.pi - foldedAngle (β t)) / (2 : ℝ) ^ k) /
          Real.cos (Real.pi / (2 : ℝ) ^ k))
      (phaseProductTensor k m β) := by
  set M : ℝ := (2 : ℝ) ^ k
  have hM4 : (4 : ℝ) ≤ M := four_le_two_pow hk
  have hsin_pos : 0 < Real.sin (2 * Real.pi / M) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_le_div₀ (by linarith [Real.pi_pos]) le_rfl (by norm_num) hM4).trans_lt
        (by linarith [Real.pi_pos]))
  let w (t : Fin m) (bit : Bool) : ℝ :=
    Real.sin ((if bit then foldedAngle (β t) else 2 * Real.pi - foldedAngle (β t)) / M) /
      Real.sin (2 * Real.pi / M)
  have hw_bit (t : Fin m) (bit : Bool) : 0 ≤ w t bit := by
    have h0 := foldedAngle_nonneg (hβ t).1 (hβ t).2
    have hpi := foldedAngle_le_pi (β t)
    refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg ?_ (by positivity))
      ((div_le_div₀ (by linarith [Real.pi_pos] : 0 ≤ 2 * Real.pi) ?_ (by norm_num) hM4).trans
        (by linarith [Real.pi_pos]))) hsin_pos.le
    all_goals cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [Real.pi_pos]
  let phi (t : Fin m) (bit : Bool) : ℝ :=
    if bit then phaseSign (β t) * (foldedAngle (β t) - 2 * Real.pi)
    else phaseSign (β t) * foldedAngle (β t)
  let e : Fin (Fintype.card (BitString m)) ≃ BitString m := (Fintype.equivFin (BitString m)).symm
  refine ⟨Fintype.card (BitString m), fun ℓ => ((∏ t : Fin m, w t (e ℓ t) : ℝ) : ℂ),
    fun ℓ i v => ∏ t : Fin m, Complex.exp
      (Complex.I * ((phi t (e ℓ t) * telescopingShare k i (fun j => v j t) : ℝ) : ℂ)),
    fun _ _ _ => (norm_prod _ _).le.trans_eq
      (prod_eq_one fun _ _ => Complex.norm_exp_I_mul_ofReal _), ?_, ?_⟩
  · rw [Equiv.sum_comp e fun s : BitString m => ‖((∏ t : Fin m, w t (s t) : ℝ) : ℂ)‖]
    simp_rw [Complex.norm_real, Real.norm_of_nonneg (prod_nonneg fun t _ => hw_bit t _),
      ← Fintype.prod_sum fun (t : Fin m) (bit : Bool) => w t bit]
    refine le_of_eq (prod_congr rfl fun t _ => ?_)
    rw [Fintype.sum_bool, add_comm]
    simp only [w, Bool.false_eq_true, ↓reduceIte]
    rw [← add_div, Real.sin_add_sin, show 2 * Real.pi / M = 2 * (Real.pi / M) by ring,
      Real.sin_two_mul,
      show ((2 * Real.pi - foldedAngle (β t)) / M + foldedAngle (β t) / M) / 2 =
        Real.pi / M by ring,
      show ((2 * Real.pi - foldedAngle (β t)) / M - foldedAngle (β t) / M) / 2 =
        (Real.pi - foldedAngle (β t)) / M by ring]
    exact mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi
      (by positivity) (div_lt_self Real.pi_pos (by linarith))).ne')
  · intro x
    dsimp only
    rw [Equiv.sum_comp e fun s : BitString m => ((∏ t, w t (s t) : ℝ) : ℂ) *
        ∏ i, ∏ t, Complex.exp
          (Complex.I * ((phi t (s t) * telescopingShare k i (fun j => view i x j t) : ℝ) : ℂ)),
      sum_congr rfl fun _ _ => by rw [Complex.ofReal_prod, prod_comm, ← prod_mul_distrib],
      ← Fintype.prod_sum fun (t : Fin m) (bit : Bool) => (w t bit : ℂ) *
        ∏ i, Complex.exp
          (Complex.I * ((phi t bit * telescopingShare k i (fun j => view i x j t) : ℝ) : ℂ)),
      phaseProductTensor_eq_signed]
    refine prod_congr rfl fun t _ => ?_
    dsimp only
    rw [Fintype.sum_bool, add_comm, ← phaseSign_mul_foldedAngle (β t)]
    exact (phaseProduct_single_coord_decomp k hk (phaseSign_mem (β t)) (fun j => x j t)).symm

/-- Matching duality lower bound on `complexCylinderNorm (phaseProductTensor k m β)`. -/
private theorem le_complexCylinderNorm_phaseProductTensor {k : ℕ} (hk : 2 ≤ k) (m : ℕ)
    (β : Fin m → ℝ) (hβ : ∀ t, 0 ≤ β t ∧ β t ≤ 2 * Real.pi) :
    ENNReal.ofReal (∏ t : Fin m,
        Real.cos ((Real.pi - foldedAngle (β t)) / (2 : ℝ) ^ k) /
          Real.cos (Real.pi / (2 : ℝ) ^ k)) ≤
      complexCylinderNorm (phaseProductTensor k m β) := by
  set M : ℝ := (2 : ℝ) ^ k
  let uGauge (i : Fin k) (v : View (fun _ : Fin k => BitString m) i) : ℂ := ∏ t : Fin m,
    Complex.exp (Complex.I * ((phaseSign (β t) * (foldedAngle (β t) - Real.pi) *
      telescopingShare k i (fun j => v j t) : ℝ) : ℂ))
  let A (x : Fin k → BitString m) : ℂ :=
    phaseProductTensor k m (fun _ => Real.pi) x * ∏ i : Fin k, uGauge i (view i x)
  have hdiscA : complexDiscrepancyUnif A = Real.cos (Real.pi / M) ^ m := by
    rw [complexDiscrepancyUnif_mul_unitCylinder _ uGauge (fun _ _ =>
        (norm_prod _ _).trans (prod_eq_one fun _ _ => Complex.norm_exp_I_mul_ofReal _)),
      complexDiscrepancyUnif_phaseProductTensor hk m (fun _ => Real.pi)
        fun _ => ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩]
    simp [foldedAngle_pi, M]
  have hinner : 𝔼 x : Fin k → BitString m, star (phaseProductTensor k m β x) * A x =
      ((∏ t : Fin m, Real.cos ((Real.pi - foldedAngle (β t)) / M) : ℝ) : ℂ) := by
    rw [Finset.expect_congr rfl fun x _ => (by
        rw [phaseProductTensor_eq_signed]
        simp only [phaseProductTensor, A, uGauge, star_prod]
        rw [Finset.prod_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine prod_congr rfl fun t _ => ?_
        have hview (i : Fin k) : (fun j => view i x j t) = view i (fun j => x j t) := rfl
        simp_rw [hview]
        rw [prod_exp_I_telescopingShare, Complex.star_def, ← Complex.exp_conj, ← bitVal_prod,
          show Complex.exp (Complex.I * (Real.pi : ℂ) * bitVal ℂ (∏ j, x j t)) =
            Complex.exp
              (Complex.I * ((phaseSign (β t) * Real.pi : ℝ) : ℂ) * bitVal ℂ (∏ j, x j t)) by
            cases ∏ j, x j t <;> rcases phaseSign_mem (β t) with h | h <;>
              simp [h, mul_comm Complex.I, Complex.exp_pi_mul_I, Complex.exp_neg],
          bitVal_prod, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_prod,
          show ∀ b : Bool, (starRingEnd ℂ) (bitVal ℂ b) = bitVal ℂ b from
            fun b => by cases b <;> simp,
          ← phaseSign_mul_foldedAngle (β t)]
        dsimp only [M]
        push_cast
        ring : _ = ∏ t, Complex.exp
          (Complex.I * ((phaseSign (β t) * (Real.pi - foldedAngle (β t)) / M : ℝ) : ℂ) *
          (paritySign k (fun j => x j t) : ℂ))),
      expect_prod_exp_I_paritySign (by omega : 1 ≤ k)]
    exact congrArg _ (prod_congr rfl fun t _ => by
      rcases phaseSign_mem (β t) with h | h <;> rw [h] <;>
        simp only [one_mul, neg_mul, neg_div, Real.cos_neg])
  have hdual := norm_expect_conj_mul_le_complexCylinderNorm_mul
    (hk.trans_eq (Fintype.card_fin k).symm) (phaseProductTensor k m β) A
  rw [hinner, hdiscA, Complex.norm_real, Real.norm_of_nonneg (prod_nonneg fun t _ =>
    cos_div_two_pow_nonneg (by omega) (by linarith [foldedAngle_le_pi (β t)])
      (by linarith [foldedAngle_nonneg (hβ t).1 (hβ t).2]))] at hdual
  have hpos : (0 : ℝ) < Real.cos (Real.pi / M) ^ m := pow_pos (cos_pi_div_two_pow_pos hk) m
  rw [Finset.prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    ENNReal.ofReal_div_of_pos hpos,
    ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
  exact hdual

/-- **Exact complex cylinder-intersection norm `μ_NOF^ℂ` of mixed phase-product tensors**:
for every `k ≥ 2`, `m : ℕ`, and `β : Fin m → ℝ` with `β t ∈ [0, 2π]`,
`μ_NOF^ℂ(T_β^(k)) = ∏ t, cos ((π - min (β t) (2π - β t)) / 2 ^ k) / cos (π / 2 ^ k)`. -/
theorem complexCylinderNorm_phaseProductTensor {k : ℕ} (hk : 2 ≤ k) (m : ℕ)
    (β : Fin m → ℝ) (hβ : ∀ t, 0 ≤ β t ∧ β t ≤ 2 * Real.pi) :
    complexCylinderNorm (phaseProductTensor k m β) =
      ENNReal.ofReal (∏ t : Fin m,
        Real.cos ((Real.pi - foldedAngle (β t)) / (2 : ℝ) ^ k) /
          Real.cos (Real.pi / (2 : ℝ) ^ k)) :=
  le_antisymm (complexCylinderNorm_le (hasComplexCylinderDecomp_phaseProductTensor hk m β hβ))
    (le_complexCylinderNorm_phaseProductTensor hk m β hβ)

end ExactPhaseProduct

end Cslib.Communication.NOF
