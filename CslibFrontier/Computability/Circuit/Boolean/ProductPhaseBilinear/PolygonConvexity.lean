/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product-Phase Bilinear Correlation and Dyadic Circumscribed Polygon Convexity

Defines the product-phase bilinear correlation functional `productPhaseBilinear` (`I(z, w; M)`),
its angular form `productPhaseBilinearAngle` (`I(α, β; M)`), and supremum `productPhaseLambda`
(`Λ(M)`), and proves circumscribed polygon convexity and multilinear dominance:

1. **General 2D support-function containment (`mem_convexHull_of_support_gt_one`)** and
   **coordinate-wise multilinear dominance (`productPhaseLambda_le_max_of_unitDisk_subset`)**:
   whenever a finite vertex set `V ⊆ ℂ` has the closed unit disk inside its convex hull,
   `Λ(M) ≤ max_{z, w ∈ V^k} ‖I(z, w; M)‖`.
2. **Regular circumscribed `L`-gon (`L ≥ 12`)**: any `1 / (4 L²)`-perturbation of the scaled
   regular `L`-gon `idealRegularVertex L` covers the closed unit disk, has modulus at most
   `exp(12 / L²)`, and dominates `Λ(M)`.
3. **Explicit integer-division dyadic stereographic polygon (`L ≥ 20`)**:
   `stereographicDyadicInt L` produces `4 * (L / 4) ≤ L` Gaussian integers divided by
   `D = 2 ^ (2 * Nat.clog 2 L + 4)` whose convex hull contains the closed unit disk and whose
   vertices satisfy `‖v‖ ≤ exp(12 / L²)`, avoiding transcendental approximations in executable
   algorithms.

## Main definitions

* `Cslib.Circuits.Boolean.ProductPhaseBilinear.zmod2Sign`: real sign `(-1) ^ b` for `b : ZMod 2`.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.productPhaseBilinear`: multilinear form
  `I(z, w; M)`.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.productPhaseBilinearAngle`: angular evaluation
  `I(e^{i α}, e^{i β}; M)`.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.productPhaseLambda`: supremum `Λ(M)`.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.idealRegularVertex`: scaled regular `L`-gon vertex.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.dyadicPrecision`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.dyadicScale`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.stereographicQuadPair`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.stereographicDyadicInt`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.stereographicDyadicVertex`: explicit dyadic
  Gaussian-rational circumscribed polygon of size `4 * (L / 4) ≤ L`.

## Main results

* `Cslib.Circuits.Boolean.ProductPhaseBilinear.productPhaseLambda_le_one`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.norm_productPhaseBilinearAngle_le_lambda`:
  basic properties of `Λ(M)`.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.mem_convexHull_of_support_gt_one`:
  closed unit disk containment from a uniform support-function margin `> 1`.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.productPhaseLambda_le_max_of_unitDisk_subset`:
  multilinear dominance over any finite vertex set whose convex hull covers the unit disk.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.norm_le_one_mem_convexHull_regular`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.norm_regular_vertex_le_exp`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.productPhaseLambda_le_max_regular`:
  regular `L`-gon convexity, modulus bound, and multilinear dominance for `L ≥ 12`.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.norm_le_one_mem_convexHull_stereographic`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.norm_stereographic_vertex_le_exp`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.productPhaseLambda_le_max_stereographic`:
  explicit dyadic stereographic polygon convexity, modulus bound, and multilinear dominance for
  `L ≥ 20`.
-/

public section

namespace Cslib.Circuits.Boolean.ProductPhaseBilinear

open Finset Matrix

/-! ### 1. Product-phase bilinear correlation `I(z, w; M)` and `Λ(M)` -/

/-- Real sign `(-1) ^ b` of `b : ZMod 2` (`0 ↦ 1`, `1 ↦ -1`). -/
@[expose] def zmod2Sign (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

@[simp] theorem zmod2Sign_zero : zmod2Sign 0 = 1 := rfl

@[simp] theorem zmod2Sign_one : zmod2Sign 1 = -1 := by
  simp [zmod2Sign]

theorem abs_zmod2Sign (b : ZMod 2) : |zmod2Sign b| = 1 := by
  unfold zmod2Sign
  split_ifs <;> norm_num

theorem zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  have ha := a.val_lt
  have hb := b.val_lt
  simp only [zmod2Sign, ← ZMod.val_eq_zero, ZMod.val_add]
  split_ifs <;> first | omega | norm_num

theorem zmod2Sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmod2Sign (∑ i ∈ s, f i) = ∏ i ∈ s, zmod2Sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod2Sign_add, ih]

/-- Multilinear product-phase bilinear correlation
`I(z, w; M) = 4^(-k) * ∑ x y, (∏ i, w_i^{x_i}) * (∏ j, z_j^{y_j}) * (-1)^{xᵀ M y}`. -/
@[expose] noncomputable def productPhaseBilinear {k : ℕ} (z w : Fin k → ℂ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) : ℂ :=
  ((4 : ℂ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ y : Fin k → ZMod 2,
    (∏ i : Fin k, w i ^ (x i).val) * (∏ j : Fin k, z j ^ (y j).val) *
      ((zmod2Sign (dotProduct x (M.mulVec y)) : ℝ) : ℂ)

/-- Angular product-phase bilinear correlation `I(e^{i α}, e^{i β}; M)`. -/
@[expose] noncomputable def productPhaseBilinearAngle {k : ℕ} (α β : Fin k → ℝ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) : ℂ :=
  productPhaseBilinear (fun j => Complex.exp ((α j : ℂ) * Complex.I))
    (fun i => Complex.exp ((β i : ℂ) * Complex.I)) M

/-- Supremum product-phase bilinear correlation `Λ(M) = sup_{α, β ∈ ℝ^k} ‖I(α, β; M)‖`. -/
@[expose] noncomputable def productPhaseLambda {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) : ℝ :=
  sSup (Set.range fun p : (Fin k → ℝ) × (Fin k → ℝ) =>
    ‖productPhaseBilinearAngle p.1 p.2 M‖)

theorem norm_productPhaseBilinear_le_prod {k : ℕ} {z w : Fin k → ℂ} {B : ℝ}
    (hz : ∀ j, ‖z j‖ ≤ B) (hw : ∀ i, ‖w i‖ ≤ B) (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ‖productPhaseBilinear z w M‖ ≤ max 1 B ^ (2 * k) := by
  have hprod_le (f : Fin k → ℂ) (hf : ∀ i, ‖f i‖ ≤ B) (x : Fin k → ZMod 2) :
      ∏ i : Fin k, ‖f i ^ (x i).val‖ ≤ max 1 B ^ k :=
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (g := fun _ => max 1 B) fun i _ => by
      have := (x i).val_lt
      rcases (by omega : (x i).val = 0 ∨ (x i).val = 1) with h | h
      · simp [h]
      · simpa [h] using (hf i).trans (le_max_right 1 B)).trans_eq (by simp)
  have hterm (x y : Fin k → ZMod 2) :
      ‖(∏ i : Fin k, w i ^ (x i).val) * (∏ j : Fin k, z j ^ (y j).val) *
          ((zmod2Sign (dotProduct x (M.mulVec y)) : ℝ) : ℂ)‖ ≤ max 1 B ^ (2 * k) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_zmod2Sign, mul_one,
      norm_prod, norm_prod, two_mul, pow_add]
    exact mul_le_mul (hprod_le w hw x) (hprod_le z hz y) (by positivity) (by positivity)
  unfold productPhaseBilinear
  rw [norm_mul, norm_inv, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun x _ =>
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun y _ => hterm x y)
    (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  field_simp

theorem norm_productPhaseBilinearAngle_le_one {k : ℕ} (α β : Fin k → ℝ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ‖productPhaseBilinearAngle α β M‖ ≤ 1 := by
  simpa only [productPhaseBilinearAngle, max_self, one_pow] using
    norm_productPhaseBilinear_le_prod (B := 1)
      (fun j => (Complex.norm_exp_ofReal_mul_I (α j)).le)
      (fun i => (Complex.norm_exp_ofReal_mul_I (β i)).le) M

theorem norm_productPhaseBilinearAngle_le_lambda {k : ℕ} (α β : Fin k → ℝ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ‖productPhaseBilinearAngle α β M‖ ≤ productPhaseLambda M :=
  le_csSup ⟨1, fun _ ⟨⟨α', β'⟩, h⟩ => h ▸ norm_productPhaseBilinearAngle_le_one α' β' M⟩
    ⟨(α, β), rfl⟩

theorem productPhaseLambda_nonneg {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    0 ≤ productPhaseLambda M :=
  (norm_nonneg _).trans (norm_productPhaseBilinearAngle_le_lambda 0 0 M)

theorem productPhaseLambda_le_one {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    productPhaseLambda M ≤ 1 :=
  csSup_le (Set.range_nonempty _)
    (fun _ ⟨⟨α, β⟩, h⟩ => h ▸ norm_productPhaseBilinearAngle_le_one α β M)

/-! ### 2. General 2D support-function convex hull containment & multilinear dominance -/

/-- **2D support-function containment**: if a nonempty finite set `S : Finset ℂ` has support
function strictly greater than `1` in every unit direction `ω` (`‖ω‖ = 1`), then the closed unit
disk `{ζ : ℂ | ‖ζ‖ ≤ 1}` is contained in `convexHull ℝ (S : Set ℂ)`. -/
theorem mem_convexHull_of_support_gt_one {S : Finset ℂ} (hS : S.Nonempty)
    (hsupp : ∀ ω : ℂ, ‖ω‖ = 1 → ∃ v ∈ S, (1 : ℝ) < (starRingEnd ℂ ω * v).re)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : ζ ∈ convexHull ℝ (S : Set ℂ) := by
  by_contra hnot
  obtain ⟨p, hpK, hpmin⟩ := (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).exists_isMinOn
    (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hS))
    ((Complex.continuous_normSq.comp (continuous_const.sub continuous_id)).continuousOn :
      ContinuousOn (fun q : ℂ => Complex.normSq (ζ - q)) (convexHull ℝ (S : Set ℂ)))
  have hnorm_pos : 0 < ‖ζ - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hnot (h ▸ hpK))
  set ω : ℂ := ((‖ζ - p‖⁻¹ : ℝ) : ℂ) * (ζ - p)
  have hω : ‖ω‖ = 1 := by simp [ω, inv_mul_cancel₀ hnorm_pos.ne']
  obtain ⟨v, hvS, hv_gt⟩ := hsupp ω hω
  have hvar : (starRingEnd ℂ (ζ - p) * (v - p)).re ≤ 0 := by
    by_contra hlt
    push Not at hlt
    set d : ℝ := (starRingEnd ℂ (ζ - p) * (v - p)).re
    set t : ℝ := min 1 (d / (Complex.normSq (v - p) + 1))
    have hden : 0 < Complex.normSq (v - p) + 1 := by linarith [Complex.normSq_nonneg (v - p)]
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hlt hden)
    have ht1 : t ≤ 1 := min_le_left _ _
    have htd : t * (Complex.normSq (v - p) + 1) ≤ d := (le_div_iff₀ hden).mp (min_le_right _ _)
    have hle := hpmin ((convex_convexHull ℝ _) hpK (subset_convexHull ℝ _ hvS)
      (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t))
    simp only [Set.mem_ofPred_eq, Function.comp_apply, Pi.sub_apply, id_eq] at hle
    have hexp : Complex.normSq (ζ - ((1 - t) • p + t • v)) =
        Complex.normSq (ζ - p) - 2 * t * d + t ^ 2 * Complex.normSq (v - p) := by
      simp [d, Complex.normSq_apply, Complex.real_smul]
      ring
    nlinarith only [ht0, htd, hle, hexp, Complex.normSq_nonneg (v - p)]
  have hω_sub : (starRingEnd ℂ ω * (v - p)).re ≤ 0 :=
    (by simp [ω, mul_assoc] : (starRingEnd ℂ ω * (v - p)).re = _).trans_le
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnorm_pos.le) hvar)
  have hω_ζp : (starRingEnd ℂ ω * (ζ - p)).re = ‖ζ - p‖ := by
    rw [show starRingEnd ℂ ω * (ζ - p) = ((‖ζ - p‖⁻¹ * ‖ζ - p‖ ^ 2 : ℝ) : ℂ) by
        simp only [ω, map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul',
          Complex.ofReal_pow, Complex.ofReal_mul],
      Complex.ofReal_re]
    field_simp
  have hω_ζ : (starRingEnd ℂ ω * ζ).re ≤ 1 :=
    (Complex.re_le_norm _).trans (by simpa [Complex.norm_conj, hω] using hζ)
  simp only [mul_sub, Complex.sub_re] at hω_sub hω_ζp
  linarith

private theorem productPhaseBilinear_transpose {k : ℕ} (z w : Fin k → ℂ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    productPhaseBilinear w z Mᵀ = productPhaseBilinear z w M := by
  have hdp (x y : Fin k → ZMod 2) : dotProduct y (Mᵀ.mulVec x) = dotProduct x (M.mulVec y) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  sum_ring [productPhaseBilinear, hdp]

private theorem multilinear_replace_left {k : ℕ} {S : Finset ℂ} (hS : S.Nonempty)
    (hcov : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ ∈ convexHull ℝ (S : Set ℂ))
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w : Fin k → ℂ) :
    ∀ (m : ℕ), m ≤ k → ∀ (z : Fin k → ℂ),
      (∀ j : Fin k, ‖z j‖ ≤ 1) →
      ∃ z' : Fin k → ℂ, (∀ j : Fin k, j.val < m → z' j ∈ S) ∧
        (∀ j : Fin k, m ≤ j.val → z' j = z j) ∧
        ‖productPhaseBilinear z w M‖ ≤ ‖productPhaseBilinear z' w M‖
  | 0, _, z, _ => ⟨z, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl, le_rfl⟩
  | m + 1, hm, z, hz => by
    obtain ⟨z₁, hz₁S, hz₁eq, hle₁⟩ := multilinear_replace_left hS hcov M w m (by omega) z hz
    let j₀ : Fin k := ⟨m, hm⟩
    let f (c : ℂ) := productPhaseBilinear (Function.update z₁ j₀ c) w M
    have haff (c : ℂ) : f c = f 0 + (f 1 - f 0) * c := by
      have hpow (b : ZMod 2) :
          c ^ b.val = (0 : ℂ) ^ b.val + ((1 : ℂ) ^ b.val - (0 : ℂ) ^ b.val) * c := by
        have := b.val_lt
        rcases (by omega : b.val = 0 ∨ b.val = 1) with h | h <;> simp [h]
      have hprod (y : Fin k → ZMod 2) (d : ℂ) :
          ∏ j : Fin k, Function.update z₁ j₀ d j ^ (y j).val =
            d ^ (y j₀).val * ∏ j ∈ univ.erase j₀, z₁ j ^ (y j).val := by
        rw [← Finset.mul_prod_erase univ _ (mem_univ j₀), Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (mem_erase.mp hj).1])
      simp only [f, productPhaseBilinear, hprod]
      simp_rw [hpow]
      sum_ring
    obtain ⟨μ, hμ0, hμ1, hcm⟩ :=
      Finset.convexHull_eq (R := ℝ) S ▸ hcov (z₁ j₀) (hz₁eq j₀ le_rfl ▸ hz j₀)
    obtain ⟨v, hvS, hvmax⟩ := S.exists_max_image (fun v => ‖f v‖) hS
    refine ⟨Function.update z₁ j₀ v, fun j hj => ?_, fun j hj => ?_, hle₁.trans ?_⟩
    · by_cases hjm : j = j₀
      · simpa [hjm] using hvS
      · exact (Function.update_of_ne hjm _ _).symm ▸ hz₁S j (by grind)
    · rw [Function.update_of_ne (by grind), hz₁eq j (by omega)]
    · have h1 : (∑ u ∈ S, (μ u : ℂ)) = 1 := by exact_mod_cast hμ1
      have h2 : ∑ u ∈ S, (μ u : ℂ) * u = z₁ j₀ := by
        simpa [Finset.centerMass_eq_of_sum_1 _ _ hμ1, Complex.real_smul] using hcm
      have hlin : productPhaseBilinear z₁ w M = ∑ u ∈ S, (μ u : ℂ) * f u := by
        have hsum : ∑ u ∈ S, (μ u : ℂ) * f u =
            (∑ u ∈ S, (μ u : ℂ)) * f 0 + (f 1 - f 0) * ∑ u ∈ S, (μ u : ℂ) * u := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => (congrArg _ (haff u)).trans (by ring)
        rw [hsum, h1, one_mul, h2, ← haff]
        simp [f]
      rw [hlin]
      refine ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun u hu => ?_).trans_eq
        (by rw [← Finset.sum_mul, hμ1, one_mul])
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ0 u hu)]
      exact mul_le_mul_of_nonneg_left (hvmax u hu) (hμ0 u hu)

/-- **Multilinear dominance**: if `S : Finset ℂ` is nonempty and its convex hull contains the
closed unit disk, then for every `M : Matrix (Fin k) (Fin k) (ZMod 2)` there exist vertices
`z, w : Fin k → ℂ` with entries in `S` such that `Λ(M) ≤ ‖I(z, w; M)‖`. -/
theorem productPhaseLambda_le_max_of_unitDisk_subset {k : ℕ} {S : Finset ℂ} (hS : S.Nonempty)
    (hcov : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ ∈ convexHull ℝ (S : Set ℂ))
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ∃ z w : Fin k → ℂ, (∀ j, z j ∈ S) ∧ (∀ i, w i ∈ S) ∧
      productPhaseLambda M ≤ ‖productPhaseBilinear z w M‖ := by
  let P := Fintype.piFinset (fun _ : Fin k => S) ×ˢ Fintype.piFinset (fun _ : Fin k => S)
  have ⟨v₀, hv₀⟩ := hS
  obtain ⟨⟨z₀, w₀⟩, hzw₀, hmax⟩ := P.exists_max_image (fun p => ‖productPhaseBilinear p.1 p.2 M‖)
    ⟨(fun _ => v₀, fun _ => v₀), by simp [P, hv₀]⟩
  simp only [P, mem_product, Fintype.mem_piFinset] at hzw₀
  refine ⟨z₀, w₀, hzw₀.1, hzw₀.2, csSup_le (Set.range_nonempty _) fun _ ⟨⟨α, β⟩, h⟩ => h ▸ ?_⟩
  obtain ⟨z', hz'S, _, hle1⟩ := multilinear_replace_left hS hcov M
    (fun i => Complex.exp ((β i : ℂ) * Complex.I)) k le_rfl
    (fun j => Complex.exp ((α j : ℂ) * Complex.I)) (fun j => (Complex.norm_exp_ofReal_mul_I _).le)
  obtain ⟨w', hw'S, _, hle2⟩ := multilinear_replace_left hS hcov Mᵀ z' k le_rfl
    (fun i => Complex.exp ((β i : ℂ) * Complex.I)) (fun i => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [productPhaseBilinear_transpose, productPhaseBilinear_transpose] at hle2
  exact (hle1.trans hle2).trans
    (hmax (z', w') (by simp [P, fun j => hz'S j j.isLt, fun i => hw'S i i.isLt]))

/-! ### 3. Regular circumscribed `L`-gon (`L ≥ 12`) -/

/-- Ideal scaled regular `L`-gon vertex `u_j = (1 + 1 / L²) * exp(2πi j / L) / cos(π / L)`. -/
@[expose] noncomputable def idealRegularVertex (L : ℕ) (j : Fin L) : ℂ :=
  (((1 + 1 / (L : ℝ) ^ 2) / Real.cos (Real.pi / L) : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * (j.val : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I)

private theorem cos_pi_div_pos {L : ℕ} (hL : 12 ≤ L) : 0 < Real.cos (Real.pi / L) :=
  Real.cos_pos_of_mem_Ioo
    ⟨lt_trans (neg_lt_zero.mpr (by positivity)) (div_pos Real.pi_pos (by positivity)),
     div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (by omega : 2 < L))⟩

/-- **Unit-disk containment (regular `L`-gon)**: any `1 / (4 L²)`-perturbation of the scaled
regular `L`-gon (`L ≥ 12`) covers the closed unit disk in its convex hull. -/
theorem norm_le_one_mem_convexHull_regular {L : ℕ} (hL : 12 ≤ L) {v : Fin L → ℂ}
    (hv : ∀ j : Fin L, ‖v j - idealRegularVertex L j‖ ≤ 1 / (4 * (L : ℝ) ^ 2))
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : ζ ∈ convexHull ℝ (Finset.univ.image v : Set ℂ) := by
  have hLpos : (0 : ℝ) < L := by positivity
  have hcos_pos := cos_pi_div_pos hL
  refine mem_convexHull_of_support_gt_one
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩).image v) (fun ω hω => ?_) hζ
  set θ : ℝ := Complex.arg ω
  set x : ℝ := θ * L / (2 * Real.pi)
  set n : ℤ := round x
  have hr0 : 0 ≤ n % (L : ℤ) := Int.emod_nonneg n (by omega)
  have hrL : n % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos n (by omega)
  let j : Fin L := ⟨(n % (L : ℤ)).toNat, by omega⟩
  refine ⟨v j, Finset.mem_image_of_mem v (mem_univ j), ?_⟩
  set δ : ℝ := 2 * Real.pi * (j.val : ℝ) / L - θ + ((n / (L : ℤ) : ℤ) : ℝ) * (2 * Real.pi)
  have hδ : |δ| ≤ Real.pi / L := by
    have hmod : ((j.val : ℕ) : ℝ) + (L : ℝ) * ((n / (L : ℤ) : ℤ) : ℝ) = (n : ℝ) := by
      exact_mod_cast (by rw [Int.toNat_of_nonneg hr0, Int.emod_add_mul_ediv] :
        ((n % (L : ℤ)).toNat : ℤ) + (L : ℤ) * (n / (L : ℤ)) = n)
    rw [show δ = (2 * Real.pi / L) * ((n : ℝ) - x) by
        dsimp only [δ, x]
        field_simp [hLpos.ne', Real.pi_pos.ne']
        rw [← hmod]
        ring,
      abs_mul, abs_of_pos (by positivity)]
    have hnx : |(n : ℝ) - x| ≤ 1 / 2 := by simpa [abs_sub_comm] using abs_sub_round x
    have hle := mul_le_mul_of_nonneg_left hnx (show (0 : ℝ) ≤ 2 * Real.pi / L by positivity)
    linarith [show 2 * Real.pi / L * (1 / 2) = Real.pi / L by ring]
  have hcos_le : Real.cos (Real.pi / L) ≤ Real.cos (2 * Real.pi * (j.val : ℝ) / L - θ) := by
    have hpiL : Real.pi / L ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ L))
    rw [← Real.cos_add_int_mul_two_pi (2 * Real.pi * (j.val : ℝ) / L - θ) (n / (L : ℤ)),
      ← Real.cos_abs δ]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, hδ.trans hpiL⟩ ⟨by positivity, hpiL⟩ hδ
  have hu : 1 + 1 / (L : ℝ) ^ 2 ≤ (starRingEnd ℂ ω * idealRegularVertex L j).re := by
    have hωe : ω = Complex.exp ((θ : ℂ) * Complex.I) := by
      simpa [hω, θ] using (Complex.norm_mul_exp_arg_mul_I ω).symm
    have hre : (starRingEnd ℂ ω * idealRegularVertex L j).re =
        (1 + 1 / (L : ℝ) ^ 2) / Real.cos (Real.pi / L) *
          Real.cos (2 * Real.pi * (j.val : ℝ) / L - θ) := by
      rw [hωe, idealRegularVertex, mul_left_comm, Complex.re_ofReal_mul, ← Complex.exp_conj,
        map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
        ← Complex.exp_ofReal_mul_I_re (2 * Real.pi * (j.val : ℝ) / L - θ)]
      congr 3
      push_cast
      ring
    rw [hre, div_mul_eq_mul_div, mul_div_assoc]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hcos_pos).mpr hcos_le)
  have hpert : -(1 / (4 * (L : ℝ) ^ 2)) ≤ (starRingEnd ℂ ω * (v j - idealRegularVertex L j)).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans (by simpa [Complex.norm_conj, hω] using hv j))).1
  have hsplit : (starRingEnd ℂ ω * v j).re = (starRingEnd ℂ ω * idealRegularVertex L j).re +
      (starRingEnd ℂ ω * (v j - idealRegularVertex L j)).re := by
    rw [← Complex.add_re, ← mul_add, add_sub_cancel]
  linarith [show (0 : ℝ) < 1 / (L : ℝ) ^ 2 by positivity,
    show 1 / (4 * (L : ℝ) ^ 2) = (1 / 4) * (1 / (L : ℝ) ^ 2) by ring]

/-- **Vertex modulus bound (regular `L`-gon)**: every `1 / (4 L²)`-perturbation of the scaled
regular `L`-gon (`L ≥ 12`) has modulus at most `exp(12 / L²)`. -/
theorem norm_regular_vertex_le_exp {L : ℕ} (hL : 12 ≤ L) {v : Fin L → ℂ}
    (hv : ∀ j : Fin L, ‖v j - idealRegularVertex L j‖ ≤ 1 / (4 * (L : ℝ) ^ 2)) (j : Fin L) :
    ‖v j‖ ≤ Real.exp (12 / (L : ℝ) ^ 2) := by
  have hLpos : (0 : ℝ) < L := by positivity
  have hcos_pos := cos_pi_div_pos hL
  set φ : ℝ := Real.pi / L
  have hcos_exp : 1 ≤ Real.cos φ * Real.exp (φ ^ 2) := by
    have hL12 : (12 : ℝ) ≤ L := by exact_mod_cast hL
    have hφ_le : φ ≤ 3.15 / 12 :=
      (div_le_div_iff₀ hLpos (by norm_num)).mpr (by nlinarith [Real.pi_lt_d2])
    have hφ2 : φ ^ 2 ≤ 1 := by nlinarith [div_pos Real.pi_pos hLpos]
    have h1 : 1 ≤ (1 - φ ^ 2 / 2) * (1 + φ ^ 2) := by nlinarith [sq_nonneg φ]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := φ), Real.add_one_le_exp (φ ^ 2)]
  have htri : ‖v j‖ ≤ (1 + 5 / (4 * (L : ℝ) ^ 2)) / Real.cos φ := by
    have h1 := norm_add_le (idealRegularVertex L j) (v j - idealRegularVertex L j)
    rw [add_sub_cancel] at h1
    have hu : ‖idealRegularVertex L j‖ = (1 + 1 / (L : ℝ) ^ 2) / Real.cos φ := by
      rw [idealRegularVertex, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hcos_pos)]
    have h2 : 1 / (4 * (L : ℝ) ^ 2) ≤ 1 / (4 * (L : ℝ) ^ 2) / Real.cos φ :=
      (le_div_iff₀ hcos_pos).mpr (mul_le_of_le_one_right (by positivity) (Real.cos_le_one φ))
    linarith [hv j, show (1 + 1 / (L : ℝ) ^ 2) / Real.cos φ + 1 / (4 * (L : ℝ) ^ 2) / Real.cos φ =
      (1 + 5 / (4 * (L : ℝ) ^ 2)) / Real.cos φ by ring]
  refine htri.trans ((div_le_iff₀ hcos_pos).mpr ?_)
  calc 1 + 5 / (4 * (L : ℝ) ^ 2)
      ≤ Real.exp (5 / (4 * (L : ℝ) ^ 2)) := by
        linarith [Real.add_one_le_exp (5 / (4 * (L : ℝ) ^ 2))]
    _ ≤ Real.exp (5 / (4 * (L : ℝ) ^ 2)) * (Real.cos φ * Real.exp (φ ^ 2)) :=
        le_mul_of_one_le_right (Real.exp_pos _).le hcos_exp
    _ ≤ Real.exp (12 / (L : ℝ) ^ 2) * Real.cos φ := by
        rw [mul_comm (Real.cos φ), ← mul_assoc, ← Real.exp_add]
        gcongr
        rw [show 5 / (4 * (L : ℝ) ^ 2) + φ ^ 2 = (5 / 4 + Real.pi ^ 2) / (L : ℝ) ^ 2 by
          dsimp only [φ]
          field_simp]
        gcongr
        nlinarith [Real.pi_pos, Real.pi_lt_d2]

/-- **Multilinear dominance (regular `L`-gon)**: multilinear dominance over any
`1 / (4 L²)`-perturbation of the regular `L`-gon (`L ≥ 12`). -/
theorem productPhaseLambda_le_max_regular {L k : ℕ} (hL : 12 ≤ L) {v : Fin L → ℂ}
    (hv : ∀ j : Fin L, ‖v j - idealRegularVertex L j‖ ≤ 1 / (4 * (L : ℝ) ^ 2))
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ∃ z w : Fin k → Fin L,
      productPhaseLambda M ≤ ‖productPhaseBilinear (fun j => v (z j)) (fun i => v (w i)) M‖ := by
  obtain ⟨z', w', hz', hw', hle⟩ := productPhaseLambda_le_max_of_unitDisk_subset
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩).image v)
    (fun ζ hζ => norm_le_one_mem_convexHull_regular hL hv hζ) M
  choose z hz using fun j => Finset.mem_image.mp (hz' j)
  choose w hw using fun i => Finset.mem_image.mp (hw' i)
  exact ⟨z, w, by simpa only [funext fun j => (hz j).2, funext fun i => (hw i).2] using hle⟩

/-! ### 4. Explicit integer-division dyadic stereographic polygon (`L ≥ 20`) -/

/-- Dyadic bit precision `b = 2 * Nat.clog 2 L + 4`. -/
@[expose] def dyadicPrecision (L : ℕ) : ℕ :=
  2 * Nat.clog 2 L + 4

/-- Dyadic denominator `D = 2 ^ dyadicPrecision L`. -/
@[expose] def dyadicScale (L : ℕ) : ℕ :=
  2 ^ dyadicPrecision L

/-- First-quadrant tangent intersection vertex `(hx, hy)` in `ℕ × ℕ`, scaled by `D = dyadicScale L`
and inflated by `1 + 1 / L²` via pure natural-number floor division. -/
@[expose] def stereographicQuadPair (L j : ℕ) : ℕ × ℕ :=
  let m := L / 4
  let D := dyadicScale L
  let den := L ^ 2 * (m ^ 2 + j * (j + 1))
  (D * (L ^ 2 + 1) * (m ^ 2 - j * (j + 1)) / den,
   D * (L ^ 2 + 1) * (m * (2 * j + 1)) / den)

/-- Explicit Gaussian-integer coordinates `(re, im) ∈ ℤ × ℤ` of vertex `idx < 4 * (L / 4)` of the
dyadic circumscribed polygon (rotated across the four quadrants by `1, i, -1, -i`). -/
@[expose] def stereographicDyadicInt (L : ℕ) (idx : Fin (4 * (L / 4))) : ℤ × ℤ :=
  let m := L / 4
  let q := idx.val / m
  let j := idx.val % m
  let p := stereographicQuadPair L j
  match q with
  | 0 => (p.1, p.2)
  | 1 => (-(p.2 : ℤ), p.1)
  | 2 => (-(p.1 : ℤ), -(p.2 : ℤ))
  | _ => (p.2, -(p.1 : ℤ))

/-- Complex dyadic vertex `(re + i * im) / dyadicScale L`. -/
@[expose] noncomputable def stereographicDyadicVertex (L : ℕ) (idx : Fin (4 * (L / 4))) : ℂ :=
  let p := stereographicDyadicInt L idx
  (((p.1 : ℝ) / (dyadicScale L : ℝ)) : ℂ) +
    (((p.2 : ℝ) / (dyadicScale L : ℝ)) : ℂ) * Complex.I

private theorem stereographicQuadPair_bounds {L j : ℕ} (hL : 20 ≤ L) (hj : j < L / 4) :
    let m : ℝ := ((L / 4 : ℕ) : ℝ)
    let x := (1 + 1 / (L : ℝ) ^ 2) * ((m ^ 2 - (j : ℝ) * (j + 1)) / (m ^ 2 + (j : ℝ) * (j + 1)))
    let y := (1 + 1 / (L : ℝ) ^ 2) * (m * (2 * (j : ℝ) + 1) / (m ^ 2 + (j : ℝ) * (j + 1)))
    x - 1 / (dyadicScale L : ℝ) ≤ ((stereographicQuadPair L j).1 : ℝ) / (dyadicScale L : ℝ) ∧
    ((stereographicQuadPair L j).1 : ℝ) / (dyadicScale L : ℝ) ≤ x ∧
    y - 1 / (dyadicScale L : ℝ) ≤ ((stereographicQuadPair L j).2 : ℝ) / (dyadicScale L : ℝ) ∧
    ((stereographicQuadPair L j).2 : ℝ) / (dyadicScale L : ℝ) ≤ y := by
  intro m x y
  have hm5 : 5 ≤ L / 4 := by omega
  have hj_sq : j * (j + 1) ≤ (L / 4) ^ 2 := by nlinarith
  have hD_pos : (0 : ℝ) < dyadicScale L := by
    unfold dyadicScale
    positivity
  let den : ℕ := L ^ 2 * ((L / 4) ^ 2 + j * (j + 1))
  have hden_pos : (0 : ℝ) < den := by
    dsimp only [den]
    positivity
  have hfloor (num : ℕ) : (num : ℝ) / ((den : ℝ) * (dyadicScale L : ℝ)) - 1 / (dyadicScale L : ℝ) ≤
      ((num / den : ℕ) : ℝ) / (dyadicScale L : ℝ) ∧
      ((num / den : ℕ) : ℝ) / (dyadicScale L : ℝ) ≤
        (num : ℝ) / ((den : ℝ) * (dyadicScale L : ℝ)) := by
    have hlt : (num : ℝ) ≤ (((num / den : ℕ) : ℝ) + 1) * den := by
      exact_mod_cast (Nat.lt_div_mul_add (a := num) (by positivity : 0 < den)).le.trans_eq (by ring)
    have hle : ((num / den : ℕ) : ℝ) * den ≤ num := by exact_mod_cast Nat.div_mul_le_self num den
    refine ⟨?_, (div_le_div_iff₀ hD_pos (mul_pos hden_pos hD_pos)).mpr (by nlinarith)⟩
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (mul_pos hden_pos hD_pos) hD_pos]
    nlinarith
  have hx_eq : x = ((dyadicScale L * (L ^ 2 + 1) * ((L / 4) ^ 2 - j * (j + 1)) : ℕ) : ℝ) /
      ((den : ℝ) * (dyadicScale L : ℝ)) := by
    simp only [x, den, m, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      Nat.cast_sub hj_sq]
    field_simp
  have hy_eq : y = ((dyadicScale L * (L ^ 2 + 1) * ((L / 4) * (2 * j + 1)) : ℕ) : ℝ) /
      ((den : ℝ) * (dyadicScale L : ℝ)) := by
    simp only [y, den, m, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    field_simp
  rw [hx_eq, hy_eq]
  exact ⟨(hfloor _).1, (hfloor _).2, (hfloor _).1, (hfloor _).2⟩

private theorem stereographicDyadicVertex_eq_I_pow {L : ℕ} (idx : Fin (4 * (L / 4))) :
    let p := stereographicQuadPair L (idx.val % (L / 4))
    stereographicDyadicVertex L idx = Complex.I ^ (idx.val / (L / 4)) *
      (Complex.ofReal ((p.1 : ℝ) / (dyadicScale L : ℝ)) +
        Complex.ofReal ((p.2 : ℝ) / (dyadicScale L : ℝ)) * Complex.I) := by
  have hq_lt : idx.val / (L / 4) < 4 := Nat.div_lt_of_lt_mul (by omega)
  unfold stereographicDyadicVertex stereographicDyadicInt
  dsimp only
  generalize idx.val / (L / 4) = q at hq_lt ⊢
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
    apply Complex.ext <;> simp [pow_succ, neg_div]

private theorem stereographic_first_quadrant_support {L : ℕ} (hL : 20 ≤ L) {c s : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ j : Fin (L / 4),
      (1 : ℝ) < c * (((stereographicQuadPair L j.val).1 : ℝ) / (dyadicScale L : ℝ)) +
        s * (((stereographicQuadPair L j.val).2 : ℝ) / (dyadicScale L : ℝ)) := by
  let m : ℕ := L / 4
  have hm5 : 5 ≤ m := by omega
  have hD_pos : (0 : ℝ) < dyadicScale L := by
    unfold dyadicScale
    positivity
  set t : ℝ := s / (1 + c)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by nlinarith)
  set jn : ℕ := min (m - 1) ⌊(m : ℝ) * t⌋₊
  have hjn_lt : jn < m := by omega
  refine ⟨⟨jn, hjn_lt⟩, ?_⟩
  have ha' : (jn : ℝ) * (1 + c) ≤ (m : ℝ) * s := by
    have ha : (jn : ℝ) ≤ (m : ℝ) * t :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    simpa [t, mul_assoc, div_mul_cancel₀ _ (show 1 + c ≠ 0 by linarith)] using
      mul_le_mul_of_nonneg_right ha (show 0 ≤ 1 + c by linarith)
  have hb' : (m : ℝ) * s ≤ ((jn : ℝ) + 1) * (1 + c) := by
    have hb : (m : ℝ) * t ≤ (jn : ℝ) + 1 := by
      by_cases hfl : m - 1 ≤ ⌊(m : ℝ) * t⌋₊
      · have : ((jn : ℝ) + 1) = m := by exact_mod_cast (by omega : jn + 1 = m)
        nlinarith
      · rw [show jn = ⌊(m : ℝ) * t⌋₊ from min_eq_right (by omega)]
        exact (Nat.lt_floor_add_one _).le
    simpa [t, mul_assoc, div_mul_cancel₀ _ (show 1 + c ≠ 0 by linarith)] using
      mul_le_mul_of_nonneg_right hb (show 0 ≤ 1 + c by linarith)
  obtain ⟨hpx, _, hpy, _⟩ := stereographicQuadPair_bounds hL hjn_lt
  set u₀ : ℝ := ((m : ℝ) ^ 2 - (jn : ℝ) * (jn + 1)) / ((m : ℝ) ^ 2 + (jn : ℝ) * (jn + 1))
  set v₀ : ℝ := (m : ℝ) * (2 * (jn : ℝ) + 1) / ((m : ℝ) ^ 2 + (jn : ℝ) * (jn + 1))
  have hdot : 1 ≤ c * u₀ + s * v₀ := by
    have hprod :
        0 ≤ ((m : ℝ) * s - (jn : ℝ) * (1 + c)) * (((jn : ℝ) + 1) * (1 + c) - (m : ℝ) * s) :=
      mul_nonneg (by linarith) (by linarith)
    have hid : (1 + c) * (c * ((m : ℝ) ^ 2 - (jn : ℝ) * (jn + 1)) +
          s * ((m : ℝ) * (2 * (jn : ℝ) + 1)) - ((m : ℝ) ^ 2 + (jn : ℝ) * (jn + 1))) =
        ((m : ℝ) * s - (jn : ℝ) * (1 + c)) * (((jn : ℝ) + 1) * (1 + c) - (m : ℝ) * s) +
          (m : ℝ) ^ 2 * (c ^ 2 + s ^ 2 - 1) := by ring
    dsimp only [u₀, v₀]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact (one_le_div (by positivity)).mpr (by nlinarith [show (0 : ℝ) < 1 + c by linarith])
  have hD_ge : 16 * (L : ℝ) ^ 2 ≤ (dyadicScale L : ℝ) := by
    exact_mod_cast (show 16 * L ^ 2 ≤ 2 ^ (2 * Nat.clog 2 L + 4) by
      rw [pow_add, mul_comm 2, pow_mul, mul_comm _ (2 ^ 4)]
      exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two L) 2))
  have herr : (c + s) / (dyadicScale L : ℝ) < 1 / (L : ℝ) ^ 2 := by
    rw [div_lt_div_iff₀ hD_pos (by positivity)]
    have hcs2 : c + s ≤ 2 := by nlinarith [sq_nonneg (c - s)]
    nlinarith [show (0 : ℝ) < (L : ℝ) ^ 2 by positivity]
  linarith only [herr, mul_le_mul_of_nonneg_left hpx hc, mul_le_mul_of_nonneg_left hpy hs,
    le_mul_of_one_le_right (show (0 : ℝ) ≤ 1 + 1 / (L : ℝ) ^ 2 by positivity) hdot,
    show c * ((1 + 1 / (L : ℝ) ^ 2) * u₀) + s * ((1 + 1 / (L : ℝ) ^ 2) * v₀) =
      (1 + 1 / (L : ℝ) ^ 2) * (c * u₀ + s * v₀) by ring,
    show c * (1 / (dyadicScale L : ℝ)) + s * (1 / (dyadicScale L : ℝ)) =
      (c + s) / (dyadicScale L : ℝ) by ring]

/-- **Explicit dyadic stereographic polygon containment (`L ≥ 20`)**: the convex hull of
`stereographicDyadicVertex L` contains the closed unit disk `{ζ : ℂ | ‖ζ‖ ≤ 1}`. -/
theorem norm_le_one_mem_convexHull_stereographic {L : ℕ} (hL : 20 ≤ L) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ζ ∈ convexHull ℝ (Finset.univ.image (stereographicDyadicVertex L) : Set ℂ) := by
  let m : ℕ := L / 4
  have hm_pos : 0 < m := by omega
  refine mem_convexHull_of_support_gt_one
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩).image _) (fun ω hω => ?_) hζ
  have hquad :
      ∃ q : Fin 4, 0 ≤ ((-Complex.I) ^ q.val * ω).re ∧ 0 ≤ ((-Complex.I) ^ q.val * ω).im := by
    by_cases hre : 0 ≤ ω.re <;> by_cases him : 0 ≤ ω.im
    · exact ⟨0, by simpa using hre, by simpa using him⟩
    · exact ⟨3, by simpa [pow_succ] using le_of_not_ge him, by simpa [pow_succ] using hre⟩
    · exact ⟨1, by simpa using him, by simpa using le_of_not_ge hre⟩
    · exact ⟨2, by simpa using le_of_not_ge hre, by simpa using le_of_not_ge him⟩
  obtain ⟨q, hc, hs⟩ := hquad
  set ω' : ℂ := (-Complex.I) ^ q.val * ω
  have hcs : ω'.re ^ 2 + ω'.im ^ 2 = 1 := by
    have h1 := Complex.sq_norm ω'
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, hω, one_pow,
      Complex.normSq_apply] at h1
    linarith [sq ω'.re, sq ω'.im]
  obtain ⟨j, hgt⟩ := stereographic_first_quadrant_support hL hc hs hcs
  have hj : j.val < m := j.isLt
  let idx : Fin (4 * (L / 4)) := ⟨q.val * m + j.val, by
    dsimp only [m]
    nlinarith [Nat.le_of_lt_succ q.isLt, j.isLt]⟩
  refine ⟨stereographicDyadicVertex L idx, Finset.mem_image_of_mem _ (mem_univ idx), ?_⟩
  have hq_eq : idx.val / m = q.val := by
    change (q.val * m + j.val) / m = q.val
    rw [mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hj, add_zero]
  have hj_eq : idx.val % m = j.val := by
    change (q.val * m + j.val) % m = j.val
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [stereographicDyadicVertex_eq_I_pow idx, hq_eq, hj_eq, ← mul_assoc,
    show starRingEnd ℂ ω * Complex.I ^ q.val = starRingEnd ℂ ω' by simp [ω', mul_comm]]
  simpa using hgt

/-- **Explicit dyadic stereographic modulus bound (`L ≥ 20`)**: every vertex has modulus at most
`exp(12 / L²)`. -/
theorem norm_stereographic_vertex_le_exp {L : ℕ} (hL : 20 ≤ L) (idx : Fin (4 * (L / 4))) :
    ‖stereographicDyadicVertex L idx‖ ≤ Real.exp (12 / (L : ℝ) ^ 2) := by
  let m : ℕ := L / 4
  have hm5 : 5 ≤ m := by omega
  let j : ℕ := idx.val % m
  have hj_lt : j < m := Nat.mod_lt _ (by omega)
  obtain ⟨_, hx_le, _, hy_le⟩ := stereographicQuadPair_bounds hL hj_lt
  have hnorm_sq : ‖stereographicDyadicVertex L idx‖ ^ 2 ≤
      (1 + 1 / (L : ℝ) ^ 2) ^ 2 * (1 + 1 / (m : ℝ) ^ 2) := by
    rw [stereographicDyadicVertex_eq_I_pow idx, norm_mul, norm_pow, Complex.norm_I, one_pow,
      one_mul, Complex.sq_norm, Complex.normSq_add_mul_I]
    set R : ℝ := 1 + 1 / (L : ℝ) ^ 2
    set D₀ : ℝ := (m : ℝ) ^ 2 + (j : ℝ) * (j + 1)
    have halg : (R * (((m : ℝ) ^ 2 - (j : ℝ) * (j + 1)) / D₀)) ^ 2 +
        (R * ((m : ℝ) * (2 * (j : ℝ) + 1) / D₀)) ^ 2 = R ^ 2 * (1 + (m : ℝ) ^ 2 / D₀ ^ 2) := by
      dsimp only [D₀]
      field_simp
      ring
    have hfrac : (m : ℝ) ^ 2 / D₀ ^ 2 ≤ 1 / (m : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      dsimp only [D₀]
      nlinarith [show (0 : ℝ) ≤ (j : ℝ) * (j + 1) by positivity]
    exact (add_le_add (pow_le_pow_left₀ (by positivity) hx_le 2)
      (pow_le_pow_left₀ (by positivity) hy_le 2)).trans
      (halg ▸ mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg R))
  have h1m : 1 / (m : ℝ) ^ 2 ≤ 22 / (L : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (L : ℝ) ≤ 4 * (m : ℝ) + 3 by exact_mod_cast (by omega : L ≤ 4 * m + 3),
      show (5 : ℝ) ≤ m by exact_mod_cast hm5]
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  calc ‖stereographicDyadicVertex L idx‖ ^ 2
      ≤ (1 + 1 / (L : ℝ) ^ 2) ^ 2 * (1 + 1 / (m : ℝ) ^ 2) := hnorm_sq
    _ ≤ Real.exp (1 / (L : ℝ) ^ 2) ^ 2 * Real.exp (1 / (m : ℝ) ^ 2) := by
        gcongr <;> linarith [Real.add_one_le_exp (1 / (L : ℝ) ^ 2),
          Real.add_one_le_exp (1 / (m : ℝ) ^ 2)]
    _ ≤ Real.exp (12 / (L : ℝ) ^ 2) ^ 2 := by
        rw [sq (Real.exp _), sq (Real.exp _), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          linarith [show 1 / (L : ℝ) ^ 2 + 1 / (L : ℝ) ^ 2 + 22 / (L : ℝ) ^ 2 =
            12 / (L : ℝ) ^ 2 + 12 / (L : ℝ) ^ 2 by ring])

/-- **Multilinear dominance over the explicit dyadic stereographic polygon (`L ≥ 20`)**. -/
theorem productPhaseLambda_le_max_stereographic {L k : ℕ} (hL : 20 ≤ L)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ∃ z w : Fin k → Fin (4 * (L / 4)),
      productPhaseLambda M ≤
        ‖productPhaseBilinear (fun j => stereographicDyadicVertex L (z j))
          (fun i => stereographicDyadicVertex L (w i)) M‖ := by
  obtain ⟨z', w', hz', hw', hle⟩ := productPhaseLambda_le_max_of_unitDisk_subset
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩).image (stereographicDyadicVertex L))
    (fun ζ hζ => norm_le_one_mem_convexHull_stereographic hL hζ) M
  choose z hz using fun j => Finset.mem_image.mp (hz' j)
  choose w hw using fun i => Finset.mem_image.mp (hw' i)
  exact ⟨z, w, by simpa only [funext fun j => (hz j).2, funext fun i => (hw i).2] using hle⟩
end Cslib.Circuits.Boolean.ProductPhaseBilinear
