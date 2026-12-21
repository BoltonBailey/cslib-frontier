/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Polynomial.CoeffNorm1
public import CslibFrontier.Init
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.NumberTheory.Height.Basic
public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.NumberTheory.Height.Northcott
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.NumberField.House

import CslibFrontier.Foundations.Data.Polynomial.CoeffSumBounds
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Polynomial.DenomsClearable
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.NumberTheory.NumberField.Completion.Ramification
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-!
# Projective Weil Heights, Functoriality, Mahler Measure, and Néron–Tate Canonical Heights

Foundational arithmetic height theory and polynomial Mahler measure infrastructure built over
Mathlib's `Height`, `MahlerMeasure`, `NumberField.house`, and `WeierstrassCurve.Affine` APIs,
supporting downstream Diophantine geometry and number-theory consumers tracked in
[#17928](https://github.com/cslib-community/cslib-frontier/issues/17928) (where primary-source
checks and `CslibFrontierResults/` registration are deferred).

This module covers five areas:

1. **Projective Weil Height & Northcott:** coordinate-ratio and product upper bounds, normalized
   and coprime integer projective representatives over `ℚ`, and projective Northcott finiteness for
   `Projectivization K (ι → K)`.
2. **Number Field Extension Functoriality & `absMulHeight₁`:** degree-scaling extension laws
   under `K → L`, field-homomorphism invariance and arithmetic/triangle inequalities for
   `NumberField.absMulHeight₁`/`absLogHeight₁`, and comparisons with `NumberField.house`.
3. **Mahler–Weil Bridge, Height-1 Roots of Unity, & Bounded-Degree Northcott:** `primitiveMinPoly`
   (normalized up to `±1` sign, taking junk value `1` on non-integral inputs), the Mahler–Weil
   degree identity for `primitiveMinPoly α`, root-of-unity characterization of height-1 algebraic
   elements, and bounded-degree algebraic Northcott finiteness in characteristic zero.
4. **Mahler Coefficient Bounds, Gelfond's Product Inequality, & Liouville's Inequality:**
   coefficient `ℓ¹` bounds against `mahlerMeasure`, reciprocal invariance `M(p.reverse) = M(p)`,
   univariate two-factor coefficient product inequalities over `ℂ[X]` and `ℤ[X]` (using
   `Polynomial.coeffNorm1`), and explicit complex/real Liouville lower bounds.
5. **Tate Telescoping & Néron–Tate Canonical Height:** general `tateHeight` and `tatePairing` on
   any `AddCommGroup` satisfying an approximate parallelogram law, specialized to
   `WeierstrassCurve.Affine.Point` via Mathlib's `approx_parallelogram_law` (using Mathlib's
   relative `Point.naiveHeight` without dividing by `[K : ℚ]` and without a `1/2` factor on
   `canonicalHeight`).

## Main definitions

All declarations below live in namespace
`Cslib.ForMathlib.AlgebraicGeometry.WeilHeightAndMahlerMeasure` (abbreviated
`WeilHeightAndMahlerMeasure`):

* `WeilHeightAndMahlerMeasure.primitiveMinPoly`: primitive integer polynomial normalizing
  `minpoly ℚ α` (up to `±1` sign, returning `1` when `¬ IsIntegral ℚ α`).
* `WeilHeightAndMahlerMeasure.tateHeight`: Tate telescoping limit `lim_{n → ∞} h(2^n • P) / 4^n` on
  an `AddCommGroup`.
* `WeilHeightAndMahlerMeasure.tatePairing`: bilinear pairing
  `(tateHeight h (P + Q) - tateHeight h P - tateHeight h Q) / 2`.
* `WeilHeightAndMahlerMeasure.canonicalHeight`: Néron–Tate canonical height on `W.Point` using
  relative `Point.naiveHeight` (no `1/2` factor).
* `WeilHeightAndMahlerMeasure.neronTatePairing`: Néron–Tate bilinear pairing on `W.Point`.

## Main results

* `WeilHeightAndMahlerMeasure.finite_projectivization_mulHeight_le`,
  `WeilHeightAndMahlerMeasure.finite_projectivization_logHeight_le`: projective Northcott finiteness
  for `Projectivization K (ι → K)`.
* `WeilHeightAndMahlerMeasure.exists_gcd_eq_one_rep_projectivization_rat`: coprime integer
  representatives over `ℚ` realizing `P.mulHeight = ⨆ i, |(x i : ℝ)|`.
* `WeilHeightAndMahlerMeasure.mulHeight_algebraMap`,
  `WeilHeightAndMahlerMeasure.absMulHeight₁_eq_mulHeight₁_rpow`,
  `WeilHeightAndMahlerMeasure.absMulHeight₁_map`: number-field degree scaling and
  characteristic-zero homomorphism invariance.
* `WeilHeightAndMahlerMeasure.house_le_mulHeight₁`,
  `WeilHeightAndMahlerMeasure.absMulHeight₁_le_max_house_one`: two-sided comparison with
  `NumberField.house`.
* `WeilHeightAndMahlerMeasure.mahlerMeasure_primitiveMinPoly_eq_absMulHeight₁_pow`,
  `WeilHeightAndMahlerMeasure.absMulHeight₁_eq_one_iff`,
  `WeilHeightAndMahlerMeasure.finite_absMulHeight₁_le_of_natDegree_le`: Mahler–Weil height
  identity, height-1 root-of-unity characterization, and bounded-degree Northcott finiteness.
* `WeilHeightAndMahlerMeasure.sum_norm_coeff_le_two_pow_mul_mahlerMeasure`,
  `WeilHeightAndMahlerMeasure.mahlerMeasure_reverse`,
  `WeilHeightAndMahlerMeasure.gelfond_sum_norm_coeff_mul`,
  `WeilHeightAndMahlerMeasure.gelfond_coeffNorm1_mul`,
  `WeilHeightAndMahlerMeasure.liouville_inequality`: Mahler `ℓ¹`/reciprocal identities, univariate
  two-factor coefficient product bounds, and explicit Liouville approximation bound.
* `WeilHeightAndMahlerMeasure.abs_tateHeight_sub_le`,
  `WeilHeightAndMahlerMeasure.tateHeight_parallelogram`,
  `WeilHeightAndMahlerMeasure.tateHeight_eq_zero_iff_mem_torsion`,
  `WeilHeightAndMahlerMeasure.canonicalHeight_sub_naiveHeight_le`,
  `WeilHeightAndMahlerMeasure.neronTatePairing_cauchy_schwarz`,
  `WeilHeightAndMahlerMeasure.canonicalHeight_eq_zero_iff_mem_torsion`,
  `WeilHeightAndMahlerMeasure.instNorthcottCanonicalHeight`: Tate telescoping properties and
  elliptic-curve Néron–Tate canonical height API.

## References

The following texts are cited at topic level for mathematical background (full texts were not
inspected locally, so no internal theorem, chapter, or page locators are claimed):

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry* [BombieriGubler2006].
* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction* [HindrySilverman2000].
* S. Lang, *Fundamentals of Diophantine Geometry* [Lang1983].
* K. Mahler, *On Some Inequalities for Polynomials in Several Variables* [Mahler1962], J. London
  Math. Soc. s1-37 (1962), 341–344.
* J. H. Silverman, *The Arithmetic of Elliptic Curves* (2nd ed.) [Silverman2009].
-/

public section

noncomputable section

namespace Cslib.ForMathlib.AlgebraicGeometry.WeilHeightAndMahlerMeasure

open scoped BigOperators NumberField
open Height Real

/-! ### 1. Projective Weil Height Bounds & Projective Northcott -/

section ProjectiveNorthcott

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-- Every coordinate ratio `x i / x j` has multiplicative height at most the projective height of
`x` (including `x j = 0`, where `x i / 0 = 0` has height `1`). -/
theorem mulHeight₁_div_le_mulHeight {ι : Type*} [Finite ι] (x : ι → K) (i j : ι) :
    Height.mulHeight₁ (x i / x j) ≤ Height.mulHeight x := by
  rw [Height.mulHeight₁_div_eq_mulHeight,
    show ![x i, x j] = x ∘ ![i, j] from funext fun | 0 => rfl | 1 => rfl]
  exact Height.mulHeight_comp_le ![i, j] x

/-- Logarithmic version of `mulHeight₁_div_le_mulHeight`. -/
theorem logHeight₁_div_le_logHeight {ι : Type*} [Finite ι] (x : ι → K) (i j : ι) :
    Height.logHeight₁ (x i / x j) ≤ Height.logHeight x := by
  rw [Height.logHeight₁_div_eq_logHeight,
    show ![x i, x j] = x ∘ ![i, j] from funext fun | 0 => rfl | 1 => rfl]
  exact Height.logHeight_comp_le ![i, j] x

/-- The projective multiplicative height of a tuple is at most the product of the coordinate
multiplicative heights. -/
theorem mulHeight_le_prod_mulHeight₁ {ι : Type*} [Fintype ι] (x : ι → K) :
    Height.mulHeight x ≤ ∏ i, Height.mulHeight₁ (x i) := by
  classical
  let y : ι → Fin 2 → K := fun i => ![x i, 1]
  have hy : ∀ i, y i ≠ 0 := fun i h => one_ne_zero (congrFun h (1 : Fin 2))
  let f : ι → (ι → Fin 2) := fun i j => if j = i then 0 else 1
  have hcomp : (fun I : ι → Fin 2 => ∏ j, y j (I j)) ∘ f = x := funext fun i => by
    have hrow : (fun j => y j (f i j)) = fun j => if j = i then x i else 1 := funext fun j => by
      dsimp [f]
      split_ifs with h <;> simp [y, h]
    simpa only [Function.comp_apply, hrow, Finset.mem_univ, ↓reduceIte] using
      Finset.prod_ite_eq' Finset.univ i (fun _ => x i)
  calc
    Height.mulHeight x = Height.mulHeight ((fun I : ι → Fin 2 => ∏ j, y j (I j)) ∘ f) := by
      rw [hcomp]
    _ ≤ Height.mulHeight (fun I : ι → Fin 2 => ∏ j, y j (I j)) :=
      Height.mulHeight_comp_le f _
    _ = ∏ i, Height.mulHeight (y i) := Height.mulHeight_fun_prod_eq hy
    _ = ∏ i, Height.mulHeight₁ (x i) :=
      Finset.prod_congr rfl fun i _ => (Height.mulHeight₁_eq_mulHeight (x i)).symm

/-- Logarithmic version of `mulHeight_le_prod_mulHeight₁`. -/
theorem logHeight_le_sum_logHeight₁ {ι : Type*} [Fintype ι] (x : ι → K) :
    Height.logHeight x ≤ ∑ i, Height.logHeight₁ (x i) := by
  simp only [Height.logHeight_eq_log_mulHeight, Height.logHeight₁_eq_log_mulHeight₁]
  rw [← Real.log_prod fun i _ => Height.mulHeight₁_ne_zero (x i)]
  exact Real.log_le_log (Height.mulHeight_pos x) (mulHeight_le_prod_mulHeight₁ x)

/-- Every point in `Projectivization K (ι → K)` admits a representative with some coordinate equal
to `1` whose every coordinate has multiplicative height at most `P.mulHeight`. -/
theorem exists_normalized_rep_projectivization {ι : Type*} [Finite ι]
    (P : Projectivization K (ι → K)) :
    ∃ (x : ι → K) (hx : x ≠ 0), P = Projectivization.mk K x hx ∧
      (∃ i₀, x i₀ = 1) ∧ ∀ i, Height.mulHeight₁ (x i) ≤ P.mulHeight := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp P.rep_ne_zero
  let u : Kˣ := Units.mk0 (P.rep i₀)⁻¹ (inv_ne_zero (by simpa only [Pi.zero_apply] using hi₀))
  let x : ι → K := u • P.rep
  have hx : x ≠ 0 := smul_ne_zero u.ne_zero P.rep_ne_zero
  have hx1 : x i₀ = 1 := by simp [x, u, show P.rep i₀ ≠ 0 from hi₀]
  refine ⟨x, hx, P.mk_rep.symm.trans ((Projectivization.mk_eq_mk_iff K P.rep x
    P.rep_ne_zero hx).2 ⟨u⁻¹, by simp [x]⟩), ⟨i₀, hx1⟩, fun i => ?_⟩
  refine (by rw [hx1, div_one] : Height.mulHeight₁ (x i) = Height.mulHeight₁ (x i / x i₀)).trans_le
    ((mulHeight₁_div_le_mulHeight x i i₀).trans_eq ?_)
  simp only [x, Units.smul_def, Height.mulHeight_smul_eq_mulHeight P.rep u.ne_zero,
    ← Projectivization.mulHeight_mk P.rep_ne_zero, P.mk_rep]

private lemma finite_projectivization_le_of_coord {ι : Type*} [Finite ι]
    (h₁ : K → ℝ) [Northcott h₁] (hP : Projectivization K (ι → K) → ℝ)
    (hle : ∀ (P : Projectivization K (ι → K)) (x : ι → K) (hx : x ≠ 0),
      P = Projectivization.mk K x hx → (∀ i, Height.mulHeight₁ (x i) ≤ P.mulHeight) →
      ∀ i, h₁ (x i) ≤ hP P)
    (B : ℝ) : {P : Projectivization K (ι → K) | hP P ≤ B}.Finite := by
  classical
  let _ := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with _ | _
  · exact Set.Subsingleton.finite fun P _ Q _ => False.elim <| P.rep_ne_zero (Subsingleton.elim _ 0)
  have hS : {x : ι → K | ∀ i, h₁ (x i) ≤ B}.Finite := Set.Finite.pi' fun _ => Northcott.finite_le B
  have hx₀ : (fun _ : ι => (1 : K)) ≠ 0 := Function.ne_iff.mpr ⟨Classical.arbitrary ι, one_ne_zero⟩
  let g : (ι → K) → Projectivization K (ι → K) := fun x =>
    if hx : x = 0 then Projectivization.mk K (fun _ => 1) hx₀ else Projectivization.mk K x hx
  refine (hS.image g).subset fun P hP => ?_
  obtain ⟨x, hx, heq, -, hxle⟩ := exists_normalized_rep_projectivization P
  exact ⟨x, fun i => (hle P x hx heq hxle i).trans hP, by simp [g, hx, ← heq]⟩

/-- Projective Northcott finiteness for multiplicative height: over a field whose `mulHeight₁`
satisfies `Northcott`, only finitely many points in `Projectivization K (ι → K)` have `mulHeight`
at most `B`. -/
theorem finite_projectivization_mulHeight_le {ι : Type*} [Finite ι]
    [Northcott (Height.mulHeight₁ (K := K))] (B : ℝ) :
    {P : Projectivization K (ι → K) | P.mulHeight ≤ B}.Finite :=
  finite_projectivization_le_of_coord Height.mulHeight₁ Projectivization.mulHeight
    (fun _ _ _ _ h i => h i) B

/-- Projective Northcott finiteness for logarithmic height: over a field whose `logHeight₁`
satisfies `Northcott`, only finitely many points in `Projectivization K (ι → K)` have `logHeight`
at most `B`. -/
theorem finite_projectivization_logHeight_le {ι : Type*} [Finite ι]
    [Northcott (Height.logHeight₁ (K := K))] (B : ℝ) :
    {P : Projectivization K (ι → K) | P.logHeight ≤ B}.Finite :=
  finite_projectivization_le_of_coord Height.logHeight₁ Projectivization.logHeight
    (fun P x _ _ h i => by
      rw [Height.logHeight₁_eq_log_mulHeight₁, Projectivization.logHeight_eq_log_mulHeight]
      exact Real.log_le_log (Height.mulHeight₁_pos _) (h i)) B

/-- `Projectivization.mulHeight` satisfies `Northcott` whenever `Height.mulHeight₁` does. -/
instance instNorthcottProjectivizationMulHeight {ι : Type*} [Finite ι]
    [Northcott (Height.mulHeight₁ (K := K))] :
    Northcott (Projectivization.mulHeight (K := K) (ι := ι)) where
  finite_le := finite_projectivization_mulHeight_le

/-- `Projectivization.logHeight` satisfies `Northcott` whenever `Height.logHeight₁` does. -/
instance instNorthcottProjectivizationLogHeight {ι : Type*} [Finite ι]
    [Northcott (Height.logHeight₁ (K := K))] :
    Northcott (Projectivization.logHeight (K := K) (ι := ι)) where
  finite_le := finite_projectivization_logHeight_le

/-- Every point of `Projectivization ℚ (ι → ℚ)` admits a coprime integer representative whose sup
norm equals its projective height. -/
theorem exists_gcd_eq_one_rep_projectivization_rat {ι : Type*} [Fintype ι]
    (P : Projectivization ℚ (ι → ℚ)) :
    ∃ (x : ι → ℤ) (hx : Int.cast ∘ x ≠ (0 : ι → ℚ)),
      Finset.univ.gcd x = 1 ∧ P = Projectivization.mk ℚ (Int.cast ∘ x) hx ∧
        P.mulHeight = ⨆ i, |(x i : ℝ)| := by
  classical
  obtain ⟨D, hD_int⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) P.rep
  have hD : (D : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero D
  choose y hy using hD_int
  have hy_rat (i : ι) : (y i : ℚ) = (D : ℚ) * P.rep i := by
    simpa [Algebra.smul_def] using hy i
  obtain ⟨i₀, hi₀_rat⟩ := Function.ne_iff.mp P.rep_ne_zero
  have hne : Nonempty ι := ⟨i₀⟩
  have hy_ne : y ≠ 0 := fun h0 => hi₀_rat <|
    (mul_eq_zero.mp (by rw [← hy_rat i₀, show y i₀ = 0 from congrFun h0 i₀,
      Int.cast_zero])).resolve_left (Int.cast_ne_zero.mpr hD)
  have hi₀ : y i₀ ≠ 0 := fun h0 => hi₀_rat <|
    (mul_eq_zero.mp (by rw [← hy_rat i₀, h0, Int.cast_zero])).resolve_left
      (Int.cast_ne_zero.mpr hD)
  let g : ℤ := Finset.univ.gcd y
  have hg : g ≠ 0 :=
    mt Finset.gcd_eq_zero_iff.mp fun h => hy_ne (funext fun i => h i (Finset.mem_univ i))
  let x : ι → ℤ := fun i => y i / g
  have hx_mul (i : ι) : y i = g * x i :=
    (Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm
  have hgcd : Finset.univ.gcd x = 1 :=
    Finset.extract_gcd' y x ⟨i₀, Finset.mem_univ i₀, hi₀⟩ fun i _ => hx_mul i
  have hx_rat_ne : Int.cast ∘ x ≠ (0 : ι → ℚ) := fun h0 => hy_ne <| funext fun i => by
    have hxi : x i = 0 := Int.cast_injective <| by
      simpa only [Function.comp_apply, Pi.zero_apply, Int.cast_zero] using congrFun h0 i
    rw [Pi.zero_apply, hx_mul i, hxi, mul_zero]
  have hP_eq : P = Projectivization.mk ℚ (Int.cast ∘ x) hx_rat_ne := P.mk_rep.symm.trans
    ((Projectivization.mk_eq_mk_iff ℚ _ P.rep hx_rat_ne P.rep_ne_zero).2
      ⟨Units.mk0 ((D : ℚ) / (g : ℚ))
        (div_ne_zero (Int.cast_ne_zero.mpr hD) (Int.cast_ne_zero.mpr hg)), funext fun i => by
          simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul,
            Function.comp_apply]
          rw [div_mul_eq_mul_div, ← hy_rat i, hx_mul i, Int.cast_mul,
            mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hg)]⟩).symm
  refine ⟨x, hx_rat_ne, hgcd, hP_eq, ?_⟩
  rw [hP_eq, Projectivization.mulHeight_mk hx_rat_ne, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd]
  simpa only [iSup, ← Set.range_comp, Function.comp_def, Int.cast_abs] using
    (Set.finite_range fun i => |x i|).map_sSup_of_monotone (Set.range_nonempty _)
      (Int.cast_mono : Monotone (Int.cast : ℤ → ℝ))

end ProjectiveNorthcott

/-! ### 2. Number Field Extension Functoriality & Absolute Weil Height API -/

section FieldExtensionFunctoriality

open scoped IntermediateField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped Classical in
private lemma sum_mult_placesOver_eq_mul_finrank (v : NumberField.InfinitePlace K) :
    ∑ w ∈ Finset.univ.filter (fun w : NumberField.InfinitePlace L =>
        w.comap (algebraMap K L) = v), w.mult =
      v.mult * Module.finrank K L := by
  have hlo (w : NumberField.InfinitePlace L) : w.comap (algebraMap K L) = v ↔ w.LiesOver v :=
    ⟨fun h => ⟨AbsoluteValue.ext fun a => by
      rw [AbsoluteValue.under_apply]
      exact NumberField.InfinitePlace.comp_of_comap_eq h a⟩,
      fun h => by have := h; exact NumberField.InfinitePlace.LiesOver.comap_eq w v⟩
  have hS_eq : (Finset.univ.filter fun w : NumberField.InfinitePlace L =>
      w.comap (algebraMap K L) = v) = (v.placesOver L).toFinset := Finset.ext fun w => by
    rw [Finset.mem_filter, Set.mem_toFinset]
    exact ⟨fun h => (hlo w).mp h.2, fun h => ⟨Finset.mem_univ w, (hlo w).mpr h⟩⟩
  rw [Finset.sum_congr rfl fun w hw => show w.mult = v.mult * v.inertiaDeg w from by
      have := (hlo w).mp (Finset.mem_filter.mp hw).2
      let _ := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
      rw [NumberField.InfinitePlace.inertiaDeg_eq_finrank v w,
        NumberField.InfinitePlace.mult_mul_finrank v w],
    ← Finset.mul_sum, hS_eq, NumberField.InfinitePlace.sum_inertiaDeg_eq_finrank K L]

private lemma prod_infinitePlace_algebraMap {ι : Type*} (x : ι → K) :
    (∏ w : NumberField.InfinitePlace L, (⨆ i, w (algebraMap K L (x i))) ^ w.mult) =
      (∏ v : NumberField.InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ Module.finrank K L := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun w : NumberField.InfinitePlace L => w.comap (algebraMap K L))
      (fun _ _ => Finset.mem_univ _) (fun w => (⨆ i, w (algebraMap K L (x i))) ^ w.mult),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hconst (w : NumberField.InfinitePlace L) (hw : w ∈ Finset.univ.filter
      (fun w : NumberField.InfinitePlace L => w.comap (algebraMap K L) = v)) :
      (⨆ i, w (algebraMap K L (x i))) ^ w.mult = (⨆ i, v (x i)) ^ w.mult := by
    have heq : ∀ i, w (algebraMap K L (x i)) = v (x i) := fun i =>
      NumberField.InfinitePlace.comp_of_comap_eq (Finset.mem_filter.mp hw).2 (x i)
    simp_rw [heq]
  rw [Finset.prod_congr rfl hconst, Finset.prod_pow_eq_pow_sum,
    sum_mult_placesOver_eq_mul_finrank v, pow_mul]

private lemma prod_finitePlace_algebraMap {ι : Type*} [Finite ι] (y : ι → 𝓞 K) (hy : y ≠ 0) :
    (∏ᶠ w : NumberField.FinitePlace L, ⨆ i, w (algebraMap K L (y i : K))) =
      (∏ᶠ v : NumberField.FinitePlace K, ⨆ i, v (y i : K)) ^ Module.finrank K L := by
  let yL : ι → 𝓞 L := fun i => algebraMap (𝓞 K) (𝓞 L) (y i)
  have hyL : yL ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨i, by
      simpa only [yL, Pi.zero_apply, ne_eq,
        map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))] using hi⟩
  have : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  have hspan : Ideal.span (Set.range yL) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span]
    change Ideal.span (Set.range (algebraMap (𝓞 K) (𝓞 L) ∘ y)) = _
    rw [Set.range_comp]
  have habs : (Ideal.span (Set.range yL)).absNorm =
      (Ideal.span (Set.range y)).absNorm ^ Module.finrank K L := by
    rw [hspan, Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  have hK_eq : (∏ᶠ v : NumberField.FinitePlace K, ⨆ i, v (y i : K)) =
      ((Ideal.span (Set.range y)).absNorm : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_right (NumberField.absNorm_mul_finprod_finitePlace_eq_one hy)
  have hL_eq : (∏ᶠ w : NumberField.FinitePlace L, ⨆ i, w (yL i : L)) =
      (((Ideal.span (Set.range y)).absNorm : ℝ) ^ Module.finrank K L)⁻¹ := by
    rw [← Nat.cast_pow, ← habs]
    exact eq_inv_of_mul_eq_one_right (NumberField.absNorm_mul_finprod_finitePlace_eq_one hyL)
  have hcoe (i : ι) : algebraMap K L (y i : K) = (yL i : L) := rfl
  simp_rw [hcoe]
  rw [hL_eq, hK_eq, ← inv_pow]

/-- Degree-scaling formula for projective multiplicative height under a finite extension of number
fields `K → L`: `mulHeight (algebraMap K L ∘ x) = mulHeight x ^ [L : K]`. -/
theorem mulHeight_algebraMap {ι : Type*} [Finite ι] (x : ι → K) :
    Height.mulHeight (fun i => algebraMap K L (x i)) =
      Height.mulHeight x ^ Module.finrank K L := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
  choose y hy using hb
  let c : K := ((b : 𝓞 K) : K)
  have hc : c ≠ 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne (nonZeroDivisors.coe_ne_zero b)
  have hy_eq : (fun i => (y i : K)) = c • x := funext fun i => by
    simpa [c, Algebra.smul_def] using hy i
  have hyK_ne : (fun i => (y i : K)) ≠ 0 := by
    rw [hy_eq]
    exact smul_ne_zero hc hx
  have hy_ne : y ≠ 0 := fun h0 => hyK_ne (funext fun i => by simp [congrFun h0 i])
  have hL_scale : (fun i => algebraMap K L (y i : K)) =
      (algebraMap K L c) • (fun i => algebraMap K L (x i)) := funext fun i => by
    simp [congrFun hy_eq i, Pi.smul_apply, smul_eq_mul, map_mul]
  have hyL_ne : (fun i => algebraMap K L (y i : K)) ≠ 0 := by
    rw [hL_scale]
    exact smul_ne_zero ((map_ne_zero (algebraMap K L)).mpr hc) (fun h0 => hx (funext fun i =>
      (algebraMap K L).injective (by simpa using congrFun h0 i)))
  rw [← Height.mulHeight_smul_eq_mulHeight x hc, ← hy_eq,
    ← Height.mulHeight_smul_eq_mulHeight (fun i => algebraMap K L (x i))
      ((map_ne_zero (algebraMap K L)).mpr hc), ← hL_scale,
    NumberField.mulHeight_eq hyL_ne, NumberField.mulHeight_eq hyK_ne,
    mul_pow, prod_infinitePlace_algebraMap (K := K) (L := L) (fun i => (y i : K)),
    prod_finitePlace_algebraMap (K := K) (L := L) y hy_ne]

/-- Degree-scaling formula for projective logarithmic height under a finite extension of number
fields `K → L`: `logHeight (algebraMap K L ∘ x) = [L : K] * logHeight x`. -/
theorem logHeight_algebraMap {ι : Type*} [Finite ι] (x : ι → K) :
    Height.logHeight (fun i => algebraMap K L (x i)) =
      Module.finrank K L * Height.logHeight x := by
  simp only [Height.logHeight_eq_log_mulHeight, mulHeight_algebraMap, Real.log_pow]

/-- Degree-scaling formula for `Height.mulHeight₁` under a finite extension of number fields
`K → L`: `mulHeight₁ (algebraMap K L x) = mulHeight₁ x ^ [L : K]`. -/
theorem mulHeight₁_algebraMap (x : K) :
    Height.mulHeight₁ (algebraMap K L x) = Height.mulHeight₁ x ^ Module.finrank K L := by
  simp only [Height.mulHeight₁_eq_mulHeight]
  rw [show ![algebraMap K L x, (1 : L)] = fun i => algebraMap K L (![x, 1] i) from
    funext fun | 0 => rfl | 1 => (map_one _).symm, mulHeight_algebraMap]

/-- Degree-scaling formula for `Height.logHeight₁` under a finite extension of number fields
`K → L`: `logHeight₁ (algebraMap K L x) = [L : K] * logHeight₁ x`. -/
theorem logHeight₁_algebraMap (x : K) :
    Height.logHeight₁ (algebraMap K L x) = Module.finrank K L * Height.logHeight₁ x := by
  simp only [Height.logHeight₁_eq_log_mulHeight₁, mulHeight₁_algebraMap, Real.log_pow]

/-- `NumberField.absMulHeight₁` equals `(Height.mulHeight₁ x) ^ [K : ℚ]⁻¹` for any number field
`K` containing `x`, independently of the choice of ambient field. -/
theorem absMulHeight₁_eq_mulHeight₁_rpow (x : K) :
    NumberField.absMulHeight₁ x = Height.mulHeight₁ x ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
  have halg : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  simp only [NumberField.absMulHeight₁, halg, ↓reduceDIte]
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional halg
  have : NumberField ℚ⟮x⟯ := {}
  have hmul : Height.mulHeight₁ x =
      Height.mulHeight₁ (IntermediateField.AdjoinSimple.gen ℚ x) ^ Module.finrank ℚ⟮x⟯ K := by
    rw [← mulHeight₁_algebraMap (L := K), IntermediateField.AdjoinSimple.algebraMap_gen]
  rw [hmul, ← Real.rpow_natCast, ← Real.rpow_mul (Height.mulHeight₁_nonneg _),
    ← Module.finrank_mul_finrank ℚ ℚ⟮x⟯ K, Nat.cast_mul, mul_inv,
    mul_comm (Module.finrank ℚ ℚ⟮x⟯ : ℝ)⁻¹, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ⟮x⟯) (M := K))).ne', one_mul]

/-- Logarithmic form of `absMulHeight₁_eq_mulHeight₁_rpow`. -/
theorem absLogHeight₁_eq_logHeight₁_div (x : K) :
    NumberField.absLogHeight₁ x = Height.logHeight₁ x / Module.finrank ℚ K := by
  rw [NumberField.absLogHeight₁, absMulHeight₁_eq_mulHeight₁_rpow,
    Real.log_rpow (Height.mulHeight₁_pos x), ← Height.logHeight₁_eq_log_mulHeight₁,
    div_eq_mul_inv, mul_comm]

private lemma absMulHeight₁_eq_of_minpoly_eq {F₁ F₂ : Type*} [Field F₁] [CharZero F₁]
    [Field F₂] [CharZero F₂] {x : F₁} {y : F₂} (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y)
    (hmp : minpoly ℚ x = minpoly ℚ y) :
    NumberField.absMulHeight₁ x = NumberField.absMulHeight₁ y := by
  let heqv : ℚ⟮x⟯ ≃ₐ[ℚ] ℚ⟮y⟯ := (IntermediateField.adjoinRootEquivAdjoin ℚ hx).symm.trans
    ((AdjoinRoot.algEquivOfEq ℚ _ _ hmp).trans (IntermediateField.adjoinRootEquivAdjoin ℚ hy))
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  have : FiniteDimensional ℚ ℚ⟮y⟯ := IntermediateField.adjoin.finiteDimensional hy
  have : NumberField ℚ⟮x⟯ := {}
  have : NumberField ℚ⟮y⟯ := {}
  have hgen : heqv (IntermediateField.AdjoinSimple.gen ℚ x) =
      IntermediateField.AdjoinSimple.gen ℚ y := by
    simp only [heqv, AlgEquiv.trans_apply, IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen,
      AdjoinRoot.algEquivOfEq_root, IntermediateField.adjoinRootEquivAdjoin_apply_root]
  have halg : Height.mulHeight₁ (heqv (IntermediateField.AdjoinSimple.gen ℚ x)) =
      Height.mulHeight₁ (IntermediateField.AdjoinSimple.gen ℚ x) := by
    let _ : Algebra ℚ⟮x⟯ ℚ⟮y⟯ := heqv.toRingHom.toAlgebra
    let eLin : ℚ⟮x⟯ ≃ₗ[ℚ⟮x⟯] ℚ⟮y⟯ :=
      { toFun := heqv, invFun := heqv.symm, map_add' := heqv.map_add,
        map_smul' := fun c z => map_mul heqv c z, left_inv := heqv.left_inv,
        right_inv := heqv.right_inv }
    have h1 := mulHeight₁_algebraMap (K := ℚ⟮x⟯) (L := ℚ⟮y⟯)
      (IntermediateField.AdjoinSimple.gen ℚ x)
    rwa [eLin.finrank_eq.symm.trans (Module.finrank_self _), pow_one] at h1
  symm
  simp only [NumberField.absMulHeight₁, hx, hy, ↓reduceDIte, ← hgen, halg,
    heqv.toLinearEquiv.finrank_eq.symm]

/-- `NumberField.absMulHeight₁` is invariant under arbitrary field homomorphisms in char zero. -/
theorem absMulHeight₁_map {F₁ F₂ : Type*} [Field F₁] [CharZero F₁] [Field F₂] [CharZero F₂]
    (f : F₁ →+* F₂) (x : F₁) : NumberField.absMulHeight₁ (f x) = NumberField.absMulHeight₁ x := by
  classical
  by_cases hx : IsIntegral ℚ x
  · exact absMulHeight₁_eq_of_minpoly_eq (hx.map f.toRatAlgHom) hx
      (minpoly.algHom_eq f.toRatAlgHom f.toRatAlgHom.injective x)
  · have hfx : ¬ IsIntegral ℚ (f x) :=
      mt (isIntegral_algHom_iff f.toRatAlgHom f.toRatAlgHom.injective).mp hx
    simp [NumberField.absMulHeight₁, hx, hfx]

end FieldExtensionFunctoriality

/-! ### 2b. Arithmetic Properties & House Comparison for `absMulHeight₁` -/

section AbsHeightAPI

open scoped IntermediateField

private lemma absMulHeight₁_eq_mulHeight₁_of_numberField {E K : Type*} [Field E] [NumberField E]
    [Field K] [CharZero K] (f : E →+* K) (z : E) :
    NumberField.absMulHeight₁ (f z) =
      Height.mulHeight₁ z ^ (Module.finrank ℚ E : ℝ)⁻¹ := by
  rw [absMulHeight₁_map f z, absMulHeight₁_eq_mulHeight₁_rpow]

private lemma exists_numberField_pair.{u} {K : Type u} [Field K] [CharZero K]
    {x y : K} (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y) :
    ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (f : E →+* K) (x₀ y₀ : E),
      f x₀ = x ∧ f y₀ = y := by
  have : FiniteDimensional ℚ ℚ⟮x, y⟯ := IntermediateField.finiteDimensional_adjoin_pair hx hy
  exact ⟨ℚ⟮x, y⟯, inferInstance, {}, algebraMap ℚ⟮x, y⟯ K,
    ⟨x, IntermediateField.subset_adjoin ℚ {x, y} (by simp)⟩,
    ⟨y, IntermediateField.subset_adjoin ℚ {x, y} (by simp)⟩, rfl, rfl⟩

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Absolute multiplicative Weil height of a rational number embedded into a char-zero field. -/
@[simp]
theorem absMulHeight₁_ratCast (q : ℚ) :
    NumberField.absMulHeight₁ (q : K) = Height.mulHeight₁ q := by
  simpa only [eq_ratCast, Module.finrank_self, Nat.cast_one, inv_one, Real.rpow_one] using
    absMulHeight₁_eq_mulHeight₁_of_numberField (algebraMap ℚ K) q

/-- The absolute multiplicative Weil height of `0` is `1`. -/
@[simp]
theorem absMulHeight₁_zero : NumberField.absMulHeight₁ (0 : K) = 1 := by
  simpa using absMulHeight₁_ratCast (K := K) 0

/-- The absolute multiplicative Weil height of `1` is `1`. -/
@[simp]
theorem absMulHeight₁_one : NumberField.absMulHeight₁ (1 : K) = 1 := by
  simpa using absMulHeight₁_ratCast (K := K) 1

/-- The absolute multiplicative Weil height of a positive natural number `n` is `n`. -/
theorem absMulHeight₁_natCast (n : ℕ) [NeZero n] : NumberField.absMulHeight₁ (n : K) = n := by
  rw [← Rat.cast_natCast n, absMulHeight₁_ratCast, Rat.mulHeight₁_natCast]

/-- The absolute multiplicative Weil height of an integer `n` is `max n.natAbs 1`. -/
theorem absMulHeight₁_intCast (n : ℤ) : NumberField.absMulHeight₁ (n : K) = max n.natAbs 1 := by
  rw [← Rat.cast_intCast n, absMulHeight₁_ratCast, Rat.mulHeight₁_eq_max,
    Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_one]

/-- Every element has absolute multiplicative Weil height at least `1` (including non-integral
elements, where `absMulHeight₁` takes the junk value `1`). -/
theorem one_le_absMulHeight₁ (x : K) : 1 ≤ NumberField.absMulHeight₁ x := by
  classical
  by_cases hx : IsIntegral ℚ x
  · obtain ⟨E, _, _, f, z, _, rfl, _⟩ := exists_numberField_pair hx hx
    rw [absMulHeight₁_eq_mulHeight₁_of_numberField f z]
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · simp [NumberField.absMulHeight₁, hx]

/-- `NumberField.absMulHeight₁` is always positive. -/
theorem absMulHeight₁_pos (x : K) : 0 < NumberField.absMulHeight₁ x :=
  lt_of_lt_of_le zero_lt_one (one_le_absMulHeight₁ x)

/-- `NumberField.absMulHeight₁` is always nonzero. -/
theorem absMulHeight₁_ne_zero (x : K) : NumberField.absMulHeight₁ x ≠ 0 := (absMulHeight₁_pos x).ne'

/-- `NumberField.absMulHeight₁` is always nonnegative. -/
theorem absMulHeight₁_nonneg (x : K) : 0 ≤ NumberField.absMulHeight₁ x := (absMulHeight₁_pos x).le

/-- `NumberField.absLogHeight₁` is always nonnegative. -/
theorem absLogHeight₁_nonneg (x : K) : 0 ≤ NumberField.absLogHeight₁ x :=
  Real.log_nonneg (one_le_absMulHeight₁ x)

/-- Negation invariance of `NumberField.absMulHeight₁`. -/
theorem absMulHeight₁_neg (x : K) :
    NumberField.absMulHeight₁ (-x) = NumberField.absMulHeight₁ x := by
  classical
  by_cases hx : IsIntegral ℚ x
  · obtain ⟨E, _, _, f, z, _, rfl, _⟩ := exists_numberField_pair hx hx
    rw [← map_neg f, absMulHeight₁_eq_mulHeight₁_of_numberField f (-z),
      absMulHeight₁_eq_mulHeight₁_of_numberField f z, Height.mulHeight₁_neg]
  · simp [NumberField.absMulHeight₁, hx,
      show ¬ IsIntegral ℚ (-x) from fun h => hx (by simpa using h.neg)]

/-- Inversion invariance of `NumberField.absMulHeight₁`. -/
theorem absMulHeight₁_inv (x : K) :
    NumberField.absMulHeight₁ x⁻¹ = NumberField.absMulHeight₁ x := by
  classical
  rcases eq_or_ne x 0 with rfl | _
  · simp
  by_cases hx : IsIntegral ℚ x
  · obtain ⟨E, _, _, f, z, _, rfl, _⟩ := exists_numberField_pair hx hx
    rw [← map_inv₀ f, absMulHeight₁_eq_mulHeight₁_of_numberField f z⁻¹,
      absMulHeight₁_eq_mulHeight₁_of_numberField f z, Height.mulHeight₁_inv]
  · have hix : ¬ IsIntegral ℚ x⁻¹ := fun h =>
      hx (isAlgebraic_iff_isIntegral.mp (IsAlgebraic.inv_iff.mp (isAlgebraic_iff_isIntegral.mpr h)))
    simp [NumberField.absMulHeight₁, hx, hix]

/-- Natural power scaling of `NumberField.absMulHeight₁`. -/
theorem absMulHeight₁_pow (x : K) (n : ℕ) :
    NumberField.absMulHeight₁ (x ^ n) = NumberField.absMulHeight₁ x ^ n := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases hx : IsIntegral ℚ x
  · obtain ⟨E, _, _, f, z, _, rfl, _⟩ := exists_numberField_pair hx hx
    rw [← map_pow f, absMulHeight₁_eq_mulHeight₁_of_numberField f (z ^ n),
      absMulHeight₁_eq_mulHeight₁_of_numberField f z, Height.mulHeight₁_pow, ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul (Height.mulHeight₁_nonneg _),
      ← Real.rpow_mul (Height.mulHeight₁_nonneg _), mul_comm]
  · simp [NumberField.absMulHeight₁, hx,
      show ¬ IsIntegral ℚ (x ^ n) from fun h => hx (h.of_pow (Nat.pos_of_ne_zero hn))]

/-- Submultiplicativity of `NumberField.absMulHeight₁` for algebraic elements. -/
theorem absMulHeight₁_mul_le {x y : K} (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y) :
    NumberField.absMulHeight₁ (x * y) ≤
      NumberField.absMulHeight₁ x * NumberField.absMulHeight₁ y := by
  obtain ⟨E, _, _, f, x₀, y₀, rfl, rfl⟩ := exists_numberField_pair hx hy
  rw [← map_mul f, absMulHeight₁_eq_mulHeight₁_of_numberField f (x₀ * y₀),
    absMulHeight₁_eq_mulHeight₁_of_numberField f x₀,
    absMulHeight₁_eq_mulHeight₁_of_numberField f y₀,
    ← Real.mul_rpow (Height.mulHeight₁_nonneg _) (Height.mulHeight₁_nonneg _)]
  exact Real.rpow_le_rpow (Height.mulHeight₁_nonneg _) (Height.mulHeight₁_mul_le x₀ y₀)
    (by positivity)

/-- Triangle inequality for `NumberField.absMulHeight₁` on algebraic elements:
`absMulHeight₁ (x + y) ≤ 2 * absMulHeight₁ x * absMulHeight₁ y`. -/
theorem absMulHeight₁_add_le {x y : K} (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y) :
    NumberField.absMulHeight₁ (x + y) ≤
      2 * NumberField.absMulHeight₁ x * NumberField.absMulHeight₁ y := by
  obtain ⟨E, _, _, f, x₀, y₀, rfl, rfl⟩ := exists_numberField_pair hx hy
  have hbound : Height.mulHeight₁ (x₀ + y₀) ≤
      (2 : ℝ) ^ Module.finrank ℚ E * Height.mulHeight₁ x₀ * Height.mulHeight₁ y₀ := by
    simpa only [NumberField.totalWeight_eq_finrank] using Height.mulHeight₁_add_le x₀ y₀
  rw [← map_add f, absMulHeight₁_eq_mulHeight₁_of_numberField f (x₀ + y₀),
    absMulHeight₁_eq_mulHeight₁_of_numberField f x₀,
    absMulHeight₁_eq_mulHeight₁_of_numberField f y₀]
  refine (Real.rpow_le_rpow (Height.mulHeight₁_nonneg _) hbound (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Height.mulHeight₁_nonneg _),
    Real.mul_rpow (by positivity) (Height.mulHeight₁_nonneg _),
    Real.pow_rpow_inv_natCast zero_le_two Module.finrank_pos.ne']

/-- Subadditivity of `NumberField.absLogHeight₁` under multiplication of algebraic elements. -/
theorem absLogHeight₁_mul_le {x y : K} (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y) :
    NumberField.absLogHeight₁ (x * y) ≤
      NumberField.absLogHeight₁ x + NumberField.absLogHeight₁ y := by
  simp only [NumberField.absLogHeight₁]
  rw [← Real.log_mul (absMulHeight₁_ne_zero x) (absMulHeight₁_ne_zero y)]
  exact Real.log_le_log (absMulHeight₁_pos _) (absMulHeight₁_mul_le hx hy)

/-- Triangle inequality for `NumberField.absLogHeight₁` on algebraic elements. -/
theorem absLogHeight₁_add_le {x y : K} (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y) :
    NumberField.absLogHeight₁ (x + y) ≤
      Real.log 2 + NumberField.absLogHeight₁ x + NumberField.absLogHeight₁ y := by
  simp only [NumberField.absLogHeight₁]
  rw [← Real.log_mul two_ne_zero (absMulHeight₁_ne_zero x),
    ← Real.log_mul (mul_ne_zero two_ne_zero (absMulHeight₁_ne_zero x)) (absMulHeight₁_ne_zero y)]
  exact Real.log_le_log (absMulHeight₁_pos _) (absMulHeight₁_add_le hx hy)

end CharZero

section HouseComparison

open NumberField

private lemma finitePlace_norm_le_one_of_int {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (a : 𝓞 K) : v (a : K) ≤ 1 := by
  rw [← v.norm_embedding_eq]
  exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal a

private lemma mulHeight₁_int_eq_prod_infinite {K : Type*} [Field K] [NumberField K] (a : 𝓞 K) :
    Height.mulHeight₁ (a : K) =
      ∏ v : NumberField.InfinitePlace K, max (v (a : K)) 1 ^ v.mult := by
  rw [NumberField.mulHeight₁_eq]
  have hfin : (∏ᶠ v : NumberField.FinitePlace K, max (v (a : K)) 1) = 1 :=
    finprod_eq_one_of_forall_eq_one fun v => max_eq_right (finitePlace_norm_le_one_of_int v a)
  rw [hfin, mul_one]

/-- For any element `a : K` of a number field, its house is bounded above by its multiplicative
Weil height over `K`. -/
theorem house_le_mulHeight₁ {K : Type*} [Field K] [NumberField K] (a : K) :
    NumberField.house a ≤ Height.mulHeight₁ a := by
  classical
  have hfin : 1 ≤ ∏ᶠ v : NumberField.FinitePlace K, max (v a) 1 :=
    one_le_finprod fun v => le_max_right _ _
  have hnn : Finset.univ.sup' Finset.univ_nonempty (fun φ : K →+* ℂ => ‖φ a‖₊) ≤
      ⟨Height.mulHeight₁ a, Height.mulHeight₁_nonneg _⟩ :=
    Finset.sup'_le Finset.univ_nonempty _ fun φ _ => by
      change ‖φ a‖ ≤ Height.mulHeight₁ a
      let v := NumberField.InfinitePlace.mk φ
      have hinf : max (v a) 1 ^ v.mult ≤
          ∏ w : NumberField.InfinitePlace K, max (w a) 1 ^ w.mult := by
        rw [← Finset.mul_prod_erase Finset.univ
          (fun w : NumberField.InfinitePlace K => max (w a) 1 ^ w.mult) (Finset.mem_univ v)]
        exact le_mul_of_one_le_right (by positivity)
          (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_right _ _))
      have hv_le : ‖φ a‖ ≤ max (v a) 1 ^ v.mult :=
        (le_max_left (v a) 1).trans (le_self_pow₀ (le_max_right _ _) v.mult_ne_zero)
      rw [NumberField.mulHeight₁_eq]
      exact hv_le.trans (hinf.trans (le_mul_of_one_le_right
        (Finset.prod_nonneg fun _ _ => by positivity) hfin))
  rw [NumberField.house_eq_sup']
  exact NNReal.coe_le_coe.mpr hnn

/-- For an algebraic integer `a : 𝓞 K`, its absolute multiplicative Weil height is at most
`max (house a) 1`. -/
theorem absMulHeight₁_le_max_house_one {K : Type*} [Field K] [NumberField K] (a : 𝓞 K) :
    NumberField.absMulHeight₁ (a : K) ≤ max (NumberField.house (a : K)) 1 := by
  rw [absMulHeight₁_eq_mulHeight₁_rpow, mulHeight₁_int_eq_prod_infinite a]
  have hinf (v : NumberField.InfinitePlace K) : v (a : K) ≤ NumberField.house (a : K) := by
    rw [← v.norm_embedding_eq]
    exact NumberField.norm_embedding_le_house (a : K) v.embedding
  have hprod : (∏ v : NumberField.InfinitePlace K, max (v (a : K)) 1 ^ v.mult) ≤
      max (NumberField.house (a : K)) 1 ^ Module.finrank ℚ K := by
    calc
      (∏ v : NumberField.InfinitePlace K, max (v (a : K)) 1 ^ v.mult)
          ≤ ∏ v : NumberField.InfinitePlace K, max (NumberField.house (a : K)) 1 ^ v.mult := by
        gcongr with v
        exact hinf v
      _ = max (NumberField.house (a : K)) 1 ^ Module.finrank ℚ K := by
        rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]
  exact (Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => by positivity) hprod
    (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast (zero_le_one.trans (le_max_right _ _)) Module.finrank_pos.ne')

end HouseComparison

end AbsHeightAPI

/-! ### 3. Mahler–Weil Identity, Height-1 Roots of Unity, & Bounded-Degree Northcott -/

section MahlerWeilIdentity

open scoped _root_.Polynomial IntermediateField

/-- The primitive integer minimal polynomial of an element `α` over `ℚ`, obtained as the primitive
part of an integer normalization of `minpoly ℚ α`. Its leading-coefficient sign is unnormalized
(determined only up to `±1`), and for non-integral `α` (`¬ IsIntegral ℚ α`), where
`minpoly ℚ α = 0`, it takes the junk value `1`. -/
noncomputable def primitiveMinPoly {K : Type*} [Field K] [CharZero K] (α : K) : ℤ[X] :=
  (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)).primPart

section PrimitiveMinPolyAPI

variable {K : Type*} [Field K] [CharZero K]

/-- Specification equation unfolding `primitiveMinPoly α`. -/
theorem primitiveMinPoly_def (α : K) :
    primitiveMinPoly α =
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)).primPart := by
  unfold primitiveMinPoly
  rfl

/-- On non-integral elements, `primitiveMinPoly α` evaluates to the junk value `1`. -/
theorem primitiveMinPoly_of_not_isIntegral {α : K} (hx : ¬ IsIntegral ℚ α) :
    primitiveMinPoly α = 1 := by
  unfold primitiveMinPoly
  rw [minpoly.eq_zero hx, (IsLocalization.integerNormalization_eq_zero_iff le_rfl 0).mpr rfl,
    Polynomial.primPart_zero]

/-- `primitiveMinPoly α` is a primitive integer polynomial. -/
theorem primitiveMinPoly_isPrimitive (α : K) : (primitiveMinPoly α).IsPrimitive := by
  unfold primitiveMinPoly
  exact Polynomial.isPrimitive_primPart _

/-- `primitiveMinPoly α` is always nonzero (including when `¬ IsIntegral ℚ α`, where it is `1`). -/
theorem primitiveMinPoly_ne_zero (α : K) : primitiveMinPoly α ≠ 0 := by
  unfold primitiveMinPoly
  exact Polynomial.primPart_ne_zero _

private lemma primitiveMinPoly_leadingCoeff_ne_zero (α : K) :
    (primitiveMinPoly α).leadingCoeff ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr (primitiveMinPoly_ne_zero α)

/-- Any integral element `α` over `ℚ` is a root of `primitiveMinPoly α`. -/
theorem aeval_primitiveMinPoly {α : K} (hx : IsIntegral ℚ α) :
    Polynomial.aeval α (primitiveMinPoly α) = 0 := by
  unfold primitiveMinPoly
  let p₀ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)
  have hp0 : p₀ ≠ 0 :=
    (IsFractionRing.integerNormalization_eq_zero_iff (A := ℤ) (K := ℚ)
      (p := minpoly ℚ α)).not.mpr (minpoly.ne_zero hx)
  exact Polynomial.aeval_primPart_eq_zero hp0 <|
    IsLocalization.integerNormalization_aeval_eq_zero _ (minpoly ℚ α) (minpoly.aeval ℚ α)

/-- Over `ℚ`, `primitiveMinPoly α` agrees with `minpoly ℚ α` up to multiplication by its nonzero
leading coefficient. -/
theorem primitiveMinPoly_map_rat {α : K} (hx : IsIntegral ℚ α) :
    (primitiveMinPoly α).map (Int.castRingHom ℚ) =
      Polynomial.C ((primitiveMinPoly α).leadingCoeff : ℚ) * minpoly ℚ α := by
  unfold primitiveMinPoly
  let p₀ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)
  obtain ⟨b, -, hb_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ α)
  have hp0 : p₀ ≠ 0 := (IsFractionRing.integerNormalization_eq_zero_iff (A := ℤ) (K := ℚ)
    (p := minpoly ℚ α)).not.mpr (minpoly.ne_zero hx)
  have hc0 : p₀.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hp0
  have hmap : Polynomial.C (p₀.content : ℚ) * p₀.primPart.map (Int.castRingHom ℚ) =
      Polynomial.C (b : ℚ) * minpoly ℚ α := by
    have h1 : (Polynomial.C p₀.content * p₀.primPart).map (Int.castRingHom ℚ) =
        p₀.map (algebraMap ℤ ℚ) := by
      rw [← p₀.eq_C_content_mul_primPart]
      rfl
    rw [Polynomial.map_mul, Polynomial.map_C] at h1
    change Polynomial.C (p₀.content : ℚ) * p₀.primPart.map (Int.castRingHom ℚ) =
      p₀.map (algebraMap ℤ ℚ) at h1
    rw [h1, hb_eq, Algebra.smul_def]
    rfl
  have hC : p₀.primPart.map (Int.castRingHom ℚ) =
      Polynomial.C ((b : ℚ) / (p₀.content : ℚ)) * minpoly ℚ α := by
    have hinv := congrArg (Polynomial.C ((p₀.content : ℚ)⁻¹) * ·) hmap
    rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hc0),
      Polynomial.C_1, one_mul, ← mul_assoc, ← Polynomial.C_mul, inv_mul_eq_div] at hinv
  have hlc : (p₀.primPart.leadingCoeff : ℚ) = (b : ℚ) / (p₀.content : ℚ) := by
    have h := congrArg Polynomial.leadingCoeff hC
    rwa [Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℚ) Int.cast_injective,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      (minpoly.monic hx).leadingCoeff, mul_one] at h
  rwa [hlc]

/-- The degree of `primitiveMinPoly α` equals the degree of `minpoly ℚ α`. -/
theorem natDegree_primitiveMinPoly {α : K} (hx : IsIntegral ℚ α) :
    (primitiveMinPoly α).natDegree = (minpoly ℚ α).natDegree := by
  rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective
      (primitiveMinPoly α), primitiveMinPoly_map_rat hx,
    Polynomial.natDegree_C_mul (Int.cast_ne_zero.mpr (primitiveMinPoly_leadingCoeff_ne_zero α))]

/-- For any algebraic element `α`, `primitiveMinPoly α` is irreducible in `ℤ[X]`. -/
theorem primitiveMinPoly_irreducible {α : K} (hx : IsIntegral ℚ α) :
    Irreducible (primitiveMinPoly α) := by
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (primitiveMinPoly_isPrimitive α), primitiveMinPoly_map_rat hx]
  exact (Associated.irreducible_iff (associated_unit_mul_left _ _ <| Polynomial.isUnit_C.mpr <|
    IsUnit.mk0 _ (Int.cast_ne_zero.mpr (primitiveMinPoly_leadingCoeff_ne_zero α)))).mpr
    (minpoly.irreducible hx)

/-- For any nonzero algebraic element `α`, the constant term of `primitiveMinPoly α` is nonzero. -/
theorem primitiveMinPoly_coeff_zero_ne_zero {α : K} (hx : IsIntegral ℚ α) (hα : α ≠ 0) :
    (primitiveMinPoly α).coeff 0 ≠ 0 := by
  intro h0
  have hmul : ((primitiveMinPoly α).leadingCoeff : ℚ) * (minpoly ℚ α).coeff 0 = 0 := by
    have hcoeff := congrArg (fun p : ℚ[X] => p.coeff 0) (primitiveMinPoly_map_rat hx)
    simp only [Polynomial.coeff_map, eq_intCast, h0, Int.cast_zero,
      Polynomial.coeff_C_mul] at hcoeff
    exact hcoeff.symm
  exact (mul_ne_zero (Int.cast_ne_zero.mpr (primitiveMinPoly_leadingCoeff_ne_zero α))
    (minpoly.coeff_zero_ne_zero hx hα)) hmul

end PrimitiveMinPolyAPI

section GaussAndMahlerBridge

private lemma gaussNorm_le_of_coeff_le {R : Type*} [Ring R] (v : AbsoluteValue R ℝ)
    {c B : ℝ} {p : R[X]} (h : ∀ i, v (p.coeff i) * c ^ i ≤ B) :
    p.gaussNorm v c ≤ B :=
  (p.exists_eq_gaussNorm v c).elim fun _ hi => hi ▸ h _

private lemma gaussNorm_X_sub_C {L : Type*} [Field L] [NumberField L]
    (w : NumberField.FinitePlace L) (r : L) :
    (Polynomial.X - Polynomial.C r).gaussNorm w.val 1 = max (w r) 1 := by
  rw [NumberField.FinitePlace.coe_apply]
  refine le_antisymm (gaussNorm_le_of_coeff_le w.val fun
    | 0 => by rw [one_pow, mul_one, Polynomial.coeff_sub, Polynomial.coeff_X_zero, zero_sub,
        Polynomial.coeff_C_zero, w.val.map_neg]; exact le_max_left _ _
    | 1 => by simp
    | n + 2 => by
      rw [one_pow, mul_one, Polynomial.coeff_sub, Polynomial.coeff_X_of_ne_one (by omega),
        Polynomial.coeff_C_succ, sub_zero, map_zero]
      exact zero_le_one.trans (le_max_right _ _)) (sup_le ?_ ?_)
  · have h0 := (Polynomial.X - Polynomial.C r).le_gaussNorm w.val zero_le_one 0
    rwa [Polynomial.coeff_sub, Polynomial.coeff_X_zero, zero_sub, Polynomial.coeff_C_zero,
      w.val.map_neg, one_pow, mul_one] at h0
  · have h1 := (Polynomial.X - Polynomial.C r).le_gaussNorm w.val zero_le_one 1
    rwa [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, sub_zero,
      map_one, one_pow, mul_one] at h1

private lemma gaussNorm_primitive_int_eq_one {L : Type*} [Field L] [NumberField L]
    {P : ℤ[X]} (hP : P.IsPrimitive) (w : NumberField.FinitePlace L) :
    (P.map (Int.castRingHom L)).gaussNorm w.val 1 = 1 := by
  refine le_antisymm (gaussNorm_le_of_coeff_le w.val fun i => by
    rw [one_pow, mul_one, Polynomial.coeff_map, eq_intCast]
    exact finitePlace_norm_le_one_of_int w (P.coeff i : 𝓞 L)) ?_
  by_contra hlt
  push Not at hlt
  let d : ℤ := Submodule.IsPrincipal.generator (w.maximalIdeal.asIdeal.under ℤ)
  have hq_span : w.maximalIdeal.asIdeal.under ℤ = Ideal.span {d} :=
    (Submodule.IsPrincipal.span_singleton_generator _).symm
  have hd_dvd (i : ℕ) : d ∣ P.coeff i := (hq_span ▸ Ideal.mem_span_singleton).mp <| by
    rw [Ideal.mem_under, ← NumberField.FinitePlace.norm_lt_one_iff_mem L,
      NumberField.FinitePlace.norm_embedding_eq]
    exact lt_of_le_of_lt (by simpa [NumberField.FinitePlace.coe_apply] using
      (P.map (Int.castRingHom L)).le_gaussNorm w.val zero_le_one i) hlt
  exact (w.maximalIdeal.isPrime.under ℤ).ne_top <| by
    rw [hq_span, Ideal.span_singleton_eq_top]
    exact hP d ((Polynomial.C_dvd_iff_dvd_coeff d P).mpr hd_dvd)

private lemma gaussNorm_splitting_eq_one {L : Type*} [Field L] [NumberField L]
    {P : ℤ[X]} (hP : P.IsPrimitive)
    (hsplit : (P.map (Int.castRingHom L)).Splits) (w : NumberField.FinitePlace L) :
    w (P.leadingCoeff : L) *
      ((P.map (Int.castRingHom L)).roots.map fun r => max (w r) 1).prod = 1 := by
  have hna : IsNonarchimedean (w.val : L → ℝ) := fun a b => w.add_le a b
  have hmul (m : Multiset L) :
      (m.map fun r => Polynomial.X - Polynomial.C r).prod.gaussNorm w.val 1 =
        (m.map fun r => max (w r) 1).prod := by
    induction m using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, ← Polynomial.C_1, Polynomial.gaussNorm_C]
      simp
    | @cons r m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons,
        Polynomial.gaussNorm_mul hna zero_lt_one, gaussNorm_X_sub_C w r, ih]
  have hlc : (P.map (Int.castRingHom L)).leadingCoeff = (P.leadingCoeff : L) := by
    simp [Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom L) Int.cast_injective]
  rw [show w (P.leadingCoeff : L) = (Polynomial.C (P.leadingCoeff : L)).gaussNorm w.val 1 from by
      rw [Polynomial.gaussNorm_C (v := w.val)]
      rfl,
    ← hmul, ← Polynomial.gaussNorm_mul hna zero_lt_one, ← hlc, ← hsplit.eq_prod_roots,
    gaussNorm_primitive_int_eq_one hP w]

private lemma prod_finprod_max_finitePlace {L : Type*} [Field L] [NumberField L] (s : Multiset L) :
    (s.map fun r => ∏ᶠ w : NumberField.FinitePlace L, max (w r) 1).prod =
      ∏ᶠ w : NumberField.FinitePlace L, (s.map fun r => max (w r) 1).prod := by
  classical
  have hfin (r : L) :
      (fun w : NumberField.FinitePlace L => max (w r) 1).HasFiniteMulSupport :=
    (eq_or_ne r 0).elim (by rintro rfl; simpa using Function.hasFiniteMulSupport_one) fun hr =>
      Function.HasFiniteMulSupport.max (NumberField.FinitePlace.hasFiniteMulSupport hr)
        Function.hasFiniteMulSupport_one
  rw [Finset.prod_multiset_map_count]
  refine (Finset.prod_congr rfl fun r _ => finprod_pow (hfin r) (s.count r)).trans ?_
  refine (prod_finprod_comm s.toFinset
    (fun r (w : NumberField.FinitePlace L) => max (w r) 1 ^ s.count r)
    fun r _ => (hfin r).subset fun w hw h1 => hw (by simp [h1])).trans ?_
  exact finprod_congr fun w => (Finset.prod_multiset_map_count s (fun r => max (w r) 1)).symm

private lemma prod_infinitePlace_roots_mahler {L : Type*} [Field L] [NumberField L]
    {P : ℤ[X]} (hsplit : (P.map (Int.castRingHom L)).Splits) :
    (∏ v : NumberField.InfinitePlace L, v (P.leadingCoeff : L) ^ v.mult) *
      (∏ v : NumberField.InfinitePlace L,
        ((P.map (Int.castRingHom L)).roots.map fun r => max (v r) 1).prod ^ v.mult) =
      ((P.map (Int.castRingHom ℂ)).mahlerMeasure) ^ Module.finrank ℚ L := by
  let PL := P.map (Int.castRingHom L)
  let PC := P.map (Int.castRingHom ℂ)
  have hsingle (v : NumberField.InfinitePlace L) :
      v (P.leadingCoeff : L) * (PL.roots.map fun r => max (v r) 1).prod = PC.mahlerMeasure := by
    have hmap : PL.map v.embedding = PC := by
      simp only [PL, PC, Polynomial.map_map]
      congr 1
      exact RingHom.ext_int _ _
    have hlc : v (P.leadingCoeff : L) = ‖PC.leadingCoeff‖ := by
      simp [← v.norm_embedding_eq, PC,
        Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℂ) Int.cast_injective]
    have hprod : (PL.roots.map fun r => max (v r) 1).prod =
        (PC.roots.map fun z => max 1 ‖z‖).prod := by
      rw [← hmap, hsplit.roots_map v.embedding, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => by
        rw [← v.norm_embedding_eq, max_comm]
        rfl)
    rw [hlc, hprod, ← Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  rw [← Finset.prod_mul_distrib,
    Finset.prod_congr rfl (fun v _ => by rw [← mul_pow, hsingle v]),
    Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]

private lemma aeval_minpoly_eq_zero_of_map_eval {K L : Type*} [Field K] [CharZero K]
    [Field L] [CharZero L] {α : K} (hx : IsIntegral ℚ α) {r : L}
    (hr : ((primitiveMinPoly α).map (Int.castRingHom L)).eval r = 0) :
    Polynomial.aeval r (minpoly ℚ α) = 0 := by
  have hmap : (primitiveMinPoly α).map (Int.castRingHom L) =
      ((primitiveMinPoly α).map (Int.castRingHom ℚ)).map (algebraMap ℚ L) := by
    rw [Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ L).comp (Int.castRingHom ℚ)) (Int.castRingHom L)]
  rw [hmap, primitiveMinPoly_map_rat hx, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hr
  have hr1 := hr.resolve_left (by simp [primitiveMinPoly_leadingCoeff_ne_zero α])
  rwa [Polynomial.aeval_def, ← Polynomial.eval_map]

private lemma absMulHeight₁_root_primitiveMinPoly {K L : Type*} [Field K] [CharZero K]
    [Field L] [CharZero L] {α : K} (hx : IsIntegral ℚ α)
    {r : L} (hr : r ∈ ((primitiveMinPoly α).map (Int.castRingHom L)).roots) :
    NumberField.absMulHeight₁ r = NumberField.absMulHeight₁ α := by
  have hr0 := (Polynomial.mem_roots
    ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr (primitiveMinPoly_ne_zero α))).mp hr
  have hmin := aeval_minpoly_eq_zero_of_map_eval hx (Polynomial.IsRoot.def.mp hr0)
  exact absMulHeight₁_eq_of_minpoly_eq ⟨minpoly ℚ α, minpoly.monic hx, hmin⟩ hx
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) hmin (minpoly.monic hx)).symm

private lemma splittingField_primitiveMinPoly_splits {K : Type*} [Field K] [CharZero K]
    {α : K} (hx : IsIntegral ℚ α) :
    ((primitiveMinPoly α).map (Int.castRingHom (minpoly ℚ α).SplittingField)).Splits := by
  have h1 : (primitiveMinPoly α).map (Int.castRingHom (minpoly ℚ α).SplittingField) =
      ((primitiveMinPoly α).map (Int.castRingHom ℚ)).map
        (algebraMap ℚ (minpoly ℚ α).SplittingField) := by
    rw [Polynomial.map_map]
    congr 1
  rw [h1, primitiveMinPoly_map_rat hx, Polynomial.map_mul, Polynomial.map_C]
  exact (Polynomial.SplittingField.splits (minpoly ℚ α)).C_mul _

private lemma prod_roots_mulHeight₁_eq {K L : Type*} [Field K] [CharZero K]
    [Field L] [NumberField L] {α : K} (hx : IsIntegral ℚ α)
    (hsplit : ((primitiveMinPoly α).map (Int.castRingHom L)).Splits) :
    (((primitiveMinPoly α).map (Int.castRingHom L)).roots.map fun r => Height.mulHeight₁ r).prod =
      (NumberField.absMulHeight₁ α ^ (minpoly ℚ α).natDegree) ^ Module.finrank ℚ L := by
  let PL := (primitiveMinPoly α).map (Int.castRingHom L)
  have heach : ∀ r ∈ PL.roots,
      Height.mulHeight₁ r = NumberField.absMulHeight₁ α ^ Module.finrank ℚ L := fun r hr => by
    rw [← absMulHeight₁_root_primitiveMinPoly hx hr, absMulHeight₁_eq_mulHeight₁_rpow,
      Real.rpow_inv_natCast_pow (Height.mulHeight₁_nonneg r) Module.finrank_pos.ne']
  have hcard : Multiset.card PL.roots = (minpoly ℚ α).natDegree := by
    rw [← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_map_eq_of_injective
      (f := Int.castRingHom L) Int.cast_injective (primitiveMinPoly α),
      natDegree_primitiveMinPoly hx]
  change (PL.roots.map fun r => Height.mulHeight₁ r).prod = _
  rw [Multiset.map_congr rfl heach, Multiset.map_const', Multiset.prod_replicate, hcard,
    ← pow_mul, mul_comm, pow_mul]

private lemma prod_finitePlace_roots_eq_one {L : Type*} [Field L] [NumberField L]
    {P : ℤ[X]} (hP : P.IsPrimitive) (hsplit : (P.map (Int.castRingHom L)).Splits) :
    (∏ᶠ w : NumberField.FinitePlace L, w (P.leadingCoeff : L)) *
      (∏ᶠ w : NumberField.FinitePlace L,
        ((P.map (Int.castRingHom L)).roots.map fun r => max (w r) 1).prod) = 1 := by
  have hlc0 : (P.leadingCoeff : L) ≠ 0 :=
    Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP.ne_zero)
  have hsup2 : (fun w : NumberField.FinitePlace L =>
      ((P.map (Int.castRingHom L)).roots.map fun r => max (w r) 1).prod).HasFiniteMulSupport :=
    (NumberField.FinitePlace.hasFiniteMulSupport hlc0).subset fun w hw => by
      simp only [Function.mem_mulSupport, ne_eq] at hw ⊢
      exact fun hlc1 => hw <| by
        have hg := gaussNorm_splitting_eq_one hP hsplit w
        rwa [hlc1, one_mul] at hg
  rw [← finprod_mul_distrib (NumberField.FinitePlace.hasFiniteMulSupport hlc0) hsup2]
  exact finprod_eq_one_of_forall_eq_one fun w => gaussNorm_splitting_eq_one hP hsplit w

private lemma prod_roots_mulHeight₁_eq_mahler_pow {L : Type*} [Field L] [NumberField L]
    {P : ℤ[X]} (hP : P.IsPrimitive) (hsplit : (P.map (Int.castRingHom L)).Splits) :
    ((P.map (Int.castRingHom L)).roots.map fun r => Height.mulHeight₁ r).prod =
      ((P.map (Int.castRingHom ℂ)).mahlerMeasure) ^ Module.finrank ℚ L := by
  let PL := P.map (Int.castRingHom L)
  have hlc0 : (P.leadingCoeff : L) ≠ 0 :=
    Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP.ne_zero)
  have hinf_fin : (PL.roots.map fun r => Height.mulHeight₁ r).prod =
      (∏ v : NumberField.InfinitePlace L, (PL.roots.map fun r => max (v r) 1).prod ^ v.mult) *
        (∏ᶠ w : NumberField.FinitePlace L, (PL.roots.map fun r => max (w r) 1).prod) := by
    simp_rw [NumberField.mulHeight₁_eq, Multiset.prod_map_mul, Multiset.prod_map_prod,
      prod_finprod_max_finitePlace]
    exact congrArg (· * _) (Finset.prod_congr rfl fun v _ => Multiset.prod_map_pow)
  rw [hinf_fin, ← one_mul (_ * _)]
  conv_lhs =>
    lhs
    rw [← NumberField.prod_abs_eq_one hlc0]
  rw [mul_mul_mul_comm, prod_infinitePlace_roots_mahler hsplit,
    prod_finitePlace_roots_eq_one hP hsplit, mul_one]

end GaussAndMahlerBridge

/-- Relates the Mahler measure of `primitiveMinPoly α` to the absolute multiplicative Weil height
of `α`: `M(primitiveMinPoly α) = NumberField.absMulHeight₁ α ^ deg(minpoly ℚ α)`.
Infrastructure bridge toward [BombieriGubler2006] / #17928. -/
theorem mahlerMeasure_primitiveMinPoly_eq_absMulHeight₁_pow {K : Type*} [Field K] [CharZero K]
    {α : K} (hx : IsIntegral ℚ α) :
    ((primitiveMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure =
      NumberField.absMulHeight₁ α ^ (minpoly ℚ α).natDegree := by
  let L := (minpoly ℚ α).SplittingField
  have : FiniteDimensional ℚ L := Polynomial.IsSplittingField.finiteDimensional L (minpoly ℚ α)
  have : NumberField L := {}
  have hsplit := splittingField_primitiveMinPoly_splits hx
  exact (pow_left_inj₀ (Polynomial.mahlerMeasure_nonneg _)
    (pow_nonneg (absMulHeight₁_nonneg α) _) Module.finrank_pos.ne').mp <|
    (prod_roots_mulHeight₁_eq_mahler_pow (primitiveMinPoly_isPrimitive α) hsplit).symm.trans
      (prod_roots_mulHeight₁_eq hx hsplit)

private lemma pow_eq_one_of_absMulHeight₁_eq_one_ne_zero {K : Type*} [Field K] [CharZero K]
    {x : K} (hx : IsIntegral ℚ x) (hx0 : x ≠ 0) (h1 : NumberField.absMulHeight₁ x = 1) :
    ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  let PC := (primitiveMinPoly x).map (Int.castRingHom ℂ)
  have hdeg_pos : 0 < PC.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective,
      natDegree_primitiveMinPoly hx]
    exact minpoly.natDegree_pos hx
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root PC fun hd0 =>
    hdeg_pos.ne' (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0))
  have hz0 : z ≠ 0 := fun hzr => primitiveMinPoly_coeff_zero_ne_zero hx hx0 <| by
    simpa [PC, Polynomial.eval_map, Polynomial.eval₂_at_zero, hzr] using hz
  have hmahler : PC.mahlerMeasure = 1 := by
    rw [mahlerMeasure_primitiveMinPoly_eq_absMulHeight₁_pow hx, h1, one_pow]
  obtain ⟨n, hn_pos, hzn⟩ := Polynomial.pow_eq_one_of_mahlerMeasure_eq_one hmahler hz0
    (Polynomial.mem_aroots.mpr ⟨primitiveMinPoly_ne_zero x, by
      rwa [Polynomial.aeval_def, show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl,
        ← Polynomial.eval_map]⟩)
  refine ⟨n, hn_pos, ?_⟩
  have hmin := aeval_minpoly_eq_zero_of_map_eval hx hz
  obtain ⟨g, hg⟩ : minpoly ℚ x ∣ (Polynomial.X ^ n - 1 : ℚ[X]) := by
    rw [minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) hmin (minpoly.monic hx)]
    exact minpoly.dvd ℚ z (by simp [hzn])
  simpa [sub_eq_zero] using show Polynomial.aeval x (Polynomial.X ^ n - 1 : ℚ[X]) = 0 from by
    simp [hg, minpoly.aeval ℚ x]

/-- Root-of-unity characterization of height-1 algebraic elements: an algebraic element of any
characteristic-zero field has `NumberField.absMulHeight₁ x = 1` if and only if `x = 0` or `x` is a
root of unity. -/
theorem absMulHeight₁_eq_one_iff {K : Type*} [Field K] [CharZero K] {x : K} (hx : IsIntegral ℚ x) :
    NumberField.absMulHeight₁ x = 1 ↔ x = 0 ∨ ∃ n : ℕ, 0 < n ∧ x ^ n = 1 :=
  ⟨fun h1 => (eq_or_ne x 0).elim Or.inl fun hx0 =>
    Or.inr (pow_eq_one_of_absMulHeight₁_eq_one_ne_zero hx hx0 h1),
  by
    rintro (rfl | ⟨n, hn_pos, hxn⟩)
    · exact absMulHeight₁_zero
    · have hpow : NumberField.absMulHeight₁ x ^ n = 1 := by
        rw [← absMulHeight₁_pow, hxn, absMulHeight₁_one]
      exact (pow_eq_one_iff_of_nonneg (absMulHeight₁_nonneg x) hn_pos.ne').mp hpow⟩

/-- Logarithmic root-of-unity characterization: `absLogHeight₁ x = 0` iff `x = 0` or `x` is a root
of unity (for algebraic elements). -/
theorem absLogHeight₁_eq_zero_iff {K : Type*} [Field K] [CharZero K]
    {x : K} (hx : IsIntegral ℚ x) :
    NumberField.absLogHeight₁ x = 0 ↔ x = 0 ∨ ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  rw [NumberField.absLogHeight₁, Real.log_eq_zero,
    ← absMulHeight₁_eq_one_iff hx]
  exact ⟨fun h => h.resolve_left (absMulHeight₁_ne_zero x) |>.resolve_right
    (fun hneg => (by linarith [one_le_absMulHeight₁ x] : False)), fun h => Or.inr (Or.inl h)⟩

/-- Multiplying by a root of unity does not change the absolute multiplicative Weil height:
`absMulHeight₁ (ζ * α) = absMulHeight₁ α` whenever `ζ ^ n = 1` for some `n > 0`. -/
theorem absMulHeight₁_rootOfUnity_mul {K : Type*} [Field K] [CharZero K]
    {ζ α : K} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1) :
    NumberField.absMulHeight₁ (ζ * α) = NumberField.absMulHeight₁ α := by
  have hζ_int : IsIntegral ℚ ζ :=
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', by simp [hζ]⟩
  have hζ0 : ζ ≠ 0 := fun h0 => by simp [h0, hn.ne'] at hζ
  have hζi_int : IsIntegral ℚ ζ⁻¹ := (inv_eq_of_mul_eq_one_right (by
    rw [← pow_succ', Nat.sub_add_cancel hn, hζ]) : ζ⁻¹ = ζ ^ (n - 1)) ▸ hζ_int.pow _
  have hζ_h : NumberField.absMulHeight₁ ζ = 1 :=
    (absMulHeight₁_eq_one_iff hζ_int).mpr (Or.inr ⟨n, hn, hζ⟩)
  by_cases hα : IsIntegral ℚ α
  · have h2 := absMulHeight₁_mul_le hζi_int (hζ_int.mul hα)
    rw [← mul_assoc, inv_mul_cancel₀ hζ0, one_mul, absMulHeight₁_inv, hζ_h, one_mul] at h2
    exact le_antisymm ((absMulHeight₁_mul_le hζ_int hα).trans_eq (by rw [hζ_h, one_mul])) h2
  · have hnot : ¬ IsIntegral ℚ (ζ * α) := fun hmul => hα (by
      simpa [← mul_assoc, inv_mul_cancel₀ hζ0] using hζi_int.mul hmul)
    simp [NumberField.absMulHeight₁, hα, hnot]

/-- Bounded-degree algebraic Northcott finiteness in characteristic zero: only finitely many
algebraic elements of `K` have `ℚ`-degree at most `D` and `absMulHeight₁ x ≤ B`. -/
theorem finite_absMulHeight₁_le_of_natDegree_le {K : Type*} [Field K] [CharZero K]
    (D : ℕ) (B : ℝ) :
    {x : K | IsIntegral ℚ x ∧ (minpoly ℚ x).natDegree ≤ D ∧
      NumberField.absMulHeight₁ x ≤ B}.Finite := by
  classical
  let B' : NNReal := ⟨max B 1, zero_le_one.trans (le_max_right _ _)⟩
  let S : Set ℤ[X] := {p : ℤ[X] | p.natDegree ≤ D ∧
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (B' : ℝ) ^ D}
  have hS : S.Finite := (Polynomial.finite_mahlerMeasure_le D (B' ^ D)).subset fun p hp => by
    simpa [S, NNReal.coe_pow] using hp
  have hU : (⋃ p ∈ S \ {0}, {x : K | Polynomial.aeval x p = 0}).Finite :=
    (hS.subset Set.sdiff_subset).biUnion fun p hp =>
      (p.map (Int.castRingHom K)).roots.toFinset.finite_toSet.subset fun x hx => by
        simp only [Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots ((Polynomial.map_ne_zero_iff (f := Int.castRingHom K)
            Int.cast_injective).mpr hp.2)]
        simpa [Polynomial.IsRoot.def, Polynomial.aeval_def, Polynomial.eval_map] using hx
  refine hU.subset fun x ⟨hx_int, hdeg, hB⟩ =>
    Set.mem_iUnion₂.mpr ⟨primitiveMinPoly x, ⟨⟨?_, ?_⟩, primitiveMinPoly_ne_zero x⟩,
      aeval_primitiveMinPoly hx_int⟩
  · rwa [natDegree_primitiveMinPoly hx_int]
  · rw [mahlerMeasure_primitiveMinPoly_eq_absMulHeight₁_pow hx_int]
    exact (pow_le_pow_left₀ (absMulHeight₁_nonneg x) (hB.trans (le_max_left _ _)) _).trans
      (pow_le_pow_right₀ (le_max_right B 1) hdeg)

/-- Logarithmic bounded-degree algebraic Northcott finiteness in characteristic zero. -/
theorem finite_absLogHeight₁_le_of_natDegree_le {K : Type*} [Field K] [CharZero K]
    (D : ℕ) (B : ℝ) :
    {x : K | IsIntegral ℚ x ∧ (minpoly ℚ x).natDegree ≤ D ∧
      NumberField.absLogHeight₁ x ≤ B}.Finite :=
  (finite_absMulHeight₁_le_of_natDegree_le D (Real.exp B)).subset fun _ ⟨hx, hd, hB⟩ =>
    ⟨hx, hd, Real.le_exp_of_log_le hB⟩

end MahlerWeilIdentity

/-! ### 4. Mahler Norm Bounds, Gelfond's Product Inequality, & Liouville's Inequality -/

section MahlerNormsGelfondLiouville

open scoped _root_.Polynomial

/-- Coefficient `ℓ¹` upper bound in terms of Mahler measure for complex polynomials:
`p.sum (fun _ a => ‖a‖) ≤ 2 ^ p.natDegree * p.mahlerMeasure`. -/
theorem sum_norm_coeff_le_two_pow_mul_mahlerMeasure (p : ℂ[X]) :
    (p.sum fun _ a => ‖a‖) ≤ 2 ^ p.natDegree * p.mahlerMeasure := by
  rw [Cslib.ForMathlib.Polynomial.sum_eq_sum_range_of_natDegree_le norm_zero le_rfl]
  refine (Finset.sum_le_sum fun i _ => p.norm_coeff_le_choose_mul_mahlerMeasure i).trans_eq ?_
  rw [← Finset.sum_mul]
  norm_cast
  rw [Nat.sum_range_choose]

/-- Reciprocal invariance of the Mahler measure: `(p.reverse).mahlerMeasure = p.mahlerMeasure`. -/
theorem mahlerMeasure_reverse (p : ℂ[X]) : p.reverse.mahlerMeasure = p.mahlerMeasure := by
  by_cases hp : p = 0
  · simp [hp]
  have hnorm_rev (θ : ℝ) : ‖p.reverse.eval (circleMap 0 1 (-θ))‖ = ‖p.eval (circleMap 0 1 θ)‖ := by
    let _ : Invertible (circleMap 0 1 θ) :=
      invertibleOfNonzero (by simp [circleMap, Complex.exp_ne_zero])
    simpa [Polynomial.eval₂_id, show ‖circleMap 0 1 θ‖ = 1 by simp [norm_circleMap_zero],
      show (circleMap 0 1 θ)⁻¹ = circleMap 0 1 (-θ) by simp [circleMap, Complex.exp_neg]] using
      congrArg norm (Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) (circleMap 0 1 θ) p)
  have hper : Function.Periodic (fun θ => Real.log ‖p.eval (circleMap 0 1 θ)‖) (2 * Real.pi) :=
    fun θ => by simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
  have hcomp := (intervalIntegral.integral_comp_neg
    (fun θ => Real.log ‖p.reverse.eval (circleMap 0 1 θ)‖) (a := -(2 * Real.pi)) (b := 0)).symm
  rw [neg_neg, neg_zero] at hcomp
  rw [Polynomial.mahlerMeasure_def_of_ne_zero (mt Polynomial.reverse_eq_zero.mp hp),
    Polynomial.mahlerMeasure_def_of_ne_zero hp, hcomp,
    intervalIntegral.integral_congr fun θ _ => by rw [hnorm_rev θ]]
  simpa using hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0

/-- Univariate two-factor coefficient `ℓ¹` product inequality (Gelfond's lemma for two factors):
`(p.sum fun _ a => ‖a‖) * (q.sum fun _ a => ‖a‖) ≤
  2 ^ (p.natDegree + q.natDegree) * (p * q).sum fun _ a => ‖a‖`. -/
theorem gelfond_sum_norm_coeff_mul (p q : ℂ[X]) :
    (p.sum fun _ a => ‖a‖) * (q.sum fun _ a => ‖a‖) ≤
      2 ^ (p.natDegree + q.natDegree) * (p * q).sum fun _ a => ‖a‖ := by
  have hnn : ∀ r : ℂ[X], 0 ≤ r.sum fun _ a => ‖a‖ :=
    fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (mul_le_mul (sum_norm_coeff_le_two_pow_mul_mahlerMeasure p)
    (sum_norm_coeff_le_two_pow_mul_mahlerMeasure q) (hnn q)
    (mul_nonneg (by positivity) (Polynomial.mahlerMeasure_nonneg p))).trans ?_
  rw [show (2 ^ p.natDegree * p.mahlerMeasure) * (2 ^ q.natDegree * q.mahlerMeasure) =
      2 ^ (p.natDegree + q.natDegree) * (p * q).mahlerMeasure by
    rw [Polynomial.mahlerMeasure_mul, pow_add]
    ring]
  gcongr
  exact Polynomial.mahlerMeasure_le_sum_norm_coeff _

/-- Univariate two-factor Gelfond inequality over `ℤ[X]` in terms of `Polynomial.coeffNorm1`:
`p.coeffNorm1 * q.coeffNorm1 ≤ 2 ^ (p.natDegree + q.natDegree) * (p * q).coeffNorm1`. -/
theorem gelfond_coeffNorm1_mul (p q : ℤ[X]) :
    p.coeffNorm1 * q.coeffNorm1 ≤ 2 ^ (p.natDegree + q.natDegree) * (p * q).coeffNorm1 := by
  have hcast (r : ℤ[X]) :
      ((r.map (Int.castRingHom ℂ)).sum fun _ a => ‖a‖) = (r.coeffNorm1 : ℝ) := by
    rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ Int.cast_injective,
      Polynomial.coeffNorm1, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Polynomial.coeff_map]
  have hreal : (p.coeffNorm1 : ℝ) * (q.coeffNorm1 : ℝ) ≤
      2 ^ (p.natDegree + q.natDegree) * ((p * q).coeffNorm1 : ℝ) := by
    rw [← hcast p, ← hcast q, ← hcast (p * q), Polynomial.map_mul,
      ← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective p,
      ← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective q]
    exact gelfond_sum_norm_coeff_mul _ _
  exact_mod_cast hreal

private lemma eval_primitiveMinPoly_rat_ne_zero {α : ℂ} (hx : IsIntegral ℚ α)
    {q : ℚ} (hq : (q : ℂ) ≠ α) :
    Polynomial.eval q ((primitiveMinPoly α).map (Int.castRingHom ℚ)) ≠ 0 := fun hev => by
  have hmin := aeval_minpoly_eq_zero_of_map_eval hx hev
  have hdvd : Polynomial.X - Polynomial.C q ∣ minpoly ℚ α := Polynomial.dvd_iff_isRoot.mpr hmin
  have heq : minpoly ℚ α = Polynomial.X - Polynomial.C q :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hx) (Polynomial.monic_X_sub_C q) <|
      associated_of_dvd_dvd ((Polynomial.irreducible_X_sub_C q).dvd_symm (minpoly.irreducible hx)
        hdvd) hdvd
  have hsub : α - (q : ℂ) = 0 := by
    simpa using (congrArg (Polynomial.aeval α) heq).symm.trans (minpoly.aeval ℚ α)
  exact hq (sub_eq_zero.mp hsub).symm

private lemma norm_sub_root_le_of_dist_le_one {α : ℂ} {q : ℚ}
    (hclose : ‖(q : ℂ) - α‖ ≤ 1) (β : ℂ) : ‖(q : ℂ) - β‖ ≤ (2 + ‖α‖) * max 1 ‖β‖ := by
  have hqβ : ‖(q : ℂ) - β‖ ≤ (1 + ‖α‖) + ‖β‖ := by
    rw [show (q : ℂ) - β = ((q : ℂ) - α) - (β - α) by ring]
    exact (norm_sub_le _ _).trans (by linarith [norm_sub_le β α])
  rcases le_total ‖β‖ 1 with hβ1 | h1β
  · rw [max_eq_left hβ1, mul_one]
    linarith
  · rw [max_eq_right h1β]
    nlinarith [norm_nonneg α]

private lemma norm_eval_primitiveMinPoly_le {α : ℂ} (hx : IsIntegral ℚ α)
    {q : ℚ} (hclose : ‖(q : ℂ) - α‖ ≤ 1) :
    ‖((primitiveMinPoly α).map (Int.castRingHom ℂ)).eval (q : ℂ)‖ ≤
      ‖(q : ℂ) - α‖ * (2 + ‖α‖) ^ ((minpoly ℚ α).natDegree - 1) *
        NumberField.absMulHeight₁ α ^ (minpoly ℚ α).natDegree := by
  let PC := (primitiveMinPoly α).map (Int.castRingHom ℂ)
  have hsplit : PC.Splits := IsAlgClosed.splits PC
  have hmem : α ∈ PC.roots := (Polynomial.mem_roots
    ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr (primitiveMinPoly_ne_zero α))).mpr <| by
    simpa [PC, Polynomial.aeval_def, Polynomial.eval_map] using aeval_primitiveMinPoly hx
  let R' := PC.roots.erase α
  have hR'_prod : (R'.map fun β => ‖(q : ℂ) - β‖).prod ≤
      (2 + ‖α‖) ^ ((minpoly ℚ α).natDegree - 1) * (R'.map fun β => max 1 ‖β‖).prod :=
    (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
      fun β _ => norm_sub_root_le_of_dist_le_one hclose β).trans_eq <| by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
          Multiset.card_erase_of_mem hmem, ← hsplit.natDegree_eq_card_roots,
          Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective,
          natDegree_primitiveMinPoly hx, Nat.pred_eq_sub_one]
  have hmahler_R' : ‖PC.leadingCoeff‖ * (R'.map fun β => max 1 ‖β‖).prod ≤
      NumberField.absMulHeight₁ α ^ (minpoly ℚ α).natDegree := by
    refine (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (Multiset.prod_map_nonneg fun _ _ => by positivity) (le_max_left 1 ‖α‖))
      (norm_nonneg _)).trans_eq ?_
    rw [← Multiset.prod_cons, ← Multiset.map_cons (fun β => max 1 ‖β‖) α R',
      Multiset.cons_erase hmem, ← Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots PC,
      mahlerMeasure_primitiveMinPoly_eq_absMulHeight₁_pow hx]
  calc ‖PC.eval (q : ℂ)‖
      = ‖(q : ℂ) - α‖ * ((R'.map fun β => ‖(q : ℂ) - β‖).prod * ‖PC.leadingCoeff‖) := by
        conv_lhs => rw [hsplit.eq_prod_roots, ← Multiset.cons_erase hmem]
        simp [R', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
          Multiset.norm_prod, mul_left_comm, mul_comm]
    _ ≤ ‖(q : ℂ) - α‖ * (2 + ‖α‖) ^ ((minpoly ℚ α).natDegree - 1) *
        (‖PC.leadingCoeff‖ * (R'.map fun β => max 1 ‖β‖).prod) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR'_prod (norm_nonneg _))
          (norm_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by gcongr

/-- Explicit Liouville rational approximation lower bound for algebraic complex numbers `α`:
for all `q : ℚ` with `(q : ℂ) ≠ α`, `‖q - α‖ ≥ c(α) * q.den ^ (-d)`, where
`d = (minpoly ℚ α).natDegree` and `c(α) = ((2 + ‖α‖) ^ (d - 1) * absMulHeight₁ α ^ d)⁻¹`
depends on `α`. -/
theorem liouville_inequality {α : ℂ} (hx : IsIntegral ℚ α) (q : ℚ) (hq : (q : ℂ) ≠ α) :
    (1 : ℝ) / ((2 + ‖α‖) ^ ((minpoly ℚ α).natDegree - 1) *
      NumberField.absMulHeight₁ α ^ (minpoly ℚ α).natDegree *
      (q.den : ℝ) ^ (minpoly ℚ α).natDegree) ≤ ‖(q : ℂ) - α‖ := by
  let d := (minpoly ℚ α).natDegree
  have hC1 : 1 ≤ (2 + ‖α‖) ^ (d - 1) * NumberField.absMulHeight₁ α ^ d * (q.den : ℝ) ^ d := by
    have hAB := (one_le_pow₀ (a := 2 + ‖α‖) (n := d - 1) (by linarith [norm_nonneg α])).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := d) (one_le_absMulHeight₁ α)))
    exact hAB.trans (le_mul_of_one_le_right (zero_le_one.trans hAB)
      (one_le_pow₀ (n := d) (by exact_mod_cast q.den_pos)))
  rw [div_le_iff₀ (zero_lt_one.trans_le hC1)]
  rcases le_or_gt 1 ‖(q : ℂ) - α‖ with hfar | hclose
  · exact (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul hfar hC1 zero_le_one (norm_nonneg _))
  · have heval_cast (R : Type) [DivisionRing R] [CharZero R] (f : ℤ →+* R) (x : R)
        (hxq : x = (q : R)) :
        Polynomial.eval x ((primitiveMinPoly α).map f) =
          ((Polynomial.eval q ((primitiveMinPoly α).map (Int.castRingHom ℚ)) : ℚ) : R) := by
      rw [hxq, Polynomial.eval_map, Polynomial.eval_map]
      change _ = Rat.castHom R _
      rw [Polynomial.hom_eval₂,
        show (Rat.castHom R).comp (Int.castRingHom ℚ) = f from RingHom.ext_int _ _]
      rfl
    have hrat := heval_cast ℝ (algebraMap ℤ ℝ) ((q.num : ℝ) / ((q.den : ℤ) : ℝ))
      (by simp [Rat.cast_def])
    have hlow := one_le_pow_mul_abs_eval_div (K := ℝ) (f := primitiveMinPoly α)
      (Int.natCast_pos.mpr q.den_pos)
      (hrat ▸ Rat.cast_ne_zero.mpr (eval_primitiveMinPoly_rat_ne_zero hx hq))
    rw [hrat, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_ratCast,
      ← heval_cast ℂ (Int.castRingHom ℂ) (q : ℂ) rfl, Int.cast_natCast,
      natDegree_primitiveMinPoly hx] at hlow
    exact hlow.trans ((mul_le_mul_of_nonneg_left (norm_eval_primitiveMinPoly_le hx hclose.le)
      (by positivity)).trans_eq (by ring))

/-- Explicit real Liouville rational approximation lower bound: specialization of
`liouville_inequality` to real algebraic numbers `α : ℝ` with the `α`-dependent factor
`((2 + |α|) ^ (d - 1) * absMulHeight₁ α ^ d)⁻¹ * q.den ^ (-d)`. -/
theorem liouville_real_inequality {α : ℝ} (hx : IsIntegral ℚ α) (q : ℚ) (hq : (q : ℝ) ≠ α) :
    (1 : ℝ) / ((2 + |α|) ^ ((minpoly ℚ α).natDegree - 1) *
      NumberField.absMulHeight₁ α ^ (minpoly ℚ α).natDegree *
      (q.den : ℝ) ^ (minpoly ℚ α).natDegree) ≤ |(q : ℝ) - α| := by
  have hxc : IsIntegral ℚ (α : ℂ) := hx.map Complex.ofRealHom.toRatAlgHom
  have hmp : minpoly ℚ (α : ℂ) = minpoly ℚ α :=
    minpoly.algHom_eq Complex.ofRealHom.toRatAlgHom Complex.ofReal_injective α
  have habs : NumberField.absMulHeight₁ (α : ℂ) = NumberField.absMulHeight₁ α :=
    absMulHeight₁_map Complex.ofRealHom α
  have h := liouville_inequality hxc q fun hc => hq (by simpa using congrArg Complex.re hc)
  simpa only [hmp, habs, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_ratCast,
    ← Complex.ofReal_sub] using h

end MahlerNormsGelfondLiouville

/-! ### 5. Tate Telescoping & Néron–Tate Canonical Height -/

section TateCanonicalHeight

open Filter

/-- The canonical height constructed via Tate's telescoping limit from a height function
`h : A → ℝ` on an additive commutative group: `ĥ(P) = lim_{n → ∞} h(2^n • P) / 4^n`. -/
noncomputable def tateHeight {A : Type*} [AddCommGroup A] (h : A → ℝ) (P : A) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => h ((2 ^ n) • P) / 4 ^ n

/-- The canonical Néron–Tate bilinear pairing attached to `tateHeight`:
`⟨P, Q⟩ = (ĥ(P + Q) - ĥ(P) - ĥ(Q)) / 2`. -/
noncomputable def tatePairing {A : Type*} [AddCommGroup A] (h : A → ℝ) (P Q : A) : ℝ :=
  (tateHeight h (P + Q) - tateHeight h P - tateHeight h Q) / 2

/-- Specification equation unfolding `tateHeight`. -/
theorem tateHeight_def {A : Type*} [AddCommGroup A] (h : A → ℝ) (P : A) :
    tateHeight h P = Filter.limUnder Filter.atTop fun n : ℕ => h ((2 ^ n) • P) / 4 ^ n := by
  unfold tateHeight
  rfl

/-- Specification equation unfolding `tatePairing`. -/
theorem tatePairing_def {A : Type*} [AddCommGroup A] (h : A → ℝ) (P Q : A) :
    tatePairing h P Q = (tateHeight h (P + Q) - tateHeight h P - tateHeight h Q) / 2 := by
  unfold tatePairing
  rfl

section GeneralTate

variable {A : Type*} [AddCommGroup A] {h : A → ℝ} {C : ℝ}
  (hC : ∀ P Q : A, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C)

include hC

private lemma tateHeight_doubling_diff (P : A) :
    |h (2 • P) - 4 * h P| ≤ C + |h 0| := by
  have h1 := hC P P
  rw [← two_nsmul P, sub_self] at h1
  rw [show h (2 • P) - 4 * h P = (h (2 • P) + h 0 - 2 * (h P + h P)) - h 0 by ring]
  exact (abs_sub _ _).trans (add_le_add h1 le_rfl)

private lemma tateHeight_step_diff (P : A) (n : ℕ) :
    |h ((2 ^ (n + 1)) • P) / 4 ^ (n + 1) - h ((2 ^ n) • P) / 4 ^ n| ≤
      (C + |h 0|) / 4 * (1 / 4 : ℝ) ^ n := by
  have h4pos : (0 : ℝ) < 4 ^ (n + 1) := by positivity
  rw [show h ((2 ^ (n + 1)) • P) / 4 ^ (n + 1) - h ((2 ^ n) • P) / 4 ^ n =
      (h (2 • ((2 ^ n) • P)) - 4 * h ((2 ^ n) • P)) / 4 ^ (n + 1) by
        rw [pow_succ', pow_succ', mul_smul]
        field_simp,
    abs_div, abs_of_pos h4pos]
  refine (div_le_div_of_nonneg_right (tateHeight_doubling_diff hC ((2 ^ n) • P))
    h4pos.le).trans_eq ?_
  rw [pow_succ', one_div, inv_pow]
  ring

/-- Under an approximate parallelogram law, the Tate rescaled sequence `n ↦ h(2^n • P) / 4^n`
is Cauchy and converges to `tateHeight h P`. -/
theorem tateHeight_tendsto (P : A) :
    Tendsto (fun n : ℕ => h ((2 ^ n) • P) / 4 ^ n) atTop (nhds (tateHeight h P)) :=
  CauchySeq.tendsto_limUnder <| cauchySeq_of_le_geometric (1 / 4) ((C + |h 0|) / 4) (by norm_num)
    fun n => by rw [Real.dist_eq, abs_sub_comm]; exact tateHeight_step_diff hC P n

/-- Bounded difference between `tateHeight h` and `h`:
`|tateHeight h P - h P| ≤ (C + |h 0|) / 3`. -/
theorem abs_tateHeight_sub_le (P : A) : |tateHeight h P - h P| ≤ (C + |h 0|) / 3 := by
  have hdist := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) ((C + |h 0|) / 4) (by norm_num)
    (fun n => by rw [Real.dist_eq, abs_sub_comm]; exact tateHeight_step_diff hC P n)
    (tateHeight_tendsto hC P)
  simp only [pow_zero, one_smul, div_one, Real.dist_eq] at hdist
  rw [abs_sub_comm] at hdist
  exact hdist.trans_eq (by ring)

/-- Quadratic doubling for `tateHeight`: `tateHeight h (2 • P) = 4 * tateHeight h P`. -/
theorem tateHeight_two_nsmul (P : A) : tateHeight h (2 • P) = 4 * tateHeight h P := by
  have h4 := ((tendsto_add_atTop_iff_nat (f := fun n => h ((2 ^ n) • P) / 4 ^ n) 1).mpr
    (tateHeight_tendsto hC P)).const_mul 4
  have heq : (fun n : ℕ => 4 * (h ((2 ^ (n + 1)) • P) / 4 ^ (n + 1))) =
      fun n : ℕ => h ((2 ^ n) • (2 • P)) / 4 ^ n := funext fun n => by
    rw [pow_succ, mul_smul, pow_succ']
    field_simp
  exact tendsto_nhds_unique (tateHeight_tendsto hC (2 • P)) (heq ▸ h4)

omit hC in
/-- Uniqueness of `tateHeight h`: any function `g : A → ℝ` satisfying `g (2 • P) = 4 * g P` and
bounded difference from `h` equals `tateHeight h`. -/
theorem tateHeight_unique {g : A → ℝ} (hg2 : ∀ P, g (2 • P) = 4 * g P)
    (hbd : ∃ B, ∀ P, |g P - h P| ≤ B) (P : A) : g P = tateHeight h P := by
  obtain ⟨B, hB⟩ := hbd
  have hgn (n : ℕ) : g ((2 ^ n) • P) = 4 ^ n * g P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, hg2, ih, pow_succ']
      ring
  have hbound (n : ℕ) : dist (g P) (h ((2 ^ n) • P) / 4 ^ n) ≤ B * (1 / 4 : ℝ) ^ n := by
    have h4pos : (0 : ℝ) < 4 ^ n := by positivity
    rw [Real.dist_eq, show g P - h ((2 ^ n) • P) / 4 ^ n =
        (g ((2 ^ n) • P) - h ((2 ^ n) • P)) / 4 ^ n by
          rw [hgn n]
          field_simp,
      abs_div, abs_of_pos h4pos, div_eq_mul_inv, ← inv_pow, one_div]
    exact mul_le_mul_of_nonneg_right (hB _) (by positivity)
  have hlim : Tendsto (fun n : ℕ => h ((2 ^ n) • P) / 4 ^ n) atTop (nhds (g P)) :=
    tendsto_const_nhds.congr_dist <| squeeze_zero (fun _ => dist_nonneg) hbound <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul B
  exact hlim.limUnder_eq.symm

/-- Exact parallelogram law for `tateHeight h`. -/
theorem tateHeight_parallelogram (P Q : A) :
    tateHeight h (P + Q) + tateHeight h (P - Q) = 2 * (tateHeight h P + tateHeight h Q) := by
  have hlim := (((tateHeight_tendsto hC (P + Q)).add (tateHeight_tendsto hC (P - Q))).sub
    (((tateHeight_tendsto hC P).add (tateHeight_tendsto hC Q)).const_mul 2)).abs
  have hrhs : Tendsto (fun n : ℕ => C * (1 / 4 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul C
  have hle (n : ℕ) : |h ((2 ^ n) • (P + Q)) / 4 ^ n + h ((2 ^ n) • (P - Q)) / 4 ^ n -
      2 * (h ((2 ^ n) • P) / 4 ^ n + h ((2 ^ n) • Q) / 4 ^ n)| ≤ C * (1 / 4 : ℝ) ^ n := by
    have h1 := hC ((2 ^ n) • P) ((2 ^ n) • Q)
    have hpos : (0 : ℝ) < 4 ^ n := by positivity
    rw [← smul_add, ← smul_sub] at h1
    rw [show h ((2 ^ n) • (P + Q)) / 4 ^ n + h ((2 ^ n) • (P - Q)) / 4 ^ n -
        2 * (h ((2 ^ n) • P) / 4 ^ n + h ((2 ^ n) • Q) / 4 ^ n) =
        (h ((2 ^ n) • (P + Q)) + h ((2 ^ n) • (P - Q)) -
          2 * (h ((2 ^ n) • P) + h ((2 ^ n) • Q))) / 4 ^ n by ring,
      abs_div, abs_of_pos hpos, one_div, inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h1 hpos.le
  linarith [abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' hlim hrhs hle) (abs_nonneg _))]

omit hC in
/-- `tateHeight h 0 = 0` unconditionally for any `h : A → ℝ`. -/
theorem tateHeight_zero : tateHeight h 0 = 0 := by
  unfold tateHeight
  have hfun : (fun n : ℕ => h ((2 ^ n) • (0 : A)) / 4 ^ n) =
      fun n : ℕ => h 0 * (1 / 4 : ℝ) ^ n := funext fun n => by
    simp [div_eq_mul_inv, inv_pow]
  have hlim : Tendsto (fun n : ℕ => h 0 * (1 / 4 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (h 0)
  exact (hfun ▸ hlim).limUnder_eq

/-- Sign invariance of `tateHeight`: `tateHeight h (-P) = tateHeight h P`. -/
theorem tateHeight_neg (P : A) : tateHeight h (-P) = tateHeight h P := by
  have hp := tateHeight_parallelogram hC 0 P
  rw [zero_add, zero_sub, tateHeight_zero, zero_add] at hp
  linarith

/-- Quadratic homogeneity under natural-number scaling:
`tateHeight h (n • P) = n^2 * tateHeight h P`. -/
theorem tateHeight_nsmul (n : ℕ) (P : A) :
    tateHeight h (n • P) = (n : ℝ) ^ 2 * tateHeight h P := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tateHeight_zero]
  | one => simp
  | more n ih0 ih1 =>
    have hp := tateHeight_parallelogram hC ((n + 1) • P) P
    have hadd : (n + 1) • P + P = (n + 2) • P := (succ_nsmul P (n + 1)).symm
    have hsub : (n + 1) • P - P = n • P := by rw [succ_nsmul, add_sub_cancel_right]
    rw [hadd, hsub, ih0, ih1] at hp
    push_cast at hp ⊢
    linear_combination hp

/-- Quadratic homogeneity under integer scaling: `tateHeight h (m • P) = m^2 * tateHeight h P`. -/
theorem tateHeight_zsmul (m : ℤ) (P : A) :
    tateHeight h (m • P) = (m : ℝ) ^ 2 * tateHeight h P := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [natCast_zsmul, tateHeight_nsmul hC k P, Int.cast_natCast]
  · rw [neg_zsmul, natCast_zsmul, tateHeight_neg hC, tateHeight_nsmul hC k P,
      Int.cast_neg, Int.cast_natCast, neg_sq]

/-- `tateHeight h` is nonnegative whenever `h` is bounded below. -/
theorem tateHeight_nonneg (hbdd : BddBelow (Set.range h)) (P : A) : 0 ≤ tateHeight h P := by
  obtain ⟨m, hm⟩ := hbdd
  have hlim : Tendsto (fun n : ℕ => m * (1 / 4 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul m
  exact le_of_tendsto_of_tendsto' hlim (tateHeight_tendsto hC P) fun n => by
    rw [show m * (1 / 4 : ℝ) ^ n = m / 4 ^ n by rw [one_div, inv_pow, div_eq_mul_inv]]
    exact div_le_div_of_nonneg_right (hm (Set.mem_range_self _)) (by positivity)

omit hC in
/-- Symmetry of the Tate pairing: `tatePairing h P Q = tatePairing h Q P`. -/
theorem tatePairing_symm (P Q : A) : tatePairing h P Q = tatePairing h Q P := by
  unfold tatePairing
  rw [add_comm P Q]
  ring

/-- Diagonal value of the Tate pairing: `tatePairing h P P = tateHeight h P`. -/
theorem tatePairing_self (P : A) : tatePairing h P P = tateHeight h P := by
  unfold tatePairing
  rw [← two_nsmul P, tateHeight_two_nsmul hC P]
  ring

omit hC in
/-- Polarization identities for `tateHeight` and `tatePairing`. -/
theorem tateHeight_add (P Q : A) :
    tateHeight h (P + Q) = tateHeight h P + tateHeight h Q + 2 * tatePairing h P Q := by
  unfold tatePairing
  ring

/-- Polarization identity expressing `tatePairing` in terms of `P + Q` and `P - Q`. -/
theorem tatePairing_eq_sub_div_four (P Q : A) :
    tatePairing h P Q = (tateHeight h (P + Q) - tateHeight h (P - Q)) / 4 := by
  unfold tatePairing
  linarith [tateHeight_parallelogram hC P Q]

private lemma tateHeight_triple_sum (X Y Z : A) :
    tateHeight h (X + Y + Z) + tateHeight h X + tateHeight h Y + tateHeight h Z =
      tateHeight h (X + Y) + tateHeight h (Y + Z) + tateHeight h (Z + X) := by
  have halt (U V W : A) :
      4 * tateHeight h U + 4 * tateHeight h (V - W) =
        2 * (tateHeight h (U + V - W) + tateHeight h (W + U - V)) := by
    have hp := tateHeight_parallelogram hC (U + V - W) (U - V + W)
    rw [show (U + V - W) + (U - V + W) = 2 • U by abel,
      show (U + V - W) - (U - V + W) = 2 • (V - W) by abel,
      tateHeight_two_nsmul hC, tateHeight_two_nsmul hC, show U - V + W = W + U - V by abel] at hp
    exact hp
  have p1 := tateHeight_parallelogram hC (X + Y) Z
  have p2 := tateHeight_parallelogram hC X (Y + Z)
  have p3 := tateHeight_parallelogram hC (Z + X) Y
  have pyz := tateHeight_parallelogram hC Y Z
  have pzx := tateHeight_parallelogram hC Z X
  have pxy := tateHeight_parallelogram hC X Y
  rw [show X + (Y + Z) = X + Y + Z from (add_assoc _ _ _).symm,
    show X - (Y + Z) = -(Y + Z - X) by abel, tateHeight_neg hC] at p2
  rw [show Z + X + Y = X + Y + Z by abel] at p3
  linarith [halt X Y Z, halt Y Z X, halt Z X Y]

/-- Left additivity of `tatePairing`: `⟨P + Q, R⟩ = ⟨P, R⟩ + ⟨Q, R⟩`. -/
theorem tatePairing_add_left (P Q R : A) :
    tatePairing h (P + Q) R = tatePairing h P R + tatePairing h Q R := by
  have htr := tateHeight_triple_sum hC P Q R
  rw [add_comm R P] at htr
  unfold tatePairing
  linarith

/-- Right additivity of `tatePairing`: `⟨P, Q + R⟩ = ⟨P, Q⟩ + ⟨P, R⟩`. -/
theorem tatePairing_add_right (P Q R : A) :
    tatePairing h P (Q + R) = tatePairing h P Q + tatePairing h P R := by
  rw [tatePairing_symm, tatePairing_add_left hC, tatePairing_symm Q P, tatePairing_symm R P]

/-- Left `ℤ`-linearity of `tatePairing`. -/
theorem tatePairing_zsmul_left (m : ℤ) (P Q : A) :
    tatePairing h (m • P) Q = (m : ℝ) * tatePairing h P Q := by
  let f : A →+ ℝ :=
    { toFun := fun X => tatePairing h X Q
      map_zero' := by
        unfold tatePairing
        rw [zero_add, tateHeight_zero]
        ring
      map_add' := fun X Y => tatePairing_add_left hC X Y Q }
  simpa [f] using map_zsmul f m P

/-- Right `ℤ`-linearity of `tatePairing`. -/
theorem tatePairing_zsmul_right (m : ℤ) (P Q : A) :
    tatePairing h P (m • Q) = (m : ℝ) * tatePairing h P Q := by
  rw [tatePairing_symm, tatePairing_zsmul_left hC, tatePairing_symm]

/-- Cauchy–Schwarz inequality for the Tate pairing (whenever `h` is bounded below). -/
theorem tatePairing_sq_le (hbdd : BddBelow (Set.range h)) (P Q : A) :
    tatePairing h P Q ^ 2 ≤ tateHeight h P * tateHeight h Q := by
  have hquad_int (a b : ℤ) : 0 ≤ (a : ℝ) ^ 2 * tateHeight h P +
      2 * (a : ℝ) * (b : ℝ) * tatePairing h P Q + (b : ℝ) ^ 2 * tateHeight h Q := by
    have hnn := tateHeight_nonneg hC hbdd (a • P + b • Q)
    have hp : tatePairing h (a • P) (b • Q) = (a : ℝ) * (b : ℝ) * tatePairing h P Q := by
      rw [tatePairing_zsmul_left hC, tatePairing_zsmul_right hC]
      ring
    unfold tatePairing at hp ⊢
    rw [tateHeight_zsmul hC, tateHeight_zsmul hC] at hp
    linarith
  have hquad (x : ℝ) :
      0 ≤ tateHeight h P * (x * x) + (2 * tatePairing h P Q) * x + tateHeight h Q :=
    Rat.denseRange_cast.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun r => by
      refine (div_nonneg (hquad_int r.num (r.den : ℤ))
        (by positivity : (0 : ℝ) ≤ (r.den : ℝ) ^ 2)).trans_eq ?_
      rw [Rat.cast_def r]
      field_simp [Nat.cast_ne_zero.mpr r.den_nz]
      push_cast
      ring
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  linarith

omit hC in
/-- Any finite-order element has `tateHeight h P = 0` unconditionally for any `h : A → ℝ`. -/
theorem tateHeight_eq_zero_of_isOfFinAddOrder {P : A} (hP : IsOfFinAddOrder P) :
    tateHeight h P = 0 := by
  unfold tateHeight
  have hfin : ((fun X => |h X|) '' (AddSubmonoid.multiples P : Set A)).Finite :=
    hP.finite_multiples.image _
  obtain ⟨M, hM⟩ := hfin.bddAbove.imp fun M hM => fun n : ℕ =>
    hM ⟨(2 ^ n) • P, Set.mem_range_self (2 ^ n), rfl⟩
  have hbound (n : ℕ) : ‖h ((2 ^ n) • P) / 4 ^ n‖ ≤ M * (1 / 4 : ℝ) ^ n := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n),
      div_eq_mul_inv, ← inv_pow, one_div]
    exact mul_le_mul_of_nonneg_right (hM n) (by positivity)
  have hlim : Tendsto (fun n : ℕ => h ((2 ^ n) • P) / 4 ^ n) atTop (nhds 0) :=
    squeeze_zero_norm hbound <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul M
  exact hlim.limUnder_eq

/-- Under the Northcott property for `h` and an approximate parallelogram law, `tateHeight h P = 0`
if and only if `P` is a torsion element of `A`. -/
theorem tateHeight_eq_zero_iff_mem_torsion [Northcott h] (P : A) :
    tateHeight h P = 0 ↔ P ∈ AddCommGroup.torsion A := by
  rw [AddCommGroup.mem_torsion]
  refine ⟨fun hP => finite_multiples.mp ?_, tateHeight_eq_zero_of_isOfFinAddOrder⟩
  refine (Northcott.finite_le (h := h) ((C + |h 0|) / 3)).subset ?_
  rintro X ⟨k, rfl⟩
  have hk := abs_tateHeight_sub_le hC (k • P)
  rw [tateHeight_nsmul hC k P, hP, mul_zero, zero_sub, abs_neg] at hk
  exact (le_abs_self (h (k • P))).trans hk

/-- `tateHeight h` satisfies `Northcott` whenever `h` does and obeys an approximate parallelogram
law. -/
theorem northcott_tateHeight [Northcott h] : Northcott (tateHeight h) where
  finite_le B := (Northcott.finite_le (B + (C + |h 0|) / 3)).subset fun P hP => by
    have hd := abs_tateHeight_sub_le hC P
    rw [abs_sub_comm] at hd
    have hdiff := (le_abs_self _).trans hd
    change h P ≤ B + (C + |h 0|) / 3
    change tateHeight h P ≤ B at hP
    linarith

end GeneralTate

section EllipticCurveNeronTate

variable {F : Type*} [Field F] [DecidableEq F] [AdmissibleAbsValues F]
  (W : WeierstrassCurve.Affine F)

/-- The Néron–Tate canonical height on an elliptic curve over a field with admissible absolute
values, obtained via Tate telescoping from `WeierstrassCurve.Affine.Point.naiveHeight`.
Uses Mathlib's relative `Height.logHeight` (not divided by `[K : ℚ]` over a number field `K`, so
it scales by `[L : K]` under base change) and omits any `1/2` normalization factor:
`canonicalHeight W (2 • P) = 4 * canonicalHeight W P`. -/
noncomputable def canonicalHeight (P : W.Point) : ℝ :=
  tateHeight (WeierstrassCurve.Affine.Point.naiveHeight (W := W)) P

/-- The Néron–Tate bilinear pairing on an elliptic curve, matching the unnormalized convention of
`canonicalHeight`: `neronTatePairing W P Q = (canonicalHeight W (P + Q) - canonicalHeight W P -
canonicalHeight W Q) / 2`, so `neronTatePairing W P P = canonicalHeight W P`. -/
noncomputable def neronTatePairing (P Q : W.Point) : ℝ :=
  tatePairing (WeierstrassCurve.Affine.Point.naiveHeight (W := W)) P Q

/-- Specification equation identifying `canonicalHeight W P` with `tateHeight` of `naiveHeight`. -/
theorem canonicalHeight_def (P : W.Point) :
    canonicalHeight W P = tateHeight (WeierstrassCurve.Affine.Point.naiveHeight (W := W)) P := by
  unfold canonicalHeight
  rfl

/-- Specification equation identifying `neronTatePairing W P Q` with `tatePairing` of
`naiveHeight`. -/
theorem neronTatePairing_def (P Q : W.Point) :
    neronTatePairing W P Q =
      tatePairing (WeierstrassCurve.Affine.Point.naiveHeight (W := W)) P Q := by
  unfold neronTatePairing
  rfl

omit [DecidableEq F] in
private lemma bddBelow_naiveHeight :
    BddBelow (Set.range (WeierstrassCurve.Affine.Point.naiveHeight (W := W))) :=
  ⟨0, Set.forall_mem_range.mpr fun P => by
    rw [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight]
    exact Height.logHeight_nonneg _⟩

/-- The rescaled naive height sequence `((2 ^ n) • P).naiveHeight / 4 ^ n` converges to
`canonicalHeight W P`. -/
theorem canonicalHeight_tendsto [W.IsElliptic] (P : W.Point) :
    Filter.Tendsto (fun n : ℕ => ((2 ^ n) • P).naiveHeight / 4 ^ n) Filter.atTop
      (nhds (canonicalHeight W P)) :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tateHeight_tendsto hC P

/-- The Néron–Tate canonical height differs from the naive height by a bounded constant. -/
theorem canonicalHeight_sub_naiveHeight_le [W.IsElliptic] :
    ∃ B : ℝ, ∀ P : W.Point, |canonicalHeight W P - P.naiveHeight| ≤ B :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun C hC =>
    ⟨(C + |(0 : W.Point).naiveHeight|) / 3, fun P => abs_tateHeight_sub_le hC P⟩

/-- Uniqueness of `canonicalHeight W`: any `2`-quadratic function within bounded distance of
`naiveHeight` equals `canonicalHeight W`. -/
theorem canonicalHeight_unique {g : W.Point → ℝ} (hg2 : ∀ P, g (2 • P) = 4 * g P)
    (hbd : ∃ B, ∀ P, |g P - P.naiveHeight| ≤ B) (P : W.Point) :
    g P = canonicalHeight W P :=
  tateHeight_unique hg2 hbd P

/-- The canonical height of the identity point `0 : W.Point` is `0`. -/
theorem canonicalHeight_zero : canonicalHeight W 0 = 0 :=
  tateHeight_zero

/-- Sign invariance of `canonicalHeight`: `canonicalHeight W (-P) = canonicalHeight W P`. -/
theorem canonicalHeight_neg [W.IsElliptic] (P : W.Point) :
    canonicalHeight W (-P) = canonicalHeight W P :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tateHeight_neg hC P

/-- Exact parallelogram law for `canonicalHeight W`. -/
theorem canonicalHeight_parallelogram [W.IsElliptic] (P Q : W.Point) :
    canonicalHeight W (P + Q) + canonicalHeight W (P - Q) =
      2 * (canonicalHeight W P + canonicalHeight W Q) :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tateHeight_parallelogram hC P Q

/-- Quadratic homogeneity of `canonicalHeight W` under natural-number scaling. -/
theorem canonicalHeight_nsmul [W.IsElliptic] (n : ℕ) (P : W.Point) :
    canonicalHeight W (n • P) = (n : ℝ) ^ 2 * canonicalHeight W P :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tateHeight_nsmul hC n P

/-- Quadratic homogeneity of `canonicalHeight W` under integer scaling. -/
theorem canonicalHeight_zsmul [W.IsElliptic] (m : ℤ) (P : W.Point) :
    canonicalHeight W (m • P) = (m : ℝ) ^ 2 * canonicalHeight W P :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tateHeight_zsmul hC m P

/-- `canonicalHeight W` is always nonnegative on an elliptic curve. -/
theorem canonicalHeight_nonneg [W.IsElliptic] (P : W.Point) : 0 ≤ canonicalHeight W P :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tateHeight_nonneg hC (bddBelow_naiveHeight W) P

/-- Symmetry of the Néron–Tate pairing: `neronTatePairing W P Q = neronTatePairing W Q P`. -/
theorem neronTatePairing_symm (P Q : W.Point) :
    neronTatePairing W P Q = neronTatePairing W Q P :=
  tatePairing_symm P Q

/-- Diagonal value of the Néron–Tate pairing: `neronTatePairing W P P = canonicalHeight W P`. -/
theorem neronTatePairing_self [W.IsElliptic] (P : W.Point) :
    neronTatePairing W P P = canonicalHeight W P :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tatePairing_self hC P

/-- Polarization identity relating `canonicalHeight W (P + Q)` and `neronTatePairing W P Q`. -/
theorem canonicalHeight_add (P Q : W.Point) :
    canonicalHeight W (P + Q) =
      canonicalHeight W P + canonicalHeight W Q + 2 * neronTatePairing W P Q :=
  tateHeight_add P Q

/-- Polarization identity expressing `neronTatePairing W P Q` in terms of `P + Q` and `P - Q`. -/
theorem neronTatePairing_eq_sub_div_four [W.IsElliptic] (P Q : W.Point) :
    neronTatePairing W P Q = (canonicalHeight W (P + Q) - canonicalHeight W (P - Q)) / 4 :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tatePairing_eq_sub_div_four hC P Q

/-- Left additivity of the Néron–Tate pairing. -/
theorem neronTatePairing_add_left [W.IsElliptic] (P Q R : W.Point) :
    neronTatePairing W (P + Q) R = neronTatePairing W P R + neronTatePairing W Q R :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tatePairing_add_left hC P Q R

/-- Right additivity of the Néron–Tate pairing. -/
theorem neronTatePairing_add_right [W.IsElliptic] (P Q R : W.Point) :
    neronTatePairing W P (Q + R) = neronTatePairing W P Q + neronTatePairing W P R :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tatePairing_add_right hC P Q R

/-- Left `ℤ`-linearity of the Néron–Tate pairing. -/
theorem neronTatePairing_zsmul_left [W.IsElliptic] (m : ℤ) (P Q : W.Point) :
    neronTatePairing W (m • P) Q = (m : ℝ) * neronTatePairing W P Q :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tatePairing_zsmul_left hC m P Q

/-- Right `ℤ`-linearity of the Néron–Tate pairing. -/
theorem neronTatePairing_zsmul_right [W.IsElliptic] (m : ℤ) (P Q : W.Point) :
    neronTatePairing W P (m • Q) = (m : ℝ) * neronTatePairing W P Q :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tatePairing_zsmul_right hC m P Q

/-- Cauchy–Schwarz inequality for the Néron–Tate pairing on an elliptic curve. -/
theorem neronTatePairing_cauchy_schwarz [W.IsElliptic] (P Q : W.Point) :
    neronTatePairing W P Q ^ 2 ≤ canonicalHeight W P * canonicalHeight W Q :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tatePairing_sq_le hC (bddBelow_naiveHeight W) P Q

/-- Over a field whose `logHeight₁` satisfies `Northcott`, `canonicalHeight W P = 0` if and only
if `P` is a torsion point of `W.Point`. -/
theorem canonicalHeight_eq_zero_iff_mem_torsion [W.IsElliptic]
    [Northcott (Height.logHeight₁ (K := F))] (P : W.Point) :
    canonicalHeight W P = 0 ↔ P ∈ AddCommGroup.torsion W.Point :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tateHeight_eq_zero_iff_mem_torsion hC P

/-- `canonicalHeight W` satisfies `Northcott` whenever `Height.logHeight₁` does. -/
instance instNorthcottCanonicalHeight [W.IsElliptic] [Northcott (Height.logHeight₁ (K := F))] :
    Northcott (canonicalHeight W) :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    northcott_tateHeight hC

end EllipticCurveNeronTate

end TateCanonicalHeight

end Cslib.ForMathlib.AlgebraicGeometry.WeilHeightAndMahlerMeasure
