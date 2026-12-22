/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.Defs
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.FirstErrorless
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.Kernel
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.Quality

import CslibFrontier.Foundations.MeasureTheory.Measure.ProdMap
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Extended LWE Reduction Helpers (Internal)

Shared ZMod matrix equivalences, tuple-splitting equivalences, `firstErrorless` vector-map forms,
and lattice-shift normalization (`extLWERedStep_eq_discreteGaussian_map`) used across
`EllipsoidTiling`, `RealReduction`, and `UnifReduction`.

## Main definitions

* `Cslib.Crypto.LWE.ExtendedLWE.finProdTailSplit`: equivalence splitting `Fin m → α` into head
  (`0`) and tail (`Fin (m - 1)`).

## Main results

* `Cslib.Crypto.LWE.ExtendedLWE.isUnit_det_zmod`, `map_zmodMat_uniform`: unimodular integer
  matrices induce units mod `q` and preserve the uniform distribution on `Fin m → Fin n → ZMod q`.
* `Cslib.Crypto.LWE.ExtendedLWE.sum_mul_finProdTailSplit`: head/tail split of `Fin m` sums.
* `Cslib.Crypto.LWE.ExtendedLWE.firstErrorlessRealVec_eq_map`, `firstErrorlessUnifVec_prod_eq`:
  product pushforward representations of real and uniform `FirstErrorless` LWE distributions.
* `Cslib.Crypto.LWE.ExtendedLWE.dropFirstCol_mulVec_inj`: columns `1..m-1` of a nonsingular
  matrix `U` are injective.
* `Cslib.Crypto.LWE.ExtendedLWE.extLWERedStep_eq_discreteGaussian_map`: shared torus-lift
  mod-1 split and lattice-shift normalization for `extLWERedStep`.

## References

* [Z. Brakerski, A. Langlois, C. Peikert, O. Regev, and D. Stehlé, *Classical Hardness of
  Learning with Errors*][BrakerskiLangloisPeikertRegevStehle2013], Section 4.2 (Lemma 4.7,
  pp. 15–16 of arXiv:1306.0281v1).
-/

open scoped Matrix BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07
open Cslib.ForMathlib.MeasureTheory

namespace Cslib.Crypto.LWE.ExtendedLWE

public section

/-! ### ZMod matrix equivalences and tuple-splitting helpers -/

/-- Unimodular integer matrix `U` reduces modulo `q` to a matrix with unit determinant. -/
lemma isUnit_det_zmod {m : ℕ} (q : ℕ) (U : Matrix (Fin m) (Fin m) ℤ)
    (hU : IsUnit U.det) : IsUnit (U.map (Int.cast : ℤ → ZMod q)).det := by
  have hdet : (U.map (Int.cast : ℤ → ZMod q)).det = (Int.castRingHom (ZMod q)) U.det :=
    ((Int.castRingHom (ZMod q)).map_det U).symm
  rw [hdet]
  exact hU.map (Int.castRingHom (ZMod q))

/-- Multiplication by a unimodular integer matrix `U` preserves the uniform measure on
`Fin m → Fin n → ZMod q`. -/
lemma map_zmodMat_uniform {m n : ℕ} (q : ℕ) [NeZero q] (U : Matrix (Fin m) (Fin m) ℤ)
    (hU : IsUnit U.det) :
    Measure.map (fun a : Fin m → Fin n → ZMod q => fun i => ∑ j, (U i j : ZMod q) • a j)
        (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure := by
  let Uq : Matrix (Fin m) (Fin m) (ZMod q) := U.map Int.cast
  let eU := (Uq.toLinearEquiv' (Matrix.invertibleOfIsUnitDet Uq
    (isUnit_det_zmod q U hU))).toEquiv
  let e : (Fin m → Fin n → ZMod q) ≃ (Fin m → Fin n → ZMod q) :=
    (Equiv.piComm fun _ _ => ZMod q).trans
      ((Equiv.piCongrRight fun _ => eU).trans (Equiv.piComm fun _ _ => ZMod q))
  have hfn : (fun a : Fin m → Fin n → ZMod q => fun i => ∑ j, (U i j : ZMod q) • a j) = e := by
    ext a i k
    change (∑ j, (U i j : ZMod q) • a j) k =
      ((Uq.toLinearEquiv' (Matrix.invertibleOfIsUnitDet Uq (isUnit_det_zmod q U hU)) :
        Module.End (ZMod q) (Fin m → ZMod q)) (fun j => a j k)) i
    rw [Matrix.toLinearEquiv'_apply]
    simp [Uq, Matrix.mulVec, dotProduct]
  rw [hfn, PMF.toMeasure_map _ _ (measurable_of_countable _),
    Cslib.Probability.PMF.uniformOfFintype_map_equiv e]

/-- Equivalence splitting `Fin m → α` into head (`j = 0`) and tail (`Fin (m - 1)`). -/
@[expose] def finProdTailSplit {α : Type*} (m : ℕ) [NeZero m] :
    (α × (Fin (m - 1) → α)) ≃ (Fin m → α) :=
  { toFun := fun p j => if hj : j.val = 0 then p.fst else p.snd ⟨j.val - 1, by omega⟩
    invFun := fun a => (a ⟨0, NeZero.pos m⟩, fun k => a ⟨k.val + 1, by omega⟩)
    left_inv := fun ⟨_, _⟩ => Prod.ext rfl (by ext k; simp)
    right_inv := fun a => by
      ext j; have hlt := j.isLt
      by_cases hj : j.val = 0 <;> simp only [hj, ↓reduceDIte]
      · exact congrArg a (Fin.ext hj.symm)
      · exact congrArg a (Fin.ext (by dsimp; omega)) }

/-- Splits `∑ j : Fin m, f j * finProdTailSplit m (x0, x') j` into head `x0` and tail `x'`. -/
lemma sum_mul_finProdTailSplit {R : Type*} [Semiring R] (m : ℕ) [NeZero m]
    (f : Fin m → R) (x0 : R) (x' : Fin (m - 1) → R) :
    ∑ j : Fin m, f j * finProdTailSplit m (x0, x') j =
      f ⟨0, NeZero.pos m⟩ * x0 + ∑ k : Fin (m - 1), f ⟨k.val + 1, by omega⟩ * x' k := by
  cases m with
  | zero => exact Fin.elim0 ⟨0, NeZero.pos 0⟩
  | succ m' =>
    rw [Fin.sum_univ_succ]
    simp only [finProdTailSplit]
    refine congrArg₂ (· + ·) ?_ ?_
    · rfl
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [Fin.succ]

private lemma map_finProdTailSplit_uniform {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (m : ℕ) [NeZero m] :
    Measure.map (finProdTailSplit (α := α) m)
        ((Cslib.Probability.PMF.uniformOfFintype α).toMeasure.prod
          (Measure.pi fun _ : Fin (m - 1) =>
            (Cslib.Probability.PMF.uniformOfFintype α).toMeasure)) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → α)).toMeasure := by
  rw [← Cslib.Probability.PMF.toMeasure_pi, Cslib.Probability.PMF.pi_uniformOfFintype,
    ← Cslib.Probability.PMF.toMeasure_bind_pair, Cslib.Probability.PMF.uniformOfFintype_prod,
    PMF.toMeasure_map _ _ (measurable_of_countable _),
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (finProdTailSplit (α := α) m)]

/-- Pushed-forward product representation of `firstErrorlessRealVec m q s (torusGaussian α)`. -/
lemma firstErrorlessRealVec_eq_map {n m q : ℕ} [NeZero q] [NeZero m]
    (s : Fin n → ZMod q) (α : ℝ) :
    firstErrorlessRealVec m q s (torusGaussian α) =
      (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).prod
        (Measure.pi fun _ : Fin (m - 1) =>
          gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal)).map
        fun p j =>
          (p.fst j, ZMod.toAddCircle (p.fst j ⬝ᵥ s) +
            if hj : j.val = 0 then 0
            else ((p.snd ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle)) := by
  let μ_a0 := (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure
  let μ_a_rest := Measure.pi fun _ : Fin (m - 1) => μ_a0
  let μ_g := Measure.pi fun _ : Fin (m - 1) => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal
  have h1 : torusLWELaw q s (torusGaussian α) =
      (μ_a0.prod (gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal)).map
        (fun p => (p.fst, ZMod.toAddCircle (p.fst ⬝ᵥ s) + (p.snd : UnitAddCircle))) := by
    unfold torusLWELaw torusGaussian
    rw [Measure.map_map_prod_right _ _ QuotientAddGroup.continuous_mk.measurable (by fun_prop)]
  have hpi_torus : (Measure.pi fun _ : Fin (m - 1) => torusLWELaw q s (torusGaussian α)) =
      (μ_a_rest.prod μ_g).map
        (fun p k => (p.fst k, ZMod.toAddCircle (p.fst k ⬝ᵥ s) + (p.snd k : UnitAddCircle))) := by
    rw [congrArg Measure.pi (funext fun _ => h1), ← Measure.pi_map_pi (fun _ => by fun_prop),
      ← (measurePreserving_arrowProdEquivProdArrow _ _ (Fin (m - 1)) _ _).symm.map_eq,
      Measure.map_map (by fun_prop) (MeasurableEquiv.arrowProdEquivProdArrow _ _ _).symm.measurable]
    rfl
  have h0_law : torusLWELaw q s (Measure.dirac 0) =
      μ_a0.map (fun a0 => (a0, ZMod.toAddCircle (a0 ⬝ᵥ s))) := by
    rw [torusLWELaw, Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
    exact congrArg (Measure.map · μ_a0) (funext fun a0 => by simp)
  rw [firstErrorlessRealVec, firstErrorlessReal, h0_law, hpi_torus,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable,
    Measure.map_map (by fun_prop) (by fun_prop)]
  symm
  rw [← map_finProdTailSplit_uniform (α := Fin n → ZMod q) m,
    Measure.map_map_prod_left _ _ (measurable_of_countable _) (by fun_prop)]
  exact congrArg (Measure.map · _) (funext fun p => funext fun j => by
    by_cases hj : j = 0
    · subst hj; simp [finProdTailSplit, MeasurableEquiv.prodAssoc]
    · simp [hj, finProdTailSplit, MeasurableEquiv.prodAssoc])

private lemma firstErrorlessUnifVec_eq_map (n m q : ℕ) [NeZero q] [NeZero m] :
    firstErrorlessUnifVec n m q =
      (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).prod
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure.prod
          (Measure.pi fun _ : Fin (m - 1) => (volume : Measure UnitAddCircle)))).map
        fun ⟨a, u0, rest⟩ j =>
          (a j, if hj : j.val = 0 then ZMod.toAddCircle u0 else rest ⟨j.val - 1, by omega⟩) := by
  have _ := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  let μ_a0 := (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure
  let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
  let μ_a_rest := Measure.pi fun _ : Fin (m - 1) => μ_a0
  let μ_haar := Measure.pi fun _ : Fin (m - 1) => (volume : Measure UnitAddCircle)
  let sw : ((Fin n → ZMod q) × (Fin (m - 1) → Fin n → ZMod q)) ×
        (ZMod q × (Fin (m - 1) → UnitAddCircle)) →
      ((Fin n → ZMod q) × ZMod q) × ((Fin (m - 1) → Fin n → ZMod q) ×
        (Fin (m - 1) → UnitAddCircle)) :=
    fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hswap : ((μ_a0.prod μ_a_rest).prod (μ_u0.prod μ_haar)).map sw =
      (μ_a0.prod μ_u0).prod (μ_a_rest.prod μ_haar) := by
    refine (Measure.prod_eq fun A B hA hB => ?_).symm
    rw [Measure.map_apply (by fun_prop) (hA.prod hB),
      Measure.prod_apply ((hA.prod hB).preimage (by fun_prop))]
    simp_rw [show ∀ x : (Fin n → ZMod q) × (Fin (m - 1) → Fin n → ZMod q),
      Prod.mk x ⁻¹' (sw ⁻¹' (A ×ˢ B)) = (Prod.mk x.1 ⁻¹' A) ×ˢ (Prod.mk x.2 ⁻¹' B)
      from fun _ => rfl, Measure.prod_prod]
    rw [lintegral_prod_mul (measurable_measure_prodMk_left hA).aemeasurable
        (measurable_measure_prodMk_left hB).aemeasurable,
      Measure.prod_apply hA, Measure.prod_apply hB]
  have hfirst : firstErrorlessFirstUnif n q =
      (μ_a0.prod μ_u0).map (fun p => (p.fst, ZMod.toAddCircle p.snd)) := by
    have h :=
      Measure.map_prod_map μ_a0 μ_u0 measurable_id (measurable_of_countable ZMod.toAddCircle)
    rw [Measure.map_id] at h
    exact h
  have hpi_unif : (Measure.pi fun _ : Fin (m - 1) =>
        μ_a0.prod (volume : Measure UnitAddCircle)) =
      (μ_a_rest.prod μ_haar).map (fun p k => (p.fst k, p.snd k)) :=
    (measurePreserving_arrowProdEquivProdArrow _ _ (Fin (m - 1)) _ _).symm.map_eq.symm
  rw [firstErrorlessUnifVec, firstErrorlessUnif, hfirst, hpi_unif,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), ← hswap,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  symm
  rw [← map_finProdTailSplit_uniform (α := Fin n → ZMod q) m,
    Measure.map_map_prod_left _ _ (measurable_of_countable _) (by fun_prop)]
  exact congrArg (Measure.map · _) (funext fun p => funext fun j => by
    dsimp only [finProdTailSplit, Function.comp_def, Prod.map_apply, Equiv.coe_fn_mk, sw]
    by_cases hj : j.val = 0 <;> simp only [hj, ↓reduceDIte])

/-- Product of `firstErrorlessUnifVec n m q` with an arbitrary `SFinite` measure `ν` written over
split coordinates with `α`-Gaussian torus noise shifts. -/
lemma firstErrorlessUnifVec_prod_eq {n m q : ℕ} [NeZero q] [NeZero m] (α : ℝ)
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [SFinite ν] :
    let μ_a := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
    let μ_u0 := (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toMeasure
    let μ_h := Measure.pi fun _ : Fin (m - 1) => (volume : Measure UnitAddCircle)
    let μ_g := Measure.pi fun _ : Fin (m - 1) =>
      gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal
    (firstErrorlessUnifVec n m q).prod ν = (μ_a.prod (μ_u0.prod (μ_h.prod (μ_g.prod ν)))).map
      fun ⟨a, u0, h, g, f⟩ =>
        (fun j : Fin m => (a j, if hj : j.val = 0 then ZMod.toAddCircle u0
          else h ⟨j.val - 1, by omega⟩ + ((g ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle)), f) := by
  intro μ_a μ_u0 μ_h μ_g
  have _ := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  let Φ_h : (Fin (m - 1) → UnitAddCircle) × (Fin (m - 1) → ℝ) → Fin (m - 1) → UnitAddCircle :=
    fun p j => p.fst j + (p.snd j : UnitAddCircle)
  have hhaar : (μ_h.prod μ_g).map Φ_h = μ_h :=
    Measure.map_prod_eq_of_ae μ_h μ_g (by fun_prop) (.of_forall fun g => by
      change Measure.map (fun u j => u j + (g j : UnitAddCircle)) μ_h = μ_h
      rw [Measure.pi_map_pi (f := fun j u => u + (g j : UnitAddCircle)) fun _ =>
        (measurable_id.add measurable_const).aemeasurable]
      exact congrArg Measure.pi (funext fun j =>
        (measurePreserving_add_right
          (volume : Measure UnitAddCircle) (g j : UnitAddCircle)).map_eq))
  let F2 : (Fin m → Fin n → ZMod q) ×
        (ZMod q × ((Fin (m - 1) → UnitAddCircle) × (Fin (m - 1) → ℝ)) × E) →
      (Fin m → (Fin n → ZMod q) × UnitAddCircle) × E :=
    fun ⟨a, u0, ⟨h, g⟩, f⟩ =>
      (fun j => (a j, if hj : j.val = 0 then ZMod.toAddCircle u0
        else h ⟨j.val - 1, by omega⟩ + ((g ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle)), f)
  have hlhs : (firstErrorlessUnifVec n m q).prod ν =
      (μ_a.prod (μ_u0.prod ((μ_h.prod μ_g).prod ν))).map F2 := by
    rw [firstErrorlessUnifVec_eq_map]
    change ((μ_a.prod (μ_u0.prod μ_h)).map _).prod ν = _
    conv_lhs =>
      rw [← hhaar, ← Measure.map_id (μ := μ_u0),
        Measure.map_prod_map _ _ measurable_id (by fun_prop : Measurable Φ_h),
        Measure.map_map_prod_right _ _ (by fun_prop) (by fun_prop),
        ← Measure.map_id (μ := ν), Measure.map_prod_map _ _ (by fun_prop) measurable_id]
    have hmap_fn : Measure.map (Prod.map (fun x j => match (x.1, Prod.map id Φ_h x.2) with
          | (a, u0, rest) => (a j, if hj : j.val = 0 then ZMod.toAddCircle u0
            else rest ⟨j.val - 1, by omega⟩)) id)
          ((μ_a.prod (μ_u0.prod (μ_h.prod μ_g))).prod ν) =
        Measure.map (fun p => F2 (p.1, MeasurableEquiv.prodAssoc p.2))
          (Measure.map MeasurableEquiv.prodAssoc
            ((μ_a.prod (μ_u0.prod (μ_h.prod μ_g))).prod ν)) := by
      rw [Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable]
      exact congrArg (fun fn => Measure.map fn _) (funext fun ⟨⟨a, u0, ⟨h, g⟩⟩, f⟩ => rfl)
    rw [hmap_fn, Measure.prodAssoc_prod,
      ← Measure.map_map_prod_right _ _ MeasurableEquiv.prodAssoc.measurable (by fun_prop),
      Measure.prodAssoc_prod]
  rw [hlhs]
  conv_rhs =>
    rw [← Measure.prodAssoc_prod (μ := μ_h), ← Measure.map_id (μ := μ_u0),
      Measure.map_prod_map _ _ measurable_id MeasurableEquiv.prodAssoc.measurable,
      ← Measure.map_id (μ := μ_a),
      Measure.map_prod_map _ _ measurable_id
        (measurable_id.prodMap MeasurableEquiv.prodAssoc.measurable),
      Measure.map_map (by fun_prop) (by fun_prop)]
  exact congrArg (fun fn => Measure.map fn _) (funext fun ⟨a, u0, ⟨h, g⟩, f⟩ => rfl)

/-- Columns `1..m-1` of a nonsingular matrix `U` are injective. -/
lemma dropFirstCol_mulVec_inj {m : ℕ} {U : Matrix (Fin m) (Fin m) ℤ}
    (hU : U.det ≠ 0) (v : Fin (m - 1) → ℝ)
    (hv : ((dropFirstCol U).map (Int.cast : ℤ → ℝ)) *ᵥ v = 0) : v = 0 := by
  by_cases hm : m = 0
  · subst hm; exact funext fun k => Fin.elim0 k
  · have : NeZero m := ⟨hm⟩
    let Ur : Matrix (Fin m) (Fin m) ℝ := U.map Int.cast
    let x : Fin m → ℝ := finProdTailSplit m (0, v)
    have hx : Ur *ᵥ x = 0 := by
      ext i
      have hvi := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Ur, Matrix.map_apply, dropFirstCol, Pi.zero_apply]
        at hvi ⊢
      rw [sum_mul_finProdTailSplit m (fun j => (U i j : ℝ)) 0 v, mul_zero, zero_add]
      exact hvi
    have hdet : IsUnit Ur.det := by
      rw [show Ur.det = (U.det : ℝ) from ((Int.castRingHom ℝ).map_det U).symm]
      exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hU)
    have hx0 : x = 0 := by
      have h := congrArg (Ur⁻¹ *ᵥ ·) hx
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h
    ext k
    have hne : (⟨k.val + 1, by omega⟩ : Fin m) ≠ 0 := Fin.ne_of_val_ne (by simp)
    simpa [x, finProdTailSplit, hne] using congrFun hx0 ⟨k.val + 1, by omega⟩

/-! ### Lattice-shift normalization for `extLWERedOut` -/

private lemma dropFirstCol_mulVec_dotProduct_zero {m : ℕ} {z : Fin m → ℤ} {ξ : ℝ}
    {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U) (v : Fin (m - 1) → ℝ) :
    ∑ i : Fin m, ((((dropFirstCol U).map (Int.cast : ℤ → ℝ)) *ᵥ v) i) * (z i : ℝ) = 0 := by
  simp_rw [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := congrArg (Int.cast (R := ℝ)) (hU.right.left j)
  push_cast at hj
  calc ∑ i : Fin m, ((dropFirstCol U i j : ℤ) : ℝ) * v j * (z i : ℝ)
      = (∑ i : Fin m, (z i : ℝ) * ((dropFirstCol U i j : ℤ) : ℝ)) * v j := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hj, zero_mul]

private lemma extLWERedBtilde_mod_split {m n : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    (U : Matrix (Fin m) (Fin m) ℤ) (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle)
    (b_mod b_shift : Fin m → ZMod q)
    (hb_shift : (U.map (Int.cast : ℤ → ZMod q)) *ᵥ b_mod = b_shift)
    (t_real : Fin (m - 1) → ℝ) (f : Fin m → ℝ)
    (hx_fe : ∀ j : Fin m, (x_fe j).snd = ZMod.toAddCircle (b_mod j) +
      if hj : j.val = 0 then 0 else (t_real ⟨j.val - 1, by omega⟩ : UnitAddCircle))
    (i : Fin m) :
    ((extLWERedBtilde U x_fe f) i : UnitAddCircle) =
      ((fracVecLin q (fun k => ((b_shift k).val : ℤ)) i +
        WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ t_real + f) i : ℝ) :
        UnitAddCircle) := by
  have hb_sum : ∑ j : Fin m, (U i j) • ZMod.toAddCircle (b_mod j) =
      ZMod.toAddCircle (b_shift i) := by
    simp_rw [← map_zsmul (ZMod.toAddCircle : ZMod q →+ UnitAddCircle),
      ← map_sum (ZMod.toAddCircle : ZMod q →+ UnitAddCircle)]
    refine congrArg ZMod.toAddCircle ?_
    simpa [Matrix.mulVec, dotProduct] using congrFun hb_shift i
  have ht_sum : ∑ j : Fin m, (U i j) • (if hj : j.val = 0 then (0 : UnitAddCircle)
      else (t_real ⟨j.val - 1, by omega⟩ : UnitAddCircle)) =
      ((((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ t_real) i : ℝ) : UnitAddCircle) := by
    cases m with
    | zero => exact Fin.elim0 ⟨0, NeZero.pos 0⟩
    | succ m' =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, zsmul_zero, zero_add, Fin.val_succ,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, add_tsub_cancel_right, Fin.eta,
        Matrix.mulVec, dotProduct, Matrix.map_apply, dropFirstCol, QuotientAddGroup.mk_sum,
        ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      congr 1
  rw [show ((extLWERedBtilde U x_fe f) i : UnitAddCircle) =
      (∑ j, (U i j) • (x_fe j).snd) + (f i : UnitAddCircle) from coe_liftCircle _]
  simp_rw [hx_fe, zsmul_add, Finset.sum_add_distrib]
  rw [hb_sum, ht_sum, add_assoc, ← QuotientAddGroup.mk_add, ZMod.toAddCircle_apply,
    ← QuotientAddGroup.mk_add]
  congr 1
  simp [fracVecLin, toVecℤ, div_eq_inv_mul, Pi.add_apply]

/-- Common lattice-shift normalization for `extLWERedOut`: shifting by `v_lat ∈ gridLattice m q`
cancels the mod-`q` residue `w_int` in `extLWERedBtilde` and projects orthogonally onto
`extHint q z y.val`. -/
private lemma extLWERedOut_shift {m n : ℕ} (q : ℕ) [NeZero q]
    {z : Fin m → ℤ} {ξ : ℝ} {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle)
    (w_int : Fin m → ℤ) (b_shift : Fin m → ZMod q)
    (hb_shift : ∀ i : Fin m, (w_int i : ZMod q) = b_shift i)
    (u'_vec g' : Fin (m - 1) → ℝ) (f : Fin m → ℝ)
    (hmk : ∀ i : Fin m,
      ((extLWERedBtilde U x_fe f) i : UnitAddCircle) =
        ((fracVecLin q w_int i +
          WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ (u'_vec + g') + f) i : ℝ) :
          UnitAddCircle)) :
    let x : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ (u'_vec + g') + f)
    ∃ v_lat : ↥(gridLattice m q),
      extLWERedBtilde U x_fe f = x + v_lat.val ∧
      ∀ y : ↥(gridLattice m q),
        extLWERedOut q U z x_fe f (y + v_lat) =
          (fun i => (∑ j : Fin m, (U i j : ZMod q) • (x_fe j).fst,
            b_shift i + gridMod q y.val i), extHint q z y.val) := by
  intro x
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let w : EuclideanSpace ℝ (Fin m) := fracVecLin q w_int
  have hk_exists : ∀ i : Fin m, ∃ k : ℤ, (extLWERedBtilde U x_fe f) i - (w i + x i) = k :=
    fun i => by
      have h0 : (((extLWERedBtilde U x_fe f) i - (w i + x i) : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, hmk i, sub_self]
      rcases AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h0) with
        ⟨k, hk⟩
      exact ⟨k, by simpa using hk.symm⟩
  choose k hk using hk_exists
  let v_vec : EuclideanSpace ℝ (Fin m) := w + fracVecLin q (fun i => q * k i)
  have hv_mem : v_vec ∈ gridLattice m q := add_mem
    ((ModulusSwitch.mem_gridLattice_iff w).mpr ⟨w_int, rfl⟩)
    ((ModulusSwitch.mem_gridLattice_iff _).mpr ⟨fun i => q * k i, rfl⟩)
  have hbt_eq (i : Fin m) : (extLWERedBtilde U x_fe f) i = x i + v_vec i := by
    have hqi : (fracVecLin q (fun j => q * k j)) i = (k i : ℝ) := by
      simp [fracVecLin, toVecℤ, inv_mul_cancel_left₀ hq]
    have hki := hk i
    simp only [v_vec, PiLp.add_apply, hqi] at hki ⊢; linarith
  refine ⟨⟨v_vec, hv_mem⟩, by ext i; exact hbt_eq i, fun y => Prod.ext ?_ ?_⟩
  · ext i
    · rfl
    · dsimp only [extLWERedOut]
      rw [Submodule.coe_add, gridMod_add_of_mem q y.property hv_mem,
        show v_vec = fracVecLin q (fun i => w_int i + q * k i) from
          by ext j; simp [v_vec, w, fracVecLin, toVecℤ, mul_add],
        Pi.add_apply, gridMod_fracVecLin, add_comm]
      congr 1; simp [hb_shift i]
  · dsimp only [extLWERedOut]
    have hy_eq (i : Fin m) : (q : ℝ) * y.val i = (gridCoord q y.val i : ℝ) := by
      conv_lhs => rw [← fracVecLin_gridCoord_of_mem q y.property]
      simp [fracVecLin, toVecℤ, mul_inv_cancel_left₀ hq]
    have hpt (i : Fin m) :
        ((y + ⟨v_vec, hv_mem⟩).val i - (extLWERedBtilde U x_fe f) i + f i) =
          y.val i - ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ (u'_vec + g')) i := by
      rw [Submodule.coe_add, PiLp.add_apply, hbt_eq i]; simp only [x, Pi.add_apply]; ring
    have hsum_eq : (q : ℝ) * ∑ i : Fin m,
        ((y + ⟨v_vec, hv_mem⟩).val i - (extLWERedBtilde U x_fe f) i + f i) * (z i : ℝ) =
        ((extHint q z y.val : ℤ) : ℝ) := by
      simp_rw [hpt, sub_mul, Finset.sum_sub_distrib, dropFirstCol_mulVec_dotProduct_zero hU,
        sub_zero, Finset.mul_sum]
      push_cast [extHint]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, hy_eq i]
    rw [hsum_eq, round_intCast]

/-- Shared torus-lift mod-1 split and lattice-shift normalization rewriting `extLWERedStep` as a
pushforward of a centered `gridLattice` discrete Gaussian. -/
lemma extLWERedStep_eq_discreteGaussian_map {m n : ℕ} (q : ℕ) [NeZero q] [NeZero m]
    {z : Fin m → ℤ} {ξ s_p : ℝ} (hs_p : 0 < s_p) {U : Matrix (Fin m) (Fin m) ℤ}
    (hU : IsQualityBasis z ξ U) (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle)
    (b_mod b_shift : Fin m → ZMod q)
    (hb_shift : (U.map (Int.cast : ℤ → ZMod q)) *ᵥ b_mod = b_shift)
    (u'_vec g' : Fin (m - 1) → ℝ) (f : Fin m → ℝ)
    (hx_fe : ∀ j : Fin m, (x_fe j).snd = ZMod.toAddCircle (b_mod j) +
      if hj : j.val = 0 then 0 else ((u'_vec + g') ⟨j.val - 1, by omega⟩ : UnitAddCircle)) :
    extLWERedStep q z U hs_p (x_fe, f) =
      ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
        (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ (u'_vec + g') +
          f))).toMeasure).map
        fun y => (fun i => (∑ j : Fin m, (U i j : ZMod q) • (x_fe j).fst,
          b_shift i + gridMod q y.val i), extHint q z y.val) := by
  obtain ⟨v_lat, hbt, hout⟩ := extLWERedOut_shift q hU x_fe
    (fun k => ((b_shift k).val : ℤ)) b_shift (fun _ => by simp) u'_vec g' f
    (extLWERedBtilde_mod_split q U x_fe b_mod b_shift hb_shift (u'_vec + g') f hx_fe)
  rw [extLWERedStep, hbt, ← ZLattice.map_add_discreteGaussian (gridLattice m q) s_p hs_p _ v_lat,
    ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  exact congrArg (fun fn => Measure.map fn _) (funext hout)

end

end Cslib.Crypto.LWE.ExtendedLWE
