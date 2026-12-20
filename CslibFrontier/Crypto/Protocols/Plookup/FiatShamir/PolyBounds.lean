/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Plookup.SubgroupIOP
public import Mathlib.Algebra.Polynomial.Div
import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.NatDegree

/-!
# Bivariate and Four-Dimensional Polynomial Soundness Bounds for Plookup

Original formalization (Part 1 of the computational Fiat–Shamir compilation under `#13158` Item 3)
providing the bivariate `diffBG` degree/zero-measure lemmas and the 4-dimensional
`Fin 4 × Fin 3 × Fin 3` tensor slicing (`Tensor4`, `sliceV`, `sliceB`, `sliceG`, `evalTensor`,
`modTensor`, `aggSubTensor`, `aggModTensor`) used to bound adaptive Fiat–Shamir Plookup soundness
over all `24` challenge-query orders.

## Scope

* Purely algebraic and finite-field probability building blocks over arbitrary commutative rings /
  integral domains / finite fields (`[CommRing F]`, `[IsDomain F]`, `[Field F] [Fintype F]`),
  decoupled from KZG commitments and random-oracle games.
* Staged for downstream Fiat–Shamir soundness modules (`Reduction`, `BadCache`, `GoodCache`) under
  `#13158`; no primary-source theorem/page locators or `register_result` entry are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.diffBG`: bivariate Plookup mismatch polynomial
  `plookupLHS f t - plookupRHS (plookupGlueS h₁ h₂)`.
* `Cslib.Crypto.Protocols.Plookup.Tensor4`, `Cslib.Crypto.Protocols.Plookup.sliceV`,
  `Cslib.Crypto.Protocols.Plookup.sliceB`, `Cslib.Crypto.Protocols.Plookup.sliceG`,
  `Cslib.Crypto.Protocols.Plookup.evalTensor`, `Cslib.Crypto.Protocols.Plookup.modTensor`:
  4-round tensor slicing, evaluation, and quotient reduction.
* `Cslib.Crypto.Protocols.Plookup.aggSubTensor`, `Cslib.Crypto.Protocols.Plookup.aggModTensor`:
  aggregated Plookup subgroup polynomial minus `qP * (X ^ (d + 2) - 1)` expanded in `(v, β, γ)`.

## Main results

* `Cslib.Crypto.Protocols.Plookup.diffBG_ne_zero`,
  `Cslib.Crypto.Protocols.Plookup.diffBG_coeff_natDegree_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_diffBG_beta_zero_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_diffBG_gamma_zero_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_diffBG_eval_beta_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_diffBG_eval_gamma_le`: univariate/bivariate
  `diffBG` escape bounds.
* `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_sliceV_zero_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_sliceB_zero_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_sliceG_zero_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_sliceV_poly_zero_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_sliceB_poly_zero_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_sliceG_poly_zero_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_evalTensor_zero_le`,
  `Cslib.Crypto.Protocols.Plookup.modTensor_zero`,
  `Cslib.Crypto.Protocols.Plookup.aggModTensor_slice_ne_zero`: adaptive 4-coordinate
  Schwartz–Zippel nonvanishing and failure bounds.
-/

public section

namespace Cslib.Crypto.Protocols.Plookup

open Polynomial Probability
open scoped BigOperators ENNReal

section BivariateDiffBG

/-- Bivariate Plookup mismatch polynomial `plookupLHS f t - plookupRHS (plookupGlueS h₁ h₂)`. -/
@[expose] noncomputable def diffBG {F : Type*} [CommRing F] {d : ℕ} (f : Fin (d + 1) → F)
    (t h₁ h₂ : Fin (d + 2) → F) : F[X][X] :=
  plookupLHS f t - plookupRHS (plookupGlueS h₁ h₂)

theorem diffBG_eval₂ {F : Type*} [CommRing F] {d : ℕ}
    {f : Fin (d + 1) → F} {t h₁ h₂ : Fin (d + 2) → F} (β γ : F) :
    (diffBG f t h₁ h₂).eval₂ (evalRingHom β) γ =
      plookupEvalLHS f t β γ - plookupEvalRHS (plookupGlueS h₁ h₂) β γ := by
  rw [diffBG, eval₂_sub, eval₂_plookupLHS, eval₂_plookupRHS]

theorem diffBG_ne_zero {F : Type*} [CommRing F] [IsDomain F] {d : ℕ}
    {f : Fin (d + 1) → F} {t : Fin (d + 2) → F}
    (hbad : ∃ i : Fin (d + 1), f i ∉ Set.range t)
    (h₁ h₂ : Fin (d + 2) → F) : diffBG f t h₁ h₂ ≠ 0 := fun h0 => by
  obtain ⟨i, hi⟩ := hbad
  exact hi ((plookup_polyIdentity_iff f t).mpr ⟨plookupGlueS h₁ h₂, sub_eq_zero.mp h0⟩ i)

theorem eval_diffBG_at_gamma {F : Type*} [CommRing F] {d : ℕ}
    {f : Fin (d + 1) → F} {t h₁ h₂ : Fin (d + 2) → F} (β γ : F) :
    ((diffBG f t h₁ h₂).eval₂ (RingHom.id F[X]) (C γ)).eval β =
      plookupEvalLHS f t β γ - plookupEvalRHS (plookupGlueS h₁ h₂) β γ := by
  rw [← diffBG_eval₂ β γ]
  induction diffBG f t h₁ h₂ using Polynomial.induction_on' with
  | add p r ihp ihr => simp only [eval_add, eval₂_add, ihp, ihr]
  | monomial n a => simp

theorem diffBG_coeff_natDegree_le {F : Type*} [CommRing F] {d : ℕ}
    (f : Fin (d + 1) → F) (t h₁ h₂ : Fin (d + 2) → F) :
    (diffBG f t h₁ h₂).natDegree ≤ 2 * d + 2 ∧
      ∀ k, ((diffBG f t h₁ h₂).coeff k).natDegree ≤ 2 * d + 2 := by
  simpa [diffBG, show (d + 1) + d + 1 = 2 * d + 2 by omega] using
    natDegree_plookupLHS_sub_plookupRHS_le f t (plookupGlueS h₁ h₂)

theorem toOuterMeasure_diffBG_beta_zero_le {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    {d : ℕ} {f : Fin (d + 1) → F} {t h₁ h₂ : Fin (d + 2) → F} (hne : diffBG f t h₁ h₂ ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {β : F | (diffBG f t h₁ h₂).map (evalRingHom β) = 0} ≤
      ((2 * d + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  let k := (diffBG f t h₁ h₂).natDegree
  have hk0 : (diffBG f t h₁ h₂).coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  refine PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq hk0
    ((diffBG_coeff_natDegree_le f t h₁ h₂).2 k) (by simp) fun β hβ => ?_
  have hc := congrArg (fun p : F[X] => p.coeff k) hβ
  simpa [coeff_map] using hc

theorem toOuterMeasure_diffBG_gamma_zero_le {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    {d : ℕ} {f : Fin (d + 1) → F} {t h₁ h₂ : Fin (d + 2) → F} (hne : diffBG f t h₁ h₂ ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {γ : F | (diffBG f t h₁ h₂).eval₂ (RingHom.id F[X]) (C γ) = 0} ≤
      ((2 * d + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  let P := diffBG f t h₁ h₂
  rw [PMF.toOuterMeasure_uniformOfFintype, div_eq_mul_inv]
  gcongr
  have hsub : (Finset.univ.filter (· ∈ {γ : F | P.eval₂ (RingHom.id F[X]) (C γ) = 0})).image
      (C : F → F[X]) ⊆ P.roots.toFinset := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨γ, hγ, rfl⟩
    refine Multiset.mem_toFinset.mpr ((mem_roots hne).mpr ?_)
    simpa only [IsRoot, Set.mem_ofPred_eq, eval₂_id] using (Finset.mem_filter.mp hγ).2
  have hcard : (Finset.univ.filter
      (· ∈ {γ : F | P.eval₂ (RingHom.id F[X]) (C γ) = 0})).card ≤ 2 * d + 2 := by
    rw [← Finset.card_image_of_injective _ C_injective]
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' P).trans (diffBG_coeff_natDegree_le f t h₁ h₂).1))
  exact_mod_cast hcard

theorem toOuterMeasure_diffBG_eval_beta_le {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    {d : ℕ} {f : Fin (d + 1) → F} {t h₁ h₂ : Fin (d + 2) → F} {β : F}
    (hne : (diffBG f t h₁ h₂).map (evalRingHom β) ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {γ : F | plookupEvalLHS f t β γ = plookupEvalRHS (plookupGlueS h₁ h₂) β γ} ≤
      ((2 * d + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  refine PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq hne
    (natDegree_map_le.trans (diffBG_coeff_natDegree_le f t h₁ h₂).1) (by simp) fun γ hγ => ?_
  simp only [Set.mem_ofPred_eq, eval_map, diffBG_eval₂] at hγ ⊢
  rw [eval_zero]
  exact sub_eq_zero.mpr hγ

theorem toOuterMeasure_diffBG_eval_gamma_le {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    {d : ℕ} {f : Fin (d + 1) → F} {t h₁ h₂ : Fin (d + 2) → F} {γ : F}
    (hne : (diffBG f t h₁ h₂).eval₂ (RingHom.id F[X]) (C γ) ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {β : F | plookupEvalLHS f t β γ = plookupEvalRHS (plookupGlueS h₁ h₂) β γ} ≤
      ((2 * d + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have hdeg : ((diffBG f t h₁ h₂).eval₂ (RingHom.id F[X]) (C γ)).natDegree ≤ 2 * d + 2 := by
    rw [eval₂_eq_sum]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k _ => ?_)
    dsimp only [Function.comp_def]
    rw [← map_pow]
    exact natDegree_mul_le.trans (by simpa using (diffBG_coeff_natDegree_le f t h₁ h₂).2 k)
  refine PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq hne hdeg (by simp) fun β hβ => ?_
  simp only [Set.mem_ofPred_eq, eval_diffBG_at_gamma] at hβ ⊢
  rw [eval_zero]
  exact sub_eq_zero.mpr hβ

end BivariateDiffBG

section Tensor4Slicing

/-- `4 × 3 × 3` polynomial/scalar tensor representing `(1, v, v², v³) ⊗ (1, β, β²) ⊗ (1, γ, γ²)`. -/
abbrev Tensor4 (R : Type*) := Fin 4 → Fin 3 → Fin 3 → R

/-- Collapse one coordinate of size `m` by evaluating at `x` into index `0`. -/
@[expose] def sliceVec {ι R : Type*} [CommRing R] {m : ℕ} (x : R) (g : ι → Fin m → R)
    (i : ι) (k : Fin m) : R :=
  if k.val = 0 then ∑ j : Fin m, g i j * x ^ j.val else 0

theorem toOuterMeasure_sliceVec_zero_le {ι F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    {m : ℕ} {g : ι → Fin m → F} (hg : g ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {x : F | sliceVec x g = 0} ≤
      ((m - 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  have hij : ∃ i j, g i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (funext fun i => funext fun j => h i j)
  obtain ⟨i, j, hij0⟩ := hij
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  let P : F[X] := ∑ k : Fin m, C (g i k) * X ^ k.val
  have hP0 : P ≠ 0 := fun h0 => by
    have hc : P.coeff j.val = g i j := by simp [P, coeff_C_mul, Fin.val_inj]
    have hz : P.coeff j.val = 0 := by rw [h0, coeff_zero]
    exact hij0 (hc.symm.trans hz)
  have hPdeg : P.natDegree ≤ m - 1 := by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k _ => ?_)
    exact natDegree_C_mul_X_pow_le (g i k) k.val |>.trans (Nat.le_sub_one_of_lt k.isLt)
  refine PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq hP0 hPdeg (by simp) fun x hx => ?_
  have he : sliceVec x g i ⟨0, hm⟩ = 0 := by
    simpa using congrFun (congrFun hx i) ⟨0, hm⟩
  change (evalRingHom x) (∑ k : Fin m, C (g i k) * X ^ k.val) = eval x 0
  rw [map_sum, eval_zero]
  simpa only [sliceVec, ↓reduceIte, coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X] using he

/-- Contract the `v` coordinate of `T : Tensor4 R` at scalar/polynomial `v`. -/
@[expose] def sliceV {R : Type*} [CommRing R] (v : R) (T : Tensor4 R) : Tensor4 R :=
  fun i a b => sliceVec v (fun (p : Fin 3 × Fin 3) j => T j p.1 p.2) (a, b) i

/-- Contract the `β` coordinate of `T : Tensor4 R` at scalar/polynomial `β`. -/
@[expose] def sliceB {R : Type*} [CommRing R] (β : R) (T : Tensor4 R) : Tensor4 R :=
  fun i a b => sliceVec β (fun (p : Fin 4 × Fin 3) j => T p.1 j p.2) (i, b) a

/-- Contract the `γ` coordinate of `T : Tensor4 R` at scalar/polynomial `γ`. -/
@[expose] def sliceG {R : Type*} [CommRing R] (γ : R) (T : Tensor4 R) : Tensor4 R :=
  fun i a b => sliceVec γ (fun (p : Fin 4 × Fin 3) j => T p.1 p.2 j) (i, a) b

theorem sliceV_zero {R : Type*} [CommRing R] (v : R) : sliceV v (0 : Tensor4 R) = 0 := by
  ext i a b
  simp [sliceV, sliceVec]

theorem sliceB_zero {R : Type*} [CommRing R] (β : R) : sliceB β (0 : Tensor4 R) = 0 := by
  ext i a b
  simp [sliceB, sliceVec]

theorem sliceG_zero {R : Type*} [CommRing R] (γ : R) : sliceG γ (0 : Tensor4 R) = 0 := by
  ext i a b
  simp [sliceG, sliceVec]

private theorem sliceVec_comm_entry {R : Type*} [CommRing R] {m n : ℕ} (x y : R)
    (f : Fin m → Fin n → R) (i : Fin m) (j : Fin n) :
    (if i.val = 0 then ∑ a : Fin m, (if j.val = 0 then ∑ b : Fin n, f a b * y ^ b.val else 0) *
        x ^ a.val else 0) =
      (if j.val = 0 then ∑ b : Fin n, (if i.val = 0 then ∑ a : Fin m, f a b * x ^ a.val else 0) *
        y ^ b.val else 0) := by
  split_ifs with hi hj
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp only [zero_mul, Finset.sum_const_zero]
  · simp only [zero_mul, Finset.sum_const_zero]
  · rfl

theorem sliceV_sliceB_comm {R : Type*} [CommRing R] (v β : R) (T : Tensor4 R) :
    sliceV v (sliceB β T) = sliceB β (sliceV v T) := by
  ext i a b
  exact sliceVec_comm_entry v β (fun j k => T j k b) i a

theorem sliceV_sliceG_comm {R : Type*} [CommRing R] (v γ : R) (T : Tensor4 R) :
    sliceV v (sliceG γ T) = sliceG γ (sliceV v T) := by
  ext i a b
  exact sliceVec_comm_entry v γ (fun j k => T j a k) i b

theorem sliceB_sliceG_comm {R : Type*} [CommRing R] (β γ : R) (T : Tensor4 R) :
    sliceB β (sliceG γ T) = sliceG γ (sliceB β T) := by
  ext i a b
  exact sliceVec_comm_entry β γ (fun j k => T i j k) a b

private theorem toOuterMeasure_slice_of_view {ι F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    {m : ℕ} {S : F → Prop} {g : ι → Fin m → F} (hg : g ≠ 0)
    (hS : ∀ x, S x → sliceVec x g = 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {x : F | S x} ≤
      ((m - 1 : ℕ) : ℝ≥0∞) / Fintype.card F :=
  ((PMF.uniformOfFintype F).toOuterMeasure.mono fun x hx => hS x hx).trans
    (toOuterMeasure_sliceVec_zero_le hg)

theorem toOuterMeasure_sliceV_zero_le {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    {T : Tensor4 F} (hT : T ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {v : F | sliceV v T = 0} ≤
      (3 : ℝ≥0∞) / Fintype.card F :=
  toOuterMeasure_slice_of_view (m := 4)
    (fun h0 => hT (funext fun j => funext fun a => funext fun b => congrFun (congrFun h0 (a, b)) j))
    fun _ hv => funext fun ⟨a, b⟩ => funext fun i => congrFun (congrFun (congrFun hv i) a) b

theorem toOuterMeasure_sliceB_zero_le {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    {T : Tensor4 F} (hT : T ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {β : F | sliceB β T = 0} ≤
      (2 : ℝ≥0∞) / Fintype.card F :=
  toOuterMeasure_slice_of_view (m := 3)
    (fun h0 => hT (funext fun i => funext fun j => funext fun b => congrFun (congrFun h0 (i, b)) j))
    fun _ hβ => funext fun ⟨i, b⟩ => funext fun a => congrFun (congrFun (congrFun hβ i) a) b

theorem toOuterMeasure_sliceG_zero_le {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    {T : Tensor4 F} (hT : T ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {γ : F | sliceG γ T = 0} ≤
      (2 : ℝ≥0∞) / Fintype.card F :=
  toOuterMeasure_slice_of_view (m := 3)
    (fun h0 => hT (funext fun i => funext fun a => funext fun j => congrFun (congrFun h0 (i, a)) j))
    fun _ hγ => funext fun ⟨i, a⟩ => funext fun b => congrFun (congrFun (congrFun hγ i) a) b

/-- Evaluate every entry of a polynomial tensor `T : Tensor4 F[X]` at `ζ : F`. -/
@[expose] def evalTensor {F : Type*} [CommRing F] (ζ : F) (T : Tensor4 F[X]) : Tensor4 F :=
  fun i a b => (T i a b).eval ζ

/-- Reduce every entry of `T : Tensor4 F[X]` modulo monic `V : F[X]`. -/
@[expose] noncomputable def modTensor {F : Type*} [Field F] (V : F[X]) (T : Tensor4 F[X]) :
    Tensor4 F[X] :=
  fun i a b => T i a b %ₘ V

theorem evalTensor_zero {F : Type*} [CommRing F] (ζ : F) :
    evalTensor ζ (0 : Tensor4 F[X]) = 0 := by
  ext i a b
  simp [evalTensor]

theorem modTensor_zero {F : Type*} [Field F] (V : F[X]) :
    modTensor V (0 : Tensor4 F[X]) = 0 := by
  ext i a b
  simp [modTensor, zero_modByMonic]

private theorem eval_sliceVec_C {ι F : Type*} [CommRing F] {m : ℕ} (ζ x : F)
    (g : ι → Fin m → F[X]) (i : ι) (k : Fin m) :
    (sliceVec (C x) g i k).eval ζ = sliceVec x (fun u j => (g u j).eval ζ) i k := by
  simp only [sliceVec]
  split_ifs
  · change (evalRingHom ζ) (∑ j : Fin m, g i j * C x ^ j.val) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [coe_evalRingHom, eval_mul, eval_pow, eval_C]
  · simp only [eval_zero]

theorem evalTensor_sliceV {F : Type*} [CommRing F] (ζ v : F) (T : Tensor4 F[X]) :
    evalTensor ζ (sliceV (C v) T) = sliceV v (evalTensor ζ T) :=
  funext fun i => funext fun a => funext fun b => eval_sliceVec_C ζ v _ (a, b) i

theorem evalTensor_sliceB {F : Type*} [CommRing F] (ζ β : F) (T : Tensor4 F[X]) :
    evalTensor ζ (sliceB (C β) T) = sliceB β (evalTensor ζ T) :=
  funext fun i => funext fun a => funext fun b => eval_sliceVec_C ζ β _ (i, b) a

theorem evalTensor_sliceG {F : Type*} [CommRing F] (ζ γ : F) (T : Tensor4 F[X]) :
    evalTensor ζ (sliceG (C γ) T) = sliceG γ (evalTensor ζ T) :=
  funext fun i => funext fun a => funext fun b => eval_sliceVec_C ζ γ _ (i, a) b

private theorem modTensor_sliceVec_sum {F : Type*} [Field F] {V : F[X]}
    {m : ℕ} (x : F) (g : Fin m → F[X]) :
    (∑ j : Fin m, g j * C x ^ j.val) %ₘ V = ∑ j : Fin m, (g j %ₘ V) * C x ^ j.val := by
  classical
  let s : Finset (Fin m) := Finset.univ
  change (∑ j ∈ s, g j * C x ^ j.val) %ₘ V = ∑ j ∈ s, (g j %ₘ V) * C x ^ j.val
  induction s using Finset.induction_on with
  | empty => simp [zero_modByMonic]
  | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, add_modByMonic, ih, ← map_pow,
        mul_comm (g j), ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul, mul_comm (C _), map_pow]

theorem modTensor_sliceV {F : Type*} [Field F] {V : F[X]} (hV : V.Monic)
    (v : F) (T : Tensor4 F[X]) :
    modTensor V (sliceV (C v) T) = sliceV (C v) (modTensor V T) := by
  have _ := hV
  funext i a b
  simp only [modTensor, sliceV, sliceVec]
  split_ifs
  · exact modTensor_sliceVec_sum v fun j => T j a b
  · exact zero_modByMonic V

theorem modTensor_sliceB {F : Type*} [Field F] {V : F[X]} (hV : V.Monic)
    (β : F) (T : Tensor4 F[X]) :
    modTensor V (sliceB (C β) T) = sliceB (C β) (modTensor V T) := by
  have _ := hV
  funext i a b
  simp only [modTensor, sliceB, sliceVec]
  split_ifs
  · exact modTensor_sliceVec_sum β fun j => T i j b
  · exact zero_modByMonic V

theorem modTensor_sliceG {F : Type*} [Field F] {V : F[X]} (hV : V.Monic)
    (γ : F) (T : Tensor4 F[X]) :
    modTensor V (sliceG (C γ) T) = sliceG (C γ) (modTensor V T) := by
  have _ := hV
  funext i a b
  simp only [modTensor, sliceG, sliceVec]
  split_ifs
  · exact modTensor_sliceVec_sum γ fun j => T i a j
  · exact zero_modByMonic V

private theorem toOuterMeasure_sliceVec_poly_zero_le {ι F : Type*} [CommRing F] [IsDomain F]
    [Fintype F] {m : ℕ} {S : F → Prop} {g : ι → Fin m → F[X]} (hg : g ≠ 0)
    (hS : ∀ x, S x → sliceVec (C x) g = 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {x : F | S x} ≤
      ((m - 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have hk : ∃ k, (fun u j => (g u j).coeff k) ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (funext fun u => funext fun j => by
      ext k
      exact congrFun (congrFun (h k) u) j)
  obtain ⟨k, hk0⟩ := hk
  refine toOuterMeasure_slice_of_view hk0 fun x hx => ?_
  ext u j
  have hc := congrArg (fun M : ι → Fin m → F[X] => (M u j).coeff k) (hS x hx)
  simp only [sliceVec, Pi.zero_apply, coeff_zero] at hc ⊢
  split_ifs with hj
  · simpa [hj, coeff_sum, ← map_pow, coeff_mul_C] using hc
  · rfl

theorem toOuterMeasure_sliceV_poly_zero_le {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    {T : Tensor4 F[X]} (hT : T ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {v : F | sliceV (C v) T = 0} ≤
      (3 : ℝ≥0∞) / Fintype.card F :=
  toOuterMeasure_sliceVec_poly_zero_le (m := 4)
    (fun h0 => hT (funext fun j => funext fun a => funext fun b => congrFun (congrFun h0 (a, b)) j))
    fun _ hv => funext fun ⟨a, b⟩ => funext fun i => congrFun (congrFun (congrFun hv i) a) b

theorem toOuterMeasure_sliceB_poly_zero_le {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    {T : Tensor4 F[X]} (hT : T ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {β : F | sliceB (C β) T = 0} ≤
      (2 : ℝ≥0∞) / Fintype.card F :=
  toOuterMeasure_sliceVec_poly_zero_le (m := 3)
    (fun h0 => hT (funext fun i => funext fun j => funext fun b => congrFun (congrFun h0 (i, b)) j))
    fun _ hβ => funext fun ⟨i, b⟩ => funext fun a => congrFun (congrFun (congrFun hβ i) a) b

theorem toOuterMeasure_sliceG_poly_zero_le {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    {T : Tensor4 F[X]} (hT : T ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {γ : F | sliceG (C γ) T = 0} ≤
      (2 : ℝ≥0∞) / Fintype.card F :=
  toOuterMeasure_sliceVec_poly_zero_le (m := 3)
    (fun h0 => hT (funext fun i => funext fun a => funext fun j => congrFun (congrFun h0 (i, a)) j))
    fun _ hγ => funext fun ⟨i, a⟩ => funext fun b => congrFun (congrFun (congrFun hγ i) a) b

theorem toOuterMeasure_evalTensor_zero_le {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    {T : Tensor4 F[X]} (hT : T ≠ 0) {M : ℕ} (hdeg : ∀ i a b, (T i a b).natDegree ≤ M) :
    (PMF.uniformOfFintype F).toOuterMeasure {ζ : F | evalTensor ζ T = 0} ≤
      (M : ℝ≥0∞) / Fintype.card F := by
  classical
  have hij : ∃ i a b, T i a b ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (funext fun i => funext fun a => funext fun b => h i a b)
  obtain ⟨i, a, b, hne⟩ := hij
  refine PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq hne (hdeg i a b) (by simp)
    fun ζ hζ => ?_
  have he := congrFun (congrFun (congrFun hζ i) a) b
  simpa [evalTensor] using he

private noncomputable def fsLinF {F : Type*} [CommRing F] (fP : F[X]) : Fin 2 → Fin 2 → F[X] :=
  ![![fP, 1], ![fP, 1]]

private noncomputable def fsLinPair {F : Type*} [CommRing F] (p q : F[X]) :
    Fin 2 → Fin 2 → F[X] :=
  ![![p, 1], ![q, 1]]

private def mul22 {R : Type*} [Semiring R] (A B : Fin 2 → Fin 2 → R) : Fin 3 → Fin 3 → R :=
  fun i j => ∑ a₀ : Fin 2, ∑ a₁ : Fin 2, ∑ b₀ : Fin 2, ∑ b₁ : Fin 2,
    if a₀.val + a₁.val = i.val ∧ b₀.val + b₁.val = j.val then A a₀ b₀ * B a₁ b₁ else 0

private def eval22 {R : Type*} [CommRing R] (β γ : R) (A : Fin 2 → Fin 2 → R) : R :=
  ∑ a : Fin 2, ∑ b : Fin 2, A a b * β ^ a.val * γ ^ b.val

private def eval33 {R : Type*} [CommRing R] (β γ : R) (M : Fin 3 → Fin 3 → R) : R :=
  ∑ i : Fin 3, ∑ j : Fin 3, M i j * β ^ i.val * γ ^ j.val

private theorem eval33_mul22 {R : Type*} [CommRing R] (β γ : R) (A B : Fin 2 → Fin 2 → R) :
    eval33 β γ (mul22 A B) = eval22 β γ A * eval22 β γ B := by
  simp only [eval33, eval22, mul22, Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- `Tensor4 F[X]` encoding `plookupAggPoly - qP * (X ^ (d + 2) - 1)` in `(v, β, γ)`. -/
noncomputable def aggSubTensor {F : Type*} [Field F] (d : ℕ) (ω : F)
    (fP tP h₁P h₂P zP qP : F[X]) : Tensor4 F[X] :=
  let sX : F[X] := C ω * X
  let numM := mul22 (fsLinF fP) (fsLinPair tP (tP.comp sX))
  let denM := mul22 (fsLinPair h₁P (h₁P.comp sX)) (fsLinPair h₂P (h₂P.comp sX))
  fun i a b =>
    match i with
    | 0 => if a.val = 0 ∧ b.val = 0 then
        Lagrange.basis Finset.univ (plookupNodes d ω) 0 * (zP - 1) - qP * (X ^ (d + 2) - 1)
      else 0
    | 1 => (X - C (ω ^ (d + 1))) * (zP * numM a b - zP.comp sX * denM a b)
    | 2 => if a.val = 0 ∧ b.val = 0 then
        Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) * (h₁P - h₂P.comp sX)
      else 0
    | 3 => if a.val = 0 ∧ b.val = 0 then
        Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) * (zP - 1)
      else 0

/-- Modulo `X ^ (d + 2) - 1` tensor encoding the subgroup IOP failure condition. -/
noncomputable def aggModTensor {F : Type*} [Field F] (d : ℕ) (ω : F)
    (fP tP h₁P h₂P zP : F[X]) : Tensor4 F[X] :=
  modTensor (X ^ (d + 2) - 1) (aggSubTensor d ω fP tP h₁P h₂P zP 0)

theorem modTensor_aggSubTensor {F : Type*} [Field F] (d : ℕ) (ω : F)
    (fP tP h₁P h₂P zP qP : F[X]) :
    modTensor (X ^ (d + 2) - 1) (aggSubTensor d ω fP tP h₁P h₂P zP qP) =
      aggModTensor d ω fP tP h₁P h₂P zP := by
  funext i a b
  have hmon : (X ^ (d + 2) - (1 : F[X])).Monic := by
    rw [← C_1]
    exact monic_X_pow_sub_C 1 (by omega)
  fin_cases i
  · simp only [aggModTensor, modTensor, aggSubTensor]
    split_ifs
    · rw [sub_modByMonic, (modByMonic_eq_zero_iff_dvd hmon).mpr (dvd_mul_left _ _), sub_zero,
        zero_mul, sub_zero]
    · simp only [zero_modByMonic]
  · rfl
  · rfl
  · rfl

private theorem sliceBG_aggSubTensor_row0 {F : Type*} [Field F] (d : ℕ) (ω β γ : F)
    (fP tP h₁P h₂P zP qP : F[X]) :
    sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP qP)) 0 0 0 =
      Lagrange.basis Finset.univ (plookupNodes d ω) 0 * (zP - 1) - qP * (X ^ (d + 2) - 1) := by
  simp [sliceB, sliceG, sliceVec, aggSubTensor, Fin.sum_univ_three]

private theorem sliceBG_aggSubTensor_row1 {F : Type*} [Field F] (d : ℕ) (ω β γ : F)
    (fP tP h₁P h₂P zP qP : F[X]) :
    sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP qP)) 1 0 0 =
      (X - C (ω ^ (d + 1))) *
        (zP * C (1 + β) * (C γ + fP) *
            (C (γ * (1 + β)) + tP + C β * tP.comp (C ω * X)) -
          zP.comp (C ω * X) *
            (C (γ * (1 + β)) + h₁P + C β * h₁P.comp (C ω * X)) *
            (C (γ * (1 + β)) + h₂P + C β * h₂P.comp (C ω * X))) := by
  have h1 : sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP qP)) 1 0 0 =
      (X - C (ω ^ (d + 1))) *
        (zP * eval33 (C β) (C γ) (mul22 (fsLinF fP) (fsLinPair tP (tP.comp (C ω * X)))) -
          zP.comp (C ω * X) * eval33 (C β) (C γ)
            (mul22 (fsLinPair h₁P (h₁P.comp (C ω * X))) (fsLinPair h₂P (h₂P.comp (C ω * X))))) := by
    simp only [sliceB, sliceG, sliceVec, aggSubTensor, Fin.val_zero, ↓reduceIte, eval33,
      Fin.sum_univ_three, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
    ring
  rw [h1, eval33_mul22, eval33_mul22]
  have hf : eval22 (C β) (C γ) (fsLinF fP) = C (1 + β) * (C γ + fP) := by
    simp only [eval22, fsLinF, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      map_add, map_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hp : ∀ p r : F[X], eval22 (C β) (C γ) (fsLinPair p r) =
      C (γ * (1 + β)) + p + C β * r := fun p r => by
    simp only [eval22, fsLinPair, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      map_mul, map_add, map_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hf, hp, hp, hp]
  ring

private theorem sliceBG_aggSubTensor_row2 {F : Type*} [Field F] (d : ℕ) (ω β γ : F)
    (fP tP h₁P h₂P zP qP : F[X]) :
    sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP qP)) 2 0 0 =
      Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) *
        (h₁P - h₂P.comp (C ω * X)) := by
  simp [sliceB, sliceG, sliceVec, aggSubTensor, Fin.sum_univ_three]

private theorem sliceBG_aggSubTensor_row3 {F : Type*} [Field F] (d : ℕ) (ω β γ : F)
    (fP tP h₁P h₂P zP qP : F[X]) :
    sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP qP)) 3 0 0 =
      Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) * (zP - 1) := by
  simp [sliceB, sliceG, sliceVec, aggSubTensor, Fin.sum_univ_three]

theorem natDegree_aggSubTensor_le {F : Type*} [Field F] {d D : ℕ} (ω : F) (hD : d + 1 ≤ D)
    {fP tP h₁P h₂P zP qP : F[X]} (hf : fP.natDegree ≤ D) (ht : tP.natDegree ≤ D)
    (hh₁ : h₁P.natDegree ≤ D) (hh₂ : h₂P.natDegree ≤ D) (hz : zP.natDegree ≤ D)
    (hq : qP.natDegree + (d + 2) ≤ 3 * D + 1) (i : Fin 4) (a b : Fin 3) :
    (aggSubTensor d ω fP tP h₁P h₂P zP qP i a b).natDegree ≤ 3 * D + 1 := by
  have hx1 : (C ω * X : F[X]).natDegree ≤ 1 := by nat_degree
  have hcomp : ∀ p : F[X], p.natDegree ≤ D → (p.comp (C ω * X)).natDegree ≤ D := fun p hp =>
    natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hx1).trans (by simp [hp]))
  have hbas : ∀ k : Fin (d + 2),
      (Lagrange.basis Finset.univ (plookupNodes d ω) k).natDegree ≤ D := fun k => by
    rw [show plookupNodes d ω = PolynomialIOP.subgroupNodes (d + 2) ω from
      funext (plookupNodes_apply d ω)]
    exact (PolynomialIOP.natDegree_subgroupBasis_le ω k).trans (by omega)
  have hmul : ∀ A B : Fin 2 → Fin 2 → F[X], (∀ u v, (A u v).natDegree ≤ D) →
      (∀ u v, (B u v).natDegree ≤ D) → (mul22 A B a b).natDegree ≤ 2 * D := fun A B hA hB => by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun a₀ _ =>
      (natDegree_sum_le _ _).trans (Finset.sup_le fun a₁ _ =>
      (natDegree_sum_le _ _).trans (Finset.sup_le fun b₀ _ =>
      (natDegree_sum_le _ _).trans (Finset.sup_le fun b₁ _ => ?_))))
    dsimp only [Function.comp_def]
    split_ifs
    · have := hA a₀ b₀
      have := hB a₁ b₁
      nat_degree
    · simp
  have h22f : ∀ u v, (fsLinF fP u v).natDegree ≤ D := fun u v => by
    rcases u with ⟨_ | _, _⟩ <;> rcases v with ⟨_ | _, _⟩ <;> simp [fsLinF, hf]
  have h22p : ∀ p q : F[X], p.natDegree ≤ D → q.natDegree ≤ D →
      ∀ u v, (fsLinPair p q u v).natDegree ≤ D := fun p q hp' hq' u v => by
    rcases u with ⟨_ | _, _⟩ <;> rcases v with ⟨_ | _, _⟩ <;> simp [fsLinPair, hp', hq']
  have h0 := hbas 0
  have hL := hbas (Fin.last (d + 1))
  have hh₂' := hcomp h₂P hh₂
  have hz' := hcomp zP hz
  fin_cases i
  · dsimp only [aggSubTensor]
    split_ifs
    · nat_degree
    · simp
  · dsimp only [aggSubTensor]
    have := hmul _ _ h22f (h22p _ _ ht (hcomp tP ht))
    have := hmul _ _ (h22p _ _ hh₁ (hcomp h₁P hh₁)) (h22p _ _ hh₂ hh₂')
    nat_degree
  · dsimp only [aggSubTensor]
    split_ifs
    · nat_degree
    · simp
  · dsimp only [aggSubTensor]
    split_ifs
    · nat_degree
    · simp

theorem natDegree_slice_le {F : Type*} [CommRing F] {T : Tensor4 F[X]} {M : ℕ}
    (hM : ∀ i a b, (T i a b).natDegree ≤ M) :
    (∀ v i a b, (sliceV (C v) T i a b).natDegree ≤ M) ∧
    (∀ β i a b, (sliceB (C β) T i a b).natDegree ≤ M) ∧
    (∀ γ i a b, (sliceG (C γ) T i a b).natDegree ≤ M) := by
  have hs : ∀ {m : ℕ} (x : F) (g : Fin m → F[X]), (∀ j, (g j).natDegree ≤ M) →
      (∑ j : Fin m, g j * C x ^ j.val).natDegree ≤ M := fun x g hg =>
    (natDegree_sum_le _ _).trans (Finset.sup_le fun j _ =>
      natDegree_mul_le.trans (by simpa [← map_pow] using hg j))
  refine ⟨fun v i a b => ?_, fun β i a b => ?_, fun γ i a b => ?_⟩
  · dsimp only [sliceV, sliceVec]
    split_ifs
    · exact hs _ _ fun j => hM _ _ _
    · simp
  · dsimp only [sliceB, sliceVec]
    split_ifs
    · exact hs _ _ fun j => hM _ _ _
    · simp
  · dsimp only [sliceG, sliceVec]
    split_ifs
    · exact hs _ _ fun j => hM _ _ _
    · simp

theorem evalTensor_slice_aggSubTensor {F : Type*} [Field F] (d : ℕ) (ω β γ v ζ : F)
    (fP tP h₁P h₂P zP qP : F[X]) :
    (plookupAggPoly d ω β γ v fP tP h₁P h₂P zP).eval ζ - qP.eval ζ * (ζ ^ (d + 2) - 1) =
      evalTensor ζ (sliceV (C v) (sliceB (C β) (sliceG (C γ)
        (aggSubTensor d ω fP tP h₁P h₂P zP qP)))) 0 0 0 := by
  have h1e := congrArg (eval ζ) (sliceBG_aggSubTensor_row1 d ω β γ fP tP h₁P h₂P zP qP)
  rw [eval_plookupAggPoly]
  have hv1 : (1 : Fin 4).val = 1 := rfl
  have hv3 : (3 : Fin 4).val = 3 := rfl
  simp only [evalTensor, sliceV, sliceVec, Fin.val_zero, ↓reduceIte, Fin.sum_univ_four,
    hv1, Fin.val_two, hv3, pow_zero, mul_one,
    sliceBG_aggSubTensor_row0, sliceBG_aggSubTensor_row2, sliceBG_aggSubTensor_row3,
    eval_add, eval_mul, eval_pow, eval_C]
  rw [h1e]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_comp]
  ring

private theorem evalEq_of_sliceBG_aggModTensor_eq_zero {F : Type*} [Field F] {d : ℕ}
    {ω : F} (hω : IsPrimitiveRoot ω (d + 2)) {fP tP h₁P h₂P zP : F[X]} {β γ : F}
    (h0 : sliceB (C β) (sliceG (C γ) (aggModTensor d ω fP tP h₁P h₂P zP)) = 0) :
    plookupEvalLHS (fun i : Fin (d + 1) => fP.eval (ω ^ i.val))
      (fun k : Fin (d + 2) => tP.eval (ω ^ k.val)) β γ =
      plookupEvalRHS (plookupGlueS (d := d) (fun k => h₁P.eval (ω ^ k.val))
        (fun k => h₂P.eval (ω ^ k.val))) β γ := by
  have hmon : (X ^ (d + 2) - (1 : F[X])).Monic := by
    rw [← C_1]
    exact monic_X_pow_sub_C 1 (by omega)
  unfold aggModTensor at h0
  rw [← modTensor_sliceG hmon, ← modTensor_sliceB hmon] at h0
  have hdvd : ∀ i : Fin 4,
      X ^ (d + 2) - 1 ∣ sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP 0)) i 0 0 :=
    fun i => (modByMonic_eq_zero_iff_dvd hmon).mp (congrFun (congrFun (congrFun h0 i) 0) 0)
  refine plookupIOP_evalEq_of_subgroupCheck (zPoly := zP) hω
    (plookupSubgroupCheck_of_dvd ?_ ?_ ?_ ?_)
  · simpa [sliceBG_aggSubTensor_row0] using hdvd 0
  · simpa [sliceBG_aggSubTensor_row1] using hdvd 1
  · simpa [sliceBG_aggSubTensor_row2] using hdvd 2
  · simpa [sliceBG_aggSubTensor_row3] using hdvd 3

private theorem exists_notMem_of_toOuterMeasure_lt_one {F : Type*} [Fintype F] [Nonempty F]
    {S : Set F} (h : (PMF.uniformOfFintype F).toOuterMeasure S < 1) : ∃ x : F, x ∉ S := by
  by_contra hAll
  push Not at hAll
  have hS : S = Set.univ := Set.eq_univ_iff_forall.mpr hAll
  have h1 : (PMF.uniformOfFintype F).toOuterMeasure S = 1 := by
    rw [hS, PMF.toOuterMeasure_uniformOfFintype]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  rw [h1] at h
  exact lt_irrefl 1 h

theorem aggModTensor_slice_ne_zero {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hcard : 2 * d + 2 < Fintype.card F) {ω : F} (hω : IsPrimitiveRoot ω (d + 2))
    {fP tP h₁P h₂P zP : F[X]}
    (hviol : ∃ i : Fin (d + 1),
      fP.eval (ω ^ i.val) ∉ Set.range fun k : Fin (d + 2) => tP.eval (ω ^ k.val)) :
    let T := aggModTensor d ω fP tP h₁P h₂P zP
    let fV : Fin (d + 1) → F := fun i => fP.eval (ω ^ i.val)
    let tV : Fin (d + 2) → F := fun k => tP.eval (ω ^ k.val)
    let h₁V : Fin (d + 2) → F := fun k => h₁P.eval (ω ^ k.val)
    let h₂V : Fin (d + 2) → F := fun k => h₂P.eval (ω ^ k.val)
    T ≠ 0 ∧
      (∀ β, (diffBG fV tV h₁V h₂V).map (evalRingHom β) ≠ 0 → sliceB (C β) T ≠ 0) ∧
      (∀ γ, (diffBG fV tV h₁V h₂V).eval₂ (RingHom.id _) (C γ) ≠ 0 → sliceG (C γ) T ≠ 0) ∧
      (∀ β γ, plookupEvalLHS fV tV β γ ≠ plookupEvalRHS (plookupGlueS h₁V h₂V) β γ →
        sliceB (C β) (sliceG (C γ) T) ≠ 0) := by
  intro T fV tV h₁V h₂V
  have hne : diffBG fV tV h₁V h₂V ≠ 0 := diffBG_ne_zero hviol h₁V h₂V
  have hlt : ((2 * d + 2 : ℕ) : ℝ≥0∞) / Fintype.card F < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact Nat.cast_lt.mpr hcard
  have hBG : ∀ β γ, plookupEvalLHS fV tV β γ ≠ plookupEvalRHS (plookupGlueS h₁V h₂V) β γ →
      sliceB (C β) (sliceG (C γ) T) ≠ 0 := fun β γ hneq h0 =>
    hneq (evalEq_of_sliceBG_aggModTensor_eq_zero hω h0)
  have hB : ∀ β, (diffBG fV tV h₁V h₂V).map (evalRingHom β) ≠ 0 → sliceB (C β) T ≠ 0 :=
    fun β hb h0 => by
      obtain ⟨γ, hγ⟩ := exists_notMem_of_toOuterMeasure_lt_one
        ((toOuterMeasure_diffBG_eval_beta_le hb).trans_lt hlt)
      exact hBG β γ hγ (by rw [sliceB_sliceG_comm, h0, sliceG_zero])
  have hG : ∀ γ, (diffBG fV tV h₁V h₂V).eval₂ (RingHom.id _) (C γ) ≠ 0 →
      sliceG (C γ) T ≠ 0 := fun γ hg h0 => by
    obtain ⟨β, hβ⟩ := exists_notMem_of_toOuterMeasure_lt_one
      ((toOuterMeasure_diffBG_eval_gamma_le hg).trans_lt hlt)
    exact hBG β γ hβ (by rw [h0, sliceB_zero])
  have hT : T ≠ 0 := fun h0 => by
    obtain ⟨β, hβ⟩ := exists_notMem_of_toOuterMeasure_lt_one
      ((toOuterMeasure_diffBG_beta_zero_le hne).trans_lt hlt)
    exact hB β hβ (by rw [h0, sliceB_zero])
  exact ⟨hT, hB, hG, hBG⟩

end Tensor4Slicing

end Cslib.Crypto.Protocols.Plookup
