/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.EisensteinCollision
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.ReedSolomonDual
import CslibFrontier.Foundations.Data.Finset.OffDiag
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import Mathlib.Algebra.Order.Chebyshev

/-!
# Super-Linear Exception Sets for Reed–Solomon Codes at Half the Minimum Distance

Establishes Theorem 9 (`rs_quadratic_badSet_at_halfDist`): at the exact unique-decoding boundary
`e = d / 2` for canonical Reed–Solomon codes `Cslib.Code.reedSolomon α (N - 5)` of minimum
distance `d = 6` over prime fields `ZMod p` [ReedSolomon1960],
[BenSassonCarmonIshaiKoppartySaraf2020], there exist words `u₀, u₁` whose joint correlated distance
to the code is at least `4` while the affine line `u₀ + β · u₁` falls within Hamming distance
`3 = d / 2` of the code on a set `S` of cardinality `Ω(N² / log² N)`.

The proof pairs explicit Lagrange syndrome basis vectors (`u₀` at degree `2`, `u₁` at degree `4`)
with weight-3 Euler–Lagrange error vectors supported on zero-sum triples `(a, b, -(a + b))`
indexed by `1 ≤ a < b ≤ K`, and applies Cauchy–Schwarz together with the Eisenstein-norm
collision bound `eisenstein_collision_bound` to lower-bound `|S|`.

## Main results

* `Cslib.Code.LinearCodeIOPP.rs_quadratic_badSet_at_halfDist`: explicit family of Reed–Solomon
  codes of exact minimum distance `6` admitting affine lines with correlated distance `≥ 4` and
  `Ω(K² / log² K)` exceptions at Hamming distance `≤ 3`.

## References

* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Sum of a function supported on three pairwise distinct indices `{i₁, i₂, i₃}`. -/
private lemma sum_triple_support {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (f : ι → M) (hzero : ∀ i, i ≠ i₁ → i ≠ i₂ → i ≠ i₃ → f i = 0) :
    ∑ i : ι, f i = f i₁ + f i₂ + f i₃ := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂, i₃} : Finset ι))]
  · have hn1 : i₁ ∉ ({i₂, i₃} : Finset ι) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, h12, h13, or_self, not_false_eq_true]
    have hn2 : i₂ ∉ ({i₃} : Finset ι) := by
      simp only [Finset.mem_singleton, h23, not_false_eq_true]
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton, add_assoc]
  · intro i _ hi
    exact hzero i (fun h => hi (h ▸ Finset.mem_insert_self _ _))
      (fun h => hi (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      (fun h => hi (h ▸ Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))

/-- Cauchy–Schwarz image-size lower bound in terms of the collision count of `f` on `P`:
`|P|² ≤ |f(P)| * |{(p₁, p₂) ∈ P × P | f p₁ = f p₂}|`. -/
private lemma card_sq_le_card_image_mul_card_collisions {α β : Type*} [DecidableEq β]
    (P : Finset α) (f : α → β) :
    (P.card : ℝ) ^ 2 ≤
      ((P.image f).card : ℝ) * (((P ×ˢ P).filter (fun q => f q.1 = f q.2)).card : ℝ) := by
  classical
  have hP_sum : P.card = ∑ v ∈ P.image f, (P.filter (fun p => f p = v)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ hp => Finset.mem_image_of_mem f hp)
  have hColl_eq :
      ((P ×ˢ P).filter (fun q => f q.1 = f q.2)).card =
        ∑ v ∈ P.image f, (P.filter (fun p => f p = v)).card ^ 2 := by
    have hbij : ((P ×ˢ P).filter (fun q => f q.1 = f q.2)).card =
        ((P.image f).sigma (fun v =>
          (P.filter (fun p => f p = v)) ×ˢ (P.filter (fun p => f p = v)))).card := by
      refine Finset.card_bij (fun q _ => ⟨f q.1, q⟩) ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hpr, hfeq⟩
        rcases Finset.mem_product.mp hpr with ⟨h1, h2⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem f h1,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1, rfl⟩,
            Finset.mem_filter.mpr ⟨h2, hfeq.symm⟩⟩⟩
      · intro _ _ _ _ h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
      · rintro ⟨v, ⟨p₁, p₂⟩⟩ h
        rcases Finset.mem_sigma.mp h with ⟨_, hpr⟩
        rcases Finset.mem_product.mp hpr with ⟨h1, h2⟩
        rcases Finset.mem_filter.mp h1 with ⟨hp1, hf1⟩
        rcases Finset.mem_filter.mp h2 with ⟨hp2, hf2⟩
        exact ⟨(p₁, p₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, hf1.trans hf2.symm⟩,
          by rw [hf1]⟩
    rw [hbij, Finset.card_sigma]
    refine Finset.sum_congr rfl (fun _ _ => by rw [Finset.card_product, sq])
  have hCS := sq_sum_le_card_mul_sum_sq (s := P.image f)
    (f := fun v => ((P.filter (fun p => f p = v)).card : ℝ))
  have h1 : (∑ v ∈ P.image f, ((P.filter (fun p => f p = v)).card : ℝ)) = (P.card : ℝ) := by
    exact_mod_cast hP_sum.symm
  have h2 : (∑ v ∈ P.image f, ((P.filter (fun p => f p = v)).card : ℝ) ^ 2) =
      (((P ×ˢ P).filter (fun q => f q.1 = f q.2)).card : ℝ) := by
    exact_mod_cast hColl_eq.symm
  rwa [h1, h2] at hCS

/-- Injectivity of the centered evaluation grid `i ↦ (i - 2 K : ZMod p)` whenever `4 K + 1 < p`. -/
private lemma zmod_centered_grid_inj {K p : ℕ} (hp : 4 * K + 1 < p) :
    Function.Injective (fun i : Fin (4 * K + 1) => (((i : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p)) := by
  intro i j hij
  have hsub : ((((i.val : ℤ) - (j.val : ℤ)) : ℤ) : ZMod p) = 0 := by
    have h1 : (((i.val : ℤ) : ZMod p) - ((2 * K : ℤ) : ZMod p)) =
        (((j.val : ℤ) : ZMod p) - ((2 * K : ℤ) : ZMod p)) := by
      simpa only [Int.cast_sub] using hij
    rw [Int.cast_sub]
    linear_combination h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
  have habs : |(i.val : ℤ) - (j.val : ℤ)| < (p : ℤ) := by
    rw [abs_lt]
    omega
  have h0 : (i.val : ℤ) - (j.val : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hsub habs
  exact Fin.ext (by omega)

/-- Existence of a dual syndrome basis vector `u_s` with weighted power-sum syndromes `δ_{s, m}`
for `m < 5`, constructed from Lagrange basis polynomials on the first `5` coordinates. -/
private lemma rs_syndrome_basis_exists {F : Type*} [Field F] {N : ℕ} (hN : 5 ≤ N)
    {α w : Fin N → F} (hα : Function.Injective α) (hw : ∀ i, w i ≠ 0) (s : Fin 5) :
    ∃ u_s : Fin N → F,
      ∀ m : Fin 5, ∑ i : Fin N, u_s i * w i * (α i) ^ (m : ℕ) = if s = m then 1 else 0 := by
  let R5 : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.val < 5)
  have hR5_card : R5.card = 5 := by
    have hbij : R5.card = (Finset.univ : Finset (Fin 5)).card :=
      Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).right⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  refine ⟨fun i => if i ∈ R5 then (w i)⁻¹ * (Lagrange.basis R5 α i).coeff (s : ℕ) else 0,
    fun m => ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ R5)]
  · calc ∑ i ∈ R5, (if i ∈ R5 then (w i)⁻¹ * (Lagrange.basis R5 α i).coeff (s : ℕ) else 0) *
            w i * (α i) ^ (m : ℕ)
        = ∑ i ∈ R5, (Lagrange.basis R5 α i).coeff (s : ℕ) * (α i) ^ (m : ℕ) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          simp only [hi, ↓reduceIte]
          have hw0 := hw i
          field_simp [hw0]
      _ = if s = m then 1 else 0 := by
          have h := Lagrange.coeff_eq_sum_coeff_basis_smul_eval (R := F) (s := R5) (v := α)
            hα.injOn (q := Polynomial.X ^ (m : ℕ))
            (lt_of_le_of_lt (Polynomial.natDegree_X_pow_le _) (hR5_card.symm ▸ m.isLt)) (s : ℕ)
          simpa only [Polynomial.coeff_X_pow, Polynomial.eval_pow, Polynomial.eval_X,
            Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, Fin.ext_iff] using h.symm
  · intro i _ hi
    simp only [hi, ↓reduceIte, zero_mul]

/-- Any word `u₁` whose weighted degree-`m` syndromes (`m < 5`) equal `δ_{4, m}` lies at Hamming
distance at least `4` from `reedSolomon α (N - 5)`. -/
private lemma rs_syndrome_dist_ge_four {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (hN : 5 ≤ N) {α : Fin N → F} (hα : Function.Injective α)
    (u₁ : Fin N → F)
    (hu₁ : ∀ m : Fin 5,
      ∑ i : Fin N, u₁ i * (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹ * (α i) ^ (m : ℕ) =
        if (⟨4, by omega⟩ : Fin 5) = m then 1 else 0)
    (v₁ : Fin N → F) (hv₁ : v₁ ∈ reedSolomon α (N - 5)) :
    4 ≤ hammingDist u₁ v₁ := by
  let w : Fin N → F := fun i => (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹
  have hmem := (mem_reedSolomon_iff_orthog (k := N - 5) (by omega) hα v₁).mp hv₁
  by_contra hlt
  push Not at hlt
  let z := u₁ - v₁
  let E := Finset.univ.filter (fun i : Fin N => z i ≠ 0)
  have hE_le : E.card ≤ 3 := by
    have hEq : E = Finset.univ.filter (fun i : Fin N => u₁ i ≠ v₁ i) := by
      ext i
      simp only [E, z, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, sub_ne_zero]
    rw [hEq]
    change hammingDist u₁ v₁ ≤ 3
    omega
  have hz_syn : ∀ m : Fin 5,
      ∑ i : Fin N, (z i * w i) * (α i) ^ (m : ℕ) =
        if (⟨4, by omega⟩ : Fin 5) = m then 1 else 0 := by
    intro m
    simp only [z, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hu₁ m, hmem ⟨m.val, by omega⟩, sub_zero]
  let Q : Polynomial F := ∏ j ∈ E, (Polynomial.X - Polynomial.C (α j))
  let P : Polynomial F := Polynomial.X ^ (4 - E.card) * Q
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic E _ (fun j _ => Polynomial.monic_X_sub_C (α j))
  have hQ_deg : Q.natDegree = E.card := by
    rw [Polynomial.natDegree_prod_of_monic E _ (fun j _ => Polynomial.monic_X_sub_C (α j))]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hP_monic : P.Monic := (Polynomial.monic_X_pow (4 - E.card)).mul hQ_monic
  have hP_deg : P.natDegree = 4 := by
    rw [(Polynomial.monic_X_pow (4 - E.card)).natDegree_mul hQ_monic, Polynomial.natDegree_X_pow,
      hQ_deg]
    omega
  have hsum0 : ∑ i : Fin N, (z i * w i) * P.eval (α i) = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hiE : i ∈ E
    · have hQi : Q.eval (α i) = 0 := by
        simp only [Q, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hiE
          (by simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])
      simp only [P, Polynomial.eval_mul, hQi, mul_zero]
    · have hzi : z i = 0 := by
        by_contra hnz
        exact hiE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      rw [hzi, zero_mul, zero_mul]
  have hsum1 : ∑ i : Fin N, (z i * w i) * P.eval (α i) = 1 := by
    rw [sum_mul_poly_eval_eq_sum_coeff (k := 5) (fun i => z i * w i) α P (by omega)]
    calc ∑ m : Fin 5, P.coeff (m : ℕ) * ∑ i : Fin N, (z i * w i) * (α i) ^ (m : ℕ)
        = ∑ m : Fin 5, P.coeff (m : ℕ) * (if (⟨4, by omega⟩ : Fin 5) = m then 1 else 0) :=
          Finset.sum_congr rfl (fun m _ => by rw [hz_syn m])
      _ = P.coeff 4 := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = 1 := by
          rw [← hP_deg]
          exact hP_monic.coeff_natDegree
  exact one_ne_zero (hsum1.symm.trans hsum0)

/-- Euler–Lagrange 3-point divided-difference power moments for pairwise distinct `x₁, x₂, x₃`
summing to `0` (`x₃ = -(x₁ + x₂)`): the degree `0, 1, 2, 3, 4` moments equal
`0, 0, 1, 0, x₁² + x₁ x₂ + x₂²`. -/
private lemma eulerLagrange_triple_moments {F : Type*} [Field F] {x₁ x₂ x₃ : F}
    (h12 : x₁ - x₂ ≠ 0) (h13 : x₁ - x₃ ≠ 0) (h23 : x₂ - x₃ ≠ 0)
    (hsum_zero : x₁ + x₂ + x₃ = 0) :
    let z₁ : F := ((x₁ - x₂) * (x₁ - x₃))⁻¹
    let z₂ : F := ((x₂ - x₁) * (x₂ - x₃))⁻¹
    let z₃ : F := ((x₃ - x₁) * (x₃ - x₂))⁻¹
    (z₁ + z₂ + z₃ = 0) ∧
    (z₁ * x₁ + z₂ * x₂ + z₃ * x₃ = 0) ∧
    (z₁ * x₁ ^ 2 + z₂ * x₂ ^ 2 + z₃ * x₃ ^ 2 = 1) ∧
    (z₁ * x₁ ^ 3 + z₂ * x₂ ^ 3 + z₃ * x₃ ^ 3 = 0) ∧
    (z₁ * x₁ ^ 4 + z₂ * x₂ ^ 4 + z₃ * x₃ ^ 4 = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) := by
  intro z₁ z₂ z₃
  have h21 : x₂ - x₁ ≠ 0 := fun h => h12 (by linear_combination -h)
  have h31 : x₃ - x₁ ≠ 0 := fun h => h13 (by linear_combination -h)
  have h32 : x₃ - x₂ ≠ 0 := fun h => h23 (by linear_combination -h)
  have hx3 : x₃ = -(x₁ + x₂) := by linear_combination hsum_zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [z₁, z₂, z₃]
    field_simp [h12, h13, h23, h21, h31, h32]
    ring
  · simp only [z₁, z₂, z₃]
    field_simp [h12, h13, h23, h21, h31, h32]
    ring
  · simp only [z₁, z₂, z₃]
    field_simp [h12, h13, h23, h21, h31, h32]
    ring
  · have hfact : z₁ * x₁ ^ 3 + z₂ * x₂ ^ 3 + z₃ * x₃ ^ 3 = x₁ + x₂ + x₃ := by
      simp only [z₁, z₂, z₃]
      field_simp [h12, h13, h23, h21, h31, h32]
      ring
    rw [hfact, hsum_zero]
  · have hfact : z₁ * x₁ ^ 4 + z₂ * x₂ ^ 4 + z₃ * x₃ ^ 4 =
        (x₁ + x₂ + x₃) ^ 2 - (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) := by
      simp only [z₁, z₂, z₃]
      field_simp [h12, h13, h23, h21, h31, h32]
      ring
    rw [hfact, hx3]
    ring

/-- Indexed `Fin 5` form of `eulerLagrange_triple_moments`: the three Lagrange weights on a
zero-sum triple `(x₁, x₂, x₃)` yield exact moments `0, 0, 1, 0, x₁² + x₁ x₂ + x₂²`. -/
private lemma eulerLagrange_triple_moment_fin5 {F : Type*} [Field F] {x₁ x₂ x₃ : F}
    (h12 : x₁ - x₂ ≠ 0) (h13 : x₁ - x₃ ≠ 0) (h23 : x₂ - x₃ ≠ 0) (hsum : x₁ + x₂ + x₃ = 0)
    (m : Fin 5) :
    ((x₁ - x₂) * (x₁ - x₃))⁻¹ * x₁ ^ (m : ℕ) + ((x₂ - x₁) * (x₂ - x₃))⁻¹ * x₂ ^ (m : ℕ) +
      ((x₃ - x₁) * (x₃ - x₂))⁻¹ * x₃ ^ (m : ℕ) =
      (if (⟨2, by omega⟩ : Fin 5) = m then (1 : F) else 0) +
        (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) * (if (⟨4, by omega⟩ : Fin 5) = m then (1 : F) else 0) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := eulerLagrange_triple_moments h12 h13 h23 hsum
  fin_cases m
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    simpa only [Fin.zero_eta, Fin.isValue, Fin.val_zero, pow_zero, mul_one, mul_zero, add_zero]
      using h0
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    simpa only [Fin.mk_one, Fin.isValue, Fin.val_one, pow_one, mul_zero, add_zero] using h1
  · rw [ite_eq_left (by decide), ite_eq_right (by decide)]
    simpa only [Fin.reduceFinMk, Fin.isValue, Fin.val_two, mul_zero, add_zero] using h2
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    simpa only [Fin.reduceFinMk, Fin.isValue, Fin.val_mk, mul_zero, add_zero] using h3
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    simpa only [Fin.reduceFinMk, Fin.isValue, Fin.val_mk, zero_add, mul_one] using h4

/-- For each ordered pair `1 ≤ a < b ≤ K`, the affine-line point `u₀ + (a² + a b + b²) · u₁` lies
within Hamming distance `3` of `reedSolomon α (N - 5)` via the 3-point Euler–Lagrange error vector
supported on `{2 K + a, 2 K + b, 2 K - (a + b)}`. -/
private lemma rs_triple_close_of_pair {K p : ℕ} [Fact (Nat.Prime p)]
    {u₀ u₁ : Fin (4 * K + 1) → ZMod p}
    (hα_inj : Function.Injective (fun i : Fin (4 * K + 1) =>
      (((i : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p)))
    (hu₀ : ∀ m : Fin 5,
      ∑ i : Fin (4 * K + 1), u₀ i *
        (∏ j ∈ Finset.univ.erase i,
          ((((i : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p) - (((j : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p)))⁻¹ *
        ((((i : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p)) ^ (m : ℕ) =
        if (⟨2, by omega⟩ : Fin 5) = m then 1 else 0)
    (hu₁ : ∀ m : Fin 5,
      ∑ i : Fin (4 * K + 1), u₁ i *
        (∏ j ∈ Finset.univ.erase i,
          ((((i : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p) - (((j : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p)))⁻¹ *
        ((((i : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p)) ^ (m : ℕ) =
        if (⟨4, by omega⟩ : Fin 5) = m then 1 else 0)
    {a b : ℕ} (ha : 1 ≤ a ∧ a ≤ K) (hb : 1 ≤ b ∧ b ≤ K) (hab : a < b) :
    let N := 4 * K + 1
    let α : Fin N → ZMod p := fun i => ((i : ℤ) - (2 * K : ℤ) : ℤ)
    ∃ c ∈ reedSolomon α (N - 5),
      hammingDist (fun i => u₀ i + ((a ^ 2 + a * b + b ^ 2 : ℕ) : ZMod p) * u₁ i) c ≤ 3 := by
  intro N α
  let w : Fin N → ZMod p := fun i => (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹
  have hw_ne : ∀ i : Fin N, w i ≠ 0 := fun i => inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (fun h => Finset.ne_of_mem_erase hj (hα_inj h.symm)))
  let i₁ : Fin N := ⟨2 * K + a, by omega⟩
  let i₂ : Fin N := ⟨2 * K + b, by omega⟩
  let i₃ : Fin N := ⟨2 * K - (a + b), by omega⟩
  have hα1 : α i₁ = (a : ZMod p) := by
    simp only [α, i₁]
    push_cast
    ring
  have hα2 : α i₂ = (b : ZMod p) := by
    simp only [α, i₂]
    push_cast
    ring
  have hα3 : α i₃ = -((a : ZMod p) + (b : ZMod p)) := by
    simp only [α, i₃]
    have hsub : ((2 * K - (a + b) : ℕ) : ℤ) = (2 * K : ℤ) - ((a : ℤ) + (b : ℤ)) := by omega
    rw [hsub]
    push_cast
    ring
  have hi12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by omega : 2 * K + a ≠ 2 * K + b)
  have hi13 : i₁ ≠ i₃ := Fin.ne_of_val_ne (by omega : 2 * K + a ≠ 2 * K - (a + b))
  have hi23 : i₂ ≠ i₃ := Fin.ne_of_val_ne (by omega : 2 * K + b ≠ 2 * K - (a + b))
  have h12 : α i₁ - α i₂ ≠ 0 := sub_ne_zero.mpr (fun h => hi12 (hα_inj h))
  have h13 : α i₁ - α i₃ ≠ 0 := sub_ne_zero.mpr (fun h => hi13 (hα_inj h))
  have h23 : α i₂ - α i₃ ≠ 0 := sub_ne_zero.mpr (fun h => hi23 (hα_inj h))
  have hsum_zero : α i₁ + α i₂ + α i₃ = 0 := by
    rw [hα1, hα2, hα3]
    ring
  let z1 : ZMod p := ((α i₁ - α i₂) * (α i₁ - α i₃))⁻¹
  let z2 : ZMod p := ((α i₂ - α i₁) * (α i₂ - α i₃))⁻¹
  let z3 : ZMod p := ((α i₃ - α i₁) * (α i₃ - α i₂))⁻¹
  let z : Fin N → ZMod p := fun i =>
    if i = i₁ then (w i₁)⁻¹ * z1
    else if i = i₂ then (w i₂)⁻¹ * z2
    else if i = i₃ then (w i₃)⁻¹ * z3
    else 0
  have hz_moment : ∀ m : Fin 5,
      ∑ i : Fin N, z i * w i * (α i) ^ (m : ℕ) =
        z1 * (α i₁) ^ (m : ℕ) + z2 * (α i₂) ^ (m : ℕ) + z3 * (α i₃) ^ (m : ℕ) := by
    intro m
    rw [sum_triple_support hi12 hi13 hi23 (fun i => z i * w i * (α i) ^ (m : ℕ))
      (fun i h1 h2 h3 => by
        simp only [z, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, zero_mul])]
    simp only [z, eq_self, ite_true, ite_eq_right hi12.symm, ite_eq_right hi13.symm,
      ite_eq_right hi23.symm]
    field_simp [hw_ne i₁, hw_ne i₂, hw_ne i₃]
  let β : ZMod p := ((a ^ 2 + a * b + b ^ 2 : ℕ) : ZMod p)
  have hβ_eq : α i₁ ^ 2 + α i₁ * α i₂ + α i₂ ^ 2 = β := by
    rw [hα1, hα2]
    simp only [β, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  let c : Fin N → ZMod p := fun i => (u₀ i + β * u₁ i) - z i
  have hc_mem : c ∈ reedSolomon α (N - 5) := by
    refine (mem_reedSolomon_iff_orthog (k := N - 5) (by omega) hα_inj c).mpr (fun m' => ?_)
    let m : Fin 5 := ⟨m'.val, by omega⟩
    have hlin : ∑ i : Fin N, c i * w i * (α i) ^ (m' : ℕ) =
        (∑ i : Fin N, u₀ i * w i * (α i) ^ (m : ℕ)) +
        β * (∑ i : Fin N, u₁ i * w i * (α i) ^ (m : ℕ)) -
        (∑ i : Fin N, z i * w i * (α i) ^ (m : ℕ)) := by
      simp only [c, m, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hlin, hu₀ m, hu₁ m, hz_moment m,
      show z1 * (α i₁) ^ (m : ℕ) + z2 * (α i₂) ^ (m : ℕ) + z3 * (α i₃) ^ (m : ℕ) =
        (if (⟨2, by omega⟩ : Fin 5) = m then (1 : ZMod p) else 0) +
          (α i₁ ^ 2 + α i₁ * α i₂ + α i₂ ^ 2) *
            (if (⟨4, by omega⟩ : Fin 5) = m then (1 : ZMod p) else 0) from
        eulerLagrange_triple_moment_fin5 h12 h13 h23 hsum_zero m, hβ_eq, sub_self]
  refine ⟨c, hc_mem, ?_⟩
  have hsub_supp : Finset.univ.filter (fun i : Fin N => u₀ i + β * u₁ i ≠ c i) ⊆ {i₁, i₂, i₃} := by
    intro i hi
    by_contra hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hi hnot
    simp only [z, ite_eq_right hnot.1, ite_eq_right hnot.2.1, ite_eq_right hnot.2.2, sub_zero,
      ne_eq, not_true_eq_false] at hi
  exact (Finset.card_le_card hsub_supp).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))

/-- Cauchy–Schwarz + Eisenstein-norm lower bound on the image cardinality of
`(a, b) ↦ (a² + a b + b² : ZMod p)` over `1 ≤ a < b ≤ K` when `12 K² < p`. -/
private lemma card_eisenstein_image_zmod_lb {K p : ℕ} [Fact (Nat.Prime p)]
    (hK : 2 ≤ K) (hp : 12 * K ^ 2 < p) :
    let P_pairs := (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun q : ℕ × ℕ => q.fst < q.snd)
    let qform : ℕ × ℕ → ℕ := fun q => q.fst ^ 2 + q.fst * q.snd + q.snd ^ 2
    (((Nat.choose K 2 : ℝ) ^ 2) /
      ((Nat.choose K 2 : ℝ) + 36 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2)) ≤
      ((P_pairs.image (fun q => (qform q : ZMod p))).card : ℝ) := by
  intro P_pairs qform
  let SNat : Finset ℕ := P_pairs.image qform
  let S : Finset (ZMod p) := P_pairs.image (fun q => (qform q : ZMod p))
  have hS_card_eq : S.card = SNat.card := by
    have hEq : S = SNat.image (fun m : ℕ => (m : ZMod p)) := by
      simp only [S, SNat, Finset.image_image]
      rfl
    rw [hEq]
    refine Finset.card_image_of_injOn (fun x hx y hy hxy => ?_)
    rcases Finset.mem_image.mp hx with ⟨⟨a₁, b₁⟩, h1, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨⟨a₂, b₂⟩, h2, rfl⟩
    have ha1 : a₁ ≤ K :=
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).left).left).right
    have hb1 : b₁ ≤ K :=
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).left).right).right
    have ha2 : a₂ ≤ K :=
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).left).left).right
    have hb2 : b₂ ≤ K :=
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).left).right).right
    have hlt1 : qform (a₁, b₁) < p := by
      dsimp only [qform]
      nlinarith
    have hlt2 : qform (a₂, b₂) < p := by
      dsimp only [qform]
      nlinarith
    have hmod := congr_arg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hmod
  have hP_card : P_pairs.card = Nat.choose K 2 := by
    have hEq : P_pairs = (Finset.Icc 1 K).offDiag.filter (fun q : ℕ × ℕ => q.1 < q.2) := by
      ext ⟨a, b⟩
      simp only [P_pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      exact ⟨fun ⟨⟨ha, hb⟩, hlt⟩ => ⟨⟨ha, hb, ne_of_lt hlt⟩, hlt⟩,
        fun ⟨⟨ha, hb, _⟩, hlt⟩ => ⟨⟨ha, hb⟩, hlt⟩⟩
    have hcard := Finset.card_offDiag_filter_lt (Finset.Icc 1 K) id (Set.injOn_id _)
    dsimp only [id_eq] at hcard
    rw [hEq, hcard, Nat.card_Icc, Nat.add_sub_cancel]
  have hCS := card_sq_le_card_image_mul_card_collisions P_pairs qform
  have hColl_ub : (((P_pairs ×ˢ P_pairs).filter (fun q => qform q.1 = qform q.2)).card : ℝ) ≤
      (Nat.choose K 2 : ℝ) + 36 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2 := by
    have h := eisenstein_collision_bound K hK
    dsimp only at h
    rwa [hP_card] at h
  have hden_pos :
      0 < (Nat.choose K 2 : ℝ) + 36 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2 := by
    have hch_pos : 0 < (Nat.choose K 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hK)
    have hlog_nn : 0 ≤ Real.log (K : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
    positivity
  rw [hS_card_eq, div_le_iff₀ hden_pos]
  rw [hP_card] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_left hColl_ub (Nat.cast_nonneg _))

/-- **Theorem 9 (Super-Linear Exception Set for Reed–Solomon Codes at Half the Minimum Distance).**
For every integer `K ≥ 2` and prime `p > 12 K²`, the canonical Reed–Solomon code
`RS = reedSolomon α (N - 5)` of length `N = 4 K + 1` on `α i = i - 2 K ∈ ZMod p` has exact
minimum distance `6` (attained by a nonzero codeword of weight `6`), and admits words
`u₀, u₁ : Fin N → ZMod p` with correlated distance `≥ 4` from `RS` such that the affine line
`u₀ + β · u₁` has Hamming distance `≤ 3` from `RS` for at least
`C(K, 2)² / (C(K, 2) + 36 K² (1 + log K)²)` values of `β ∈ ZMod p`. -/
theorem rs_quadratic_badSet_at_halfDist
    {K p : ℕ} [Fact (Nat.Prime p)] (hK : 2 ≤ K) (hp : 12 * K ^ 2 < p) :
    let N := 4 * K + 1
    let α : Fin N → ZMod p := fun i => ((i : ℤ) - (2 * K : ℤ) : ℤ)
    let RS := reedSolomon α (N - 5)
    minDist (RS : Set (Fin N → ZMod p)) = 6 ∧
    (∃ c ∈ RS, c ≠ 0 ∧ hammingDist c 0 = 6) ∧
    ∃ (u₀ u₁ : Fin N → ZMod p) (S : Finset (ZMod p)),
      (∀ v₀ ∈ RS, ∀ v₁ ∈ RS,
        4 ≤ (Finset.univ.filter (fun i => u₀ i ≠ v₀ i ∨ u₁ i ≠ v₁ i)).card) ∧
      (∀ β ∈ S, ∃ c ∈ RS, hammingDist (fun i => u₀ i + β * u₁ i) c ≤ 3) ∧
      (((Nat.choose K 2 : ℝ) ^ 2) /
        ((Nat.choose K 2 : ℝ) + 36 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2)) ≤
        (S.card : ℝ) := by
  classical
  intro N α RS
  have hNp : N < p := by
    dsimp only [N]
    nlinarith
  have hα_inj : Function.Injective α := zmod_centered_grid_inj hNp
  let w : Fin N → ZMod p := fun i => (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹
  have hw_ne : ∀ i : Fin N, w i ≠ 0 := fun i => inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (fun h => Finset.ne_of_mem_erase hj (hα_inj h.symm)))
  have hmin6 : minDist (RS : Set (Fin N → ZMod p)) = 6 := by
    have hle : N - 5 ≤ Fintype.card (Fin N) := by
      rw [Fintype.card_fin]
      omega
    have hmd := minDist_reedSolomon (k := N - 5) hα_inj (by omega) hle
    have hcard : Fintype.card (Fin N) - (N - 5) + 1 = 6 := by
      rw [Fintype.card_fin]
      omega
    rw [hcard] at hmd
    exact hmd.trans Nat.cast_ofNat
  have hex_wt6 : ∃ c ∈ RS, c ≠ 0 ∧ hammingDist c 0 = 6 :=
    exists_minDist_witness_of_nontrivial (d := 6) (hmin6.trans Nat.cast_ofNat.symm)
  obtain ⟨u₀, hu₀⟩ := rs_syndrome_basis_exists (by omega : 5 ≤ N) hα_inj hw_ne ⟨2, by omega⟩
  obtain ⟨u₁, hu₁⟩ := rs_syndrome_basis_exists (by omega : 5 ≤ N) hα_inj hw_ne ⟨4, by omega⟩
  have hcorr_ge4 : ∀ v₀ ∈ RS, ∀ v₁ ∈ RS,
      4 ≤ (Finset.univ.filter (fun i => u₀ i ≠ v₀ i ∨ u₁ i ≠ v₁ i)).card := by
    intro v₀ _ v₁ hv₁
    have hd4 : 4 ≤ hammingDist u₁ v₁ := rs_syndrome_dist_ge_four (by omega) hα_inj u₁ hu₁ v₁ hv₁
    refine hd4.trans (Finset.card_le_card (fun i hi => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Or.inr hi
  let P_pairs := (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun q : ℕ × ℕ => q.fst < q.snd)
  let qform : ℕ × ℕ → ℕ := fun q => q.fst ^ 2 + q.fst * q.snd + q.snd ^ 2
  let S : Finset (ZMod p) := P_pairs.image (fun q => (qform q : ZMod p))
  have hS_close : ∀ β ∈ S, ∃ c ∈ RS, hammingDist (fun i => u₀ i + β * u₁ i) c ≤ 3 := by
    intro β hβ
    rcases Finset.mem_image.mp hβ with ⟨⟨a, b⟩, hab, rfl⟩
    exact rs_triple_close_of_pair hα_inj hu₀ hu₁
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).left).left)
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).left).right)
      (Finset.mem_filter.mp hab).right
  exact ⟨hmin6, hex_wt6, u₀, u₁, S, hcorr_ge4, hS_close, card_eisenstein_image_zmod_lb hK hp⟩

end Cslib.Code.LinearCodeIOPP
