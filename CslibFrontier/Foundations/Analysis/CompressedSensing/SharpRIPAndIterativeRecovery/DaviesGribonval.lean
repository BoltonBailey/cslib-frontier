/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence
public import CslibFrontier.Init
import CslibFrontier.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery.Internal
import CslibFrontier.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery.RestrictedAdjoint
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Davies–Gribonval and Cai–Zhang `1 / √2` RIP Sharpness Counterexamples

Explicit `(4s - 1) × (4s)` Helmert-coupled matrices (`daviesGribonvalShifted`,
`daviesGribonvalMatrix`) proving exact `δ_{2s} = 1 / √2` non-unique Basis Pursuit recovery
(`daviesGribonvalMatrix_sharp_failure`) and strict `ℓ₁`-norm failure at `δ_{2s} ≤ 1 / √2 + ε`
for every `s ≥ 1` and `ε > 0` (`daviesGribonvalPerturbed_strict_failure`)
([DaviesGribonval2009], [CaiZhang2014], Theorem 2.2).

## Main definitions

* `Cslib.CompressedSensing.daviesGribonvalShifted`,
  `Cslib.CompressedSensing.daviesGribonvalMatrix`: `(4s - 1) × (4s)` Helmert-coupled
  counterexample matrices.

## Main results

* `Cslib.CompressedSensing.daviesGribonvalMatrix_sharp_failure`,
  `Cslib.CompressedSensing.daviesGribonvalPerturbed_strict_failure`: exact `1 / √2` and
  `1 / √2 + ε` sharpness counterexamples ([DaviesGribonval2009], [CaiZhang2014], Theorem 2.2).

## References

* [CaiZhang2014]
* [DaviesGribonval2009]
-/

assert_not_exists Complex

public section

namespace Cslib.CompressedSensing

open Finset Cslib.CompressedSensing.SharpRIPInternal
open scoped BigOperators

/-- Explicit `(4s - 1) × (4s)` Helmert-coupled sensing matrix with shift parameter `η ≥ 0`
([DaviesGribonval2009], [CaiZhang2014]). -/
@[expose] noncomputable def daviesGribonvalShifted (s : ℕ) (η : ℝ) :
    Matrix (Fin (4 * s - 1)) (Fin (4 * s)) ℝ :=
  Matrix.of fun i j =>
    if hi0 : i.val + 1 < s then
      if hj0 : j.val < s then
        Real.sqrt (1 / 2) * helmertRows s ⟨i.val, by omega⟩ ⟨j.val, hj0⟩
      else 0
    else if hi1 : i.val + 2 < 4 * s then
      if hj1 : s ≤ j.val then
        Real.sqrt (3 / 2) *
          helmertRows (3 * s) ⟨i.val - (s - 1), by omega⟩ ⟨j.val - s, by omega⟩
      else 0
    else
      if j.val < s then 1 / Real.sqrt (2 * (s : ℝ))
      else -(1 + η) / Real.sqrt (2 * (s : ℝ))

/-- Exact `δ_{2s} = 1 / √2` counterexample matrix of size `(4s - 1) × (4s)` (`η = 0`). -/
@[expose] noncomputable def daviesGribonvalMatrix (s : ℕ) :
    Matrix (Fin (4 * s - 1)) (Fin (4 * s)) ℝ :=
  daviesGribonvalShifted s 0

private def dgHead {s : ℕ} (v : Fin (4 * s) → ℝ) : Fin s → ℝ := fun j => v ⟨j.val, by omega⟩

private def dgTail {s : ℕ} (v : Fin (4 * s) → ℝ) : Fin (3 * s) → ℝ :=
  fun j => v ⟨s + j.val, by omega⟩

private def dgHeadSet (s : ℕ) : Finset (Fin (4 * s)) := Finset.univ.filter fun j => j.val < s

private noncomputable def dgCanonVec (s : ℕ) (η : ℝ) : Fin (4 * s) → ℝ :=
  fun j => if j.val < s then 1 else 1 / (3 * (1 + η))

private lemma mem_dgHeadSet {s : ℕ} {j : Fin (4 * s)} : j ∈ dgHeadSet s ↔ j.val < s := by
  simp only [dgHeadSet, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma dgHeadSet_card (s : ℕ) : (dgHeadSet s).card = s :=
  Fin.card_filter_val_lt_of_le (by omega)

private lemma dgHeadSet_compl_card (s : ℕ) : (dgHeadSet s)ᶜ.card = 3 * s := by
  have h := Finset.card_add_card_compl (dgHeadSet s)
  rw [Fintype.card_fin, dgHeadSet_card] at h
  omega

private lemma sum_fin_four_mul_split {s : ℕ} (f : Fin (4 * s) → ℝ) :
    ∑ j : Fin (4 * s), f j =
      (∑ j : Fin s, f ⟨j.val, by omega⟩) + (∑ j : Fin (3 * s), f ⟨s + j.val, by omega⟩) := by
  rw [← (finCongr (show s + 3 * s = 4 * s by omega)).sum_comp, Fin.sum_univ_add]
  rfl

private lemma daviesGribonvalShifted_mulVec_block0 {s : ℕ} (η : ℝ) (v : Fin (4 * s) → ℝ)
    (i : Fin (s - 1)) :
    (daviesGribonvalShifted s η).mulVec v ⟨i.val, by omega⟩ =
      Real.sqrt (1 / 2) * (helmertRows s).mulVec (dgHead v) i := by
  have hnot : ∀ j : Fin (3 * s), ¬ s + j.val < s := fun _ => by omega
  simp only [Matrix.mulVec, dotProduct, sum_fin_four_mul_split, daviesGribonvalShifted,
    Matrix.of_apply, show i.val + 1 < s by omega, Fin.is_lt, hnot, ↓reduceDIte, zero_mul,
    Finset.sum_const_zero, add_zero]
  sum_ring [dgHead]

private lemma daviesGribonvalShifted_mulVec_block1 {s : ℕ} (hs : 1 ≤ s) (η : ℝ)
    (v : Fin (4 * s) → ℝ) (i : Fin (3 * s - 1)) :
    (daviesGribonvalShifted s η).mulVec v ⟨s - 1 + i.val, by omega⟩ =
      Real.sqrt (3 / 2) * (helmertRows (3 * s)).mulVec (dgTail v) i := by
  have hnot : ∀ j : Fin s, ¬ s ≤ j.val := fun j => by omega
  have hge : ∀ j : Fin (3 * s), s ≤ s + j.val := fun _ => by omega
  simp only [Matrix.mulVec, dotProduct, sum_fin_four_mul_split, daviesGribonvalShifted,
    Matrix.of_apply, show ¬ s - 1 + i.val + 1 < s by omega,
    show s - 1 + i.val + 2 < 4 * s by omega, hnot, hge, ↓reduceDIte, zero_mul,
    Finset.sum_const_zero, zero_add, Nat.add_sub_cancel_left, Fin.eta]
  sum_ring [dgTail]

private lemma daviesGribonvalShifted_mulVec_last {s : ℕ} (hs : 1 ≤ s) (η : ℝ)
    (v : Fin (4 * s) → ℝ) :
    (daviesGribonvalShifted s η).mulVec v ⟨4 * s - 2, by omega⟩ =
      ((∑ j : Fin s, dgHead v j) - (1 + η) * (∑ j : Fin (3 * s), dgTail v j)) /
        Real.sqrt (2 * (s : ℝ)) := by
  have hnot : ∀ j : Fin (3 * s), ¬ s + j.val < s := fun _ => by omega
  simp only [Matrix.mulVec, dotProduct, sum_fin_four_mul_split, daviesGribonvalShifted,
    Matrix.of_apply, show ¬ 4 * s - 2 + 1 < s by omega,
    show ¬ 4 * s - 2 + 2 < 4 * s by omega, Fin.is_lt, hnot, ↓reduceDIte, ↓reduceIte]
  sum_ring [dgHead, dgTail]

private lemma daviesGribonvalShifted_quad_form {s : ℕ} (hs : 1 ≤ s) (η : ℝ)
    (v : Fin (4 * s) → ℝ) :
    let E₀ : ℝ := ∑ j : Fin s, dgHead v j ^ 2
    let E₁ : ℝ := ∑ j : Fin (3 * s), dgTail v j ^ 2
    let P : ℝ := ∑ j : Fin s, dgHead v j
    let Q : ℝ := ∑ j : Fin (3 * s), dgTail v j
    l2NormSq ((daviesGribonvalShifted s η).mulVec v) =
      (1 / 2) * E₀ + (3 / 2) * E₁ - ((1 + η) / (s : ℝ)) * P * Q +
        ((2 * η + η ^ 2) / (2 * (s : ℝ))) * Q ^ 2 ∧
      l2NormSq v = E₀ + E₁ := by
  dsimp only
  refine ⟨?_, sum_fin_four_mul_split (fun j => v j ^ 2)⟩
  set Av := (daviesGribonvalShifted s η).mulVec v
  have h4 : (s - 1) + (3 * s - 1) + 1 = 4 * s - 1 := by omega
  rw [l2NormSq, ← (finCongr h4).sum_comp, Fin.sum_univ_castSucc, Fin.sum_univ_add]
  have hs0 : ∑ i : Fin (s - 1), Av ⟨i.val, by omega⟩ ^ 2 =
      (1 / 2) * ((∑ j : Fin s, dgHead v j ^ 2) - (∑ j : Fin s, dgHead v j) ^ 2 / (s : ℝ)) := by
    simp_rw [Av, daviesGribonvalShifted_mulVec_block0, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Finset.mul_sum]
    rw [← l2NormSq, l2NormSq_helmertRows_mulVec hs (dgHead v)]
  have hs1 : ∑ i : Fin (3 * s - 1), Av ⟨s - 1 + i.val, by omega⟩ ^ 2 =
      (3 / 2) * ((∑ j : Fin (3 * s), dgTail v j ^ 2) -
        (∑ j : Fin (3 * s), dgTail v j) ^ 2 / ((3 * s : ℕ) : ℝ)) := by
    simp_rw [Av, daviesGribonvalShifted_mulVec_block1 hs, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), ← Finset.mul_sum]
    rw [← l2NormSq, l2NormSq_helmertRows_mulVec (by omega : 1 ≤ 3 * s) (dgTail v)]
  have hlast : finCongr h4 (Fin.last ((s - 1) + (3 * s - 1))) = ⟨4 * s - 2, by omega⟩ := by
    fin_index [finCongr_apply]
  change (∑ i : Fin (s - 1), Av ⟨i.val, by omega⟩ ^ 2) +
      (∑ i : Fin (3 * s - 1), Av ⟨s - 1 + i.val, by omega⟩ ^ 2) +
      Av (finCongr h4 (Fin.last _)) ^ 2 = _
  rw [hs0, hs1, hlast, show Av ⟨4 * s - 2, by omega⟩ = _ from
      daviesGribonvalShifted_mulVec_last hs η v,
    div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (s : ℝ))]
  push_cast
  field_simp [(Nat.cast_pos.mpr hs).ne']
  ring

private lemma sum_sq_le_card_mul_sum_sq {M : ℕ} (T : Finset (Fin M)) (u : Fin M → ℝ)
    (h0 : ∀ j : Fin M, j ∉ T → u j = 0) :
    (∑ j : Fin M, u j) ^ 2 ≤ (T.card : ℝ) * ∑ j : Fin M, u j ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ T) fun j _ hj => h0 j hj]
  exact (sq_sum_le_card_mul_sum_sq (s := T) (f := u)).trans
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ => sq_nonneg _)
      (Nat.cast_nonneg _))

private lemma daviesGribonval_core_symm (a b : ℝ) :
    (1 / 2) * (b ^ 2 - a ^ 2) + a * b ≤ (1 / Real.sqrt 2) * (a ^ 2 + b ^ 2) := by
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiff : 0 ≤ Real.sqrt 2 * (a ^ 2 + b ^ 2) - ((b ^ 2 - a ^ 2) + 2 * a * b) := by
    have hmul : (Real.sqrt 2 + 1) *
        (Real.sqrt 2 * (a ^ 2 + b ^ 2) - ((b ^ 2 - a ^ 2) + 2 * a * b)) =
        ((Real.sqrt 2 + 1) * a - b) ^ 2 := by nlinarith [hrt2_sq]
    exact nonneg_of_mul_nonneg_right (hmul.symm ▸ sq_nonneg _) (by positivity)
  have h1 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 :=
    (div_eq_div_iff hrt2.ne' (by norm_num)).mpr (by nlinarith [hrt2_sq])
  rw [h1]
  linarith

private lemma daviesGribonval_quad_bound {s k₀ k₁ : ℕ} (hs : 1 ≤ s) (hcards : k₀ + k₁ ≤ 2 * s)
    {η E₀ E₁ P Q : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    (hP_sq : P ^ 2 ≤ (k₀ : ℝ) * E₀) (hQ_sq : Q ^ 2 ≤ (k₁ : ℝ) * E₁) :
    (1 - (1 / Real.sqrt 2 + 4 * η)) * (E₀ + E₁) ≤
        (1 / 2) * E₀ + (3 / 2) * E₁ - ((1 + η) / (s : ℝ)) * P * Q +
          ((2 * η + η ^ 2) / (2 * (s : ℝ))) * Q ^ 2 ∧
      (1 / 2) * E₀ + (3 / 2) * E₁ - ((1 + η) / (s : ℝ)) * P * Q +
          ((2 * η + η ^ 2) / (2 * (s : ℝ))) * Q ^ 2 ≤
        (1 + (1 / Real.sqrt 2 + 4 * η)) * (E₀ + E₁) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  set x := Real.sqrt E₀
  set y := Real.sqrt E₁
  have hxsq : x ^ 2 = E₀ := Real.sq_sqrt hE₀
  have hysq : y ^ 2 = E₁ := Real.sq_sqrt hE₁
  have hPQ : |P * Q / (s : ℝ)| ≤ x * y := by
    rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
    have hkprod : (k₀ : ℝ) * (k₁ : ℝ) ≤ (s : ℝ) ^ 2 := by
      cast_nlinarith [sq_nonneg ((k₀ : ℝ) - (k₁ : ℝ))]
    have hsq : |P * Q| ^ 2 ≤ (x * y * (s : ℝ)) ^ 2 := by
      rw [sq_abs, mul_pow, mul_pow, mul_pow, hxsq, hysq]
      nlinarith [mul_le_mul hP_sq hQ_sq (sq_nonneg Q) (mul_nonneg (Nat.cast_nonneg _) hE₀),
        mul_le_mul_of_nonneg_right hkprod (mul_nonneg hE₀ hE₁)]
    nlinarith [abs_nonneg (P * Q), mul_nonneg (mul_nonneg (Real.sqrt_nonneg E₀)
      (Real.sqrt_nonneg E₁)) hs_pos.le]
  have hQ_bound : Q ^ 2 / (2 * (s : ℝ)) ≤ E₁ := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (s : ℝ))]
    have hk1 : (k₁ : ℝ) ≤ 2 * (s : ℝ) := by cast_linarith
    nlinarith
  obtain ⟨hlo_pq, hhi_pq⟩ := abs_le.mp hPQ
  have hxy : x * y ≤ (E₀ + E₁) / 2 := by nlinarith [sq_nonneg (x - y), hxsq, hysq]
  have hQ_nn : 0 ≤ Q ^ 2 / (2 * (s : ℝ)) := by positivity
  have hcore1 := daviesGribonval_core_symm x y
  have hcore2 := daviesGribonval_core_symm y x
  rw [hxsq, hysq] at hcore1 hcore2
  have hrew : (1 / 2) * E₀ + (3 / 2) * E₁ - ((1 + η) / (s : ℝ)) * P * Q +
      ((2 * η + η ^ 2) / (2 * (s : ℝ))) * Q ^ 2 =
      (E₀ + E₁) + (1 / 2) * (E₁ - E₀) - (P * Q / (s : ℝ)) -
      η * (P * Q / (s : ℝ)) + (2 * η + η ^ 2) * (Q ^ 2 / (2 * (s : ℝ))) := by ring
  rw [hrew]
  have hq_eta : (2 * η + η ^ 2) * (Q ^ 2 / (2 * (s : ℝ))) ≤ 3 * η * E₁ :=
    (mul_le_mul_of_nonneg_left hQ_bound (by nlinarith)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) hE₁)
  constructor <;> nlinarith

private lemma daviesGribonvalShifted_hasRIP {s : ℕ} (hs : 1 ≤ s) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    HasRIP (daviesGribonvalShifted s η) (2 * s) (1 / Real.sqrt 2 + 4 * η) := by
  refine ⟨by positivity, fun v ⟨S, hS, h0⟩ => ?_⟩
  obtain ⟨hquad, hnorm⟩ := daviesGribonvalShifted_quad_form hs η v
  let S₀ : Finset (Fin s) := Finset.univ.filter fun j => (⟨j.val, by omega⟩ : Fin (4 * s)) ∈ S
  let S₁ : Finset (Fin (3 * s)) :=
    Finset.univ.filter fun j => (⟨s + j.val, by omega⟩ : Fin (4 * s)) ∈ S
  have hcards : S₀.card + S₁.card ≤ 2 * s := by
    have h1 := (finCongr (show s + 3 * s = 4 * s by omega)).sum_comp
      (fun j : Fin (4 * s) => if j ∈ S then (1 : ℕ) else 0)
    rw [Fin.sum_univ_add] at h1
    simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter] at h1
    change S₀.card + S₁.card = S.card at h1
    omega
  rw [hquad, hnorm]
  exact daviesGribonval_quad_bound hs hcards hη0 hη1
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (sum_sq_le_card_mul_sum_sq S₀ (dgHead v) fun j hj =>
      h0 _ fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    (sum_sq_le_card_mul_sum_sq S₁ (dgTail v) fun j hj =>
      h0 _ fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))

private lemma daviesGribonvalShifted_mulVec_canon {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 ≤ η) :
    (daviesGribonvalShifted s η).mulVec (dgCanonVec s η) = 0 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h1η : (0 : ℝ) < 1 + η := by linarith
  rw [← l2NormSq_eq_zero_iff, (daviesGribonvalShifted_quad_form hs η (dgCanonVec s η)).1]
  have hhead : ∀ j : Fin s, dgHead (dgCanonVec s η) j = 1 := fun j => ite_eq_left j.isLt
  have htail : ∀ j : Fin (3 * s), dgTail (dgCanonVec s η) j = 1 / (3 * (1 + η)) := fun j =>
    ite_eq_right (by omega : ¬ s + j.val < s)
  simp only [hhead, htail, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp [hs_pos.ne', h1η.ne']
  ring

private lemma eq_avg_of_helmert_zero {k : ℕ} (hk : 1 ≤ k) {w : Fin k → ℝ}
    (h : (helmertRows k).mulVec w = 0) (j : Fin k) :
    w j = (∑ r : Fin k, w r) / (k : ℝ) := by
  set μ := (∑ r : Fin k, w r) / (k : ℝ)
  have hsq0 : (∑ i : Fin k, w i ^ 2) - (∑ i : Fin k, w i) ^ 2 / (k : ℝ) = 0 := by
    rw [← l2NormSq_helmertRows_mulVec hk w, h, l2NormSq]
    simp only [Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  have hsum : ∑ i : Fin k, (w i - μ) ^ 2 = 0 := by
    have hexp : ∑ i : Fin k, (w i - μ) ^ 2 =
        (∑ i : Fin k, w i ^ 2) - 2 * μ * (∑ i : Fin k, w i) + (k : ℝ) * μ ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hexp]
    dsimp only [μ]
    field_simp [(Nat.cast_pos.mpr hk).ne'] at hsq0 ⊢
    linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ => sq_nonneg _).mp hsum j (Finset.mem_univ j)))

private lemma daviesGribonvalShifted_ker_span {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 ≤ η)
    {v : Fin (4 * s) → ℝ} (hv : (daviesGribonvalShifted s η).mulVec v = 0) :
    ∃ c : ℝ, v = c • dgCanonVec s η := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h1η : (0 : ℝ) < 1 + η := by linarith
  have h0 : (helmertRows s).mulVec (dgHead v) = 0 := funext fun i =>
    (mul_eq_zero.mp (by
      rw [← daviesGribonvalShifted_mulVec_block0 η v i, congrFun hv ⟨i.val, by omega⟩,
        Pi.zero_apply])).resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1 : (helmertRows (3 * s)).mulVec (dgTail v) = 0 := funext fun i =>
    (mul_eq_zero.mp (by
      rw [← daviesGribonvalShifted_mulVec_block1 hs η v i, congrFun hv ⟨s - 1 + i.val, by omega⟩,
        Pi.zero_apply])).resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hlast : (∑ j : Fin s, dgHead v j) = (1 + η) * (∑ j : Fin (3 * s), dgTail v j) :=
    sub_eq_zero.mp <| (div_eq_zero_iff.mp (by
      rw [← daviesGribonvalShifted_mulVec_last hs η v, congrFun hv ⟨4 * s - 2, by omega⟩,
        Pi.zero_apply])).resolve_right (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨(∑ r : Fin s, dgHead v r) / (s : ℝ), funext fun j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, dgCanonVec]
  by_cases hj : j.val < s
  · rw [ite_eq_left hj, mul_one]
    exact eq_avg_of_helmert_zero hs h0 ⟨j.val, hj⟩
  · rw [ite_eq_right hj,
      show v j = dgTail v ⟨j.val - s, by omega⟩ from
        congrArg v (Fin.ext (Nat.add_sub_of_le (not_lt.mp hj)).symm),
      eq_avg_of_helmert_zero (by omega) h1 ⟨j.val - s, by omega⟩, hlast]
    push_cast
    field_simp [hs_pos.ne', h1η.ne']

private lemma daviesGribonvalShifted_bp_pair {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 ≤ η) :
    let A := daviesGribonvalShifted s η
    let x : Fin (4 * s) → ℝ := restrictSupport (dgHeadSet s) (dgCanonVec s η)
    let z : Fin (4 * s) → ℝ := -restrictSupport (dgHeadSet s)ᶜ (dgCanonVec s η)
    IsSparse s x ∧ x ≠ 0 ∧ z ≠ x ∧ A.mulVec z = A.mulVec x ∧
      l1Norm x = (s : ℝ) ∧ l1Norm z = (s : ℝ) / (1 + η) := by
  dsimp only
  set u := dgCanonVec s η
  set S₀ := dgHeadSet s
  set x := restrictSupport S₀ u
  set z := -restrictSupport S₀ᶜ u
  set j₀ : Fin (4 * s) := ⟨0, by omega⟩
  have hmem0 : j₀ ∈ S₀ := mem_dgHeadSet.mpr (show (0 : ℕ) < s by omega)
  have hx0 : x j₀ = 1 := by
    simp only [x, restrictSupport_of_mem hmem0, u, dgCanonVec, j₀, show (0 : ℕ) < s by omega,
      ↓reduceIte]
  have hx_ne0 : x ≠ 0 := fun h0 => zero_ne_one (hx0 ▸ (congrFun h0 j₀).symm)
  have hzx : z ≠ x := fun heq => zero_ne_one <| by
    simpa only [z, Pi.neg_apply, restrictSupport_of_notMem (Finset.notMem_compl.mpr hmem0),
      neg_zero, hx0] using congrFun heq j₀
  have hAz : (daviesGribonvalShifted s η).mulVec z = (daviesGribonvalShifted s η).mulVec x := by
    refine (sub_eq_zero.mp ?_).symm
    rw [← Matrix.mulVec_sub,
      show x - z = u by simpa only [x, z, sub_neg_eq_add] using restrictSupport_add_compl S₀ u]
    exact daviesGribonvalShifted_mulVec_canon hs hη
  have hl1_x : l1Norm x = (s : ℝ) := by
    rw [l1Norm_restrictSupport_eq,
      sum_eq_card_mul (c := (1 : ℝ)) fun j hj => by
        simp only [u, dgCanonVec, mem_dgHeadSet.mp hj, ↓reduceIte, abs_one],
      mul_one, dgHeadSet_card]
  have hl1_z : l1Norm z = (s : ℝ) / (1 + η) := by
    rw [l1Norm_neg, l1Norm_restrictSupport_eq,
      sum_eq_card_mul (c := 1 / (3 * (1 + η))) fun j hj => by
        simp only [u, dgCanonVec, mt mem_dgHeadSet.mpr (Finset.mem_compl.mp hj), ↓reduceIte,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (3 * (1 + η)))],
      dgHeadSet_compl_card]
    push_cast
    field_simp [(show 1 + η ≠ 0 by linarith)]
  exact ⟨isSparse_restrictSupport (dgHeadSet_card s).le u, hx_ne0, hzx, hAz, hl1_x, hl1_z⟩

private lemma daviesGribonvalMatrix_rip_tight {s : ℕ} (hs : 1 ≤ s) {δ : ℝ}
    (hδ : δ < 1 / Real.sqrt 2) : ¬ HasRIP (daviesGribonvalMatrix s) (2 * s) δ := by
  intro hripδ
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let v : Fin (4 * s) → ℝ := fun j =>
    if j.val < s then 1 else if j.val < 2 * s then -(Real.sqrt 2 + 1) else 0
  have hv_sp : IsSparse (2 * s) v :=
    ⟨Finset.univ.filter fun j => j.val < 2 * s, (Fin.card_filter_val_lt_of_le (by omega)).le,
      fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [v, show ¬ j.val < s by omega, hj, ↓reduceIte]⟩
  obtain ⟨hquad, hnorm⟩ := daviesGribonvalShifted_quad_form hs 0 v
  have hhead : ∀ j : Fin s, dgHead v j = 1 := fun j => ite_eq_left j.isLt
  have htail : ∀ j : Fin (3 * s), dgTail v j = if j.val < s then -(Real.sqrt 2 + 1) else 0 :=
    fun j => by
      dsimp only [dgTail, v]
      split_ifs <;> first | rfl | omega
  have hsum_ite : ∀ (c : ℝ),
      ∑ j : Fin (3 * s), (if j.val < s then c else 0) = (s : ℝ) * c := fun c => by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      Fin.card_filter_val_lt_of_le (by omega)]
  have hhi := (hripδ.2 v hv_sp).2
  rw [daviesGribonvalMatrix, hquad, hnorm] at hhi
  simp only [hhead, htail, one_pow, apply_ite (· ^ 2), zero_pow (by decide : 2 ≠ 0), neg_sq,
    hsum_ite, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hhi
  have hnorm_pos : 0 < (s : ℝ) + (s : ℝ) * (Real.sqrt 2 + 1) ^ 2 := by positivity
  have heq_exact : (1 / 2) * (s : ℝ) + (3 / 2) * ((s : ℝ) * (Real.sqrt 2 + 1) ^ 2) -
      (1 + 0) / (s : ℝ) * (s : ℝ) * ((s : ℝ) * -(Real.sqrt 2 + 1)) +
      (2 * 0 + 0 ^ 2) / (2 * (s : ℝ)) * ((s : ℝ) * -(Real.sqrt 2 + 1)) ^ 2 =
      (1 + 1 / Real.sqrt 2) * ((s : ℝ) + (s : ℝ) * (Real.sqrt 2 + 1) ^ 2) := by
    field_simp [hs_pos.ne', hrt2.ne']
    nlinarith [hrt2_sq]
  nlinarith

private lemma daviesGribonvalMatrix_l1_min {s : ℕ} (hs : 1 ≤ s) (w : Fin (4 * s) → ℝ)
    (hw : (daviesGribonvalMatrix s).mulVec w =
      (daviesGribonvalMatrix s).mulVec (restrictSupport (dgHeadSet s) (dgCanonVec s 0))) :
    (s : ℝ) ≤ l1Norm w := by
  set S₀ := dgHeadSet s
  set u := dgCanonVec s 0
  set x := restrictSupport S₀ u
  obtain ⟨c, hc⟩ := daviesGribonvalShifted_ker_span hs le_rfl (by
    change (daviesGribonvalMatrix s).mulVec (w - x) = 0
    rw [Matrix.mulVec_sub, hw, sub_self])
  obtain rfl : w = x + c • u := eq_add_of_sub_eq' hc
  rw [l1Norm, ← Finset.sum_add_sum_compl S₀]
  have h1 : ∑ j ∈ S₀, |(x + c • u) j| = (s : ℝ) * |1 + c| := by
    rw [sum_eq_card_mul (c := |1 + c|) fun j hj => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, restrictSupport_of_mem hj, u,
          dgCanonVec, mem_dgHeadSet.mp hj, ↓reduceIte, mul_one],
      dgHeadSet_card]
  have h2 : ∑ j ∈ S₀ᶜ, |(x + c • u) j| = (s : ℝ) * |c| := by
    rw [sum_eq_card_mul (c := |c| / 3) fun j hj => by
        have hnotS : j ∉ S₀ := Finset.mem_compl.mp hj
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, restrictSupport_of_notMem hnotS, u,
          dgCanonVec, mt mem_dgHeadSet.mpr hnotS, ↓reduceIte, zero_add, add_zero, mul_one_div,
          abs_div]
        norm_num,
      dgHeadSet_compl_card]
    push_cast
    ring
  rw [h1, h2]
  nlinarith [abs_sub (1 + c) c, show |(1 + c) - c| = (1 : ℝ) by norm_num,
    Nat.cast_nonneg (α := ℝ) s]

/-- **Exact `δ_{2s} = 1 / √2` counterexample theorem** ([DaviesGribonval2009], [CaiZhang2014],
Theorem 2.2): for every `s ≥ 1`, `daviesGribonvalMatrix s` has exact `2s`-RIP constant `1 / √2`,
fails `HasNullSpaceProperty A s`, and admits two distinct Basis Pursuit minimizers `(x, z)` for
the same measurements `A x` with `x` `s`-sparse and nonzero. -/
theorem daviesGribonvalMatrix_sharp_failure {s : ℕ} (hs : 1 ≤ s) :
    let A := daviesGribonvalMatrix s
    HasRIP A (2 * s) (1 / Real.sqrt 2) ∧
      (∀ δ : ℝ, δ < 1 / Real.sqrt 2 → ¬ HasRIP A (2 * s) δ) ∧
      ¬ HasNullSpaceProperty A s ∧
      ∃ x z : Fin (4 * s) → ℝ,
        IsSparse s x ∧ x ≠ 0 ∧ z ≠ x ∧
          IsBasisPursuitSol A (A.mulVec x) x ∧
          IsBasisPursuitSol A (A.mulVec x) z := by
  dsimp only
  set A := daviesGribonvalMatrix s
  have hrip : HasRIP A (2 * s) (1 / Real.sqrt 2) := by
    simpa only [A, daviesGribonvalMatrix, mul_zero, add_zero] using
      daviesGribonvalShifted_hasRIP hs le_rfl zero_le_one
  obtain ⟨hx_sp, hx_ne0, hzx, hAz, hl1_x, hl1_z0⟩ := daviesGribonvalShifted_bp_pair hs le_rfl
  set u := dgCanonVec s 0
  set S₀ := dgHeadSet s
  set x := restrictSupport S₀ u
  set z := -restrictSupport S₀ᶜ u
  have hl1_z : l1Norm z = (s : ℝ) := by simpa only [add_zero, div_one] using hl1_z0
  have hnotNSP : ¬ HasNullSpaceProperty A s := fun hnsp => by
    have hune : u ≠ 0 := fun h0 => hx_ne0 <| funext fun j => by
      simp only [x, h0, restrictSupport, Pi.zero_apply, ite_self]
    have hlt := hnsp u (daviesGribonvalShifted_mulVec_canon hs le_rfl) hune S₀ (dgHeadSet_card s).le
    linarith [l1Norm_neg (restrictSupport S₀ᶜ u)]
  exact ⟨hrip, fun _ hδ => daviesGribonvalMatrix_rip_tight hs hδ, hnotNSP, x, z, hx_sp, hx_ne0,
    hzx,
    ⟨rfl, fun w hw => hl1_x.symm ▸ daviesGribonvalMatrix_l1_min hs w hw⟩,
    ⟨hAz, fun w hw => hl1_z.symm ▸ daviesGribonvalMatrix_l1_min hs w hw⟩⟩

/-- **Strict Basis Pursuit failure at `δ_{2s} = 1 / √2 + ε`** ([DaviesGribonval2009],
[CaiZhang2014], Theorem 2.2): for every `s ≥ 1` and `ε > 0`,
`daviesGribonvalShifted s (min 1 (ε / 4))` has `2s`-RIP constant `1 / √2 + ε` yet admits a
nonzero `s`-sparse `x` and a vector `z` with `A z = A x` and strictly smaller `ℓ₁` norm
`l1Norm z < l1Norm x`. -/
theorem daviesGribonvalPerturbed_strict_failure {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    let A := daviesGribonvalShifted s (min 1 (ε / 4))
    HasRIP A (2 * s) (1 / Real.sqrt 2 + ε) ∧
      ∃ x z : Fin (4 * s) → ℝ,
        IsSparse s x ∧ x ≠ 0 ∧ A.mulVec z = A.mulVec x ∧
          l1Norm z < l1Norm x ∧ ¬ IsBasisPursuitSol A (A.mulVec x) x := by
  dsimp only
  set η := min 1 (ε / 4)
  have hη_pos : 0 < η := lt_min zero_lt_one (by linarith)
  have hrip : HasRIP (daviesGribonvalShifted s η) (2 * s) (1 / Real.sqrt 2 + ε) :=
    (daviesGribonvalShifted_hasRIP hs hη_pos.le (min_le_left _ _)).mono le_rfl
      (by linarith [min_le_right (1 : ℝ) (ε / 4)])
  obtain ⟨hx_sp, hx_ne0, _, hAz, hl1_x, hl1_z⟩ := daviesGribonvalShifted_bp_pair hs hη_pos.le
  have hlt_val : (s : ℝ) / (1 + η) < (s : ℝ) := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + η)]
    nlinarith [(Nat.cast_pos (α := ℝ)).mpr hs]
  rw [← hl1_z, ← hl1_x] at hlt_val
  exact ⟨hrip, _, _, hx_sp, hx_ne0, hAz, hlt_val, fun hsol => not_lt_of_ge (hsol.2 _ hAz) hlt_val⟩

end Cslib.CompressedSensing
