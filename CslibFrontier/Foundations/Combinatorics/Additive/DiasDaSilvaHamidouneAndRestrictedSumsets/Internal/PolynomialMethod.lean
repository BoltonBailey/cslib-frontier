/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.DiasDaSilvaHamidouneAndRestrictedSumsets.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Vandermonde

import CslibFrontier.Tactic.TotalDegree
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Internal Polynomial-Method, Vandermonde, and Restricted-Sumset Spine

Internal Layer-A machinery for `DiasDaSilvaHamidouneAndRestrictedSumsets`: leading-term
Combinatorial Nullstellensatz, the Alon–Nathanson–Ruzsa weighted theorem, Vandermonde–multinomial
determinant identities (via Mathlib's `Polynomial.descPochhammer`), characteristic-`p`/zero
nonvanishing coefficient lemmas, and basic restricted-sumset helpers. Privately imported only.

## Main results

* `Internal.exists_eval_add_ne_zero_of_coeff_ne_zero`: leading-term Combinatorial Nullstellensatz.
* `Internal.card_weightedPolyRestrictedSumset_ge_proof`: Alon–Nathanson–Ruzsa weighted bound.
* `Internal.factorial_mul_coeff_weighted_sum_pow_mul_vandermonde_general`,
  `Internal.det_weighted_descFactorial_eq`: Vandermonde–multinomial determinant identities.
* `Internal.exists_subset_weightedPolyRestrictedSumset_card_ge`: unified subset-extraction wrapper.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive.Internal

open scoped BigOperators

private theorem equivFunOnFinite_symm_degree {k : ℕ} (d : Fin k → ℕ) :
    (Finsupp.equivFunOnFinite.symm d).degree = ∑ i : Fin k, d i := by
  change (Finsupp.equivFunOnFinite.symm d).sum (fun _ e => e) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

/-- Coefficient of `X^d` in `∏ X_i^{f_i}` over `Fin k` is `1` iff `f = d` pointwise. -/
theorem coeff_prod_X_pow_equivFunOnFinite {R : Type*} [CommRing R] {k : ℕ} (f d : Fin k → ℕ) :
    (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ f i).coeff
      (Finsupp.equivFunOnFinite.symm d) = if ∀ i : Fin k, f i = d i then 1 else 0 := by
  have hiff : Finsupp.equivFunOnFinite.symm d = Finsupp.indicator Finset.univ (fun i _ => f i) ↔
      ∀ i : Fin k, f i = d i := by
    refine ⟨fun h i => by simpa using (DFunLike.congr_fun h i).symm, fun h => ?_⟩
    ext i
    simpa using (h i).symm
  rw [MvPolynomial.coeff_prod_X_pow]
  simp only [hiff]

/-- Multiplying two monomial products `∏ X_i^{e_i}` and `∏ X_i^{s_i}` adds exponents pointwise. -/
theorem prod_X_pow_mul_prod_X_pow {R : Type*} [CommRing R] {k : ℕ} (e s : Fin k → ℕ) :
    (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ e i) *
        (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ s i) =
      ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ (e i + s i) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => (pow_add _ _ _).symm

/-- Expanding `∏ (f x + C (c x))` yields `∏ f x` plus a zero or strictly lower-degree remainder. -/
theorem prod_add_C_eq_prod_add_rem {K : Type*} [CommRing K] {ι σ : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ K) (hf : ∀ x ∈ s, (f x).totalDegree ≤ 1)
    (c : ι → K) :
    ∃ R : MvPolynomial σ K,
      (∏ x ∈ s, (f x + MvPolynomial.C (c x))) = (∏ x ∈ s, f x) + R ∧
      (R = 0 ∨ R.totalDegree < s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, Or.inl rfl⟩
  | @insert a s ha ih =>
    have hfs : ∀ x ∈ s, (f x).totalDegree ≤ 1 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    obtain ⟨R, hprod, hR⟩ := ih hfs
    have hfa : (f a).totalDegree ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hprod_deg : (∏ x ∈ s, f x).totalDegree ≤ s.card := by total_degree
    refine ⟨f a * R + MvPolynomial.C (c a) * (∏ x ∈ s, f x) + MvPolynomial.C (c a) * R,
      by rw [Finset.prod_insert ha, Finset.prod_insert ha, hprod]; ring, Or.inr ?_⟩
    rw [Finset.card_insert_of_notMem ha]
    refine Nat.lt_succ_of_le ?_
    rcases hR with rfl | hdeg
    · simp only [mul_zero, add_zero]
      total_degree
    · total_degree

/-- Leading-term Combinatorial Nullstellensatz: if `M.totalDegree ≤ ∑ d_i`, `R` is zero or has
total degree `< ∑ d_i`, `[X^d] M ≠ 0`, and `d_i < |A_i|`, then `M + R` is nonzero on `∏ A_i`. -/
theorem exists_eval_add_ne_zero_of_coeff_ne_zero {K : Type*} [Field K] {k : ℕ}
    {M R : MvPolynomial (Fin k) K} {d : Fin k → ℕ} {A : Fin k → Finset K}
    (hM_deg : M.totalDegree ≤ ∑ i : Fin k, d i)
    (hR_deg : R = 0 ∨ R.totalDegree < ∑ i : Fin k, d i)
    (hM_coeff : M.coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0)
    (hdA : ∀ i : Fin k, d i < (A i).card) :
    ∃ a : Fin k → K, (∀ i : Fin k, a i ∈ A i) ∧ MvPolynomial.eval a (M + R) ≠ 0 := by
  let t : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm d
  have ht_deg : t.degree = ∑ i : Fin k, d i := equivFunOnFinite_symm_degree d
  have hR_coeff : R.coeff t = 0 := by
    rcases hR_deg with rfl | hlt
    · simp
    · by_contra hne
      have hle : t.degree ≤ R.totalDegree :=
        MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      omega
  have hcoeff : (M + R).coeff t ≠ 0 := by
    rw [AddMonoidAlgebra.coeff_add, add_apply, hR_coeff, add_zero]
    exact hM_coeff
  have hdeg_le : (M + R).totalDegree ≤ t.degree := by
    rcases hR_deg with rfl | hlt
    · total_degree [ht_deg, add_zero]
    · total_degree [ht_deg]
  exact MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero (M + R) t hcoeff
    (le_antisymm hdeg_le (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)))
    A hdA

/-- Proof of `card_weightedPolyRestrictedSumset_ge`. -/
theorem card_weightedPolyRestrictedSumset_ge_proof {K : Type*} [Field K] [DecidableEq K]
    {k N : ℕ} (α : Fin k → K) (A : Fin k → Finset K) (hA : ∀ i : Fin k, (A i).Nonempty)
    (Q : MvPolynomial (Fin k) K) (hdeg : N + Q.totalDegree = ∑ i : Fin k, ((A i).card - 1))
    (hcoeff : ((∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N * Q).coeff
      (Finsupp.equivFunOnFinite.symm fun i => (A i).card - 1) ≠ 0) :
    N + 1 ≤ (weightedPolyRestrictedSumset α A Q).card := by
  by_contra hlt
  let E : Finset K := weightedPolyRestrictedSumset α A Q
  have hE_le : E.card ≤ N := Nat.le_of_not_lt fun h => hlt h
  let L : MvPolynomial (Fin k) K := ∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i
  have hL : L.totalDegree ≤ 1 := by total_degree
  obtain ⟨R, hprod_add, hR⟩ := prod_add_C_eq_prod_add_rem E (fun _ => L) (fun _ _ => hL) (- ·)
  have hP_split : (∏ e ∈ E, (L - MvPolynomial.C e)) * L ^ (N - E.card) * Q =
      L ^ N * Q + R * L ^ (N - E.card) * Q := by
    rw [Finset.prod_congr rfl fun e _ => by rw [sub_eq_add_neg, ← map_neg], hprod_add,
      Finset.prod_const, add_mul, add_mul, ← pow_add, Nat.add_sub_of_le hE_le]
  have hrem_deg : R * L ^ (N - E.card) * Q = 0 ∨
      (R * L ^ (N - E.card) * Q).totalDegree < ∑ i : Fin k, ((A i).card - 1) :=
    hR.elim (fun h0 => Or.inl (by simp [h0])) fun hRdeg => Or.inr (by
      have : (R * L ^ (N - E.card) * Q).totalDegree ≤
          R.totalDegree + (N - E.card) + Q.totalDegree := by total_degree
      omega)
  obtain ⟨a, haA, haP⟩ := exists_eval_add_ne_zero_of_coeff_ne_zero
    (M := L ^ N * Q) (R := R * L ^ (N - E.card) * Q) (d := fun i => (A i).card - 1) (A := A)
    (by total_degree) hrem_deg hcoeff (fun i => Nat.sub_lt (hA i).card_pos Nat.one_pos)
  rw [← hP_split] at haP
  have hs_mem : (∑ i : Fin k, α i * a i) ∈ E := Finset.mem_image.mpr
    ⟨a, Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr haA, fun hQ0 => haP (by simp [map_mul, hQ0])⟩, rfl⟩
  have hprod_zero : MvPolynomial.eval a (∏ e ∈ E, (L - MvPolynomial.C e)) = 0 :=
    (map_prod _ _ _).trans
      (Finset.prod_eq_zero hs_mem (by simp [L, map_sub, map_sum, map_mul]))
  exact haP (by simp [map_mul, hprod_zero])

/-- `weightedPolyRestrictedSumset` with unit weights equals `polyRestrictedSumset`. -/
theorem weightedPolyRestrictedSumset_one {K : Type*} [CommRing K] [DecidableEq K] {k : ℕ}
    (A : Fin k → Finset K) (Q : MvPolynomial (Fin k) K) :
    weightedPolyRestrictedSumset (fun _ : Fin k => (1 : K)) A Q = polyRestrictedSumset A Q := by
  simp only [weightedPolyRestrictedSumset, polyRestrictedSumset, one_mul]

/-- `vandermondeMvPoly R k` expands over permutations as the Vandermonde determinant. -/
theorem vandermondeMvPoly_eq_sum_perm (R : Type*) [CommRing R] (k : ℕ) :
    vandermondeMvPoly R k =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) •
        ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ (σ i).val := by
  rw [show vandermondeMvPoly R k =
      (Matrix.vandermonde fun i : Fin k => (MvPolynomial.X i : MvPolynomial (Fin k) R)).det from
      (Matrix.det_vandermonde _).symm, ← Matrix.det_transpose, Matrix.det_apply]
  rfl

/-- Sum of `i.val` over `Fin k` is `k.choose 2`. -/
theorem sum_fin_val_eq_choose_two (k : ℕ) : (∑ i : Fin k, i.val) = k.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun n => n), Finset.sum_range_id, Nat.choose_two_right]

private theorem sum_perm_val_eq_choose_two {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (∑ i : Fin k, (σ i).val) = k.choose 2 := by
  rw [Equiv.sum_comp σ (fun i : Fin k => i.val), sum_fin_val_eq_choose_two]

private theorem sum_sub_eq_of_le {k N : ℕ} {d s : Fin k → ℕ}
    (hle : ∀ i : Fin k, s i ≤ d i) (hN : N + ∑ i : Fin k, s i = ∑ i : Fin k, d i) :
    ∑ i : Fin k, (d i - s i) = N := by
  have hadd : ∑ i : Fin k, ((d i - s i) + s i) = ∑ i : Fin k, d i :=
    Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
  rw [Finset.sum_add_distrib] at hadd
  omega

private theorem coeff_weighted_sum_pow_mul_prod_X_pow {R : Type*} [CommRing R] {k N : ℕ}
    (α : Fin k → R) (d s : Fin k → ℕ) (hN : N + ∑ i : Fin k, s i = ∑ i : Fin k, d i) :
    ((∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N *
        ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ s i).coeff
      (Finsupp.equivFunOnFinite.symm d) =
      if ∀ i : Fin k, s i ≤ d i then
        (Nat.multinomial Finset.univ (fun i => d i - s i) : R) *
          ∏ i : Fin k, α i ^ (d i - s i)
      else 0 := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul, MvPolynomial.coeff_sum]
  trans ∑ e ∈ Finset.univ.piAntidiag N,
      if ∀ i : Fin k, e i + s i = d i then
        (Nat.multinomial Finset.univ e : R) * ∏ i : Fin k, α i ^ e i
      else 0
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [show ((Nat.multinomial Finset.univ e : MvPolynomial (Fin k) R) *
          ∏ i : Fin k, (MvPolynomial.C (α i) * MvPolynomial.X i) ^ e i) *
        ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ s i =
        MvPolynomial.C ((Nat.multinomial Finset.univ e : R) * ∏ i : Fin k, α i ^ e i) *
          ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ (e i + s i) by
        simp only [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow, map_mul, map_natCast,
          mul_assoc, prod_X_pow_mul_prod_X_pow],
      MvPolynomial.coeff_C_mul, coeff_prod_X_pow_equivFunOnFinite]
    split_ifs <;> simp
  · split_ifs with hle
    · rw [Finset.sum_eq_single_of_mem (fun i => d i - s i)
        (Finset.mem_piAntidiag.mpr ⟨sum_sub_eq_of_le hle hN, fun i _ => Finset.mem_univ i⟩)]
      · exact ite_eq_left fun i => Nat.sub_add_cancel (hle i)
      · exact fun _ _ hne => ite_eq_right fun hall =>
          hne (funext fun i => eq_tsub_of_add_eq (hall i))
    · exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun hall =>
        hle fun i => Nat.le_of_add_left_le (hall i).le

/-- General Vandermonde–multinomial determinant identity:
`(∏ d_i!) [X^d]((∑ α_i X_i)^N Vand(X)) = N! det(d_i^{↓j} α_i^{d_i - j})`. -/
theorem factorial_mul_coeff_weighted_sum_pow_mul_vandermonde_general
    {R : Type*} [CommRing R] {k N : ℕ} (α : Fin k → R) (d : Fin k → ℕ)
    (hN : N + k.choose 2 = ∑ i : Fin k, d i) :
    (∏ i : Fin k, ((d i).factorial : R)) *
      (((∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N *
        vandermondeMvPoly R k).coeff (Finsupp.equivFunOnFinite.symm d)) =
      (N.factorial : R) *
        (Matrix.of fun i j : Fin k =>
          ((d i).descFactorial j.val : R) * α i ^ (d i - j.val)).det := by
  rw [vandermondeMvPoly_eq_sum_perm, Finset.mul_sum, MvPolynomial.coeff_sum, Finset.mul_sum,
    ← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul, smul_apply, zsmul_eq_mul, Units.smul_def,
    zsmul_eq_mul, mul_left_comm (∏ i : Fin k, ((d i).factorial : R)),
    mul_left_comm (N.factorial : R)]
  congr 1
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [coeff_weighted_sum_pow_mul_prod_X_pow α d (fun i => (σ i).val)
    (sum_perm_val_eq_choose_two σ ▸ hN)]
  split_ifs with hle
  · have hfac : (∏ i : Fin k, ((d i).factorial : R)) =
        (∏ i : Fin k, ((d i - (σ i).val).factorial : R)) *
          ∏ i : Fin k, ((d i).descFactorial (σ i).val : R) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [← Nat.cast_mul, Nat.factorial_mul_descFactorial (hle i)]
    have hmult : (∏ i : Fin k, ((d i - (σ i).val).factorial : R)) *
        (Nat.multinomial Finset.univ (fun i => d i - (σ i).val) : R) = (N.factorial : R) := by
      rw [← Nat.cast_prod, ← Nat.cast_mul, Nat.multinomial_spec,
        sum_sub_eq_of_le hle (sum_perm_val_eq_choose_two σ ▸ hN)]
    rw [hfac, Finset.prod_mul_distrib, mul_mul_mul_comm, hmult]
  · push Not at hle
    obtain ⟨i₀, hi₀⟩ := hle
    rw [mul_zero, Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [Nat.descFactorial_of_lt hi₀, Nat.cast_zero, zero_mul]), mul_zero]

/-- Determinant of falling factorials `(d_i)^{↓j}` equals the Vandermonde determinant of `d`. -/
theorem det_descFactorial_eq_det_vandermonde {k : ℕ} (d : Fin k → ℕ) :
    (Matrix.of fun i j : Fin k => ((d i).descFactorial j.val : ℤ)).det =
      (Matrix.vandermonde fun i : Fin k => (d i : ℤ)).det := by
  let U : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun s j => (descPochhammer ℤ j.val).coeff s.val
  have hmul : Matrix.of (fun i j : Fin k => ((d i).descFactorial j.val : ℤ)) =
      Matrix.vandermonde (fun i : Fin k => (d i : ℤ)) * U := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, U]
    rw [← descPochhammer_eval_eq_descFactorial ℤ (d i) j.val,
      Polynomial.eval_eq_sum_range' (n := k) (by rw [descPochhammer_natDegree]; exact j.isLt),
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hU_tri : U.BlockTriangular id := fun _ j hlt =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; exact hlt)
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun j _ => ?_
    have hlead : (descPochhammer ℤ j.val).leadingCoeff = 1 :=
      (monic_descPochhammer ℤ j.val).leadingCoeff
    rwa [Polynomial.leadingCoeff, descPochhammer_natDegree] at hlead
  rw [hmul, Matrix.det_mul, hU_det, mul_one]

/-- `k.choose 2 ≤ k * (c - 1)` whenever `k ≤ c`. -/
theorem choose_two_le_mul_pred {k c : ℕ} (hkc : k ≤ c) : k.choose 2 ≤ k * (c - 1) := by
  have h2 := Nat.two_mul_choose_two k
  have hle := Nat.mul_le_mul_left k (Nat.sub_le_sub_right hkc 1)
  omega

/-- Double product over `i < j` in `Fin k` rewritten as a product over filtered pairs. -/
theorem prod_Ioi_eq_prod_lt_pairs {M : Type*} [CommMonoid M] {k : ℕ} (f : Fin k → Fin k → M) :
    (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, f i j) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.fst < p.snd), f p.fst p.snd := by
  simp only [Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show Finset.Ioi i = Finset.univ.filter (i < ·) by ext j; simp, Finset.prod_filter]

private theorem prod_Ioi_sub_swap {R : Type*} [CommRing R] {k : ℕ} (α : Fin k → R) :
    (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (α j - α i)) =
      (-1 : R) ^ k.choose 2 * ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (α i - α j) := by
  have hcard : ∑ i : Fin k, (Finset.Ioi i).card = k.choose 2 := by
    have hbij : ∑ i : Fin k, (Finset.Ioi i).card = ∑ i : Fin k, (Fin.revPerm i).val :=
      Finset.sum_congr rfl fun i _ => by rw [Fin.card_Ioi, Fin.revPerm_apply, Fin.val_rev]; omega
    rw [hbij, Equiv.sum_comp Fin.revPerm (fun i : Fin k => i.val), sum_fin_val_eq_choose_two]
  have hflip : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (α j - α i)) =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((-1 : R) * (α i - α j)) :=
    Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => by ring
  rw [hflip]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum, hcard]

private theorem neg_one_pow_mul_self {R : Type*} [CommRing R] (m : ℕ) :
    (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- Sign of the reversal permutation `Fin.revPerm` on `Fin k`. -/
theorem sign_revPerm_int (k : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm (n := k)) : ℤ) = (-1 : ℤ) ^ k.choose 2 := by
  let v : Fin k → ℤ := fun i => (i.val : ℤ)
  have hdet_ne : (Matrix.vandermonde v).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ h => Fin.ext (Int.ofNat.inj h)
  have hperm : (Matrix.vandermonde (v ∘ Fin.revPerm)).det =
      (Equiv.Perm.sign (Fin.revPerm (n := k)) : ℤ) * (Matrix.vandermonde v).det := by
    change ((Matrix.vandermonde v).submatrix Fin.revPerm id).det = _
    rw [Matrix.det_permute]
    rfl
  have hdirect : (Matrix.vandermonde (v ∘ Fin.revPerm)).det =
      (-1 : ℤ) ^ k.choose 2 * (Matrix.vandermonde v).det := by
    rw [Matrix.det_vandermonde, Matrix.det_vandermonde, prod_Ioi_sub_swap v, ← mul_assoc,
      neg_one_pow_mul_self, one_mul]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, v, Fin.revPerm_apply, Fin.val_rev]
    have := i.isLt
    have := j.isLt
    omega
  exact mul_right_cancel₀ hdet_ne (hperm.symm.trans hdirect)

/-- Closed-form determinant of the equal-exponent weighted falling-factorial matrix (`k ≤ c`). -/
theorem det_weighted_descFactorial_eq {R : Type*} [CommRing R] {k c : ℕ}
    (hkc : k ≤ c) (α : Fin k → R) :
    (Matrix.of fun i j : Fin k => ((c - 1).descFactorial j.val : R) * α i ^ (c - 1 - j.val)).det =
      (∏ i : Fin k, α i ^ (c - k)) * (∏ j : Fin k, ((c - 1).descFactorial j.val : R)) *
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (α i - α j) := by
  let Vrev : Matrix (Fin k) (Fin k) R := (Matrix.vandermonde α).submatrix id Fin.revPerm
  let Mcol : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun i j => ((c - 1).descFactorial j.val : R) * Vrev i j
  have hmat :
      Matrix.of (fun i j : Fin k => ((c - 1).descFactorial j.val : R) * α i ^ (c - 1 - j.val)) =
        Matrix.of fun i j : Fin k => (α i ^ (c - k)) * Mcol i j := by
    ext i j
    simp only [Matrix.of_apply, Mcol, Vrev, Matrix.submatrix_apply, id_eq, Matrix.vandermonde_apply]
    rw [show c - 1 - j.val = (c - k) + (Fin.revPerm j).val by
      rw [Fin.revPerm_apply, Fin.val_rev]
      have := j.isLt
      omega, pow_add]
    ring
  rw [hmat, Matrix.det_mul_column, Matrix.det_mul_row, Matrix.det_permute', sign_revPerm_int,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Matrix.det_vandermonde, prod_Ioi_sub_swap α,
    ← mul_assoc ((-1 : R) ^ k.choose 2), neg_one_pow_mul_self, one_mul]
  ring

/-- Upper bound `(vandermondeMvPoly R k).totalDegree ≤ k.choose 2`. -/
theorem totalDegree_vandermondeMvPoly_le (R : Type*) [CommRing R] (k : ℕ) :
    (vandermondeMvPoly R k).totalDegree ≤ k.choose 2 := by
  total_degree [vandermondeMvPoly_eq_sum_perm, sum_perm_val_eq_choose_two]

/-- Exact total degree `(vandermondeMvPoly R k).totalDegree = k.choose 2` over nontrivial rings. -/
theorem totalDegree_vandermondeMvPoly (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    (vandermondeMvPoly R k).totalDegree = k.choose 2 := by
  refine le_antisymm (totalDegree_vandermondeMvPoly_le R k) ?_
  have hcoeff : (vandermondeMvPoly R k).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin k => i.val) = 1 := by
    rw [vandermondeMvPoly_eq_sum_perm, MvPolynomial.coeff_sum,
      Finset.sum_eq_single_of_mem (1 : Equiv.Perm (Fin k)) (Finset.mem_univ _)]
    · rw [AddMonoidAlgebra.coeff_smul, smul_apply, map_one, Units.val_one, one_zsmul,
        coeff_prod_X_pow_equivFunOnFinite]
      simp
    · intro σ _ hne
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_prod_X_pow_equivFunOnFinite,
        ite_eq_right fun h => hne (Equiv.ext fun i => Fin.ext (h i)), smul_zero]
  have hle : (Finsupp.equivFunOnFinite.symm fun i : Fin k => i.val).degree ≤
      (vandermondeMvPoly R k).totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (hcoeff.symm ▸ one_ne_zero))
  rwa [equivFunOnFinite_symm_degree, sum_fin_val_eq_choose_two] at hle

/-- Over a field, `vandermondeMvPoly K k` is nonzero at `a` iff `a` is injective. -/
theorem eval_vandermondeMvPoly_ne_zero_iff {K : Type*} [Field K] {k : ℕ} (a : Fin k → K) :
    MvPolynomial.eval a (vandermondeMvPoly K k) ≠ 0 ↔ Function.Injective a := by
  rw [show MvPolynomial.eval a (vandermondeMvPoly K k) = (Matrix.vandermonde a).det by
    simp [vandermondeMvPoly, Matrix.det_vandermonde, map_prod], Matrix.det_vandermonde_ne_zero_iff]

/-- Mapping `vandermondeMvPoly ℤ k` along `Int.castRingHom R` gives `vandermondeMvPoly R k`. -/
theorem map_vandermondeMvPoly (R : Type*) [CommRing R] (k : ℕ) :
    MvPolynomial.map (Int.castRingHom R) (vandermondeMvPoly ℤ k) = vandermondeMvPoly R k := by
  simp [vandermondeMvPoly, map_prod, map_sub]

/-- In prime characteristic `p`, `n! ≠ 0` whenever `n < p`. -/
theorem factorial_ne_zero_of_lt_charP {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {n : ℕ} (hn : n < p) : (n.factorial : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p, (Fact.out : p.Prime).dvd_factorial]
  omega

/-- In characteristic `p`, `(n : K) ≠ 0` whenever `0 < n < p`. -/
theorem natCast_ne_zero_of_pos_of_lt_charP {K : Type*} [Field K] {p : ℕ}
    [CharP K p] {n : ℕ} (hpos : 0 < n) (hlt : n < p) : (n : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  intro hdvd
  have := Nat.le_of_dvd hpos hdvd
  omega

private theorem coeff_sum_pow_mul_vandermonde_ne_zero_of_ne_zero {K : Type*} [Field K]
    {k N : ℕ} (d : Fin k → ℕ) (hN : N + k.choose 2 = ∑ i : Fin k, d i)
    (hN_ne : (N.factorial : K) ≠ 0)
    (hdiff : ∀ i : Fin k, ∀ j ∈ Finset.Ioi i, ((d j : K) - (d i : K)) ≠ 0) :
    ((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) K)) ^ N *
      vandermondeMvPoly K k).coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 := by
  have hZ := factorial_mul_coeff_weighted_sum_pow_mul_vandermonde_general
    (fun _ : Fin k => (1 : ℤ)) d hN
  simp only [map_one, one_mul, one_pow, mul_one] at hZ
  rw [det_descFactorial_eq_det_vandermonde, Matrix.det_vandermonde] at hZ
  have hmap := congrArg (Int.castRingHom K) hZ
  simp only [map_mul, map_prod, map_sub, map_natCast, ← MvPolynomial.coeff_map, map_pow, map_sum,
    MvPolynomial.map_X, map_vandermondeMvPoly] at hmap
  intro hzero
  rw [hzero, mul_zero] at hmap
  exact mul_ne_zero hN_ne (Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j hj => hdiff i j hj) hmap.symm

/-- Nonvanishing of `[X^d] ((∑ X_i)^N Vand(X))` in prime characteristic `p`. -/
theorem coeff_sum_pow_mul_vandermonde_ne_zero_charP {K : Type*} [Field K] {p k N : ℕ}
    [Fact p.Prime] [CharP K p] (d : Fin k → ℕ)
    (hN : N + k.choose 2 = ∑ i : Fin k, d i) (hNp : N < p)
    (hdiff : ∀ i : Fin k, ∀ j ∈ Finset.Ioi i, d i < d j ∧ d j - d i < p) :
    ((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) K)) ^ N *
      vandermondeMvPoly K k).coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 :=
  coeff_sum_pow_mul_vandermonde_ne_zero_of_ne_zero d hN (factorial_ne_zero_of_lt_charP hNp)
    fun i j hj => by
      have h := hdiff i j hj
      rw [← Nat.cast_sub h.left.le]
      exact natCast_ne_zero_of_pos_of_lt_charP (by omega) h.right

/-- Nonvanishing of `[X^d] ((∑ X_i)^N Vand(X))` in characteristic `0`. -/
theorem coeff_sum_pow_mul_vandermonde_ne_zero_charZero {K : Type*} [Field K] [CharZero K]
    {k N : ℕ} (d : Fin k → ℕ) (hN : N + k.choose 2 = ∑ i : Fin k, d i)
    (hstrict : ∀ i : Fin k, ∀ j ∈ Finset.Ioi i, d i < d j) :
    ((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) K)) ^ N *
      vandermondeMvPoly K k).coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 :=
  coeff_sum_pow_mul_vandermonde_ne_zero_of_ne_zero d hN
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)) fun i j hj => by
      have hij := hstrict i j hj
      rw [← Nat.cast_sub hij.le]
      exact Nat.cast_ne_zero.mpr (by omega)

/-- Unified subset-extraction wrapper for Vandermonde-restricted Alon–Nathanson–Ruzsa. -/
theorem exists_subset_weightedPolyRestrictedSumset_card_ge {K : Type*} [Field K] [DecidableEq K]
    {k N : ℕ} (α : Fin k → K) (A : Fin k → Finset K) (d : Fin k → ℕ)
    (hd : ∀ i : Fin k, d i + 1 ≤ (A i).card) (hsum : N + k.choose 2 = ∑ i : Fin k, d i)
    (hcoeff : ((∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N *
      vandermondeMvPoly K k).coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0) :
    ∃ S : Fin k → Finset K, (∀ i : Fin k, S i ⊆ A i) ∧
      N + 1 ≤ (weightedPolyRestrictedSumset α S (vandermondeMvPoly K k)).card := by
  choose S hSA hScard using fun i : Fin k => Finset.exists_subset_card_eq (hd i)
  have hfun : (fun i : Fin k => (S i).card - 1) = d := funext fun i => by rw [hScard i]; omega
  refine ⟨S, hSA, card_weightedPolyRestrictedSumset_ge_proof α S
    (fun i => Finset.card_pos.mp (by rw [hScard i]; exact Nat.succ_pos _)) (vandermondeMvPoly K k)
    (by rw [totalDegree_vandermondeMvPoly K k, hfun, hsum]) (by rwa [hfun])⟩

/-- Membership constructor for `restrictedSumset`. -/
theorem mem_restrictedSumset_of_ne {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A B : Finset G} {a b : G} (ha : a ∈ A) (hb : b ∈ B) (hne : a ≠ b) :
    a + b ∈ restrictedSumset A B :=
  Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne⟩, rfl⟩

/-- `polyRestrictedSumset` with Vandermonde restriction embeds in `restrictedKSumset`. -/
theorem polyRestrictedSumset_vandermonde_subset_restrictedKSumset {K : Type*} [Field K]
    [DecidableEq K] {k : ℕ} {A : Fin k → Finset K} {B : Finset K} (hAB : ∀ i : Fin k, A i ⊆ B) :
    polyRestrictedSumset A (vandermondeMvPoly K k) ⊆ restrictedKSumset k B := by
  intro s hs
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨haPi, hne⟩ := Finset.mem_filter.mp ha
  have hinj : Function.Injective a := (eval_vandermondeMvPoly_ne_zero_iff a).mp hne
  refine Finset.mem_image.mpr ⟨Finset.univ.image a, Finset.mem_powersetCard.mpr ⟨fun x hx => ?_,
    by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩,
    Finset.sum_image fun _ _ _ _ h => hinj h⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact hAB i (Fintype.mem_piFinset.mp haPi i)

/-- `weightedPolyRestrictedSumset` with Vandermonde restriction embeds in
`weightedRestrictedKSumset`. -/
theorem weightedPolyRestrictedSumset_vandermonde_subset_weightedRestrictedKSumset
    {K : Type*} [Field K] [DecidableEq K] {k : ℕ} (α : Fin k → K)
    {A : Fin k → Finset K} {B : Finset K} (hAB : ∀ i : Fin k, A i ⊆ B) :
    weightedPolyRestrictedSumset α A (vandermondeMvPoly K k) ⊆ weightedRestrictedKSumset α B := by
  intro s hs
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨haPi, hne⟩ := Finset.mem_filter.mp ha
  have hinj : Function.Injective a := (eval_vandermondeMvPoly_ne_zero_iff a).mp hne
  exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun i => hAB i (Fintype.mem_piFinset.mp haPi i),
      fun _ _ hij hEq => hij (hinj hEq)⟩, rfl⟩

/-- Monotonicity of `restrictedKSumset`. -/
theorem restrictedKSumset_mono {G : Type*} [AddCommMonoid G] [DecidableEq G] {k : ℕ}
    {A B : Finset G} (h : A ⊆ B) : restrictedKSumset k A ⊆ restrictedKSumset k B :=
  Finset.image_subset_image (Finset.powersetCard_mono h)

/-- Monotonicity of `restrictedSumset`. -/
theorem restrictedSumset_mono {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A' A B' B : Finset G} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    restrictedSumset A' B' ⊆ restrictedSumset A B :=
  Finset.image_subset_image fun _ hp =>
    let ⟨hmem, hne⟩ := Finset.mem_filter.mp hp
    Finset.mem_filter.mpr ⟨Finset.product_subset_product hA hB hmem, hne⟩

/-- Monotonicity of `weightedRestrictedKSumset`. -/
theorem weightedRestrictedKSumset_mono {R : Type*} [CommSemiring R] [DecidableEq R]
    {k : ℕ} (α : Fin k → R) {A' A : Finset R} (h : A' ⊆ A) :
    weightedRestrictedKSumset α A' ⊆ weightedRestrictedKSumset α A :=
  Finset.image_subset_image fun _ ha =>
    let ⟨hpi, hinj⟩ := Finset.mem_filter.mp ha
    Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun i => h (Fintype.mem_piFinset.mp hpi i), hinj⟩

/-- Commutativity of `restrictedSumset`. -/
theorem restrictedSumset_comm {G : Type*} [AddCommMonoid G] [DecidableEq G] (A B : Finset G) :
    restrictedSumset A B = restrictedSumset B A := by
  ext s
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hne⟩, h⟩ => ⟨(b, a), ⟨⟨hb, ha⟩, hne.symm⟩, (add_comm b a).trans h⟩,
    fun ⟨⟨b, a⟩, ⟨⟨hb, ha⟩, hne⟩, h⟩ => ⟨(a, b), ⟨⟨ha, hb⟩, hne.symm⟩, (add_comm a b).trans h⟩⟩

/-- `A ˆ+ A = 2^∧ A`. -/
theorem restrictedSumset_self_eq_restrictedKSumset_two {G : Type*} [AddCommMonoid G]
    [DecidableEq G] (A : Finset G) : restrictedSumset A A = restrictedKSumset 2 A := by
  ext s
  simp only [restrictedSumset, restrictedKSumset, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_powersetCard]
  refine ⟨fun ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hne⟩, h⟩ =>
    ⟨{a, b}, ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb), Finset.card_pair hne⟩,
      (Finset.sum_pair hne).trans h⟩, fun ⟨T, ⟨hTA, hT2⟩, h⟩ => ?_⟩
  obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hT2
  exact ⟨(a, b), ⟨⟨hTA (by simp), hTA (by simp)⟩, hne⟩,
    (Finset.sum_pair (f := id) hne).symm.trans h⟩

/-- `0^∧ A = {0}`. -/
theorem restrictedKSumset_zero {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G) :
    restrictedKSumset 0 A = {0} := by
  simp [restrictedKSumset]

/-- `|A|^∧ A` is nonempty (it contains `∑ x ∈ A, x`). -/
theorem restrictedKSumset_card_nonempty {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) : (restrictedKSumset A.card A).Nonempty :=
  ⟨∑ x ∈ A, x, Finset.mem_image.mpr
    ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl A, rfl⟩, rfl⟩⟩

end Cslib.Combinatorics.Additive.Internal
