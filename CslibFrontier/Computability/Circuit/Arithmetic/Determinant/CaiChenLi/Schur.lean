/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.CaiChenLi.Preimages

/-!
# Case 1 preimage `cclW` and Schur complement for the two-parameter permanent deformation

For this library's two-parameter permanent deformation in characteristic `≠ 2`, this internal
helper module proves the Case 1 preimage identity
`(cclH K n 0).mulVec (cclW K n k) = (cclH K n 1).mulVec (cclV K n k)` and computes the uniform
Schur complement matrix entry `ccl_schur_entry` on `ker (cclH K n 0)`.

## Main results

* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclH_zero_mulVec_cclW`: order-0 preimage identity
  `(cclH K n 0).mulVec (cclW K n k) = (cclH K n 1).mulVec (cclV K n k)`.
* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.ccl_schur_entry`: closed-form entry formula for the
  order-2 Schur complement on `ker (cclH K n 0)`.
-/

public section

namespace Cslib.Circuits.Arithmetic.CaiChenLi.Internal

/-! ### Explicit preimage `H₀ *ᵥ w_k = H₁ *ᵥ v_k` -/

private lemma cclW_diag_eq_zero {K : Type*} [Field K] {n : ℕ} {k : Fin n} (hk : 2 ≤ k.val)
    {i : Fin n} (hi : i.val ≠ 0) : cclW K n k (i, i) = 0 := by
  by_cases h1 : i.val = 1
  · simp only [cclW, h1, one_ne_zero, show ¬(2 ≤ 1) by omega,
      show i ≠ k from fun e => by omega, and_false, false_and, or_self, ↓reduceIte]
  · by_cases hik : i = k
    · subst hik
      simp only [cclW, hi, h1, hk, and_false, false_and, or_self, and_self, ↓reduceIte]
    · simp only [cclW, hi, h1, hik, and_false, false_and, or_self, ↓reduceIte]

/-- Entry formulas for `cclW K n k` on `{0} ∪ {1} ∪ {k} ∪ ((cclT n).erase k)`. -/
private lemma cclW_entries {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {k : Fin n} (hk : 2 ≤ k.val) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    cclW K n k (cclZ0 hn, cclZ0 hn) = (s - 1) * ((m - 1) * (s + 2) + 2) / (s * (s + 1)) ∧
    cclW K n k (cclZ0 hn, cclZ1Idx hn) = (m + 1) / (s + 1) ∧
    cclW K n k (cclZ0 hn, k) = -((m - 1) * s + (m + 3)) / (2 * (s + 1)) ∧
    cclW K n k (cclZ1Idx hn, k) = (s - 1) / (s + 1) ∧
    cclW K n k (cclZ1Idx hn, cclZ1Idx hn) = 0 ∧
    cclW K n k (k, k) = 0 ∧
    (∀ i ∈ (cclT n).erase k, cclW K n k (cclZ0 hn, i) = (s - 1) / (2 * (s + 1))) ∧
    (∀ i ∈ (cclT n).erase k, cclW K n k (cclZ1Idx hn, i) = s / (s + 1)) ∧
    (∀ i ∈ (cclT n).erase k, cclW K n k (k, i) = -(1 / 2)) ∧
    (∀ i ∈ (cclT n).erase k, ∀ j ∈ (cclT n).erase k, cclW K n k (i, j) = 0) := by
  intro s m
  have hk0 : k.val ≠ 0 := by omega
  have hk1 : k.val ≠ 1 := by omega
  refine ⟨by simp only [cclW, cclZ0, and_self, ↓reduceIte, m, s]; ring,
    by simp only [cclW, cclZ0, cclZ1Idx, one_ne_zero, and_false, and_self, true_or,
         ↓reduceIte, m, s]
       ring,
    by simp only [cclW, cclZ0, hk0, hk1, and_false, or_self, and_self, true_or, ↓reduceIte, m, s]
       ring,
    by simp only [cclW, cclZ1Idx, one_ne_zero, hk0, hk1, and_false, false_and, or_self,
      and_self, true_or, ↓reduceIte, s],
    cclW_diag_eq_zero hk one_ne_zero, cclW_diag_eq_zero hk hk0,
    fun i hi => by
      have ⟨hik, hiT⟩ := Finset.mem_erase.1 hi
      have hi2 := (Finset.mem_filter.1 hiT).2
      simp only [cclW, cclZ0, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, hik, hi2,
        and_false, or_self, and_self, true_or, ↓reduceIte, s],
    fun i hi => by
      have ⟨hik, hiT⟩ := Finset.mem_erase.1 hi
      have hi2 := (Finset.mem_filter.1 hiT).2
      simp only [cclW, cclZ1Idx, one_ne_zero, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
        hik, hi2, and_false, false_and, or_self, and_self, true_or, ↓reduceIte, s],
    fun i hi => by
      have ⟨hik, hiT⟩ := Finset.mem_erase.1 hi
      have hi2 := (Finset.mem_filter.1 hiT).2
      simp only [cclW, hk0, hk1, hk, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
        hik, Ne.symm hik, hi2, and_false, false_and, or_self, and_self, or_true, ↓reduceIte],
    fun i hi j hj => by
      have ⟨hik, hiT⟩ := Finset.mem_erase.1 hi
      have ⟨hjk, hjT⟩ := Finset.mem_erase.1 hj
      have hi2 := (Finset.mem_filter.1 hiT).2
      have hj2 := (Finset.mem_filter.1 hjT).2
      simp only [cclW, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, hik,
        show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, hjk,
        and_false, false_and, or_self, ↓reduceIte]⟩

private lemma cclW_scaled_entries {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (h2 : (2 : K) ≠ 0) {k : Fin n} (hk : 2 ≤ k.val) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    let D := cclDiagWeight K (n := n)
    let u' : Fin n × Fin n → RatFunc K := fun p => cclW K n k p / (D p.1 * D p.2)
    let row : Fin n → RatFunc K := fun x =>
      if x.val = 0 then (m - 1) * (s - 1) / s
      else if x.val = 1 then m / s
      else if x = k then -((m - 1) * s + 1) / s
      else 0
    (u' (cclZ1Idx hn, k) = (s - 1) / (s * (s + 1))) ∧
    (∀ i ∈ (cclT n).erase k, u' (cclZ1Idx hn, i) = 1 / (s + 1)) ∧
    (∀ i ∈ (cclT n).erase k, u' (k, i) = -(1 / 2)) ∧
    (∀ i ∈ (cclT n).erase k, ∀ j ∈ (cclT n).erase k, u' (i, j) = 0) ∧
    (∀ x : Fin n, ∑ q : Fin n, u' (x, q) = row x) := by
  intro s m D u' row
  have hden : (2 : RatFunc K) ≠ 0 ∧ (RatFunc.X : RatFunc K) ≠ 0 ∧
      (RatFunc.X : RatFunc K) + 1 ≠ 0 :=
    ⟨ccl_two_ne_zero h2, RatFunc.X_ne_zero, ccl_X_add_one_ne_zero⟩
  have hk0 : k.val ≠ 0 := by omega
  have hk1 : k.val ≠ 1 := by omega
  obtain ⟨h00, h01, h0k, h1k, h11, hkk, h0i, h1i, hki, hij⟩ := cclW_entries (K := K) hn hk
  have hu'_sym : ∀ p, u' (p.2, p.1) = u' p := fun p => by simp only [u', cclW_transpose, mul_comm]
  have hZ0 : (cclZ0 hn).val ≠ 1 := Nat.zero_ne_one
  have hD0 : D (cclZ0 hn) = 1 := cclD_of_ne_one hZ0
  have hDk : D k = 1 := cclD_of_ne_one hk1
  have hu'_00 : u' (cclZ0 hn, cclZ0 hn) = (s - 1) * ((m - 1) * (s + 2) + 2) / (s * (s + 1)) := by
    simp only [u', h00, hD0, mul_one, div_one, m, s]
  have hu'_01 : u' (cclZ0 hn, cclZ1Idx hn) = (m + 1) / (s * (s + 1)) := by
    simp only [u', D, h01, cclD_of_ne_one hZ0, cclD_one_eq hn, one_mul, m, s]
    field_simp [hden.2.1, hden.2.2]
  have hu'_0k : u' (cclZ0 hn, k) = -((m - 1) * s + (m + 3)) / (2 * (s + 1)) := by
    simp only [u', h0k, hD0, hDk, mul_one, div_one, m, s]
  have hu'_1k : u' (cclZ1Idx hn, k) = (s - 1) / (s * (s + 1)) := by
    simp only [u', D, h1k, cclD_one_eq hn, cclD_of_ne_one hk1, mul_one, s]
    field_simp [hden.2.1, hden.2.2]
  have hu'_0i : ∀ i ∈ (cclT n).erase k, u' (cclZ0 hn, i) = (s - 1) / (2 * (s + 1)) := fun i hi => by
    have hi2 := (Finset.mem_filter.1 (Finset.mem_erase.1 hi).2).2
    simp only [u', D, h0i i hi, cclD_of_ne_one hZ0,
      cclD_of_ne_one (by omega : i.val ≠ 1), mul_one, div_one, s]
  have hu'_1i : ∀ i ∈ (cclT n).erase k, u' (cclZ1Idx hn, i) = 1 / (s + 1) := fun i hi => by
    have hi2 := (Finset.mem_filter.1 (Finset.mem_erase.1 hi).2).2
    simp only [u', D, h1i i hi, cclD_one_eq hn, cclD_of_ne_one (by omega : i.val ≠ 1), mul_one, s]
    field_simp [hden.2.1, hden.2.2]
  have hu'_ki : ∀ i ∈ (cclT n).erase k, u' (k, i) = -(1 / 2) := fun i hi => by
    have hi2 := (Finset.mem_filter.1 (Finset.mem_erase.1 hi).2).2
    simp only [u', D, hki i hi, cclD_of_ne_one hk1,
      cclD_of_ne_one (by omega : i.val ≠ 1), mul_one, div_one]
  have hu'_ij : ∀ i ∈ (cclT n).erase k, ∀ j ∈ (cclT n).erase k, u' (i, j) = 0 :=
    fun i hi j hj => by simp only [u', hij i hi j hj, zero_div]
  refine ⟨hu'_1k, hu'_1i, hu'_ki, hu'_ij, fun x => ?_⟩
  by_cases hx0 : x.val = 0
  · obtain rfl : x = cclZ0 hn := Fin.ext hx0
    rw [sum_fin_split3 hn hk, hu'_00, hu'_01, hu'_0k,
      Finset.sum_congr rfl hu'_0i, sum_cclT_erase_const hn hk]
    simp only [row, cclZ0, ↓reduceIte, m, s]
    field_simp [hden.1, hden.2.1, hden.2.2]; ring
  · by_cases hx1 : x.val = 1
    · obtain rfl : x = cclZ1Idx hn := Fin.ext hx1
      rw [sum_fin_split3 hn hk, hu'_sym (cclZ0 hn, cclZ1Idx hn), hu'_01,
        show u' (cclZ1Idx hn, cclZ1Idx hn) = 0 by simp only [u', h11, zero_div],
        hu'_1k, Finset.sum_congr rfl hu'_1i, sum_cclT_erase_const hn hk]
      simp only [row, cclZ1Idx, one_ne_zero, ↓reduceIte, m, s]
      field_simp [hden.1, hden.2.1, hden.2.2]; ring
    · by_cases hxk : x = k
      · subst x
        rw [sum_fin_split3 hn hk, hu'_sym (cclZ0 hn, k), hu'_0k,
          hu'_sym (cclZ1Idx hn, k), hu'_1k,
          show u' (k, k) = 0 by simp only [u', hkk, zero_div],
          Finset.sum_congr rfl hu'_ki, sum_cclT_erase_const hn hk]
        simp only [row, hk0, hk1, ↓reduceIte, m, s]
        field_simp [hden.1, hden.2.1, hden.2.2]; ring
      · have hxT : x ∈ (cclT n).erase k :=
          Finset.mem_erase.2 ⟨hxk, cclFin_mem_cclT_of_ge (by omega)⟩
        rw [sum_fin_split3 hn hk, hu'_sym (cclZ0 hn, x), hu'_0i x hxT,
          hu'_sym (cclZ1Idx hn, x), hu'_1i x hxT, hu'_sym (k, x), hu'_ki x hxT,
          Finset.sum_eq_zero (hu'_ij x hxT)]
        simp only [row, hx0, hx1, hxk, ↓reduceIte, s]
        field_simp [hden.1, hden.2.1, hden.2.2]; ring

/-- Explicit preimage `H₀ *ᵥ w_k = H₁ *ᵥ v_k` for `2 ≤ k.val` when `2 ≠ 0`. -/
theorem cclH_zero_mulVec_cclW {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) (h2 : (2 : K) ≠ 0)
    (k : Fin n) (hk : 2 ≤ k.val) :
    (cclH K n 0).mulVec (cclW K n k) = (cclH K n 1).mulVec (cclV K n k) := by
  let s : RatFunc K := RatFunc.X
  let m : RatFunc K := (n : RatFunc K) - 2
  let row : Fin n → RatFunc K := fun x =>
    if x.val = 0 then (m - 1) * (s - 1) / s
    else if x.val = 1 then m / s
    else if x = k then -((m - 1) * s + 1) / s
    else 0
  have hk0 : k.val ≠ 0 := by omega
  have hk1 : k.val ≠ 1 := by omega
  obtain ⟨hu'_1k, hu'_1i, hu'_ki, hu'_ij, hrow⟩ := cclW_scaled_entries hn h2 hk
  refine cclH_zero_mulVec_eq_of_row_sums hn (cclW_transpose k)
    (cclH_mulVec_transpose (cclV_transpose k))
    (fun _ hi => cclW_diag_eq_zero hk hi) row hrow ?_ ?_ ?_ ?_ ?_
  · rw [sum_fin_split3 hn hk, Finset.sum_eq_zero fun i hi => by
      have ⟨hik, hiT⟩ := Finset.mem_erase.1 hi
      have hi2 := (Finset.mem_filter.1 hiT).2
      simp only [row, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, hik, ↓reduceIte]]
    simp only [row, cclZ0, cclZ1Idx, one_ne_zero, hk0, hk1, ↓reduceIte, add_zero, m, s]
    field_simp [RatFunc.X_ne_zero (K := K)]; ring
  · simp only [cclH_one_mulVec_cclV_apply hn hk, cclZ0, and_self, ↓reduceIte]
  · intro x hx
    by_cases hx1 : x.val = 1
    · simp only [row, cclH_one_mulVec_cclV_apply hn hk, cclZ0, hx1,
        one_ne_zero, zero_ne_one, and_false, and_self, true_or, ↓reduceIte, m, s]
      field_simp [RatFunc.X_ne_zero (K := K)]
    · by_cases hxk : x = k
      · subst x
        simp only [row, cclH_one_mulVec_cclV_apply hn hk, cclZ0, hk0, hk1,
          and_false, or_self, and_self, true_or, ↓reduceIte, m, s]
        field_simp [RatFunc.X_ne_zero (K := K)]
      · simp only [row, cclH_one_mulVec_cclV_apply hn hk, cclZ0, hx, hx1, hxk, zero_ne_one,
          show (⟨0, by omega⟩ : Fin n) ≠ k from fun e => hk0 (congrArg Fin.val e.symm),
          and_false, false_and, or_self, and_self, ↓reduceIte, mul_zero]
  · intro x hx
    by_cases hx1 : x.val = 1
    · obtain rfl : x = cclZ1Idx hn := Fin.ext hx1
      rw [cclD_one_eq hn]
      simp only [row, cclH_one_mulVec_cclV_apply hn hk, cclZ1Idx, one_ne_zero,
        and_false, false_and, or_self, and_self, ↓reduceIte, m, s]
      field_simp [RatFunc.X_ne_zero (K := K)]
    · by_cases hxk : x = k
      · subst x
        simp only [row, cclH_one_mulVec_cclV_apply hn hk, cclD_of_ne_one hk1, hk0, hk1,
          and_false, false_and, or_self, and_self, ↓reduceIte, m, s]
        field_simp [RatFunc.X_ne_zero (K := K)]
      · simp only [row, cclH_one_mulVec_cclV_apply hn hk, hx, hx1, hxk,
          and_false, false_and, or_self, ↓reduceIte, mul_zero]
  · intro i j hi hj hlt
    have hij : i ≠ j := fun e => by omega
    dsimp only at hu'_1k hu'_1i hu'_ki hu'_ij ⊢
    by_cases hi1 : i.val = 1
    · obtain rfl : i = cclZ1Idx hn := Fin.ext hi1
      have hj2 : 2 ≤ j.val := by omega
      by_cases hjk : j = k
      · subst j
        rw [hu'_1k, cclD_one_eq hn, cclD_of_ne_one hk1]
        simp only [row, cclH_one_mulVec_cclV_apply hn hk, cclZ1Idx, one_ne_zero, hk0, hk1,
          show (⟨1, by omega⟩ : Fin n) ≠ k from fun e => hk1 (congrArg Fin.val e.symm),
          and_false, false_and, or_self, and_self, true_or, ↓reduceIte, m, s]
        field_simp [ccl_two_ne_zero h2, RatFunc.X_ne_zero, ccl_X_add_one_ne_zero]; ring
      · rw [hu'_1i j (Finset.mem_erase.2 ⟨hjk, cclFin_mem_cclT_of_ge hj2⟩), cclD_one_eq hn,
          cclD_of_ne_one (by omega : j.val ≠ 1)]
        simp only [row, cclH_one_mulVec_cclV_apply hn hk, cclZ1Idx, one_ne_zero, hj,
          show j.val ≠ 1 by omega, hj2, hjk,
          and_false, or_self, and_self, true_or, ↓reduceIte, m, s]
        field_simp [ccl_two_ne_zero h2, RatFunc.X_ne_zero, ccl_X_add_one_ne_zero]; ring
    · have hi2 : 2 ≤ i.val := by omega
      have hj2 : 2 ≤ j.val := by omega
      by_cases hik : i = k
      · subst i
        rw [hu'_ki j (Finset.mem_erase.2 ⟨hij.symm, cclFin_mem_cclT_of_ge hj2⟩),
          cclD_of_ne_one hi1, cclD_of_ne_one (by omega : j.val ≠ 1)]
        simp only [row, cclH_one_mulVec_cclV_apply hn hk, hk0, hk1, hj,
          show j.val ≠ 1 by omega, hj2, hij.symm,
          and_false, false_and, or_self, and_self, or_true, ↓reduceIte, m, s]
        field_simp [ccl_two_ne_zero h2, RatFunc.X_ne_zero, ccl_X_add_one_ne_zero]; ring
      · have hiT : i ∈ (cclT n).erase k := Finset.mem_erase.2 ⟨hik, cclFin_mem_cclT_of_ge hi2⟩
        by_cases hjk : j = k
        · subst j
          rw [cclW_transpose k (k, i), mul_comm (cclDiagWeight K i), hu'_ki i hiT,
            cclD_of_ne_one hi1, cclD_of_ne_one hk1]
          simp only [row, cclH_one_mulVec_cclV_apply hn hk, hi, hi1, hi2, hk0, hk1, hik,
            and_false, false_and, or_self, and_self, true_or, ↓reduceIte, m, s]
          field_simp [ccl_two_ne_zero h2, RatFunc.X_ne_zero, ccl_X_add_one_ne_zero]; ring
        · rw [hu'_ij i hiT j (Finset.mem_erase.2 ⟨hjk, cclFin_mem_cclT_of_ge hj2⟩),
            cclD_of_ne_one hi1, cclD_of_ne_one (by omega : j.val ≠ 1)]
          simp only [row, cclH_one_mulVec_cclV_apply hn hk, hi, hi1, hj, show j.val ≠ 1 by omega,
            hik, hjk, and_false, false_and, or_self, ↓reduceIte, mul_zero]
          field_simp [ccl_two_ne_zero h2, RatFunc.X_ne_zero, ccl_X_add_one_ne_zero]; ring

/-! ### Uniform Schur complement entry -/

private lemma dotProduct_cclW_symm {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {k : Fin n} (hk : 2 ≤ k.val) {F : Fin n × Fin n → RatFunc K}
    (hF : ∀ p, F (p.2, p.1) = F p) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    dotProduct (cclW K n k) F =
      cclW K n k (cclZ0 hn, cclZ0 hn) * F (cclZ0 hn, cclZ0 hn) +
        2 * ((m + 1) / (s + 1)) * F (cclZ0 hn, cclZ1Idx hn) +
        2 * (-((m - 1) * s + (m + 3)) / (2 * (s + 1))) * F (cclZ0 hn, k) +
        2 * ((s - 1) / (s + 1)) * F (cclZ1Idx hn, k) +
        2 * ∑ i ∈ (cclT n).erase k,
          (((s - 1) / (2 * (s + 1))) * F (cclZ0 hn, i) +
            (s / (s + 1)) * F (cclZ1Idx hn, i) +
            (-(1 / 2)) * F (k, i)) := by
  intro s m
  obtain ⟨_, h01, h0k, h1k, h11, hkk, h0i, h1i, hki, hij⟩ := cclW_entries (K := K) hn hk
  let B : Finset (Fin n) := {cclZ0 hn, cclZ1Idx hn, k}
  have hBc : Bᶜ = (cclT n).erase k := by
    ext i
    simp only [B, cclT, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and, not_or, Fin.ext_iff, cclZ0, cclZ1Idx]
    omega
  have h0B : cclZ0 hn ∉ ({cclZ1Idx hn, k} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, cclZ0, cclZ1Idx]; omega
  have h1k_ne : cclZ1Idx hn ≠ k := fun e => by
    have := congrArg Fin.val e; dsimp [cclZ1Idx] at this; omega
  rw [dotProduct_symm_of_support_block B (cclW_transpose k) hF (by simpa only [hBc] using hij), hBc]
  simp only [B, Finset.sum_insert h0B, Finset.sum_pair h1k_ne]
  rw [h01, h0k, h1k, h11, hkk,
    cclW_transpose k (cclZ0 hn, cclZ1Idx hn), h01,
    cclW_transpose k (cclZ0 hn, k), h0k,
    cclW_transpose k (cclZ1Idx hn, k), h1k,
    hF (cclZ0 hn, cclZ1Idx hn), hF (cclZ0 hn, k), hF (cclZ1Idx hn, k),
    Finset.sum_congr rfl fun i hi => by rw [h0i i hi, h1i i hi, hki i hi, ← add_assoc]]
  ring

private lemma cclW_dot_cclH_one_cclV {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {j k : Fin n} (hj : 2 ≤ j.val) (hk : 2 ≤ k.val) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    dotProduct (cclW K n k) ((cclH K n 1).mulVec (cclV K n j)) =
      if j = k then
        2 * ((m + 1) / (s + 1)) * m +
        2 * (-((m - 1) * s + (m + 3)) / (2 * (s + 1))) * (-((m - 1) * s + 1)) +
        2 * ((s - 1) / (s + 1)) * (-(s - 1) / s) +
        2 * (m - 1) * (s / (s + 1)) * (m - 2) +
        2 * (m - 1) * (-(1 / 2)) * (-((m - 3) * s + 1))
      else
        2 * ((m + 1) / (s + 1)) * m +
        2 * ((s - 1) / (2 * (s + 1))) * (-((m - 1) * s + 1)) +
        2 * (s / (s + 1)) * (-(s - 1) / s) +
        2 * ((s - 1) / (s + 1)) * (m - 2) +
        2 * (m - 2) * (s / (s + 1)) * (m - 2) +
        2 * (-(1 / 2)) * (-((m - 3) * s + 1)) := by
  intro s m
  have hj0 : j.val ≠ 0 := by omega
  have hj1 : j.val ≠ 1 := by omega
  have hk0 : k.val ≠ 0 := by omega
  have hk1 : k.val ≠ 1 := by omega
  let F := (cclH K n 1).mulVec (cclV K n j)
  have hFsym : ∀ p, F (p.2, p.1) = F p := cclH_mulVec_transpose (cclV_transpose j)
  have hF := fun r c => cclH_one_mulVec_cclV_apply (K := K) hn hj (r, c)
  rw [dotProduct_cclW_symm hn hk hFsym]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, Finset.sum_congr rfl fun i hi => show _ =
        (s / (s + 1)) * (m - 2) + (-(1 / 2)) * (-((m - 3) * s + 1)) from by
      have ⟨hij, hiT⟩ := Finset.mem_erase.1 hi
      have hi2 := (Finset.mem_filter.1 hiT).2
      simp only [F, hF, cclZ0, cclZ1Idx, one_ne_zero, zero_ne_one, hij,
        show (⟨0, by omega⟩ : Fin n) ≠ j from fun e => hj0 (congrArg Fin.val e.symm),
        show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, hi2, hj0, hj1, hj,
        and_false, false_and, or_self, and_self, true_or, or_true, ↓reduceIte,
        mul_zero, zero_add, m, s],
      sum_cclT_erase_const hn hj]
    simp only [F, hF, cclZ0, cclZ1Idx, one_ne_zero, zero_ne_one, hj0, hj1,
      and_false, false_and, or_self, and_self, true_or, ↓reduceIte, mul_zero, zero_add, m, s]
    ring
  · rw [ite_eq_right hjk]
    have hj_mem : j ∈ (cclT n).erase k := Finset.mem_erase.2 ⟨hjk, cclFin_mem_cclT_of_ge hj⟩
    rw [← Finset.add_sum_erase ((cclT n).erase k) _ hj_mem]
    have hrest : (∑ i ∈ ((cclT n).erase k).erase j,
          (((s - 1) / (2 * (s + 1))) * F (cclZ0 hn, i) +
            (s / (s + 1)) * F (cclZ1Idx hn, i) + (-(1 / 2)) * F (k, i))) =
        (m - 2) * ((s / (s + 1)) * (m - 2)) := by
      rw [Finset.sum_congr rfl fun i hi => show _ = (s / (s + 1)) * (m - 2) from by
        have ⟨hij, hi'⟩ := Finset.mem_erase.1 hi
        have ⟨_, hiT⟩ := Finset.mem_erase.1 hi'
        have hi2 := (Finset.mem_filter.1 hiT).2
        simp only [F, hF, cclZ0, cclZ1Idx, one_ne_zero, zero_ne_one, hij,
          show (⟨0, by omega⟩ : Fin n) ≠ j from fun e => hj0 (congrArg Fin.val e.symm),
          show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, hi2, hk0, hk1, Ne.symm hjk,
          and_false, false_and, or_self, and_self, true_or, ↓reduceIte,
          mul_zero, zero_add, add_zero, m, s],
        sum_cclT_erase2_const hn hk hj (Ne.symm hjk)]
      dsimp only [m]
      ring
    rw [hrest]
    simp only [F, hF, cclZ0, cclZ1Idx, one_ne_zero, zero_ne_one, hj0, hj1, hj,
      hk0, hk1, hk, Ne.symm hjk,
      show (⟨0, by omega⟩ : Fin n) ≠ j from fun e => hj0 (congrArg Fin.val e.symm),
      and_false, false_and, or_self, and_self, true_or, ↓reduceIte,
      mul_zero, zero_add, m, s]
    ring

/-- Uniform Schur complement entry on `ker (cclH K n 0)` when `2 ≠ 0`. -/
theorem ccl_schur_entry {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) (h2 : (2 : K) ≠ 0)
    (j k : Fin n) (hj : 2 ≤ j.val) (hk : 2 ≤ k.val) :
    let s : RatFunc K := RatFunc.X
    dotProduct (cclV K n j)
      ((cclH K n 2).mulVec (cclV K n k) - (cclH K n 1).mulVec (cclW K n k)) =
      if j = k then
        (-2 * s * (s + 1) * ((n : RatFunc K) - 3) - 4 * ((n : RatFunc K) + 1)) / (s + 1)
      else (2 * s * (s + 1) - 4 * (n : RatFunc K)) / (s + 1) := by
  intro s
  let m : RatFunc K := (n : RatFunc K) - 2
  have hj0 : j.val ≠ 0 := by omega
  have hj1 : j.val ≠ 1 := by omega
  have hk0 : k.val ≠ 0 := by omega
  have hk1 : k.val ≠ 1 := by omega
  have h1j : cclZ1Idx hn ≠ j := fun e => hj1 (congrArg Fin.val e.symm)
  have h1k : cclZ1Idx hn ≠ k := fun e => hk1 (congrArg Fin.val e.symm)
  have h2c := cclTwo_mul_choose_two_m (K := K) hn
  dsimp only at h2c
  rw [dotProduct_sub, cclH_isSymm.dotProduct_mulVec_comm (x := cclV K n j) (y := cclW K n k),
    cclW_dot_cclH_one_cclV hn hj hk,
    dotProduct_cclV_symm hn hj (cclH_mulVec_transpose (cclV_transpose k)),
    mulVec_cclV_eq hn hk (cclZ0 hn, cclZ0 hn),
    mulVec_cclV_eq hn hk (cclZ0 hn, cclZ1Idx hn),
    mulVec_cclV_eq hn hk (cclZ1Idx hn, cclZ1Idx hn),
    mulVec_cclV_eq hn hk (cclZ0 hn, j),
    mulVec_cclV_eq hn hk (j, j)]
  simp only [cclH_zero_row, cclH_zero_col]
  rw [cclH_two_both hn one_ne_zero one_ne_zero, cclH_two_both hn hk0 hk0,
    cclH_two_both_swap hn one_ne_zero one_ne_zero,
    cclH_two_both_swap hn one_ne_zero hk0, cclH_two_0x hn one_ne_zero hk0 hk0 h1k,
    cclH_symm (cclZ0 hn, cclZ0 hn) (cclZ1Idx hn, cclZ1Idx hn),
    cclH_two_both hn one_ne_zero one_ne_zero,
    cclH_symm (cclZ0 hn, k) (cclZ1Idx hn, cclZ1Idx hn),
    cclH_two_0x hn hk0 one_ne_zero one_ne_zero h1k.symm,
    cclH_symm_x0, cclH_two_0x hn hk0 one_ne_zero one_ne_zero h1k.symm,
    cclH_two_diag_pair hn one_ne_zero hk0 h1k,
    cclH_two_both_swap hn hj0 one_ne_zero,
    cclH_two_0x hn hj0 one_ne_zero one_ne_zero h1j.symm,
    cclH_two_both_swap hn hj0 hk0,
    cclH_symm (cclZ0 hn, cclZ0 hn) (j, j), cclH_two_both hn hj0 hj0,
    cclH_symm (cclZ0 hn, cclZ1Idx hn) (j, j), cclH_two_0x hn one_ne_zero hj0 hj0 h1j,
    cclH_symm_x0, cclH_two_0x hn one_ne_zero hj0 hj0 h1j,
    cclH_two_diag_pair hn hj0 one_ne_zero h1j.symm]
  by_cases hjk : j = k
  · subst hjk
    simp only [cclH_zero_row, cclH_zero_col, cclZ1Idx, hj1,
      show (⟨1, by omega⟩ : Fin n) ≠ j from h1j, show j ≠ (⟨1, by omega⟩ : Fin n) from h1j.symm,
      true_or, or_true, ↓reduceIte, mul_zero, add_zero, sub_zero,
      show (n : RatFunc K) - 3 = m - 1 by dsimp only [m]; ring,
      show (n : RatFunc K) + 1 = m + 3 by dsimp only [m]; ring]
    dsimp only [s, m]
    field_simp [ccl_two_ne_zero h2, RatFunc.X_ne_zero, ccl_X_add_one_ne_zero]
    linear_combination -2 * s * (s - 2) * (s + 1) * h2c
  · rw [cclH_two_0x hn hj0 hk0 hk0 hjk,
      cclH_symm (cclZ0 hn, k) (j, j), cclH_two_0x hn hk0 hj0 hj0 (Ne.symm hjk),
      cclH_symm_x0, cclH_two_0x hn hk0 hj0 hj0 (Ne.symm hjk),
      cclH_two_diag_pair hn hj0 hk0 hjk]
    simp only [cclZ1Idx, hj1, hk1, hjk, Ne.symm hjk,
      show (⟨1, by omega⟩ : Fin n) ≠ j from h1j, show j ≠ (⟨1, by omega⟩ : Fin n) from h1j.symm,
      show (⟨1, by omega⟩ : Fin n) ≠ k from h1k, show k ≠ (⟨1, by omega⟩ : Fin n) from h1k.symm,
      or_self, true_or, or_true, ↓reduceIte, mul_zero, add_zero, sub_zero,
      show (n : RatFunc K) = m + 2 by dsimp only [m]; ring]
    dsimp only [s, m]
    field_simp [ccl_two_ne_zero h2, RatFunc.X_ne_zero, ccl_X_add_one_ne_zero]
    linear_combination 4 * s * (s + 1) * h2c

end Cslib.Circuits.Arithmetic.CaiChenLi.Internal
