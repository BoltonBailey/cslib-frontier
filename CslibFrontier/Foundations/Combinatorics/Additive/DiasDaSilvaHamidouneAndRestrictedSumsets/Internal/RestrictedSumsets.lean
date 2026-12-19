/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.DiasDaSilvaHamidouneAndRestrictedSumsets.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Prime.Defs

import CslibFrontier.Foundations.Combinatorics.Additive.DiasDaSilvaHamidouneAndRestrictedSumsets.Internal.PolynomialMethod
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Nat.Choose.Two

/-!
# Internal Core Reductions for Dias da Silva–Hamidoune, Erdős–Heilbronn, and Weighted Sumsets

Internal proof core for characteristic-`p` Dias da Silva–Hamidoune (`k`-fold), asymmetric
Erdős–Heilbronn, weighted `k`-fold restricted sumsets, and the odd-prime `2`-variable Vandermonde
determinant nonvanishing lemma. Privately imported by the public umbrella module.

## Main results

* `Internal.card_restrictedKSumset_ge_of_coeff_ne_zero`,
  `Internal.card_restrictedSumset_ge_of_coeff_ne_zero`: Vandermonde coefficient wrappers.
* `Internal.card_restrictedKSumset_ge_charP_proof`,
  `Internal.card_restrictedSumset_ge_of_card_ne_charP_proof`: char-`p` DSH and asymmetric EH.
* `Internal.card_weightedRestrictedKSumset_ge_of_ne_zero`,
  `Internal.card_weightedRestrictedKSumset_ge_charP_core`,
  `Internal.coeff_two_var_linear_pow_mul_vandermonde_ne_zero`: weighted `k`-fold and binary cores.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive.Internal

open scoped BigOperators

/-- Lower bound on `|k^∧ A|` from a nonzero Vandermonde coefficient at `d`. -/
theorem card_restrictedKSumset_ge_of_coeff_ne_zero {K : Type*} [Field K] [DecidableEq K]
    {k N : ℕ} {A : Finset K} (d : Fin k → ℕ) (hd_le : ∀ i : Fin k, d i + 1 ≤ A.card)
    (hsum_d : ∑ i : Fin k, d i = N + k.choose 2)
    (hcoeff : ((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) K)) ^ N *
      vandermondeMvPoly K k).coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0) :
    N + 1 ≤ (restrictedKSumset k A).card := by
  obtain ⟨S, hSA, hANR⟩ := exists_subset_weightedPolyRestrictedSumset_card_ge
    (fun _ : Fin k => (1 : K)) (fun _ => A) d hd_le hsum_d.symm
    (by simpa only [map_one, one_mul] using hcoeff)
  rw [weightedPolyRestrictedSumset_one] at hANR
  exact hANR.trans
    (Finset.card_le_card (polyRestrictedSumset_vandermonde_subset_restrictedKSumset hSA))

private theorem card_restrictedKSumset_ge_charP_core {K : Type*} [Field K] [DecidableEq K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {k : ℕ} {A : Finset K}
    (hk1 : 1 ≤ k) (hkA : k ≤ A.card) (hAp : A.card ≤ p) :
    min p (k * A.card - k ^ 2 + 1) ≤ (restrictedKSumset k A).card := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let c := A.card
  let N := min (p - 1) (k * (c - k))
  let q := N / k
  let r := N % k
  let d : Fin k → ℕ := fun i => q + i.val + if k - r ≤ i.val then 1 else 0
  have hN_le_mul : N ≤ k * (c - k) := min_le_right _ _
  have hr_lt : r < k := Nat.mod_lt N (by omega)
  have hdiv_mod : k * q + r = N := Nat.div_add_mod N k
  have hd_lt_c : ∀ i : Fin k, d i + 1 ≤ c := fun i => by
    dsimp only [d]
    have := i.isLt
    have hq_le : q ≤ c - k := Nat.le_of_mul_le_mul_left (by omega : k * q ≤ k * (c - k)) (by omega)
    split_ifs with hcond
    · have : q < c - k := Nat.lt_of_mul_lt_mul_left (a := k) (by omega)
      omega
    · omega
  have hsum_d : ∑ i : Fin k, d i = N + k.choose 2 := by
    dsimp only [d]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, sum_fin_val_eq_choose_two, Finset.sum_boole, Nat.cast_id,
      Cslib.ForMathlib.Fin.card_filter_le_val]
    omega
  have hdiff : ∀ i : Fin k, ∀ j ∈ Finset.Ioi i, d i < d j ∧ d j - d i < p := fun i j hj => by
    have hij := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
    have := j.isLt
    dsimp only [d]
    refine ⟨by split_ifs <;> omega, ?_⟩
    by_cases hkp : k < p
    · split_ifs <;> omega
    · have hr0 : r = 0 := by
        dsimp only [r, N]
        rw [show c - k = 0 by omega, mul_zero, min_eq_right (Nat.zero_le _)]
        rfl
      split_ifs <;> omega
  rw [show min p (k * c - k ^ 2 + 1) = N + 1 by
    rw [show k * c - k ^ 2 = k * (c - k) by rw [Nat.mul_sub_left_distrib, sq]]
    dsimp only [N]
    omega]
  exact card_restrictedKSumset_ge_of_coeff_ne_zero d hd_lt_c hsum_d
    (coeff_sum_pow_mul_vandermonde_ne_zero_charP d hsum_d.symm (by dsimp only [N]; omega) hdiff)

private theorem translate_restrictedKSumset_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S₀ A' A : Finset G} {j k : ℕ} (hS₀A : S₀ ⊆ A) (hA'A : A' ⊆ A) (hdisj : Disjoint S₀ A')
    (hk : S₀.card + j = k) :
    (restrictedKSumset j A').card ≤ (restrictedKSumset k A).card := by
  let c₀ : G := ∑ x ∈ S₀, x
  refine (Finset.card_image_of_injective (s := restrictedKSumset j A')
    (add_right_injective c₀)).symm.trans_le (Finset.card_le_card fun y hy => ?_)
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hT'A', hT'card⟩ := Finset.mem_powersetCard.mp hT'
  have hdisjT : Disjoint S₀ T' := hdisj.mono_right hT'A'
  exact Finset.mem_image.mpr ⟨S₀ ∪ T', Finset.mem_powersetCard.mpr
    ⟨Finset.union_subset hS₀A (hT'A'.trans hA'A),
      by rw [Finset.card_union_of_disjoint hdisjT, hT'card, hk]⟩, Finset.sum_union hdisjT⟩

/-- Proof of `card_restrictedKSumset_ge_charP`. -/
theorem card_restrictedKSumset_ge_charP_proof {K : Type*} [Field K] [DecidableEq K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {k : ℕ} {A : Finset K} (hkA : k ≤ A.card) :
    min p (k * A.card - k ^ 2 + 1) ≤ (restrictedKSumset k A).card := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [restrictedKSumset_zero, Finset.card_singleton]
    exact (min_le_right _ _).trans (by simp)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hAp : A.card ≤ p
  · exact card_restrictedKSumset_ge_charP_core hk1 hkA hAp
  · push Not at hAp
    by_cases hkeq : k = A.card
    · subst hkeq
      rw [show min p (A.card * A.card - A.card ^ 2 + 1) = 1 by rw [sq]; omega]
      exact (restrictedKSumset_card_nonempty A).card_pos
    · by_cases hkp : k ≤ p - 1
      · obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq (le_of_lt hAp)
        have hcore := card_restrictedKSumset_ge_charP_core (A := A') hk1
          (by rw [hA'card]; omega) hA'card.le
        have hmin_ge : p ≤ k * A'.card - k ^ 2 + 1 := by
          rw [hA'card, show k * p - k ^ 2 = k * (p - k) by rw [Nat.mul_sub_left_distrib, sq]]
          have h1 : p - 1 ≤ k * (p - k) := by
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
            obtain ⟨t, ht⟩ : ∃ t, p - (m + 1) = t + 1 := ⟨p - (m + 1) - 1, by omega⟩
            rw [ht, Nat.succ_mul, Nat.mul_succ]
            omega
          omega
        exact ((min_le_left _ _).trans_eq (min_eq_left hmin_ge).symm |>.trans hcore).trans
          (Finset.card_le_card (restrictedKSumset_mono hA'sub))
      · obtain ⟨S₀, hS₀A, hS₀card⟩ := Finset.exists_subset_card_eq (s := A) (n := k - (p - 1))
          (by omega)
        obtain ⟨A', hA'diff, hA'card⟩ := Finset.exists_subset_card_eq (s := A \ S₀) (n := p)
          (by rw [Finset.card_sdiff_of_subset hS₀A, hS₀card]; omega)
        have hcore := card_restrictedKSumset_ge_charP_core (k := p - 1) (A := A')
          (by omega) (by rw [hA'card]; omega) hA'card.le
        have hcalc : (p - 1) * A'.card - (p - 1) ^ 2 + 1 = p := by
          rw [hA'card, sq, ← Nat.mul_sub_left_distrib, show p - (p - 1) = 1 by omega, mul_one]
          omega
        rw [hcalc, min_self] at hcore
        exact (min_le_left _ _).trans (hcore.trans
          (translate_restrictedKSumset_card_le hS₀A (hA'diff.trans Finset.sdiff_subset)
            (Finset.disjoint_sdiff.mono_right hA'diff) (by omega)))

/-- Any `∀ i < j` predicate on `Fin 2` reduces to `(0, 1)`. -/
theorem forall_fin2_Ioi {P : Fin 2 → Fin 2 → Prop} (h : P 0 1) :
    ∀ i : Fin 2, ∀ j ∈ Finset.Ioi i, P i j := by
  intro i j hj
  have hij : i < j := Finset.mem_Ioi.mp hj
  fin_cases i <;> fin_cases j <;> simp_all

/-- Singleton-left restricted sumset bound `|B| - 1 ≤ |A ˆ+ B|` when `|A| = 1`. -/
theorem card_restrictedSumset_ge_of_card_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.card = 1) :
    B.card - 1 ≤ (restrictedSumset A B).card := by
  obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp hA
  refine Finset.pred_card_le_card_erase.trans
    ((Finset.card_image_of_injective (s := B.erase a₀) (add_right_injective a₀)).symm.trans_le
      (Finset.card_le_card fun y hy => ?_))
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hne, hbB⟩ := Finset.mem_erase.mp hb
  exact mem_restrictedSumset_of_ne (Finset.mem_singleton_self a₀) hbB hne.symm

/-- Lower bound on `|A ˆ+ B|` from a nonzero `2`-variable Vandermonde coefficient. -/
theorem card_restrictedSumset_ge_of_coeff_ne_zero {K : Type*} [Field K] [DecidableEq K]
    {N d₀ d₁ : ℕ} {A B : Finset K}
    (hd0 : d₀ + 1 ≤ A.card) (hd1 : d₁ + 1 ≤ B.card) (hsum : N + 1 = d₀ + d₁)
    (hcoeff : ((∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) K)) ^ N *
      vandermondeMvPoly K 2).coeff (Finsupp.equivFunOnFinite.symm ![d₀, d₁]) ≠ 0) :
    N + 1 ≤ (restrictedSumset A B).card := by
  obtain ⟨S, hSAB, hANR⟩ := exists_subset_weightedPolyRestrictedSumset_card_ge
    (fun _ : Fin 2 => (1 : K)) ![A, B] ![d₀, d₁]
    (fun i => by fin_cases i <;> assumption) (by simpa [Fin.sum_univ_two] using hsum)
    (by simpa only [map_one, one_mul] using hcoeff)
  rw [weightedPolyRestrictedSumset_one] at hANR
  refine hANR.trans (Finset.card_le_card fun s hs => ?_)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨haPi, hne⟩ := Finset.mem_filter.mp ha
  have hinj : Function.Injective a := (eval_vandermondeMvPoly_ne_zero_iff a).mp hne
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using
    mem_restrictedSumset_of_ne (hSAB 0 (Fintype.mem_piFinset.mp haPi 0))
      (hSAB 1 (Fintype.mem_piFinset.mp haPi 1)) (fun h => absurd (hinj h) (by decide))

private theorem card_restrictedSumset_ge_of_lt_charP_core {K : Type*} [Field K] [DecidableEq K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {A B : Finset K}
    (hA2 : 2 ≤ A.card) (hlt : A.card < B.card) (hBp : B.card ≤ p) :
    min p (A.card + B.card - 2) ≤ (restrictedSumset A B).card := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let N := min (p - 1) (A.card + B.card - 3)
  let d₀ := min (A.card - 1) (N / 2)
  let d₁ := N + 1 - d₀
  have hsum : N + 1 = d₀ + d₁ := by dsimp only [d₀, d₁, N]; omega
  rw [show min p (A.card + B.card - 2) = N + 1 by dsimp only [N]; omega]
  refine card_restrictedSumset_ge_of_coeff_ne_zero (by dsimp only [d₀]; omega)
    (by dsimp only [d₀, d₁, N]; omega) hsum ?_
  exact coeff_sum_pow_mul_vandermonde_ne_zero_charP ![d₀, d₁]
    (by simpa [Fin.sum_univ_two] using hsum) (by dsimp only [N]; omega)
    (forall_fin2_Ioi (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; dsimp only [d₀, d₁, N]; omega))

/-- Proof of `card_restrictedSumset_ge_of_card_ne_charP`. -/
theorem card_restrictedSumset_ge_of_card_ne_charP_proof {K : Type*} [Field K] [DecidableEq K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {A B : Finset K} (hA : A.Nonempty) (hB : B.Nonempty)
    (hne : A.card ≠ B.card) :
    min p (A.card + B.card - 2) ≤ (restrictedSumset A B).card := by
  wlog hlt : A.card < B.card generalizing A B
  · rw [restrictedSumset_comm A B, add_comm A.card B.card]
    exact this hB hA hne.symm (by omega)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hA1 : 1 ≤ A.card := hA.card_pos
  by_cases hAeq1 : A.card = 1
  · exact ((min_le_right _ _).trans (by omega : A.card + B.card - 2 ≤ B.card - 1)).trans
      (card_restrictedSumset_ge_of_card_one hAeq1)
  · by_cases hBp : B.card ≤ p
    · exact card_restrictedSumset_ge_of_lt_charP_core (by omega) hlt hBp
    · push Not at hBp
      by_cases hp2eq : p = 2
      · obtain ⟨a₀, ha₀⟩ := hA
        exact ((min_le_left _ _).trans (by omega : p ≤ B.card - 1)).trans
          ((card_restrictedSumset_ge_of_card_one (Finset.card_singleton a₀)).trans
            (Finset.card_le_card (restrictedSumset_mono (Finset.singleton_subset_iff.mpr ha₀)
              (Finset.Subset.refl B))))
      · obtain ⟨A', hA'A, hA'card⟩ := Finset.exists_subset_card_eq (s := A)
          (min_le_left A.card (p - 1))
        obtain ⟨B', hB'B, hB'card⟩ := Finset.exists_subset_card_eq (s := B) (le_of_lt hBp)
        have hcore := card_restrictedSumset_ge_of_lt_charP_core (A := A') (B := B')
          (by rw [hA'card]; omega) (by rw [hA'card, hB'card]; omega) hB'card.le
        have hge : p ≤ A'.card + B'.card - 2 := by rw [hA'card, hB'card]; omega
        exact ((min_le_left _ _).trans_eq (min_eq_left hge).symm |>.trans hcore).trans
          (Finset.card_le_card (restrictedSumset_mono hA'A hB'B))

/-- Weighted `k`-fold bound whenever `N!` and `(c - 1)^{↓j}` are nonzero in `K`. -/
theorem card_weightedRestrictedKSumset_ge_of_ne_zero {K : Type*} [Field K] [DecidableEq K]
    {k : ℕ} {α : Fin k → K} (hα_nz : ∀ i, α i ≠ 0) (hα_inj : Function.Injective α)
    {A : Finset K} (hk1 : 1 ≤ k) (hkA : k ≤ A.card)
    (hN_fac : ((k * (A.card - 1) - k.choose 2).factorial : K) ≠ 0)
    (hdesc : ∀ j : Fin k, ((A.card - 1).descFactorial j.val : K) ≠ 0) :
    k * A.card - (k + 1).choose 2 + 1 ≤ (weightedRestrictedKSumset α A).card := by
  let c := A.card
  let N := k * (c - 1) - k.choose 2
  have hsum : N + k.choose 2 = ∑ _i : Fin k, (c - 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.sub_add_cancel (choose_two_le_mul_pred hkA)
  have hcoeff : ((∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N *
      vandermondeMvPoly K k).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k => c - 1) ≠ 0 := by
    have hid := factorial_mul_coeff_weighted_sum_pow_mul_vandermonde_general α
      (fun _ : Fin k => c - 1) hsum
    rw [det_weighted_descFactorial_eq hkA α] at hid
    intro hzero
    rw [hzero, mul_zero] at hid
    have h2 : (∏ i : Fin k, α i ^ (c - k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hα_nz i)
    have h3 : (∏ j : Fin k, ((c - 1).descFactorial j.val : K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hdesc j
    have h4 : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (α i - α j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun h => (Finset.mem_Ioi.mp hj).ne (hα_inj h)
    exact mul_ne_zero hN_fac (mul_ne_zero (mul_ne_zero h2 h3) h4) hid.symm
  obtain ⟨S, hSA, hANR⟩ := exists_subset_weightedPolyRestrictedSumset_card_ge α (fun _ => A)
    (fun _ => c - 1) (fun _ => by omega) hsum hcoeff
  rw [show k * c - (k + 1).choose 2 + 1 = N + 1 by
    dsimp only [N]
    rw [Nat.choose_two_succ, Nat.mul_sub_left_distrib, mul_one]
    omega]
  exact hANR.trans (Finset.card_le_card
    (weightedPolyRestrictedSumset_vandermonde_subset_weightedRestrictedKSumset α hSA))

/-- Core characteristic-`p` weighted `k`-fold bound when `k * (|A| - 1) - k.choose 2 < p`. -/
theorem card_weightedRestrictedKSumset_ge_charP_core {K : Type*} [Field K] [DecidableEq K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {k : ℕ} {α : Fin k → K}
    (hα_nz : ∀ i, α i ≠ 0) (hα_inj : Function.Injective α)
    {A : Finset K} (hk1 : 1 ≤ k) (hkA : k ≤ A.card)
    (hNp : k * (A.card - 1) - k.choose 2 < p) :
    k * A.card - (k + 1).choose 2 + 1 ≤ (weightedRestrictedKSumset α A).card := by
  let c := A.card
  have hc_lt_p : c - 1 < p := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    rcases (show c = 1 ∨ 2 ≤ c by omega) with hc1 | hc2
    · omega
    · have h2 := Nat.two_mul_choose_two k
      have hlin : k * (k - 1) ≤ 2 * ((k - 1) * (c - 1)) := by
        rw [mul_comm k, ← mul_assoc, mul_comm 2, mul_assoc]
        exact Nat.mul_le_mul_left (k - 1) (by omega)
      have hmul : k * (c - 1) = (k - 1) * (c - 1) + (c - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, add_mul, one_mul]
      dsimp only [c] at hlin hmul ⊢
      omega
  refine card_weightedRestrictedKSumset_ge_of_ne_zero hα_nz hα_inj hk1 hkA
    (factorial_ne_zero_of_lt_charP hNp) fun j hdesc0 => ?_
  have hmul := Nat.factorial_mul_descFactorial (show j.val ≤ c - 1 by have := j.isLt; omega)
  apply factorial_ne_zero_of_lt_charP (K := K) (p := p) hc_lt_p
  rw [← hmul, Nat.cast_mul, hdesc0, mul_zero]

/-- Nonvanishing of `[X^{(p-1)/2} Y^{(p+1)/2}] ((α X + β Y)^{p-1} (Y - X))` in odd prime
characteristic `p` when `α ≠ 0`, `β ≠ 0`, `α + β ≠ 0`. -/
theorem coeff_two_var_linear_pow_mul_vandermonde_ne_zero {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp_odd : p % 2 = 1) {α β : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hsum0 : α + β ≠ 0) :
    ((∑ i : Fin 2, MvPolynomial.C (![α, β] i) * MvPolynomial.X i) ^ (p - 1) *
        vandermondeMvPoly K 2).coeff (Finsupp.equivFunOnFinite.symm ![(p - 1) / 2, (p + 1) / 2]) ≠
      0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set d₀ := (p - 1) / 2
  set d₁ := (p + 1) / 2
  have hgen := factorial_mul_coeff_weighted_sum_pow_mul_vandermonde_general
    (R := K) (k := 2) (N := p - 1) ![α, β] ![d₀, d₁]
    (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Nat.choose_self]; dsimp only [d₀, d₁]; omega)
  intro hzero
  rw [hzero, mul_zero, Matrix.det_fin_two] at hgen
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.val_zero, Fin.val_one, Nat.descFactorial_zero, Nat.descFactorial_one, Nat.cast_one,
    Nat.sub_zero, one_mul] at hgen
  obtain ⟨m, hm⟩ : ∃ m, d₀ = m + 1 := ⟨d₀ - 1, by dsimp only [d₀]; omega⟩
  have hd1 : d₁ = m + 2 := by dsimp only [d₀, d₁] at hm ⊢; omega
  have hdet : α ^ d₀ * ((d₁ : K) * β ^ (d₁ - 1)) - (d₀ : K) * α ^ (d₀ - 1) * β ^ d₁ =
      α ^ m * β ^ (m + 1) * ((d₁ : K) * α - (d₀ : K) * β) := by
    rw [hm, hd1, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega]
    ring
  have hlin_ne : (d₁ : K) * α - (d₀ : K) * β ≠ 0 := fun h0 => by
    have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
    have h2d1 : (2 : K) * (d₁ : K) = 1 := by
      simpa [hp0] using congrArg (Nat.cast (R := K)) (show 2 * d₁ = p + 1 by omega)
    have h2d0 : (2 : K) * (d₀ : K) = -1 := eq_neg_of_add_eq_zero_left <| by
      simpa [hp0] using congrArg (Nat.cast (R := K)) (show 2 * d₀ + 1 = p by omega)
    have h2 : (2 : K) * ((d₁ : K) * α - (d₀ : K) * β) = α + β := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, h2d1, h2d0]
      ring
    exact hsum0 (by rw [← h2, h0, mul_zero])
  rw [hdet] at hgen
  exact mul_ne_zero (factorial_ne_zero_of_lt_charP (by omega : p - 1 < p))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hα) (pow_ne_zero _ hβ)) hlin_ne) hgen.symm

end Cslib.Combinatorics.Additive.Internal
