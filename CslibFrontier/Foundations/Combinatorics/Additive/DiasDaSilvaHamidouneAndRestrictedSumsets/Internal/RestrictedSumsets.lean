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
import CslibFrontier.Foundations.Data.Fin.SumChooseTwo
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
  exact (weightedPolyRestrictedSumset_one S _ ▸ hANR).trans
    (Finset.card_le_card (polyRestrictedSumset_vandermonde_subset_restrictedKSumset hSA))

private theorem card_restrictedKSumset_ge_charP_core {K : Type*} [Field K] [DecidableEq K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {k : ℕ} {A : Finset K}
    (hk1 : 1 ≤ k) (hkA : k ≤ A.card) (hAp : A.card ≤ p) :
    min p (k * A.card - k ^ 2 + 1) ≤ (restrictedKSumset k A).card := by
  have hp2 := (Fact.out : p.Prime).two_le
  let N := min (p - 1) (k * (A.card - k))
  let d : Fin k → ℕ := fun i => N / k + i.val + if k - N % k ≤ i.val then 1 else 0
  have hdiv := Nat.div_add_mod N k
  have hmod := Nat.mod_lt N hk1
  have hq1 : N / k ≤ A.card - k :=
    Nat.le_of_mul_le_mul_left (by omega : k * (N / k) ≤ k * (A.card - k)) hk1
  have hq2 : N % k = 0 ∨ N / k < A.card - k ∧ k < A.card :=
    by_cases (p := N % k = 0) Or.inl fun h =>
    have hlt := Nat.lt_of_mul_lt_mul_left (a := k) (by omega : k * (N / k) < k * (A.card - k))
    Or.inr ⟨hlt, Nat.sub_pos_iff_lt.mp ((Nat.zero_le _).trans_lt hlt)⟩
  have hsum_d : ∑ i : Fin k, d i = N + k.choose 2 := by
    simp only [d, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Cslib.ForMathlib.Fin.sum_val_eq_choose_two, Finset.sum_boole, Nat.cast_id,
      Cslib.ForMathlib.Fin.card_filter_le_val]; omega
  have hlt_A (i : Fin k) : d i < A.card := by
    dsimp only [d]
    rcases hq2 with hr | hlt <;> split_ifs <;> grind
  rw [show min p (k * A.card - k ^ 2 + 1) = N + 1 by
    have : k * A.card - k ^ 2 = k * (A.card - k) := by rw [Nat.mul_sub_left_distrib, sq]
    omega]
  exact card_restrictedKSumset_ge_of_coeff_ne_zero d (fun i => hlt_A i) hsum_d
    (coeff_sum_pow_mul_vandermonde_ne_zero_charP d hsum_d.symm (by omega) fun i j hj => by
      have := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
      have := hlt_A j
      dsimp only [d]
      split_ifs <;> omega)

/-- Proof of `card_restrictedKSumset_ge_charP`. -/
theorem card_restrictedKSumset_ge_charP_proof {K : Type*} [Field K] [DecidableEq K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {k : ℕ} {A : Finset K} (hkA : k ≤ A.card) :
    min p (k * A.card - k ^ 2 + 1) ≤ (restrictedKSumset k A).card := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [restrictedKSumset_zero]
  have hp2 := (Fact.out : p.Prime).two_le
  by_cases hAp : A.card ≤ p
  · exact card_restrictedKSumset_ge_charP_core hk1 hkA hAp
  · rcases eq_or_lt_of_le hkA with rfl | hlt
    · exact (min_le_right _ _).trans
        (by simpa [sq] using (restrictedKSumset_card_nonempty A).card_pos)
    · let j := min k (p - 1)
      obtain ⟨S₀, hS₀A, hS₀c⟩ := Finset.exists_subset_card_eq (s := A) (n := k - j) (by omega)
      obtain ⟨A', hA'diff, hA'c⟩ := Finset.exists_subset_card_eq (s := A \ S₀) (n := p)
        (by simp only [Finset.card_sdiff_of_subset hS₀A, hS₀c]; omega)
      have hcore := card_restrictedKSumset_ge_charP_core (k := j) (A := A')
        (by omega) (by omega) hA'c.le
      have hmin : p ≤ j * A'.card - j ^ 2 + 1 := by
        rw [hA'c, show j * p - j ^ 2 = j * (p - j) by rw [Nat.mul_sub_left_distrib, sq]]
        nlinarith [show 1 ≤ j by omega, show 1 ≤ p - j by omega, show j + (p - j) = p by omega]
      have htrans : (restrictedKSumset j A').card ≤ (restrictedKSumset k A).card :=
        (Finset.card_image_of_injective _ (add_right_injective (∑ x ∈ S₀, x))).symm.trans_le <|
        Finset.card_le_card <| Finset.image_subset_iff.mpr fun _ hs => by
          obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨hT'A', hT'c⟩ := Finset.mem_powersetCard.mp hT'
          have hdisj := Finset.disjoint_sdiff.mono_right (hT'A'.trans hA'diff)
          exact Finset.mem_image.mpr ⟨S₀ ∪ T', Finset.mem_powersetCard.mpr
            ⟨Finset.union_subset hS₀A (hT'A'.trans (hA'diff.trans Finset.sdiff_subset)),
              by simp only [Finset.card_union_of_disjoint hdisj, hS₀c, hT'c]; omega⟩,
            Finset.sum_union hdisj⟩
      omega

/-- Any `∀ i < j` predicate on `Fin 2` reduces to `(0, 1)`. -/
theorem forall_fin2_Ioi {P : Fin 2 → Fin 2 → Prop} (h : P 0 1) :
    ∀ i : Fin 2, ∀ j ∈ Finset.Ioi i, P i j := by
  intro i j hj
  fin_cases i <;> fin_cases j <;> simp_all

/-- Singleton-left restricted sumset bound `|B| - 1 ≤ |A ˆ+ B|` when `|A| = 1`. -/
theorem card_restrictedSumset_ge_of_card_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.card = 1) :
    B.card - 1 ≤ (restrictedSumset A B).card := by
  obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp hA
  exact Finset.card_sub_one_le_card_erase.trans <|
    (Finset.card_image_of_injective (s := B.erase a₀) (add_right_injective a₀)).symm.trans_le <|
      Finset.card_le_card <| Finset.image_subset_iff.mpr fun b hb =>
        mem_restrictedSumset_of_ne (Finset.mem_singleton_self a₀)
          (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1.symm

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
  refine (weightedPolyRestrictedSumset_one S _ ▸ hANR).trans <|
    Finset.card_le_card <| Finset.image_subset_iff.mpr fun a ha => ?_
  obtain ⟨haPi, hne⟩ := Finset.mem_filter.mp ha
  simpa [Fin.sum_univ_two] using mem_restrictedSumset_of_ne
    (hSAB 0 (Fintype.mem_piFinset.mp haPi 0)) (hSAB 1 (Fintype.mem_piFinset.mp haPi 1))
    (((eval_vandermondeMvPoly_ne_zero_iff a).mp hne).ne (by decide))

private theorem card_restrictedSumset_ge_of_lt_charP_core {K : Type*} [Field K] [DecidableEq K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {A B : Finset K}
    (hA2 : 2 ≤ A.card) (hlt : A.card < B.card) (hBp : B.card ≤ p) :
    min p (A.card + B.card - 2) ≤ (restrictedSumset A B).card := by
  have hp2 := (Fact.out : p.Prime).two_le
  let N := min (p - 1) (A.card + B.card - 3)
  let d₀ := min (A.card - 1) (N / 2)
  have hsum : N + 1 = d₀ + (N + 1 - d₀) := by omega
  rw [show min p (A.card + B.card - 2) = N + 1 by omega]
  exact card_restrictedSumset_ge_of_coeff_ne_zero (by omega) (by omega) hsum <|
    coeff_sum_pow_mul_vandermonde_ne_zero_charP ![d₀, N + 1 - d₀]
      (by simpa [Fin.sum_univ_two] using hsum) (by omega) (forall_fin2_Ioi (by simp; omega))

/-- Proof of `card_restrictedSumset_ge_of_card_ne_charP`. -/
theorem card_restrictedSumset_ge_of_card_ne_charP_proof {K : Type*} [Field K] [DecidableEq K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {A B : Finset K} (hA : A.Nonempty) (hB : B.Nonempty)
    (hne : A.card ≠ B.card) :
    min p (A.card + B.card - 2) ≤ (restrictedSumset A B).card := by
  wlog hlt : A.card < B.card generalizing A B
  · rw [restrictedSumset_comm, add_comm A.card]
    exact this hB hA hne.symm (by omega)
  have hp2 := (Fact.out : p.Prime).two_le
  have hA1 := hA.card_pos
  by_cases hsmall : A.card = 1 ∨ (p = 2 ∧ p < B.card)
  · obtain ⟨a₀, ha₀⟩ := hA
    exact le_trans (by omega) <|
      (card_restrictedSumset_ge_of_card_one (Finset.card_singleton a₀)).trans <|
      Finset.card_le_card <|
        restrictedSumset_mono (Finset.singleton_subset_iff.mpr ha₀) Finset.Subset.rfl
  · obtain ⟨A', hA'A, hA'c⟩ := Finset.exists_subset_card_eq (s := A) (min_le_left A.card (p - 1))
    obtain ⟨B', hB'B, hB'c⟩ := Finset.exists_subset_card_eq (s := B) (min_le_left B.card p)
    have hcore := card_restrictedSumset_ge_of_lt_charP_core (A := A') (B := B')
      (by omega) (by omega) (by omega)
    have hle := Finset.card_le_card (restrictedSumset_mono hA'A hB'B)
    omega

/-- Weighted `k`-fold bound whenever `N!` and `(c - 1)^{↓j}` are nonzero in `K`. -/
theorem card_weightedRestrictedKSumset_ge_of_ne_zero {K : Type*} [Field K] [DecidableEq K]
    {k : ℕ} {α : Fin k → K} (hα_nz : ∀ i, α i ≠ 0) (hα_inj : Function.Injective α)
    {A : Finset K} (hk1 : 1 ≤ k) (hkA : k ≤ A.card)
    (hN_fac : ((k * (A.card - 1) - k.choose 2).factorial : K) ≠ 0)
    (hdesc : ∀ j : Fin k, ((A.card - 1).descFactorial j.val : K) ≠ 0) :
    k * A.card - (k + 1).choose 2 + 1 ≤ (weightedRestrictedKSumset α A).card := by
  let N := k * (A.card - 1) - k.choose 2
  have hsum : N + k.choose 2 = ∑ _ : Fin k, (A.card - 1) := by
    simpa using Nat.sub_add_cancel (choose_two_le_mul_pred hkA)
  have hcoeff : ((∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N *
      vandermondeMvPoly K k).coeff (Finsupp.equivFunOnFinite.symm fun _ => A.card - 1) ≠ 0 := by
    have hid := (det_weighted_descFactorial_eq hkA α) ▸
      factorial_mul_coeff_weighted_sum_pow_mul_vandermonde_general α (fun _ => A.card - 1) hsum
    refine fun h0 => mul_ne_zero hN_fac (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hα_nz i))
      (Finset.prod_ne_zero_iff.mpr fun j _ => hdesc j))
      (Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun _ hj =>
        sub_ne_zero.mpr (hα_inj.ne (Finset.mem_Ioi.mp hj).ne))) (by simpa [h0] using hid.symm)
  obtain ⟨S, hSA, hANR⟩ := exists_subset_weightedPolyRestrictedSumset_card_ge α (fun _ => A)
    (fun _ => A.card - 1) (fun _ => by omega) hsum hcoeff
  rw [show k * A.card - (k + 1).choose 2 + 1 = N + 1 by
    simp only [N, Nat.choose_two_succ, Nat.mul_sub_left_distrib, mul_one]; omega]
  exact hANR.trans (Finset.card_le_card
    (weightedPolyRestrictedSumset_vandermonde_subset_weightedRestrictedKSumset α hSA))

/-- Core characteristic-`p` weighted `k`-fold bound when `k * (|A| - 1) - k.choose 2 < p`. -/
theorem card_weightedRestrictedKSumset_ge_charP_core {K : Type*} [Field K] [DecidableEq K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {k : ℕ} {α : Fin k → K}
    (hα_nz : ∀ i, α i ≠ 0) (hα_inj : Function.Injective α)
    {A : Finset K} (hk1 : 1 ≤ k) (hkA : k ≤ A.card)
    (hNp : k * (A.card - 1) - k.choose 2 < p) :
    k * A.card - (k + 1).choose 2 + 1 ≤ (weightedRestrictedKSumset α A).card := by
  have hc_lt_p : A.card - 1 < p := by
    have hp2 := (Fact.out : p.Prime).two_le
    have hmul : (k - 1) * (A.card - 1) + (A.card - 1) = k * (A.card - 1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1]
    rcases (show A.card = 1 ∨ 2 ≤ A.card by omega) with h1 | h2
    · omega
    · nlinarith [Nat.two_mul_choose_two k, Nat.sub_add_cancel (choose_two_le_mul_pred hkA),
        show k ≤ 2 * (A.card - 1) by omega]
  refine card_weightedRestrictedKSumset_ge_of_ne_zero hα_nz hα_inj hk1 hkA
    (factorial_ne_zero_of_lt_charP hNp) fun j h0 =>
      factorial_ne_zero_of_lt_charP (K := K) (p := p) hc_lt_p ?_
  rw [← Nat.factorial_mul_descFactorial (show j.val ≤ A.card - 1 by omega),
    Nat.cast_mul, h0, mul_zero]

/-- Nonvanishing of `[X^{(p-1)/2} Y^{(p+1)/2}] ((α X + β Y)^{p-1} (Y - X))` in odd prime
characteristic `p` when `α ≠ 0`, `β ≠ 0`, `α + β ≠ 0`. -/
theorem coeff_two_var_linear_pow_mul_vandermonde_ne_zero {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp_odd : p % 2 = 1) {α β : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hsum0 : α + β ≠ 0) :
    ((∑ i : Fin 2, MvPolynomial.C (![α, β] i) * MvPolynomial.X i) ^ (p - 1) *
        vandermondeMvPoly K 2).coeff (Finsupp.equivFunOnFinite.symm ![(p - 1) / 2, (p + 1) / 2]) ≠
      0 := by
  have hp2 := (Fact.out : p.Prime).two_le
  set d₀ := (p - 1) / 2
  rw [show (p + 1) / 2 = d₀ + 1 by omega]
  have hgen := factorial_mul_coeff_weighted_sum_pow_mul_vandermonde_general
    (R := K) (k := 2) (N := p - 1) ![α, β] ![d₀, d₀ + 1] (by simp [Fin.sum_univ_two]; omega)
  intro h0
  simp only [h0, mul_zero, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.val_zero, Fin.val_one,
    Nat.descFactorial_zero, Nat.descFactorial_one, Nat.cast_one, Nat.sub_zero, one_mul,
    Nat.add_sub_cancel, Nat.cast_add] at hgen
  have h2d0 : (2 : K) * d₀ = -1 := eq_neg_of_add_eq_zero_left <| by
    simpa [CharP.cast_eq_zero K p] using congrArg ((↑) : ℕ → K) (show 2 * d₀ + 1 = p by omega)
  have hαp : α ^ d₀ = α * α ^ (d₀ - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2gen : (0 : K) = ((p - 1).factorial : K) * (α ^ (d₀ - 1) * β ^ d₀ * (α + β)) := by
    grind [pow_succ']
  exact mul_ne_zero (factorial_ne_zero_of_lt_charP (by omega : p - 1 < p))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hα) (pow_ne_zero _ hβ)) hsum0) h2gen.symm

end Cslib.Combinatorics.Additive.Internal
