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
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Combinatorics.Additive.DiasDaSilvaHamidouneAndRestrictedSumsets.Internal.PolynomialMethod
import CslibFrontier.Foundations.Combinatorics.Additive.DiasDaSilvaHamidouneAndRestrictedSumsets.Internal.RestrictedSumsets
import CslibFrontier.Foundations.Combinatorics.Additive.DiasDaSilvaHamidouneAndRestrictedSumsets.Internal.ZModExtremals
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Nat.Choose.Two
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Restricted sumsets: Alon–Nathanson–Ruzsa, Dias da Silva–Hamidoune, Snevily, and Olson

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) formalization of the polynomial
method for restricted sumsets via `Mathlib.Combinatorics.Nullstellensatz`, paired with matching
unit-exact extremals and complete three-tier composite classifications on `ZMod n`:

1. Alon–Nathanson–Ruzsa (1996) polynomial-restricted sumset bounds & Vandermonde–multinomial laws.
2. Erdős–Heilbronn (1964), all-`k` Dias da Silva–Hamidoune (1994) over every prime-characteristic
   and characteristic-`0` field (including `|A|, k > p`), plus weighted `k`-fold & binary laws.
3. Alon's (2000) list-Snevily, odd-prime cyclic Snevily, and even-order Hall–Paige obstruction.
4. Unit-exact subset-sum pincer `min(p, ⌊(|A| + 1)² / 4⌋ + 1)` & Olson / Dias da Silva–Hamidoune
   `4 p ≤ |A|² + 6` all-residue nonempty subset-sum theorem.
5. Unit-exact AP attainment & exact three-tier `ZMod n` (`n ≥ 2`) modular dichotomies.

## Main definitions

* `Cslib.Combinatorics.Additive.weightedPolyRestrictedSumset`,
  `Cslib.Combinatorics.Additive.polyRestrictedSumset`: polynomial-restricted linear combinations.
* `Cslib.Combinatorics.Additive.restrictedSumset`, `Cslib.Combinatorics.Additive.restrictedKSumset`,
  `Cslib.Combinatorics.Additive.weightedRestrictedKSumset`: binary, `k`-fold, and weighted `k`-fold
  restricted sumsets.
* `Cslib.Combinatorics.Additive.finsetSubsetSums`: full subset-sum set `Σ(A)`.
* `Cslib.Combinatorics.Additive.vandermondeMvPoly`: multivariate Vandermonde polynomial
  `∏_{i < j} (X_j - X_i)`.

## Main results

* `Cslib.Combinatorics.Additive.card_weightedPolyRestrictedSumset_ge`,
  `Cslib.Combinatorics.Additive.card_polyRestrictedSumset_ge`: weighted and unweighted
  Alon–Nathanson–Ruzsa theorems.
* `Cslib.Combinatorics.Additive.factorial_mul_coeff_sum_pow_mul_vandermonde`,
  `Cslib.Combinatorics.Additive.factorial_mul_coeff_weighted_sum_pow_mul_vandermonde`:
  exact Vandermonde–multinomial determinant identities.
* `Cslib.Combinatorics.Additive.card_restrictedKSumset_ge_charP`,
  `Cslib.Combinatorics.Additive.card_restrictedKSumset_ge_charZero`: all-field Dias da
  Silva–Hamidoune bounds.
* `Cslib.Combinatorics.Additive.card_restrictedSumset_self_ge_charP`,
  `Cslib.Combinatorics.Additive.card_restrictedSumset_ge_of_card_ne_charP`,
  `Cslib.Combinatorics.Additive.card_weightedRestrictedKSumset_ge_charP`,
  `Cslib.Combinatorics.Additive.card_binaryWeightedRestrictedSumset_ge_charP`: symmetric,
  asymmetric, and weighted Erdős–Heilbronn laws.
* `Cslib.Combinatorics.Additive.dyson_vandermonde_sq_coeff`,
  `Cslib.Combinatorics.Additive.alon_list_snevily`,
  `Cslib.Combinatorics.Additive.snevily_zmod_odd_prime`,
  `Cslib.Combinatorics.Additive.not_snevily_zmod_even`: Dyson–Vandermonde identity, list-Snevily,
  odd-prime cyclic Snevily, and even-order Hall–Paige obstruction.
* `Cslib.Combinatorics.Additive.card_finsetSubsetSums_ge_charP`,
  `Cslib.Combinatorics.Additive.exists_finsetSubsetSums_card_eq_zmod`,
  `Cslib.Combinatorics.Additive.olson_forall_exists_nonempty_subset_sum_eq`,
  `Cslib.Combinatorics.Additive.exists_zero_sum_free_subset_zmod`: subset-sum pincer and the
  Olson (1968) / Dias da Silva–Hamidoune (1994) all-residue subset-sum bound.
* `Cslib.Combinatorics.Additive.card_restrictedKSumset_ap_zmod`,
  `Cslib.Combinatorics.Additive.card_restrictedSumset_ap_zmod_of_lt`,
  `Cslib.Combinatorics.Additive.asymErdosHeilbronn_zmod_iff_prime`,
  `Cslib.Combinatorics.Additive.diasDaSilvaHamidoune_zmod_iff`,
  `Cslib.Combinatorics.Additive.erdosHeilbronn_self_zmod_iff`: AP extremals and three-tier `ZMod n`
  classifications.

## Implementation notes

Core definitions live in
`CslibFrontier.Foundations.Combinatorics.Additive.DiasDaSilvaHamidouneAndRestrictedSumsets.Defs`
and are re-exported here. Internal Layer-A proof engines live under
`DiasDaSilvaHamidouneAndRestrictedSumsets.Internal` (`PolynomialMethod`, `RestrictedSumsets`, and
`ZModExtremals`) and are imported privately so downstream clients see only the public API.

## References

* [P. Erdős and H. Heilbronn, *On the addition of residue classes mod `p`*, Acta Arith.
  9(2):149–159, 1964][ErdosHeilbronn1964]
* [J. E. Olson, *An addition theorem mod `p`*, J. Combin. Theory 5(1):45–52, 1968][Olson1968]
* [J. A. Dias da Silva and Y. O. Hamidoune, *Cyclic spaces for Grassmann derivatives and additive
  theory*, Bull. London Math. Soc. 26(2):140–146, 1994][DiasDaSilvaHamidoune1994]
* [N. Alon, M. B. Nathanson, and I. Z. Ruzsa, *Adding distinct congruence classes modulo a prime*,
  Amer. Math. Monthly 102(3):250–255, 1995][AlonNathansonRuzsa1995]
* [N. Alon, M. B. Nathanson, and I. Z. Ruzsa, *The polynomial method and restricted sums of
  congruence classes*, J. Number Theory 56(2):404–417, 1996][AlonNathansonRuzsa1996]
* [N. Alon, *Additive Latin transversals*, Israel J. Math. 117:125–130, 2000][Alon2000]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open scoped BigOperators
open Internal

/-! ### 1. Alon–Nathanson–Ruzsa (1996) theorem & exact Vandermonde–multinomial identities -/

/-- **Alon–Nathanson–Ruzsa (1996) weighted polynomial-restricted sumset theorem** over any field. -/
theorem card_weightedPolyRestrictedSumset_ge {K : Type*} [Field K] [DecidableEq K] {k N : ℕ}
    (α : Fin k → K) (A : Fin k → Finset K) (hA : ∀ i : Fin k, (A i).Nonempty)
    (Q : MvPolynomial (Fin k) K) (hdeg : N + Q.totalDegree = ∑ i : Fin k, ((A i).card - 1))
    (hcoeff : ((∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N * Q).coeff
      (Finsupp.equivFunOnFinite.symm fun i => (A i).card - 1) ≠ 0) :
    N + 1 ≤ (weightedPolyRestrictedSumset α A Q).card :=
  card_weightedPolyRestrictedSumset_ge_proof α A hA Q hdeg hcoeff

/-- **Alon–Nathanson–Ruzsa (1996) unweighted polynomial-restricted sumset theorem**. -/
theorem card_polyRestrictedSumset_ge {K : Type*} [Field K] [DecidableEq K] {k N : ℕ}
    (A : Fin k → Finset K) (hA : ∀ i : Fin k, (A i).Nonempty)
    (Q : MvPolynomial (Fin k) K) (hdeg : N + Q.totalDegree = ∑ i : Fin k, ((A i).card - 1))
    (hcoeff : ((∑ i : Fin k, MvPolynomial.X i) ^ N * Q).coeff
      (Finsupp.equivFunOnFinite.symm fun i => (A i).card - 1) ≠ 0) :
    N + 1 ≤ (polyRestrictedSumset A Q).card := by
  rw [← weightedPolyRestrictedSumset_one]
  refine card_weightedPolyRestrictedSumset_ge (fun _ : Fin k => (1 : K)) A hA Q hdeg ?_
  simpa only [map_one, one_mul] using hcoeff

/-- Exact integer Vandermonde–multinomial identity
`(∏ d_i!) [X^d]((∑ X_i)^N Vand(X)) = N! Vand(d)`. -/
theorem factorial_mul_coeff_sum_pow_mul_vandermonde {k N : ℕ} (d : Fin k → ℕ)
    (hN : N + k.choose 2 = ∑ i : Fin k, d i) :
    (∏ i : Fin k, ((d i).factorial : ℤ)) *
      (((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ)) ^ N *
        vandermondeMvPoly ℤ k).coeff (Finsupp.equivFunOnFinite.symm d)) =
      (N.factorial : ℤ) * ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((d j : ℤ) - (d i : ℤ)) := by
  have hgen := factorial_mul_coeff_weighted_sum_pow_mul_vandermonde_general
    (fun _ : Fin k => (1 : ℤ)) d hN
  simp only [map_one, one_mul, one_pow, mul_one] at hgen
  rw [hgen, det_descFactorial_eq_det_vandermonde, Matrix.det_vandermonde]

/-- Exact weighted Vandermonde–multinomial identity at equal exponents `d_i = c - 1` (`k ≤ c`). -/
theorem factorial_mul_coeff_weighted_sum_pow_mul_vandermonde {R : Type*} [CommRing R] {k c : ℕ}
    (hkc : k ≤ c) (α : Fin k → R) :
    let N := k * (c - 1) - k.choose 2
    (((c - 1).factorial : R) ^ k) *
      (((∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N *
        vandermondeMvPoly R k).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k => c - 1)) =
      (N.factorial : R) * (∏ i : Fin k, α i ^ (c - k)) *
        (∏ j : Fin k, ((c - 1).descFactorial j.val : R)) *
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (α i - α j) := by
  intro N
  have hN : N + k.choose 2 = ∑ _i : Fin k, (c - 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.sub_add_cancel (choose_two_le_mul_pred hkc)
  have hgen := factorial_mul_coeff_weighted_sum_pow_mul_vandermonde_general α
    (fun _ : Fin k => c - 1) hN
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    det_weighted_descFactorial_eq hkc α] at hgen
  rw [hgen]
  ring

/-! ### 2. Dias da Silva–Hamidoune (1994), Erdős–Heilbronn (1964), & weighted `k`-fold laws -/

/-- **Dias da Silva–Hamidoune theorem (1994)** over every field of prime characteristic `p`
(including `ZMod p` and all extensions `𝔽_{p^e}`, for all `k ≤ A.card`). -/
theorem card_restrictedKSumset_ge_charP {K : Type*} [Field K] [DecidableEq K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {k : ℕ} {A : Finset K} (hkA : k ≤ A.card) :
    min p (k * A.card - k ^ 2 + 1) ≤ (restrictedKSumset k A).card :=
  card_restrictedKSumset_ge_charP_proof hkA

/-- **Dias da Silva–Hamidoune theorem** over every field of characteristic zero. -/
theorem card_restrictedKSumset_ge_charZero {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    {k : ℕ} {A : Finset K} (hkA : k ≤ A.card) :
    k * A.card - k ^ 2 + 1 ≤ (restrictedKSumset k A).card := by
  let c := A.card
  let N := k * (c - k)
  let d : Fin k → ℕ := fun i => (c - k) + i.val
  have hsum_d : ∑ i : Fin k, d i = N + k.choose 2 := by
    dsimp only [d, N]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, sum_fin_val_eq_choose_two]
  rw [show k * c - k ^ 2 + 1 = N + 1 by
    dsimp only [N]
    rw [Nat.mul_sub_left_distrib, sq]]
  exact card_restrictedKSumset_ge_of_coeff_ne_zero d
    (fun i => by dsimp only [d]; have := i.isLt; omega)
    hsum_d (coeff_sum_pow_mul_vandermonde_ne_zero_charZero d hsum_d.symm
      fun i j hj => Nat.add_lt_add_left (Fin.lt_def.mp (Finset.mem_Ioi.mp hj)) _)

/-- **Erdős–Heilbronn symmetric theorem** (`|A ˆ+ A| ≥ min(p, 2 |A| - 3)`) in char `p`. -/
theorem card_restrictedSumset_self_ge_charP {K : Type*} [Field K] [DecidableEq K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {A : Finset K} (hA : 2 ≤ A.card) :
    min p (2 * A.card - 3) ≤ (restrictedSumset A A).card := by
  rw [restrictedSumset_self_eq_restrictedKSumset_two]
  have h := card_restrictedKSumset_ge_charP (K := K) (p := p) (k := 2) (A := A) hA
  rwa [show 2 * A.card - 2 ^ 2 + 1 = 2 * A.card - 3 by omega] at h

/-- **Erdős–Heilbronn symmetric theorem** (`|A ˆ+ A| ≥ 2 |A| - 3`) in characteristic `0`. -/
theorem card_restrictedSumset_self_ge_charZero {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    {A : Finset K} (hA : 2 ≤ A.card) :
    2 * A.card - 3 ≤ (restrictedSumset A A).card := by
  rw [restrictedSumset_self_eq_restrictedKSumset_two]
  have h := card_restrictedKSumset_ge_charZero (K := K) (k := 2) (A := A) hA
  rwa [show 2 * A.card - 2 ^ 2 + 1 = 2 * A.card - 3 by omega] at h

/-- **Erdős–Heilbronn asymmetric theorem** in characteristic `p`: when `A.card ≠ B.card`,
`|A ˆ+ B| ≥ min(p, |A| + |B| - 2)`. -/
theorem card_restrictedSumset_ge_of_card_ne_charP {K : Type*} [Field K] [DecidableEq K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {A B : Finset K} (hA : A.Nonempty) (hB : B.Nonempty)
    (hne : A.card ≠ B.card) :
    min p (A.card + B.card - 2) ≤ (restrictedSumset A B).card :=
  card_restrictedSumset_ge_of_card_ne_charP_proof hA hB hne

/-- **Erdős–Heilbronn asymmetric theorem** in characteristic `0`: when `A.card ≠ B.card`,
`|A ˆ+ B| ≥ |A| + |B| - 2`. -/
theorem card_restrictedSumset_ge_of_card_ne_charZero {K : Type*} [Field K] [DecidableEq K]
    [CharZero K] {A B : Finset K} (hA : A.Nonempty) (hB : B.Nonempty) (hne : A.card ≠ B.card) :
    A.card + B.card - 2 ≤ (restrictedSumset A B).card := by
  wlog hlt : A.card < B.card generalizing A B
  · rw [restrictedSumset_comm A B, add_comm A.card B.card]
    exact this hB hA hne.symm (by omega)
  have hA1 : 1 ≤ A.card := hA.card_pos
  by_cases hAeq1 : A.card = 1
  · rw [show A.card + B.card - 2 = B.card - 1 by omega]
    exact card_restrictedSumset_ge_of_card_one hAeq1
  · let N := A.card + B.card - 3
    have hsum : N + 1 = (A.card - 1) + (B.card - 1) := by omega
    rw [show A.card + B.card - 2 = N + 1 by omega]
    exact card_restrictedSumset_ge_of_coeff_ne_zero (by omega) (by omega) hsum
      (coeff_sum_pow_mul_vandermonde_ne_zero_charZero ![A.card - 1, B.card - 1]
        (by simpa [Fin.sum_univ_two] using hsum)
        (forall_fin2_Ioi (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; omega)))

private theorem zero_mem_weightedRestrictedKSumset_zero {R : Type*} [CommSemiring R]
    [DecidableEq R] (α : Fin 0 → R) (A : Finset R) :
    (0 : R) ∈ weightedRestrictedKSumset α A :=
  Finset.mem_image.mpr ⟨Fin.elim0, Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun i => i.elim0, fun i => i.elim0⟩, by simp⟩

/-- **Weighted `k`-fold Erdős–Heilbronn theorem** in characteristic `0` for pairwise distinct
nonzero weights `α`. -/
theorem card_weightedRestrictedKSumset_ge_charZero {K : Type*} [Field K] [DecidableEq K]
    [CharZero K] {k : ℕ} {α : Fin k → K} (hα_nz : ∀ i, α i ≠ 0) (hα_inj : Function.Injective α)
    {A : Finset K} (hkA : k ≤ A.card) :
    k * A.card - (k + 1).choose 2 + 1 ≤ (weightedRestrictedKSumset α A).card := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simpa using Finset.card_pos.mpr ⟨0, zero_mem_weightedRestrictedKSumset_zero α A⟩
  exact card_weightedRestrictedKSumset_ge_of_ne_zero hα_nz hα_inj hk1 hkA
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    fun j => Nat.cast_ne_zero.mpr
      (Nat.descFactorial_pos.mpr (Nat.le_sub_one_of_lt (j.isLt.trans_le hkA))).ne'

/-- **Weighted `k`-fold Erdős–Heilbronn theorem** in characteristic `p` for pairwise distinct
nonzero weights `α` with `k.choose 2 < p`. -/
theorem card_weightedRestrictedKSumset_ge_charP {K : Type*} [Field K] [DecidableEq K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {k : ℕ} {α : Fin k → K} (hα_nz : ∀ i, α i ≠ 0)
    (hα_inj : Function.Injective α) {A : Finset K} (hkA : k ≤ A.card) (hkp : k.choose 2 < p) :
    min (p + 1 - k) (k * A.card - (k + 1).choose 2 + 1) ≤ (weightedRestrictedKSumset α A).card := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact (min_le_right _ _).trans
      (by simpa using Finset.card_pos.mpr ⟨0, zero_mem_weightedRestrictedKSumset_zero α A⟩)
  by_cases hNp : k * (A.card - 1) - k.choose 2 < p
  · exact (min_le_right _ _).trans
      (card_weightedRestrictedKSumset_ge_charP_core hα_nz hα_inj hk1 hkA hNp)
  · push Not at hNp
    have h2 := Nat.two_mul_choose_two k
    let c' := k + (p - 1 - k.choose 2) / k
    have hdiv_mod := Nat.div_add_mod (p - 1 - k.choose 2) k
    have hmod_lt := Nat.mod_lt (p - 1 - k.choose 2) hk1
    have hmul_c' : k * (c' - 1) = k * (k - 1) + k * ((p - 1 - k.choose 2) / k) := by
      rw [Nat.sub_add_comm hk1, Nat.mul_add]
    have hc'_le_A : c' ≤ A.card := by
      by_contra hgt
      have := Nat.mul_le_mul_left k (show A.card - 1 ≤ c' - 1 by omega)
      omega
    obtain ⟨A', hA'A, hA'card⟩ := Finset.exists_subset_card_eq hc'_le_A
    have hcore := card_weightedRestrictedKSumset_ge_charP_core (A := A') hα_nz hα_inj hk1
      (hA'card ▸ Nat.le_add_right _ _) (by rw [hA'card]; omega)
    have hbound : p + 1 - k ≤ k * A'.card - (k + 1).choose 2 + 1 := by
      rw [hA'card, Nat.choose_two_succ]
      have : k * (c' - 1) = k * c' - k := by rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    exact ((min_le_left _ _).trans hbound).trans
      (hcore.trans (Finset.card_le_card (weightedRestrictedKSumset_mono α hA'A)))

/-- Sharp binary law for distinct nonzero weights `α`, `β` and `2 ≤ |A|`: `min(p, 2 |A| - 2)` when
`α + β ≠ 0`, and `min(p - 1, 2 |A| - 2)` when `α + β = 0` (unit-exact for restricted difference
sets `A ˆ- A`). The law fails if one weight is zero, because the sums then form a dilate of `A`. -/
theorem card_binaryWeightedRestrictedSumset_ge_charP {K : Type*} [Field K] [DecidableEq K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hne : α ≠ β)
    {A : Finset K} (hA : 2 ≤ A.card) :
    min (if α + β = 0 then p - 1 else p) (2 * A.card - 2) ≤
      (weightedRestrictedKSumset ![α, β] A).card := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcalc2 : 2 * A.card - (2 + 1).choose 2 + 1 = 2 * A.card - 2 := by
    rw [show (2 + 1 : ℕ).choose 2 = 3 by decide]
    omega
  have hα_nz : ∀ i : Fin 2, ![α, β] i ≠ 0 := fun i => by fin_cases i <;> assumption
  have hα_inj : Function.Injective (![α, β] : Fin 2 → K) := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  by_cases hsum0 : α + β = 0
  · rw [ite_eq_left hsum0, show p - 1 = p + 1 - 2 by omega, ← hcalc2]
    exact card_weightedRestrictedKSumset_ge_charP (K := K) (p := p) (k := 2)
      hα_nz hα_inj hA (Nat.choose_self 2 ▸ (by omega : 1 < p))
  · rw [ite_eq_right hsum0]
    by_cases hlt : 2 * A.card - 2 < p
    · exact (min_le_right _ _).trans (hcalc2 ▸
        card_weightedRestrictedKSumset_ge_charP_core (K := K) (p := p) (k := 2)
          hα_nz hα_inj (by omega) hA (by omega))
    · push Not at hlt
      by_cases hp2eq : p = 2
      · obtain ⟨a₀, ha₀, a₁, ha₁, ha01⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
        have hmem : ∀ x y : K, x ∈ A → y ∈ A → x ≠ y →
            α * x + β * y ∈ weightedRestrictedKSumset ![α, β] A := fun x y hx hy hxy =>
          Finset.mem_image.mpr ⟨![x, y], Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption,
              fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩,
            by simp [Fin.sum_univ_two]⟩
        have hs_ne : α * a₀ + β * a₁ ≠ α * a₁ + β * a₀ := fun heq =>
          mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr ha01) (by
            rw [show (α - β) * (a₀ - a₁) = (α * a₀ + β * a₁) - (α * a₁ + β * a₀) by ring,
              heq, sub_self])
        exact ((min_le_left _ _).trans_eq hp2eq).trans
          ((Finset.card_pair hs_ne).symm.trans_le (Finset.card_le_card
            (Finset.insert_subset (hmem a₀ a₁ ha₀ ha₁ ha01)
              (Finset.singleton_subset_iff.mpr (hmem a₁ a₀ ha₁ ha₀ ha01.symm)))))
      · have hp_odd := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2eq
        obtain ⟨S, hSA, hANR⟩ := exists_subset_weightedPolyRestrictedSumset_card_ge
          ![α, β] (fun _ => A) ![(p - 1) / 2, (p + 1) / 2]
          (fun i => by fin_cases i <;> simp <;> omega)
          (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Nat.choose_self]; omega)
          (coeff_two_var_linear_pow_mul_vandermonde_ne_zero hp_odd hα hβ hsum0)
        rw [show min p (2 * A.card - 2) = (p - 1) + 1 by omega]
        exact hANR.trans (Finset.card_le_card
          (weightedPolyRestrictedSumset_vandermonde_subset_weightedRestrictedKSumset ![α, β] hSA))

/-! ### 3. Alon's (2000) list-Snevily & odd-prime cyclic Snevily pincer -/

/-- Dyson–Vandermonde square diagonal coefficient
`[∏ X_i^{k-1}] Vand(X)^2 = (-1)^{C(k,2)} k!`. -/
theorem dyson_vandermonde_sq_coeff (k : ℕ) :
    (vandermondeMvPoly ℤ k ^ 2).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k => k - 1) =
      (-1 : ℤ) ^ k.choose 2 * (k.factorial : ℤ) := by
  let d₀ : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ : Fin k => k - 1
  let term (σ : Equiv.Perm (Fin k)) : MvPolynomial (Fin k) ℤ :=
    (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin k, MvPolynomial.X i ^ (σ i).val
  rw [sq, vandermondeMvPoly_eq_sum_perm, Finset.sum_mul, MvPolynomial.coeff_sum]
  have hinner : ∀ σ : Equiv.Perm (Fin k),
      (term σ * ∑ τ : Equiv.Perm (Fin k), term τ).coeff d₀ = (-1 : ℤ) ^ k.choose 2 := by
    intro σ
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ τ : Equiv.Perm (Fin k), (term σ * term τ).coeff d₀ =
        (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
          if ∀ i : Fin k, (σ i).val + (τ i).val = k - 1 then 1 else 0 := fun τ => by
      dsimp only [term, d₀]
      rw [smul_mul_smul_comm, AddMonoidAlgebra.coeff_smul, smul_apply, zsmul_eq_mul,
        prod_X_pow_mul_prod_X_pow, coeff_prod_X_pow_equivFunOnFinite, Int.cast_id]
    simp_rw [hterm]
    let τ₀ : Equiv.Perm (Fin k) := σ.trans Fin.revPerm
    have hval_τ₀ : ∀ i : Fin k, (τ₀ i).val = k - 1 - (σ i).val := fun i => by
      simp only [τ₀, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [Finset.sum_eq_single_of_mem τ₀ (Finset.mem_univ _)]
    · rw [ite_eq_left fun i => by
            have := (σ i).isLt
            rw [hval_τ₀ i]
            omega,
        mul_one,
        show (Equiv.Perm.sign τ₀ : ℤ) =
            (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign (Fin.revPerm (n := k)) : ℤ) by
          change (Equiv.Perm.sign (Fin.revPerm (n := k) * σ) : ℤ) = _
          rw [map_mul, Units.val_mul, mul_comm],
        ← mul_assoc,
        show (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],
        one_mul, sign_revPerm_int]
    · intro τ _ hne
      refine mul_eq_zero_of_right _ (ite_eq_right fun hall => hne (Equiv.ext fun i => Fin.ext ?_))
      have := hall i
      have := (σ i).isLt
      rw [hval_τ₀ i]
      omega
  rw [Finset.sum_congr rfl fun σ _ => hinner σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **Alon's list-Snevily theorem** (Alon 2000): over any field `K` with `k! ≠ 0`, for any
`a : Fin k → K` and lists `B i` of size `k`, there is an injective selection `b i ∈ B i` such that
`i ↦ a i + b i` is also injective. -/
theorem alon_list_snevily {K : Type*} [Field K] {k : ℕ} (hk : (k.factorial : K) ≠ 0)
    (a : Fin k → K) (B : Fin k → Finset K) (hB : ∀ i : Fin k, (B i).card = k) :
    ∃ b : Fin k → K, (∀ i : Fin k, b i ∈ B i) ∧ Function.Injective b ∧
      Function.Injective fun i : Fin k => a i + b i := by
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let S : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.fst < p.snd
  let P₁ : MvPolynomial (Fin k) K := vandermondeMvPoly K k
  let P₂ : MvPolynomial (Fin k) K :=
    ∏ p ∈ S, ((MvPolynomial.X p.snd - MvPolynomial.X p.fst) + MvPolynomial.C (a p.snd - a p.fst))
  obtain ⟨R, hR_eq, hR_deg⟩ := prod_add_C_eq_prod_add_rem S
    (fun p => MvPolynomial.X p.snd - MvPolynomial.X p.fst) (fun _ _ => by total_degree)
    (fun p => a p.snd - a p.fst)
  have hP₁_S : P₁ = ∏ p ∈ S, (MvPolynomial.X p.snd - MvPolynomial.X p.fst) :=
    prod_Ioi_eq_prod_lt_pairs fun i j => MvPolynomial.X j - MvPolynomial.X i
  have hP₁_deg : P₁.totalDegree ≤ k.choose 2 := totalDegree_vandermondeMvPoly_le K k
  have hsum_k : (∑ _i : Fin k, (k - 1)) = 2 * k.choose 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.two_mul_choose_two]
  have hP₁_sq_coeff :
      (P₁ ^ 2).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k => k - 1) ≠ 0 := by
    have hmap := congrArg (Int.castRingHom K) (dyson_vandermonde_sq_coeff k)
    rw [← MvPolynomial.coeff_map, map_pow, map_vandermondeMvPoly] at hmap
    rw [show (P₁ ^ 2).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k => k - 1) =
        (-1 : K) ^ k.choose 2 * (k.factorial : K) by simpa [P₁] using hmap]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hk
  have hScard : S.card = k.choose 2 := Fin.card_lt_pairs_eq_choose_two k
  obtain ⟨b, hbB, hbP⟩ := exists_eval_add_ne_zero_of_coeff_ne_zero
    (M := P₁ ^ 2) (R := P₁ * R) (d := fun _ : Fin k => k - 1) (A := B)
    (by rw [hsum_k]; total_degree)
    (hR_deg.elim (fun h0 => Or.inl (by rw [h0, mul_zero]))
      (fun hlt => Or.inr (hsum_k.symm ▸ (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega))))
    hP₁_sq_coeff (fun i => (hB i).symm ▸ Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos)
  rw [← show P₁ * P₂ = P₁ ^ 2 + P₁ * R by rw [show P₂ = P₁ + R from hP₁_S ▸ hR_eq, sq, mul_add],
    map_mul] at hbP
  have hP₂_eval : MvPolynomial.eval b P₂ =
      MvPolynomial.eval (fun i => a i + b i) (vandermondeMvPoly K k) := by
    rw [vandermondeMvPoly, prod_Ioi_eq_prod_lt_pairs]
    simp only [P₂, S, map_prod, map_add, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact Finset.prod_congr rfl fun _ _ => by ring
  exact ⟨b, hbB, (eval_vandermondeMvPoly_ne_zero_iff b).mp (left_ne_zero_of_mul hbP),
    (eval_vandermondeMvPoly_ne_zero_iff (fun i => a i + b i)).mp
      (hP₂_eval ▸ right_ne_zero_of_mul hbP)⟩

/-- **Snevily's theorem for prime-order cyclic groups** (Alon 2000): for every odd prime `p` and
any `A, B : Finset (ZMod p)` with `A.card = B.card`, there exists a bijection `e : A ≃ B` such that
`a ↦ a.val + (e a).val` is injective. -/
theorem snevily_zmod_odd_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (A B : Finset (ZMod p))
    (hcard : A.card = B.card) :
    ∃ e : A ≃ B, Function.Injective fun a : A => a.val + (e a).val := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hAle : A.card ≤ p := (Finset.card_le_univ A).trans_eq (ZMod.card p)
  by_cases hlt : A.card < p
  · let k := A.card
    let eA : Fin k ≃ A := (Fintype.equivFinOfCardEq (by simp [k])).symm
    obtain ⟨b, hbB, hb_inj, hsum_inj⟩ := alon_list_snevily
      (factorial_ne_zero_of_lt_charP hlt) (fun i => (eA i).val) (fun _ => B) (fun _ => hcard.symm)
    let fB : Fin k → B := fun i => ⟨b i, hbB i⟩
    have hfB_bij : Function.Bijective fB :=
      (Fintype.bijective_iff_injective_and_card fB).mpr
        ⟨fun _ _ h => hb_inj (congrArg Subtype.val h), by simp [k, hcard]⟩
    exact ⟨eA.symm.trans (Equiv.ofBijective fB hfB_bij),
      fun _ _ hxy => eA.symm.injective (hsum_inj (by simpa [fB] using hxy))⟩
  · have hA_univ : A = Finset.univ := Finset.eq_univ_of_card A (by rw [ZMod.card]; omega)
    have hB_univ : B = Finset.univ := Finset.eq_univ_of_card B (by rw [ZMod.card]; omega)
    refine ⟨⟨fun x => ⟨x.val, hB_univ ▸ Finset.mem_univ _⟩,
      fun y => ⟨y.val, hA_univ ▸ Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩,
      fun x y hxy => Subtype.ext (mul_left_cancel₀
        (natCast_ne_zero_of_pos_of_lt_charP (n := 2) (by omega) (by omega))
        (by rw [Nat.cast_ofNat, two_mul, two_mul]; exact hxy))⟩

/-- **Even-order Hall–Paige obstruction:** on `ZMod (2 * m)` (`m ≥ 1`), no bijection `e` has
`x ↦ x + e x` injective. -/
theorem not_snevily_zmod_even {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ e : ZMod (2 * m) ≃ ZMod (2 * m), Function.Injective fun x : ZMod (2 * m) => x + e x := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rintro ⟨e, hinj⟩
  have hsum1 : ∑ x : ZMod (2 * m), (x + e x) = ∑ x : ZMod (2 * m), x :=
    Fintype.sum_bijective (fun x : ZMod (2 * m) => x + e x) (Finite.injective_iff_bijective.mp hinj)
      _ _ fun _ => rfl
  have hsum2 : ∑ x : ZMod (2 * m), (x + e x) =
      (∑ x : ZMod (2 * m), x) + ∑ x : ZMod (2 * m), x := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp e (fun x => x)]
  have hsum_zero : ∑ x : ZMod (2 * m), x = 0 :=
    add_left_cancel (a := ∑ x : ZMod (2 * m), x) (by simpa using hsum2.symm.trans hsum1)
  have hval : ∑ x : ZMod (2 * m), x = ((m * (2 * m - 1) : ℕ) : ZMod (2 * m)) := by
    have heq : ∑ x : ZMod (2 * m), x = ∑ i : Fin (2 * m), (i.val : ZMod (2 * m)) :=
      (Fintype.sum_equiv (ZMod.finEquiv (2 * m)).toEquiv _ _ fun i =>
        (ZMod.finEquiv_eq_natCast i).symm).symm
    rw [heq, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun n => n), Finset.sum_range_id,
      mul_assoc, Nat.mul_div_right _ (by omega)]
  rw [hval, ZMod.natCast_eq_zero_iff] at hsum_zero
  obtain ⟨q, hq⟩ := hsum_zero
  have h2dvd : 2 ∣ 2 * m - 1 :=
    ⟨q, Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by rw [hq]; ring)⟩
  omega

/-! ### 4. Subset-sum pincer & Olson (1968) / Dias da Silva–Hamidoune (1994) zero-sum theorem -/

/-- **Erdős–Heilbronn subset-sum lower bound:** for `0 ∉ A`,
`|Σ(A)| ≥ min(p, ⌊(|A| + 1)² / 4⌋ + 1)`. -/
theorem card_finsetSubsetSums_ge_charP {K : Type*} [Field K] [DecidableEq K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {A : Finset K} (h0 : (0 : K) ∉ A) :
    min p ((A.card + 1) ^ 2 / 4 + 1) ≤ (finsetSubsetSums A).card := by
  let A₀ : Finset K := insert 0 A
  have hA₀card : A₀.card = A.card + 1 := Finset.card_insert_of_notMem h0
  let k := (A.card + 1) / 2
  have hsub : restrictedKSumset k A₀ ⊆ finsetSubsetSums A := by
    intro s hs
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hTA₀, _⟩ := Finset.mem_powersetCard.mp hT
    refine Finset.mem_image.mpr ⟨T.erase 0, Finset.mem_powerset.mpr fun x hx =>
      (Finset.mem_insert.mp (hTA₀ (Finset.mem_erase.mp hx).right)).resolve_left
        (Finset.mem_erase.mp hx).left, ?_⟩
    by_cases h0T : (0 : K) ∈ T
    · simpa using Finset.add_sum_erase T (fun x => x) h0T
    · rw [Finset.erase_eq_of_notMem h0T]
  have hquad : k * (A.card + 1) - k ^ 2 = (A.card + 1) ^ 2 / 4 := by
    rw [show k * (A.card + 1) - k ^ 2 = k * (A.card + 1 - k) by rw [Nat.mul_sub_left_distrib, sq]]
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' (A.card + 1)
    · rw [show k = m by omega, show A.card + 1 - m = m by omega, hm,
        show (2 * m) ^ 2 = 4 * (m * m) by ring, Nat.mul_div_right _ (by omega)]
    · rw [show k = m by omega, show A.card + 1 - m = m + 1 by omega, hm,
        show (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 by ring]
      omega
  have hDSH := card_restrictedKSumset_ge_charP (K := K) (p := p) (k := k) (A := A₀) (by omega)
  rw [hA₀card, hquad] at hDSH
  exact hDSH.trans (Finset.card_le_card hsub)

/-- Matching unit-exact centered-interval attainment of `|Σ(A)| = min(p, ⌊(c + 1)² / 4⌋ + 1)`
for all `c < p` on `ZMod p`. -/
theorem exists_finsetSubsetSums_card_eq_zmod {p c : ℕ} [Fact p.Prime] (hc : c < p) :
    ∃ A : Finset (ZMod p), (0 : ZMod p) ∉ A ∧ A.card = c ∧
      (finsetSubsetSums A).card = min p ((c + 1) ^ 2 / 4 + 1) := by
  let m := c / 2
  let s := c - m
  let idxSet : Finset ℕ := (Finset.range (c + 1)).erase m
  let f : ℕ → ZMod p := fun j => ((j : ℤ) - (m : ℤ) : ZMod p)
  have hf_inj : Set.InjOn f (Finset.range (c + 1)) := fun _ hj₁ _ hj₂ heq =>
    natCast_inj_zmod_of_lt (n := p) ((Finset.mem_range.mp hj₁).trans_le hc)
      ((Finset.mem_range.mp hj₂).trans_le hc)
      (by simpa [f] using congrArg (· + (m : ZMod p)) heq)
  let A : Finset (ZMod p) := idxSet.image f
  have hm_mem : m ∈ Finset.range (c + 1) := Finset.mem_range.mpr (by omega)
  have h0_notMem : (0 : ZMod p) ∉ A := fun h0 => by
    obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp h0
    obtain ⟨hjm, hjr⟩ := Finset.mem_erase.mp hj
    exact hjm (hf_inj hjr hm_mem (hfj.trans (by simp [f])))
  have hAcard : A.card = c := by
    rw [Finset.card_image_of_injOn (hf_inj.mono (Finset.erase_subset m _)),
      Finset.card_erase_of_mem hm_mem, Finset.card_range, Nat.add_sub_cancel]
  refine ⟨A, h0_notMem, hAcard, le_antisymm ?_
    (hAcard ▸ card_finsetSubsetSums_ge_charP (K := ZMod p) (p := p) h0_notMem)⟩
  refine le_min ((Finset.card_le_univ _).trans_eq (ZMod.card p)) ?_
  let lo : ℤ := -((m * (m + 1) / 2 : ℕ) : ℤ)
  let hi : ℤ := ((s * (s + 1) / 2 : ℕ) : ℤ)
  have hsub_icc : finsetSubsetSums A ⊆ (Finset.Icc lo hi).image (Int.cast : ℤ → ZMod p) := by
    intro x hx
    obtain ⟨T, hTA, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨U, hUidx, rfl⟩ := Finset.subset_image_iff.mp (Finset.mem_powerset.mp hTA)
    rw [Finset.sum_image (fun _ ha _ hb h => hf_inj (Finset.erase_subset m _ (hUidx ha))
        (Finset.erase_subset m _ (hUidx hb)) h),
      show (∑ j ∈ U, f j) = ((∑ j ∈ U, ((j : ℤ) - (m : ℤ)) : ℤ) : ZMod p) by simp [f]]
    exact Finset.mem_image.mpr ⟨_, centered_subset_sum_mem_Icc c hUidx, rfl⟩
  have hcard_icc : (Finset.Icc lo hi).card = (c + 1) ^ 2 / 4 + 1 := by
    rw [Int.card_Icc, show hi + 1 - lo = (((m * (m + 1) / 2 + s * (s + 1) / 2 + 1 : ℕ) : ℤ)) by
        dsimp only [lo, hi]
        push_cast
        ring,
      Int.toNat_natCast]
    have hcomb : ∀ n : ℕ, (n / 2) * (n / 2 + 1) / 2 + (n - n / 2) * (n - n / 2 + 1) / 2 =
        (n + 1) ^ 2 / 4 := fun n => by
      obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
      · have h := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one t)
        rw [show 2 * t / 2 = t by omega, show 2 * t - t = t by omega,
          show (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 by ring]
        omega
      · have h1 := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one t)
        have h2 := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one (t + 1))
        rw [show (2 * t + 1) / 2 = t by omega, show 2 * t + 1 - t = t + 1 by omega,
          show (2 * t + 1 + 1) ^ 2 = 4 * ((t + 1) * (t + 1)) by ring]
        have : t * (t + 1) + (t + 1) * (t + 1 + 1) = 2 * ((t + 1) * (t + 1)) := by ring
        omega
    exact congrArg (· + 1) (hcomb c)
  exact (Finset.card_le_card hsub_icc).trans (Finset.card_image_le.trans_eq hcard_icc)

/-- **All-residue & zero-sum nonempty subset-sum theorem** [Olson1968; DiasDaSilvaHamidoune1994]:
for every prime `p` and `A : Finset (ZMod p)` with `4 * p ≤ A.card ^ 2 + 6` (equivalently
`|A| > √(4 p - 7)`), every residue `g : ZMod p` is the sum of a nonempty subset `T ⊆ A`.
Olson (1968) [Olson1968] proved the `O(√p)` completeness theorem for `|A| ≥ √(4 p - 3) + 1`, and
Dias da Silva–Hamidoune (1994) [DiasDaSilvaHamidoune1994] sharpened the threshold to
`4 * p ≤ A.card ^ 2 + 6` via `card_finsetSubsetSums_ge_charP`. -/
theorem olson_forall_exists_nonempty_subset_sum_eq {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA : 4 * p ≤ A.card ^ 2 + 6) (g : ZMod p) :
    ∃ T : Finset (ZMod p), T ⊆ A ∧ T.Nonempty ∧ ∑ x ∈ T, x = g := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdiv : p ≤ A.card ^ 2 / 4 + 1 := by
    obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' A.card
    · rw [ht, show (2 * t) ^ 2 = 4 * (t * t) by ring] at hA ⊢
      omega
    · rw [ht, show (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 by ring] at hA ⊢
      omega
  have hA2 : 2 ≤ A.card := by
    by_contra hlt
    rcases (show A.card = 0 ∨ A.card = 1 by omega) with h | h <;> rw [h] at hA <;> omega
  have hsurj : ∀ B : Finset (ZMod p), (0 : ZMod p) ∉ B → A.card - 1 ≤ B.card →
      ∀ y : ZMod p, ∃ S : Finset (ZMod p), S ⊆ B ∧ ∑ x ∈ S, x = y := by
    intro B h0B hBcard y
    have hge := card_finsetSubsetSums_ge_charP (K := ZMod p) (p := p) h0B
    have hquad : p ≤ (B.card + 1) ^ 2 / 4 + 1 := by
      have := Nat.div_le_div_right (c := 4) (Nat.pow_le_pow_left (by omega : A.card ≤ B.card + 1) 2)
      omega
    rw [min_eq_left hquad] at hge
    have huniv : finsetSubsetSums B = Finset.univ := Finset.eq_univ_of_card _
      (le_antisymm (Finset.card_le_univ _) (by rw [ZMod.card]; exact hge))
    obtain ⟨S, hSB, hSsum⟩ := Finset.mem_image.mp (huniv ▸ Finset.mem_univ y)
    exact ⟨S, Finset.mem_powerset.mp hSB, hSsum⟩
  by_cases hg0 : g = 0
  · subst hg0
    by_cases h0A : (0 : ZMod p) ∈ A
    · exact ⟨{0}, Finset.singleton_subset_iff.mpr h0A, Finset.singleton_nonempty 0, by simp⟩
    · obtain ⟨a₀, ha₀A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨S, hSB, hSsum⟩ := hsurj (A.erase a₀) (fun h => h0A (Finset.mem_of_mem_erase h))
        Finset.pred_card_le_card_erase (-a₀)
      exact ⟨insert a₀ S, Finset.insert_subset ha₀A (hSB.trans (Finset.erase_subset a₀ A)),
        Finset.insert_nonempty a₀ S, by
          rw [Finset.sum_insert fun h => Finset.notMem_erase a₀ A (hSB h), hSsum, add_neg_cancel]⟩
  · obtain ⟨T, hTB, hTsum⟩ :=
      hsurj (A.erase 0) (Finset.notMem_erase 0 A) Finset.pred_card_le_card_erase g
    exact ⟨T, hTB.trans (Finset.erase_subset 0 A),
      Finset.ne_empty_iff_nonempty.mp fun hemp => hg0 (by simpa [hemp] using hTsum.symm), hTsum⟩

/-- Matching zero-sum-free subset `{1, …, m} ⊆ ZMod p` whenever `m * (m + 1) < 2 * p`. -/
theorem exists_zero_sum_free_subset_zmod {p m : ℕ} [Fact p.Prime] (hm : m * (m + 1) < 2 * p) :
    ∃ A : Finset (ZMod p), A.card = m ∧ ∀ T : Finset (ZMod p), T ⊆ A → T.Nonempty →
      ∑ x ∈ T, x ≠ 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmp : m < p := by
    by_contra hge
    have := Nat.mul_le_mul (show p ≤ m by omega) (show 2 ≤ m + 1 by omega)
    omega
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.Icc 1 m) := fun _ ha _ hb heq =>
    natCast_inj_zmod_of_lt ((Finset.mem_Icc.mp ha).right.trans_lt hmp)
      ((Finset.mem_Icc.mp hb).right.trans_lt hmp) heq
  refine ⟨(Finset.Icc 1 m).image (Nat.cast : ℕ → ZMod p),
    by rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega, fun T hTA hTne => ?_⟩
  obtain ⟨S, hSIcc, rfl⟩ := Finset.subset_image_iff.mp hTA
  obtain ⟨j₀, hj₀⟩ := Finset.image_nonempty.mp hTne
  rw [Finset.sum_image (fun _ ha _ hb h => hinj (hSIcc ha) (hSIcc hb) h), ← Nat.cast_sum]
  have hsum_pos : 1 ≤ ∑ j ∈ S, j :=
    (Finset.mem_Icc.mp (hSIcc hj₀)).left.trans
      (Finset.single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hj₀)
  have hsum_le : ∑ j ∈ S, j ≤ m * (m + 1) / 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSIcc (fun _ _ _ => Nat.zero_le _)).trans_eq
      (by simpa using sum_Icc_sub_eq_tri 0 m)
  exact natCast_ne_zero_of_pos_of_lt_charP (by omega) (by omega)

/-! ### 5. Unit-exact AP extremals & complete three-tier `ZMod n` (`n ≥ 2`) modular dichotomies -/

/-- Nondegenerate APs achieve unit-exact equality `|k^∧ A| = min(p, k c - k² + 1)` for all
`k ≤ c ≤ p`. -/
theorem card_restrictedKSumset_ap_zmod {p k c : ℕ} [Fact p.Prime] (hkc : k ≤ c)
    (hcp : c ≤ p) (a d : ZMod p) (hd : d ≠ 0) :
    let A : Finset (ZMod p) := (Finset.range c).image fun j => a + j • d
    A.card = c ∧ (restrictedKSumset k A).card = min p (k * c - k ^ 2 + 1) := by
  intro A
  have hinj : Set.InjOn (fun j : ℕ => a + j • d) (Finset.range c) := injOn_ap_zmod hcp a d hd
  have hAcard : A.card = c := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  refine ⟨hAcard, le_antisymm ?_
    (hAcard ▸ card_restrictedKSumset_ge_charP (K := ZMod p) (p := p) (k := k) (A := A)
      (hAcard ▸ hkc))⟩
  refine le_min ((Finset.card_le_univ _).trans_eq (ZMod.card p)) ?_
  let lo := k.choose 2
  let hi := k * (c - k) + k.choose 2
  have hsub : restrictedKSumset k A ⊆
      (Finset.Icc lo hi).image fun s : ℕ => k • a + s • d := by
    intro y hy
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hTA, hTcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨S, hSr, rfl⟩ := Finset.subset_image_iff.mp hTA
    have hScard : S.card = k := by rwa [Finset.card_image_of_injOn (hinj.mono hSr)] at hTcard
    rw [Finset.sum_image (fun _ hu _ hv h => hinj (hSr hu) (hSr hv) h), Finset.sum_add_distrib,
      Finset.sum_const, hScard, ← Finset.sum_smul]
    refine Finset.mem_image.mpr
      ⟨∑ j ∈ S, j, Finset.mem_Icc.mpr ⟨choose_two_le_sum_finset_nat hScard, ?_⟩, rfl⟩
    let S' : Finset ℕ := S.image fun j => c - 1 - j
    have hS'_inj : Set.InjOn (fun j => c - 1 - j) S := fun _ hj₁ _ hj₂ heq => by
      have := Finset.mem_range.mp (hSr hj₁)
      have := Finset.mem_range.mp (hSr hj₂)
      dsimp only at heq
      omega
    have hlo' : k.choose 2 ≤ ∑ j ∈ S', j :=
      choose_two_le_sum_finset_nat (by rw [Finset.card_image_of_injOn hS'_inj, hScard])
    have hsum_add : (∑ j ∈ S, j) + (∑ j ∈ S', j) = k * (c - 1) := by
      rw [Finset.sum_image (fun _ hu _ hv h => hS'_inj hu hv h), ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun j hj => Nat.add_sub_of_le (Nat.le_sub_one_of_lt
          (Finset.mem_range.mp (hSr hj))), Finset.sum_const, hScard, smul_eq_mul]
    have h2 := Nat.two_mul_choose_two k
    have hmul_sub : k * (c - k) + k * (k - 1) = k * (c - 1) := by
      cases k with
      | zero => simp
      | succ m =>
        rw [← Nat.mul_add]
        congr 1
        omega
    dsimp only [hi]
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by
    rw [Nat.card_Icc, show k * c - k ^ 2 = k * (c - k) by rw [Nat.mul_sub_left_distrib, sq]]
    dsimp only [lo, hi]
    omega))

/-- Nondegenerate nested APs achieve unit-exact equality `|A₁ ˆ+ A₂| = min(p, c₁ + c₂ - 2)` for all
`1 ≤ c₁ < c₂ ≤ p`. -/
theorem card_restrictedSumset_ap_zmod_of_lt {p c₁ c₂ : ℕ} [Fact p.Prime] (hc₁ : 1 ≤ c₁)
    (hlt : c₁ < c₂) (hc₂ : c₂ ≤ p) (a d : ZMod p) (hd : d ≠ 0) :
    let A₁ : Finset (ZMod p) := (Finset.range c₁).image fun j => a + j • d
    let A₂ : Finset (ZMod p) := (Finset.range c₂).image fun j => a + j • d
    A₁.card = c₁ ∧ A₂.card = c₂ ∧ (restrictedSumset A₁ A₂).card = min p (c₁ + c₂ - 2) := by
  intro A₁ A₂
  have hinj₂ : Set.InjOn (fun j : ℕ => a + j • d) (Finset.range c₂) := injOn_ap_zmod hc₂ a d hd
  have h1 : A₁.card = c₁ := by
    rw [Finset.card_image_of_injOn (hinj₂.mono (Finset.range_mono hlt.le)), Finset.card_range]
  have h2 : A₂.card = c₂ := by rw [Finset.card_image_of_injOn hinj₂, Finset.card_range]
  refine ⟨h1, h2, le_antisymm ?_
    (h1 ▸ h2 ▸ card_restrictedSumset_ge_of_card_ne_charP (K := ZMod p) (p := p)
      (A := A₁) (B := A₂) (Finset.card_pos.mp (by omega))
      (Finset.card_pos.mp (by omega)) (by omega))⟩
  refine le_min ((Finset.card_le_univ _).trans_eq (ZMod.card p)) ?_
  have hsub : restrictedSumset A₁ A₂ ⊆
      (Finset.Icc 1 (c₁ + c₂ - 2)).image fun s : ℕ => (2 : ℕ) • a + s • d := by
    intro y hy
    obtain ⟨⟨x₁, x₂⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨hx₁, hx₂⟩, hne⟩ := (Finset.mem_filter.mp hp).imp_left Finset.mem_product.mp
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hx₂
    have := Finset.mem_range.mp hj₁
    have := Finset.mem_range.mp hj₂
    have hjne : j₁ ≠ j₂ := fun h => hne (by rw [h])
    refine Finset.mem_image.mpr ⟨j₁ + j₂, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans_eq (by rw [Nat.card_Icc]; omega))

/-- **Tier 1 exact modular dichotomy:** asymmetric Erdős–Heilbronn holds on `ZMod n` (`n ≥ 2`)
if and only if `n` is prime. -/
theorem asymErdosHeilbronn_zmod_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    (∀ A B : Finset (ZMod n), A.Nonempty → B.Nonempty → A.card ≠ B.card →
      min n (A.card + B.card - 2) ≤ (restrictedSumset A B).card) ↔ n.Prime := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hall
    by_contra hnp
    by_cases heven : 2 ∣ n
    · obtain ⟨a, ha⟩ := heven
      have ha2 : 2 ≤ a := by
        by_contra hlt
        exact hnp (show n = 2 by omega ▸ Nat.prime_two)
      let A : Finset (ZMod n) := {0, (a : ZMod n)}
      let B : Finset (ZMod n) := {0, 1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n)}
      have hAcard : A.card = 2 := Finset.card_pair fun h =>
        absurd (natCast_inj_zmod_of_lt (n := n) (u := 0) (v := a) (by omega) (by omega)
          (by simpa using h)) (by omega)
      have hBcard : B.card = 4 := card_four_pair_zmod ha2 ha
      have hsub : restrictedSumset A B ⊆ {1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n)} := by
        intro y hy
        obtain ⟨⟨x, z⟩, hp, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨⟨hx, hz⟩, hne⟩ := (Finset.mem_filter.mp hp).imp_left Finset.mem_product.mp
        obtain ⟨_, ha_a1, ha_1⟩ := add_half_zmod_eq ha
        simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hx hz
        rcases hx with rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;>
          simp only [zero_add, add_zero, ha_1, ha_a1, Finset.mem_insert, Finset.mem_singleton,
            ne_eq, not_true_eq_false, true_or, or_true] at hne ⊢
      have hcard_le : (restrictedSumset A B).card ≤ 3 := by finset_card
      have hbound := hall A B (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
        (by omega)
      omega
    · by_cases h9 : n = 9
      · subst h9
        exact absurd
          (hall ({0, 3} : Finset (ZMod 9)) {0, 1, 3, 4, 7} (by decide) (by decide) (by decide))
          (by decide)
      · obtain ⟨B, hB5, h3B, h0B, hclosed⟩ := exists_odd_composite_subgroup_zmod hn hnp heven h9
        have hsub := hclosed _ (Finset.erase_subset 0 B)
        have hbound := hall (B.erase 0) B (by finset_card) (by finset_card) (by finset_card)
        finset_card
  · intro hp A B hA hB hne
    have : Fact n.Prime := ⟨hp⟩
    exact card_restrictedSumset_ge_of_card_ne_charP hA hB hne

/-- **Tier 2 exact modular dichotomy:** all-`k` Dias da Silva–Hamidoune holds on `ZMod n` (`n ≥ 2`)
if and only if `n.Prime ∨ n = 4`. -/
theorem diasDaSilvaHamidoune_zmod_iff {n : ℕ} (hn : 2 ≤ n) :
    (∀ (k : ℕ) (A : Finset (ZMod n)), 1 ≤ k → k ≤ A.card →
      min n (k * A.card - k ^ 2 + 1) ≤ (restrictedKSumset k A).card) ↔ n.Prime ∨ n = 4 := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    obtain ⟨hnp, hne4⟩ := hnot
    by_cases h9 : n = 9
    · subst h9
      let A : Finset (ZMod 9) := {0, 1, 3, 4, 6, 7}
      have hAcard : A.card = 6 := by decide
      have hnot6 : (6 : ZMod 9) ∉ restrictedKSumset 3 A := by
        have h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → a + (b + c) ≠ 6 := by decide
        intro hmem
        obtain ⟨T, hT, hsum⟩ := Finset.mem_image.mp hmem
        obtain ⟨hTA, hT3⟩ := Finset.mem_powersetCard.mp hT
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
        have ha : a ∉ ({b, c} : Finset (ZMod 9)) := by simp [hab, hac]
        rw [Finset.sum_insert ha, Finset.sum_pair hbc] at hsum
        exact h3 a (hTA (by simp)) b (hTA (by simp)) c (hTA (by simp)) hab hac hbc hsum
      have hcard9 : Fintype.card (ZMod 9) = 9 := ZMod.card 9
      have hcard_le : (restrictedKSumset 3 A).card ≤ 8 := by finset_card [hcard9]
      have hbound := hall 3 A (by omega) (by omega)
      omega
    · obtain ⟨A, hA2, hlt⟩ := not_sym_eh_of_composite_ne_four_nine hn hnp hne4 h9
      have hbound := hall 2 A (by omega) hA2
      rw [← restrictedSumset_self_eq_restrictedKSumset_two,
        show 2 * A.card - 2 ^ 2 + 1 = 2 * A.card - 3 by omega] at hbound
      omega
  · rintro (hp | rfl) k A hk1 hkA
    · have : Fact n.Prime := ⟨hp⟩
      exact card_restrictedKSumset_ge_charP hkA
    · exact dsh_zmod_four k A hk1 hkA

/-- **Tier 3 exact modular dichotomy:** symmetric `k = 2` Erdős–Heilbronn holds on `ZMod n`
(`n ≥ 2`) if and only if `n.Prime ∨ n = 4 ∨ n = 9`. -/
theorem erdosHeilbronn_self_zmod_iff {n : ℕ} (hn : 2 ≤ n) :
    (∀ A : Finset (ZMod n), 2 ≤ A.card →
      min n (2 * A.card - 3) ≤ (restrictedSumset A A).card) ↔ n.Prime ∨ n = 4 ∨ n = 9 := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    obtain ⟨hnp, hne4, hne9⟩ := hnot
    obtain ⟨A, hA2, hlt⟩ := not_sym_eh_of_composite_ne_four_nine hn hnp hne4 hne9
    exact not_le_of_gt hlt (hall A hA2)
  · rintro (hp | rfl | rfl) A hA
    · have : Fact n.Prime := ⟨hp⟩
      exact card_restrictedSumset_self_ge_charP hA
    · rw [restrictedSumset_self_eq_restrictedKSumset_two]
      have h := dsh_zmod_four 2 A (by omega) hA
      rwa [show 2 * A.card - 2 ^ 2 + 1 = 2 * A.card - 3 by omega] at h
    · exact erdosHeilbronn_self_zmod_nine A hA

end Cslib.Combinatorics.Additive
