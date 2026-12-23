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
    N + 1 ≤ (polyRestrictedSumset A Q).card :=
  weightedPolyRestrictedSumset_one A Q ▸ card_weightedPolyRestrictedSumset_ge
    (fun _ : Fin k => (1 : K)) A hA Q hdeg (by simpa only [map_one, one_mul] using hcoeff)

/-- Exact integer Vandermonde–multinomial identity
`(∏ d_i!) [X^d]((∑ X_i)^N Vand(X)) = N! Vand(d)`. -/
theorem factorial_mul_coeff_sum_pow_mul_vandermonde {k N : ℕ} (d : Fin k → ℕ)
    (hN : N + k.choose 2 = ∑ i : Fin k, d i) :
    (∏ i : Fin k, ((d i).factorial : ℤ)) *
      (((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ)) ^ N *
        vandermondeMvPoly ℤ k).coeff (Finsupp.equivFunOnFinite.symm d)) =
      (N.factorial : ℤ) * ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((d j : ℤ) - (d i : ℤ)) := by
  simpa [det_descFactorial_eq_det_vandermonde, Matrix.det_vandermonde] using
    factorial_mul_coeff_weighted_sum_pow_mul_vandermonde_general (fun _ : Fin k => (1 : ℤ)) d hN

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
  have hgen := factorial_mul_coeff_weighted_sum_pow_mul_vandermonde_general α
    (fun _ : Fin k => c - 1) (by simpa using Nat.sub_add_cancel (choose_two_le_mul_pred hkc))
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
  let d : Fin k → ℕ := fun i => A.card - k + i.val
  have hsum : ∑ i : Fin k, d i = k * (A.card - k) + k.choose 2 := by
    simp [d, Finset.sum_add_distrib, sum_fin_val_eq_choose_two]
  rw [show k * A.card - k ^ 2 = k * (A.card - k) by rw [Nat.mul_sub_left_distrib, sq]]
  exact card_restrictedKSumset_ge_of_coeff_ne_zero d (fun i => by dsimp only [d]; omega) hsum
    (coeff_sum_pow_mul_vandermonde_ne_zero_charZero d hsum.symm
      fun i j hj => Nat.add_lt_add_left (Fin.lt_def.mp (Finset.mem_Ioi.mp hj)) _)

/-- **Erdős–Heilbronn symmetric theorem** (`|A ˆ+ A| ≥ min(p, 2 |A| - 3)`) in char `p`. -/
theorem card_restrictedSumset_self_ge_charP {K : Type*} [Field K] [DecidableEq K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {A : Finset K} (hA : 2 ≤ A.card) :
    min p (2 * A.card - 3) ≤ (restrictedSumset A A).card := by
  exact (show 2 * A.card - 3 = 2 * A.card - 2 ^ 2 + 1 by omega) ▸
    restrictedSumset_self_eq_restrictedKSumset_two A ▸ card_restrictedKSumset_ge_charP hA

/-- **Erdős–Heilbronn symmetric theorem** (`|A ˆ+ A| ≥ 2 |A| - 3`) in characteristic `0`. -/
theorem card_restrictedSumset_self_ge_charZero {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    {A : Finset K} (hA : 2 ≤ A.card) :
    2 * A.card - 3 ≤ (restrictedSumset A A).card := by
  exact (show 2 * A.card - 3 = 2 * A.card - 2 ^ 2 + 1 by omega) ▸
    restrictedSumset_self_eq_restrictedKSumset_two A ▸ card_restrictedKSumset_ge_charZero hA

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
  · rw [restrictedSumset_comm, add_comm A.card]
    exact this hB hA hne.symm (by omega)
  have := hA.card_pos
  by_cases h1 : A.card = 1
  · exact le_trans (by omega) (card_restrictedSumset_ge_of_card_one h1)
  · rw [show A.card + B.card - 2 = (A.card + B.card - 3) + 1 by omega]
    exact card_restrictedSumset_ge_of_coeff_ne_zero (by omega) (by omega) (by omega)
      (coeff_sum_pow_mul_vandermonde_ne_zero_charZero ![A.card - 1, B.card - 1]
        (by simp [Fin.sum_univ_two]; omega) (forall_fin2_Ioi (by simp; omega)))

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
  · let c' := k + (p - 1 - k.choose 2) / k
    have hdiv := Nat.div_add_mod (p - 1 - k.choose 2) k
    have hmod := Nat.mod_lt (p - 1 - k.choose 2) hk1
    have hmul : k * (c' - 1) = 2 * k.choose 2 + k * ((p - 1 - k.choose 2) / k) := by
      rw [Nat.two_mul_choose_two, Nat.sub_add_comm hk1, Nat.mul_add]
    obtain ⟨A', hA'A, hA'c⟩ := Finset.exists_subset_card_eq (s := A) (n := c') <| by
      by_contra hgt
      have := Nat.mul_le_mul_left k (show A.card - 1 ≤ c' - 1 by omega)
      omega
    have hcore := card_weightedRestrictedKSumset_ge_charP_core (A := A') hα_nz hα_inj hk1
      (hA'c ▸ Nat.le_add_right _ _) (by simp only [hA'c]; omega)
    have hsub := Finset.card_le_card (weightedRestrictedKSumset_mono α hA'A)
    have hch := Nat.choose_two_succ k
    have hkc' : k * (c' - 1) = k * c' - k := by rw [Nat.mul_sub_left_distrib, mul_one]
    simp only [hA'c] at hcore; omega

/-- Sharp binary law for distinct nonzero weights `α`, `β` and `2 ≤ |A|`: `min(p, 2 |A| - 2)` when
`α + β ≠ 0`, and `min(p - 1, 2 |A| - 2)` when `α + β = 0` (unit-exact for restricted difference
sets `A ˆ- A`). The law fails if one weight is zero, because the sums then form a dilate of `A`. -/
theorem card_binaryWeightedRestrictedSumset_ge_charP {K : Type*} [Field K] [DecidableEq K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hne : α ≠ β)
    {A : Finset K} (hA : 2 ≤ A.card) :
    min (if α + β = 0 then p - 1 else p) (2 * A.card - 2) ≤
      (weightedRestrictedKSumset ![α, β] A).card := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hα_nz : ∀ i : Fin 2, ![α, β] i ≠ 0 := fun i => by fin_cases i <;> assumption
  have hα_inj : Function.Injective (![α, β] : Fin 2 → K) := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  have hbase := card_weightedRestrictedKSumset_ge_charP (K := K) (p := p) (k := 2)
    hα_nz hα_inj hA (by simp; omega)
  have hch : (2 + 1 : ℕ).choose 2 = 3 := by decide
  split_ifs with hsum0
  · omega
  by_cases hlt : 2 * A.card - 2 < p
  · omega
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hp_odd
  · obtain ⟨a₀, ha₀, a₁, ha₁, ha01⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hmem {x y : K} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
        α * x + β * y ∈ weightedRestrictedKSumset ![α, β] A :=
      Finset.mem_image.mpr ⟨![x, y], Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption,
          fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩,
        by simp [Fin.sum_univ_two]⟩
    exact (min_le_left _ _).trans <| Finset.one_lt_card.mpr
      ⟨_, hmem ha₀ ha₁ ha01, _, hmem ha₁ ha₀ ha01.symm, fun h =>
        mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr ha01) (by grind)⟩
  · obtain ⟨S, hSA, hANR⟩ := exists_subset_weightedPolyRestrictedSumset_card_ge
      ![α, β] (fun _ => A) ![(p - 1) / 2, (p + 1) / 2]
      (fun i => by fin_cases i <;> simp <;> omega) (by simp [Fin.sum_univ_two]; omega)
      (coeff_two_var_linear_pow_mul_vandermonde_ne_zero hp_odd hα hβ hsum0)
    exact (min_le_left _ _).trans <| (by omega : p ≤ (p - 1) + 1).trans <| hANR.trans <|
      Finset.card_le_card <|
        weightedPolyRestrictedSumset_vandermonde_subset_weightedRestrictedKSumset ![α, β] hSA

/-! ### 3. Alon's (2000) list-Snevily & odd-prime cyclic Snevily pincer -/

/-- Dyson–Vandermonde square diagonal coefficient
`[∏ X_i^{k-1}] Vand(X)^2 = (-1)^{C(k,2)} k!`. -/
theorem dyson_vandermonde_sq_coeff (k : ℕ) :
    (vandermondeMvPoly ℤ k ^ 2).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k => k - 1) =
      (-1 : ℤ) ^ k.choose 2 * (k.factorial : ℤ) := by
  rw [sq, vandermondeMvPoly_eq_sum_perm, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine (Finset.sum_congr rfl (g := fun _ => (-1 : ℤ) ^ k.choose 2) fun σ _ => ?_).trans
    (by simp [Fintype.card_perm, mul_comm])
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  simp_rw [smul_mul_smul_comm, AddMonoidAlgebra.coeff_smul, smul_apply, zsmul_eq_mul,
    prod_X_pow_mul_prod_X_pow, coeff_prod_X_pow_equivFunOnFinite, Int.cast_id]
  rw [Finset.sum_eq_single_of_mem (σ.trans Fin.revPerm) (Finset.mem_univ _) fun τ _ hne =>
    mul_eq_zero_of_right _ <| ite_eq_right fun h => hne <| Equiv.ext fun i => Fin.ext <| by
      have := h i
      simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]; omega,
    ite_eq_left fun i => by simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]; omega,
    show (Equiv.Perm.sign (σ.trans Fin.revPerm) : ℤ) =
        (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ k.choose 2 by
      rw [show σ.trans Fin.revPerm = Fin.revPerm * σ from rfl, map_mul, Units.val_mul,
        sign_revPerm_int, mul_comm]]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- **Alon's list-Snevily theorem** (Alon 2000): over any field `K` with `k! ≠ 0`, for any
`a : Fin k → K` and lists `B i` of size `k`, there is an injective selection `b i ∈ B i` such that
`i ↦ a i + b i` is also injective. -/
theorem alon_list_snevily {K : Type*} [Field K] {k : ℕ} (hk : (k.factorial : K) ≠ 0)
    (a : Fin k → K) (B : Fin k → Finset K) (hB : ∀ i : Fin k, (B i).card = k) :
    ∃ b : Fin k → K, (∀ i : Fin k, b i ∈ B i) ∧ Function.Injective b ∧
      Function.Injective fun i : Fin k => a i + b i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let S : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
  let P₁ : MvPolynomial (Fin k) K := vandermondeMvPoly K k
  obtain ⟨R, hR_eq, hR_deg⟩ := prod_add_C_eq_prod_add_rem S
    (fun p => MvPolynomial.X p.2 - MvPolynomial.X p.1) (fun _ _ => by total_degree)
    (fun p => a p.2 - a p.1)
  have hP₁_deg : P₁.totalDegree ≤ k.choose 2 := totalDegree_vandermondeMvPoly_le K k
  have hsum_k : (∑ _ : Fin k, (k - 1)) = 2 * k.choose 2 := by simp [Nat.two_mul_choose_two]
  have hScard : S.card = k.choose 2 := Fin.card_lt_pairs_eq_choose_two k
  have hcoeff : (P₁ ^ 2).coeff (Finsupp.equivFunOnFinite.symm fun _ => k - 1) ≠ 0 := by
    rw [show P₁ = vandermondeMvPoly K k from rfl, ← map_vandermondeMvPoly K k, ← map_pow,
      MvPolynomial.coeff_map, dyson_vandermonde_sq_coeff]
    simpa using mul_ne_zero (pow_ne_zero (k.choose 2) (by norm_num : (-1 : K) ≠ 0)) hk
  obtain ⟨b, hbB, hbP⟩ := exists_eval_add_ne_zero_of_coeff_ne_zero (M := P₁ ^ 2) (R := P₁ * R)
    (d := fun _ => k - 1) (A := B) (by total_degree [hsum_k])
    (hR_deg.elim (fun h0 => Or.inl (by simp [h0])) fun hlt =>
      Or.inr (hsum_k.symm ▸ (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)))
    hcoeff fun i => by simp only [hB i]; omega
  have hP₁P₂ : MvPolynomial.eval b P₁ * MvPolynomial.eval b (P₁ + R) ≠ 0 := by
    simpa [sq, mul_add] using hbP
  have hP₂_eval : MvPolynomial.eval b (P₁ + R) = MvPolynomial.eval (fun i => a i + b i) P₁ := by
    rw [show P₁ = ∏ p ∈ S, (MvPolynomial.X p.2 - MvPolynomial.X p.1) from
      prod_Ioi_eq_prod_lt_pairs _, ← hR_eq]
    simp only [map_prod, map_add, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact Finset.prod_congr rfl fun _ _ => by ring
  exact ⟨b, hbB, (eval_vandermondeMvPoly_ne_zero_iff b).mp (left_ne_zero_of_mul hP₁P₂),
    (eval_vandermondeMvPoly_ne_zero_iff _).mp (hP₂_eval ▸ right_ne_zero_of_mul hP₁P₂)⟩

/-- **Snevily's theorem for prime-order cyclic groups** (Alon 2000): for every odd prime `p` and
any `A, B : Finset (ZMod p)` with `A.card = B.card`, there exists a bijection `e : A ≃ B` such that
`a ↦ a.val + (e a).val` is injective. -/
theorem snevily_zmod_odd_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (A B : Finset (ZMod p))
    (hcard : A.card = B.card) :
    ∃ e : A ≃ B, Function.Injective fun a : A => a.val + (e a).val := by
  have hp2 := (Fact.out : p.Prime).two_le
  by_cases hlt : A.card < p
  · let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    obtain ⟨b, hbB, hb_inj, hsum_inj⟩ := alon_list_snevily
      (factorial_ne_zero_of_lt_charP hlt) (fun i => (eA i).val) (fun _ => B) (fun _ => hcard.symm)
    exact ⟨eA.symm.trans (Equiv.ofBijective (fun i => ⟨b i, hbB i⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ h => hb_inj (congrArg Subtype.val h), by simp [hcard]⟩)),
      fun _ _ hxy => eA.symm.injective (hsum_inj (by simpa using hxy))⟩
  · have hcardA : A.card = Fintype.card (ZMod p) :=
      le_antisymm (Finset.card_le_univ A) (by simp only [ZMod.card]; omega)
    exact ⟨Equiv.subtypeEquivRight fun _ => by simp [Finset.eq_univ_of_card A hcardA,
        Finset.eq_univ_of_card B (hcard ▸ hcardA)], fun _ _ hxy => Subtype.ext <|
      mul_left_cancel₀ (natCast_ne_zero_of_pos_of_lt_charP (n := 2) (by omega) (by omega))
        (by simpa [two_mul] using hxy)⟩

/-- **Even-order Hall–Paige obstruction:** on `ZMod (2 * m)` (`m ≥ 1`), no bijection `e` has
`x ↦ x + e x` injective. -/
theorem not_snevily_zmod_even {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ e : ZMod (2 * m) ≃ ZMod (2 * m), Function.Injective fun x : ZMod (2 * m) => x + e x := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rintro ⟨e, hinj⟩
  have hsum : ∑ x : ZMod (2 * m), (x + e x) = ∑ x : ZMod (2 * m), x :=
    Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp hinj) _ _ fun _ => rfl
  rw [Finset.sum_add_distrib, Equiv.sum_comp e (fun x => x), add_eq_left,
    ← Fintype.sum_equiv (ZMod.finEquiv (2 * m)).toEquiv _ _
      (fun i => (ZMod.finEquiv_eq_natCast i).symm),
    ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun n => n), Finset.sum_range_id,
    mul_assoc, Nat.mul_div_right _ (by omega), ZMod.natCast_eq_zero_iff] at hsum
  obtain ⟨q, hq⟩ := hsum
  have : 2 * q = 2 * m - 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by nlinarith)
  omega

/-! ### 4. Subset-sum pincer & Olson (1968) / Dias da Silva–Hamidoune (1994) zero-sum theorem -/

private theorem card_eq_min_zmod_of_subset_image {α : Type*} {p M : ℕ} [NeZero p]
    {S : Finset (ZMod p)} (T : Finset α) (f : α → ZMod p)
    (hle : min p M ≤ S.card) (hsub : S ⊆ T.image f) (hcard : T.card = M) :
    S.card = min p M :=
  le_antisymm (le_min ((Finset.card_le_univ _).trans_eq (ZMod.card p))
    ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq hcard))) hle

/-- **Erdős–Heilbronn subset-sum lower bound:** for `0 ∉ A`,
`|Σ(A)| ≥ min(p, ⌊(|A| + 1)² / 4⌋ + 1)`. -/
theorem card_finsetSubsetSums_ge_charP {K : Type*} [Field K] [DecidableEq K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {A : Finset K} (h0 : (0 : K) ∉ A) :
    min p ((A.card + 1) ^ 2 / 4 + 1) ≤ (finsetSubsetSums A).card := by
  set k := (A.card + 1) / 2
  have hsub : restrictedKSumset k (insert 0 A) ⊆ finsetSubsetSums A :=
    Finset.image_subset_iff.mpr fun T hT => Finset.mem_image.mpr ⟨T.erase 0,
      Finset.mem_powerset.mpr fun x hx => (Finset.mem_insert.mp
        ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_erase.mp hx).2)).resolve_left
          (Finset.mem_erase.mp hx).1, Finset.sum_erase T (rfl : (0 : K) = 0)⟩
  have hquad : k * (A.card + 1) - k ^ 2 = (A.card + 1) ^ 2 / 4 := by
    have hdm : 2 * k + (A.card + 1) % 2 = A.card + 1 := Nat.div_add_mod _ 2
    have hmul : k * (A.card + 1) - k ^ 2 = k * (A.card + 1 - k) := by
      rw [Nat.mul_sub_left_distrib, sq]
    have : (A.card + 1) ^ 2 = 4 * (k * (A.card + 1) - k ^ 2) + (A.card + 1) % 2 := by
      rcases (show (A.card + 1) % 2 = 0 ∨ (A.card + 1) % 2 = 1 by omega) with h | h <;>
        nlinarith [show k + (A.card + 1 - k) = A.card + 1 by omega]
    omega
  refine le_trans ?_ (Finset.card_le_card hsub)
  simpa only [Finset.card_insert_of_notMem h0, hquad] using
    card_restrictedKSumset_ge_charP (K := K) (p := p) (k := k) (A := insert 0 A)
      (by simp only [Finset.card_insert_of_notMem h0]; omega)

/-- Matching unit-exact centered-interval attainment of `|Σ(A)| = min(p, ⌊(c + 1)² / 4⌋ + 1)`
for all `c < p` on `ZMod p`. -/
theorem exists_finsetSubsetSums_card_eq_zmod {p c : ℕ} [Fact p.Prime] (hc : c < p) :
    ∃ A : Finset (ZMod p), (0 : ZMod p) ∉ A ∧ A.card = c ∧
      (finsetSubsetSums A).card = min p ((c + 1) ^ 2 / 4 + 1) := by
  let m := c / 2
  let s := c - m
  let f : ℕ → ZMod p := fun j => ((j : ℤ) - (m : ℤ) : ZMod p)
  have hf_inj : Set.InjOn f (Finset.range (c + 1)) := fun _ hj₁ _ hj₂ heq =>
    natCast_inj_zmod_of_lt (n := p) ((Finset.mem_range.mp hj₁).trans_le hc)
      ((Finset.mem_range.mp hj₂).trans_le hc) (by simpa [f] using congrArg (· + (m : ZMod p)) heq)
  let A : Finset (ZMod p) := ((Finset.range (c + 1)).erase m).image f
  have hm_mem : m ∈ Finset.range (c + 1) := Finset.mem_range.mpr (by omega)
  have h0_notMem : (0 : ZMod p) ∉ A := fun h0 => (Finset.mem_image.mp h0).elim fun _ ⟨hj, hfj⟩ =>
    (Finset.mem_erase.mp hj).1 (hf_inj (Finset.mem_erase.mp hj).2 hm_mem (hfj.trans (by simp [f])))
  have hAcard : A.card = c := by
    rw [Finset.card_image_of_injOn (hf_inj.mono (Finset.erase_subset m _)),
      Finset.card_erase_of_mem hm_mem, Finset.card_range, Nat.add_sub_cancel]
  refine ⟨A, h0_notMem, hAcard, card_eq_min_zmod_of_subset_image
    (Finset.Icc (-((m * (m + 1) / 2 : ℕ) : ℤ)) ((s * (s + 1) / 2 : ℕ) : ℤ)) Int.cast
    (hAcard ▸ card_finsetSubsetSums_ge_charP (K := ZMod p) (p := p) h0_notMem)
    (Finset.image_subset_iff.mpr fun T hTA => by
      obtain ⟨U, hUidx, rfl⟩ := Finset.subset_image_iff.mp (Finset.mem_powerset.mp hTA)
      rw [Finset.sum_image (fun _ ha _ hb => hf_inj (Finset.erase_subset m _ (hUidx ha))
          (Finset.erase_subset m _ (hUidx hb))),
        show (∑ j ∈ U, f j) = ((∑ j ∈ U, ((j : ℤ) - (m : ℤ)) : ℤ) : ZMod p) by simp [f]]
      exact Finset.mem_image.mpr ⟨_, centered_subset_sum_mem_Icc c hUidx, rfl⟩) ?_⟩
  rw [Int.card_Icc, show (((s * (s + 1) / 2 : ℕ) : ℤ) + 1 - -((m * (m + 1) / 2 : ℕ) : ℤ)) =
      ((m * (m + 1) / 2 + s * (s + 1) / 2 + 1 : ℕ) : ℤ) by
      simp only [Nat.cast_add, Nat.cast_one]; ring, Int.toNat_natCast]
  have : (c + 1) ^ 2 = 4 * (m * (m + 1) / 2 + s * (s + 1) / 2) + (c + 1) % 2 := by
    rcases (show (s = m ∧ c = 2 * m ∧ (c + 1) % 2 = 1) ∨
        (s = m + 1 ∧ c = 2 * m + 1 ∧ (c + 1) % 2 = 0) by omega) with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
      nlinarith [Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one m),
        Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one s)]
  omega

/-- **All-residue & zero-sum nonempty subset-sum theorem** [Olson1968; DiasDaSilvaHamidoune1994]:
for every prime `p` and `A : Finset (ZMod p)` with `4 * p ≤ A.card ^ 2 + 6` (equivalently
`|A| > √(4 p - 7)`), every residue `g : ZMod p` is the sum of a nonempty subset `T ⊆ A`.
Olson (1968) [Olson1968] proved the `O(√p)` completeness theorem for `|A| ≥ √(4 p - 3) + 1`, and
Dias da Silva–Hamidoune (1994) [DiasDaSilvaHamidoune1994] sharpened the threshold to
`4 * p ≤ A.card ^ 2 + 6` via `card_finsetSubsetSums_ge_charP`. -/
theorem olson_forall_exists_nonempty_subset_sum_eq {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA : 4 * p ≤ A.card ^ 2 + 6) (g : ZMod p) :
    ∃ T : Finset (ZMod p), T ⊆ A ∧ T.Nonempty ∧ ∑ x ∈ T, x = g := by
  have hmod : A.card ^ 2 % 4 ≤ 1 :=
    Nat.pow_mod A.card 2 4 ▸ (by decide : ∀ r : Fin 4, r.val ^ 2 % 4 ≤ 1) ⟨A.card % 4, by omega⟩
  have hA2 : 2 ≤ A.card := by nlinarith [(Fact.out : p.Prime).two_le]
  have hsurj (B : Finset (ZMod p)) (h0B : (0 : ZMod p) ∉ B) (hBc : A.card - 1 ≤ B.card)
      (y : ZMod p) : ∃ S ⊆ B, ∑ x ∈ S, x = y := by
    have := card_finsetSubsetSums_ge_charP (K := ZMod p) (p := p) h0B
    have := Nat.div_le_div_right (c := 4) (Nat.pow_le_pow_left (by omega : A.card ≤ B.card + 1) 2)
    have huniv : finsetSubsetSums B = Finset.univ := Finset.eq_univ_of_card _
      (le_antisymm (Finset.card_le_univ _) (by simp only [ZMod.card]; omega))
    exact (Finset.mem_image.mp (show y ∈ finsetSubsetSums B from huniv ▸ Finset.mem_univ y)).imp
      fun _ ⟨h, hs⟩ => ⟨Finset.mem_powerset.mp h, hs⟩
  rcases eq_or_ne g 0 with rfl | hg0
  · by_cases h0A : (0 : ZMod p) ∈ A
    · exact ⟨{0}, Finset.singleton_subset_iff.mpr h0A, Finset.singleton_nonempty 0, by simp⟩
    · obtain ⟨a₀, ha₀A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨S, hSB, hSsum⟩ := hsurj (A.erase a₀) (fun h => h0A (Finset.mem_of_mem_erase h))
        Finset.card_sub_one_le_card_erase (-a₀)
      exact ⟨insert a₀ S, Finset.insert_subset ha₀A (hSB.trans (Finset.erase_subset a₀ A)),
        Finset.insert_nonempty a₀ S, by
          rw [Finset.sum_insert fun h => Finset.notMem_erase a₀ A (hSB h), hSsum, add_neg_cancel]⟩
  · obtain ⟨T, hTB, hTsum⟩ :=
      hsurj (A.erase 0) (Finset.notMem_erase 0 A) Finset.card_sub_one_le_card_erase g
    exact ⟨T, hTB.trans (Finset.erase_subset 0 A),
      Finset.ne_empty_iff_nonempty.mp fun hemp => hg0 (by simpa [hemp] using hTsum.symm), hTsum⟩

/-- Matching zero-sum-free subset `{1, …, m} ⊆ ZMod p` whenever `m * (m + 1) < 2 * p`. -/
theorem exists_zero_sum_free_subset_zmod {p m : ℕ} [Fact p.Prime] (hm : m * (m + 1) < 2 * p) :
    ∃ A : Finset (ZMod p), A.card = m ∧ ∀ T : Finset (ZMod p), T ⊆ A → T.Nonempty →
      ∑ x ∈ T, x ≠ 0 := by
  have hmp : m < p := by nlinarith [(Fact.out : p.Prime).two_le]
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.Icc 1 m) := fun _ ha _ hb =>
    natCast_inj_zmod_of_lt ((Finset.mem_Icc.mp ha).2.trans_lt hmp)
      ((Finset.mem_Icc.mp hb).2.trans_lt hmp)
  refine ⟨(Finset.Icc 1 m).image (Nat.cast : ℕ → ZMod p),
    by simp only [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega, fun T hTA hTne => ?_⟩
  obtain ⟨S, hSIcc, rfl⟩ := Finset.subset_image_iff.mp hTA
  obtain ⟨j₀, hj₀⟩ := Finset.image_nonempty.mp hTne
  rw [Finset.sum_image (fun _ ha _ hb => hinj (hSIcc ha) (hSIcc hb)), ← Nat.cast_sum]
  exact natCast_ne_zero_of_pos_of_lt_charP
    ((Finset.mem_Icc.mp (hSIcc hj₀)).1.trans
      (Finset.single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hj₀))
    (((Finset.sum_le_sum_of_subset_of_nonneg hSIcc fun _ _ _ => Nat.zero_le _).trans_eq
      (by simpa using sum_Icc_sub_eq_tri 0 m)).trans_lt (by omega))

/-! ### 5. Unit-exact AP extremals & complete three-tier `ZMod n` (`n ≥ 2`) modular dichotomies -/

/-- Nondegenerate APs achieve unit-exact equality `|k^∧ A| = min(p, k c - k² + 1)` for all
`k ≤ c ≤ p`. -/
theorem card_restrictedKSumset_ap_zmod {p k c : ℕ} [Fact p.Prime] (hkc : k ≤ c)
    (hcp : c ≤ p) (a d : ZMod p) (hd : d ≠ 0) :
    let A : Finset (ZMod p) := (Finset.range c).image fun j => a + j • d
    A.card = c ∧ (restrictedKSumset k A).card = min p (k * c - k ^ 2 + 1) := by
  intro A
  have hinj := injOn_ap_zmod hcp a d hd
  have hAcard : A.card = c := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  refine ⟨hAcard, card_eq_min_zmod_of_subset_image
    (Finset.Icc (k.choose 2) (k * (c - k) + k.choose 2)) (fun s : ℕ => k • a + s • d)
    (hAcard ▸ card_restrictedKSumset_ge_charP (K := ZMod p) (p := p) (hAcard ▸ hkc))
    (Finset.image_subset_iff.mpr fun T hT => by
      obtain ⟨hTA, hTcard⟩ := Finset.mem_powersetCard.mp hT
      obtain ⟨S, hSr, rfl⟩ := Finset.subset_image_iff.mp hTA
      have hScard : S.card = k := by rwa [Finset.card_image_of_injOn (hinj.mono hSr)] at hTcard
      rw [Finset.sum_image (fun _ hu _ hv => hinj (hSr hu) (hSr hv)), Finset.sum_add_distrib,
        Finset.sum_const, hScard, ← Finset.sum_smul]
      refine Finset.mem_image.mpr
        ⟨∑ j ∈ S, j, Finset.mem_Icc.mpr ⟨choose_two_le_sum_finset_nat hScard, ?_⟩, rfl⟩
      have hle {j} (hj : j ∈ S) : j ≤ c - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp (hSr hj))
      have hS'_inj : Set.InjOn (c - 1 - ·) S := fun _ h₁ _ h₂ =>
        (tsub_right_inj (hle h₁) (hle h₂)).mp
      have hlo' : k.choose 2 ≤ ∑ j ∈ S.image (c - 1 - ·), j :=
        choose_two_le_sum_finset_nat (by rw [Finset.card_image_of_injOn hS'_inj, hScard])
      have hsum_add : (∑ j ∈ S, j) + (∑ j ∈ S.image (c - 1 - ·), j) = k * (c - 1) := by
        rw [Finset.sum_image (fun _ hu _ hv => hS'_inj hu hv), ← Finset.sum_add_distrib,
          Finset.sum_congr rfl fun _ hj => Nat.add_sub_of_le (hle hj),
          Finset.sum_const, hScard, smul_eq_mul]
      have h2 := Nat.two_mul_choose_two k
      have : k * (c - k) + k * (k - 1) = k * (c - 1) := (Nat.eq_zero_or_pos k).elim
        (fun h => by simp [h]) fun _ => by rw [← Nat.mul_add, show c - k + (k - 1) = c - 1 by omega]
      omega)
    (by simp only [Nat.card_Icc, Nat.mul_sub_left_distrib, ← sq]; omega)⟩

/-- Nondegenerate nested APs achieve unit-exact equality `|A₁ ˆ+ A₂| = min(p, c₁ + c₂ - 2)` for all
`1 ≤ c₁ < c₂ ≤ p`. -/
theorem card_restrictedSumset_ap_zmod_of_lt {p c₁ c₂ : ℕ} [Fact p.Prime] (hc₁ : 1 ≤ c₁)
    (hlt : c₁ < c₂) (hc₂ : c₂ ≤ p) (a d : ZMod p) (hd : d ≠ 0) :
    let A₁ : Finset (ZMod p) := (Finset.range c₁).image fun j => a + j • d
    let A₂ : Finset (ZMod p) := (Finset.range c₂).image fun j => a + j • d
    A₁.card = c₁ ∧ A₂.card = c₂ ∧ (restrictedSumset A₁ A₂).card = min p (c₁ + c₂ - 2) := by
  intro A₁ A₂
  have hinj₂ := injOn_ap_zmod hc₂ a d hd
  have h1 : A₁.card = c₁ := by
    rw [Finset.card_image_of_injOn (hinj₂.mono (Finset.range_mono hlt.le)), Finset.card_range]
  have h2 : A₂.card = c₂ := by rw [Finset.card_image_of_injOn hinj₂, Finset.card_range]
  refine ⟨h1, h2, card_eq_min_zmod_of_subset_image
    (Finset.Icc 1 (c₁ + c₂ - 2)) (fun s : ℕ => (2 : ℕ) • a + s • d)
    (h1 ▸ h2 ▸ card_restrictedSumset_ge_of_card_ne_charP (K := ZMod p) (p := p)
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) (by omega))
    (Finset.image_subset_iff.mpr fun ⟨_, _⟩ hp => by
      obtain ⟨⟨hx₁, hx₂⟩, hne⟩ := (Finset.mem_filter.mp hp).imp_left Finset.mem_product.mp
      obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hx₂
      simp only [Finset.mem_range] at hj₁ hj₂
      have : j₁ ≠ j₂ := fun h => hne (h ▸ rfl)
      exact Finset.mem_image.mpr ⟨j₁ + j₂, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]; ring⟩)
    (by simp only [Nat.card_Icc]; omega)⟩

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
        rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | h <;> simp_all [Nat.prime_two]
      let A : Finset (ZMod n) := {0, (a : ZMod n)}
      let B : Finset (ZMod n) := {0, 1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n)}
      have hAcard : A.card = 2 := Finset.card_pair fun h =>
        Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff a n).mp h.symm)
      have hBcard : B.card = 4 := card_four_pair_zmod ha2 ha
      have hsub : restrictedSumset A B ⊆ {1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n)} :=
        Finset.image_subset_iff.mpr fun ⟨_, _⟩ hp => by
          obtain ⟨⟨hx, hz⟩, hne⟩ := (Finset.mem_filter.mp hp).imp_left Finset.mem_product.mp
          have h2a := (add_half_zmod_eq ha).1
          simp only [A, B, Finset.mem_insert, Finset.mem_singleton, Nat.cast_add,
            Nat.cast_one] at hx hz ⊢
          rcases hx with rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;> grind
      have hcard_le : (restrictedSumset A B).card ≤ 3 := by finset_card
      have hbound := hall A B (by finset_card) (by finset_card) (by omega)
      omega
    · rcases eq_or_ne n 9 with rfl | h9
      · exact absurd (hall ({0, 3} : Finset (ZMod 9)) {0, 1, 3, 4, 7}
          (by decide) (by decide) (by decide)) (by decide)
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
    obtain ⟨hnp, hne4⟩ := not_or.mp hnot
    rcases eq_or_ne n 9 with rfl | h9
    · exact absurd (hall 3 ({0, 1, 3, 4, 6, 7} : Finset (ZMod 9))
        (by decide) (by decide)) (by decide)
    · obtain ⟨A, hA2, hlt⟩ := not_sym_eh_of_composite_ne_four_nine hn hnp hne4 h9
      have := (show 2 * A.card - 3 = 2 * A.card - 2 ^ 2 + 1 by omega) ▸
        restrictedSumset_self_eq_restrictedKSumset_two A ▸ hall 2 A (by omega) hA2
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
    obtain ⟨A, hA2, hlt⟩ := not_sym_eh_of_composite_ne_four_nine hn (by tauto) (by tauto) (by tauto)
    exact not_le_of_gt hlt (hall A hA2)
  · rintro (hp | rfl | rfl) A hA
    · have : Fact n.Prime := ⟨hp⟩
      exact card_restrictedSumset_self_ge_charP hA
    · exact (show 2 * A.card - 3 = 2 * A.card - 2 ^ 2 + 1 by omega) ▸
        restrictedSumset_self_eq_restrictedKSumset_two A ▸ dsh_zmod_four 2 A (by omega) hA
    · exact erdosHeilbronn_self_zmod_nine A hA

end Cslib.Combinatorics.Additive
