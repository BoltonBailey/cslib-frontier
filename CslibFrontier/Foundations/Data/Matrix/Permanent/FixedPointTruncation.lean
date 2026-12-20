/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Support.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Data.Nat.Choose.Sum

/-!
# Fixed-Point Inclusion–Exclusion and Off-Diagonal Attenuation for Matrix Permanents

This module develops two algebraic identities connecting permutation fixed points and matrix
permanents that arise in algebraic complexity and linear-optical sampling (boson sampling)
distinguishability theory:

1. **Generalized fixed-point inclusion–exclusion**: for any weight `f : Equiv.Perm α → R`
   on the symmetric group of a finite type `α` of cardinality `N`, letting
   `fixedSubsetSum f s = ∑_{#I = s} ∑_{∀ i ∈ I, σ i = i} f σ`, one expresses both the exact
   fixed-point stratum `∑_{#σ.supportFinsetᶜ = n} f σ`
   and the tail sum `∑_{#σ.supportFinsetᶜ < N - K} f σ`
   as explicit alternating binomial combinations of `fixedSubsetSum f s`
   (where `σ.supportFinsetᶜ` is
   the set of fixed points of `σ`). When `f σ = ∏ i, B (σ i) i`, each `fixedSubsetSum` evaluates
   to a sum of principal-submatrix permanents weighted by complementary diagonal entries.
2. **Off-diagonal attenuation of permanents**: scaling every off-diagonal entry of `A` by `ξ`
   while preserving the diagonal decomposes `permanent (attenuateOffDiag ξ A)` by permutation
   support size `∑ σ, ξ ^ #σ.support * ∏ i, A (σ i) i`, interpolating between the diagonal
   product (`ξ = 0`, via `Cslib.ForMathlib.Matrix.attenuateOffDiag_zero`) and the full matrix
   permanent (`ξ = 1`, via `Cslib.ForMathlib.Matrix.attenuateOffDiag_one`).

## Main definitions

* `Cslib.ForMathlib.Matrix.fixedSubsetSum`: sum of `f σ` over `s`-element subsets `I ⊆ α` and
  permutations `σ` fixing `I` pointwise.
* `Cslib.ForMathlib.Matrix.attenuateOffDiag`: matrix obtained by scaling off-diagonal entries of
  `A` by `ξ` while keeping diagonal entries unchanged.

## Main results

* `Cslib.ForMathlib.Matrix.sum_perm_fixed_eq_inclusion_exclusion`: exact fixed-point stratum
  formula `∑_{#σ.supportFinsetᶜ = n} f σ = ∑_{s = n}^N (-1)^{s - n} C(s, n) fixedSubsetSum f s`.
* `Cslib.ForMathlib.Matrix.sum_perm_fixed_lt_eq_fixedSubsetSum`: truncated tail-sum identity
  `∑_{#σ.supportFinsetᶜ < N - K} f σ = f_0
    - ∑_{s = N - K}^N (-1)^{s - (N - K)} C(s - 1, N - K - 1) f_s`.
* `Cslib.ForMathlib.Matrix.fixedSubsetSum_prod_eq_sum_permanent` and
  `Cslib.ForMathlib.Matrix.sum_perm_fixed_lt_prod_eq_permanent_sub`: principal-submatrix permanent
  expansion of `fixedSubsetSum` and of fixed-point-truncated permanents.
* `Cslib.ForMathlib.Matrix.permanent_attenuateOffDiag`: support-graded permanent expansion of
  `attenuateOffDiag ξ A`.
-/

public section

open scoped BigOperators

namespace Cslib.ForMathlib.Matrix

section AlternatingBinomial

private theorem sum_neg_one_pow_mul_choose_self {R : Type*} [CommRing R] (s : ℕ) :
    (∑ n ∈ Finset.range (s + 1), (-1 : R) ^ n * (s.choose n : R)) =
      if s = 0 then 1 else 0 := by
  have hcast := congrArg (Int.cast (R := R)) (Int.alternating_sum_range_choose (n := s))
  split_ifs at hcast ⊢ <;>
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_zero, Int.cast_natCast] using hcast

private theorem sum_Icc_neg_one_pow_choose_mul_choose {R : Type*} [CommRing R] {r n N : ℕ}
    (hrN : r ≤ N) :
    (∑ s ∈ Finset.Icc n N, (-1 : R) ^ (s - n) * (s.choose n : R) * (r.choose s : R)) =
      if r = n then 1 else 0 := by
  by_cases hnr : n ≤ r
  · rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hrN) fun s hs hns ↦ by
      simp only [Finset.mem_Icc] at hs hns
      simp [Nat.choose_eq_zero_of_lt (by omega : r < s)]]
    have hreidx : (∑ s ∈ Finset.Icc n r,
        (-1 : R) ^ (s - n) * (s.choose n : R) * (r.choose s : R)) =
        (r.choose n : R) *
          ∑ j ∈ Finset.range (r - n + 1), (-1 : R) ^ j * ((r - n).choose j : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (· - n) (n + ·)
        (fun s hs ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢; omega)
        (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
        (fun s hs ↦ by simp only [Finset.mem_Icc] at hs; omega)
        (fun _ _ ↦ by omega)
        fun s hs ↦ ?_
      have hch := Nat.choose_mul (n := r) (k := s) (s := n) (Finset.mem_Icc.mp hs).1
      calc (-1 : R) ^ (s - n) * (s.choose n : R) * (r.choose s : R)
          = (-1 : R) ^ (s - n) * ((r.choose s * s.choose n : ℕ) : R) := by push_cast; ring
        _ = (r.choose n : R) * ((-1 : R) ^ (s - n) * ((r - n).choose (s - n) : R)) := by
            rw [hch]; push_cast; ring
    rw [hreidx, sum_neg_one_pow_mul_choose_self]
    by_cases hrn : r = n
    · subst hrn; simp
    · simp [hrn, show r - n ≠ 0 by omega]
  · rw [ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    simp [Nat.choose_eq_zero_of_lt (by have := (Finset.mem_Icc.mp hs).1; omega : r < s)]

private theorem sum_Icc_tail_choose {R : Type*} [CommRing R] {r N : ℕ} (hrN : r ≤ N) (m : ℕ) :
    (∑ s ∈ Finset.Icc (m + 1) N,
      (-1 : R) ^ (s - (m + 1)) * ((s - 1).choose m : R) * (r.choose s : R)) =
      if r ≤ m then 0 else 1 := by
  induction m with
  | zero =>
    have h0 := sum_Icc_neg_one_pow_choose_mul_choose (R := R) (n := 0) hrN
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N),
      Finset.sum_insert (by simp)] at h0
    simp only [Nat.zero_add, Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one,
      mul_one] at h0 ⊢
    have hneg : (∑ s ∈ Finset.Icc 1 N, (-1 : R) ^ s * (r.choose s : R)) =
        -(∑ s ∈ Finset.Icc 1 N, (-1 : R) ^ (s - 1) * (r.choose s : R)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hpow : (-1 : R) ^ s = -(-1 : R) ^ (s - 1) := by
        have h1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
        conv_lhs => rw [show s = (s - 1) + 1 by omega]
        rw [pow_succ]; ring
      rw [hpow]; ring
    rw [hneg] at h0
    split_ifs at h0 ⊢ with hr <;> grind
  | succ m ih =>
    by_cases hmN : m + 1 ≤ N
    · have hsplit :
          (∑ s ∈ Finset.Icc (m + 1) N,
            (-1 : R) ^ (s - (m + 1)) * ((s - 1).choose m : R) * (r.choose s : R)) -
          (∑ s ∈ Finset.Icc (m + 1 + 1) N,
            (-1 : R) ^ (s - (m + 1 + 1)) * ((s - 1).choose (m + 1) : R) * (r.choose s : R)) =
          if r = m + 1 then 1 else 0 := by
        rw [← sum_Icc_neg_one_pow_choose_mul_choose (R := R) (n := m + 1) hrN,
          ← Finset.insert_Icc_add_one_left_eq_Icc hmN, Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), add_sub_assoc, ← Finset.sum_sub_distrib]
        simp only [Nat.sub_self, pow_zero, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one,
          one_mul]
        congr 1
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs2 : m + 2 ≤ s := (Finset.mem_Icc.mp hs).1
        have hpas : ((s - 1).choose m : R) + ((s - 1).choose (m + 1) : R) =
            (s.choose (m + 1) : R) := by
          norm_cast
          rw [← Nat.choose_succ_succ, show (s - 1).succ = s by omega]
        have hpow : (-1 : R) ^ (s - (m + 1)) = -(-1 : R) ^ (s - (m + 1 + 1)) := by
          rw [show s - (m + 1) = (s - (m + 1 + 1)) + 1 by omega, pow_succ]; ring
        rw [← hpas, hpow]; ring
      rw [ih] at hsplit
      split_ifs at hsplit ⊢ <;> first | omega | grind
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, ite_eq_left (by omega)]

end AlternatingBinomial

section FixedPointInclusionExclusion

variable {α R : Type*} [Fintype α] [DecidableEq α]

/-- Sum of a permutation weight `f : Equiv.Perm α → R` over all `s`-element subsets `I ⊆ α` and
all permutations fixing `I` pointwise. -/
def fixedSubsetSum [AddCommMonoid R] (f : Equiv.Perm α → R) (s : ℕ) : R :=
  ∑ I ∈ Finset.univ.powersetCard s,
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ i ∈ I, σ i = i), f σ

/-- At `s = 0`, `fixedSubsetSum f 0` sums `f` over all permutations in `Equiv.Perm α`. -/
@[simp]
theorem fixedSubsetSum_zero [AddCommMonoid R] (f : Equiv.Perm α → R) :
    fixedSubsetSum f 0 = ∑ σ : Equiv.Perm α, f σ := by
  simp [fixedSubsetSum]

/-- Double-counting formula `fixedSubsetSum f s = ∑ σ, C(#σ.supportFinsetᶜ, s) * f σ`. -/
theorem fixedSubsetSum_eq_sum_choose [CommSemiring R] (f : Equiv.Perm α → R) (s : ℕ) :
    fixedSubsetSum f s =
      ∑ σ : Equiv.Perm α, (σ.supportFinsetᶜ.card.choose s : R) * f σ := by
  simp_rw [fixedSubsetSum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.sum_filter]
  have hset : ((Finset.univ.powersetCard s).filter fun I : Finset α ↦ ∀ i ∈ I, σ i = i) =
      σ.supportFinsetᶜ.powersetCard s := by
    ext I
    simp [Finset.mem_powersetCard, Finset.subset_iff, Equiv.Perm.mem_supportFinset_iff, and_comm]
  rw [hset, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- Generalized fixed-point inclusion–exclusion for the exact fixed-point stratum
`#σ.supportFinsetᶜ = n`. -/
theorem sum_perm_fixed_eq_inclusion_exclusion [CommRing R] (f : Equiv.Perm α → R) (n : ℕ) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α ↦ σ.supportFinsetᶜ.card = n), f σ) =
      ∑ s ∈ Finset.Icc n (Fintype.card α),
        (-1 : R) ^ (s - n) * (s.choose n : R) * fixedSubsetSum f s := by
  simp_rw [fixedSubsetSum_eq_sum_choose, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  rw [sum_Icc_neg_one_pow_choose_mul_choose (Finset.card_le_univ _)]
  split_ifs <;> simp

/-- Tail inclusion–exclusion over permutations fixing strictly fewer than `card α - K` elements
(i.e. moving at least `K + 1` elements). -/
theorem sum_perm_fixed_lt_eq_fixedSubsetSum [CommRing R] (f : Equiv.Perm α → R) {K : ℕ}
    (hK : K < Fintype.card α) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α ↦
        σ.supportFinsetᶜ.card < Fintype.card α - K), f σ) =
      fixedSubsetSum f 0 -
        ∑ s ∈ Finset.Icc (Fintype.card α - K) (Fintype.card α),
          (-1 : R) ^ (s - (Fintype.card α - K)) *
            ((s - 1).choose (Fintype.card α - K - 1) : R) * fixedSubsetSum f s := by
  rw [fixedSubsetSum_zero]
  simp_rw [fixedSubsetSum_eq_sum_choose, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  have hm : Fintype.card α - K - 1 + 1 = Fintype.card α - K := by omega
  have htail := sum_Icc_tail_choose (R := R) (Finset.card_le_univ σ.supportFinsetᶜ)
    (Fintype.card α - K - 1)
  rw [hm] at htail
  rw [htail]
  split_ifs <;> first | omega | simp

/-- Principal-submatrix permanent formula for `fixedSubsetSum` of a matrix product weight
`σ ↦ ∏ i, B (σ i) i`:
`fixedSubsetSum (fun σ ↦ ∏ i, B (σ i) i) s =
  ∑_{#I = s} (∏ i ∈ I, B i i) * permanent (B[Iᶜ | Iᶜ])`. -/
theorem fixedSubsetSum_prod_eq_sum_permanent [CommSemiring R] (B : Matrix α α R) (s : ℕ) :
    fixedSubsetSum (fun σ ↦ ∏ i : α, B (σ i) i) s =
      ∑ I ∈ Finset.univ.powersetCard s,
        (∏ i ∈ I, B i i) *
          (B.submatrix (Subtype.val : (Iᶜ : Finset α) → α) Subtype.val).permanent := by
  unfold fixedSubsetSum
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Matrix.permanent, Finset.mul_sum]
  symm
  refine Finset.sum_nbij (Equiv.Perm.ofSubtype (p := (· ∈ Iᶜ)))
    (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦
      Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp [hi])⟩)
    (fun _ _ _ _ h ↦ Equiv.Perm.ofSubtype_injective h)
    (fun σ hσ ↦ ?_)
    fun τ _ ↦ ?_
  · have hfix := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
    have hinv (x : α) : σ x ∈ Iᶜ ↔ x ∈ Iᶜ := by
      simp only [Finset.mem_compl]
      exact ⟨fun h hx ↦ h (by rwa [hfix x hx]), fun h hx ↦ h (σ.injective (hfix (σ x) hx) ▸ hx)⟩
    refine ⟨σ.subtypePerm hinv, Finset.mem_coe.mpr (Finset.mem_univ _), Equiv.ext fun x ↦ ?_⟩
    by_cases hx : x ∈ Iᶜ
    · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx, hfix x (Finset.notMem_compl.mp hx)]
  · rw [← Finset.prod_compl_mul_prod I, mul_comm (∏ i ∈ I, _)]
    congr 1
    · rw [← Finset.prod_coe_sort Iᶜ]
      exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by
        simp [Equiv.Perm.ofSubtype_apply_of_mem τ hi]
    · exact Finset.prod_congr rfl fun i hi ↦ by
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp [hi])]

/-- Closed-form principal-permanent expansion of a fixed-point-truncated matrix permanent
`∑_{#σ.supportFinsetᶜ < card α - K} ∏ i, B (σ i) i`. -/
theorem sum_perm_fixed_lt_prod_eq_permanent_sub [CommRing R] (B : Matrix α α R) {K : ℕ}
    (hK : K < Fintype.card α) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α ↦
        σ.supportFinsetᶜ.card < Fintype.card α - K), ∏ i : α, B (σ i) i) =
      B.permanent -
        ∑ s ∈ Finset.Icc (Fintype.card α - K) (Fintype.card α),
          (-1 : R) ^ (s - (Fintype.card α - K)) *
            ((s - 1).choose (Fintype.card α - K - 1) : R) *
            (∑ I ∈ Finset.univ.powersetCard s,
              (∏ i ∈ I, B i i) *
                (B.submatrix (Subtype.val : (Iᶜ : Finset α) → α) Subtype.val).permanent) := by
  rw [sum_perm_fixed_lt_eq_fixedSubsetSum _ hK, fixedSubsetSum_zero]
  simp_rw [fixedSubsetSum_prod_eq_sum_permanent]
  rfl

end FixedPointInclusionExclusion

section OffDiagAttenuation

variable {α R : Type*} [DecidableEq α]

/-- Off-diagonal attenuation of a square matrix: diagonal entries stay unchanged while off-diagonal
entries are scaled by `ξ`. -/
def attenuateOffDiag [SMul R R] (ξ : R) (A : Matrix α α R) : Matrix α α R :=
  Matrix.of fun i j ↦ if i = j then A i j else ξ • A i j

/-- Diagonal entries of `attenuateOffDiag ξ A` coincide with those of `A`. -/
@[simp]
theorem attenuateOffDiag_apply_self [SMul R R] (ξ : R) (A : Matrix α α R) (i : α) :
    attenuateOffDiag ξ A i i = A i i := by
  simp [attenuateOffDiag]

/-- Off-diagonal entries of `attenuateOffDiag ξ A` are scaled by `ξ`. -/
@[simp]
theorem attenuateOffDiag_apply_of_ne [SMul R R] (ξ : R) (A : Matrix α α R) {i j : α}
    (h : i ≠ j) :
    attenuateOffDiag ξ A i j = ξ • A i j := by
  simp [attenuateOffDiag, h]

/-- Setting the attenuation factor to `0` keeps only the diagonal of `A`. -/
@[simp]
theorem attenuateOffDiag_zero [Zero R] [SMulWithZero R R] (A : Matrix α α R) :
    attenuateOffDiag 0 A = Matrix.diagonal (Matrix.diag A) := by
  ext i j
  by_cases h : i = j <;> simp [attenuateOffDiag, Matrix.diagonal, h]

/-- Setting the attenuation factor to `1` leaves `A` unchanged. -/
@[simp]
theorem attenuateOffDiag_one [Monoid R] (A : Matrix α α R) :
    attenuateOffDiag 1 A = A := by
  ext i j
  by_cases h : i = j <;> simp [attenuateOffDiag, h]

/-- Support-graded permanent identity for an off-diagonal-attenuated matrix:
`(attenuateOffDiag ξ A).permanent = ∑ σ, ξ ^ #σ.support * ∏ i, A (σ i) i`. -/
theorem permanent_attenuateOffDiag [Fintype α] [CommSemiring R] (ξ : R) (A : Matrix α α R) :
    (attenuateOffDiag ξ A).permanent =
      ∑ σ : Equiv.Perm α, ξ ^ σ.supportFinset.card * ∏ i : α, A (σ i) i := by
  classical
  rw [Matrix.permanent]
  refine Fintype.sum_congr _ _ fun σ ↦ ?_
  have hsplit (i : α) :
      attenuateOffDiag ξ A (σ i) i = (if σ i = i then 1 else ξ) * A (σ i) i := by
    by_cases h : σ i = i <;> simp [attenuateOffDiag, h]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 2

end OffDiagAttenuation

end Cslib.ForMathlib.Matrix
