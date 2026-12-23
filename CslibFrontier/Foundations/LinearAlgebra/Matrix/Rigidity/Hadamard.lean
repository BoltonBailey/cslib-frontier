/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Rigidity of Hadamard and Sylvester–Hadamard matrices

An `n × n` Hadamard matrix `H` (`Matrix.IsHadamard`: entries of unit modulus satisfying
`H * Hᴴ = n • 1`, covering classical `±1` Hadamard matrices over rings with trivial `star` and
generalized complex Hadamard matrices such as discrete Fourier transform matrices over `ℂ`) has
rigidity at least `n ^ 2 / (4 r)` for every target rank `1 ≤ r` with `2 r ≤ n`
(`Matrix.IsHadamard.card_sq_le_four_mul_rigidity`, [Lokam2009], §3.2.1, Theorem 3.8, following
[deWolf2006], §3, Theorem 2).

The proof has two steps:

1. **Submatrix rank lower bound** (`Matrix.IsHadamard.card_mul_le_rank_submatrix`,
   [deWolf2006], §3, Theorem 1; [Lokam2009], §3.2, Lemma 3.6): every `a × b` submatrix `M` of `H`
   on distinct rows and distinct columns satisfies `a * b ≤ n * rank M`. For `G = M * Mᴴ`, unit
   entries give `tr G = a * b`, while embedding `M` into the `a × n` row submatrix of `H` bounds
   every eigenvalue of `G` by `n`, so the sum `a * b` of the nonzero eigenvalues of `G` is at most
   `rank M * n`. Because matrix rank over a field is invariant under scalar extensions
   (`Matrix.rank_map_of_field`), the same submatrix rank and rigidity bounds carry over from `ℝ`
   through `ℚ` to `±1` Hadamard matrices over any field of characteristic zero
   (`Matrix.IsHadamard.card_mul_le_rank_submatrix_of_trivialStar`,
   `Matrix.IsHadamard.card_sq_le_four_mul_rigidity_of_trivialStar`).
2. **Row averaging** (`card_sq_le_four_mul_rigidity_of_submatrix`): if `rank B ≤ r` and `2 r ≤ n`,
   the `2 r` rows of `H` with fewest changes contain at most `2 r · diffCount H B / n` changed
   columns in total. On those `2 r` rows and the `b` columns with no changes among them, `H` and
   `B` agree, so `2 r * b ≤ n * r`. For `1 ≤ r` this gives `2 b ≤ n`, hence at least `n / 2`
   changed columns in those `2 r` rows and `n ^ 2 ≤ 4 * r * diffCount H B`.

[Lokam2009], Theorem 3.8 omits the hypothesis `r ≤ n / 2` in its printed statement while selecting
`2 r` rows in the first line of its proof; [deWolf2006], §1.2 and §3, Theorem 2 states `r ≤ n / 2`
explicitly, and the bound fails for `2 r > n` (for example, changing a single entry of the `4 × 4`
Sylvester–Hadamard matrix drops its rank to `3`, so `R(3) = 1 < 4 ^ 2 / (4 · 3)`).

This module also defines the explicit `2 ^ k × 2 ^ k` Sylvester–Hadamard matrix
`Matrix.sylvesterHadamard R k` ([Lokam2009], §2.2, eq. (2.3); [Midrijanis2005], §1.3), proves its
Kronecker decomposition `Matrix.sylvesterHadamard_add_submatrix`, `IsHadamard` instance over any
commutative `*`-ring, and full rank `Matrix.rank_sylvesterHadamard_of_two_ne_zero` in
characteristic other than two, establishes Midrijānis's combinatorial block-tiling bound for
power-of-two target ranks `r = 2 ^ t` (`t < k`) over every field of characteristic other than two
(`Matrix.two_pow_le_four_mul_rigidity_sylvesterHadamard_two_pow`, [Lokam2009], §2.2, Theorem 2.11;
[Midrijanis2005], §2, Theorem 1), extends the tiling argument to arbitrary positive target ranks
up to half the order with constant `9/2` in place of `4`, and deduces the bound
`2 ^ (2 * k) ≤ 4 * r * (sylvesterHadamard K k).rigidity r` for all `1 ≤ r` with `2 * r ≤ 2 ^ k`
over every field of characteristic zero (`Matrix.two_pow_le_four_mul_rigidity_sylvesterHadamard`).

## Main definitions

* `Matrix.sylvesterHadamard R k`: the `2 ^ k × 2 ^ k` Sylvester–Hadamard matrix with `(i, j)`-entry
  `∏ t ∈ Finset.range k, if i.val.testBit t && j.val.testBit t then -1 else 1` (with interface
  lemmas `Matrix.sylvesterHadamard_apply`, `Matrix.sylvesterHadamard_apply_eq_one_or_neg_one`,
  `Matrix.sylvesterHadamard_zero`, `Matrix.sylvesterHadamard_one`,
  `Matrix.transpose_sylvesterHadamard`, and `Matrix.map_sylvesterHadamard`).

## Main results

* `Matrix.IsHadamard.rigidity_zero`: at target rank `0`, an `n × n` Hadamard matrix has rigidity
  `n ^ 2`.
* `Matrix.IsHadamard.rank_eq_card`: an `n × n` Hadamard matrix over a field with `(n : K) ≠ 0` has
  full rank `n`.
* `Matrix.IsHadamard.card_mul_le_rank_submatrix`,
  `Matrix.IsHadamard.card_mul_le_rank_submatrix_of_trivialStar`: every `a × b` submatrix of an
  `n × n` Hadamard matrix has `a * b ≤ n * rank`.
* `Matrix.IsHadamard.card_sq_le_four_mul_rigidity`,
  `Matrix.IsHadamard.card_sq_le_four_mul_rigidity_of_trivialStar`: every `n × n` Hadamard matrix
  satisfies `n ^ 2 ≤ 4 * r * H.rigidity r` for `1 ≤ r` and `2 * r ≤ n`.
* `Matrix.sylvesterHadamard_add_submatrix`: Kronecker decomposition of
  `sylvesterHadamard R (k₁ + k₂)`.
* `Matrix.isHadamard_sylvesterHadamard`: `sylvesterHadamard R k` is a Hadamard matrix over every
  commutative `*`-ring.
* `Matrix.rigidity_sylvesterHadamard_zero`: `(sylvesterHadamard K k).rigidity 0 = 2 ^ (2 * k)` over
  every field.
* `Matrix.rank_sylvesterHadamard_of_two_ne_zero`: `(sylvesterHadamard K k).rank = 2 ^ k` over any
  field with `(2 : K) ≠ 0`.
* `Matrix.two_pow_le_four_mul_rigidity_sylvesterHadamard_two_pow`: Midrijānis's bound
  `2 ^ (2 * k) ≤ 4 * 2 ^ t * (sylvesterHadamard K k).rigidity (2 ^ t)` for `t < k` over any field
  with `(2 : K) ≠ 0` ([Lokam2009], §2.2, Theorem 2.11; [Midrijanis2005], Theorem 1).
* `Cslib.ForMathlib.Matrix.two_mul_two_pow_le_nine_mul_rigidity_sylvesterHadamard`:
  arbitrary target ranks up to half the order over fields of characteristic other than two.
* `Matrix.two_pow_le_four_mul_rigidity_sylvesterHadamard`:
  `2 ^ (2 * k) ≤ 4 * r * (sylvesterHadamard K k).rigidity r` for `1 ≤ r` and `2 * r ≤ 2 ^ k` over
  any field of characteristic zero.

## References

* [R. de Wolf, *Lower Bounds on Matrix Rigidity via a Quantum Argument*][deWolf2006], §3,
  Theorems 1 and 2
* [S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*][Lokam2009], §2.2, Theorem 2.11 and
  §3.2.1, Theorem 3.8
* [G. Midrijānis, *Three lines proof of the lower bound for the matrix rigidity*][Midrijanis2005],
  §2, Theorem 1
-/

public section

namespace Matrix

open Finset
open scoped Kronecker

/-! ### Averaging and submatrix-rank criterion for rigidity -/

/-- Row-averaging reduction from a submatrix rank lower bound `#I * #J ≤ |n| * rank A_{I, J}` to
the rigidity lower bound `|n| ^ 2 ≤ 4 * r * A.rigidity r` ([deWolf2006], §3, Theorem 2;
[Lokam2009], §3.2.1, Theorem 3.8). -/
private theorem card_sq_le_four_mul_rigidity_of_submatrix {n K : Type*} [Fintype n] [Field K]
    {A : Matrix n n K}
    (hsub : ∀ I J : Finset n,
      #I * #J ≤ Fintype.card n * (A.submatrix (Subtype.val : I → n) (Subtype.val : J → n)).rank)
    {r : ℕ} (hr0 : 1 ≤ r) (hr : 2 * r ≤ Fintype.card n) :
    Fintype.card n ^ 2 ≤ 4 * r * A.rigidity r := by
  classical
  obtain ⟨B, hB, hAB⟩ := exists_rigidity_eq A r
  have : NeZero (Fintype.card n) := ⟨by omega⟩
  let f (k : Fin (Fintype.card n)) : Fin (2 * r) ↪ n :=
    (Fin.castLEEmb hr).trans ((Equiv.addLeft k).trans (Fintype.equivFin n).symm).toEmbedding
  let d (i : n) := #(univ.filter fun c => A i c ≠ B i c)
  have htot (j : Fin (2 * r)) : ∑ k, d (f k j) = diffCount A B :=
    (Fintype.sum_equiv ((Equiv.addRight _).trans (Fintype.equivFin n).symm) _ d fun _ => rfl).trans
      (diffCount_eq_sum A B).symm
  obtain ⟨k, -, hk⟩ := exists_le_of_sum_le (s := univ) ⟨⟨0, by omega⟩, mem_univ _⟩
    (f := fun k => Fintype.card n * ∑ j, d (f k j)) (g := fun _ => 2 * r * diffCount A B) <|
      le_of_eq <| (mul_sum ..).symm.trans <| (congrArg _ sum_comm).trans (by simp [htot])
  let I : Finset n := univ.map (f k)
  let bad : Finset n := I.biUnion fun i => univ.filter fun j => A i j ≠ B i j
  have hIJ : 2 * r * #badᶜ ≤ Fintype.card n * r :=
    (show 2 * r * #badᶜ ≤ _ by simpa [I] using hsub I badᶜ).trans <|
    (Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ => by_contra fun h =>
      mem_compl.1 hj (mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨mem_univ _, h⟩⟩) :
      A.submatrix (Subtype.val : I → n) (Subtype.val : (badᶜ : Finset n) → n) =
        B.submatrix Subtype.val Subtype.val) ▸
      Nat.mul_le_mul_left _ ((rank_submatrix_le_of_finite_width B _ _).trans hB)
  have hbc := Nat.le_of_mul_le_mul_left (by linarith : r * (2 * #badᶜ) ≤ r * Fintype.card n) hr0
  have hbad : Fintype.card n * #bad ≤ 2 * r * A.rigidity r :=
    (Nat.mul_le_mul_left (Fintype.card n) card_biUnion_le).trans (by simpa [I, d, hAB] using hk)
  nlinarith [card_compl_add_card bad]

/-! ### General Hadamard matrices -/

/-- At target rank zero, every `n × n` Hadamard matrix over a field has rigidity `n ^ 2`, since all
of its entries are unitary and therefore nonzero. -/
theorem IsHadamard.rigidity_zero {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [StarRing K]
    {H : Matrix n n K} (hH : H.IsHadamard) :
    H.rigidity 0 = Fintype.card n ^ 2 := by
  classical
  have hne (p : n × n) : H p.1 p.2 ≠ 0 := fun h0 => by
    simpa [h0] using (Unitary.mem_iff.mp (hH.apply_mem p.1 p.2)).2
  simp [Matrix.rigidity_zero, diffCount_eq_card_filter, hne, sq]

/-- Every `n × n` Hadamard matrix over a field in which `|n|` is nonzero has full rank `|n|`. -/
theorem IsHadamard.rank_eq_card {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [StarRing K]
    {H : Matrix n n K} (hH : H.IsHadamard) (hcard : (Fintype.card n : K) ≠ 0) :
    H.rank = Fintype.card n :=
  rank_of_isUnit H ((isUnit_iff_isUnit_det H).mpr (isUnit_iff_ne_zero.mpr (hH.det_ne_zero hcard)))

/-- **Submatrix rank bound for generalized Hadamard matrices** ([deWolf2006], §3, Theorem 1;
[Lokam2009], §3.2, Lemma 3.6). Every `|α| × |β|` submatrix of an `|n| × |n|` Hadamard matrix `H`
over `ℝ` or `ℂ` (`[RCLike K]`), on distinct rows and distinct columns, satisfies
`|α| * |β| ≤ |n| * rank (H.submatrix f g)`. -/
theorem IsHadamard.card_mul_le_rank_submatrix {n α β K : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [Fintype β] [RCLike K] {H : Matrix n n K} (hH : H.IsHadamard)
    {f : α → n} {g : β → n} (hf : Function.Injective f) (hg : Function.Injective g) :
    Fintype.card α * Fintype.card β ≤ Fintype.card n * (H.submatrix f g).rank := by
  classical
  open scoped ComplexOrder in
  let M : Matrix α β K := H.submatrix f g
  let N : Matrix α ((univ.image g)ᶜ : Finset n) K := H.submatrix f Subtype.val
  have hG := isHermitian_mul_conjTranspose_self M
  have hGN : (Fintype.card n : K) • 1 - M * Mᴴ = N * Nᴴ := Matrix.ext fun a₁ a₂ => by
    have h := congr_fun₂ hH.mul_conjTranspose (f a₁) (f a₂)
    rw [Matrix.mul_apply, ← sum_add_sum_compl (univ.image g), sum_image fun _ _ _ _ heq => hg heq,
      ← sum_coe_sort (univ.image g)ᶜ] at h
    simp only [Matrix.smul_apply, Matrix.one_apply, hf.eq_iff] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ← h, M, N,
      Matrix.mul_apply, conjTranspose_apply, submatrix_apply, add_sub_cancel_left]
  have heig_le (a : α) : hG.eigenvalues a ≤ Fintype.card n := by
    have h0 :=
      (posSemidef_self_mul_conjTranspose N).dotProduct_mulVec_nonneg ⇑(hG.eigenvectorBasis a)
    rw [← hGN, sub_mulVec, smul_mulVec, one_mulVec, hG.mulVec_eigenvectorBasis, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, dotProduct_comm (star _),
      ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hG.eigenvectorBasis.orthonormal.1] at h0
    simpa [RCLike.real_smul_eq_coe_mul] using (RCLike.nonneg_iff.mp h0).1
  have htr := congrArg RCLike.re hG.trace_eq_sum_eigenvalues
  simp only [M, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, submatrix_apply,
    Unitary.mem_iff_self_mul_star.mp (hH.apply_mem _ _), sum_const, card_univ, nsmul_eq_mul,
    mul_one, map_sum, ← Nat.cast_mul, RCLike.natCast_re, RCLike.ofReal_re] at htr
  exact_mod_cast (by
    rw [← Nat.cast_mul, htr, ← sum_filter_ne_zero, ← rank_self_mul_conjTranspose M,
      hG.rank_eq_card_non_zero_eigs, Fintype.card_subtype, mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun a _ => heig_le a :
      (Fintype.card α * Fintype.card β : ℝ) ≤ Fintype.card n * M.rank)

/-- **Submatrix rank bound for `±1` Hadamard matrices in characteristic zero.** Over any field `K`
of characteristic zero with trivial `star` (such as `ℚ` or `ℝ`), every `|α| × |β|` submatrix of an
`|n| × |n|` Hadamard matrix `H`, on distinct rows and distinct columns, satisfies
`|α| * |β| ≤ |n| * rank (H.submatrix f g)`. -/
theorem IsHadamard.card_mul_le_rank_submatrix_of_trivialStar {n α β K : Type*} [Fintype n]
    [DecidableEq n] [Fintype α] [Fintype β] [Field K] [CharZero K] [StarRing K] [TrivialStar K]
    {H : Matrix n n K} (hH : H.IsHadamard) {f : α → n} {g : β → n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Fintype.card α * Fintype.card β ≤ Fintype.card n * (H.submatrix f g).rank := by
  classical
  let H₀ : Matrix n n ℚ := of fun i j => if H i j = 1 then 1 else -1
  have hK : (Rat.castHom K).mapMatrix H₀ = H := Matrix.ext fun i j => by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j) with h | h <;>
      simp [H₀, h, show (-1 : K) ≠ 1 by norm_num]
  have hmul (X Y : Matrix n n ℚ)
      (hXY : (Rat.castHom K).mapMatrix X * (Rat.castHom K).mapMatrix Y = (Fintype.card n : K) • 1) :
      (Rat.castHom ℝ).mapMatrix X * (Rat.castHom ℝ).mapMatrix Y = (Fintype.card n : ℝ) • 1 := by
    rw [← map_mul] at hXY ⊢
    simpa only [Nat.cast_smul_eq_nsmul, map_nsmul, map_one] using congrArg (Rat.castHom ℝ).mapMatrix
      (Matrix.ext fun i j => (Rat.castHom K).injective <| congr_fun₂ (hXY.trans
        (show (Fintype.card n : K) • 1 = (Rat.castHom K).mapMatrix ((Fintype.card n : ℚ) • 1) by
          simp [Nat.cast_smul_eq_nsmul])) i j : X * Y = (Fintype.card n : ℚ) • 1)
  have hKH : (Rat.castHom K).mapMatrix H₀ᴴ = Hᴴ := Matrix.ext fun i j => by
    simpa [conjTranspose_apply] using congr_fun₂ hK j i
  have hRH : ((Rat.castHom ℝ).mapMatrix H₀)ᴴ = (Rat.castHom ℝ).mapMatrix H₀ᴴ :=
    Matrix.ext fun _ _ => by simp [conjTranspose_apply]
  simpa only [← hK, RingHom.mapMatrix_apply, submatrix_map, rank_map_of_field] using
    (⟨fun i j => by by_cases h : H i j = 1 <;> simp [H₀, h, Unitary.mem_iff],
      hRH.symm ▸ hmul H₀ H₀ᴴ (by rw [hK, hKH, hH.mul_conjTranspose]),
      hRH.symm ▸ hmul H₀ᴴ H₀ (by rw [hK, hKH, hH.conjTranspose_mul])⟩ :
      ((Rat.castHom ℝ).mapMatrix H₀).IsHadamard).card_mul_le_rank_submatrix hf hg

/-- **Rigidity lower bound for generalized Hadamard matrices** ([Lokam2009], §3.2.1, Theorem 3.8;
[deWolf2006], §3, Theorem 2). Every `|n| × |n|` Hadamard matrix `H` over `ℝ` or `ℂ` (`[RCLike K]`)
satisfies `|n| ^ 2 ≤ 4 * r * H.rigidity r` whenever `1 ≤ r` and `2 * r ≤ |n|`. -/
theorem IsHadamard.card_sq_le_four_mul_rigidity {n K : Type*} [Fintype n] [DecidableEq n]
    [RCLike K] {H : Matrix n n K} (hH : H.IsHadamard) {r : ℕ}
    (hr0 : 1 ≤ r) (hr : 2 * r ≤ Fintype.card n) :
    Fintype.card n ^ 2 ≤ 4 * r * H.rigidity r :=
  card_sq_le_four_mul_rigidity_of_submatrix (fun I J => by
    simpa only [Fintype.card_coe] using hH.card_mul_le_rank_submatrix
      (Subtype.val_injective (p := (· ∈ I))) (Subtype.val_injective (p := (· ∈ J)))) hr0 hr

/-- **Rigidity lower bound for `±1` Hadamard matrices in characteristic zero** ([Lokam2009], §3.2.1,
Theorem 3.8; [deWolf2006], §3, Theorem 2). Over any field `K` of characteristic zero with trivial
`star` (such as `ℚ` or `ℝ`), every `|n| × |n|` Hadamard matrix `H` satisfies
`|n| ^ 2 ≤ 4 * r * H.rigidity r` whenever `1 ≤ r` and `2 * r ≤ |n|`. -/
theorem IsHadamard.card_sq_le_four_mul_rigidity_of_trivialStar {n K : Type*} [Fintype n]
    [DecidableEq n] [Field K] [CharZero K] [StarRing K] [TrivialStar K]
    {H : Matrix n n K} (hH : H.IsHadamard) {r : ℕ}
    (hr0 : 1 ≤ r) (hr : 2 * r ≤ Fintype.card n) :
    Fintype.card n ^ 2 ≤ 4 * r * H.rigidity r :=
  card_sq_le_four_mul_rigidity_of_submatrix (fun I J => by
    simpa only [Fintype.card_coe] using hH.card_mul_le_rank_submatrix_of_trivialStar
      (Subtype.val_injective (p := (· ∈ I))) (Subtype.val_injective (p := (· ∈ J)))) hr0 hr

/-! ### Explicit `2 ^ k × 2 ^ k` Sylvester–Hadamard matrices -/

/-- The `2 ^ k × 2 ^ k` **Sylvester–Hadamard matrix** over `R` ([Lokam2009], §2.2, eq. (2.3);
[Midrijanis2005], §1.3), with `(i, j)`-entry `(-1)` raised to the bitwise inner product of `i` and
`j`: `∏ t ∈ Finset.range k, if i.val.testBit t && j.val.testBit t then -1 else 1`. -/
def sylvesterHadamard (R : Type*) [CommRing R] (k : ℕ) :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R :=
  of fun i j => ∏ t ∈ range k, if i.val.testBit t && j.val.testBit t then -1 else 1

@[simp]
theorem sylvesterHadamard_apply (R : Type*) [CommRing R] (k : ℕ) (i j : Fin (2 ^ k)) :
    sylvesterHadamard R k i j =
      ∏ t ∈ range k, if i.val.testBit t && j.val.testBit t then -1 else 1 := by
  rfl

/-- Every entry of `sylvesterHadamard R k` is `1` or `-1`. -/
theorem sylvesterHadamard_apply_eq_one_or_neg_one (R : Type*) [CommRing R] (k : ℕ)
    (i j : Fin (2 ^ k)) :
    sylvesterHadamard R k i j = 1 ∨ sylvesterHadamard R k i j = -1 :=
  sylvesterHadamard_apply R k i j ▸ prod_induction _ (fun x : R => x = 1 ∨ x = -1)
    (by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp) (Or.inl rfl) fun _ _ => by split_ifs <;> simp

@[simp]
theorem sylvesterHadamard_zero (R : Type*) [CommRing R] :
    sylvesterHadamard R 0 = 1 := by
  ext i j
  simp [Matrix.one_apply, show i = j from Fin.ext (by omega)]

/-- For `k = 1`, `sylvesterHadamard R 1` is `!![1, 1; 1, -1]`. -/
theorem sylvesterHadamard_one (R : Type*) [CommRing R] :
    sylvesterHadamard R 1 = !![1, 1; 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sylvesterHadamard]

@[simp]
theorem transpose_sylvesterHadamard (R : Type*) [CommRing R] (k : ℕ) :
    (sylvesterHadamard R k)ᵀ = sylvesterHadamard R k := by
  ext i j
  simp [Bool.and_comm]

/-- Mapping `sylvesterHadamard R k` along a ring homomorphism changes its coefficient ring. -/
theorem map_sylvesterHadamard {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    (sylvesterHadamard R k).map f = sylvesterHadamard S k := by
  ext i j
  simp [map_prod, apply_ite f]

/-- Reindexing `sylvesterHadamard R (k₁ + k₂)` by `(u, x) ↦ x + 2 ^ k₂ * u` decomposes it as the
Kronecker product `sylvesterHadamard R k₁ ⊗ₖ sylvesterHadamard R k₂`, recovering the recursive
Kronecker specification of Sylvester–Hadamard matrices. -/
theorem sylvesterHadamard_add_submatrix (R : Type*) [CommRing R] (k₁ k₂ : ℕ) :
    (sylvesterHadamard R (k₁ + k₂)).submatrix
      (finProdFinEquiv.trans (finCongr (pow_add 2 k₁ k₂).symm))
      (finProdFinEquiv.trans (finCongr (pow_add 2 k₁ k₂).symm)) =
      sylvesterHadamard R k₁ ⊗ₖ sylvesterHadamard R k₂ := by
  ext ⟨u, x⟩ ⟨v, y⟩
  simp only [submatrix_apply, Equiv.trans_apply, finCongr_apply, sylvesterHadamard_apply,
    kroneckerMap_apply, Fin.val_cast,
    show (finProdFinEquiv (u, x)).val = 2 ^ k₂ * u.val + x.val from Nat.add_comm _ _,
    show (finProdFinEquiv (v, y)).val = 2 ^ k₂ * v.val + y.val from Nat.add_comm _ _]
  rw [add_comm k₁ k₂, prod_range_add, mul_comm]
  congr 1 <;> refine prod_congr rfl fun t ht => ?_ <;>
    simp [Nat.testBit_two_pow_mul_add _ x.isLt, Nat.testBit_two_pow_mul_add _ y.isLt,
      mem_range.mp ht]

/-- `sylvesterHadamard R k` is a Hadamard matrix over every commutative `*`-ring. -/
theorem isHadamard_sylvesterHadamard (R : Type*) [CommRing R] [StarRing R] (k : ℕ) :
    (sylvesterHadamard R k).IsHadamard := by
  induction k with
  | zero => exact ⟨fun i j => by simp [show i = j from Fin.ext (by omega)], by simp, by simp⟩
  | succ k ih =>
      have h1 : (sylvesterHadamard R 1).IsHadamard := by
        refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [Unitary.mem_iff], ?_, ?_⟩ <;>
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, sylvesterHadamard_one, one_add_one_eq_two]
      rw [add_comm k 1]
      exact (isHadamard_submatrix_equiv_iff _ _).1
        (sylvesterHadamard_add_submatrix R 1 k ▸ h1.kronecker ih)

/-- At target rank zero, `sylvesterHadamard K k` has rigidity `2 ^ (2 * k)` over every field `K`
(including characteristic two, since every entry is `±1` and therefore nonzero). -/
@[simp]
theorem rigidity_sylvesterHadamard_zero (K : Type*) [Field K] (k : ℕ) :
    (sylvesterHadamard K k).rigidity 0 = 2 ^ (2 * k) := by
  let _ : StarRing K := starRingOfComm
  rw [(isHadamard_sylvesterHadamard K k).rigidity_zero, Fintype.card_fin, ← pow_mul, mul_comm k 2]

/-- `sylvesterHadamard K k` has full rank `2 ^ k` over any field `K` with `(2 : K) ≠ 0`. -/
theorem rank_sylvesterHadamard_of_two_ne_zero {K : Type*} [Field K] (hchar : (2 : K) ≠ 0)
    (k : ℕ) : (sylvesterHadamard K k).rank = 2 ^ k := by
  let _ : StarRing K := starRingOfComm
  simpa using (isHadamard_sylvesterHadamard K k).rank_eq_card (by simp [pow_ne_zero k hchar])

/-- Sum the rank deficits of the dyadic tiles. A bound on the cost of one tile
scales to the same bound on the full matrix. -/
private theorem sylvesterHadamard_tile_bound {K : Type*} [Field K]
    (hchar : (2 : K) ≠ 0) {k t r a b : ℕ} (ht : t < k)
    (hcost : a * (2 ^ (t + 1)) ^ 2 ≤ b * (2 ^ (t + 1) - r)) :
    a * 2 ^ (2 * k) ≤ b * (sylvesterHadamard K k).rigidity r := by
  classical
  obtain ⟨k₁, rfl⟩ : ∃ k₁, k₁ + (t + 1) = k := ⟨k - (t + 1), Nat.sub_add_cancel ht⟩
  set S := sylvesterHadamard K (k₁ + (t + 1))
  obtain ⟨B, hB, hAB⟩ := exists_rigidity_eq S r
  let e := finProdFinEquiv.trans (finCongr (pow_add 2 k₁ (t + 1)).symm)
  let tile (M : Matrix _ _ K) u v := M.submatrix (fun x => e (u, x)) (fun y => e (v, y))
  have htile (u v : Fin (2 ^ k₁)) : 2 ^ (t + 1) - r ≤ diffCount (tile S u v) (tile B u v) := by
    have hS : tile S u v = sylvesterHadamard K k₁ u v • sylvesterHadamard K (t + 1) :=
      Matrix.ext fun x y => by
        simpa [S, tile, e] using
          congr_fun₂ (sylvesterHadamard_add_submatrix K k₁ (t + 1)) (u, x) (v, y)
    have hSrank : (tile S u v).rank = 2 ^ (t + 1) := by
      rcases sylvesterHadamard_apply_eq_one_or_neg_one K k₁ u v with h1 | h1 <;>
        simp [hS, h1, -sylvesterHadamard_apply, rank_sylvesterHadamard_of_two_ne_zero hchar]
    grind [rank_sub_diffCount_le_rank (tile S u v) (tile B u v),
      (rank_submatrix_le_of_finite_width B (fun x => e (u, x)) (fun y => e (v, y))).trans hB]
  have hpart : diffCount S B = ∑ u, ∑ v, diffCount (tile S u v) (tile B u v) := by
    simp_rw [diffCount_eq_sum, card_filter, tile, submatrix_apply, ← e.sum_comp,
      Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_comm
  calc
    a * 2 ^ (2 * (k₁ + (t + 1))) = 2 ^ k₁ * 2 ^ k₁ * (a * (2 ^ (t + 1)) ^ 2) := by ring
    _ ≤ 2 ^ k₁ * 2 ^ k₁ * (b * (2 ^ (t + 1) - r)) := Nat.mul_le_mul_left _ hcost
    _ = b * (2 ^ k₁ * 2 ^ k₁ * (2 ^ (t + 1) - r)) := by ring
    _ ≤ b * S.rigidity r := Nat.mul_le_mul_left _ <| hAB ▸ hpart.symm ▸ by
      simpa [mul_assoc] using
        sum_le_sum fun u (_ : u ∈ univ) => sum_le_sum fun v (_ : v ∈ univ) => htile u v

/-- **Midrijānis's Sylvester–Hadamard rigidity bound** ([Lokam2009], §2.2, Theorem 2.11;
[Midrijanis2005], §2, Theorem 1). Over any field `K` of characteristic other than two
(`(2 : K) ≠ 0`), for every power-of-two target rank `r = 2 ^ t` with `t < k` (`2 * r ≤ 2 ^ k`),
tiling `sylvesterHadamard K k` into `2 ^ (2 * (k - t - 1))` blocks equal to
`± sylvesterHadamard K (t + 1)` of full rank `2 ^ (t + 1)` gives
`2 ^ (2 * k) ≤ 4 * 2 ^ t * (sylvesterHadamard K k).rigidity (2 ^ t)`. -/
theorem two_pow_le_four_mul_rigidity_sylvesterHadamard_two_pow {K : Type*} [Field K]
    (hchar : (2 : K) ≠ 0) {k t : ℕ} (ht : t < k) :
    2 ^ (2 * k) ≤ 4 * 2 ^ t * (sylvesterHadamard K k).rigidity (2 ^ t) := by
  rw [← one_mul (2 ^ (2 * k))]
  apply sylvesterHadamard_tile_bound hchar ht
  rw [pow_succ 2 t, mul_two, Nat.add_sub_cancel]
  exact le_of_eq (by ring)

/-- **Rigidity lower bound for Sylvester–Hadamard matrices in characteristic zero**
([Lokam2009], §2.2, Theorem 2.11 and §3.2.1, Theorem 3.8; [deWolf2006], §3, Theorem 2). Over any
field `K` of characteristic zero (such as `ℚ`, `ℝ`, or `ℂ`), for every `1 ≤ r` with
`2 * r ≤ 2 ^ k`, `2 ^ (2 * k) ≤ 4 * r * (sylvesterHadamard K k).rigidity r`. -/
theorem two_pow_le_four_mul_rigidity_sylvesterHadamard (K : Type*) [Field K] [CharZero K]
    {k r : ℕ} (hr0 : 1 ≤ r) (hr : 2 * r ≤ 2 ^ k) :
    2 ^ (2 * k) ≤ 4 * r * (sylvesterHadamard K k).rigidity r := by
  let _ : StarRing K := starRingOfComm
  let _ : TrivialStar K := ⟨fun _ => rfl⟩
  simpa [← pow_mul, mul_comm k 2] using
    (isHadamard_sylvesterHadamard K k).card_sq_le_four_mul_rigidity_of_trivialStar hr0 (by simpa)

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

/-- **Sylvester–Hadamard rigidity for arbitrary positive target ranks up to half the order**.
Over any field of characteristic other than two, a rank-`r` approximation must change at
least `2 * (2 ^ k) ^ 2 / (9 * r)` entries. This variant of the tiling proof of
[Midrijanis2005, §2, Theorem 1] rounds the tile size down from `3 * r` to a power of two.
For tile size `d` the inequality follows from `(2 * d - 3 * r) * (3 * r - d) ≥ 0`. -/
theorem two_mul_two_pow_le_nine_mul_rigidity_sylvesterHadamard {K : Type*} [Field K]
    (hchar : (2 : K) ≠ 0) {k r : ℕ} (hr0 : 1 ≤ r) (hr : 2 * r ≤ 2 ^ k) :
    2 * 2 ^ (2 * k) ≤ 9 * r * (sylvesterHadamard K k).rigidity r := by
  obtain ⟨t, ht⟩ : ∃ t, Nat.log 2 (3 * r) = t + 1 := by
    exact Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.log_pos (by decide) (by omega)))
  have hi := Nat.pow_log_le_self 2 (show 3 * r ≠ 0 by omega)
  have lo := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3 * r)
  rw [ht] at hi
  rw [ht, pow_succ _ (t + 1)] at lo
  have htk : t < k := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [pow_succ] at hi
    omega
  apply sylvesterHadamard_tile_bound hchar htk
  rw [Nat.mul_sub]
  apply Nat.le_sub_of_add_le
  nlinarith only [hi, lo.le]

end Cslib.ForMathlib.Matrix
