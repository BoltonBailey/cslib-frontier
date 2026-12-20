/-
Copyright (c) 2026 Samuel Schlesinger, Shengye Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Shengye Tao
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Data.MvPolynomial.ConsecutiveLayers
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Matrix rigidity

The *rigidity* `Matrix.rigidity A r` of a matrix `A` over a field is the least number of entries
of `A` that must be changed to bring its rank down to *at most* `r`: the Hamming distance from `A`
to the set of matrices of rank at most `r`. This is [Lokam2009], Definition 2.1,
`R_A(r) = min {|C| : rank (A + C) ≤ r}`, where `|C|` is the number of nonzero entries of `C`. Here
`B = A + C` is the changed matrix, so `|C|` is the number of entries where `A` and `B` differ
(`Matrix.diffCount`). The target is rank at most `r`, as in [Lokam2009], not rank exactly `r`.
Valiant introduced rigidity [Valiant1977] to prove lower bounds on linear circuits: highly rigid
matrices have no linear circuits of linear size and logarithmic depth
(`Cslib.Circuits.Circuit.Computes.rigidity_le`).

Changing one entry changes the rank by at most one, so `A` must lose `rank A - r` rank and every
matrix needs at least `rank A - r` changes (`Matrix.rank_sub_le_rigidity`). For the identity matrix
of size `n` this is exact: `rigidity 1 r = n - r` (`Matrix.rigidity_one`). Conversely, when
`r ≤ rank A`, choosing an invertible `r × r` submatrix and replacing the complementary
`(|m| - r) × (|n| - r)` block by the Schur-complement product of the bordering blocks brings the
rank down to `r`, so `A.rigidity r ≤ (|m| - r) (|n| - r)` (`Matrix.rigidity_le_mul_sub`, and
`(|n| - r) ^ 2` for square matrices in `Matrix.rigidity_le_sq_sub`; [Lokam2009], §2.1, p. 11).

## Main definitions

* `Matrix.diffCount A B`: the number of entries where `A` and `B` differ.
* `Matrix.rigidity A r`: the least `diffCount A B` over matrices `B` of rank at most `r`.

## Main results

* `Matrix.rigidity_le`: a matrix `B` of rank at most `r` bounds the rigidity by `diffCount A B`.
* `Matrix.exists_rigidity_eq`: some matrix of rank at most `r` attains the rigidity.
* `Matrix.rigidity_antitone`: rigidity decreases as the target rank grows.
* `Matrix.rigidity_eq_zero_iff`: rigidity is zero exactly when the rank is already at most `r`.
* `Matrix.rigidity_zero`: at target rank zero, rigidity counts the nonzero entries.
* `Matrix.rigidity_le_mul_sub`, `Matrix.rigidity_le_sq_sub`: every `m × n` matrix has rigidity at
  most `(|m| - r) (|n| - r)` (and `(|n| - r) ^ 2` when square).
* `Matrix.rank_le_diffCount_zero`: the rank is at most the number of nonzero entries.
* `Matrix.rank_sub_diffCount_le_rank`, `Matrix.rank_sub_le_rigidity`: each change lowers the rank
  by at most one, so every matrix needs at least `rank A - r` changes.
* `Matrix.rigidity_one`: the identity matrix of size `n` has rigidity `n - r`.
* `Cslib.card_off_band_row`, `Cslib.card_off_band_pair`: exact finite tail counts for Boolean
  support overlaps off an interpolation band.
* `Cslib.exists_low_rank_eq_walsh_on_band`: low-rank matrix agreeing with Walsh–Hadamard signs
  on `t` consecutive overlap sizes ([AlmanWilliams2017], Lemmas 3.1–3.2).

## References

* [J. Alman and R. Williams, *Probabilistic Rank and Matrix Rigidity*,
  Lemmas 3.1–3.2][AlmanWilliams2017]
* [S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*][Lokam2009], Definition 2.1 and
  §2.1, p. 11
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

namespace Matrix

variable {m n K α : Type*}

/-- The number of entries where two finite matrices `A` and `B` differ (the Hamming distance on
`m × n`). Finiteness of `m` and `n` excludes the `Set.ncard = 0` junk value on infinite sets. -/
-- Finiteness restricts the public domain; `Set.ncard` itself does not require it.
@[nolint unusedArguments]
noncomputable def diffCount [Finite m] [Finite n] (A B : Matrix m n α) : ℕ :=
  {p : m × n | A p.1 p.2 ≠ B p.1 p.2}.ncard

theorem diffCount_comm [Finite m] [Finite n] (A B : Matrix m n α) :
    diffCount A B = diffCount B A := by
  simp only [diffCount, ne_comm]

@[simp] theorem diffCount_self [Finite m] [Finite n] (A : Matrix m n α) :
    diffCount A A = 0 := by
  simp [diffCount]

section FintypeCols

variable [Fintype n]

/-- Two matrices differ in at most all of their entries. -/
theorem diffCount_le_card [Fintype m] (A B : Matrix m n α) :
    diffCount A B ≤ Fintype.card m * Fintype.card n :=
  Fintype.card_prod m n ▸ Nat.card_eq_fintype_card (α := m × n) ▸ Set.ncard_le_card _

/-- For finite matrices, `diffCount` is the size of a filtered `Finset` of positions. -/
theorem diffCount_eq_card_filter [Fintype m] [DecidableEq α] (A B : Matrix m n α) :
    diffCount A B = (Finset.univ.filter fun p : m × n => A p.1 p.2 ≠ B p.1 p.2).card :=
  Set.ncard_coe_finset _ ▸ congrArg Set.ncard (Set.ext fun _ => by simp)

/-- The number of differing entries is the sum over the rows of the number of differing entries
in each row. -/
theorem diffCount_eq_sum [Fintype m] [DecidableEq α] (A B : Matrix m n α) :
    diffCount A B = ∑ i, (Finset.univ.filter fun j => A i j ≠ B i j).card := by
  classical
  simp [diffCount_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type]

end FintypeCols

variable [Field K]

section FiniteMatrix

variable [Finite m] [Finite n]

/-- **Matrix rigidity** ([Lokam2009], Definition 2.1): the least number of entries of a finite
matrix `A` that must be changed to make its rank at most `r`. -/
noncomputable def rigidity (A : Matrix m n K) (r : ℕ) : ℕ :=
  sInf (diffCount A '' {B | B.rank ≤ r})

/-- A matrix `B` of rank at most `r` that differs from `A` in `diffCount A B` entries bounds the
rigidity of `A`. -/
theorem rigidity_le {A B : Matrix m n K} {r : ℕ} (hB : B.rank ≤ r) :
    A.rigidity r ≤ diffCount A B :=
  Nat.sInf_le ⟨B, hB, rfl⟩

/-- Some matrix of rank at most `r` differs from `A` in exactly `A.rigidity r` entries. -/
theorem exists_rigidity_eq (A : Matrix m n K) (r : ℕ) :
    ∃ B : Matrix m n K, B.rank ≤ r ∧ diffCount A B = A.rigidity r :=
  Nat.sInf_mem (s := diffCount A '' {B | B.rank ≤ r}) ⟨_, 0, by simp, rfl⟩

/-- `s ≤ A.rigidity r` exactly when every matrix of rank at most `r` differs from `A` in at least
`s` entries. -/
theorem le_rigidity_iff {A : Matrix m n K} {r s : ℕ} :
    s ≤ A.rigidity r ↔ ∀ B : Matrix m n K, B.rank ≤ r → s ≤ diffCount A B :=
  ⟨fun h _ hB => h.trans (rigidity_le hB),
    fun h => (exists_rigidity_eq A r).elim fun B ⟨hB, hAB⟩ => hAB ▸ h B hB⟩

/-- Rigidity decreases as the target rank grows. -/
theorem rigidity_antitone (A : Matrix m n K) : Antitone A.rigidity := fun r _ hr =>
  (exists_rigidity_eq A r).elim fun _ ⟨hB, hAB⟩ => hAB ▸ rigidity_le (hB.trans hr)

/-- At target rank zero, the rigidity is the number of nonzero entries. -/
theorem rigidity_zero (A : Matrix m n K) : A.rigidity 0 = diffCount A 0 :=
  (exists_rigidity_eq A 0).elim fun _ ⟨hB, hAB⟩ =>
    (rank_eq_zero_iff.1 (Nat.le_zero.1 hB) ▸ hAB).symm

/-- No changes are needed when the rank is already at most `r`. -/
theorem rigidity_eq_zero_iff {A : Matrix m n K} {r : ℕ} : A.rigidity r = 0 ↔ A.rank ≤ r := by
  refine ⟨fun h => ?_,
    fun h => Nat.eq_zero_of_le_zero ((rigidity_le h).trans_eq (diffCount_self A))⟩
  obtain ⟨B, hB, hAB⟩ := exists_rigidity_eq A r
  exact (Matrix.ext fun i j => by_contra fun hij => Set.eq_empty_iff_forall_notMem.1
    ((Set.ncard_eq_zero (hs := Set.toFinite _)).1 (hAB.trans h)) (i, j) hij : A = B) ▸ hB

/-- The rank of a matrix is at most the number of its nonzero entries. -/
theorem rank_le_diffCount_zero (C : Matrix m n K) : C.rank ≤ diffCount C 0 := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  refine (rank_le_card_of_support_subset C
    ((Finset.univ.filter fun p : m × n => C p.1 p.2 ≠ 0).image Prod.fst) fun i hi =>
      let ⟨j, hj⟩ := Function.ne_iff.mp hi
      Finset.mem_image.2 ⟨(i, j), by simpa using hj, rfl⟩).trans
    (Finset.card_image_le.trans_eq (diffCount_eq_card_filter C 0).symm)

/-- **Each change lowers the rank by at most one**: the rank of `B` is at least the rank of `A`
minus the number of entries where they differ. -/
theorem rank_sub_diffCount_le_rank (A B : Matrix m n K) : A.rank - diffCount A B ≤ B.rank := by
  have : A.rank ≤ B.rank + (A - B).rank := by
    simpa using Cslib.ForMathlib.Matrix.rank_add_le B (A - B)
  have : (A - B).rank ≤ diffCount A B := by
    simpa [diffCount, sub_eq_zero] using rank_le_diffCount_zero (A - B)
  omega

/-- **Rigidity is at least the rank deficit**: at least `rank A - r` entries must be changed to
bring the rank of `A` down to `r`. -/
theorem rank_sub_le_rigidity (A : Matrix m n K) (r : ℕ) : A.rank - r ≤ A.rigidity r := by
  obtain ⟨B, hB, hAB⟩ := exists_rigidity_eq A r
  grind [rank_sub_diffCount_le_rank A B]

end FiniteMatrix

variable [Fintype n]

/-- Rigidity is at most the number of entries. -/
theorem rigidity_le_card [Fintype m] (A : Matrix m n K) (r : ℕ) :
    A.rigidity r ≤ Fintype.card m * Fintype.card n :=
  (rigidity_le (B := 0) (by simp)).trans (diffCount_le_card _ _)

/-- **Upper bound on matrix rigidity** ([Valiant1977]; [Lokam2009], §2.1, p. 11, for square
matrices). Every `m × n` matrix over a field has rigidity at most `(|m| - r) (|n| - r)` at target
rank `r`: if `rank A ≤ r` no changes are needed, and if `r < rank A` then `A` contains an
invertible `r × r` submatrix `A_{I, J}`, so `A_{·, J} A_{I, J}⁻¹ A_{I, ·}` has rank at most `r`
and agrees with `A` on all of `I × n` and `m × J`. -/
theorem rigidity_le_mul_sub [Fintype m] (A : Matrix m n K) (r : ℕ) :
    A.rigidity r ≤ (Fintype.card m - r) * (Fintype.card n - r) := by
  rcases le_or_gt A.rank r with hle | hlt
  · simp [rigidity_eq_zero_iff.mpr hle]
  obtain ⟨r₀, c₀, hr₀, hc₀, hdet₀⟩ := A.exists_submatrix_det_ne_zero
  let M₁ := (A.submatrix r₀ c₀).submatrix (Fin.castLE hlt.le) id
  have hM₁ : M₁.rank = r := (((Matrix.linearIndependent_row_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr hdet₀.isUnit)).comp _
      (Fin.castLE_injective hlt.le)).rank_matrix).trans (Fintype.card_fin r)
  obtain ⟨f₁, e, hf₁, he, hdet⟩ := M₁.exists_submatrix_det_ne_zero
  let f := r₀ ∘ Fin.castLE hlt.le ∘ f₁
  let g := c₀ ∘ e
  let B : Matrix m n K := A.submatrix id g * (A.submatrix f g)⁻¹ * A.submatrix f id
  refine (rigidity_le (B := B) ((rank_mul_le_right _ _).trans
    ((rank_le_card_height _).trans_eq (by simp [hM₁])))).trans
    ((Set.ncard_le_ncard (t := (Set.range f)ᶜ ×ˢ (Set.range g)ᶜ) fun ⟨_, _⟩ hij =>
      ⟨fun ⟨a, ha⟩ => hij (ha ▸ congr_fun₂ ((congrArg (· * A.submatrix f id)
          (mul_nonsing_inv _ hdet.isUnit)).trans (Matrix.one_mul _)).symm a _),
       fun ⟨b, hb⟩ => hij (hb ▸ congr_fun₂ ((Matrix.mul_assoc _ _ _).trans
         ((congrArg (A.submatrix id g * ·)
          (nonsing_inv_mul _ hdet.isUnit)).trans (Matrix.mul_one _))).symm _ b)⟩).trans_eq ?_)
  rw [Set.ncard_prod, Set.ncard_compl, Set.ncard_compl,
    Set.ncard_range_of_injective (hr₀.comp ((Fin.castLE_injective hlt.le).comp hf₁)),
    Set.ncard_range_of_injective (hc₀.comp he)]
  simp [Nat.card_eq_fintype_card, hM₁]

/-- **Upper bound on the rigidity of a square matrix** ([Valiant1977]; [Lokam2009], §2.1, p. 11).
Every `n × n` matrix over a field has rigidity at most `(|n| - r) ^ 2` at target rank `r`. -/
theorem rigidity_le_sq_sub (A : Matrix n n K) (r : ℕ) :
    A.rigidity r ≤ (Fintype.card n - r) ^ 2 :=
  sq (Fintype.card n - r) ▸ A.rigidity_le_mul_sub r

section One

variable [DecidableEq n]

/-- **The identity matrix of size `n`** has rigidity exactly `n - r`: zeroing all but `r` diagonal
entries attains the lower bound `Matrix.rank_sub_le_rigidity`. -/
theorem rigidity_one (r : ℕ) : (1 : Matrix n n K).rigidity r = Fintype.card n - r := by
  classical
  refine le_antisymm ?_ (by simpa [rank_one] using rank_sub_le_rigidity (1 : Matrix n n K) r)
  obtain ⟨S, -, hS⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset n)) (Nat.min_le_right r _)
  refine (rigidity_le (B := diagonal fun i => if i ∈ S then (1 : K) else 0)
    (by simp [rank_diagonal, Fintype.card_subtype, hS])).trans_eq ?_
  rw [diffCount_eq_sum, Finset.sum_congr rfl fun i _ => show (Finset.univ.filter _).card =
    if i ∈ S then 0 else 1 by
      by_cases hi : i ∈ S <;> simp [hi, Matrix.one_apply, diagonal_apply, Finset.filter_eq]]
  simp [Finset.sum_ite, Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff,
    Finset.card_compl, hS]
  omega

end One

end Matrix

namespace Cslib

section WalshBand

open Finset

/-- Group a weight-dependent sum over all subsets by size. -/
private theorem sum_by_size {α : Type*} (x : Finset α) (f : ℕ → ℕ) :
    ∑ s ∈ x.powerset, f s.card = ∑ j ∈ range (x.card + 1), x.card.choose j * f j :=
  (sum_powerset x _).trans (by simp [sum_powersetCard])

/-- Count central-weight columns whose overlap with a given row misses the interpolation band. -/
theorem card_off_band_row (n lo hi k t : ℕ) (x : Finset (Fin n)) :
    (univ.filter fun y : Finset (Fin n) => lo ≤ y.card ∧ y.card ≤ hi ∧
      ((x ∩ y).card < k ∨ k + t ≤ (x ∩ y).card)).card =
    let a := x.card
    ∑ j ∈ Finset.range (a + 1), ∑ b ∈ Finset.range (n - a + 1),
      if lo ≤ j + b ∧ j + b ≤ hi ∧ (j < k ∨ k + t ≤ j)
      then a.choose j * (n - a).choose b else 0 := by
  classical
  let f (j w : ℕ) := if lo ≤ w ∧ w ≤ hi ∧ (j < k ∨ k + t ≤ j) then 1 else 0
  refine (card_filter _ _).trans <|
    ((sum_nbij' (fun y => (x ∩ y, xᶜ ∩ y)) (fun p => p.1 ∪ p.2) (by simp) (by simp)
      (fun y _ => by rw [← union_inter_distrib_right, union_compl, univ_inter])
      (fun ⟨s, q⟩ h => by ext i <;> grind [mem_compl])
      fun y _ => by
        rw [← card_union_of_disjoint
            (disjoint_compl_right.mono inter_subset_left inter_subset_left),
        ← union_inter_distrib_right, union_compl, univ_inter]).trans (sum_product' ..)).trans <|
    (sum_by_size x (fun j => ∑ q ∈ xᶜ.powerset, f j (j + q.card))).trans <|
      sum_congr rfl fun j _ => by
        simp [sum_by_size xᶜ (fun b => f j (j + b)), card_compl, mul_sum, f, mul_ite]

/-- Count ordered off-band pairs whose row and column both have central weight. -/
theorem card_off_band_pair (n lo hi k t : ℕ) :
    (univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
      lo ≤ p.1.card ∧ p.1.card ≤ hi ∧ lo ≤ p.2.card ∧ p.2.card ≤ hi ∧
      ((p.1 ∩ p.2).card < k ∨ k + t ≤ (p.1 ∩ p.2).card)).card =
    ∑ a ∈ range (n + 1), if lo ≤ a ∧ a ≤ hi then
      n.choose a * (∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
        if lo ≤ j + b ∧ j + b ≤ hi ∧ (j < k ∨ k + t ≤ j)
        then a.choose j * (n - a).choose b else 0)
    else 0 := by
  classical
  let f (a : ℕ) := if lo ≤ a ∧ a ≤ hi then ∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
    if lo ≤ j + b ∧ j + b ≤ hi ∧ (j < k ∨ k + t ≤ j) then a.choose j * (n - a).choose b else 0
    else 0
  refine (card_filter _ _).trans ((Fintype.sum_prod_type _).trans
    ((sum_congr rfl fun x _ => ?_).trans
      (by simpa [← powerset_univ, f, mul_ite] using sum_by_size (univ : Finset (Fin n)) f)))
  by_cases h : lo ≤ x.card ∧ x.card ≤ hi
  · simpa [f, h, h.1, h.2, ← card_filter] using card_off_band_row n lo hi k t x
  · simp [← and_assoc, h]

/-- Finite interpolation step toward [Alman and Williams, Lemma 3.1][AlmanWilliams2017].
Over every field, the Walsh–Hadamard signs on `t` consecutive overlap sizes agree with
a matrix of rank at most the number of squarefree monomials of degree below `t`. -/
theorem exists_low_rank_eq_walsh_on_band (K : Type*) [Field K] (n k t : ℕ) :
    ∃ A : Matrix (Finset (Fin n)) (Finset (Fin n)) K,
      A.rank ≤ ∑ j : Fin t, n.choose j ∧ ∀ x y, k ≤ (x ∩ y).card →
        (x ∩ y).card < k + t → A x y = (-1 : K) ^ (x ∩ y).card := by
  classical
  obtain ⟨a, ha⟩ := exists_choose_interpolant k t (fun w => (-1 : ℤ) ^ w)
  let L : Matrix (Finset (Fin n)) ((j : Fin t) × (univ.powersetCard j.val)) K :=
    fun x ⟨j, s⟩ => if s.val ⊆ x then (a j : K) else 0
  refine ⟨L * Matrix.of fun ⟨_, s⟩ y => if s.val ⊆ y then 1 else 0,
    (Matrix.rank_mul_le_left _ _).trans (L.rank_le_card_width.trans (by simp [Fintype.card_sigma])),
    fun x y lo hi => ?_⟩
  rw [← show ∑ j : Fin t, (a j : K) * ((x ∩ y).card.choose j : K) = (-1 : K) ^ (x ∩ y).card by
      exact_mod_cast congrArg (Int.cast : ℤ → K) (ha (x ∩ y).card lo hi),
    Matrix.mul_apply, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  simp only [L, Matrix.of_apply, mul_ite, mul_one, mul_zero, ← ite_and, ← subset_inter_iff,
    inter_comm y x]
  rw [sum_coe_sort (univ.powersetCard j.val) (fun s => if s ⊆ x ∩ y then (a j : K) else 0),
    ← sum_filter, show (univ.powersetCard j.val).filter (· ⊆ x ∩ y) = (x ∩ y).powersetCard j.val
      from Finset.ext fun _ => by simp [and_comm]]
  simp [mul_comm]

end WalshBand

end Cslib
