/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Simplex.IntegerTableau
public import CslibFrontier.GameTheory.Bimatrix.BestResponsePolytope
public import CslibFrontier.GameTheory.Bimatrix.RationalVertex
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lexicographic integer Lemke–Howson algorithm for arbitrary bimatrix games

This module implements the standalone Lemke–Howson complementary pivoting algorithm using exact
integer tableaux (`IntegerTableau`) and lexicographic perturbation ([vonStengel2007], Sections
3.5–3.6, eqs. (3.8)–(3.19), Exercise 3.10).

For a bimatrix game `(A, B)` with integer payoffs satisfying condition (3.5) of [vonStengel2007]
(nonnegative matrices with no zero column in `A` or `Bᵀ`), the best-response polytopes `(P, Q)` in
slack equality form (3.8) are `Bᵀ x + s = 1` (`lexLHMatP B`) and `r + A y = 1` (`lexLHMatQ A`),
with variables indexed by `Fin m ⊕ Fin n`. A basis pair `(S_P, S_Q)` is *completely labelled* when
`Disjoint S_P S_Q` (so every label in `Fin m ⊕ Fin n` is nonbasic in at least one tableau), and
*`k`-almost completely labelled* when `S_P ∩ S_Q ⊆ {k}`.

By exact involution of lexicographic pivoting (`IntegerTableau.IsValid.lexPivot_involutive`) and
boundedness of `(P, Q)` under (3.5), the lexicographic Lemke–Howson graph `lexGraph A B k` on
`k`-almost completely labelled lexicographically feasible basis pairs has degree `1` at completely
labelled nodes and degree `2` at all other nodes. This gives:

* **Odd parity for arbitrary (possibly degenerate) bimatrix games**: there is an odd number of
  non-origin lexicographically completely labelled basis pairs
  (`odd_ncard_lexCompletelyLabeled_ne_origin`).
* **Standalone executable algorithm with guaranteed termination**: starting from the artificial
  origin basis `(inr, inl)` and dropping any initial label `k : Fin m ⊕ Fin n`, `lexLHRun A B k`
  walks the unique non-backtracking path of `lexGraph A B k` without revisiting any node,
  terminates in at most `Nat.choose (m + n) n * Nat.choose (m + n) m + 1` pivots, and outputs an
  exact rational Nash equilibrium (`lexLHRun_isNash`).
* **Arbitrary integer and rational games**: `lexLHOfInt` shifts arbitrary integer payoffs positive,
  and `lexLHOfRat` clears denominators of arbitrary rational payoff matrices and shifts positive,
  computing an exact rational Nash equilibrium for every finite rational bimatrix game
  (`lexLHOfInt_isNash`, `lexLHOfRat_isNash`).

## Main definitions

* `Cslib.GameTheory.BimatrixGame.lexLHMatP`, `lexLHMatQ`: equality-form matrices (3.8).
* `Cslib.GameTheory.BimatrixGame.IsLexFeasibleBasisP`, `IsLexFeasibleBasisQ`,
  `LexBasisAdjP`, `LexBasisAdjQ`, `LexNode`, `lexGraph`: lexicographic Lemke–Howson graph.
* `Cslib.GameTheory.BimatrixGame.lexLHTableaux`, `lexLHRun`, `lexLHOfInt`, `lexLHOfRat`:
  executable exact-integer lexicographic Lemke–Howson solvers.

## Main results

* `Cslib.GameTheory.BimatrixGame.even_ncard_lexCompletelyLabeled`,
  `odd_ncard_lexCompletelyLabeled_ne_origin`: parity of lexicographically completely labelled basis
  pairs for arbitrary (possibly degenerate) bimatrix games under (3.5).
* `Cslib.GameTheory.BimatrixGame.lexLHTableaux_spec`: guaranteed termination at a non-origin
  completely labelled tableau pair for any missing label `k`.
* `Cslib.GameTheory.BimatrixGame.lexLHRun_isNash`, `lexLHOfInt_isNash`, `lexLHOfRat_isNash`:
  soundness and termination producing an exact rational Nash equilibrium.

## References

* [C. E. Lemke and J. T. Howson, Jr., *Equilibrium points of bimatrix games*][LemkeHowson1964]
* [B. von Stengel, *Equilibrium Computation for Two-Player Games in Strategic and Extensive
  Form*][vonStengel2007], Sections 3.4–3.6 (pp. 61–66) and Exercise 3.10 (p. 78)
-/

public section

namespace Cslib.GameTheory.BimatrixGame

open Cslib.Algorithms.Lean.Simplex Finset Matrix

/-! ### Standard equality-form matrices (3.8) and boundedness under (3.5) -/

/-- Equality-form constraint matrix `[Bᵀ | I_n]` for `Bᵀ x + s = 1`
([vonStengel2007], eq. (3.8)). -/
@[expose] def lexLHMatP {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin n) (Fin m ⊕ Fin n) ℤ :=
  Matrix.fromCols Bᵀ 1

/-- Equality-form constraint matrix `[I_m | A]` for `r + A y = 1`
([vonStengel2007], eq. (3.8)). -/
@[expose] def lexLHMatQ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin m ⊕ Fin n) ℤ :=
  Matrix.fromCols 1 A

@[simp]
theorem lexLHMatP_submatrix_inr {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ) :
    (lexLHMatP B).submatrix id Sum.inr = 1 := by
  ext i j
  simp [lexLHMatP]

@[simp]
theorem lexLHMatQ_submatrix_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (lexLHMatQ A).submatrix id Sum.inl = 1 := by
  ext i j
  simp [lexLHMatQ]

/-- Under condition (3.5) for `Bᵀ` (`B ≥ 0` and every row of `B` has a positive entry),
the homogeneous cone `{z ≥ 0 | [Bᵀ | I] z = 0}` is trivial. -/
theorem eq_zero_of_lexLHMatP_mulVec_eq_zero {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℤ}
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j) {z : Fin m ⊕ Fin n → ℚ}
    (hz : ∀ l, 0 ≤ z l) (hAz : (lexLHMatP B).map (Int.cast : ℤ → ℚ) *ᵥ z = 0) : z = 0 := by
  have hrow (j : Fin n) :
      (∑ i : Fin m, (B i j : ℚ) * z (.inl i)) + z (.inr j) = 0 := by
    have hj := congrFun hAz j
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hj
    have h1 : ∑ i : Fin m, (lexLHMatP B).map (Int.cast : ℤ → ℚ) j (.inl i) * z (.inl i) =
        ∑ i : Fin m, (B i j : ℚ) * z (.inl i) :=
      Finset.sum_congr rfl fun i _ => by simp [lexLHMatP]
    have h2 : ∑ j' : Fin n, (lexLHMatP B).map (Int.cast : ℤ → ℚ) j (.inr j') * z (.inr j') =
        z (.inr j) := by
      rw [Finset.sum_eq_single j]
      · simp [lexLHMatP]
      · intro j' _ hj'; simp [lexLHMatP, Ne.symm hj']
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1, h2] at hj
    exact hj
  have hsum_nn (j : Fin n) : 0 ≤ ∑ i : Fin m, (B i j : ℚ) * z (.inl i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Int.cast_nonneg (hBnn i j)) (hz (.inl i))
  funext l
  simp only [Pi.zero_apply]
  rcases l with i | j
  · obtain ⟨j, hBij⟩ := hBcol i
    have hsum0 : ∑ i' : Fin m, (B i' j : ℚ) * z (.inl i') = 0 := by
      linarith [hrow j, hsum_nn j, hz (.inr j)]
    have hterm : (B i j : ℚ) * z (.inl i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
        mul_nonneg (Int.cast_nonneg (hBnn i' j)) (hz (.inl i'))).1 hsum0 i (Finset.mem_univ i)
    exact (mul_eq_zero.1 hterm).resolve_left (Int.cast_pos.2 hBij).ne'
  · linarith [hrow j, hsum_nn j, hz (.inr j)]

/-- Under condition (3.5) for `A` (`A ≥ 0` and every column of `A` has a positive entry),
the homogeneous cone `{z ≥ 0 | [I | A] z = 0}` is trivial. -/
theorem eq_zero_of_lexLHMatQ_mulVec_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j) {z : Fin m ⊕ Fin n → ℚ}
    (hz : ∀ l, 0 ≤ z l) (hAz : (lexLHMatQ A).map (Int.cast : ℤ → ℚ) *ᵥ z = 0) : z = 0 := by
  have hrow (i : Fin m) :
      z (.inl i) + ∑ j : Fin n, (A i j : ℚ) * z (.inr j) = 0 := by
    have hi := congrFun hAz i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hi
    have h1 : ∑ i' : Fin m, (lexLHMatQ A).map (Int.cast : ℤ → ℚ) i (.inl i') * z (.inl i') =
        z (.inl i) := by
      rw [Finset.sum_eq_single i]
      · simp [lexLHMatQ]
      · intro i' _ hi'; simp [lexLHMatQ, Ne.symm hi']
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 : ∑ j : Fin n, (lexLHMatQ A).map (Int.cast : ℤ → ℚ) i (.inr j) * z (.inr j) =
        ∑ j : Fin n, (A i j : ℚ) * z (.inr j) :=
      Finset.sum_congr rfl fun j _ => by simp [lexLHMatQ]
    rw [h1, h2] at hi
    exact hi
  have hsum_nn (i : Fin m) : 0 ≤ ∑ j : Fin n, (A i j : ℚ) * z (.inr j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Int.cast_nonneg (hAnn i j)) (hz (.inr j))
  funext l
  simp only [Pi.zero_apply]
  rcases l with i | j
  · linarith [hrow i, hsum_nn i, hz (.inl i)]
  · obtain ⟨i, hAij⟩ := hAcol j
    have hsum0 : ∑ j' : Fin n, (A i j' : ℚ) * z (.inr j') = 0 := by
      linarith [hrow i, hsum_nn i, hz (.inl i)]
    have hterm : (A i j : ℚ) * z (.inr j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
        mul_nonneg (Int.cast_nonneg (hAnn i j')) (hz (.inr j'))).1 hsum0 j (Finset.mem_univ j)
    exact (mul_eq_zero.1 hterm).resolve_left (Int.cast_pos.2 hAij).ne'

/-! ### Basis-set invariance and lexicographic pivoting graph -/

/-- Two maps `Fin r → ι` with the same image, the second injective, differ by a permutation. -/
private theorem exists_perm_of_image_eq {r : ℕ} {ι : Type*} [DecidableEq ι]
    {f g : Fin r → ι} (hg : Function.Injective g)
    (heq : Finset.univ.image f = Finset.univ.image g) :
    ∃ π : Equiv.Perm (Fin r), g = f ∘ π := by
  have hmem : ∀ i : Fin r, ∃ j : Fin r, f j = g i := fun i => by
    have hgi : g i ∈ Finset.univ.image f := heq ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hgi
    exact ⟨j, hj⟩
  choose fn hfn using hmem
  have hinj : Function.Injective fn := fun a b hab => hg (by rw [← hfn a, ← hfn b, hab])
  exact ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.1 hinj),
    funext fun i => (hfn i).symm⟩

private theorem basisSet_pivot {r : ℕ} {ι : Type*} [DecidableEq ι] {A : Matrix (Fin r) ι ℤ}
    {b : Fin r → ℤ} {T : IntegerTableau r ι} (hT : T.IsValid A b) (pRow : Fin r) (enter : ι) :
    (T.pivot pRow enter).basisSet = insert enter (T.basisSet.erase (T.basis pRow)) := by
  ext x
  simp only [IntegerTableau.basisSet, IntegerTableau.pivot_basis, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hir : i = pRow
    · subst hir; simp at hi; exact Or.inl hi.symm
    · simp only [Function.update_of_ne hir] at hi
      exact Or.inr ⟨fun heq => hir (hT.basis_injective (hi.trans heq)), i, hi⟩
  · rintro (rfl | ⟨hne, i, hi⟩)
    · exact ⟨pRow, by simp⟩
    · have hir : i ≠ pRow := fun heq => hne (hi.symm.trans (congrArg T.basis heq))
      exact ⟨i, by simp [hir, hi]⟩

private theorem sdiff_basisSet_pivot {r : ℕ} {ι : Type*} [DecidableEq ι] {A : Matrix (Fin r) ι ℤ}
    {b : Fin r → ℤ} {T : IntegerTableau r ι} (hT : T.IsValid A b) (pRow : Fin r) {enter : ι}
    (henter : enter ∉ T.basisSet) :
    (T.pivot pRow enter).basisSet \ T.basisSet = {enter} ∧
      T.basisSet \ (T.pivot pRow enter).basisSet = {T.basis pRow} := by
  rw [basisSet_pivot hT pRow enter]
  have hmem : T.basis pRow ∈ T.basisSet :=
    Finset.mem_image_of_mem T.basis (Finset.mem_univ pRow)
  have hne : enter ≠ T.basis pRow := fun h => henter (h ▸ hmem)
  constructor
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨-, hx⟩, hxnot⟩
      · rfl
      · exact (hxnot hx).elim
    · rintro rfl
      exact ⟨Or.inl rfl, henter⟩
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton, not_or,
      not_and]
    constructor
    · rintro ⟨hx, -, hxe⟩
      by_contra h
      exact hxe h hx
    · rintro rfl
      exact ⟨hmem, hne.symm, fun h => (h rfl).elim⟩

/-- `S` is a lexicographically feasible basis set for player 1's equality system `Bᵀ x + s = 1`. -/
def IsLexFeasibleBasisP {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (S : Finset (Fin m ⊕ Fin n)) : Prop :=
  ∃ T : IntegerTableau n (Fin m ⊕ Fin n),
    T.IsValid (lexLHMatP B) 1 ∧ T.IsLexFeasible Sum.inr ∧ T.basisSet = S

/-- `S` is a lexicographically feasible basis set for player 2's equality system `r + A y = 1`. -/
def IsLexFeasibleBasisQ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (S : Finset (Fin m ⊕ Fin n)) : Prop :=
  ∃ T : IntegerTableau m (Fin m ⊕ Fin n),
    T.IsValid (lexLHMatQ A) 1 ∧ T.IsLexFeasible Sum.inl ∧ T.basisSet = S

/-- Two lexicographically feasible basis sets of `P` are adjacent if one is obtained from the other
by a single lexicographic minimum-ratio pivot on some nonbasic variable. -/
def LexBasisAdjP {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (S₁ S₂ : Finset (Fin m ⊕ Fin n)) : Prop :=
  ∃ (T : IntegerTableau n (Fin m ⊕ Fin n)) (pRow : Fin n) (enter : Fin m ⊕ Fin n),
    T.IsValid (lexLHMatP B) 1 ∧ T.IsLexFeasible Sum.inr ∧ T.basisSet = S₁ ∧
      enter ∉ S₁ ∧ T.lexMinRatioRow? Sum.inr enter = some pRow ∧
      (T.pivot pRow enter).basisSet = S₂

/-- Two lexicographically feasible basis sets of `Q` are adjacent if one is obtained from the other
by a single lexicographic minimum-ratio pivot on some nonbasic variable. -/
def LexBasisAdjQ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (S₁ S₂ : Finset (Fin m ⊕ Fin n)) : Prop :=
  ∃ (T : IntegerTableau m (Fin m ⊕ Fin n)) (pRow : Fin m) (enter : Fin m ⊕ Fin n),
    T.IsValid (lexLHMatQ A) 1 ∧ T.IsLexFeasible Sum.inl ∧ T.basisSet = S₁ ∧
      enter ∉ S₁ ∧ T.lexMinRatioRow? Sum.inl enter = some pRow ∧
      (T.pivot pRow enter).basisSet = S₂

private theorem lexBasisAdj_symm_aux {r : ℕ} {ι : Type*} [DecidableEq ι]
    {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} {slack : Fin r → ι}
    (hslack : A.submatrix id slack = 1) {T : IntegerTableau r ι}
    (hT : T.IsValid A b) (hlex : T.IsLexFeasible slack) {pRow : Fin r} {enter : ι}
    (henter : enter ∉ T.basisSet) (hrow : T.lexMinRatioRow? slack enter = some pRow) :
    let T' := T.pivot pRow enter
    T'.IsValid A b ∧ T'.IsLexFeasible slack ∧ T.basis pRow ∉ T'.basisSet ∧
      T'.lexMinRatioRow? slack (T.basis pRow) = some pRow ∧
      (T'.pivot pRow (T.basis pRow)).basisSet = T.basisSet := by
  obtain ⟨hp, -⟩ := (hT.lexMinRatioRow?_eq_some_iff hslack enter pRow).1 hrow
  obtain ⟨hback, hinv⟩ := hT.lexPivot_involutive hslack hlex enter hrow
  have hnotmem : T.basis pRow ∉ (T.pivot pRow enter).basisSet := by
    rw [basisSet_pivot hT pRow enter]
    simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, or_false]
    intro heq
    exact henter (heq ▸ Finset.mem_image_of_mem T.basis (Finset.mem_univ pRow))
  exact ⟨hT.pivot pRow enter hp, hT.isLexFeasible_pivot hslack hlex enter hrow, hnotmem, hback,
    congrArg IntegerTableau.basisSet hinv⟩

theorem LexBasisAdjP.symm {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℤ}
    {S₁ S₂ : Finset (Fin m ⊕ Fin n)} (h : LexBasisAdjP B S₁ S₂) : LexBasisAdjP B S₂ S₁ := by
  obtain ⟨T, pRow, enter, hT, hlex, rfl, henter, hrow, rfl⟩ := h
  obtain ⟨hT', hlex', hnotmem, hback, hset⟩ :=
    lexBasisAdj_symm_aux (lexLHMatP_submatrix_inr B) hT hlex henter hrow
  exact ⟨T.pivot pRow enter, pRow, T.basis pRow, hT', hlex', rfl, hnotmem, hback, hset⟩

theorem LexBasisAdjQ.symm {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {S₁ S₂ : Finset (Fin m ⊕ Fin n)} (h : LexBasisAdjQ A S₁ S₂) : LexBasisAdjQ A S₂ S₁ := by
  obtain ⟨T, pRow, enter, hT, hlex, rfl, henter, hrow, rfl⟩ := h
  obtain ⟨hT', hlex', hnotmem, hback, hset⟩ :=
    lexBasisAdj_symm_aux (lexLHMatQ_submatrix_inl A) hT hlex henter hrow
  exact ⟨T.pivot pRow enter, pRow, T.basis pRow, hT', hlex', rfl, hnotmem, hback, hset⟩

theorem LexBasisAdjP.ne {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℤ}
    {S₁ S₂ : Finset (Fin m ⊕ Fin n)} (h : LexBasisAdjP B S₁ S₂) : S₁ ≠ S₂ := by
  obtain ⟨T, pRow, enter, hT, -, rfl, henter, -, rfl⟩ := h
  intro heq
  have h1 := (sdiff_basisSet_pivot hT pRow henter).1
  rw [heq, Finset.sdiff_self] at h1
  exact (Finset.singleton_nonempty enter).ne_empty h1.symm

theorem LexBasisAdjQ.ne {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {S₁ S₂ : Finset (Fin m ⊕ Fin n)} (h : LexBasisAdjQ A S₁ S₂) : S₁ ≠ S₂ := by
  obtain ⟨T, pRow, enter, hT, -, rfl, henter, -, rfl⟩ := h
  intro heq
  have h1 := (sdiff_basisSet_pivot hT pRow henter).1
  rw [heq, Finset.sdiff_self] at h1
  exact (Finset.singleton_nonempty enter).ne_empty h1.symm

/-- Pivoting the same entering variable from two valid tableaux with the same basis set yields the
same new basis set and leaving variable. -/
private theorem pivot_basisSet_eq_of_basisSet_eq {r : ℕ} {ι : Type*} [DecidableEq ι]
    {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} {slack : Fin r → ι}
    (hslack : A.submatrix id slack = 1) {T₁ T₂ : IntegerTableau r ι}
    (h₁ : T₁.IsValid A b) (h₂ : T₂.IsValid A b) (hset : T₁.basisSet = T₂.basisSet)
    {enter : ι} {r₁ r₂ : Fin r}
    (hr₁ : T₁.lexMinRatioRow? slack enter = some r₁)
    (hr₂ : T₂.lexMinRatioRow? slack enter = some r₂) :
    T₁.basis r₁ = T₂.basis r₂ ∧
      (T₁.pivot r₁ enter).basisSet = (T₂.pivot r₂ enter).basisSet := by
  obtain ⟨π, hπ⟩ := exists_perm_of_image_eq h₂.basis_injective hset
  have hmap := (h₁.lex_perm h₂ hslack π hπ).2 enter
  rw [hr₁, hr₂] at hmap
  have hleave : T₁.basis r₁ = T₂.basis r₂ := (Option.some.inj hmap).symm
  refine ⟨hleave, ?_⟩
  rw [basisSet_pivot h₁ r₁ enter, basisSet_pivot h₂ r₂ enter, hset, hleave]

/-- A node of the lexicographic Lemke–Howson graph for missing label `k`: a pair of
lexicographically feasible basis sets `(basisP, basisQ)` with `basisP ∩ basisQ ⊆ {k}`
(equivalently, every label other than `k` is nonbasic in at least one tableau). -/
@[ext]
structure LexNode {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n) where
  /-- Basic variable set for player 1's equality system `Bᵀ x + s = 1`. -/
  basisP : Finset (Fin m ⊕ Fin n)
  /-- Basic variable set for player 2's equality system `r + A y = 1`. -/
  basisQ : Finset (Fin m ⊕ Fin n)
  /-- `basisP` is lexicographically feasible for `P`. -/
  isLexP : IsLexFeasibleBasisP B basisP
  /-- `basisQ` is lexicographically feasible for `Q`. -/
  isLexQ : IsLexFeasibleBasisQ A basisQ
  /-- Every label other than `k` is nonbasic in at least one tableau. -/
  almostCL : basisP ∩ basisQ ⊆ {k}

/-- A `LexNode` is completely labelled iff its basic variable sets are disjoint (every label in
`Fin m ⊕ Fin n` is nonbasic in at least one tableau). -/
@[expose] def LexNode.IsCompletelyLabeled {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    {k : Fin m ⊕ Fin n} (u : LexNode A B k) : Prop :=
  Disjoint u.basisP u.basisQ

/-- The artificial origin node `(inr, inl)` of the lexicographic Lemke–Howson graph. -/
def originLexNode {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n) :
    LexNode A B k where
  basisP := Finset.univ.image Sum.inr
  basisQ := Finset.univ.image Sum.inl
  isLexP := ⟨IntegerTableau.init (lexLHMatP B) 1 Sum.inr,
    IntegerTableau.isValid_init (lexLHMatP_submatrix_inr B),
    IntegerTableau.isLexFeasible_init (lexLHMatP_submatrix_inr B) (fun _ => zero_le_one), rfl⟩
  isLexQ := ⟨IntegerTableau.init (lexLHMatQ A) 1 Sum.inl,
    IntegerTableau.isValid_init (lexLHMatQ_submatrix_inl A),
    IntegerTableau.isLexFeasible_init (lexLHMatQ_submatrix_inl A) (fun _ => zero_le_one), rfl⟩
  almostCL := by
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    exact absurd (hi.trans hj.symm) Sum.inl_ne_inr

theorem originLexNode_isCompletelyLabeled {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ)
    (k : Fin m ⊕ Fin n) : (originLexNode A B k).IsCompletelyLabeled := by
  rw [LexNode.IsCompletelyLabeled, Finset.disjoint_left]
  intro x hxP hxQ
  simp only [originLexNode, Finset.mem_image, Finset.mem_univ, true_and] at hxP hxQ
  rcases hxP with ⟨j, rfl⟩
  rcases hxQ with ⟨i, hi⟩
  exact Sum.inl_ne_inr hi

/-- The lexicographic Lemke–Howson graph on `k`-almost completely labelled basis pairs
([vonStengel2007], Sections 3.4 and 3.6). -/
def lexGraph {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n) :
    SimpleGraph (LexNode A B k) where
  Adj u v :=
    (u.basisQ = v.basisQ ∧ LexBasisAdjP B u.basisP v.basisP) ∨
      (u.basisP = v.basisP ∧ LexBasisAdjQ A u.basisQ v.basisQ)
  symm := ⟨fun _ _ h => h.elim
    (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)
    (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2.ne rfl) (fun h => h.2.ne rfl)⟩

theorem lexNode_card_basisP {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} {k : Fin m ⊕ Fin n}
    (u : LexNode A B k) : u.basisP.card = n := by
  obtain ⟨T, hT, -, hset⟩ := u.isLexP
  rw [← hset]
  exact hT.card_basisSet

theorem lexNode_card_basisQ {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} {k : Fin m ⊕ Fin n}
    (u : LexNode A B k) : u.basisQ.card = m := by
  obtain ⟨T, hT, -, hset⟩ := u.isLexQ
  rw [← hset]
  exact hT.card_basisSet

private theorem union_eq_univ_of_cl {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    {k : Fin m ⊕ Fin n} {u : LexNode A B k} (hcl : u.IsCompletelyLabeled) :
    u.basisP ∪ u.basisQ = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_union_of_disjoint hcl, lexNode_card_basisP, lexNode_card_basisQ,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_comm]

/-- Upper bound on the total number of `LexNode`s: at most `choose (m + n) n * choose (m + n) m`. -/
theorem fintype_card_lexNode_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n)
    [Fintype (LexNode A B k)] :
    Fintype.card (LexNode A B k) ≤ Nat.choose (m + n) n * Nat.choose (m + n) m := by
  let f : LexNode A B k →
      ↥((Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard n) ×
        ↥((Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard m) :=
    fun u =>
      (⟨u.basisP, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, lexNode_card_basisP u⟩⟩,
       ⟨u.basisQ, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, lexNode_card_basisQ u⟩⟩)
  have hfinj : Function.Injective f := fun u v huv => by
    have h1 := congrArg (fun p => p.1.val) huv
    have h2 := congrArg (fun p => p.2.val) huv
    exact LexNode.ext h1 h2
  calc Fintype.card (LexNode A B k)
      ≤ Fintype.card (↥((Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard n) ×
          ↥((Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard m)) :=
        Fintype.card_le_of_injective f hfinj
    _ = ((Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard n).card *
          ((Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard m).card := by
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    _ = Nat.choose (m + n) n * Nat.choose (m + n) m := by
        simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum]

/-- At a completely labelled node, `k` belongs to exactly one of `basisP` and `basisQ`. -/
private theorem mem_basisP_xor_basisQ_of_cl {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    {k : Fin m ⊕ Fin n} {u : LexNode A B k} (hcl : u.IsCompletelyLabeled) :
    (k ∉ u.basisP ∧ k ∈ u.basisQ) ∨ (k ∈ u.basisP ∧ k ∉ u.basisQ) := by
  have hk : k ∈ u.basisP ∪ u.basisQ := union_eq_univ_of_cl hcl ▸ Finset.mem_univ k
  rcases Finset.mem_union.1 hk with hP | hQ
  · exact Or.inr ⟨hP, Finset.disjoint_left.1 hcl hP⟩
  · exact Or.inl ⟨Finset.disjoint_right.1 hcl hQ, hQ⟩

/-- At a non-completely-labelled node, `basisP ∩ basisQ = {k}` and there is a unique duplicate
label `l ∉ basisP ∪ basisQ` (with `l ≠ k`). -/
private theorem existsUnique_notMem_union_of_not_cl {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    {k : Fin m ⊕ Fin n} {u : LexNode A B k} (hncl : ¬ u.IsCompletelyLabeled) :
    u.basisP ∩ u.basisQ = {k} ∧ ∃! l : Fin m ⊕ Fin n, l ∉ u.basisP ∧ l ∉ u.basisQ := by
  have hne : (u.basisP ∩ u.basisQ).Nonempty := Finset.not_disjoint_iff_nonempty_inter.1 hncl
  have hinter : u.basisP ∩ u.basisQ = {k} := by
    obtain ⟨x, hx⟩ := hne
    have hxk : x = k := Finset.mem_singleton.1 (u.almostCL hx)
    subst hxk
    exact Finset.Subset.antisymm u.almostCL (Finset.singleton_subset_iff.2 hx)
  have hcardU : (u.basisP ∪ u.basisQ).card + 1 = m + n := by
    have h := Finset.card_union_add_card_inter u.basisP u.basisQ
    rw [lexNode_card_basisP, lexNode_card_basisQ, hinter, Finset.card_singleton] at h
    omega
  have hcardSdiff : (Finset.univ \ (u.basisP ∪ u.basisQ)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨l, hl⟩ := Finset.card_eq_one.1 hcardSdiff
  refine ⟨hinter, l, ?_, ?_⟩
  · have hmem : l ∈ Finset.univ \ (u.basisP ∪ u.basisQ) := hl ▸ Finset.mem_singleton_self l
    simpa [Finset.mem_sdiff, Finset.mem_union] using hmem
  · intro l' ⟨hl'P, hl'Q⟩
    have hmem : l' ∈ Finset.univ \ (u.basisP ∪ u.basisQ) := by
      simp [Finset.mem_sdiff, Finset.mem_union, hl'P, hl'Q]
    rw [hl, Finset.mem_singleton] at hmem
    exact hmem

/-- Exact entering-variable characterization of `lexGraph` edges: pivoting on `P` can only enter
`k` (when completely labelled with `k ∉ basisP`) or the unique duplicate label `l ∉ basisP ∪
basisQ`. -/
private theorem lexGraph_adj_enter {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    {k : Fin m ⊕ Fin n} {u v : LexNode A B k} (hadj : (lexGraph A B k).Adj u v) :
    (u.basisQ = v.basisQ ∧
      ∃ (T : IntegerTableau n (Fin m ⊕ Fin n)) (pRow : Fin n) (enter : Fin m ⊕ Fin n),
        T.IsValid (lexLHMatP B) 1 ∧ T.IsLexFeasible Sum.inr ∧ T.basisSet = u.basisP ∧
        enter ∉ u.basisP ∧ (enter = k ∨ enter ∉ u.basisQ) ∧
        T.lexMinRatioRow? Sum.inr enter = some pRow ∧
        (T.pivot pRow enter).basisSet = v.basisP) ∨
    (u.basisP = v.basisP ∧
      ∃ (T : IntegerTableau m (Fin m ⊕ Fin n)) (pRow : Fin m) (enter : Fin m ⊕ Fin n),
        T.IsValid (lexLHMatQ A) 1 ∧ T.IsLexFeasible Sum.inl ∧ T.basisSet = u.basisQ ∧
        enter ∉ u.basisQ ∧ (enter = k ∨ enter ∉ u.basisP) ∧
        T.lexMinRatioRow? Sum.inl enter = some pRow ∧
        (T.pivot pRow enter).basisSet = v.basisQ) := by
  rcases hadj with ⟨hQ, T, pRow, enter, hT, hlex, hset, henter, hrow, hnext⟩ |
      ⟨hP, T, pRow, enter, hT, hlex, hset, henter, hrow, hnext⟩
  · refine Or.inl ⟨hQ, T, pRow, enter, hT, hlex, hset, henter, ?_, hrow, hnext⟩
    by_cases hmemQ : enter ∈ u.basisQ
    · have hmemP' : enter ∈ v.basisP := by
        rw [← hnext, basisSet_pivot hT pRow enter]
        exact Finset.mem_insert_self _ _
      exact Or.inl (Finset.mem_singleton.1
        (v.almostCL (Finset.mem_inter.2 ⟨hmemP', hQ ▸ hmemQ⟩)))
    · exact Or.inr hmemQ
  · refine Or.inr ⟨hP, T, pRow, enter, hT, hlex, hset, henter, ?_, hrow, hnext⟩
    by_cases hmemP : enter ∈ u.basisP
    · have hmemQ' : enter ∈ v.basisQ := by
        rw [← hnext, basisSet_pivot hT pRow enter]
        exact Finset.mem_insert_self _ _
      exact Or.inl (Finset.mem_singleton.1
        (v.almostCL (Finset.mem_inter.2 ⟨hP ▸ hmemP, hmemQ'⟩)))
    · exact Or.inr hmemP

private theorem almostCL_inter_pivot {r : ℕ} {ι : Type*} [DecidableEq ι]
    {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} {T : IntegerTableau r ι} (hT : T.IsValid A b)
    (pRow : Fin r) {enter k : ι} {S other : Finset ι} (hset : T.basisSet = S)
    (halmost : S ∩ other ⊆ {k}) (hok : enter = k ∨ enter ∉ other) :
    (T.pivot pRow enter).basisSet ∩ other ⊆ {k} := by
  intro x hx
  obtain ⟨hxP', hxQ⟩ := Finset.mem_inter.1 hx
  rw [basisSet_pivot hT pRow enter, hset] at hxP'
  rcases Finset.mem_insert.1 hxP' with rfl | hxE
  · exact Finset.mem_singleton.2 (hok.resolve_right fun h => h hxQ)
  · exact halmost (Finset.mem_inter.2 ⟨(Finset.mem_erase.1 hxE).2, hxQ⟩)

/-- Parametric single-side lexicographic pivot existence and uniqueness: given a lexicographically
feasible basis set `S` and an entering nonbasic variable `enter ∉ S`, there is a unique basis set
`S'` reachable by a single lexicographic minimum-ratio pivot from `S` with `enter ∈ S'`, and it is
itself lexicographically feasible and preserves the almost-completely-labelled intersection
condition. -/
private theorem existsUnique_lexPivot_basisSet {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} {slack : Fin r → ι}
    (hslack : A.submatrix id slack = 1)
    (hbounded : ∀ z : ι → ℚ, (∀ j, 0 ≤ z j) → A.map (Int.cast : ℤ → ℚ) *ᵥ z = 0 → z = 0)
    {S other : Finset ι} {enter k : ι}
    (hS : ∃ T : IntegerTableau r ι, T.IsValid A b ∧ T.IsLexFeasible slack ∧ T.basisSet = S)
    (henter : enter ∉ S) (halmost : S ∩ other ⊆ {k}) (hok : enter = k ∨ enter ∉ other) :
    ∃ S' : Finset ι,
      (∃ T : IntegerTableau r ι, T.IsValid A b ∧ T.IsLexFeasible slack ∧ T.basisSet = S') ∧
      (S' ∩ other ⊆ {k}) ∧
      (∃ (T : IntegerTableau r ι) (pRow : Fin r) (e : ι),
        T.IsValid A b ∧ T.IsLexFeasible slack ∧ T.basisSet = S ∧ e ∉ S ∧
        T.lexMinRatioRow? slack e = some pRow ∧ (T.pivot pRow e).basisSet = S') ∧
      enter ∈ S' ∧
      (∀ (S₂ : Finset ι) (T₂ : IntegerTableau r ι) (pRow₂ : Fin r) (e₂ : ι),
        T₂.IsValid A b → T₂.basisSet = S → e₂ ∉ S →
        T₂.lexMinRatioRow? slack e₂ = some pRow₂ →
        (T₂.pivot pRow₂ e₂).basisSet = S₂ → enter ∈ S₂ → S₂ = S') := by
  obtain ⟨T, hT, hlex, hset⟩ := hS
  obtain ⟨pRow, hrow⟩ := hT.exists_lexMinRatioRow?_of_bounded hslack hbounded (hset ▸ henter)
  obtain ⟨hp, -⟩ := (hT.lexMinRatioRow?_eq_some_iff hslack enter pRow).1 hrow
  let T' := T.pivot pRow enter
  refine ⟨T'.basisSet,
    ⟨T', hT.pivot pRow enter hp, hT.isLexFeasible_pivot hslack hlex enter hrow, rfl⟩,
    almostCL_inter_pivot hT pRow hset halmost hok,
    ⟨T, pRow, enter, hT, hlex, hset, henter, hrow, rfl⟩, ?_, ?_⟩
  · rw [basisSet_pivot hT pRow enter]
    exact Finset.mem_insert_self _ _
  · intro S₂ T₂ pRow₂ e₂ hT₂ hset₂ he₂ hrow₂ hnext₂ henter₂
    have hdiff := (sdiff_basisSet_pivot hT₂ pRow₂ (hset₂ ▸ he₂)).1
    have hent_eq : enter = e₂ := by
      have hmem : enter ∈ (T₂.pivot pRow₂ e₂).basisSet \ T₂.basisSet :=
        Finset.mem_sdiff.2 ⟨hnext₂.symm ▸ henter₂, hset₂ ▸ henter⟩
      rw [hdiff, Finset.mem_singleton] at hmem
      exact hmem
    subst hent_eq
    have hnext_eq := (pivot_basisSet_eq_of_basisSet_eq hslack hT hT₂
      (hset.trans hset₂.symm) hrow hrow₂).2
    exact hnext₂.symm.trans hnext_eq.symm

/-- Constructing the unique `P`-neighbor of `u` when entering `enter ∉ u.basisP` with
`enter = k ∨ enter ∉ u.basisQ`. -/
private theorem existsUnique_adjP {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j) {k : Fin m ⊕ Fin n}
    (u : LexNode A B k) {enter : Fin m ⊕ Fin n} (henter : enter ∉ u.basisP)
    (hok : enter = k ∨ enter ∉ u.basisQ) :
    ∃! v : LexNode A B k, u.basisQ = v.basisQ ∧ LexBasisAdjP B u.basisP v.basisP ∧
      enter ∈ v.basisP := by
  obtain ⟨S', hlex', halm', hadj', henter', huniq⟩ := existsUnique_lexPivot_basisSet
    (lexLHMatP_submatrix_inr B)
    (fun _ hz hAz => eq_zero_of_lexLHMatP_mulVec_eq_zero hBnn hBcol hz hAz)
    u.isLexP henter u.almostCL hok
  exact ⟨⟨S', u.basisQ, hlex', u.isLexQ, halm'⟩, ⟨rfl, hadj', henter'⟩,
    fun v ⟨hQ, ⟨T₂, pRow₂, e₂, hT₂, _, hset₂, he₂, hrow₂, hnext₂⟩, henterV⟩ =>
      LexNode.ext (huniq v.basisP T₂ pRow₂ e₂ hT₂ hset₂ he₂ hrow₂ hnext₂ henterV) hQ.symm⟩

/-- Constructing the unique `Q`-neighbor of `u` when entering `enter ∉ u.basisQ` with
`enter = k ∨ enter ∉ u.basisP`. -/
private theorem existsUnique_adjQ {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j) {k : Fin m ⊕ Fin n}
    (u : LexNode A B k) {enter : Fin m ⊕ Fin n} (henter : enter ∉ u.basisQ)
    (hok : enter = k ∨ enter ∉ u.basisP) :
    ∃! v : LexNode A B k, u.basisP = v.basisP ∧ LexBasisAdjQ A u.basisQ v.basisQ ∧
      enter ∈ v.basisQ := by
  obtain ⟨S', hlex', halm', hadj', henter', huniq⟩ := existsUnique_lexPivot_basisSet
    (lexLHMatQ_submatrix_inl A)
    (fun _ hz hAz => eq_zero_of_lexLHMatQ_mulVec_eq_zero hAnn hAcol hz hAz)
    u.isLexQ henter (Finset.inter_comm u.basisQ u.basisP ▸ u.almostCL) hok
  exact ⟨⟨u.basisP, S', u.isLexP, hlex', Finset.inter_comm u.basisP S' ▸ halm'⟩,
    ⟨rfl, hadj', henter'⟩,
    fun v ⟨hP, ⟨T₂, pRow₂, e₂, hT₂, _, hset₂, he₂, hrow₂, hnext₂⟩, henterV⟩ =>
      LexNode.ext hP.symm (huniq v.basisQ T₂ pRow₂ e₂ hT₂ hset₂ he₂ hrow₂ hnext₂ henterV)⟩

/-- Under condition (3.5), every completely labelled node of `lexGraph A B k` has a unique
neighbor (degree `1`). -/
theorem existsUnique_adj_of_isCompletelyLabeled {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j)
    {k : Fin m ⊕ Fin n} {u : LexNode A B k} (hcl : u.IsCompletelyLabeled) :
    ∃! v : LexNode A B k, (lexGraph A B k).Adj u v := by
  have hunion : u.basisP ∪ u.basisQ = Finset.univ := union_eq_univ_of_cl hcl
  rcases mem_basisP_xor_basisQ_of_cl hcl with ⟨hkP, hkQ⟩ | ⟨hkP, hkQ⟩
  · obtain ⟨v₀, ⟨hQ₀, hAdj₀, -⟩, hv₀_uniq⟩ := existsUnique_adjP hBnn hBcol u hkP (Or.inl rfl)
    refine ⟨v₀, Or.inl ⟨hQ₀, hAdj₀⟩, fun v hv => ?_⟩
    rcases lexGraph_adj_enter hv with
        ⟨hQ, T, pRow, enter, hT, hlex, hset, henter, hok, hrow, hnext⟩ |
        ⟨hP, T, pRow, enter, hT, hlex, hset, henter, hok, hrow, hnext⟩
    · have hent_eq : enter = k := by
        rcases hok with rfl | hnotQ
        · rfl
        · exfalso
          have hmem : enter ∈ u.basisP ∪ u.basisQ := hunion ▸ Finset.mem_univ enter
          exact (Finset.mem_union.1 hmem).elim henter hnotQ
      subst hent_eq
      refine hv₀_uniq v ⟨hQ, ⟨T, pRow, enter, hT, hlex, hset, henter, hrow, hnext⟩, ?_⟩
      rw [← hnext, basisSet_pivot hT pRow enter]
      exact Finset.mem_insert_self _ _
    · exfalso
      rcases hok with rfl | hnotP
      · exact henter hkQ
      · have hmem : enter ∈ u.basisP ∪ u.basisQ := hunion ▸ Finset.mem_univ enter
        exact (Finset.mem_union.1 hmem).elim hnotP henter
  · obtain ⟨v₀, ⟨hP₀, hAdj₀, -⟩, hv₀_uniq⟩ := existsUnique_adjQ hAnn hAcol u hkQ (Or.inl rfl)
    refine ⟨v₀, Or.inr ⟨hP₀, hAdj₀⟩, fun v hv => ?_⟩
    rcases lexGraph_adj_enter hv with
        ⟨hQ, T, pRow, enter, hT, hlex, hset, henter, hok, hrow, hnext⟩ |
        ⟨hP, T, pRow, enter, hT, hlex, hset, henter, hok, hrow, hnext⟩
    · exfalso
      rcases hok with rfl | hnotQ
      · exact henter hkP
      · have hmem : enter ∈ u.basisP ∪ u.basisQ := hunion ▸ Finset.mem_univ enter
        exact (Finset.mem_union.1 hmem).elim henter hnotQ
    · have hent_eq : enter = k := by
        rcases hok with rfl | hnotP
        · rfl
        · exfalso
          have hmem : enter ∈ u.basisP ∪ u.basisQ := hunion ▸ Finset.mem_univ enter
          exact (Finset.mem_union.1 hmem).elim hnotP henter
      subst hent_eq
      refine hv₀_uniq v ⟨hP, ⟨T, pRow, enter, hT, hlex, hset, henter, hrow, hnext⟩, ?_⟩
      rw [← hnext, basisSet_pivot hT pRow enter]
      exact Finset.mem_insert_self _ _

/-- Under condition (3.5), every non-completely-labelled node of `lexGraph A B k` has exactly two
distinct neighbors: one pivoting the unique duplicate label into `P` and one into `Q`. -/
theorem exists_two_adj_of_not_isCompletelyLabeled {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j)
    {k : Fin m ⊕ Fin n} {u : LexNode A B k} (hncl : ¬ u.IsCompletelyLabeled) :
    ∃ v₁ v₂ : LexNode A B k, v₁ ≠ v₂ ∧
      ∀ v : LexNode A B k, (lexGraph A B k).Adj u v ↔ v = v₁ ∨ v = v₂ := by
  obtain ⟨hinter, l, ⟨hlP, hlQ⟩, hl_uniq⟩ := existsUnique_notMem_union_of_not_cl hncl
  have hkP : k ∈ u.basisP := (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self k)).1
  have hkQ : k ∈ u.basisQ := (Finset.mem_inter.1 (hinter ▸ Finset.mem_singleton_self k)).2
  obtain ⟨v₁, ⟨hQ₁, hAdj₁, -⟩, hv₁_uniq⟩ := existsUnique_adjP hBnn hBcol u hlP (Or.inr hlQ)
  obtain ⟨v₂, ⟨hP₂, hAdj₂, -⟩, hv₂_uniq⟩ := existsUnique_adjQ hAnn hAcol u hlQ (Or.inr hlP)
  have hne : v₁ ≠ v₂ := fun heq => hAdj₁.ne (heq ▸ hP₂)
  refine ⟨v₁, v₂, hne, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · rcases lexGraph_adj_enter hv with
        ⟨hQ, T, pRow, enter, hT, hlex, hset, henter, hok, hrow, hnext⟩ |
        ⟨hP, T, pRow, enter, hT, hlex, hset, henter, hok, hrow, hnext⟩
    · have hent_eq : enter = l :=
        hl_uniq enter ⟨henter, hok.resolve_left fun h => henter (h ▸ hkP)⟩
      subst hent_eq
      refine Or.inl (hv₁_uniq v ⟨hQ, ⟨T, pRow, enter, hT, hlex, hset, henter, hrow, hnext⟩, ?_⟩)
      rw [← hnext, basisSet_pivot hT pRow enter]
      exact Finset.mem_insert_self _ _
    · have hent_eq : enter = l :=
        hl_uniq enter ⟨hok.resolve_left fun h => henter (h ▸ hkQ), henter⟩
      subst hent_eq
      refine Or.inr (hv₂_uniq v ⟨hP, ⟨T, pRow, enter, hT, hlex, hset, henter, hrow, hnext⟩, ?_⟩)
      rw [← hnext, basisSet_pivot hT pRow enter]
      exact Finset.mem_insert_self _ _
  · rintro (rfl | rfl)
    · exact Or.inl ⟨hQ₁, hAdj₁⟩
    · exact Or.inr ⟨hP₂, hAdj₂⟩

/-- **Parity of lexicographically completely labelled basis pairs** ([vonStengel2007], Sections 3.4
and 3.6): for any bimatrix game satisfying (3.5) (without assuming nondegeneracy), the number of
lexicographically feasible completely labelled basis pairs is even. -/
theorem even_ncard_lexCompletelyLabeled {m n : ℕ} [NeZero (m + n)]
    {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j) :
    Even {p : Finset (Fin m ⊕ Fin n) × Finset (Fin m ⊕ Fin n) |
      IsLexFeasibleBasisP B p.1 ∧ IsLexFeasibleBasisQ A p.2 ∧ Disjoint p.1 p.2}.ncard := by
  classical
  have hneSum : Nonempty (Fin m ⊕ Fin n) := by
    have hpos : 0 < m + n := Nat.pos_of_ne_zero (NeZero.ne (m + n))
    by_cases hm : 0 < m
    · exact ⟨Sum.inl ⟨0, hm⟩⟩
    · exact ⟨Sum.inr ⟨0, by omega⟩⟩
  obtain ⟨k⟩ := hneSum
  have : Finite (LexNode A B k) :=
    Finite.of_injective (fun u : LexNode A B k => (u.basisP, u.basisQ))
      (fun u v h => LexNode.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  let := Fintype.ofFinite (LexNode A B k)
  have heven := (lexGraph A B k).even_card_odd_degree_vertices
  have hodd :
      (Finset.univ.filter fun u : LexNode A B k => Odd ((lexGraph A B k).degree u)) =
        Finset.univ.filter fun u : LexNode A B k => u.IsCompletelyLabeled := by
    refine Finset.filter_congr fun u _ => ?_
    by_cases hcl : u.IsCompletelyLabeled
    · obtain ⟨v₀, hv₀, hv₀_uniq⟩ :=
        existsUnique_adj_of_isCompletelyLabeled hAnn hAcol hBnn hBcol hcl
      have hnb : (lexGraph A B k).neighborFinset u = {v₀} := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨hv₀_uniq v, fun h => h ▸ hv₀⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
      simp [hcl]
    · obtain ⟨v₁, v₂, hne, hiff⟩ :=
        exists_two_adj_of_not_isCompletelyLabeled hAnn hAcol hBnn hBcol hcl
      have hnb : (lexGraph A B k).neighborFinset u = {v₁, v₂} := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        exact hiff v
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]
      simp [hcl]
  rw [hodd, ← Set.ncard_coe_finset] at heven
  let toProd : LexNode A B k → Finset (Fin m ⊕ Fin n) × Finset (Fin m ⊕ Fin n) :=
    fun u => (u.basisP, u.basisQ)
  have hinj : Function.Injective toProd :=
    fun u v h => LexNode.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [← Set.ncard_image_of_injective _ hinj] at heven
  convert heven using 2
  ext ⟨S₁, S₂⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
    true_and, toProd, Prod.mk.injEq]
  constructor
  · rintro ⟨hP, hQ, hdisj⟩
    refine ⟨⟨S₁, S₂, hP, hQ, ?_⟩, hdisj, rfl, rfl⟩
    rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj]
    exact Finset.empty_subset _
  · rintro ⟨u, hdisj, rfl, rfl⟩
    exact ⟨u.isLexP, u.isLexQ, hdisj⟩

/-- **Odd number of non-origin lexicographically completely labelled basis pairs** for any
(possibly degenerate) bimatrix game satisfying (3.5). -/
theorem odd_ncard_lexCompletelyLabeled_ne_origin {m n : ℕ} [NeZero (m + n)]
    {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j) :
    Odd {p : Finset (Fin m ⊕ Fin n) × Finset (Fin m ⊕ Fin n) |
      IsLexFeasibleBasisP B p.1 ∧ IsLexFeasibleBasisQ A p.2 ∧ Disjoint p.1 p.2 ∧
      p ≠ (Finset.univ.image Sum.inr, Finset.univ.image Sum.inl)}.ncard := by
  let S := {p : Finset (Fin m ⊕ Fin n) × Finset (Fin m ⊕ Fin n) |
    IsLexFeasibleBasisP B p.1 ∧ IsLexFeasibleBasisQ A p.2 ∧ Disjoint p.1 p.2}
  let p₀ : Finset (Fin m ⊕ Fin n) × Finset (Fin m ⊕ Fin n) :=
    (Finset.univ.image Sum.inr, Finset.univ.image Sum.inl)
  have hp₀ : p₀ ∈ S := by
    have hne : Nonempty (Fin m ⊕ Fin n) := by
      have hpos : 0 < m + n := Nat.pos_of_ne_zero (NeZero.ne (m + n))
      by_cases hm : 0 < m
      · exact ⟨Sum.inl ⟨0, hm⟩⟩
      · exact ⟨Sum.inr ⟨0, by omega⟩⟩
    obtain ⟨k⟩ := hne
    exact ⟨(originLexNode A B k).isLexP, (originLexNode A B k).isLexQ,
      originLexNode_isCompletelyLabeled A B k⟩
  have heq : S = insert p₀ {p | IsLexFeasibleBasisP B p.1 ∧ IsLexFeasibleBasisQ A p.2 ∧
      Disjoint p.1 p.2 ∧ p ≠ p₀} := by
    ext p
    simp only [S, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · intro hp
      by_cases h : p = p₀
      · exact Or.inl h
      · exact Or.inr ⟨hp.1, hp.2.1, hp.2.2, h⟩
    · rintro (rfl | hp)
      · exact hp₀
      · exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have heven := even_ncard_lexCompletelyLabeled hAnn hAcol hBnn hBcol
  have hfin : {p : Finset (Fin m ⊕ Fin n) × Finset (Fin m ⊕ Fin n) |
      IsLexFeasibleBasisP B p.1 ∧ IsLexFeasibleBasisQ A p.2 ∧ Disjoint p.1 p.2 ∧
      p ≠ p₀}.Finite := Set.toFinite _
  have hnotmem : p₀ ∉ {p : Finset (Fin m ⊕ Fin n) × Finset (Fin m ⊕ Fin n) |
      IsLexFeasibleBasisP B p.1 ∧ IsLexFeasibleBasisQ A p.2 ∧ Disjoint p.1 p.2 ∧ p ≠ p₀} :=
    fun h => h.2.2.2 rfl
  rw [show {p : Finset (Fin m ⊕ Fin n) × Finset (Fin m ⊕ Fin n) |
      IsLexFeasibleBasisP B p.1 ∧ IsLexFeasibleBasisQ A p.2 ∧ Disjoint p.1 p.2} = S from rfl,
    heq, Set.ncard_insert_of_notMem hnotmem hfin, Nat.even_add_one, Nat.not_even_iff_odd] at heven
  exact heven

/-! ### Standalone executable lexicographic Lemke–Howson solver -/

/-- Fuel-bounded inner loop of the lexicographic integer Lemke–Howson algorithm
([vonStengel2007], Algorithm 3.6 with Sections 3.5–3.6). `side = false` pivots in `P`;
`side = true` pivots in `Q`. Terminates as soon as the initial missing label `k` leaves a basis. -/
@[expose] def lexLHLoop {m n : ℕ} (k : Fin m ⊕ Fin n) :
    ℕ → IntegerTableau n (Fin m ⊕ Fin n) → IntegerTableau m (Fin m ⊕ Fin n) →
    Bool → Fin m ⊕ Fin n →
    Option (IntegerTableau n (Fin m ⊕ Fin n) × IntegerTableau m (Fin m ⊕ Fin n))
  | 0, _, _, _, _ => none
  | fuel + 1, tabP, tabQ, false, enter =>
    match tabP.lexMinRatioRow? Sum.inr enter with
    | none => none
    | some pRow =>
      let leave := tabP.basis pRow
      let tabP' := tabP.pivot pRow enter
      if leave = k then some (tabP', tabQ)
      else lexLHLoop k fuel tabP' tabQ true leave
  | fuel + 1, tabP, tabQ, true, enter =>
    match tabQ.lexMinRatioRow? Sum.inl enter with
    | none => none
    | some pRow =>
      let leave := tabQ.basis pRow
      let tabQ' := tabQ.pivot pRow enter
      if leave = k then some (tabP, tabQ')
      else lexLHLoop k fuel tabP tabQ' false leave

/-- Run lexicographic integer Lemke–Howson from the artificial origin `(0, 0)` with missing label
`k`, returning the terminal completely labelled integer tableau pair. -/
@[expose] def lexLHTableaux {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n) :
    Option (IntegerTableau n (Fin m ⊕ Fin n) × IntegerTableau m (Fin m ⊕ Fin n)) :=
  let tabP₀ := IntegerTableau.init (lexLHMatP B) 1 Sum.inr
  let tabQ₀ := IntegerTableau.init (lexLHMatQ A) 1 Sum.inl
  let fuel := Nat.choose (m + n) n * Nat.choose (m + n) m + 1
  let side₀ := match k with | .inl _ => false | .inr _ => true
  lexLHLoop k fuel tabP₀ tabQ₀ side₀ k

/-- Extract normalized rational mixed strategies `(x / ∑ x, y / ∑ y)` from a terminal tableau
pair `(tabP, tabQ)`. -/
@[expose] def extractRatStrategies {m n : ℕ}
    (p : IntegerTableau n (Fin m ⊕ Fin n) × IntegerTableau m (Fin m ⊕ Fin n)) :
    (Fin m → ℚ) × (Fin n → ℚ) :=
  let x : Fin m → ℚ := fun i => p.1.basicSolRat (.inl i)
  let y : Fin n → ℚ := fun j => p.2.basicSolRat (.inr j)
  let sx : ℚ := ∑ i : Fin m, x i
  let sy : ℚ := ∑ j : Fin n, y j
  (fun i => x i / sx, fun j => y j / sy)

/-- Standalone executable lexicographic integer Lemke–Howson algorithm for integer payoff matrices
`(A, B)` satisfying condition (3.5) and any missing label `k`. -/
@[expose] def lexLHRun {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n) :
    Option ((Fin m → ℚ) × (Fin n → ℚ)) :=
  (lexLHTableaux A B k).map extractRatStrategies

/-- A non-backtracking walk in a graph starting from a degree-1 vertex whose interior vertices
have at most two neighbors (namely their predecessor and successor) visits no vertex twice. -/
private theorem nodup_nonbacktracking_walk {V : Type*} (G : SimpleGraph V) (w : List V)
    (hw_ne : w ≠ [])
    (hhead_deg1 : ∀ u, G.Adj (w.head hw_ne) u → ∀ v, G.Adj (w.head hw_ne) v → u = v)
    (hint_deg2 : ∀ i (hi : i + 1 < w.length), 0 < i →
      ∀ u, G.Adj w[i] u → u = w[i - 1] ∨ u = w[i + 1])
    (hadj : ∀ i (hi : i + 1 < w.length), G.Adj w[i] w[i + 1])
    (hnb : ∀ i (hi : i + 2 < w.length), w[i] ≠ w[i + 2]) :
    w.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  by_contra hne
  have hex : ∃ j : ℕ, ∃ hjl : j < w.length, ∃ i : ℕ, ∃ hil : i < j,
      w[i]'(Nat.lt_trans hil hjl) = w[j] := by
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact ⟨b.val, b.isLt, a.val, hlt, hab⟩
    · exact (hne (Fin.ext heq)).elim
    · exact ⟨a.val, a.isLt, b.val, hgt, hab.symm⟩
  classical
  let j₀ := Nat.find hex
  obtain ⟨hj₀_lt, i₀, hi₀_lt, hi₀_eq⟩ := Nat.find_spec hex
  have hmin : ∀ j < j₀, ∀ (hjl : j < w.length) i (hil : i < j),
      w[i]'(Nat.lt_trans hil hjl) ≠ w[j] := by
    intro j hj hjl i hil heq
    exact Nat.find_min hex hj ⟨hjl, i, hil, heq⟩
  have hj₀_ge2 : 2 ≤ j₀ := by
    by_contra hlt2
    have hj1 : j₀ = 1 := by omega
    have hi0 : i₀ = 0 := by omega
    have hadj0 := hadj 0 (by omega)
    have hEq : w[0]'(by omega) = w[1]'(by omega) := by
      calc w[0]'(by omega) = w[i₀]'(by omega) := by congr 1; omega
        _ = w[j₀]'hj₀_lt := hi₀_eq
        _ = w[1]'(by omega) := by congr 1
    exact G.ne_of_adj hadj0 hEq
  have hadj_prev : G.Adj w[j₀ - 1] w[j₀] := by
    have h := hadj (j₀ - 1) (by omega)
    convert h using 2; omega
  have hadj_symm : G.Adj w[i₀] w[j₀ - 1] := hi₀_eq ▸ hadj_prev.symm
  by_cases hi0 : i₀ = 0
  · subst hi0
    have hhead : w.head hw_ne = w[0] := List.head_eq_getElem hw_ne
    have h1 : G.Adj (w.head hw_ne) w[1] := hhead ▸ hadj 0 (by omega)
    have h2 : G.Adj (w.head hw_ne) w[j₀ - 1] := hhead ▸ hadj_symm
    have heq1 : w[j₀ - 1] = w[1] := hhead_deg1 _ h2 _ h1
    by_cases hj2 : j₀ = 2
    · exact hnb 0 (by omega) (hi₀_eq.trans (by congr 1))
    · exact hmin (j₀ - 1) (by omega) (by omega) 1 (by omega) heq1.symm
  · have hi₀_pos : 0 < i₀ := Nat.pos_of_ne_zero hi0
    have hcase := hint_deg2 i₀ (by omega) hi₀_pos w[j₀ - 1] hadj_symm
    rcases hcase with hprev | hnext
    · exact hmin (j₀ - 1) (by omega) (by omega) (i₀ - 1) (by omega) hprev.symm
    · by_cases hj_eq : j₀ = i₀ + 2
      · exact hnb i₀ (by omega) (hi₀_eq.trans (by congr 1))
      · by_cases hlt' : i₀ + 1 < j₀ - 1
        · exact hmin (j₀ - 1) (by omega) (by omega) (i₀ + 1) hlt' hnext.symm
        · have hj1 : j₀ = i₀ + 1 := by omega
          have hadj_i := hadj i₀ (by omega)
          exact G.ne_of_adj hadj_i (hi₀_eq.trans (by congr 1))

/-- Walk invariant for a reversed prefix `hist` of the lexicographic Lemke–Howson path starting at
`originLexNode A B k` and currently at `u`. -/
private structure LexWalkInv {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n)
    (u : LexNode A B k) (hist : List (LexNode A B k)) : Prop where
  ne_nil : hist ≠ []
  start_eq : hist.reverse.head (List.reverse_ne_nil_iff.2 ne_nil) = originLexNode A B k
  head_eq : hist.head ne_nil = u
  adj : ∀ i (hi : i + 1 < hist.reverse.length),
    (lexGraph A B k).Adj hist.reverse[i] hist.reverse[i + 1]
  nonback : ∀ i (hi : i + 2 < hist.reverse.length),
    hist.reverse[i] ≠ hist.reverse[i + 2]
  interior_ncl : ∀ i (hi : i + 1 < hist.reverse.length), 0 < i →
    ¬ hist.reverse[i].IsCompletelyLabeled

private theorem LexWalkInv.nodup {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j)
    {k : Fin m ⊕ Fin n} {u : LexNode A B k} {hist : List (LexNode A B k)}
    (hw : LexWalkInv A B k u hist) : hist.reverse.Nodup := by
  refine nodup_nonbacktracking_walk (lexGraph A B k) hist.reverse
    (List.reverse_ne_nil_iff.2 hw.ne_nil) ?_ ?_ hw.adj hw.nonback
  · rw [hw.start_eq]
    intro x hx y hy
    obtain ⟨v₀, -, hv₀⟩ := existsUnique_adj_of_isCompletelyLabeled hAnn hAcol hBnn hBcol
      (originLexNode_isCompletelyLabeled A B k)
    exact (hv₀ x hx).trans (hv₀ y hy).symm
  · intro i hi hi_pos w hwu
    have hncl_i := hw.interior_ncl i hi hi_pos
    obtain ⟨v₁, v₂, -, hiff⟩ :=
      exists_two_adj_of_not_isCompletelyLabeled hAnn hAcol hBnn hBcol hncl_i
    have hprev_adj : (lexGraph A B k).Adj hist.reverse[i] hist.reverse[i - 1] := by
      have h := hw.adj (i - 1) (by omega)
      convert h.symm using 2; omega
    have hnext_adj : (lexGraph A B k).Adj hist.reverse[i] hist.reverse[i + 1] := hw.adj i hi
    have hpn_ne : hist.reverse[i - 1] ≠ hist.reverse[i + 1] := by
      have h := hw.nonback (i - 1) (by omega)
      convert h using 2; omega
    rcases (hiff _).1 hprev_adj with hp1 | hp2 <;>
      rcases (hiff _).1 hnext_adj with hn1 | hn2 <;>
      rcases (hiff w).1 hwu with hw1 | hw2
    · exact (hpn_ne (hp1.trans hn1.symm)).elim
    · exact (hpn_ne (hp1.trans hn1.symm)).elim
    · exact Or.inl (hw1.trans hp1.symm)
    · exact Or.inr (hw2.trans hn2.symm)
    · exact Or.inr (hw1.trans hn1.symm)
    · exact Or.inl (hw2.trans hp2.symm)
    · exact (hpn_ne (hp2.trans hn2.symm)).elim
    · exact (hpn_ne (hp2.trans hn2.symm)).elim

/-- Extending a `LexWalkInv` by a forward step `u' ≠ prev` preserves `LexWalkInv` and shows
`u' ≠ originLexNode A B k`. -/
private theorem LexWalkInv.extend {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j)
    {k : Fin m ⊕ Fin n} {u u' : LexNode A B k} {hist : List (LexNode A B k)}
    (hw : LexWalkInv A B k u hist) (hadj_uu' : (lexGraph A B k).Adj u u')
    (hprev_ne : ∀ prev, hist.tail.head? = some prev → prev ≠ u')
    (hu_ncl : hist.length ≠ 1 → ¬ u.IsCompletelyLabeled) :
    LexWalkInv A B k u' (u' :: hist) ∧ u' ≠ originLexNode A B k := by
  have hlast_eq :
      hist.reverse[hist.reverse.length - 1]'(by simp [List.length_pos_iff.2 hw.ne_nil]) = u := by
    have h1 := List.getLast_eq_getElem (List.reverse_ne_nil_iff.2 hw.ne_nil)
    rw [← h1, List.getLast_reverse]
    exact hw.head_eq
  have hrev_cons : (u' :: hist).reverse = hist.reverse ++ [u'] := List.reverse_cons
  have hstart' : (u' :: hist).reverse.head (by simp) = originLexNode A B k := by
    simp only [hrev_cons]
    rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.2 hw.ne_nil)]
    exact hw.start_eq
  have hadj' : ∀ i (hi : i + 1 < (u' :: hist).reverse.length),
      (lexGraph A B k).Adj (u' :: hist).reverse[i] (u' :: hist).reverse[i + 1] := by
    intro i hi
    simp only [hrev_cons, List.length_append, List.length_singleton] at hi ⊢
    by_cases hilt : i + 1 < hist.reverse.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
      exact hw.adj i hilt
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hidx0 : i + 1 - hist.reverse.length = 0 := by omega
      simp only [hidx0, List.getElem_singleton]
      have hget : hist.reverse[i]'(by omega) = u := by
        convert hlast_eq using 2
        omega
      rw [hget]
      exact hadj_uu'
  have hnb' : ∀ i (hi : i + 2 < (u' :: hist).reverse.length),
      (u' :: hist).reverse[i] ≠ (u' :: hist).reverse[i + 2] := by
    intro i hi
    simp only [hrev_cons, List.length_append, List.length_singleton] at hi ⊢
    by_cases hilt : i + 2 < hist.reverse.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
      exact hw.nonback i hilt
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hidx0 : i + 2 - hist.reverse.length = 0 := by omega
      simp only [hidx0, List.getElem_singleton]
      have hlen2 : 2 ≤ hist.length := by
        have := List.length_reverse (as := hist)
        omega
      have hidx1 : hist.length - 1 - i = 1 := by
        have := List.length_reverse (as := hist)
        omega
      have hget_rev : hist.reverse[i]'(by omega) = hist[1]'(by omega) := by
        rw [List.getElem_reverse]
        congr 1
      rw [hget_rev]
      have hprev : hist.tail.head? = some (hist[1]'(by omega)) := by
        rcases hist with _ | ⟨a, _ | ⟨b, tl'⟩⟩
        · simp at hlen2
        · simp at hlen2
        · rfl
      exact hprev_ne _ hprev
  have hint' : ∀ i (hi : i + 1 < (u' :: hist).reverse.length), 0 < i →
      ¬ (u' :: hist).reverse[i].IsCompletelyLabeled := by
    intro i hi hi_pos
    simp only [hrev_cons, List.length_append, List.length_singleton] at hi ⊢
    by_cases hilt : i + 1 < hist.reverse.length
    · rw [List.getElem_append_left (by omega)]
      exact hw.interior_ncl i hilt hi_pos
    · rw [List.getElem_append_left (by omega)]
      have hget : hist.reverse[i]'(by omega) = u := by
        convert hlast_eq using 2
        omega
      rw [hget]
      exact hu_ncl (by have := List.length_reverse (as := hist); omega)
  let hw' : LexWalkInv A B k u' (u' :: hist) :=
    ⟨List.cons_ne_nil _ _, hstart', rfl, hadj', hnb', hint'⟩
  refine ⟨hw', ?_⟩
  intro heq
  have hmem_orig : originLexNode A B k ∈ hist.reverse :=
    hw.start_eq ▸ List.head_mem (List.reverse_ne_nil_iff.2 hw.ne_nil)
  have hnd := List.nodup_reverse.1 (hw'.nodup hAnn hAcol hBnn hBcol)
  exact (List.nodup_cons.1 hnd).1 (heq ▸ List.mem_reverse.1 hmem_orig)

/-- Loop invariant for proving termination and correctness of `lexLHLoop`. -/
private theorem lexLHLoop_spec {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j)
    (k : Fin m ⊕ Fin n) [Fintype (LexNode A B k)] :
    ∀ (fuel : ℕ) (tabP : IntegerTableau n (Fin m ⊕ Fin n))
      (tabQ : IntegerTableau m (Fin m ⊕ Fin n)) (side : Bool) (enter : Fin m ⊕ Fin n)
      (u : LexNode A B k) (hist : List (LexNode A B k)),
      tabP.IsValid (lexLHMatP B) 1 → tabP.IsLexFeasible Sum.inr → tabP.basisSet = u.basisP →
      tabQ.IsValid (lexLHMatQ A) 1 → tabQ.IsLexFeasible Sum.inl → tabQ.basisSet = u.basisQ →
      LexWalkInv A B k u hist →
      (if hist.length = 1 then
        u = originLexNode A B k ∧ enter = k ∧
          (side = false ∧ k ∉ u.basisP ∨ side = true ∧ k ∉ u.basisQ)
      else
        ¬ u.IsCompletelyLabeled ∧ enter ∉ u.basisP ∧ enter ∉ u.basisQ ∧
        ∃ prev : LexNode A B k, hist.tail.head? = some prev ∧
          (side = false → prev.basisP = u.basisP ∧ prev.basisQ ≠ u.basisQ) ∧
          (side = true → prev.basisQ = u.basisQ ∧ prev.basisP ≠ u.basisP)) →
      Fintype.card (LexNode A B k) - hist.length < fuel →
      ∃ tabP' tabQ',
        lexLHLoop k fuel tabP tabQ side enter = some (tabP', tabQ') ∧
        tabP'.IsValid (lexLHMatP B) 1 ∧ tabP'.IsLexFeasible Sum.inr ∧
        tabQ'.IsValid (lexLHMatQ A) 1 ∧ tabQ'.IsLexFeasible Sum.inl ∧
        Disjoint tabP'.basisSet tabQ'.basisSet ∧
        (tabP'.basisSet, tabQ'.basisSet) ≠
          (Finset.univ.image Sum.inr, Finset.univ.image Sum.inl) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfuel
    omega
  | succ fuel ih =>
    intro tabP tabQ side enter u hist hTP hlexP hsetP hTQ hlexQ hsetQ hw hstep hfuel
    have hu_ncl : hist.length ≠ 1 → ¬ u.IsCompletelyLabeled := fun h1 => by
      rw [ite_eq_right h1] at hstep
      exact hstep.1
    cases side with
    | false =>
      have henterP : enter ∉ tabP.basisSet := by
        rw [hsetP]
        by_cases h1 : hist.length = 1
        · rw [ite_eq_left h1] at hstep
          rcases hstep.2.2 with ⟨-, hnotP⟩ | ⟨habs, -⟩
          · exact hstep.2.1 ▸ hnotP
          · simp at habs
        · rw [ite_eq_right h1] at hstep
          exact hstep.2.1
      have hokP : enter = k ∨ enter ∉ u.basisQ := by
        by_cases h1 : hist.length = 1
        · rw [ite_eq_left h1] at hstep
          exact Or.inl hstep.2.1
        · rw [ite_eq_right h1] at hstep
          exact Or.inr hstep.2.2.1
      obtain ⟨pRow, hrow⟩ := hTP.exists_lexMinRatioRow?_of_bounded (lexLHMatP_submatrix_inr B)
        (fun _ hz hAz => eq_zero_of_lexLHMatP_mulVec_eq_zero hBnn hBcol hz hAz) henterP
      obtain ⟨hp, -⟩ :=
        (hTP.lexMinRatioRow?_eq_some_iff (lexLHMatP_submatrix_inr B) enter pRow).1 hrow
      let leave := tabP.basis pRow
      let tabP' := tabP.pivot pRow enter
      have hTP' : tabP'.IsValid (lexLHMatP B) 1 := hTP.pivot pRow enter hp
      have hlexP' : tabP'.IsLexFeasible Sum.inr :=
        hTP.isLexFeasible_pivot (lexLHMatP_submatrix_inr B) hlexP enter hrow
      have halmost' : tabP'.basisSet ∩ u.basisQ ⊆ {k} :=
        almostCL_inter_pivot hTP pRow hsetP u.almostCL hokP
      let u' : LexNode A B k :=
        ⟨tabP'.basisSet, u.basisQ, ⟨tabP', hTP', hlexP', rfl⟩, u.isLexQ, halmost'⟩
      have hadjP : LexBasisAdjP B u.basisP u'.basisP :=
        ⟨tabP, pRow, enter, hTP, hlexP, hsetP, hsetP ▸ henterP, hrow, rfl⟩
      have hu'_ne_prev : ∀ prev, hist.tail.head? = some prev → prev ≠ u' := by
        intro prev hprev heq
        by_cases h1 : hist.length = 1
        · cases hist with
          | nil => exact (hw.ne_nil rfl).elim
          | cons a tl =>
            simp only [List.length_cons, Nat.add_eq_right] at h1
            simp [List.eq_nil_of_length_eq_zero h1] at hprev
        · rw [ite_eq_right h1] at hstep
          obtain ⟨prev', hprev', hprevP, -⟩ := hstep.2.2.2
          have hpp : prev = prev' := Option.some.inj (hprev.symm.trans hprev')
          subst hpp
          exact (hprevP rfl).2 (heq ▸ rfl)
      obtain ⟨hw', hu'_ne_orig⟩ :=
        hw.extend hAnn hAcol hBnn hBcol (u' := u') (Or.inl ⟨rfl, hadjP⟩) hu'_ne_prev hu_ncl
      have hnotP' : leave ∉ tabP'.basisSet := by
        rw [basisSet_pivot hTP pRow enter]
        simp only [Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨fun heq => henterP (heq ▸ Finset.mem_image_of_mem tabP.basis (Finset.mem_univ pRow)),
          fun ⟨hne, _⟩ => hne rfl⟩
      simp only [lexLHLoop, hrow]
      by_cases hlk : leave = k
      · rw [ite_eq_left hlk]
        have hdisj : Disjoint tabP'.basisSet tabQ.basisSet := by
          rw [hsetQ, Finset.disjoint_iff_inter_eq_empty]
          apply Finset.eq_empty_iff_forall_notMem.2
          intro x hx
          have hxk : x = k := Finset.mem_singleton.1 (halmost' hx)
          exact hnotP' (hlk.symm ▸ hxk ▸ (Finset.mem_inter.1 hx).1)
        refine ⟨tabP', tabQ, rfl, hTP', hlexP', hTQ, hlexQ, hdisj, ?_⟩
        intro heq
        exact hu'_ne_orig
          (LexNode.ext (congrArg Prod.fst heq) (hsetQ.symm.trans (congrArg Prod.snd heq)))
      · rw [ite_eq_right hlk]
        have hnotQ' : leave ∉ u'.basisQ := by
          change leave ∉ u.basisQ
          intro hmemQ
          have hmemP : leave ∈ u.basisP :=
            hsetP ▸ Finset.mem_image_of_mem tabP.basis (Finset.mem_univ pRow)
          exact hlk (Finset.mem_singleton.1 (u.almostCL (Finset.mem_inter.2 ⟨hmemP, hmemQ⟩)))
        have hncl' : ¬ u'.IsCompletelyLabeled := fun hcl' =>
          (Finset.mem_union.1 (union_eq_univ_of_cl hcl' ▸ Finset.mem_univ leave)).elim
            hnotP' hnotQ'
        have hlen_lt' : (u' :: hist).length ≤ Fintype.card (LexNode A B k) := by
          rw [← List.length_reverse]
          exact (hw'.nodup hAnn hAcol hBnn hBcol).length_le_card
        refine ih tabP' tabQ true leave u' (u' :: hist) hTP' hlexP' rfl hTQ hlexQ hsetQ hw' ?_ ?_
        · have hne1 : (u' :: hist).length ≠ 1 := by
            simp only [List.length_cons]
            have := List.length_pos_iff.2 hw.ne_nil
            omega
          rw [ite_eq_right hne1]
          refine ⟨hncl', hnotP', hnotQ', u, ?_, fun h => by simp at h, fun _ => ⟨rfl, hadjP.ne⟩⟩
          rw [List.tail_cons, List.head?_eq_some_head hw.ne_nil, hw.head_eq]
        · simp only [List.length_cons] at hlen_lt' ⊢
          omega
    | true =>
      have henterQ : enter ∉ tabQ.basisSet := by
        rw [hsetQ]
        by_cases h1 : hist.length = 1
        · rw [ite_eq_left h1] at hstep
          rcases hstep.2.2 with ⟨habs, -⟩ | ⟨-, hnotQ⟩
          · simp at habs
          · exact hstep.2.1 ▸ hnotQ
        · rw [ite_eq_right h1] at hstep
          exact hstep.2.2.1
      have hokQ : enter = k ∨ enter ∉ u.basisP := by
        by_cases h1 : hist.length = 1
        · rw [ite_eq_left h1] at hstep
          exact Or.inl hstep.2.1
        · rw [ite_eq_right h1] at hstep
          exact Or.inr hstep.2.1
      obtain ⟨pRow, hrow⟩ := hTQ.exists_lexMinRatioRow?_of_bounded (lexLHMatQ_submatrix_inl A)
        (fun _ hz hAz => eq_zero_of_lexLHMatQ_mulVec_eq_zero hAnn hAcol hz hAz) henterQ
      obtain ⟨hp, -⟩ :=
        (hTQ.lexMinRatioRow?_eq_some_iff (lexLHMatQ_submatrix_inl A) enter pRow).1 hrow
      let leave := tabQ.basis pRow
      let tabQ' := tabQ.pivot pRow enter
      have hTQ' : tabQ'.IsValid (lexLHMatQ A) 1 := hTQ.pivot pRow enter hp
      have hlexQ' : tabQ'.IsLexFeasible Sum.inl :=
        hTQ.isLexFeasible_pivot (lexLHMatQ_submatrix_inl A) hlexQ enter hrow
      have halmost' : u.basisP ∩ tabQ'.basisSet ⊆ {k} :=
        Finset.inter_comm u.basisP tabQ'.basisSet ▸
          almostCL_inter_pivot hTQ pRow hsetQ
            (Finset.inter_comm u.basisQ u.basisP ▸ u.almostCL) hokQ
      let u' : LexNode A B k :=
        ⟨u.basisP, tabQ'.basisSet, u.isLexP, ⟨tabQ', hTQ', hlexQ', rfl⟩, halmost'⟩
      have hadjQ : LexBasisAdjQ A u.basisQ u'.basisQ :=
        ⟨tabQ, pRow, enter, hTQ, hlexQ, hsetQ, hsetQ ▸ henterQ, hrow, rfl⟩
      have hu'_ne_prev : ∀ prev, hist.tail.head? = some prev → prev ≠ u' := by
        intro prev hprev heq
        by_cases h1 : hist.length = 1
        · cases hist with
          | nil => exact (hw.ne_nil rfl).elim
          | cons a tl =>
            simp only [List.length_cons, Nat.add_eq_right] at h1
            simp [List.eq_nil_of_length_eq_zero h1] at hprev
        · rw [ite_eq_right h1] at hstep
          obtain ⟨prev', hprev', -, hprevQ⟩ := hstep.2.2.2
          have hpp : prev = prev' := Option.some.inj (hprev.symm.trans hprev')
          subst hpp
          exact (hprevQ rfl).2 (heq ▸ rfl)
      obtain ⟨hw', hu'_ne_orig⟩ :=
        hw.extend hAnn hAcol hBnn hBcol (u' := u') (Or.inr ⟨rfl, hadjQ⟩) hu'_ne_prev hu_ncl
      have hnotQ' : leave ∉ tabQ'.basisSet := by
        rw [basisSet_pivot hTQ pRow enter]
        simp only [Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨fun heq => henterQ (heq ▸ Finset.mem_image_of_mem tabQ.basis (Finset.mem_univ pRow)),
          fun ⟨hne, _⟩ => hne rfl⟩
      simp only [lexLHLoop, hrow]
      by_cases hlk : leave = k
      · rw [ite_eq_left hlk]
        have hdisj : Disjoint tabP.basisSet tabQ'.basisSet := by
          rw [hsetP, Finset.disjoint_iff_inter_eq_empty]
          apply Finset.eq_empty_iff_forall_notMem.2
          intro x hx
          have hxk : x = k := Finset.mem_singleton.1 (halmost' hx)
          exact hnotQ' (hlk.symm ▸ hxk ▸ (Finset.mem_inter.1 hx).2)
        refine ⟨tabP, tabQ', rfl, hTP, hlexP, hTQ', hlexQ', hdisj, ?_⟩
        intro heq
        exact hu'_ne_orig
          (LexNode.ext (hsetP.symm.trans (congrArg Prod.fst heq)) (congrArg Prod.snd heq))
      · rw [ite_eq_right hlk]
        have hnotP' : leave ∉ u'.basisP := by
          change leave ∉ u.basisP
          intro hmemP
          have hmemQ : leave ∈ u.basisQ :=
            hsetQ ▸ Finset.mem_image_of_mem tabQ.basis (Finset.mem_univ pRow)
          exact hlk (Finset.mem_singleton.1 (u.almostCL (Finset.mem_inter.2 ⟨hmemP, hmemQ⟩)))
        have hncl' : ¬ u'.IsCompletelyLabeled := fun hcl' =>
          (Finset.mem_union.1 (union_eq_univ_of_cl hcl' ▸ Finset.mem_univ leave)).elim
            hnotP' hnotQ'
        have hlen_lt' : (u' :: hist).length ≤ Fintype.card (LexNode A B k) := by
          rw [← List.length_reverse]
          exact (hw'.nodup hAnn hAcol hBnn hBcol).length_le_card
        refine ih tabP tabQ' false leave u' (u' :: hist) hTP hlexP hsetP hTQ' hlexQ' rfl hw' ?_ ?_
        · have hne1 : (u' :: hist).length ≠ 1 := by
            simp only [List.length_cons]
            have := List.length_pos_iff.2 hw.ne_nil
            omega
          rw [ite_eq_right hne1]
          refine ⟨hncl', hnotP', hnotQ', u, ?_, fun _ => ⟨rfl, hadjQ.ne⟩, fun h => by simp at h⟩
          rw [List.tail_cons, List.head?_eq_some_head hw.ne_nil, hw.head_eq]
        · simp only [List.length_cons] at hlen_lt' ⊢
          omega

/-- **Termination and structural soundness of `lexLHTableaux`** ([vonStengel2007], Algorithm 3.6
with Sections 3.5–3.6): under condition (3.5), for any missing label `k`, `lexLHTableaux A B k`
terminates and outputs a valid, lexicographically feasible, completely labelled integer tableau
pair distinct from the artificial origin. -/
theorem lexLHTableaux_spec {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j)
    (k : Fin m ⊕ Fin n) :
    ∃ tabP tabQ,
      lexLHTableaux A B k = some (tabP, tabQ) ∧
      tabP.IsValid (lexLHMatP B) 1 ∧ tabP.IsLexFeasible Sum.inr ∧
      tabQ.IsValid (lexLHMatQ A) 1 ∧ tabQ.IsLexFeasible Sum.inl ∧
      Disjoint tabP.basisSet tabQ.basisSet ∧
      (tabP.basisSet, tabQ.basisSet) ≠
        (Finset.univ.image Sum.inr, Finset.univ.image Sum.inl) := by
  classical
  have : Finite (LexNode A B k) :=
    Finite.of_injective (fun u : LexNode A B k => (u.basisP, u.basisQ))
      (fun u v h => LexNode.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  let := Fintype.ofFinite (LexNode A B k)
  let tabP₀ := IntegerTableau.init (lexLHMatP B) 1 Sum.inr
  let tabQ₀ := IntegerTableau.init (lexLHMatQ A) 1 Sum.inl
  let u₀ := originLexNode A B k
  let side₀ := match k with | .inl _ => false | .inr _ => true
  have hcard := fintype_card_lexNode_le A B k
  have hw₀ : LexWalkInv A B k u₀ [u₀] :=
    ⟨List.cons_ne_nil _ _, rfl, rfl,
      fun i hi => by simp at hi, fun i hi => by simp at hi, fun i hi => by simp at hi⟩
  refine lexLHLoop_spec hAnn hAcol hBnn hBcol k
    (Nat.choose (m + n) n * Nat.choose (m + n) m + 1) tabP₀ tabQ₀ side₀ k u₀ [u₀]
    (IntegerTableau.isValid_init (lexLHMatP_submatrix_inr B))
    (IntegerTableau.isLexFeasible_init (lexLHMatP_submatrix_inr B) fun _ => zero_le_one) rfl
    (IntegerTableau.isValid_init (lexLHMatQ_submatrix_inl A))
    (IntegerTableau.isLexFeasible_init (lexLHMatQ_submatrix_inl A) fun _ => zero_le_one) rfl
    hw₀ ?_ ?_
  · simp only [List.length_singleton, ↓reduceIte]
    refine ⟨rfl, trivial, ?_⟩
    cases k with
    | inl i =>
      refine Or.inl ⟨rfl, ?_⟩
      simp [u₀, originLexNode]
    | inr j =>
      refine Or.inr ⟨rfl, ?_⟩
      simp [u₀, originLexNode]
  · simp only [List.length_singleton]
    omega

/-- Any valid, lexicographically feasible, completely labelled, non-origin tableau pair extracts via
`extractRatStrategies` to an exact rational Nash equilibrium of `(A, B)`. -/
theorem isNash_extractRatStrategies {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    {tabP : IntegerTableau n (Fin m ⊕ Fin n)} {tabQ : IntegerTableau m (Fin m ⊕ Fin n)}
    (hTP : tabP.IsValid (lexLHMatP B) 1) (hlexP : tabP.IsLexFeasible Sum.inr)
    (hTQ : tabQ.IsValid (lexLHMatQ A) 1) (hlexQ : tabQ.IsLexFeasible Sum.inl)
    (hdisj : Disjoint tabP.basisSet tabQ.basisSet)
    (hne : (tabP.basisSet, tabQ.basisSet) ≠
      (Finset.univ.image Sum.inr, Finset.univ.image Sum.inl)) :
    let G : BimatrixGame (Fin m) (Fin n) := ⟨A.map Int.cast, B.map Int.cast⟩
    let xy := extractRatStrategies (tabP, tabQ)
    G.IsNash (fun i => (xy.1 i : ℝ)) (fun j => (xy.2 j : ℝ)) := by
  let G : BimatrixGame (Fin m) (Fin n) := ⟨A.map Int.cast, B.map Int.cast⟩
  let xq : Fin m → ℚ := fun i => tabP.basicSolRat (.inl i)
  let sq : Fin n → ℚ := fun j => tabP.basicSolRat (.inr j)
  let rq : Fin m → ℚ := fun i => tabQ.basicSolRat (.inl i)
  let yq : Fin n → ℚ := fun j => tabQ.basicSolRat (.inr j)
  let xr : Fin m → ℝ := fun i => (xq i : ℝ)
  let yr : Fin n → ℝ := fun j => (yq j : ℝ)
  have hP_eq (j : Fin n) : (∑ i : Fin m, (B i j : ℚ) * xq i) + sq j = 1 := by
    have h := congrFun hTP.mulVec_basicSolRat j
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at h
    have h1 : ∑ i : Fin m,
        (lexLHMatP B).map (Int.cast : ℤ → ℚ) j (.inl i) * tabP.basicSolRat (.inl i) =
        ∑ i : Fin m, (B i j : ℚ) * xq i :=
      Finset.sum_congr rfl fun i _ => by simp [lexLHMatP, xq]
    have h2 : ∑ j' : Fin n,
        (lexLHMatP B).map (Int.cast : ℤ → ℚ) j (.inr j') * tabP.basicSolRat (.inr j') =
        sq j := by
      rw [Finset.sum_eq_single j]
      · simp [lexLHMatP, sq]
      · intro j' _ hj'; simp [lexLHMatP, Ne.symm hj']
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1, h2] at h
    simpa using h
  have hQ_eq (i : Fin m) : rq i + (∑ j : Fin n, (A i j : ℚ) * yq j) = 1 := by
    have h := congrFun hTQ.mulVec_basicSolRat i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at h
    have h1 : ∑ i' : Fin m,
        (lexLHMatQ A).map (Int.cast : ℤ → ℚ) i (.inl i') * tabQ.basicSolRat (.inl i') =
        rq i := by
      rw [Finset.sum_eq_single i]
      · simp [lexLHMatQ, rq]
      · intro i' _ hi'; simp [lexLHMatQ, Ne.symm hi']
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 : ∑ j : Fin n,
        (lexLHMatQ A).map (Int.cast : ℤ → ℚ) i (.inr j) * tabQ.basicSolRat (.inr j) =
        ∑ j : Fin n, (A i j : ℚ) * yq j :=
      Finset.sum_congr rfl fun j _ => by simp [lexLHMatQ, yq]
    rw [h1, h2] at h
    simpa using h
  have hP_feas : G.matP *ᵥ xr ≤ rhsP (Fin m) (Fin n) := by
    rw [matP_mulVec_le_iff]
    refine ⟨fun i => Rat.cast_nonneg.2 (hlexP.basicSolRat_nonneg hTP (.inl i)), fun j => ?_⟩
    have hsq : 0 ≤ sq j := hlexP.basicSolRat_nonneg hTP (.inr j)
    have hle : ∑ i : Fin m, (B i j : ℚ) * xq i ≤ 1 := by linarith [hP_eq j]
    have hleR : (∑ i : Fin m, (xq i : ℝ) * (B i j : ℝ)) ≤ 1 := by
      have : ((∑ i : Fin m, (B i j : ℚ) * xq i : ℚ) : ℝ) ≤ (1 : ℚ) := by exact_mod_cast hle
      simpa [mul_comm] using this
    simpa [G, Matrix.vecMul, dotProduct, xr] using hleR
  have hQ_feas : G.matQ *ᵥ yr ≤ rhsQ (Fin m) (Fin n) := by
    rw [matQ_mulVec_le_iff]
    refine ⟨fun i => ?_, fun j => Rat.cast_nonneg.2 (hlexQ.basicSolRat_nonneg hTQ (.inr j))⟩
    have hrq : 0 ≤ rq i := hlexQ.basicSolRat_nonneg hTQ (.inl i)
    have hle : ∑ j : Fin n, (A i j : ℚ) * yq j ≤ 1 := by linarith [hQ_eq i]
    have hleR : (∑ j : Fin n, (A i j : ℝ) * (yq j : ℝ)) ≤ 1 := by
      have : ((∑ j : Fin n, (A i j : ℚ) * yq j : ℚ) : ℝ) ≤ (1 : ℚ) := by exact_mod_cast hle
      simpa using this
    simpa [G, Matrix.mulVec, dotProduct, yr] using hleR
  have hcl : LemkeHowson.CompletelyLabeled G.matP (rhsP (Fin m) (Fin n))
      G.matQ (rhsQ (Fin m) (Fin n)) xr yr := by
    rw [completelyLabeled_iff_forall]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · by_cases hi : Sum.inl i ∈ tabP.basisSet
      · right
        have hnotQ : Sum.inl i ∉ tabQ.basisSet := Finset.disjoint_left.1 hdisj hi
        have hr0 : rq i = 0 := IntegerTableau.basicSolRat_of_notMem_basisSet tabQ hnotQ
        have hsum1 : ∑ j : Fin n, (A i j : ℚ) * yq j = 1 := by linarith [hQ_eq i, hr0]
        have hsumR : (∑ j : Fin n, (A i j : ℝ) * (yq j : ℝ)) = 1 := by
          have := congrArg (Rat.cast : ℚ → ℝ) hsum1
          simpa using this
        simpa [G, Matrix.mulVec, dotProduct, yr] using hsumR
      · left
        have hx0 : xq i = 0 := IntegerTableau.basicSolRat_of_notMem_basisSet tabP hi
        simp [xr, hx0]
    · by_cases hj : Sum.inr j ∈ tabQ.basisSet
      · left
        have hnotP : Sum.inr j ∉ tabP.basisSet := Finset.disjoint_right.1 hdisj hj
        have hs0 : sq j = 0 := IntegerTableau.basicSolRat_of_notMem_basisSet tabP hnotP
        have hsum1 : ∑ i : Fin m, (B i j : ℚ) * xq i = 1 := by linarith [hP_eq j, hs0]
        have hsumR : (∑ i : Fin m, (xq i : ℝ) * (B i j : ℝ)) = 1 := by
          have := congrArg (Rat.cast : ℚ → ℝ) hsum1
          simpa [mul_comm] using this
        simpa [G, Matrix.vecMul, dotProduct, xr] using hsumR
      · right
        have hy0 : yq j = 0 := IntegerTableau.basicSolRat_of_notMem_basisSet tabQ hj
        simp [yr, hy0]
  have hxr_ne : xr ≠ 0 := by
    intro hx0
    have hy0 : yr = 0 := (eq_zero_iff_eq_zero_of_completelyLabeled hP_feas hQ_feas hcl).1 hx0
    have hxq0 : ∀ i, xq i = 0 := fun i => Rat.cast_eq_zero.1 (congrFun hx0 i)
    have hyq0 : ∀ j, yq j = 0 := fun j => Rat.cast_eq_zero.1 (congrFun hy0 j)
    have hPorig : tabP.basisSet = Finset.univ.image Sum.inr := by
      symm
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
        obtain ⟨j, rfl⟩ := hx
        by_contra hnot
        have hs0 : sq j = 0 := IntegerTableau.basicSolRat_of_notMem_basisSet tabP hnot
        have h1 := hP_eq j
        simp [hxq0, hs0] at h1
      · rw [hTP.card_basisSet, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
    have hQorig : tabQ.basisSet = Finset.univ.image Sum.inl := by
      symm
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
        obtain ⟨i, rfl⟩ := hx
        by_contra hnot
        have hr0 : rq i = 0 := IntegerTableau.basicSolRat_of_notMem_basisSet tabQ hnot
        have h1 := hQ_eq i
        simp [hyq0, hr0] at h1
      · rw [hTQ.card_basisSet, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
    exact hne (Prod.ext hPorig hQorig)
  have hNash := isNash_of_completelyLabeled hP_feas hQ_feas hcl hxr_ne
  have hxeq : (fun i => ((extractRatStrategies (tabP, tabQ)).1 i : ℝ)) = (∑ i, xr i)⁻¹ • xr := by
    funext i
    simp only [extractRatStrategies, Pi.smul_apply, smul_eq_mul, xr, xq]
    push_cast
    rw [div_eq_inv_mul]
  have hyeq : (fun j => ((extractRatStrategies (tabP, tabQ)).2 j : ℝ)) = (∑ j, yr j)⁻¹ • yr := by
    funext j
    simp only [extractRatStrategies, Pi.smul_apply, smul_eq_mul, yr, yq]
    push_cast
    rw [div_eq_inv_mul]
  dsimp only
  rw [hxeq, hyeq]
  exact hNash

/-- **Soundness and termination of standalone lexicographic Lemke–Howson** ([vonStengel2007],
Algorithm 3.6 with Sections 3.5–3.6): for any integer bimatrix game `(A, B)` satisfying (3.5)
(even if degenerate) and any missing label `k`, `lexLHRun A B k` returns an exact rational Nash
equilibrium. -/
theorem lexLHRun_isNash {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∃ i, 0 < A i j)
    (hBnn : ∀ i j, 0 ≤ B i j) (hBcol : ∀ i, ∃ j, 0 < B i j)
    (k : Fin m ⊕ Fin n) :
    ∃ x y, lexLHRun A B k = some (x, y) ∧
      (BimatrixGame.mk (A.map Int.cast) (B.map Int.cast)).IsNash
        (fun i => (x i : ℝ)) (fun j => (y j : ℝ)) := by
  obtain ⟨tabP, tabQ, hrun, hTP, hlexP, hTQ, hlexQ, hdisj, hne⟩ :=
    lexLHTableaux_spec hAnn hAcol hBnn hBcol k
  refine ⟨(extractRatStrategies (tabP, tabQ)).1, (extractRatStrategies (tabP, tabQ)).2,
    by simp [lexLHRun, hrun], isNash_extractRatStrategies hTP hlexP hTQ hlexQ hdisj hne⟩

/-! ### Arbitrary integer and rational bimatrix games -/

/-- Explicit integer shift making all entries of `A` and `B` strictly positive. -/
@[expose] def positiveShift {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) : ℤ :=
  1 + (List.finRange m).foldl (fun acc i =>
    (List.finRange n).foldl (fun acc' j => max acc' (max (-A i j) (-B i j))) acc) 0

private theorem le_foldl_max {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    init ≤ l.foldl (fun acc a => max acc (f a)) init ∧
      ∀ a ∈ l, f a ≤ l.foldl (fun acc a => max acc (f a)) init := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f x))
    refine ⟨(le_max_left _ _).trans h1, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | hxs
    · exact (le_max_right _ _).trans h1
    · exact h2 a hxs

private theorem le_positiveShift_sub_one {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) (j : Fin n) :
    max (-A i j) (-B i j) ≤ positiveShift A B - 1 := by
  unfold positiveShift
  have houter :
      ∀ (l : List (Fin m)) (init : ℤ),
        init ≤ l.foldl (fun acc i' =>
          (List.finRange n).foldl (fun acc' j' => max acc' (max (-A i' j') (-B i' j'))) acc) init ∧
        ∀ i' ∈ l, ∀ j' : Fin n,
          max (-A i' j') (-B i' j') ≤
            l.foldl (fun acc i' =>
              (List.finRange n).foldl (fun acc' j' => max acc' (max (-A i' j') (-B i' j'))) acc)
              init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      let inner := (List.finRange n).foldl
        (fun acc' j' => max acc' (max (-A x j') (-B x j'))) init
      have hinner := le_foldl_max (List.finRange n) (fun j' => max (-A x j') (-B x j')) init
      obtain ⟨h1, h2⟩ := ih inner
      refine ⟨hinner.1.trans h1, fun i' hi' j' => ?_⟩
      rcases List.mem_cons.1 hi' with rfl | hxs
      · exact (hinner.2 j' (List.mem_finRange j')).trans h1
      · exact h2 i' hxs j'
  have h := (houter (List.finRange m) 0).2 i (List.mem_finRange i) j
  linarith

/-- Executable lexicographic Lemke–Howson solver for arbitrary integer bimatrix games `(A, B)`:
shifts all payoffs strictly positive and invokes `lexLHRun`. -/
@[expose] def lexLHOfInt {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n) :
    Option ((Fin m → ℚ) × (Fin n → ℚ)) :=
  let c := positiveShift A B
  lexLHRun (A + Matrix.of fun _ _ => c) (B + Matrix.of fun _ _ => c) k

/-- For any finite nonempty integer bimatrix game `(A, B)` and any missing label `k`,
`lexLHOfInt A B k` terminates and returns an exact rational Nash equilibrium. -/
theorem lexLHOfInt_isNash {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℤ) (k : Fin m ⊕ Fin n) :
    ∃ x y, lexLHOfInt A B k = some (x, y) ∧
      (BimatrixGame.mk (A.map Int.cast) (B.map Int.cast)).IsNash
        (fun i => (x i : ℝ)) (fun j => (y j : ℝ)) := by
  let c := positiveShift A B
  let A' := A + Matrix.of fun _ _ => c
  let B' := B + Matrix.of fun _ _ => c
  have hApos (i : Fin m) (j : Fin n) : 0 < A' i j := by
    have h := (le_max_left (-A i j) (-B i j)).trans (le_positiveShift_sub_one A B i j)
    simp only [A', Matrix.add_apply, Matrix.of_apply, c]
    linarith
  have hBpos (i : Fin m) (j : Fin n) : 0 < B' i j := by
    have h := (le_max_right (-A i j) (-B i j)).trans (le_positiveShift_sub_one A B i j)
    simp only [B', Matrix.add_apply, Matrix.of_apply, c]
    linarith
  obtain ⟨x, y, hrun, hNash⟩ := lexLHRun_isNash (A := A') (B := B')
    (fun i j => (hApos i j).le) (fun j => ⟨0, hApos 0 j⟩)
    (fun i j => (hBpos i j).le) (fun i => ⟨0, hBpos i 0⟩) k
  refine ⟨x, y, hrun, ?_⟩
  let G₀ : BimatrixGame (Fin m) (Fin n) := ⟨A.map Int.cast, B.map Int.cast⟩
  have hAeq : A'.map (Int.cast : ℤ → ℝ) = (G₀.addConst (c : ℝ)).A := by
    ext i j; simp [A', G₀, addConst_A_apply]
  have hBeq : B'.map (Int.cast : ℤ → ℝ) = (G₀.addConst (c : ℝ)).B := by
    ext i j; simp [B', G₀, addConst_B_apply]
  have hGeq : BimatrixGame.mk (A'.map Int.cast) (B'.map Int.cast) = G₀.addConst (c : ℝ) := by
    rw [hAeq, hBeq]
  rw [hGeq, isNash_addConst] at hNash
  exact hNash

/-- Common positive integer denominator clearing all entries of rational matrices `A, B`. -/
@[expose] def commonDenom {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  ∏ i : Fin m, ∏ j : Fin n, ((A i j).den * (B i j).den)

private theorem commonDenom_pos {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ) :
    0 < commonDenom A B :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
    Nat.mul_pos (A i j).pos (B i j).pos

private theorem mul_den_dvd_commonDenom {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ)
    (i : Fin m) (j : Fin n) : (A i j).den * (B i j).den ∣ commonDenom A B := by
  unfold commonDenom
  have h1 : (A i j).den * (B i j).den ∣ ∏ j' : Fin n, ((A i j').den * (B i j').den) :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have h2 : (∏ j' : Fin n, ((A i j').den * (B i j').den)) ∣
      ∏ i' : Fin m, ∏ j' : Fin n, ((A i' j').den * (B i' j').den) :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  exact h1.trans h2

private theorem rat_den_dvd_commonDenom_A {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ)
    (i : Fin m) (j : Fin n) : (A i j).den ∣ commonDenom A B :=
  (dvd_mul_right _ _).trans (mul_den_dvd_commonDenom A B i j)

private theorem rat_den_dvd_commonDenom_B {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ)
    (i : Fin m) (j : Fin n) : (B i j).den ∣ commonDenom A B :=
  (dvd_mul_left _ _).trans (mul_den_dvd_commonDenom A B i j)

/-- Executable lexicographic Lemke–Howson solver for arbitrary rational bimatrix games `(A, B)`:
clears denominators to integers and calls `lexLHOfInt`. -/
@[expose] def lexLHOfRat {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ) (k : Fin m ⊕ Fin n) :
    Option ((Fin m → ℚ) × (Fin n → ℚ)) :=
  let D := commonDenom A B
  let A_int : Matrix (Fin m) (Fin n) ℤ :=
    Matrix.of fun i j => (A i j).num * ((D / (A i j).den : ℕ) : ℤ)
  let B_int : Matrix (Fin m) (Fin n) ℤ :=
    Matrix.of fun i j => (B i j).num * ((D / (B i j).den : ℕ) : ℤ)
  lexLHOfInt A_int B_int k

private theorem int_mul_div_cast_eq {q : ℚ} {D : ℕ} (hdvd : q.den ∣ D) :
    ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℝ) = (D : ℝ) * (q : ℝ) := by
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have hmulR : ((D / q.den : ℕ) : ℝ) * (q.den : ℝ) = (D : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast]
  calc (q.num : ℝ) * ((D / q.den : ℕ) : ℝ)
      = (q.num : ℝ) * (((D / q.den : ℕ) : ℝ) * (q.den : ℝ) / (q.den : ℝ)) := by
          rw [mul_div_cancel_right₀ _ hden_ne]
    _ = (q.num : ℝ) * ((D : ℝ) / (q.den : ℝ)) := by rw [hmulR]
    _ = (D : ℝ) * ((q.num : ℝ) / (q.den : ℝ)) := by ring

/-- **Standalone exact rational Lemke–Howson theorem**: for any finite nonempty rational bimatrix
game `(A, B)` (possibly degenerate, arbitrary signs) and any missing label `k`, `lexLHOfRat A B k`
terminates and outputs an exact rational Nash equilibrium. -/
theorem lexLHOfRat_isNash {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ) (k : Fin m ⊕ Fin n) :
    ∃ x y, lexLHOfRat A B k = some (x, y) ∧
      (BimatrixGame.mk (A.map Rat.cast) (B.map Rat.cast)).IsNash
        (fun i => (x i : ℝ)) (fun j => (y j : ℝ)) := by
  let D := commonDenom A B
  let A_int : Matrix (Fin m) (Fin n) ℤ :=
    Matrix.of fun i j => (A i j).num * ((D / (A i j).den : ℕ) : ℤ)
  let B_int : Matrix (Fin m) (Fin n) ℤ :=
    Matrix.of fun i j => (B i j).num * ((D / (B i j).den : ℕ) : ℤ)
  obtain ⟨x, y, hrun, hNash⟩ := lexLHOfInt_isNash A_int B_int k
  refine ⟨x, y, hrun, ?_⟩
  let G : BimatrixGame (Fin m) (Fin n) := ⟨A.map Rat.cast, B.map Rat.cast⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (commonDenom_pos A B)
  have hGeq : BimatrixGame.mk (A_int.map Int.cast) (B_int.map Int.cast) =
      ⟨(D : ℝ) • G.A, (D : ℝ) • G.B⟩ := by
    congr 1
    · ext i j
      exact int_mul_div_cast_eq (rat_den_dvd_commonDenom_A A B i j)
    · ext i j
      exact int_mul_div_cast_eq (rat_den_dvd_commonDenom_B A B i j)
  rw [hGeq, isNash_smul hDpos G] at hNash
  exact hNash

end Cslib.GameTheory.BimatrixGame
